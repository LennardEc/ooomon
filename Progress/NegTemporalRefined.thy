theory NegTemporalRefined
  imports UntilRefined
begin

section \<open>W-T4, the negated temporal operators on the observation sequence\<close>

text \<open>\<open>NegSince\<close> and \<open>NegUntil\<close> ask for a \<beta>-witness whose \<alpha>-chain is CERTAINLY ABSENT: at every
  chain point the \<alpha>-child is settled and has emitted no verdict.  The settled sides are the
  ones of the positive operators and are reused verbatim; only the emitted sets are new.
  Emission is by recomputation: every handler emits the delta of the emitted set, enumerated
  by @{text emit_delta}.  The deltas are finite because settled sets are point-bounded: the
  trace protocol only settles below @{const rlength}, and the certainly-false chain pins every
  verdict position to a settled point or a witness position.\<close>

subsection \<open>Point-boundedness and the delta enumerator\<close>

lemma rsettled_rlength: "(x, i) \<in> rsettled \<pi> \<Longrightarrow> i < rlength \<pi>"
proof (transfer, goal_cases)
  case (1 x i prod)
  obtain tps st where p: "prod = (tps, st)" by fastforce
  have inv: "\<forall>i' x'. length tps \<le> i' \<longrightarrow> (x', i') \<notin> st"
    using 1(1) unfolding p by blast
  have mem: "(x, i) \<in> st" using 1(2) unfolding p by simp
  have "\<not> length tps \<le> i" using inv mem by blast
  then show ?case unfolding p by simp
qed

lemma r\<tau>_Some_rlength: "r\<tau> \<pi> i \<noteq> None \<Longrightarrow> i < rlength \<pi>"
  by transfer (auto split: if_splits)

definition pbnd :: "('a list \<times> nat) set \<Rightarrow> bool" where
  "pbnd X \<longleftrightarrow> (\<exists>N. \<forall>(a, k) \<in> X. k < N)"

lemma pbnd_empty[simp]: "pbnd {}"
  by (auto simp: pbnd_def)

lemma pbnd_Un:
  assumes "pbnd X" and "pbnd Y"
  shows "pbnd (X \<union> Y)"
proof -
  obtain N where N: "\<forall>(a, k) \<in> X. k < N" using assms(1) unfolding pbnd_def by blast
  obtain M where M: "\<forall>(a, k) \<in> Y. k < M" using assms(2) unfolding pbnd_def by blast
  have "\<forall>(a, k) \<in> X \<union> Y. k < max N M" using N M by fastforce
  then show ?thesis unfolding pbnd_def by blast
qed

lemma pbnd_subset:
  assumes "X \<subseteq> Y" and "pbnd Y"
  shows "pbnd X"
proof -
  obtain N where "\<forall>(a, k) \<in> Y. k < N" using assms(2) unfolding pbnd_def by blast
  then have "\<forall>(a, k) \<in> X. k < N" using assms(1) by fast
  then show ?thesis unfolding pbnd_def by blast
qed

definition set_to_list :: "('x :: ccompare) set \<Rightarrow> 'x list" where
  "set_to_list X = (if ID CCOMPARE('x) = None \<or> infinite X
     then (SOME xs. distinct xs \<and> set xs = X) else csorted_list_of_set X)"

lemma set_set_to_list:
  fixes X :: "('x :: ccompare) set"
  assumes fin: "finite X"
  shows "set (set_to_list X) = X"
proof (cases "ID CCOMPARE('x)")
  case None
  thus ?thesis using fin unfolding set_to_list_def
    by simp (metis (mono_tags, lifting) finite_distinct_list someI_ex)
next
  case (Some c)
  have "set (csorted_list_of_set X) = X"
    by (subst csorted_list_of_set_split) (use Some fin in auto)
  thus ?thesis using Some fin unfolding set_to_list_def by simp
qed

definition emit_delta ::
  "(('a :: ccompare) list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> 'a routput list" where
  "emit_delta old new = map (\<lambda>(v, i). routput.Val i v) (set_to_list (new - old))"

lemma emit_delta_val_set:
  assumes "finite (new - old)"
  shows "{(v, i). routput.Val i v \<in> set (emit_delta old new)} = new - old"
proof -
  have s: "set (emit_delta old new) = (\<lambda>(v, i). routput.Val i v) ` (new - old)"
    unfolding emit_delta_def using set_set_to_list[OF assms] by simp
  show ?thesis unfolding s by force
qed

lemma emit_delta_claims: "claims_of (emit_delta old new) = {}"
  unfolding emit_delta_def
  by (intro claims_of_all_Val_list) (auto split: prod.splits)

lemma emit_delta_all_Val:
  "z \<in> set (emit_delta old new) \<Longrightarrow> \<exists>i v. z = routput.Val i v"
  unfolding emit_delta_def by (auto split: prod.splits)

lemma emit_delta_val_mem:
  assumes fin: "finite (new - old)" and z: "z \<in> set (emit_delta old new)"
  obtains v i where "z = routput.Val i v" and "(v, i) \<in> new" and "(v, i) \<notin> old"
proof -
  have s: "set (emit_delta old new) = (\<lambda>(v, i). routput.Val i v) ` (new - old)"
    unfolding emit_delta_def using set_set_to_list[OF fin] by simp
  from z obtain p where p: "p \<in> new - old" and zp: "z = (\<lambda>(v, i). routput.Val i v) p"
    unfolding s by auto
  obtain v i where pv: "p = (v, i)" by fastforce
  show thesis by (rule that[of i v]) (use p zp pv in auto)
qed

subsection \<open>The window mode: past and future as one family\<close>

text \<open>The negated-Since and negated-Until emitted sets differ in exactly two places: which of
  the two time-points anchors the window, and which half-open interval the certainly-absent chain
  runs over.  Naming those two as functions of a \<^typ>\<open>Temporal\<close> mode collapses the two
  developments into one; every lemma below is then proved once and read at both modes.  This is the
  same device \<open>rwf_negi_gc\<close> already uses for the operator-level invariant.\<close>

fun neg_qual :: "Temporal \<Rightarrow> \<I> \<Rightarrow> (tp \<rightharpoonup> nat) \<Rightarrow> tp \<Rightarrow> tp \<Rightarrow> bool" where
  "neg_qual Temporal.Past   I tm j i = (j \<le> i \<and> since_qual I tm j i)"
| "neg_qual Temporal.Future I tm j i = (i \<le> j \<and> since_qual I tm i j)"

fun neg_ok :: "Temporal \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> tp \<Rightarrow> tp \<Rightarrow> bool" where
  "neg_ok Temporal.Past   I obs j i = (j \<le> i \<and> tp_qualifies I obs j i)"
| "neg_ok Temporal.Future I obs j i = (i \<le> j \<and> tp_qualifies I obs i j)"

fun neg_inner :: "Temporal \<Rightarrow> tp \<Rightarrow> tp \<Rightarrow> tp set" where
  "neg_inner Temporal.Past   j i = {j<..i}"
| "neg_inner Temporal.Future j i = {i..<j}"

fun neg_reach :: "Temporal \<Rightarrow> tp \<Rightarrow> tp set" where
  "neg_reach Temporal.Past   i = {..i}"
| "neg_reach Temporal.Future i = {i..}"

definition neg_emitted ::
  "Temporal \<Rightarrow> ('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> (tp \<rightharpoonup> nat) \<Rightarrow> ('a list \<times> nat) set
   \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "neg_emitted mode proj I tm dn\<alpha> v\<alpha> v\<beta> = {(v, i) | v i. \<exists>j. neg_qual mode I tm j i \<and>
     (v, j) \<in> v\<beta> \<and> (\<forall>k \<in> neg_inner mode j i. (proj v, k) \<in> dn\<alpha> \<and> (proj v, k) \<notin> v\<alpha>)}"

definition neg_emitted_o ::
  "Temporal \<Rightarrow> ('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) set
   \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> v\<beta> = {(v, i) | v i. \<exists>j. neg_ok mode I obs j i \<and>
     (v, j) \<in> v\<beta> \<and> (\<forall>k \<in> neg_inner mode j i. (proj v, k) \<in> dn\<alpha> \<and> (proj v, k) \<notin> v\<alpha>)}"

text \<open>The four window facts.  These are the ONLY places the two directions are distinguished;
  every later proof goes through them and never splits on the mode again.\<close>

lemma neg_ok_rt:
  assumes refl: "robs_reflects \<pi> obs"
  shows "neg_ok mode I obs j i = neg_qual mode I (r\<tau> \<pi>) j i"
  by (cases mode) (simp_all add: since_qual_rt[OF refl])

lemma neg_ok_obs_mono:
  assumes q: "\<And>j i. tp_qualifies I obs j i \<Longrightarrow> tp_qualifies I obs' j i"
  shows "neg_ok mode I obs j i \<Longrightarrow> neg_ok mode I obs' j i"
  by (cases mode) (auto simp: q)

lemma neg_inner_reach: "k \<in> neg_inner mode j i \<Longrightarrow> k \<in> neg_reach mode i"
  by (cases mode) auto

lemma neg_inner_anchor: "neg_ok mode I obs j i \<Longrightarrow> i \<noteq> j \<Longrightarrow> i \<in> neg_inner mode j i"
  by (cases mode) auto

subsection \<open>The emitted-set lemmas, proved once at an arbitrary mode\<close>

lemma neg_emitted_o_rt:
  assumes refl: "robs_reflects \<pi> obs"
  shows "neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> v\<beta> = neg_emitted mode proj I (r\<tau> \<pi>) dn\<alpha> v\<alpha> v\<beta>"
  unfolding neg_emitted_o_def neg_emitted_def by (simp add: neg_ok_rt[OF refl])

lemma neg_emitted_arity:
  "\<forall>(u, k) \<in> v\<beta>. length u = n \<Longrightarrow> (w, i) \<in> neg_emitted mode proj I tm dn\<alpha> v\<alpha> v\<beta> \<Longrightarrow> length w = n"
  unfolding neg_emitted_def by auto

lemma neg_emitted_o_mono_\<beta>:
  "v\<beta> \<subseteq> v\<beta>' \<Longrightarrow> neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> v\<beta> \<subseteq> neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> v\<beta>'"
  unfolding neg_emitted_o_def by fastforce

lemma neg_emitted_o_mono_dn:
  "dn\<alpha> \<subseteq> dn\<alpha>' \<Longrightarrow> neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> v\<beta> \<subseteq> neg_emitted_o mode proj I obs dn\<alpha>' v\<alpha> v\<beta>"
  unfolding neg_emitted_o_def by fastforce

lemma neg_emitted_o_obs_mono:
  assumes q: "\<And>j i. tp_qualifies I obs j i \<Longrightarrow> tp_qualifies I obs' j i"
  shows "neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> v\<beta> \<subseteq> neg_emitted_o mode proj I obs' dn\<alpha> v\<alpha> v\<beta>"
  unfolding neg_emitted_o_def using neg_ok_obs_mono[OF q] by fastforce

lemma neg_emitted_o_alphaval_neutral:
  assumes hv: "(a, k) \<notin> dn\<alpha>"
  shows "neg_emitted_o mode proj I obs dn\<alpha> (insert (a, k) v\<alpha>) v\<beta>
       = neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> v\<beta>"
  unfolding neg_emitted_o_def using hv by fast

lemma neg_emitted_o_advalpha_new:
  assumes mem: "(v, i) \<in> neg_emitted_o mode proj I obs (dn\<alpha> \<union> A) v\<alpha> v\<beta>"
      and old: "(v, i) \<notin> neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> v\<beta>"
  shows "\<exists>k \<in> neg_reach mode i. (proj v, k) \<in> A \<and> (proj v, k) \<notin> dn\<alpha>"
proof -
  from mem obtain j where q: "neg_ok mode I obs j i"
    and wit: "(v, j) \<in> v\<beta>"
    and ch: "\<forall>k \<in> neg_inner mode j i. (proj v, k) \<in> dn\<alpha> \<union> A \<and> (proj v, k) \<notin> v\<alpha>"
    unfolding neg_emitted_o_def by blast
  have "\<not> (\<forall>k \<in> neg_inner mode j i. (proj v, k) \<in> dn\<alpha> \<and> (proj v, k) \<notin> v\<alpha>)"
  proof
    assume "\<forall>k \<in> neg_inner mode j i. (proj v, k) \<in> dn\<alpha> \<and> (proj v, k) \<notin> v\<alpha>"
    then have "(v, i) \<in> neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> v\<beta>"
      unfolding neg_emitted_o_def using q wit by blast
    then show False using old by simp
  qed
  then obtain k where kch: "k \<in> neg_inner mode j i"
    and nk: "\<not> ((proj v, k) \<in> dn\<alpha> \<and> (proj v, k) \<notin> v\<alpha>)" by blast
  have inA: "(proj v, k) \<in> dn\<alpha> \<union> A" and nv: "(proj v, k) \<notin> v\<alpha>" using ch kch by auto
  have "(proj v, k) \<notin> dn\<alpha>" using nk nv by blast
  then show ?thesis using inA neg_inner_reach[OF kch] by auto
qed

lemma neg_emitted_o_beta_insert:
  "neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> (insert (v, j) v\<beta>)
   = neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> v\<beta>
     \<union> {(v, i) | i. neg_ok mode I obs j i \<and>
          (\<forall>k \<in> neg_inner mode j i. (proj v, k) \<in> dn\<alpha> \<and> (proj v, k) \<notin> v\<alpha>)}"
  unfolding neg_emitted_o_def by blast

lemma neg_emitted_o_embed:
  assumes q: "\<And>i j. tp_qualifies I obs i j \<Longrightarrow> tp_qualifies I obs' i j"
      and dsub: "dn\<alpha> \<subseteq> dn\<alpha>'" and bsub: "v\<beta> \<subseteq> v\<beta>'"
      and fresh: "\<And>p. p \<in> v\<alpha>' \<Longrightarrow> p \<notin> v\<alpha> \<Longrightarrow> p \<notin> dn\<alpha>"
  shows "neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> v\<beta>
       \<subseteq> neg_emitted_o mode proj I obs' dn\<alpha>' v\<alpha>' v\<beta>'"
proof
  fix p assume "p \<in> neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> v\<beta>"
  then obtain v i j where p: "p = (v, i)" and tq: "neg_ok mode I obs j i"
    and wit: "(v, j) \<in> v\<beta>"
    and ch: "\<forall>k \<in> neg_inner mode j i. (proj v, k) \<in> dn\<alpha> \<and> (proj v, k) \<notin> v\<alpha>"
    unfolding neg_emitted_o_def by blast
  have ch': "\<forall>k \<in> neg_inner mode j i. (proj v, k) \<in> dn\<alpha>' \<and> (proj v, k) \<notin> v\<alpha>'"
  proof
    fix k assume k: "k \<in> neg_inner mode j i"
    have ind: "(proj v, k) \<in> dn\<alpha>" and nv: "(proj v, k) \<notin> v\<alpha>" using ch k by auto
    have "(proj v, k) \<notin> v\<alpha>'" using fresh nv ind by blast
    then show "(proj v, k) \<in> dn\<alpha>' \<and> (proj v, k) \<notin> v\<alpha>'" using ind dsub by blast
  qed
  show "p \<in> neg_emitted_o mode proj I obs' dn\<alpha>' v\<alpha>' v\<beta>'"
    unfolding neg_emitted_o_def p using neg_ok_obs_mono[OF q tq] wit bsub ch' by blast
qed

lemma neg_emitted_o_finite:
  assumes bnd: "\<forall>(a, k) \<in> dn\<alpha>. k < N"
  shows "finite (neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> (set v\<beta>l))"
proof (rule finite_subset)
  show "neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> (set v\<beta>l)
      \<subseteq> set v\<beta>l \<union> (fst ` set v\<beta>l) \<times> {0..<N}"
  proof
    fix p assume "p \<in> neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> (set v\<beta>l)"
    then obtain v i j where p: "p = (v, i)" and q: "neg_ok mode I obs j i"
      and wit: "(v, j) \<in> set v\<beta>l"
      and ch: "\<forall>k \<in> neg_inner mode j i. (proj v, k) \<in> dn\<alpha> \<and> (proj v, k) \<notin> v\<alpha>"
      unfolding neg_emitted_o_def by blast
    show "p \<in> set v\<beta>l \<union> (fst ` set v\<beta>l) \<times> {0..<N}"
    proof (cases "i = j")
      case True
      then show ?thesis unfolding p using wit by simp
    next
      case False
      then have "(proj v, i) \<in> dn\<alpha>" using ch neg_inner_anchor[OF q] by blast
      then have "i < N" using bnd by fast
      then show ?thesis unfolding p using wit by (auto intro: rev_image_eqI)
    qed
  qed
  show "finite (set v\<beta>l \<union> (fst ` set v\<beta>l) \<times> {0..<N})" by auto
qed

subsection \<open>The negated-Since emitted sets\<close>

lemma ooomon_rt_NegSince_qual:
  "ooomon_rt S \<pi> v i (NegSince \<alpha> I \<beta>) = (\<exists>j\<le>i. since_qual I (r\<tau> \<pi>) j i \<and>
     ooomon_rt S \<pi> v j \<beta> \<and> (\<forall>k \<in> {j<..i}. (v, k) \<in> S \<alpha> \<and> \<not> ooomon_rt S \<pi> v k \<alpha>))"
  by (simp add: since_qual_def tlower_rt tupper_rt)

definition negsince_emitted ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> (tp \<rightharpoonup> nat) \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set
   \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "negsince_emitted proj I tm dn\<alpha> v\<alpha> v\<beta> = {(v, i) | v i. \<exists>j\<le>i. since_qual I tm j i \<and>
     (v, j) \<in> v\<beta> \<and> (\<forall>k \<in> {j<..i}. (proj v, k) \<in> dn\<alpha> \<and> (proj v, k) \<notin> v\<alpha>)}"

definition negsince_emitted_o ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set
   \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "negsince_emitted_o proj I obs dn\<alpha> v\<alpha> v\<beta> = {(v, i) | v i. \<exists>j\<le>i. tp_qualifies I obs j i \<and>
     (v, j) \<in> v\<beta> \<and> (\<forall>k \<in> {j<..i}. (proj v, k) \<in> dn\<alpha> \<and> (proj v, k) \<notin> v\<alpha>)}"

text \<open>The two bridges.  Each named set IS the generic one read at its own mode, so every
  existing mention of these names keeps working and the lemmas below are instances.\<close>

lemma negsince_emitted_mode:
  "negsince_emitted proj I tm dn\<alpha> v\<alpha> v\<beta> = neg_emitted Temporal.Past proj I tm dn\<alpha> v\<alpha> v\<beta>"
  unfolding negsince_emitted_def neg_emitted_def by auto

lemma negsince_emitted_o_mode:
  "negsince_emitted_o proj I obs dn\<alpha> v\<alpha> v\<beta> = neg_emitted_o Temporal.Past proj I obs dn\<alpha> v\<alpha> v\<beta>"
  unfolding negsince_emitted_o_def neg_emitted_o_def by auto

lemma negsince_emitted_o_rt:
  assumes refl: "robs_reflects \<pi> obs"
  shows "negsince_emitted_o proj I obs dn\<alpha> v\<alpha> v\<beta> = negsince_emitted proj I (r\<tau> \<pi>) dn\<alpha> v\<alpha> v\<beta>"
  unfolding negsince_emitted_o_mode negsince_emitted_mode by (rule neg_emitted_o_rt[OF refl])

lemma negsince_emitted_arity:
  "\<forall>(u, k) \<in> v\<beta>. length u = n \<Longrightarrow> (w, i) \<in> negsince_emitted proj I tm dn\<alpha> v\<alpha> v\<beta> \<Longrightarrow> length w = n"
  unfolding negsince_emitted_mode by (rule neg_emitted_arity)

lemma negsince_emitted_o_mono_\<beta>:
  "v\<beta> \<subseteq> v\<beta>' \<Longrightarrow> negsince_emitted_o proj I obs dn\<alpha> v\<alpha> v\<beta> \<subseteq> negsince_emitted_o proj I obs dn\<alpha> v\<alpha> v\<beta>'"
  unfolding negsince_emitted_o_mode by (rule neg_emitted_o_mono_\<beta>)

lemma negsince_emitted_o_mono_dn:
  "dn\<alpha> \<subseteq> dn\<alpha>' \<Longrightarrow> negsince_emitted_o proj I obs dn\<alpha> v\<alpha> v\<beta> \<subseteq> negsince_emitted_o proj I obs dn\<alpha>' v\<alpha> v\<beta>"
  unfolding negsince_emitted_o_mode by (rule neg_emitted_o_mono_dn)

lemma negsince_emitted_o_obs_mono:
  assumes q: "\<And>j i. tp_qualifies I obs j i \<Longrightarrow> tp_qualifies I obs' j i"
  shows "negsince_emitted_o proj I obs dn\<alpha> v\<alpha> v\<beta> \<subseteq> negsince_emitted_o proj I obs' dn\<alpha> v\<alpha> v\<beta>"
  unfolding negsince_emitted_o_mode by (rule neg_emitted_o_obs_mono[OF q])

lemma negsince_emitted_o_alphaval_neutral:
  assumes hv: "(a, k) \<notin> dn\<alpha>"
  shows "negsince_emitted_o proj I obs dn\<alpha> (insert (a, k) v\<alpha>) v\<beta>
       = negsince_emitted_o proj I obs dn\<alpha> v\<alpha> v\<beta>"
  unfolding negsince_emitted_o_mode by (rule neg_emitted_o_alphaval_neutral[OF hv])

lemma negsince_emitted_o_advalpha_new:
  assumes mem: "(v, i) \<in> negsince_emitted_o proj I obs (dn\<alpha> \<union> A) v\<alpha> v\<beta>"
      and old: "(v, i) \<notin> negsince_emitted_o proj I obs dn\<alpha> v\<alpha> v\<beta>"
  shows "\<exists>k \<le> i. (proj v, k) \<in> A \<and> (proj v, k) \<notin> dn\<alpha>"
  using neg_emitted_o_advalpha_new[OF mem[unfolded negsince_emitted_o_mode] old[unfolded negsince_emitted_o_mode]]
  by (simp add: Bex_def)

lemma negsince_emitted_o_embed:
  assumes q: "\<And>i j. tp_qualifies I obs i j \<Longrightarrow> tp_qualifies I obs' i j"
      and dsub: "dn\<alpha> \<subseteq> dn\<alpha>'" and bsub: "v\<beta> \<subseteq> v\<beta>'"
      and fresh: "\<And>p. p \<in> v\<alpha>' \<Longrightarrow> p \<notin> v\<alpha> \<Longrightarrow> p \<notin> dn\<alpha>"
  shows "negsince_emitted_o proj I obs dn\<alpha> v\<alpha> v\<beta>
       \<subseteq> negsince_emitted_o proj I obs' dn\<alpha>' v\<alpha>' v\<beta>'"
  unfolding negsince_emitted_o_mode by (rule neg_emitted_o_embed[OF q dsub bsub fresh])

lemma negsince_emitted_o_beta_insert:
  "negsince_emitted_o proj I obs dn\<alpha> v\<alpha> (insert (v, j) v\<beta>)
   = negsince_emitted_o proj I obs dn\<alpha> v\<alpha> v\<beta>
     \<union> {(v, i) | i. j \<le> i \<and> tp_qualifies I obs j i \<and>
          (\<forall>k \<in> {j<..i}. (proj v, k) \<in> dn\<alpha> \<and> (proj v, k) \<notin> v\<alpha>)}"
  unfolding negsince_emitted_o_mode by (simp add: neg_emitted_o_beta_insert)

lemma negsince_emitted_o_finite:
  assumes bnd: "\<forall>(a, k) \<in> dn\<alpha>. k < N"
  shows "finite (negsince_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>l))"
  unfolding negsince_emitted_o_mode by (rule neg_emitted_o_finite[OF bnd])

subsection \<open>The negated-Until emitted sets\<close>

lemma ooomon_rt_NegUntil_qual:
  "ooomon_rt S \<pi> v i (NegUntil \<alpha> I \<beta>) = (\<exists>j\<ge>i. since_qual I (r\<tau> \<pi>) i j \<and>
     ooomon_rt S \<pi> v j \<beta> \<and> (\<forall>k \<in> {i..<j}. (v, k) \<in> S \<alpha> \<and> \<not> ooomon_rt S \<pi> v k \<alpha>))"
proof -
  have W: "(\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
              rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau>' - \<tau>) I)
         = since_qual I (r\<tau> \<pi>) i j" for j
    unfolding since_qual_def tlower_rt tupper_rt by blast
  have U: "ooomon_rt S \<pi> v i (NegUntil \<alpha> I \<beta>) = (\<exists>j\<ge>i.
      (\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
              rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau>' - \<tau>) I) \<and>
      ooomon_rt S \<pi> v j \<beta> \<and> (\<forall>k \<in> {i..<j}. (v, k) \<in> S \<alpha> \<and> \<not> ooomon_rt S \<pi> v k \<alpha>))"
    by simp
  show ?thesis unfolding U using W by blast
qed

definition neguntil_emitted ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> (tp \<rightharpoonup> nat) \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set
   \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "neguntil_emitted proj I tm dn\<alpha> v\<alpha> v\<beta> = {(v, i) | v i. \<exists>j\<ge>i. since_qual I tm i j \<and>
     (v, j) \<in> v\<beta> \<and> (\<forall>k \<in> {i..<j}. (proj v, k) \<in> dn\<alpha> \<and> (proj v, k) \<notin> v\<alpha>)}"

definition neguntil_emitted_o ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set
   \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> v\<beta> = {(v, i) | v i. \<exists>j\<ge>i. tp_qualifies I obs i j \<and>
     (v, j) \<in> v\<beta> \<and> (\<forall>k \<in> {i..<j}. (proj v, k) \<in> dn\<alpha> \<and> (proj v, k) \<notin> v\<alpha>)}"

lemma neguntil_emitted_mode:
  "neguntil_emitted proj I tm dn\<alpha> v\<alpha> v\<beta> = neg_emitted Temporal.Future proj I tm dn\<alpha> v\<alpha> v\<beta>"
  unfolding neguntil_emitted_def neg_emitted_def by auto

lemma neguntil_emitted_o_mode:
  "neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> v\<beta> = neg_emitted_o Temporal.Future proj I obs dn\<alpha> v\<alpha> v\<beta>"
  unfolding neguntil_emitted_o_def neg_emitted_o_def by auto

lemma neguntil_emitted_o_rt:
  assumes refl: "robs_reflects \<pi> obs"
  shows "neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> v\<beta> = neguntil_emitted proj I (r\<tau> \<pi>) dn\<alpha> v\<alpha> v\<beta>"
  unfolding neguntil_emitted_o_mode neguntil_emitted_mode by (rule neg_emitted_o_rt[OF refl])

lemma neguntil_emitted_arity:
  "\<forall>(u, k) \<in> v\<beta>. length u = n \<Longrightarrow> (w, i) \<in> neguntil_emitted proj I tm dn\<alpha> v\<alpha> v\<beta> \<Longrightarrow> length w = n"
  unfolding neguntil_emitted_mode by (rule neg_emitted_arity)

lemma neguntil_emitted_o_mono_\<beta>:
  "v\<beta> \<subseteq> v\<beta>' \<Longrightarrow> neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> v\<beta> \<subseteq> neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> v\<beta>'"
  unfolding neguntil_emitted_o_mode by (rule neg_emitted_o_mono_\<beta>)

lemma neguntil_emitted_o_mono_dn:
  "dn\<alpha> \<subseteq> dn\<alpha>' \<Longrightarrow> neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> v\<beta> \<subseteq> neguntil_emitted_o proj I obs dn\<alpha>' v\<alpha> v\<beta>"
  unfolding neguntil_emitted_o_mode by (rule neg_emitted_o_mono_dn)

lemma neguntil_emitted_o_obs_mono:
  assumes q: "\<And>j i. tp_qualifies I obs j i \<Longrightarrow> tp_qualifies I obs' j i"
  shows "neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> v\<beta> \<subseteq> neguntil_emitted_o proj I obs' dn\<alpha> v\<alpha> v\<beta>"
  unfolding neguntil_emitted_o_mode by (rule neg_emitted_o_obs_mono[OF q])

lemma neguntil_emitted_o_alphaval_neutral:
  assumes hv: "(a, k) \<notin> dn\<alpha>"
  shows "neguntil_emitted_o proj I obs dn\<alpha> (insert (a, k) v\<alpha>) v\<beta>
       = neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> v\<beta>"
  unfolding neguntil_emitted_o_mode by (rule neg_emitted_o_alphaval_neutral[OF hv])

lemma neguntil_emitted_o_advalpha_new:
  assumes mem: "(v, i) \<in> neguntil_emitted_o proj I obs (dn\<alpha> \<union> A) v\<alpha> v\<beta>"
      and old: "(v, i) \<notin> neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> v\<beta>"
  shows "\<exists>k \<ge> i. (proj v, k) \<in> A \<and> (proj v, k) \<notin> dn\<alpha>"
  using neg_emitted_o_advalpha_new[OF mem[unfolded neguntil_emitted_o_mode] old[unfolded neguntil_emitted_o_mode]]
  by (simp add: Bex_def)

lemma neguntil_emitted_o_beta_insert:
  "neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> (insert (v, j) v\<beta>)
   = neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> v\<beta>
     \<union> {(v, i) | i. i \<le> j \<and> tp_qualifies I obs i j \<and>
          (\<forall>k \<in> {i..<j}. (proj v, k) \<in> dn\<alpha> \<and> (proj v, k) \<notin> v\<alpha>)}"
  unfolding neguntil_emitted_o_mode by (simp add: neg_emitted_o_beta_insert)

lemma neguntil_emitted_o_embed:
  assumes q: "\<And>i j. tp_qualifies I obs i j \<Longrightarrow> tp_qualifies I obs' i j"
      and dsub: "dn\<alpha> \<subseteq> dn\<alpha>'" and bsub: "v\<beta> \<subseteq> v\<beta>'"
      and fresh: "\<And>p. p \<in> v\<alpha>' \<Longrightarrow> p \<notin> v\<alpha> \<Longrightarrow> p \<notin> dn\<alpha>"
  shows "neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> v\<beta>
       \<subseteq> neguntil_emitted_o proj I obs' dn\<alpha>' v\<alpha>' v\<beta>'"
  unfolding neguntil_emitted_o_mode by (rule neg_emitted_o_embed[OF q dsub bsub fresh])

lemma neguntil_emitted_o_finite:
  assumes bnd: "\<forall>(a, k) \<in> dn\<alpha>. k < N"
  shows "finite (neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>l))"
  unfolding neguntil_emitted_o_mode by (rule neg_emitted_o_finite[OF bnd])

subsection \<open>The shared state invariant\<close>

definition wf_negi_r ::
  "\<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> nat \<Rightarrow>
   ('a list \<times> nat) list \<Rightarrow> ('a list \<times> nat) list \<Rightarrow> bool" where
  "wf_negi_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta> \<longleftrightarrow>
     wf_obs_seq obs \<and> set v\<alpha> = ooov\<alpha> \<and> set v\<beta> = ooov\<beta> \<and>
     (\<forall>(v, k) \<in> ooov\<beta>. length v = n)"

subsection \<open>The negated temporal operator, once for both modes\<close>

text \<open>The two negated operators were character-identical apart from two names: the emitted set
  (unified above as \<^const>\<open>neg_emitted_o\<close>) and the settled set.  Dispatching the latter on
  the mode leaves one corecursive definition, and the five step equations are then proved once.
  The old names survive below as point-free definitions, so every existing mention keeps working
  and no proof outside this theory moves.\<close>

fun neg_settled_o ::
  "Temporal \<Rightarrow> ('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> nat
   \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "neg_settled_o Temporal.Past   proj I obs n dn\<alpha> dn\<beta> = since_settled_o proj I obs n dn\<alpha> dn\<beta>"
| "neg_settled_o Temporal.Future proj I obs n dn\<alpha> dn\<beta> = until_settled_o proj I obs n dn\<alpha> dn\<beta>"

primcorec neg_op_r ::
  "Temporal \<Rightarrow> (('a :: ccompare) list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow>
   ('a list \<times> nat) list \<Rightarrow> ('a list \<times> nat) list \<Rightarrow> 'a rbinary_operator" where
  "neg_op_r mode proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> = Op (\<lambda>y. case y of
     rinput.Val k j v \<Rightarrow>
       (if k = 1
        then (emit_delta (neg_emitted_o mode proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                (neg_emitted_o mode proj I obs dn\<alpha> (set ((v, j) # v\<alpha>)) (set v\<beta>)),
              neg_op_r mode proj I n obs dn\<alpha> dn\<beta> ((v, j) # v\<alpha>) v\<beta>)
        else (emit_delta (neg_emitted_o mode proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                (neg_emitted_o mode proj I obs dn\<alpha> (set v\<alpha>) (set ((v, j) # v\<beta>))),
              neg_op_r mode proj I n obs dn\<alpha> dn\<beta> v\<alpha> ((v, j) # v\<beta>)))
   | rinput.Adv k A \<Rightarrow>
       (if k = 1
        then (emit_delta (neg_emitted_o mode proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                (neg_emitted_o mode proj I obs (dn\<alpha> \<union> A) (set v\<alpha>) (set v\<beta>))
              @ [routput.Adv (neg_settled_o mode proj I obs n (dn\<alpha> \<union> A) dn\<beta>
                              - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>)],
              neg_op_r mode proj I n obs (dn\<alpha> \<union> A) dn\<beta> v\<alpha> v\<beta>)
        else ([routput.Adv (neg_settled_o mode proj I obs n dn\<alpha> (dn\<beta> \<union> A)
                            - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>)],
              neg_op_r mode proj I n obs dn\<alpha> (dn\<beta> \<union> A) v\<alpha> v\<beta>))
   | rinput.TS i t \<Rightarrow>
       (let obs' = insert_into_obsseq i t obs
        in (emit_delta (neg_emitted_o mode proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
              (neg_emitted_o mode proj I obs' dn\<alpha> (set v\<alpha>) (set v\<beta>))
            @ [routput.Adv (neg_settled_o mode proj I obs' n dn\<alpha> dn\<beta>
                            - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>)],
            neg_op_r mode proj I n obs' dn\<alpha> dn\<beta> v\<alpha> v\<beta>)))"

text \<open>The five step equations, proved once.  This is the one layer permitted to unfold the
  \<open>primcorec\<close> body; everything above reads the operator only through these.\<close>

lemma neg_op_r_step_Vala:
  assumes "step (neg_op_r mode proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Val 1 j v) = (out, M)"
  shows "out = emit_delta (neg_emitted_o mode proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                 (neg_emitted_o mode proj I obs dn\<alpha> (set ((v, j) # v\<alpha>)) (set v\<beta>)) \<and>
    M = neg_op_r mode proj I n obs dn\<alpha> dn\<beta> ((v, j) # v\<alpha>) v\<beta> \<and> claims_of out = {}"
proof -
  have "out = emit_delta (neg_emitted_o mode proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                 (neg_emitted_o mode proj I obs dn\<alpha> (set ((v, j) # v\<alpha>)) (set v\<beta>)) \<and>
        M = neg_op_r mode proj I n obs dn\<alpha> dn\<beta> ((v, j) # v\<alpha>) v\<beta>"
    using assms unfolding neg_op_r.simps rinput.case by auto
  then show ?thesis by (auto simp: emit_delta_claims)
qed

lemma neg_op_r_step_Valb:
  assumes "step (neg_op_r mode proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Val 2 j v) = (out, M)"
  shows "out = emit_delta (neg_emitted_o mode proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                 (neg_emitted_o mode proj I obs dn\<alpha> (set v\<alpha>) (set ((v, j) # v\<beta>))) \<and>
    M = neg_op_r mode proj I n obs dn\<alpha> dn\<beta> v\<alpha> ((v, j) # v\<beta>) \<and> claims_of out = {}"
proof -
  have "out = emit_delta (neg_emitted_o mode proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                 (neg_emitted_o mode proj I obs dn\<alpha> (set v\<alpha>) (set ((v, j) # v\<beta>))) \<and>
        M = neg_op_r mode proj I n obs dn\<alpha> dn\<beta> v\<alpha> ((v, j) # v\<beta>)"
    using assms unfolding neg_op_r.simps rinput.case by auto
  then show ?thesis by (auto simp: emit_delta_claims)
qed

lemma neg_op_r_step_Adva:
  assumes "step (neg_op_r mode proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Adv 1 A) = (out, M)"
  shows "M = neg_op_r mode proj I n obs (dn\<alpha> \<union> A) dn\<beta> v\<alpha> v\<beta> \<and>
    out = emit_delta (neg_emitted_o mode proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
            (neg_emitted_o mode proj I obs (dn\<alpha> \<union> A) (set v\<alpha>) (set v\<beta>))
          @ [routput.Adv (neg_settled_o mode proj I obs n (dn\<alpha> \<union> A) dn\<beta>
                          - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>)] \<and>
    claims_of out = neg_settled_o mode proj I obs n (dn\<alpha> \<union> A) dn\<beta>
                    - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>"
proof -
  have peq: "out = emit_delta (neg_emitted_o mode proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
            (neg_emitted_o mode proj I obs (dn\<alpha> \<union> A) (set v\<alpha>) (set v\<beta>))
          @ [routput.Adv (neg_settled_o mode proj I obs n (dn\<alpha> \<union> A) dn\<beta>
                          - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>)] \<and>
        M = neg_op_r mode proj I n obs (dn\<alpha> \<union> A) dn\<beta> v\<alpha> v\<beta>"
    using assms unfolding neg_op_r.simps rinput.case by auto
  have "claims_of out = neg_settled_o mode proj I obs n (dn\<alpha> \<union> A) dn\<beta>
                      - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>"
    unfolding conjunct1[OF peq] claims_of_append emit_delta_claims by simp
  with peq show ?thesis by simp
qed

lemma neg_op_r_step_Advb:
  assumes "step (neg_op_r mode proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Adv 2 A) = (out, M)"
  shows "M = neg_op_r mode proj I n obs dn\<alpha> (dn\<beta> \<union> A) v\<alpha> v\<beta> \<and>
    out = [routput.Adv (neg_settled_o mode proj I obs n dn\<alpha> (dn\<beta> \<union> A)
                        - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>)] \<and>
    claims_of out = neg_settled_o mode proj I obs n dn\<alpha> (dn\<beta> \<union> A)
                    - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>"
proof -
  have "out = [routput.Adv (neg_settled_o mode proj I obs n dn\<alpha> (dn\<beta> \<union> A)
                            - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>)] \<and>
        M = neg_op_r mode proj I n obs dn\<alpha> (dn\<beta> \<union> A) v\<alpha> v\<beta>"
    using assms unfolding neg_op_r.simps rinput.case by auto
  then show ?thesis by simp
qed

lemma neg_op_r_step_TS:
  assumes "step (neg_op_r mode proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.TS i t) = (out, M)"
  shows "M = neg_op_r mode proj I n (insert_into_obsseq i t obs) dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<and>
    out = emit_delta (neg_emitted_o mode proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
            (neg_emitted_o mode proj I (insert_into_obsseq i t obs) dn\<alpha> (set v\<alpha>) (set v\<beta>))
          @ [routput.Adv (neg_settled_o mode proj I (insert_into_obsseq i t obs) n dn\<alpha> dn\<beta>
                          - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>)] \<and>
    claims_of out = neg_settled_o mode proj I (insert_into_obsseq i t obs) n dn\<alpha> dn\<beta>
                    - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>"
proof -
  have peq: "out = emit_delta (neg_emitted_o mode proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
            (neg_emitted_o mode proj I (insert_into_obsseq i t obs) dn\<alpha> (set v\<alpha>) (set v\<beta>))
          @ [routput.Adv (neg_settled_o mode proj I (insert_into_obsseq i t obs) n dn\<alpha> dn\<beta>
                          - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>)] \<and>
        M = neg_op_r mode proj I n (insert_into_obsseq i t obs) dn\<alpha> dn\<beta> v\<alpha> v\<beta>"
    using assms unfolding neg_op_r.simps rinput.case Let_def by auto
  have "claims_of out = neg_settled_o mode proj I (insert_into_obsseq i t obs) n dn\<alpha> dn\<beta>
                    - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>"
    unfolding conjunct1[OF peq] claims_of_append emit_delta_claims by simp
  with peq show ?thesis by simp
qed

subsection \<open>The negated-Since operator\<close>

definition negsince_op_r ::
  "(('a :: ccompare) list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow>
   ('a list \<times> nat) list \<Rightarrow> ('a list \<times> nat) list \<Rightarrow> 'a rbinary_operator" where
  "negsince_op_r = neg_op_r Temporal.Past"

lemma negsince_op_r_step_Vala:
  assumes "step (negsince_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Val 1 j v) = (out, M)"
  shows "out = emit_delta (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                 (negsince_emitted_o proj I obs dn\<alpha> (set ((v, j) # v\<alpha>)) (set v\<beta>)) \<and>
    M = negsince_op_r proj I n obs dn\<alpha> dn\<beta> ((v, j) # v\<alpha>) v\<beta> \<and> claims_of out = {}"
  using neg_op_r_step_Vala[OF assms[unfolded negsince_op_r_def]]
  by (simp add: negsince_op_r_def negsince_emitted_o_mode claims_of_append emit_delta_claims)

lemma negsince_op_r_step_Valb:
  assumes "step (negsince_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Val 2 j v) = (out, M)"
  shows "out = emit_delta (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                 (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set ((v, j) # v\<beta>))) \<and>
    M = negsince_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> ((v, j) # v\<beta>) \<and> claims_of out = {}"
  using neg_op_r_step_Valb[OF assms[unfolded negsince_op_r_def]]
  by (simp add: negsince_op_r_def negsince_emitted_o_mode claims_of_append emit_delta_claims)

lemma negsince_op_r_step_Adva:
  assumes "step (negsince_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Adv 1 A) = (out, M)"
  shows "M = negsince_op_r proj I n obs (dn\<alpha> \<union> A) dn\<beta> v\<alpha> v\<beta> \<and>
    out = emit_delta (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
            (negsince_emitted_o proj I obs (dn\<alpha> \<union> A) (set v\<alpha>) (set v\<beta>))
          @ [routput.Adv (since_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta>
                          - since_settled_o proj I obs n dn\<alpha> dn\<beta>)] \<and>
    claims_of out = since_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> - since_settled_o proj I obs n dn\<alpha> dn\<beta>"
  using neg_op_r_step_Adva[OF assms[unfolded negsince_op_r_def]]
  by (simp add: negsince_op_r_def negsince_emitted_o_mode claims_of_append emit_delta_claims)

lemma negsince_op_r_step_Advb:
  assumes "step (negsince_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Adv 2 A) = (out, M)"
  shows "M = negsince_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> A) v\<alpha> v\<beta> \<and>
    out = [routput.Adv (since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A)
                        - since_settled_o proj I obs n dn\<alpha> dn\<beta>)] \<and>
    claims_of out = since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) - since_settled_o proj I obs n dn\<alpha> dn\<beta>"
  using neg_op_r_step_Advb[OF assms[unfolded negsince_op_r_def]]
  by (simp add: negsince_op_r_def negsince_emitted_o_mode claims_of_append emit_delta_claims)

lemma negsince_op_r_step_TS:
  assumes "step (negsince_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.TS i t) = (out, M)"
  shows "M = negsince_op_r proj I n (insert_into_obsseq i t obs) dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<and>
    out = emit_delta (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
            (negsince_emitted_o proj I (insert_into_obsseq i t obs) dn\<alpha> (set v\<alpha>) (set v\<beta>))
          @ [routput.Adv (since_settled_o proj I (insert_into_obsseq i t obs) n dn\<alpha> dn\<beta>
                          - since_settled_o proj I obs n dn\<alpha> dn\<beta>)] \<and>
    claims_of out = since_settled_o proj I (insert_into_obsseq i t obs) n dn\<alpha> dn\<beta>
                    - since_settled_o proj I obs n dn\<alpha> dn\<beta>"
  using neg_op_r_step_TS[OF assms[unfolded negsince_op_r_def]]
  by (simp add: negsince_op_r_def negsince_emitted_o_mode claims_of_append emit_delta_claims)

subsection \<open>The negated-Until operator\<close>

definition neguntil_op_r ::
  "(('a :: ccompare) list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow>
   ('a list \<times> nat) list \<Rightarrow> ('a list \<times> nat) list \<Rightarrow> 'a rbinary_operator" where
  "neguntil_op_r = neg_op_r Temporal.Future"

lemma neguntil_op_r_step_Vala:
  assumes "step (neguntil_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Val 1 j v) = (out, M)"
  shows "out = emit_delta (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                 (neguntil_emitted_o proj I obs dn\<alpha> (set ((v, j) # v\<alpha>)) (set v\<beta>)) \<and>
    M = neguntil_op_r proj I n obs dn\<alpha> dn\<beta> ((v, j) # v\<alpha>) v\<beta> \<and> claims_of out = {}"
  using neg_op_r_step_Vala[OF assms[unfolded neguntil_op_r_def]]
  by (simp add: neguntil_op_r_def neguntil_emitted_o_mode claims_of_append emit_delta_claims)

lemma neguntil_op_r_step_Valb:
  assumes "step (neguntil_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Val 2 j v) = (out, M)"
  shows "out = emit_delta (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                 (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set ((v, j) # v\<beta>))) \<and>
    M = neguntil_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> ((v, j) # v\<beta>) \<and> claims_of out = {}"
  using neg_op_r_step_Valb[OF assms[unfolded neguntil_op_r_def]]
  by (simp add: neguntil_op_r_def neguntil_emitted_o_mode claims_of_append emit_delta_claims)

lemma neguntil_op_r_step_Adva:
  assumes "step (neguntil_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Adv 1 A) = (out, M)"
  shows "M = neguntil_op_r proj I n obs (dn\<alpha> \<union> A) dn\<beta> v\<alpha> v\<beta> \<and>
    out = emit_delta (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
            (neguntil_emitted_o proj I obs (dn\<alpha> \<union> A) (set v\<alpha>) (set v\<beta>))
          @ [routput.Adv (until_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta>
                          - until_settled_o proj I obs n dn\<alpha> dn\<beta>)] \<and>
    claims_of out = until_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> - until_settled_o proj I obs n dn\<alpha> dn\<beta>"
  using neg_op_r_step_Adva[OF assms[unfolded neguntil_op_r_def]]
  by (simp add: neguntil_op_r_def neguntil_emitted_o_mode claims_of_append emit_delta_claims)

lemma neguntil_op_r_step_Advb:
  assumes "step (neguntil_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Adv 2 A) = (out, M)"
  shows "M = neguntil_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> A) v\<alpha> v\<beta> \<and>
    out = [routput.Adv (until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A)
                        - until_settled_o proj I obs n dn\<alpha> dn\<beta>)] \<and>
    claims_of out = until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) - until_settled_o proj I obs n dn\<alpha> dn\<beta>"
  using neg_op_r_step_Advb[OF assms[unfolded neguntil_op_r_def]]
  by (simp add: neguntil_op_r_def neguntil_emitted_o_mode claims_of_append emit_delta_claims)

subsection \<open>Freshness of the emitted deltas against the announced settled sets\<close>

subsection \<open>The freshness lemmas, once for both modes\<close>

text \<open>Each of the six was the same argument at its own window: an emitted delta is fresh
  against the settled set.  Naming the fail predicate and the order relation on the mode leaves
  one proof per shape, and the six originals below are its instances.\<close>

fun neg_fail :: "Temporal \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> tp \<Rightarrow> tp \<Rightarrow> bool" where
  "neg_fail Temporal.Past   I obs i j = ofail I obs i j"
| "neg_fail Temporal.Future I obs i j = oufail I obs i j"

text \<open>The order relation alone, WITHOUT the qualification.  The TS case only ever has the
  qualification at the inserted sequence, so the settled destructor must ask for this and not
  for the full \<open>neg_ok\<close>.\<close>

fun neg_le :: "Temporal \<Rightarrow> tp \<Rightarrow> tp \<Rightarrow> bool" where
  "neg_le Temporal.Past   j i = (j \<le> i)"
| "neg_le Temporal.Future j i = (i \<le> j)"

lemma neg_ok_neg_le: "neg_ok mode I obs j i \<Longrightarrow> neg_le mode j i"
  by (cases mode) auto

lemma neg_not_fail:
  assumes refl: "robs_reflects \<pi> obs" and q: "neg_ok mode I obs j i"
  shows "\<not> neg_fail mode I obs i j"
  using q by (cases mode)
     (auto dest: tp_qualifies_not_ofail[OF refl] tp_qualifies_not_oufail[OF refl])

lemma neg_TS_not_fail:
  assumes refl: "robs_reflects \<pi> obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS i0 t) \<pi> = Some \<pi>'"
      and q': "neg_ok mode I (insert_into_obsseq i0 t obs) j i"
  shows "\<not> neg_fail mode I obs i j"
proof (cases mode)
  case Past
  from q' have "tp_qualifies I (insert_into_obsseq i0 t obs) j i" unfolding Past by simp
  from tp_qualifies_TS_not_ofail[OF refl wfobs ext this] show ?thesis unfolding Past by simp
next
  case Future
  from q' have "tp_qualifies I (insert_into_obsseq i0 t obs) i j" unfolding Future by simp
  from tp_qualifies_TS_not_oufail[OF refl wfobs ext this] show ?thesis unfolding Future by simp
qed

text \<open>The destructor: one lemma for all six raw settled_o_def unfoldings.\<close>

lemma neg_settled_oD:
  assumes ok: "neg_le mode j i"
      and nf: "\<not> neg_fail mode I obs i j"
      and mem: "(w, i) \<in> neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>"
  shows "(w, j) \<in> dn\<beta> \<and> (\<forall>m \<in> neg_inner mode j i. (proj w, m) \<in> dn\<alpha>)
       \<and> obs_known obs j \<and> obs_known obs i"
  using ok nf mem
  by (cases mode) (auto simp: since_settled_o_def until_settled_o_def)

text \<open>tp_qualifies_TS_det is an EQUATION and mode-free; both modes pass their two obs_known
  facts in the positional order of their own tp_qualifies arguments.\<close>
lemma neg_ok_TS_det:
  assumes refl: "robs_reflects \<pi> obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS i0 t) \<pi> = Some \<pi>'"
      and kj: "obs_known obs j" and ki: "obs_known obs i"
      and q': "neg_ok mode I (insert_into_obsseq i0 t obs) j i"
  shows "neg_ok mode I obs j i"
proof (cases mode)
  case Past
  from q' have "tp_qualifies I (insert_into_obsseq i0 t obs) j i" unfolding Past by simp
  then have "tp_qualifies I obs j i"
    using tp_qualifies_TS_det[OF refl wfobs ext kj ki] by simp
  then show ?thesis using q' unfolding Past by simp
next
  case Future
  from q' have "tp_qualifies I (insert_into_obsseq i0 t obs) i j" unfolding Future by simp
  then have "tp_qualifies I obs i j"
    using tp_qualifies_TS_det[OF refl wfobs ext ki kj] by simp
  then show ?thesis using q' unfolding Future by simp
qed

lemma neg_beta_fresh:
  assumes bnd: "pbnd dn\<alpha>" and hv: "(v, j) \<notin> dn\<beta>" and lv: "length v = n"
      and refl: "robs_reflects \<pi> obs"
  shows "\<forall>z \<in> set (emit_delta (neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> (set v\<beta>))
                    (neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> (set ((v, j) # v\<beta>)))).
      \<exists>i' w. z = routput.Val i' w \<and> (w, i') \<notin> neg_settled_o mode proj I obs n dn\<alpha> dn\<beta> \<and> length w = n"
proof
  fix z assume zin: "z \<in> set (emit_delta (neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> (set v\<beta>))
                    (neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> (set ((v, j) # v\<beta>))))"
  obtain N where N: "\<forall>(a, k) \<in> dn\<alpha>. k < N" using bnd unfolding pbnd_def by blast
  have fin: "finite (neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> (set ((v, j) # v\<beta>))
                     - neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> (set v\<beta>))"
    by (rule finite_subset[OF Diff_subset neg_emitted_o_finite[OF N]])
  from emit_delta_val_mem[OF fin zin] obtain w i' where z: "z = routput.Val i' w"
    and mem: "(w, i') \<in> neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> (set ((v, j) # v\<beta>))"
    and old: "(w, i') \<notin> neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> (set v\<beta>)" .
  have mem': "(w, i') \<in> neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> (insert (v, j) (set v\<beta>))"
    using mem by simp
  have del: "(w, i') \<in> {(v, i) | i. neg_ok mode I obs j i \<and>
       (\<forall>k \<in> neg_inner mode j i. (proj v, k) \<in> dn\<alpha> \<and> (proj v, k) \<notin> v\<alpha>)}"
    using mem'[unfolded neg_emitted_o_beta_insert] old by blast
  have wv: "w = v" and q: "neg_ok mode I obs j i'" using del by auto
  have "(w, i') \<notin> neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>"
  proof
    assume m: "(w, i') \<in> neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>"
    have nf: "\<not> neg_fail mode I obs i' j" by (rule neg_not_fail[OF refl q])
    have "(w, j) \<in> dn\<beta>" using neg_settled_oD[OF neg_ok_neg_le[OF q] nf m] by blast
    then show False using hv wv by simp
  qed
  then show "\<exists>i'' w'. z = routput.Val i'' w' \<and>
      (w', i'') \<notin> neg_settled_o mode proj I obs n dn\<alpha> dn\<beta> \<and> length w' = n"
    using z wv lv by blast
qed

lemma neg_adva_fresh:
  assumes bnd: "pbnd (dn\<alpha> \<union> A)" and fr: "A \<inter> dn\<alpha> = {}"
      and ln: "\<forall>(w, k) \<in> set v\<beta>. length w = n"
      and refl: "robs_reflects \<pi> obs"
  shows "\<forall>z \<in> set (emit_delta (neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> (set v\<beta>))
                    (neg_emitted_o mode proj I obs (dn\<alpha> \<union> A) v\<alpha> (set v\<beta>))).
      \<exists>i' w. z = routput.Val i' w \<and> (w, i') \<notin> neg_settled_o mode proj I obs n dn\<alpha> dn\<beta> \<and> length w = n"
proof
  fix z assume zin: "z \<in> set (emit_delta (neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> (set v\<beta>))
                    (neg_emitted_o mode proj I obs (dn\<alpha> \<union> A) v\<alpha> (set v\<beta>)))"
  obtain N where N: "\<forall>(a, k) \<in> dn\<alpha> \<union> A. k < N" using bnd unfolding pbnd_def by blast
  have fin: "finite (neg_emitted_o mode proj I obs (dn\<alpha> \<union> A) v\<alpha> (set v\<beta>)
                     - neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> (set v\<beta>))"
    by (rule finite_subset[OF Diff_subset neg_emitted_o_finite[OF N]])
  from emit_delta_val_mem[OF fin zin] obtain w i' where z: "z = routput.Val i' w"
    and mem: "(w, i') \<in> neg_emitted_o mode proj I obs (dn\<alpha> \<union> A) v\<alpha> (set v\<beta>)"
    and old: "(w, i') \<notin> neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> (set v\<beta>)" .
  from mem obtain j where q: "neg_ok mode I obs j i'"
    and wit: "(w, j) \<in> set v\<beta>"
    and ch: "\<forall>k \<in> neg_inner mode j i'. (proj w, k) \<in> dn\<alpha> \<union> A \<and> (proj w, k) \<notin> v\<alpha>"
    unfolding neg_emitted_o_def by blast
  have lw: "length w = n" using wit ln by auto
  have "\<not> (\<forall>k \<in> neg_inner mode j i'. (proj w, k) \<in> dn\<alpha> \<and> (proj w, k) \<notin> v\<alpha>)"
  proof
    assume "\<forall>k \<in> neg_inner mode j i'. (proj w, k) \<in> dn\<alpha> \<and> (proj w, k) \<notin> v\<alpha>"
    then have "(w, i') \<in> neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> (set v\<beta>)"
      unfolding neg_emitted_o_def using q wit by blast
    then show False using old by simp
  qed
  then obtain k where kw: "k \<in> neg_inner mode j i'"
    and knot: "\<not> ((proj w, k) \<in> dn\<alpha> \<and> (proj w, k) \<notin> v\<alpha>)" by blast
  have kd: "(proj w, k) \<notin> dn\<alpha>" using ch kw knot by auto
  have "(w, i') \<notin> neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>"
  proof
    assume s: "(w, i') \<in> neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>"
    have nf: "\<not> neg_fail mode I obs i' j" by (rule neg_not_fail[OF refl q])
    have "\<forall>m \<in> neg_inner mode j i'. (proj w, m) \<in> dn\<alpha>"
      using neg_settled_oD[OF neg_ok_neg_le[OF q] nf s] by blast
    then have "(proj w, k) \<in> dn\<alpha>" using kw by auto
    then show False using kd by simp
  qed
  then show "\<exists>i'' w'. z = routput.Val i'' w' \<and>
      (w', i'') \<notin> neg_settled_o mode proj I obs n dn\<alpha> dn\<beta> \<and> length w' = n"
    using z lw by blast
qed

lemma neg_ts_fresh:
  assumes refl: "robs_reflects \<pi> obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS i0 t) \<pi> = Some \<pi>'"
      and bnd: "pbnd dn\<alpha>" and ln: "\<forall>(w, k) \<in> set v\<beta>. length w = n"
  shows "\<forall>z \<in> set (emit_delta (neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> (set v\<beta>))
                    (neg_emitted_o mode proj I (insert_into_obsseq i0 t obs) dn\<alpha> v\<alpha> (set v\<beta>))).
      \<exists>i' w. z = routput.Val i' w \<and> (w, i') \<notin> neg_settled_o mode proj I obs n dn\<alpha> dn\<beta> \<and> length w = n"
proof
  fix z assume zin: "z \<in> set (emit_delta (neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> (set v\<beta>))
                    (neg_emitted_o mode proj I (insert_into_obsseq i0 t obs) dn\<alpha> v\<alpha> (set v\<beta>)))"
  obtain N where N: "\<forall>(a, k) \<in> dn\<alpha>. k < N" using bnd unfolding pbnd_def by blast
  have fin: "finite (neg_emitted_o mode proj I (insert_into_obsseq i0 t obs) dn\<alpha> v\<alpha> (set v\<beta>)
                     - neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> (set v\<beta>))"
    by (rule finite_subset[OF Diff_subset neg_emitted_o_finite[OF N]])
  from emit_delta_val_mem[OF fin zin] obtain w i' where z: "z = routput.Val i' w"
    and mem: "(w, i') \<in> neg_emitted_o mode proj I (insert_into_obsseq i0 t obs) dn\<alpha> v\<alpha> (set v\<beta>)"
    and old: "(w, i') \<notin> neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> (set v\<beta>)" .
  from mem obtain j where q': "neg_ok mode I (insert_into_obsseq i0 t obs) j i'"
    and wit: "(w, j) \<in> set v\<beta>"
    and ch: "\<forall>k \<in> neg_inner mode j i'. (proj w, k) \<in> dn\<alpha> \<and> (proj w, k) \<notin> v\<alpha>"
    unfolding neg_emitted_o_def by blast
  have lw: "length w = n" using wit ln by auto
  have "(w, i') \<notin> neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>"
  proof
    assume s: "(w, i') \<in> neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>"
    have nf: "\<not> neg_fail mode I obs i' j" by (rule neg_TS_not_fail[OF refl wfobs ext q'])
    have D: "(w, j) \<in> dn\<beta> \<and> (\<forall>m \<in> neg_inner mode j i'. (proj w, m) \<in> dn\<alpha>)
           \<and> obs_known obs j \<and> obs_known obs i'"
      by (rule neg_settled_oD[OF neg_ok_neg_le[OF q'] nf s])
    have q: "neg_ok mode I obs j i'"
      by (rule neg_ok_TS_det[OF refl wfobs ext _ _ q']) (use D in blast)+
    have "(w, i') \<in> neg_emitted_o mode proj I obs dn\<alpha> v\<alpha> (set v\<beta>)"
      unfolding neg_emitted_o_def using q wit ch by blast
    then show False using old by simp
  qed
  then show "\<exists>i'' w'. z = routput.Val i'' w' \<and>
      (w', i'') \<notin> neg_settled_o mode proj I obs n dn\<alpha> dn\<beta> \<and> length w' = n"
    using z lw by blast
qed

lemma negsince_beta_fresh:
  assumes bnd: "pbnd dn\<alpha>" and hv: "(v, j) \<notin> dn\<beta>" and lv: "length v = n"
      and refl: "robs_reflects \<pi> obs"
  shows "\<forall>z \<in> set (emit_delta (negsince_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>))
                    (negsince_emitted_o proj I obs dn\<alpha> v\<alpha> (set ((v, j) # v\<beta>)))).
      \<exists>i' w. z = routput.Val i' w \<and> (w, i') \<notin> since_settled_o proj I obs n dn\<alpha> dn\<beta> \<and> length w = n"
  using neg_beta_fresh[where mode = Temporal.Past, OF bnd hv lv refl]
  by (simp add: negsince_emitted_o_mode)

lemma negsince_adva_fresh:
  assumes bnd: "pbnd (dn\<alpha> \<union> A)" and fr: "A \<inter> dn\<alpha> = {}"
      and ln: "\<forall>(w, k) \<in> set v\<beta>. length w = n"
      and refl: "robs_reflects \<pi> obs"
  shows "\<forall>z \<in> set (emit_delta (negsince_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>))
                    (negsince_emitted_o proj I obs (dn\<alpha> \<union> A) v\<alpha> (set v\<beta>))).
      \<exists>i' w. z = routput.Val i' w \<and> (w, i') \<notin> since_settled_o proj I obs n dn\<alpha> dn\<beta> \<and> length w = n"
  using neg_adva_fresh[where mode = Temporal.Past, OF bnd fr ln refl]
  by (simp add: negsince_emitted_o_mode)

lemma negsince_ts_fresh:
  assumes refl: "robs_reflects \<pi> obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS i0 t) \<pi> = Some \<pi>'"
      and bnd: "pbnd dn\<alpha>" and ln: "\<forall>(w, k) \<in> set v\<beta>. length w = n"
  shows "\<forall>z \<in> set (emit_delta (negsince_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>))
                    (negsince_emitted_o proj I (insert_into_obsseq i0 t obs) dn\<alpha> v\<alpha> (set v\<beta>))).
      \<exists>i' w. z = routput.Val i' w \<and> (w, i') \<notin> since_settled_o proj I obs n dn\<alpha> dn\<beta> \<and> length w = n"
  using neg_ts_fresh[where mode = Temporal.Past, OF refl wfobs ext bnd ln]
  by (simp add: negsince_emitted_o_mode)

lemma neguntil_beta_fresh:
  assumes bnd: "pbnd dn\<alpha>"
      and hv: "(v, j) \<notin> dn\<beta>" and lv: "length v = n"
      and refl: "robs_reflects \<pi> obs"
  shows "\<forall>z \<in> set (emit_delta (neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>))
                    (neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> (set ((v, j) # v\<beta>)))).
      \<exists>i' w. z = routput.Val i' w \<and> (w, i') \<notin> until_settled_o proj I obs n dn\<alpha> dn\<beta> \<and> length w = n"
  using neg_beta_fresh[where mode = Temporal.Future, OF bnd hv lv refl]
  by (simp add: neguntil_emitted_o_mode)

lemma neguntil_adva_fresh:
  assumes bnd: "pbnd (dn\<alpha> \<union> A)" and fr: "A \<inter> dn\<alpha> = {}"
      and ln: "\<forall>(w, k) \<in> set v\<beta>. length w = n"
      and refl: "robs_reflects \<pi> obs"
  shows "\<forall>z \<in> set (emit_delta (neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>))
                    (neguntil_emitted_o proj I obs (dn\<alpha> \<union> A) v\<alpha> (set v\<beta>))).
      \<exists>i' w. z = routput.Val i' w \<and> (w, i') \<notin> until_settled_o proj I obs n dn\<alpha> dn\<beta> \<and> length w = n"
  using neg_adva_fresh[where mode = Temporal.Future, OF bnd fr ln refl]
  by (simp add: neguntil_emitted_o_mode)

lemma neguntil_ts_fresh:
  assumes refl: "robs_reflects \<pi> obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS i0 t) \<pi> = Some \<pi>'"
      and bnd: "pbnd dn\<alpha>" and ln: "\<forall>(w, k) \<in> set v\<beta>. length w = n"
  shows "\<forall>z \<in> set (emit_delta (neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>))
                    (neguntil_emitted_o proj I (insert_into_obsseq i0 t obs) dn\<alpha> v\<alpha> (set v\<beta>))).
      \<exists>i' w. z = routput.Val i' w \<and> (w, i') \<notin> until_settled_o proj I obs n dn\<alpha> dn\<beta> \<and> length w = n"
  using neg_ts_fresh[where mode = Temporal.Future, OF refl wfobs ext bnd ln]
  by (simp add: neguntil_emitted_o_mode)

lemma neguntil_op_r_step_TS:
  assumes "step (neguntil_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.TS i t) = (out, M)"
  shows "M = neguntil_op_r proj I n (insert_into_obsseq i t obs) dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<and>
    out = emit_delta (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
            (neguntil_emitted_o proj I (insert_into_obsseq i t obs) dn\<alpha> (set v\<alpha>) (set v\<beta>))
          @ [routput.Adv (until_settled_o proj I (insert_into_obsseq i t obs) n dn\<alpha> dn\<beta>
                          - until_settled_o proj I obs n dn\<alpha> dn\<beta>)] \<and>
    claims_of out = until_settled_o proj I (insert_into_obsseq i t obs) n dn\<alpha> dn\<beta>
                    - until_settled_o proj I obs n dn\<alpha> dn\<beta>"
  using neg_op_r_step_TS[OF assms[unfolded neguntil_op_r_def]]
  by (simp add: neguntil_op_r_def neguntil_emitted_o_mode claims_of_append emit_delta_claims)

subsection \<open>Helpers for the batch capstones\<close>

lemma set_to_list_empty[simp]: "set_to_list ({} :: ('x :: ccompare) set) = []"
proof (cases "ID CCOMPARE('x)")
  case None
  thus ?thesis unfolding set_to_list_def by simp (rule some_equality, auto)
next
  case (Some c)
  have "csorted_list_of_set ({} :: 'x set) = []"
    by (subst csorted_list_of_set_split) (use Some in auto)
  thus ?thesis using Some unfolding set_to_list_def by simp
qed

lemma emit_delta_refl[simp]: "emit_delta X X = []"
  unfolding emit_delta_def by simp

lemma rvalid_outputs_val_fresh:
  "rvalid_outputs D n os \<Longrightarrow> routput.Val i v \<in> set os \<Longrightarrow> (v, i) \<notin> D"
proof (induct os arbitrary: D)
  case Nil
  then show ?case by simp
next
  case (Cons z os)
  show ?case
  proof (cases z)
    case (Val k w)
    show ?thesis
    proof (cases "routput.Val i v = z")
      case True
      then show ?thesis using Cons.prems(1) Val by auto
    next
      case False
      have mem: "routput.Val i v \<in> set os" using Cons.prems(2) False by auto
      have rv: "rvalid_outputs D n os" using Cons.prems(1) Val by auto
      show ?thesis by (rule Cons.hyps[OF rv mem])
    qed
  next
    case (Adv A)
    have rv: "rvalid_outputs (D \<union> A) n os" and mem: "routput.Val i v \<in> set os"
      using Cons.prems unfolding Adv by auto
    have "(v, i) \<notin> D \<union> A" by (rule Cons.hyps[OF rv mem])
    then show ?thesis by blast
  qed
qed

lemma wf_negi_r_TS:
  assumes wf: "wf_negi_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta>"
      and refl: "robs_reflects \<pi> obs"
      and ext: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'"
  shows "wf_negi_r I (insert_into_obsseq i t obs) ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta>"
proof -
  have wfobs: "wf_obs_seq obs" using wf unfolding wf_negi_r_def by blast
  have nl: "\<And>u. obs ! (find_index_obs i compare_tp obs) \<noteq> Literal i u"
    and lo: "fst (to_ts_range (obs ! (find_index_obs i compare_tp obs))) \<le> t"
    and hi: "enat t \<le> snd (to_ts_range (obs ! (find_index_obs i compare_tp obs)))"
    using robs_reflects_TS_conditions[OF refl wfobs ext] by blast+
  have "wf_obs_seq (insert_into_obsseq i t obs)"
    by (rule wf_obs_seq_insert_into_obsseq[OF wfobs nl lo hi])
  then show ?thesis using wf unfolding wf_negi_r_def by simp
qed

subsection \<open>Batch capstone over the \<beta>-channel of the negated Since\<close>

subsection \<open>The beta-batch theorem, once for both modes\<close>

text \<open>The tm-level settled set and its two transfer lemmas, dispatched on the mode exactly as
  the obs-level one is.  \<open>_steps_full\<close> needs both.\<close>

fun neg_settled :: "Temporal \<Rightarrow> ('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> (tp \<rightharpoonup> nat) \<Rightarrow> nat
   \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "neg_settled Temporal.Past   proj I tm n dn\<alpha> dn\<beta> = since_settled proj I tm n dn\<alpha> dn\<beta>"
| "neg_settled Temporal.Future proj I tm n dn\<alpha> dn\<beta> = until_settled proj I tm n dn\<alpha> dn\<beta>"

lemma neg_settled_rextends:
  assumes e: "rextends \<pi>' \<pi>"
  shows "neg_settled mode proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>
       \<subseteq> neg_settled mode proj I (r\<tau> \<pi>') n dn\<alpha> dn\<beta>"
  by (cases mode) (simp_all add: since_settled_rextends[OF e] until_settled_rextends[OF e])

lemma neg_settled_o_rt:
  assumes refl: "robs_reflects \<pi> obs"
  shows "neg_settled_o mode proj I obs n dn\<alpha> dn\<beta> = neg_settled mode proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>"
  by (cases mode) (simp_all add: since_settled_o_rt[OF refl] until_settled_o_rt[OF refl])

lemma neg_settled_o_mono:
  "dn\<alpha> \<subseteq> dn\<alpha>' \<Longrightarrow> dn\<beta> \<subseteq> dn\<beta>' \<Longrightarrow>
   neg_settled_o mode proj I obs n dn\<alpha> dn\<beta> \<subseteq> neg_settled_o mode proj I obs n dn\<alpha>' dn\<beta>'"
  by (cases mode) (simp_all add: since_settled_o_mono until_settled_o_mono)

lemma neg_op_r_steps_beta:
  "wf_negi_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta> \<Longrightarrow> rvalid_outputs dn\<beta> n o\<beta> \<Longrightarrow> pbnd dn\<alpha> \<Longrightarrow>
   steps (neg_op_r mode proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (2::2)) o\<beta>) = (out, M) \<Longrightarrow>
   robs_reflects \<pi> obs \<Longrightarrow>
   (\<exists>v\<beta>'. M = neg_op_r mode proj I n obs dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) v\<alpha> v\<beta>' \<and>
      wf_negi_r I obs ooov\<alpha> (ooov\<beta> \<union> {(v, i). routput.Val i v \<in> set o\<beta>}) n v\<alpha> v\<beta>') \<and>
   rvalid_outputs (neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>) n out \<and>
   {(v, i). routput.Val i v \<in> set out}
     = neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> {(v, i). routput.Val i v \<in> set o\<beta>})
       - neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> ooov\<beta> \<and>
   claims_of out = neg_settled_o mode proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)
                   - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>"
proof (induct o\<beta> arbitrary: dn\<beta> ooov\<beta> v\<beta> out M)
  case Nil
  then have "out = []" "M = neg_op_r mode proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>" by simp_all
  then show ?case using Nil.prems(1) by auto
next
  case (Cons z os)
  obtain o1 M1 where s1: "step (neg_op_r mode proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (roi (2::2) z) = (o1, M1)"
    by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 (map (roi (2::2)) os) = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (neg_op_r mode proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (2::2)) (z # os))
              = (o1 @ o2, M2)"
    by (simp only: list.map steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" and MM: "M = M2" using Cons.prems(4) decomp by simp_all
  have inv: "set v\<alpha> = ooov\<alpha>" "set v\<beta> = ooov\<beta>"
    using Cons.prems(1) unfolding wf_negi_r_def by auto
  obtain N where N: "\<forall>(a, k) \<in> dn\<alpha>. k < N" using Cons.prems(3) unfolding pbnd_def by blast
  show ?case
  proof (cases z)
    case (Val i v)
    have hv: "(v, i) \<notin> dn\<beta>" and lv: "length v = n" and vo': "rvalid_outputs dn\<beta> n os"
      using Cons.prems(2) unfolding Val by auto
    have s1v: "step (neg_op_r mode proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Val 2 i v) = (o1, M1)"
      using s1 unfolding Val roi.simps .
    from neg_op_r_step_Valb[OF s1v] have
      o1eq: "o1 = emit_delta (neg_emitted_o mode proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                    (neg_emitted_o mode proj I obs dn\<alpha> (set v\<alpha>) (set ((v, i) # v\<beta>)))" and
      M1eq: "M1 = neg_op_r mode proj I n obs dn\<alpha> dn\<beta> v\<alpha> ((v, i) # v\<beta>)" and
      cl1: "claims_of o1 = {}" by auto
    have wf1: "wf_negi_r I obs ooov\<alpha> (insert (v, i) ooov\<beta>) n v\<alpha> ((v, i) # v\<beta>)"
      using Cons.prems(1) lv unfolding wf_negi_r_def by auto
    from Cons.hyps[OF wf1 vo' Cons.prems(3) s2[unfolded M1eq] Cons.prems(5)] obtain v\<beta>2 where
      IHstate: "M2 = neg_op_r mode proj I n obs dn\<alpha> (dn\<beta> \<union> claims_of os) v\<alpha> v\<beta>2"
        "wf_negi_r I obs ooov\<alpha>
           (insert (v, i) ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os}) n v\<alpha> v\<beta>2" and
      IHvo: "rvalid_outputs (neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>) n o2" and
      IHvd: "{(w, k). routput.Val k w \<in> set o2}
           = neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha>
               (insert (v, i) ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os})
             - neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>)" and
      IHcl: "claims_of o2 = neg_settled_o mode proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of os)
             - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>" by blast
    have fin1: "finite (neg_emitted_o mode proj I obs dn\<alpha> (set v\<alpha>) (set ((v, i) # v\<beta>))
                        - neg_emitted_o mode proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))"
      by (rule finite_subset[OF Diff_subset neg_emitted_o_finite[OF N]])
    have o1set: "{(w, k). routput.Val k w \<in> set o1}
               = neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>)
                 - neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
      unfolding o1eq emit_delta_val_set[OF fin1] using inv by simp
    show ?thesis
    proof (intro conjI)
      have setq: "insert (v, i) ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os}
                = ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)}" unfolding Val by auto
      show "\<exists>v\<beta>'. M = neg_op_r mode proj I n obs dn\<alpha> (dn\<beta> \<union> claims_of (z # os)) v\<alpha> v\<beta>' \<and>
          wf_negi_r I obs ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) n v\<alpha> v\<beta>'"
        using IHstate MM setq unfolding Val by auto
      have vo_o1: "rvalid_outputs (neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>) n o1"
        unfolding o1eq
        by (rule rvalid_outputs_all_Val_gen[OF neg_beta_fresh[OF Cons.prems(3) hv lv Cons.prems(5)]])
      have rd: "rout_D (neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>) o1
              = neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>"
        unfolding rout_D_conv cl1 by simp
      show "rvalid_outputs (neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      have m01: "neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>
               \<subseteq> neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>)"
        by (intro neg_emitted_o_mono_\<beta>) auto
      have m12: "neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>)
               \<subseteq> neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha>
                   (insert (v, i) ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os})"
        by (intro neg_emitted_o_mono_\<beta>) auto
      show "{(w, k). routput.Val k w \<in> set out}
          = neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)})
            - neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
        unfolding OUT val_set_append o1set IHvd setq[symmetric] using m01 m12 by blast
      show "claims_of out = neg_settled_o mode proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of (z # os))
            - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>"
        unfolding OUT Val claims_of_append cl1 IHcl by simp
    qed
  next
    case (Adv A)
    have fr: "A \<inter> dn\<beta> = {}" and vo': "rvalid_outputs (dn\<beta> \<union> A) n os"
      using Cons.prems(2) unfolding Adv by auto
    have s1a: "step (neg_op_r mode proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Adv 2 A) = (o1, M1)"
      using s1 unfolding Adv roi.simps .
    from neg_op_r_step_Advb[OF s1a] have
      M1eq: "M1 = neg_op_r mode proj I n obs dn\<alpha> (dn\<beta> \<union> A) v\<alpha> v\<beta>" and
      o1eq: "o1 = [routput.Adv (neg_settled_o mode proj I obs n dn\<alpha> (dn\<beta> \<union> A)
                                - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>)]" and
      cl1: "claims_of o1 = neg_settled_o mode proj I obs n dn\<alpha> (dn\<beta> \<union> A)
                           - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>" by auto
    from Cons.hyps[OF Cons.prems(1) vo' Cons.prems(3) s2[unfolded M1eq] Cons.prems(5)] obtain v\<beta>2 where
      IHstate: "M2 = neg_op_r mode proj I n obs dn\<alpha> ((dn\<beta> \<union> A) \<union> claims_of os) v\<alpha> v\<beta>2"
        "wf_negi_r I obs ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os}) n v\<alpha> v\<beta>2" and
      IHvo: "rvalid_outputs (neg_settled_o mode proj I obs n dn\<alpha> (dn\<beta> \<union> A)) n o2" and
      IHvd: "{(w, k). routput.Val k w \<in> set o2}
           = neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os})
             - neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>" and
      IHcl: "claims_of o2 = neg_settled_o mode proj I obs n dn\<alpha> ((dn\<beta> \<union> A) \<union> claims_of os)
             - neg_settled_o mode proj I obs n dn\<alpha> (dn\<beta> \<union> A)" by blast
    have sub1: "neg_settled_o mode proj I obs n dn\<alpha> dn\<beta> \<subseteq> neg_settled_o mode proj I obs n dn\<alpha> (dn\<beta> \<union> A)"
      by (intro neg_settled_o_mono) auto
    have sub2: "neg_settled_o mode proj I obs n dn\<alpha> (dn\<beta> \<union> A)
              \<subseteq> neg_settled_o mode proj I obs n dn\<alpha> ((dn\<beta> \<union> A) \<union> claims_of os)"
      by (intro neg_settled_o_mono) auto
    show ?thesis
    proof (intro conjI)
      show "\<exists>v\<beta>'. M = neg_op_r mode proj I n obs dn\<alpha> (dn\<beta> \<union> claims_of (z # os)) v\<alpha> v\<beta>' \<and>
          wf_negi_r I obs ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) n v\<alpha> v\<beta>'"
        using IHstate MM unfolding Adv by (auto simp: claims_of_append Un_assoc)
      have rd: "rout_D (neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>) o1
              = neg_settled_o mode proj I obs n dn\<alpha> (dn\<beta> \<union> A)"
        unfolding o1eq using sub1 by (auto simp: rout_D_conv)
      have vo_o1: "rvalid_outputs (neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>) n o1"
        unfolding o1eq by auto
      show "rvalid_outputs (neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      show "{(w, k). routput.Val k w \<in> set out}
          = neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)})
            - neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
        unfolding OUT Adv using IHvd o1eq by auto
      have "claims_of out = (neg_settled_o mode proj I obs n dn\<alpha> (dn\<beta> \<union> A)
              - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>)
              \<union> (neg_settled_o mode proj I obs n dn\<alpha> ((dn\<beta> \<union> A) \<union> claims_of os)
                 - neg_settled_o mode proj I obs n dn\<alpha> (dn\<beta> \<union> A))"
        unfolding OUT claims_of_append cl1 IHcl by simp
      also have "\<dots> = neg_settled_o mode proj I obs n dn\<alpha> ((dn\<beta> \<union> A) \<union> claims_of os)
                     - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>"
        using sub1 sub2 by blast
      finally show "claims_of out = neg_settled_o mode proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of (z # os))
            - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>"
        unfolding Adv by (simp add: claims_of_append Un_assoc)
    qed
  qed
qed

lemma negsince_op_r_steps_beta:
  "wf_negi_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta> \<Longrightarrow> rvalid_outputs dn\<beta> n o\<beta> \<Longrightarrow> pbnd dn\<alpha> \<Longrightarrow>
   steps (negsince_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (2::2)) o\<beta>) = (out, M) \<Longrightarrow>
   robs_reflects \<pi> obs \<Longrightarrow>
   (\<exists>v\<beta>'. M = negsince_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) v\<alpha> v\<beta>' \<and>
      wf_negi_r I obs ooov\<alpha> (ooov\<beta> \<union> {(v, i). routput.Val i v \<in> set o\<beta>}) n v\<alpha> v\<beta>') \<and>
   rvalid_outputs (since_settled_o proj I obs n dn\<alpha> dn\<beta>) n out \<and>
   {(v, i). routput.Val i v \<in> set out}
     = negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> {(v, i). routput.Val i v \<in> set o\<beta>})
       - negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta> \<and>
   claims_of out = since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)
                   - since_settled_o proj I obs n dn\<alpha> dn\<beta>"
  using neg_op_r_steps_beta[where mode = Temporal.Past]
  by (simp add: negsince_emitted_o_mode negsince_op_r_def)

subsection \<open>Batch capstone over the \<alpha>-channel of the negated Since\<close>

subsection \<open>The alpha-batch and full-batch theorems, once for both modes\<close>

lemma neg_op_r_steps_alpha:
  "wf_negi_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta> \<Longrightarrow> rvalid_outputs dn\<alpha> m o\<alpha> \<Longrightarrow> pbnd dn\<alpha> \<Longrightarrow>
   (\<forall>A. routput.Adv A \<in> set o\<alpha> \<longrightarrow> pbnd A) \<Longrightarrow>
   steps (neg_op_r mode proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (1::2)) o\<alpha>) = (out, M) \<Longrightarrow>
   robs_reflects \<pi> obs \<Longrightarrow>
   (\<exists>v\<alpha>'. M = neg_op_r mode proj I n obs (dn\<alpha> \<union> claims_of o\<alpha>) dn\<beta> v\<alpha>' v\<beta> \<and>
      wf_negi_r I obs (ooov\<alpha> \<union> {(v, i). routput.Val i v \<in> set o\<alpha>}) ooov\<beta> n v\<alpha>' v\<beta>) \<and>
   rvalid_outputs (neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>) n out \<and>
   {(v, i). routput.Val i v \<in> set out}
     = neg_emitted_o mode proj I obs (dn\<alpha> \<union> claims_of o\<alpha>)
         (ooov\<alpha> \<union> {(v, i). routput.Val i v \<in> set o\<alpha>}) ooov\<beta>
       - neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> ooov\<beta> \<and>
   claims_of out = neg_settled_o mode proj I obs n (dn\<alpha> \<union> claims_of o\<alpha>) dn\<beta>
                   - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta> \<and>
   pbnd (dn\<alpha> \<union> claims_of o\<alpha>)"
proof (induct o\<alpha> arbitrary: dn\<alpha> ooov\<alpha> v\<alpha> out M)
  case Nil
  then have "out = []" "M = neg_op_r mode proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>" by simp_all
  then show ?case using Nil.prems(1,3) by auto
next
  case (Cons z os)
  obtain o1 M1 where s1: "step (neg_op_r mode proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (roi (1::2) z) = (o1, M1)"
    by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 (map (roi (1::2)) os) = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (neg_op_r mode proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (1::2)) (z # os))
              = (o1 @ o2, M2)"
    by (simp only: list.map steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" and MM: "M = M2" using Cons.prems(5) decomp by simp_all
  have inv: "set v\<alpha> = ooov\<alpha>" "set v\<beta> = ooov\<beta>"
    using Cons.prems(1) unfolding wf_negi_r_def by auto
  have ln\<beta>: "\<forall>(w, k) \<in> set v\<beta>. length w = n"
    using Cons.prems(1) unfolding wf_negi_r_def by auto
  show ?case
  proof (cases z)
    case (Val i v)
    have hv: "(v, i) \<notin> dn\<alpha>" and vo': "rvalid_outputs dn\<alpha> m os"
      using Cons.prems(2) unfolding Val by auto
    have advs': "\<forall>A. routput.Adv A \<in> set os \<longrightarrow> pbnd A"
      using Cons.prems(4) unfolding Val by auto
    have s1v: "step (neg_op_r mode proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Val 1 i v) = (o1, M1)"
      using s1 unfolding Val roi.simps .
    from neg_op_r_step_Vala[OF s1v] have
      o1eq: "o1 = emit_delta (neg_emitted_o mode proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                    (neg_emitted_o mode proj I obs dn\<alpha> (set ((v, i) # v\<alpha>)) (set v\<beta>))" and
      M1eq: "M1 = neg_op_r mode proj I n obs dn\<alpha> dn\<beta> ((v, i) # v\<alpha>) v\<beta>" and
      cl1: "claims_of o1 = {}" by auto
    have neut: "neg_emitted_o mode proj I obs dn\<alpha> (set ((v, i) # v\<alpha>)) (set v\<beta>)
              = neg_emitted_o mode proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>)"
      using neg_emitted_o_alphaval_neutral[OF hv] by simp
    have o1nil: "o1 = []" unfolding o1eq neut by simp
    have neutS: "neg_emitted_o mode proj I obs dn\<alpha> (insert (v, i) ooov\<alpha>) ooov\<beta>
               = neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
      by (rule neg_emitted_o_alphaval_neutral[OF hv])
    have wf1: "wf_negi_r I obs (insert (v, i) ooov\<alpha>) ooov\<beta> n ((v, i) # v\<alpha>) v\<beta>"
      using Cons.prems(1) unfolding wf_negi_r_def by auto
    from Cons.hyps[OF wf1 vo' Cons.prems(3) advs' s2[unfolded M1eq] Cons.prems(6)] obtain v\<alpha>2 where
      IHstate: "M2 = neg_op_r mode proj I n obs (dn\<alpha> \<union> claims_of os) dn\<beta> v\<alpha>2 v\<beta>"
        "wf_negi_r I obs
           (insert (v, i) ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta> n v\<alpha>2 v\<beta>" and
      IHvo: "rvalid_outputs (neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>) n o2" and
      IHvd: "{(w, k). routput.Val k w \<in> set o2}
           = neg_emitted_o mode proj I obs (dn\<alpha> \<union> claims_of os)
               (insert (v, i) ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta>
             - neg_emitted_o mode proj I obs dn\<alpha> (insert (v, i) ooov\<alpha>) ooov\<beta>" and
      IHcl: "claims_of o2 = neg_settled_o mode proj I obs n (dn\<alpha> \<union> claims_of os) dn\<beta>
             - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>" and
      IHpb: "pbnd (dn\<alpha> \<union> claims_of os)" by blast
    show ?thesis
    proof (intro conjI)
      have setq: "insert (v, i) ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}
                = ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)}" unfolding Val by auto
      show "\<exists>v\<alpha>'. M = neg_op_r mode proj I n obs (dn\<alpha> \<union> claims_of (z # os)) dn\<beta> v\<alpha>' v\<beta> \<and>
          wf_negi_r I obs (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) ooov\<beta> n v\<alpha>' v\<beta>"
        using IHstate MM setq unfolding Val by auto
      show "rvalid_outputs (neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>) n out"
        unfolding OUT o1nil using IHvo by simp
      show "{(w, k). routput.Val k w \<in> set out}
          = neg_emitted_o mode proj I obs (dn\<alpha> \<union> claims_of (z # os))
              (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) ooov\<beta>
            - neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
        unfolding OUT o1nil using IHvd unfolding neutS setq unfolding Val by simp
      show "claims_of out = neg_settled_o mode proj I obs n (dn\<alpha> \<union> claims_of (z # os)) dn\<beta>
            - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>"
        unfolding OUT Val claims_of_append cl1 IHcl by simp
      show "pbnd (dn\<alpha> \<union> claims_of (z # os))" using IHpb unfolding Val by simp
    qed
  next
    case (Adv A)
    have fr: "A \<inter> dn\<alpha> = {}" and vo': "rvalid_outputs (dn\<alpha> \<union> A) m os"
      using Cons.prems(2) unfolding Adv by auto
    have pbA: "pbnd A" and advs': "\<forall>A'. routput.Adv A' \<in> set os \<longrightarrow> pbnd A'"
      using Cons.prems(4) unfolding Adv by auto
    have pb': "pbnd (dn\<alpha> \<union> A)" by (rule pbnd_Un[OF Cons.prems(3) pbA])
    obtain N where N: "\<forall>(a, k) \<in> dn\<alpha> \<union> A. k < N" using pb' unfolding pbnd_def by blast
    have s1a: "step (neg_op_r mode proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Adv 1 A) = (o1, M1)"
      using s1 unfolding Adv roi.simps .
    from neg_op_r_step_Adva[OF s1a] have
      M1eq: "M1 = neg_op_r mode proj I n obs (dn\<alpha> \<union> A) dn\<beta> v\<alpha> v\<beta>" and
      o1eq: "o1 = emit_delta (neg_emitted_o mode proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                    (neg_emitted_o mode proj I obs (dn\<alpha> \<union> A) (set v\<alpha>) (set v\<beta>))
                  @ [routput.Adv (neg_settled_o mode proj I obs n (dn\<alpha> \<union> A) dn\<beta>
                                  - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>)]" and
      cl1: "claims_of o1 = neg_settled_o mode proj I obs n (dn\<alpha> \<union> A) dn\<beta>
                           - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>" by auto
    from Cons.hyps[OF Cons.prems(1) vo' pb' advs' s2[unfolded M1eq] Cons.prems(6)] obtain v\<alpha>2 where
      IHstate: "M2 = neg_op_r mode proj I n obs ((dn\<alpha> \<union> A) \<union> claims_of os) dn\<beta> v\<alpha>2 v\<beta>"
        "wf_negi_r I obs (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta> n v\<alpha>2 v\<beta>" and
      IHvo: "rvalid_outputs (neg_settled_o mode proj I obs n (dn\<alpha> \<union> A) dn\<beta>) n o2" and
      IHvd: "{(w, k). routput.Val k w \<in> set o2}
           = neg_emitted_o mode proj I obs ((dn\<alpha> \<union> A) \<union> claims_of os)
               (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta>
             - neg_emitted_o mode proj I obs (dn\<alpha> \<union> A) ooov\<alpha> ooov\<beta>" and
      IHcl: "claims_of o2 = neg_settled_o mode proj I obs n ((dn\<alpha> \<union> A) \<union> claims_of os) dn\<beta>
             - neg_settled_o mode proj I obs n (dn\<alpha> \<union> A) dn\<beta>" and
      IHpb: "pbnd ((dn\<alpha> \<union> A) \<union> claims_of os)" by blast
    have fin1: "finite (neg_emitted_o mode proj I obs (dn\<alpha> \<union> A) (set v\<alpha>) (set v\<beta>)
                        - neg_emitted_o mode proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))"
      by (rule finite_subset[OF Diff_subset neg_emitted_o_finite[OF N]])
    have o1set: "{(w, k). routput.Val k w \<in> set o1}
               = neg_emitted_o mode proj I obs (dn\<alpha> \<union> A) ooov\<alpha> ooov\<beta>
                 - neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
      unfolding o1eq val_set_append emit_delta_val_set[OF fin1] using inv by auto
    have sub1: "neg_settled_o mode proj I obs n dn\<alpha> dn\<beta> \<subseteq> neg_settled_o mode proj I obs n (dn\<alpha> \<union> A) dn\<beta>"
      by (intro neg_settled_o_mono) auto
    have sub2: "neg_settled_o mode proj I obs n (dn\<alpha> \<union> A) dn\<beta>
              \<subseteq> neg_settled_o mode proj I obs n ((dn\<alpha> \<union> A) \<union> claims_of os) dn\<beta>"
      by (intro neg_settled_o_mono) auto
    have freshV: "\<And>w k. routput.Val k w \<in> set os \<Longrightarrow> (w, k) \<notin> dn\<alpha> \<union> A"
      using rvalid_outputs_val_fresh[OF vo'] by blast
    have e1: "neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>
            \<subseteq> neg_emitted_o mode proj I obs (dn\<alpha> \<union> A) ooov\<alpha> ooov\<beta>"
      by (intro neg_emitted_o_mono_dn) auto
    have e2: "neg_emitted_o mode proj I obs (dn\<alpha> \<union> A) ooov\<alpha> ooov\<beta>
            \<subseteq> neg_emitted_o mode proj I obs ((dn\<alpha> \<union> A) \<union> claims_of os)
                (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta>"
    proof
      fix p assume "p \<in> neg_emitted_o mode proj I obs (dn\<alpha> \<union> A) ooov\<alpha> ooov\<beta>"
      then obtain w i j where p: "p = (w, i)" and q: "neg_ok mode I obs j i" and wit: "(w, j) \<in> ooov\<beta>"
        and ch: "\<forall>k \<in> neg_inner mode j i. (proj w, k) \<in> dn\<alpha> \<union> A \<and> (proj w, k) \<notin> ooov\<alpha>"
        unfolding neg_emitted_o_def by blast
      have ch': "\<forall>k \<in> neg_inner mode j i. (proj w, k) \<in> (dn\<alpha> \<union> A) \<union> claims_of os \<and>
          (proj w, k) \<notin> ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}"
      proof
        fix k assume k: "k \<in> neg_inner mode j i"
        have inD: "(proj w, k) \<in> dn\<alpha> \<union> A" and nv: "(proj w, k) \<notin> ooov\<alpha>" using ch k by auto
        have "(proj w, k) \<notin> {(w, k). routput.Val k w \<in> set os}"
          using freshV inD by fastforce
        then show "(proj w, k) \<in> (dn\<alpha> \<union> A) \<union> claims_of os \<and>
            (proj w, k) \<notin> ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}"
          using inD nv by blast
      qed
      show "p \<in> neg_emitted_o mode proj I obs ((dn\<alpha> \<union> A) \<union> claims_of os)
              (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta>"
        unfolding neg_emitted_o_def p using q wit ch' by blast
    qed
    show ?thesis
    proof (intro conjI)
      show "\<exists>v\<alpha>'. M = neg_op_r mode proj I n obs (dn\<alpha> \<union> claims_of (z # os)) dn\<beta> v\<alpha>' v\<beta> \<and>
          wf_negi_r I obs (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) ooov\<beta> n v\<alpha>' v\<beta>"
        using IHstate MM unfolding Adv by (auto simp: claims_of_append Un_assoc)
      have vo_del: "rvalid_outputs (neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>) n
             (emit_delta (neg_emitted_o mode proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                (neg_emitted_o mode proj I obs (dn\<alpha> \<union> A) (set v\<alpha>) (set v\<beta>)))"
        by (rule rvalid_outputs_all_Val_gen[OF neg_adva_fresh[OF pb' fr ln\<beta> Cons.prems(6)]])
      have vo_o1: "rvalid_outputs (neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>) n o1"
        unfolding o1eq rvalid_outputs_append_iff
        by (auto simp: vo_del rout_D_conv emit_delta_claims)
      have rd: "rout_D (neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>) o1
              = neg_settled_o mode proj I obs n (dn\<alpha> \<union> A) dn\<beta>"
        unfolding rout_D_conv cl1 using sub1 by auto
      show "rvalid_outputs (neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      show "{(w, k). routput.Val k w \<in> set out}
          = neg_emitted_o mode proj I obs (dn\<alpha> \<union> claims_of (z # os))
              (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) ooov\<beta>
            - neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
        unfolding OUT val_set_append o1set IHvd unfolding Adv
        using e1 e2 by (auto simp: claims_of_append Un_assoc)
      have "claims_of out = (neg_settled_o mode proj I obs n (dn\<alpha> \<union> A) dn\<beta>
              - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>)
              \<union> (neg_settled_o mode proj I obs n ((dn\<alpha> \<union> A) \<union> claims_of os) dn\<beta>
                 - neg_settled_o mode proj I obs n (dn\<alpha> \<union> A) dn\<beta>)"
        unfolding OUT claims_of_append cl1 IHcl by simp
      also have "\<dots> = neg_settled_o mode proj I obs n ((dn\<alpha> \<union> A) \<union> claims_of os) dn\<beta>
                     - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>"
        using sub1 sub2 by blast
      finally show "claims_of out = neg_settled_o mode proj I obs n (dn\<alpha> \<union> claims_of (z # os)) dn\<beta>
            - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>"
        unfolding Adv by (simp add: claims_of_append Un_assoc)
      show "pbnd (dn\<alpha> \<union> claims_of (z # os))"
        using IHpb unfolding Adv by (simp add: claims_of_append Un_assoc)
    qed
  qed
qed

lemma neg_op_r_steps_full:
  assumes wf: "wf_negi_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta>"
      and refl: "robs_reflects \<pi> obs"
      and ext: "extend_rt x \<pi> = Some \<pi>'"
      and vo\<beta>: "rvalid_outputs dn\<beta> n o\<beta>"
      and vo\<alpha>: "rvalid_outputs dn\<alpha> m o\<alpha>"
      and pb\<alpha>: "pbnd dn\<alpha>"
      and advs: "\<forall>A. routput.Adv A \<in> set o\<alpha> \<longrightarrow> pbnd A"
      and st: "steps (neg_op_r mode proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                 (rii x @ map (roi (2::2)) o\<beta> @ map (roi (1::2)) o\<alpha>) = (out, M)"
      and obs2: "obs2 = (case x of rpin.TS i t \<Rightarrow> insert_into_obsseq i t obs | _ \<Rightarrow> obs)"
  shows "(\<exists>v\<alpha>' v\<beta>'. M = neg_op_r mode proj I n obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>' v\<beta>' \<and>
      wf_negi_r I obs2 (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
        (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>}) n v\<alpha>' v\<beta>') \<and>
   robs_reflects \<pi>' obs2 \<and>
   rvalid_outputs (neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>) n out \<and>
   {(v, k). routput.Val k v \<in> set out}
     = neg_emitted_o mode proj I obs2 (dn\<alpha> \<union> claims_of o\<alpha>)
         (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
         (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>})
       - neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> ooov\<beta> \<and>
   claims_of out = neg_settled_o mode proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
                 - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta> \<and>
   pbnd (dn\<alpha> \<union> claims_of o\<alpha>)"
proof -
  let ?new\<beta> = "{(v, k). routput.Val k v \<in> set o\<beta>}"
  let ?new\<alpha> = "{(v, k). routput.Val k v \<in> set o\<alpha>}"
  have wfobs: "wf_obs_seq obs" using wf unfolding wf_negi_r_def by blast
  have fresh\<alpha>: "\<And>w k. routput.Val k w \<in> set o\<alpha> \<Longrightarrow> (w, k) \<notin> dn\<alpha>"
    using rvalid_outputs_val_fresh[OF vo\<alpha>] by blast
  have MAIN: "?thesis"
    if riie: "rii x = ([] :: (2, 'a) rinput list)" and refl': "robs_reflects \<pi>' obs"
       and obs2eq: "obs2 = obs"
  proof -
    obtain o1 M1 where s1:
      "steps (neg_op_r mode proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (2::2)) o\<beta>) = (o1, M1)"
      by (metis surj_pair)
    obtain o2 M2 where s2: "steps M1 (map (roi (1::2)) o\<alpha>) = (o2, M2)" by (metis surj_pair)
    have OUT: "out = o1 @ o2" and MM: "M = M2"
      using st riie s1 s2 by (auto simp: steps_append split: prod.splits)
    from neg_op_r_steps_beta[OF wf vo\<beta> pb\<alpha> s1 refl] obtain v\<beta>2 where
      B1: "M1 = neg_op_r mode proj I n obs dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) v\<alpha> v\<beta>2"
        "wf_negi_r I obs ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>) n v\<alpha> v\<beta>2" and
      B2: "rvalid_outputs (neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>) n o1" and
      B3: "{(v, k). routput.Val k v \<in> set o1}
         = neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)
           - neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>" and
      B4: "claims_of o1 = neg_settled_o mode proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)
         - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>" by blast
    from neg_op_r_steps_alpha[OF B1(2) vo\<alpha> pb\<alpha> advs s2[unfolded B1(1)] refl] obtain v\<alpha>2 where
      A1: "M2 = neg_op_r mode proj I n obs (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>2 v\<beta>2"
        "wf_negi_r I obs (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>) n v\<alpha>2 v\<beta>2" and
      A2: "rvalid_outputs (neg_settled_o mode proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)) n o2" and
      A3: "{(v, k). routput.Val k v \<in> set o2}
         = neg_emitted_o mode proj I obs (dn\<alpha> \<union> claims_of o\<alpha>) (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)
           - neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)" and
      A4: "claims_of o2 = neg_settled_o mode proj I obs n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
         - neg_settled_o mode proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)" and
      A5: "pbnd (dn\<alpha> \<union> claims_of o\<alpha>)" by blast
    have sub1: "neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>
              \<subseteq> neg_settled_o mode proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)"
      by (intro neg_settled_o_mono) auto
    have sub2: "neg_settled_o mode proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)
              \<subseteq> neg_settled_o mode proj I obs n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)"
      by (intro neg_settled_o_mono) auto
    have e01: "neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>
             \<subseteq> neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)"
      by (intro neg_emitted_o_mono_\<beta>) auto
    have e12: "neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)
             \<subseteq> neg_emitted_o mode proj I obs (dn\<alpha> \<union> claims_of o\<alpha>) (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)"
    proof
      fix p assume "p \<in> neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)"
      then obtain w i j where p: "p = (w, i)" and q: "neg_ok mode I obs j i" and wit: "(w, j) \<in> ooov\<beta> \<union> ?new\<beta>"
        and ch: "\<forall>k \<in> neg_inner mode j i. (proj w, k) \<in> dn\<alpha> \<and> (proj w, k) \<notin> ooov\<alpha>"
        unfolding neg_emitted_o_def by blast
      have ch': "\<forall>k \<in> neg_inner mode j i. (proj w, k) \<in> dn\<alpha> \<union> claims_of o\<alpha> \<and>
          (proj w, k) \<notin> ooov\<alpha> \<union> ?new\<alpha>"
      proof
        fix k assume k: "k \<in> neg_inner mode j i"
        have inD: "(proj w, k) \<in> dn\<alpha>" and nv: "(proj w, k) \<notin> ooov\<alpha>" using ch k by auto
        have "(proj w, k) \<notin> ?new\<alpha>" using fresh\<alpha> inD by fastforce
        then show "(proj w, k) \<in> dn\<alpha> \<union> claims_of o\<alpha> \<and> (proj w, k) \<notin> ooov\<alpha> \<union> ?new\<alpha>"
          using inD nv by blast
      qed
      show "p \<in> neg_emitted_o mode proj I obs (dn\<alpha> \<union> claims_of o\<alpha>) (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)"
        unfolding neg_emitted_o_def p using q wit ch' by blast
    qed
    show ?thesis
    proof (intro conjI)
      show "\<exists>v\<alpha>' v\<beta>'. M = neg_op_r mode proj I n obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>' v\<beta>' \<and>
          wf_negi_r I obs2 (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>) n v\<alpha>' v\<beta>'"
        using A1 MM obs2eq by auto
      show "robs_reflects \<pi>' obs2" using refl' obs2eq by simp
      have rd: "rout_D (neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>) o1
              = neg_settled_o mode proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)"
        unfolding rout_D_conv B4 using sub1 by auto
      show "rvalid_outputs (neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using B2 A2 by simp
      show "{(v, k). routput.Val k v \<in> set out}
          = neg_emitted_o mode proj I obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)
            - neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
        unfolding OUT val_set_append B3 A3 obs2eq using e01 e12 by blast
      have "claims_of out = (neg_settled_o mode proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)
              - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>)
            \<union> (neg_settled_o mode proj I obs n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
              - neg_settled_o mode proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>))"
        unfolding OUT claims_of_append B4 A4 by simp
      also have "\<dots> = neg_settled_o mode proj I obs n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
              - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>"
        using sub1 sub2 by blast
      finally show "claims_of out
          = neg_settled_o mode proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
            - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>" unfolding obs2eq .
      show "pbnd (dn\<alpha> \<union> claims_of o\<alpha>)" by (rule A5)
    qed
  qed
  show ?thesis
  proof (cases x)
    case (Val p i v)
    have e: "extend_rt (rpin.Val p i v) \<pi> = Some \<pi>'" using ext Val by simp
    show ?thesis using MAIN[OF _ robs_reflects_Val[OF refl e]] Val obs2 by simp
  next
    case (Adv A)
    have e: "extend_rt (rpin.Adv A) \<pi> = Some \<pi>'" using ext Adv by simp
    show ?thesis using MAIN[OF _ robs_reflects_Adv[OF refl e]] Adv obs2 by simp
  next
    case (TS i t)
    let ?obs' = "insert_into_obsseq i t obs"
    have extTS: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'" using ext TS by simp
    have obs2': "obs2 = ?obs'" using obs2 TS by simp
    have refl': "robs_reflects \<pi>' ?obs'" by (rule robs_reflects_TS[OF refl wfobs extTS])
    obtain o0 M0 where s0: "step (neg_op_r mode proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.TS i t) = (o0, M0)"
      by (metis surj_pair)
    obtain o1 M1 where s1: "steps M0 (map (roi (2::2)) o\<beta>) = (o1, M1)" by (metis surj_pair)
    obtain o2 M2 where s2: "steps M1 (map (roi (1::2)) o\<alpha>) = (o2, M2)" by (metis surj_pair)
    have riiTS: "rii x = [rinput.TS i t]" unfolding TS by simp
    have s\<beta>\<alpha>: "steps M0 (map (roi (2::2)) o\<beta> @ map (roi (1::2)) o\<alpha>) = (o1 @ o2, M2)"
      by (simp add: steps_append s1 s2)
    have stfull: "steps (neg_op_r mode proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
        (rii x @ map (roi (2::2)) o\<beta> @ map (roi (1::2)) o\<alpha>) = (o0 @ (o1 @ o2), M2)"
      unfolding riiTS
      by (simp only: append_Cons append_Nil steps_Cons Let_def prod.case s0 s\<beta>\<alpha>)
    have OUT: "out = o0 @ o1 @ o2" and MM: "M = M2"
      using st stfull by auto
    have ln\<beta>: "\<forall>(w, k) \<in> set v\<beta>. length w = n" using wf unfolding wf_negi_r_def by auto
    from neg_op_r_step_TS[OF s0] have
      M0eq: "M0 = neg_op_r mode proj I n ?obs' dn\<alpha> dn\<beta> v\<alpha> v\<beta>" and
      o0eq: "o0 = emit_delta (neg_emitted_o mode proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
               (neg_emitted_o mode proj I ?obs' dn\<alpha> (set v\<alpha>) (set v\<beta>))
             @ [routput.Adv (neg_settled_o mode proj I ?obs' n dn\<alpha> dn\<beta>
                             - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>)]" and
      cl0: "claims_of o0 = neg_settled_o mode proj I ?obs' n dn\<alpha> dn\<beta>
                           - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>" by auto
    have wf': "wf_negi_r I ?obs' ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta>" by (rule wf_negi_r_TS[OF wf refl extTS])
    from neg_op_r_steps_beta[OF wf' vo\<beta> pb\<alpha> s1[unfolded M0eq] refl'] obtain v\<beta>2 where
      B1: "M1 = neg_op_r mode proj I n ?obs' dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) v\<alpha> v\<beta>2"
        "wf_negi_r I ?obs' ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>) n v\<alpha> v\<beta>2" and
      B2: "rvalid_outputs (neg_settled_o mode proj I ?obs' n dn\<alpha> dn\<beta>) n o1" and
      B3: "{(v, k). routput.Val k v \<in> set o1}
         = neg_emitted_o mode proj I ?obs' dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)
           - neg_emitted_o mode proj I ?obs' dn\<alpha> ooov\<alpha> ooov\<beta>" and
      B4: "claims_of o1 = neg_settled_o mode proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)
         - neg_settled_o mode proj I ?obs' n dn\<alpha> dn\<beta>" by blast
    from neg_op_r_steps_alpha[OF B1(2) vo\<alpha> pb\<alpha> advs s2[unfolded B1(1)] refl'] obtain v\<alpha>2 where
      A1: "M2 = neg_op_r mode proj I n ?obs' (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>2 v\<beta>2"
        "wf_negi_r I ?obs' (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>) n v\<alpha>2 v\<beta>2" and
      A2: "rvalid_outputs (neg_settled_o mode proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)) n o2" and
      A3: "{(v, k). routput.Val k v \<in> set o2}
         = neg_emitted_o mode proj I ?obs' (dn\<alpha> \<union> claims_of o\<alpha>) (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)
           - neg_emitted_o mode proj I ?obs' dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)" and
      A4: "claims_of o2 = neg_settled_o mode proj I ?obs' n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
         - neg_settled_o mode proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)" and
      A5: "pbnd (dn\<alpha> \<union> claims_of o\<alpha>)" by blast
    have smono: "neg_settled_o mode proj I obs n dn\<alpha> dn\<beta> \<subseteq> neg_settled_o mode proj I ?obs' n dn\<alpha> dn\<beta>"
      unfolding neg_settled_o_rt[OF refl] neg_settled_o_rt[OF refl']
      by (rule neg_settled_rextends[OF extend_rt_rextends[OF extTS]])
    have sub1: "neg_settled_o mode proj I ?obs' n dn\<alpha> dn\<beta>
              \<subseteq> neg_settled_o mode proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)"
      by (intro neg_settled_o_mono) auto
    have sub2: "neg_settled_o mode proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)
              \<subseteq> neg_settled_o mode proj I ?obs' n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)"
      by (intro neg_settled_o_mono) auto
    have qm: "\<And>j k. tp_qualifies I obs j k \<Longrightarrow> tp_qualifies I ?obs' j k"
      using tp_qualifies_TS_mono[OF refl wfobs extTS] by blast
    have e0: "neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>
            \<subseteq> neg_emitted_o mode proj I ?obs' dn\<alpha> ooov\<alpha> ooov\<beta>"
      by (rule neg_emitted_o_obs_mono[OF qm])
    have e01: "neg_emitted_o mode proj I ?obs' dn\<alpha> ooov\<alpha> ooov\<beta>
             \<subseteq> neg_emitted_o mode proj I ?obs' dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)"
      by (intro neg_emitted_o_mono_\<beta>) auto
    have e12: "neg_emitted_o mode proj I ?obs' dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)
             \<subseteq> neg_emitted_o mode proj I ?obs' (dn\<alpha> \<union> claims_of o\<alpha>) (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)"
    proof
      fix p assume "p \<in> neg_emitted_o mode proj I ?obs' dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)"
      then obtain w i' j where p: "p = (w, i')" and q: "neg_ok mode I ?obs' j i'" and wit: "(w, j) \<in> ooov\<beta> \<union> ?new\<beta>"
        and ch: "\<forall>k \<in> neg_inner mode j i'. (proj w, k) \<in> dn\<alpha> \<and> (proj w, k) \<notin> ooov\<alpha>"
        unfolding neg_emitted_o_def by blast
      have ch': "\<forall>k \<in> neg_inner mode j i'. (proj w, k) \<in> dn\<alpha> \<union> claims_of o\<alpha> \<and>
          (proj w, k) \<notin> ooov\<alpha> \<union> ?new\<alpha>"
      proof
        fix k assume k: "k \<in> neg_inner mode j i'"
        have inD: "(proj w, k) \<in> dn\<alpha>" and nv: "(proj w, k) \<notin> ooov\<alpha>" using ch k by auto
        have "(proj w, k) \<notin> ?new\<alpha>" using fresh\<alpha> inD by fastforce
        then show "(proj w, k) \<in> dn\<alpha> \<union> claims_of o\<alpha> \<and> (proj w, k) \<notin> ooov\<alpha> \<union> ?new\<alpha>"
          using inD nv by blast
      qed
      show "p \<in> neg_emitted_o mode proj I ?obs' (dn\<alpha> \<union> claims_of o\<alpha>) (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)"
        unfolding neg_emitted_o_def p using q wit ch' by blast
    qed
    have inv: "set v\<alpha> = ooov\<alpha>" "set v\<beta> = ooov\<beta>"
      using wf unfolding wf_negi_r_def by auto
    obtain N where N: "\<forall>(a, k) \<in> dn\<alpha>. k < N" using pb\<alpha> unfolding pbnd_def by blast
    have fin0: "finite (neg_emitted_o mode proj I ?obs' dn\<alpha> (set v\<alpha>) (set v\<beta>)
                        - neg_emitted_o mode proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))"
      by (rule finite_subset[OF Diff_subset neg_emitted_o_finite[OF N]])
    show ?thesis
    proof (intro conjI)
      show "\<exists>v\<alpha>' v\<beta>'. M = neg_op_r mode proj I n obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>' v\<beta>' \<and>
          wf_negi_r I obs2 (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>) n v\<alpha>' v\<beta>'"
        using A1 MM obs2' by auto
      show "robs_reflects \<pi>' obs2" using refl' obs2' by simp
      have vo_ts: "rvalid_outputs (neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>) n
                     (emit_delta (neg_emitted_o mode proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                       (neg_emitted_o mode proj I ?obs' dn\<alpha> (set v\<alpha>) (set v\<beta>)))"
        by (rule rvalid_outputs_all_Val_gen[OF neg_ts_fresh[OF refl wfobs extTS pb\<alpha> ln\<beta>]])
      have vo_o0: "rvalid_outputs (neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>) n o0"
        unfolding o0eq rvalid_outputs_append_iff
        by (auto simp: vo_ts rout_D_conv emit_delta_claims)
      have rd0: "rout_D (neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>) o0
               = neg_settled_o mode proj I ?obs' n dn\<alpha> dn\<beta>"
        unfolding rout_D_conv cl0 using smono by auto
      have rd1: "rout_D (neg_settled_o mode proj I ?obs' n dn\<alpha> dn\<beta>) o1
               = neg_settled_o mode proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)"
        unfolding rout_D_conv B4 using sub1 by auto
      show "rvalid_outputs (neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>) n out"
        unfolding OUT rvalid_outputs_append_iff rd0 rd1 using vo_o0 B2 A2 by simp
      have o0set: "{(v, k). routput.Val k v \<in> set o0}
                 = neg_emitted_o mode proj I ?obs' dn\<alpha> ooov\<alpha> ooov\<beta>
                   - neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
        unfolding o0eq val_set_append emit_delta_val_set[OF fin0] using inv by auto
      show "{(v, k). routput.Val k v \<in> set out}
          = neg_emitted_o mode proj I obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)
            - neg_emitted_o mode proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
        unfolding OUT val_set_append o0set B3 A3 obs2' using e0 e01 e12 by blast
      have "claims_of out = (neg_settled_o mode proj I ?obs' n dn\<alpha> dn\<beta>
            - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>)
            \<union> ((neg_settled_o mode proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)
                - neg_settled_o mode proj I ?obs' n dn\<alpha> dn\<beta>)
            \<union> (neg_settled_o mode proj I ?obs' n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
               - neg_settled_o mode proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)))"
        unfolding OUT claims_of_append cl0 B4 A4 by (simp add: emit_delta_claims)
      also have "\<dots> = neg_settled_o mode proj I ?obs' n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
                     - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>"
        using smono sub1 sub2 by blast
      finally show "claims_of out
          = neg_settled_o mode proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
            - neg_settled_o mode proj I obs n dn\<alpha> dn\<beta>" unfolding obs2' .
      show "pbnd (dn\<alpha> \<union> claims_of o\<alpha>)" by (rule A5)
    qed
  qed
qed

lemma negsince_op_r_steps_alpha:
  "wf_negi_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta> \<Longrightarrow> rvalid_outputs dn\<alpha> m o\<alpha> \<Longrightarrow> pbnd dn\<alpha> \<Longrightarrow>
   (\<forall>A. routput.Adv A \<in> set o\<alpha> \<longrightarrow> pbnd A) \<Longrightarrow>
   steps (negsince_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (1::2)) o\<alpha>) = (out, M) \<Longrightarrow>
   robs_reflects \<pi> obs \<Longrightarrow>
   (\<exists>v\<alpha>'. M = negsince_op_r proj I n obs (dn\<alpha> \<union> claims_of o\<alpha>) dn\<beta> v\<alpha>' v\<beta> \<and>
      wf_negi_r I obs (ooov\<alpha> \<union> {(v, i). routput.Val i v \<in> set o\<alpha>}) ooov\<beta> n v\<alpha>' v\<beta>) \<and>
   rvalid_outputs (since_settled_o proj I obs n dn\<alpha> dn\<beta>) n out \<and>
   {(v, i). routput.Val i v \<in> set out}
     = negsince_emitted_o proj I obs (dn\<alpha> \<union> claims_of o\<alpha>)
         (ooov\<alpha> \<union> {(v, i). routput.Val i v \<in> set o\<alpha>}) ooov\<beta>
       - negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta> \<and>
   claims_of out = since_settled_o proj I obs n (dn\<alpha> \<union> claims_of o\<alpha>) dn\<beta>
                   - since_settled_o proj I obs n dn\<alpha> dn\<beta> \<and>
   pbnd (dn\<alpha> \<union> claims_of o\<alpha>)"
  using neg_op_r_steps_alpha[where mode = Temporal.Past]
  by (simp add: negsince_emitted_o_mode negsince_op_r_def)

subsection \<open>The full negated-Since composite: prefix, \<beta>-batch, \<alpha>-batch\<close>

lemma negsince_op_r_steps_full:
  assumes wf: "wf_negi_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta>"
      and refl: "robs_reflects \<pi> obs"
      and ext: "extend_rt x \<pi> = Some \<pi>'"
      and vo\<beta>: "rvalid_outputs dn\<beta> n o\<beta>"
      and vo\<alpha>: "rvalid_outputs dn\<alpha> m o\<alpha>"
      and pb\<alpha>: "pbnd dn\<alpha>"
      and advs: "\<forall>A. routput.Adv A \<in> set o\<alpha> \<longrightarrow> pbnd A"
      and st: "steps (negsince_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                 (rii x @ map (roi (2::2)) o\<beta> @ map (roi (1::2)) o\<alpha>) = (out, M)"
      and obs2: "obs2 = (case x of rpin.TS i t \<Rightarrow> insert_into_obsseq i t obs | _ \<Rightarrow> obs)"
  shows "(\<exists>v\<alpha>' v\<beta>'. M = negsince_op_r proj I n obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>' v\<beta>' \<and>
      wf_negi_r I obs2 (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
        (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>}) n v\<alpha>' v\<beta>') \<and>
   robs_reflects \<pi>' obs2 \<and>
   rvalid_outputs (since_settled_o proj I obs n dn\<alpha> dn\<beta>) n out \<and>
   {(v, k). routput.Val k v \<in> set out}
     = negsince_emitted_o proj I obs2 (dn\<alpha> \<union> claims_of o\<alpha>)
         (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
         (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>})
       - negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta> \<and>
   claims_of out = since_settled_o proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
                 - since_settled_o proj I obs n dn\<alpha> dn\<beta> \<and>
   pbnd (dn\<alpha> \<union> claims_of o\<alpha>)"
  using neg_op_r_steps_full[where mode = Temporal.Past,
          OF wf refl ext vo\<beta> vo\<alpha> pb\<alpha> advs st[unfolded negsince_op_r_def] obs2]
  by (simp add: negsince_emitted_o_mode negsince_op_r_def)

subsection \<open>Batch capstone over the \<beta>-channel of the negated Until\<close>

lemma neguntil_op_r_steps_beta:
  "wf_negi_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta> \<Longrightarrow> rvalid_outputs dn\<beta> n o\<beta> \<Longrightarrow> pbnd dn\<alpha> \<Longrightarrow>
   steps (neguntil_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (2::2)) o\<beta>) = (out, M) \<Longrightarrow>
   robs_reflects \<pi> obs \<Longrightarrow>
   (\<exists>v\<beta>'. M = neguntil_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) v\<alpha> v\<beta>' \<and>
      wf_negi_r I obs ooov\<alpha> (ooov\<beta> \<union> {(v, i). routput.Val i v \<in> set o\<beta>}) n v\<alpha> v\<beta>') \<and>
   rvalid_outputs (until_settled_o proj I obs n dn\<alpha> dn\<beta>) n out \<and>
   {(v, i). routput.Val i v \<in> set out}
     = neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> {(v, i). routput.Val i v \<in> set o\<beta>})
       - neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta> \<and>
   claims_of out = until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)
                   - until_settled_o proj I obs n dn\<alpha> dn\<beta>"
  using neg_op_r_steps_beta[where mode = Temporal.Future]
  by (simp add: neguntil_emitted_o_mode neguntil_op_r_def)

subsection \<open>Batch capstone over the \<alpha>-channel of the negated Until\<close>

lemma neguntil_op_r_steps_alpha:
  "wf_negi_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta> \<Longrightarrow> rvalid_outputs dn\<alpha> m o\<alpha> \<Longrightarrow> pbnd dn\<alpha> \<Longrightarrow>
   (\<forall>A. routput.Adv A \<in> set o\<alpha> \<longrightarrow> pbnd A) \<Longrightarrow>
   steps (neguntil_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (1::2)) o\<alpha>) = (out, M) \<Longrightarrow>
   robs_reflects \<pi> obs \<Longrightarrow>
   (\<exists>v\<alpha>'. M = neguntil_op_r proj I n obs (dn\<alpha> \<union> claims_of o\<alpha>) dn\<beta> v\<alpha>' v\<beta> \<and>
      wf_negi_r I obs (ooov\<alpha> \<union> {(v, i). routput.Val i v \<in> set o\<alpha>}) ooov\<beta> n v\<alpha>' v\<beta>) \<and>
   rvalid_outputs (until_settled_o proj I obs n dn\<alpha> dn\<beta>) n out \<and>
   {(v, i). routput.Val i v \<in> set out}
     = neguntil_emitted_o proj I obs (dn\<alpha> \<union> claims_of o\<alpha>)
         (ooov\<alpha> \<union> {(v, i). routput.Val i v \<in> set o\<alpha>}) ooov\<beta>
       - neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta> \<and>
   claims_of out = until_settled_o proj I obs n (dn\<alpha> \<union> claims_of o\<alpha>) dn\<beta>
                   - until_settled_o proj I obs n dn\<alpha> dn\<beta> \<and>
   pbnd (dn\<alpha> \<union> claims_of o\<alpha>)"
  using neg_op_r_steps_alpha[where mode = Temporal.Future]
  by (simp add: neguntil_emitted_o_mode neguntil_op_r_def)

subsection \<open>The full negated-Until composite: prefix, \<beta>-batch, \<alpha>-batch\<close>

lemma neguntil_op_r_steps_full:
  assumes wf: "wf_negi_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta>"
      and refl: "robs_reflects \<pi> obs"
      and ext: "extend_rt x \<pi> = Some \<pi>'"
      and vo\<beta>: "rvalid_outputs dn\<beta> n o\<beta>"
      and vo\<alpha>: "rvalid_outputs dn\<alpha> m o\<alpha>"
      and pb\<alpha>: "pbnd dn\<alpha>"
      and advs: "\<forall>A. routput.Adv A \<in> set o\<alpha> \<longrightarrow> pbnd A"
      and st: "steps (neguntil_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                 (rii x @ map (roi (2::2)) o\<beta> @ map (roi (1::2)) o\<alpha>) = (out, M)"
      and obs2: "obs2 = (case x of rpin.TS i t \<Rightarrow> insert_into_obsseq i t obs | _ \<Rightarrow> obs)"
  shows "(\<exists>v\<alpha>' v\<beta>'. M = neguntil_op_r proj I n obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>' v\<beta>' \<and>
      wf_negi_r I obs2 (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
        (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>}) n v\<alpha>' v\<beta>') \<and>
   robs_reflects \<pi>' obs2 \<and>
   rvalid_outputs (until_settled_o proj I obs n dn\<alpha> dn\<beta>) n out \<and>
   {(v, k). routput.Val k v \<in> set out}
     = neguntil_emitted_o proj I obs2 (dn\<alpha> \<union> claims_of o\<alpha>)
         (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
         (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>})
       - neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta> \<and>
   claims_of out = until_settled_o proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
                 - until_settled_o proj I obs n dn\<alpha> dn\<beta> \<and>
   pbnd (dn\<alpha> \<union> claims_of o\<alpha>)"
  using neg_op_r_steps_full[where mode = Temporal.Future,
          OF wf refl ext vo\<beta> vo\<alpha> pb\<alpha> advs st[unfolded neguntil_op_r_def] obs2]
  by (simp add: neguntil_emitted_o_mode neguntil_op_r_def)

end
