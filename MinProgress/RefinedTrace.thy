theory RefinedTrace
  imports "MFOTL_Monitor.Trace" "MFOTL_Monitor.Interval"
begin

text \<open>Refined traces and the properties of them the correctness theorem uses.  Nothing here
  mentions formulas.\<close>

section \<open>Refined traces\<close>

text \<open>A refined trace lists time-points.  Each carries the facts received for it and possibly its
  time-stamp.  The trace also carries a settled set of pairs of a fact and a time-point, those
  at which the data decides whether the fact occurs.  Known time-stamps are sorted, and no
  pair beyond the listed time-points is settled.\<close>

typedef 'a rtrace =
  "{(tps :: ('a set \<times> nat option) list, st :: ('a \<times> nat) set).
     sorted (map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) tps)) \<and>
     (\<forall>i x. length tps \<le> i \<longrightarrow> (x, i) \<notin> st)}"
  by (rule exI[of _ "([], {})"]) auto

setup_lifting type_definition_rtrace

lift_definition rlength :: "'a rtrace \<Rightarrow> nat" is "\<lambda>(tps, _). length tps" .

lift_definition r\<Gamma> :: "'a rtrace \<Rightarrow> nat \<Rightarrow> 'a set" is
  "\<lambda>(tps, _) i. if i < length tps then fst (tps ! i) else {}" .

lift_definition r\<tau> :: "'a rtrace \<Rightarrow> nat \<Rightarrow> nat option" is
  "\<lambda>(tps, _) i. if i < length tps then snd (tps ! i) else None" .

lift_definition rsettled :: "'a rtrace \<Rightarrow> ('a \<times> nat) set" is "\<lambda>(_, st). st" .

section \<open>Embedding into a complete trace\<close>

text \<open>A refined trace embeds into a complete trace when the two agree on every known time-stamp,
  every fact of the refined trace occurs in the complete trace, and every settled fact that
  occurs in the complete trace is a fact of the refined trace.\<close>

definition rembed :: "'a rtrace \<Rightarrow> 'a trace \<Rightarrow> bool" where
  "rembed \<pi> \<sigma> \<longleftrightarrow> (\<forall>i.
     (case r\<tau> \<pi> i of None \<Rightarrow> True | Some t \<Rightarrow> t = \<tau> \<sigma> i) \<and>
     r\<Gamma> \<pi> i \<subseteq> \<Gamma> \<sigma> i \<and>
     (\<forall>x. (x, i) \<in> rsettled \<pi> \<longrightarrow> x \<in> \<Gamma> \<sigma> i \<longrightarrow> x \<in> r\<Gamma> \<pi> i))"

lemma r\<Gamma>_rembed: "x \<in> r\<Gamma> \<pi> i \<Longrightarrow> rembed \<pi> \<sigma> \<Longrightarrow> x \<in> \<Gamma> \<sigma> i"
  unfolding rembed_def by blast

lemma rsettled_rembed:
  "(x, i) \<in> rsettled \<pi> \<Longrightarrow> x \<in> \<Gamma> \<sigma> i \<Longrightarrow> rembed \<pi> \<sigma> \<Longrightarrow> x \<in> r\<Gamma> \<pi> i"
  unfolding rembed_def by blast

lemma r\<tau>_rembed: "r\<tau> \<pi> i = Some t \<Longrightarrow> rembed \<pi> \<sigma> \<Longrightarrow> \<tau> \<sigma> i = t"
  unfolding rembed_def by (auto split: option.splits)

section \<open>Time-stamp bounds\<close>

text \<open>The greatest known time-stamp at or below a time-point and the least at or above it bound the
  time-stamp every completion assigns there.  At a time-point with a known time-stamp both
  bounds are that time-stamp, so a condition quantified over the admissible time-stamps
  reduces to the one the completion assigns.\<close>

definition rlower :: "'a rtrace \<Rightarrow> nat \<Rightarrow> nat" where
  "rlower \<pi> tp = Max (insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> tp})))"

definition rupper :: "'a rtrace \<Rightarrow> nat \<Rightarrow> enat" where
  "rupper \<pi> tp = Min (insert \<infinity> (enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> tp \<and> x < rlength \<pi>}))))"

lemma rembed_rlower_le:
  assumes emb: "rembed \<pi> \<sigma>"
  shows "rlower \<pi> i \<le> \<tau> \<sigma> i"
proof -
  have fin: "finite (Option.these (r\<tau> \<pi> ` {x. x \<le> i}))" by (simp add: Option.these_def)
  have bound: "t \<le> \<tau> \<sigma> i" if "t \<in> Option.these (r\<tau> \<pi> ` {x. x \<le> i})" for t
  proof -
    from that obtain k where k: "k \<le> i" and kt: "r\<tau> \<pi> k = Some t"
      by (auto simp: Option.these_def)
    have tk: "\<tau> \<sigma> k = t" using kt emb by (rule r\<tau>_rembed)
    have "\<tau> \<sigma> k \<le> \<tau> \<sigma> i" using k by simp
    thus ?thesis using tk by simp
  qed
  show ?thesis unfolding rlower_def using fin bound by (subst Max_le_iff) auto
qed

lemma rembed_le_rupper:
  assumes emb: "rembed \<pi> \<sigma>"
  shows "enat (\<tau> \<sigma> i) \<le> rupper \<pi> i"
proof -
  have "{x. i \<le> x \<and> x < rlength \<pi>} = {i ..< rlength \<pi>}" by auto
  hence fin: "finite (enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> i \<and> x < rlength \<pi>})))"
    by (simp add: Option.these_def)
  have bound: "enat (\<tau> \<sigma> i) \<le> t"
    if "t \<in> enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> i \<and> x < rlength \<pi>}))" for t
  proof -
    from that obtain k u where k: "i \<le> k" and ku: "r\<tau> \<pi> k = Some u" and tu: "t = enat u"
      by (auto simp: Option.these_def)
    have uk: "\<tau> \<sigma> k = u" using ku emb by (rule r\<tau>_rembed)
    have "\<tau> \<sigma> i \<le> \<tau> \<sigma> k" using k by simp
    thus ?thesis using uk tu by simp
  qed
  show ?thesis unfolding rupper_def using fin bound by (subst Min_ge_iff) auto
qed

lemma rembed_rlower_eq:
  assumes t: "r\<tau> \<pi> i = Some u" and emb: "rembed \<pi> \<sigma>"
  shows "rlower \<pi> i = \<tau> \<sigma> i"
proof -
  have tu: "\<tau> \<sigma> i = u" using t emb by (rule r\<tau>_rembed)
  have fin: "finite (insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> i})))"
    by (simp add: Option.these_def)
  have mem: "u \<in> insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> i}))"
    using t by (force simp: Option.these_def)
  have "u \<le> rlower \<pi> i" unfolding rlower_def using fin mem by (rule Max_ge)
  moreover have "rlower \<pi> i \<le> \<tau> \<sigma> i" using emb by (rule rembed_rlower_le)
  ultimately show ?thesis using tu by simp
qed

lemma rembed_rupper_eq:
  assumes t: "r\<tau> \<pi> i = Some u" and emb: "rembed \<pi> \<sigma>" and len: "i < rlength \<pi>"
  shows "rupper \<pi> i = enat (\<tau> \<sigma> i)"
proof -
  have tu: "\<tau> \<sigma> i = u" using t emb by (rule r\<tau>_rembed)
  have "{x. i \<le> x \<and> x < rlength \<pi>} = {i ..< rlength \<pi>}" by auto
  hence fin: "finite (insert \<infinity> (enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> i \<and> x < rlength \<pi>}))))"
    by (simp add: Option.these_def)
  have mem: "enat u \<in> insert \<infinity> (enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> i \<and> x < rlength \<pi>})))"
    using t len by (force simp: Option.these_def)
  have "rupper \<pi> i \<le> enat u" unfolding rupper_def using fin mem by (rule Min_le)
  moreover have "enat (\<tau> \<sigma> i) \<le> rupper \<pi> i" using emb by (rule rembed_le_rupper)
  ultimately show ?thesis using tu by simp
qed

lemma r\<tau>_rlength: "r\<tau> \<pi> i \<noteq> None \<Longrightarrow> i < rlength \<pi>"
  by transfer (auto split: if_splits)

lemma rts_cond_collapse:
  assumes i: "r\<tau> \<pi> i \<noteq> None" and j: "r\<tau> \<pi> j \<noteq> None" and emb: "rembed \<pi> \<sigma>"
      and mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I"
  shows "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t - t') I"
proof -
  obtain u where u: "r\<tau> \<pi> i = Some u" using i by auto
  obtain w where w: "r\<tau> \<pi> j = Some w" using j by auto
  have li: "rlower \<pi> i = \<tau> \<sigma> i" using u emb by (rule rembed_rlower_eq)
  have ui: "rupper \<pi> i = enat (\<tau> \<sigma> i)"
    using u emb r\<tau>_rlength[OF i] by (rule rembed_rupper_eq)
  have lj: "rlower \<pi> j = \<tau> \<sigma> j" using w emb by (rule rembed_rlower_eq)
  have uj: "rupper \<pi> j = enat (\<tau> \<sigma> j)"
    using w emb r\<tau>_rlength[OF j] by (rule rembed_rupper_eq)
  show ?thesis
  proof (intro allI impI)
    fix t t'
    assume "rlower \<pi> i \<le> t" and "enat t \<le> rupper \<pi> i"
       and "rlower \<pi> j \<le> t'" and "enat t' \<le> rupper \<pi> j"
    hence "\<tau> \<sigma> i \<le> t" and "enat t \<le> enat (\<tau> \<sigma> i)"
      and "\<tau> \<sigma> j \<le> t'" and "enat t' \<le> enat (\<tau> \<sigma> j)"
      using li ui lj uj by simp_all
    hence "t = \<tau> \<sigma> i" and "t' = \<tau> \<sigma> j" by simp_all
    thus "mem (t - t') I" using mem by simp
  qed
qed

lemma rts_cond_collapse_fut:
  assumes i: "r\<tau> \<pi> i \<noteq> None" and j: "r\<tau> \<pi> j \<noteq> None" and emb: "rembed \<pi> \<sigma>"
      and mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I"
  shows "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t' - t) I"
proof -
  obtain u where u: "r\<tau> \<pi> i = Some u" using i by auto
  obtain w where w: "r\<tau> \<pi> j = Some w" using j by auto
  have li: "rlower \<pi> i = \<tau> \<sigma> i" using u emb by (rule rembed_rlower_eq)
  have ui: "rupper \<pi> i = enat (\<tau> \<sigma> i)"
    using u emb r\<tau>_rlength[OF i] by (rule rembed_rupper_eq)
  have lj: "rlower \<pi> j = \<tau> \<sigma> j" using w emb by (rule rembed_rlower_eq)
  have uj: "rupper \<pi> j = enat (\<tau> \<sigma> j)"
    using w emb r\<tau>_rlength[OF j] by (rule rembed_rupper_eq)
  show ?thesis
  proof (intro allI impI)
    fix t t'
    assume "rlower \<pi> i \<le> t" and "enat t \<le> rupper \<pi> i"
       and "rlower \<pi> j \<le> t'" and "enat t' \<le> rupper \<pi> j"
    hence "\<tau> \<sigma> i \<le> t" and "enat t \<le> enat (\<tau> \<sigma> i)"
      and "\<tau> \<sigma> j \<le> t'" and "enat t' \<le> enat (\<tau> \<sigma> j)"
      using li ui lj uj by simp_all
    hence "t = \<tau> \<sigma> i" and "t' = \<tau> \<sigma> j" by simp_all
    thus "mem (t' - t) I" using mem by simp
  qed
qed

section \<open>Heard-of time-points\<close>

text \<open>A time-point is heard of when some time-point at or above it carries a fact or a time-stamp.\<close>

definition known :: "'a rtrace \<Rightarrow> nat \<Rightarrow> bool" where
  "known \<pi> i \<longleftrightarrow> (\<exists>j \<ge> i. r\<Gamma> \<pi> j \<noteq> {} \<or> r\<tau> \<pi> j \<noteq> None)"

lemma dated_known: "r\<tau> \<pi> i \<noteq> None \<Longrightarrow> known \<pi> i"
  unfolding known_def by blast

section \<open>Candidate windows\<close>

text \<open>A candidate fails when no admissible pair of time-stamps puts the elapsed time inside the
  interval.  The remaining candidates form the reach of a window, behind the query point for
  the past operators and ahead of it for the future ones.  Every witness of a completion is
  among them.\<close>

definition all_gaps :: "'a rtrace \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "all_gaps \<pi> i j P \<longleftrightarrow> (i = j \<and> P 0) \<or>
    (\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
      rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> P (t - t'))"

lemma all_gaps_weak_cong [cong]:
  "\<pi> = \<pi>' \<Longrightarrow> i = i' \<Longrightarrow> j = j' \<Longrightarrow> all_gaps \<pi> i j P = all_gaps \<pi>' i' j' P"
  by simp

definition nreach_past :: "'a rtrace \<Rightarrow> Interval.\<I> \<Rightarrow> nat \<Rightarrow> nat set" where
  "nreach_past \<pi> I i = {j. j \<le> i \<and> \<not> all_gaps \<pi> i j (\<lambda>d. \<not> mem d I)}"

definition nreach :: "'a rtrace \<Rightarrow> Interval.\<I> \<Rightarrow> nat \<Rightarrow> nat set" where
  "nreach \<pi> I i = {j. i \<le> j \<and> \<not> all_gaps \<pi> j i (\<lambda>d. \<not> mem d I)}"

lemma all_gaps_rembed:
  assumes emb: "rembed \<pi> \<sigma>" and g: "all_gaps \<pi> i j P"
  shows "P (\<tau> \<sigma> i - \<tau> \<sigma> j)"
proof (cases "i = j \<and> P 0")
  case True thus ?thesis by simp
next
  case False
  with g show ?thesis
    using rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] unfolding all_gaps_def by blast
qed

lemma nreach_past_witness:
  assumes emb: "rembed \<pi> \<sigma>" and ji: "j \<le> i" and mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I"
  shows "j \<in> nreach_past \<pi> I i"
  using all_gaps_rembed[OF emb, of i j "\<lambda>d. \<not> mem d I"] mem ji unfolding nreach_past_def by blast

lemma nreach_witness:
  assumes emb: "rembed \<pi> \<sigma>" and ij: "i \<le> j" and mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I"
  shows "j \<in> nreach \<pi> I i"
  using all_gaps_rembed[OF emb, of j i "\<lambda>d. \<not> mem d I"] mem ij unfolding nreach_def by blast

section \<open>Complete time-points\<close>

text \<open>A time-point is complete when every fact is settled there.\<close>

definition tp_complete :: "'a rtrace \<Rightarrow> nat \<Rightarrow> bool" where
  "tp_complete \<pi> i \<longleftrightarrow> (\<forall>x. (x, i) \<in> rsettled \<pi>)"

section \<open>Per-time-point traces\<close>

text \<open>A per-time-point trace decides whole time-points.  Its decided time-points carry known
  time-stamps.  It denotes the refined trace whose settled set holds every fact at every decided
  time-point.\<close>

typedef 'a ctrace =
  "{(tps :: ('a set \<times> nat option) list, dset :: nat set).
     sorted (map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) tps)) \<and>
     (\<forall>i \<in> dset. i < length tps \<and> snd (tps ! i) \<noteq> None)}"
  by (rule exI[of _ "([], {})"]) auto

setup_lifting type_definition_ctrace

lift_definition c\<Gamma> :: "'a ctrace \<Rightarrow> nat \<Rightarrow> 'a set" is
  "\<lambda>(tps, _) i. if i < length tps then fst (tps ! i) else {}" .

lift_definition c\<tau> :: "'a ctrace \<Rightarrow> nat \<Rightarrow> nat option" is
  "\<lambda>(tps, _) i. if i < length tps then snd (tps ! i) else None" .

lift_definition cdset :: "'a ctrace \<Rightarrow> nat set" is "\<lambda>(_, dset). dset" .

lemma cdset_c\<tau>: "i \<in> cdset \<pi> \<Longrightarrow> c\<tau> \<pi> i \<noteq> None"
  by transfer auto

lift_definition rt_of_ctrace :: "'a ctrace \<Rightarrow> 'a rtrace" is
  "\<lambda>(tps, dset). (tps, {(x, i). i \<in> dset})"
  by auto

lemma r\<Gamma>_rt_of_ctrace: "r\<Gamma> (rt_of_ctrace \<pi>) i = c\<Gamma> \<pi> i"
  by transfer auto

lemma r\<tau>_rt_of_ctrace: "r\<tau> (rt_of_ctrace \<pi>) i = c\<tau> \<pi> i"
  by transfer auto

lemma rsettled_rt_of_ctrace: "rsettled (rt_of_ctrace \<pi>) = {(x, i). i \<in> cdset \<pi>}"
  by transfer auto

lemma tp_complete_rt_of_ctrace: "tp_complete (rt_of_ctrace \<pi>) i \<longleftrightarrow> i \<in> cdset \<pi>"
  unfolding tp_complete_def rsettled_rt_of_ctrace by auto

section \<open>Every refined trace has a completion\<close>

text \<open>The witness keeps the facts of the trace, adds the given facts at pairs that are not
  settled, and gives each time-point the greatest known time-stamp at or below it.  Past the last
  time-point it adds one per step, so the time-stamps grow without bound.\<close>

lemma sorted_filter_nth_mono:
  assumes "sorted (map g (filter P xs))" and "a \<le> b" and "b < length xs"
      and "P (xs ! a)" and "P (xs ! b)"
  shows "g (xs ! a) \<le> g (xs ! b)"
  using assms
proof (induction xs arbitrary: a b)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases a)
    case 0
    show ?thesis
    proof (cases b)
      case 0 thus ?thesis using \<open>a = 0\<close> by simp
    next
      case (Suc b')
      have Px: "P x" using Cons.prems(4) \<open>a = 0\<close> by simp
      have mem: "xs ! b' \<in> set (filter P xs)" using Cons.prems(3,5) Suc by auto
      have "sorted (g x # map g (filter P xs))" using Cons.prems(1) Px by simp
      hence "g x \<le> g (xs ! b')" using mem by auto
      thus ?thesis using \<open>a = 0\<close> Suc by simp
    qed
  next
    case (Suc a')
    then obtain b' where b: "b = Suc b'" using Cons.prems(2) by (cases b) auto
    have s: "sorted (map g (filter P xs))" using Cons.prems(1) by (cases "P x") simp_all
    have "g (xs ! a') \<le> g (xs ! b')"
      by (rule Cons.IH[OF s]) (use Cons.prems Suc b in auto)
    thus ?thesis using Suc b by simp
  qed
qed

lemma r\<tau>_Some_mono:
  assumes "r\<tau> \<pi> a = Some s" and "r\<tau> \<pi> b = Some t" and "a \<le> b"
  shows "s \<le> t"
  using assms
proof (transfer fixing: a b, goal_cases)
  case (1 \<pi> s t)
  obtain tps st where p: "\<pi> = (tps, st)" by (cases \<pi>) auto
  from 1(1) p have S: "sorted (map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) tps))" by simp
  from 1(2) p have sa: "snd (tps ! a) = Some s" by (auto split: if_splits)
  from 1(3) p have hb: "b < length tps" and sb: "snd (tps ! b) = Some t"
    by (auto split: if_splits)
  have "(the \<circ> snd) (tps ! a) \<le> (the \<circ> snd) (tps ! b)"
    by (rule sorted_filter_nth_mono[OF S 1(4) hb]) (simp_all add: sa sb)
  thus ?case using sa sb by simp
qed

lemma rlower_mono_tp:
  assumes "j \<le> j'"
  shows "rlower \<pi> j \<le> rlower \<pi> j'"
proof -
  have "insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> j}))
        \<subseteq> insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> j'}))"
    using assms by (force simp: Option.these_def)
  moreover have "finite (insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> j'})))"
    by (simp add: Option.these_def)
  ultimately show ?thesis unfolding rlower_def by (intro Max_mono) auto
qed

lemma rlower_eq_known:
  assumes "r\<tau> \<pi> i = Some u"
  shows "rlower \<pi> i = u"
proof -
  let ?S = "insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> i}))"
  have fin: "finite ?S" by (simp add: Option.these_def)
  have mem: "u \<in> ?S" using assms by (force simp: in_these_eq)
  have le: "y \<le> u" if "y \<in> ?S" for y
  proof -
    from that consider "y = 0" | x where "x \<le> i" "r\<tau> \<pi> x = Some y"
      by (auto simp: in_these_eq)
    then show ?thesis
    proof cases
      case 1 then show ?thesis by simp
    next
      case 2 then show ?thesis using r\<tau>_Some_mono[OF 2(2) assms 2(1)] by simp
    qed
  qed
  show ?thesis unfolding rlower_def using fin mem le by (intro Max_eqI) auto
qed

lemma rsettled_rlength:
  assumes "(x, i) \<in> rsettled \<pi>"
  shows "i < rlength \<pi>"
proof (rule ccontr)
  assume ni: "\<not> i < rlength \<pi>"
  obtain tps st where r: "Rep_rtrace \<pi> = (tps, st)" by (cases "Rep_rtrace \<pi>")
  have inv: "\<forall>i x. length tps \<le> i \<longrightarrow> (x, i) \<notin> st" using Rep_rtrace[of \<pi>] r by simp
  have "(x, i) \<in> st" using assms r by (simp add: rsettled.rep_eq)
  moreover have "length tps \<le> i" using ni r by (simp add: rlength.rep_eq)
  ultimately show False using inv by blast
qed

lemma r\<Gamma>_ge_rlength: "rlength \<pi> \<le> i \<Longrightarrow> r\<Gamma> \<pi> i = {}"
  by transfer auto

definition rwit_stamp :: "'a rtrace \<Rightarrow> nat \<Rightarrow> nat" where
  "rwit_stamp \<pi> i = rlower \<pi> i + (i - rlength \<pi>)"

lemma rwit_stamp_mono: "i \<le> j \<Longrightarrow> rwit_stamp \<pi> i \<le> rwit_stamp \<pi> j"
  unfolding rwit_stamp_def using rlower_mono_tp[of i j \<pi>] by (intro add_mono) auto

lemma rwit_stamp_unbounded: "\<exists>i. x < rwit_stamp \<pi> i"
  by (rule exI[of _ "rlength \<pi> + Suc x"]) (simp add: rwit_stamp_def)

lift_definition rwit :: "'a rtrace \<Rightarrow> (nat \<Rightarrow> 'a set) \<Rightarrow> 'a trace" is
  "\<lambda>\<pi> E. smap (\<lambda>i. (r\<Gamma> \<pi> i \<union> E i, rwit_stamp \<pi> i)) nats"
  by (simp add: ssorted_iff_mono sincreasing_def stream.map_comp o_def
      rwit_stamp_mono rwit_stamp_unbounded)

lemma \<Gamma>_rwit [simp]: "\<Gamma> (rwit \<pi> E) i = r\<Gamma> \<pi> i \<union> E i"
  by (simp add: \<Gamma>.rep_eq rwit.rep_eq)

lemma \<tau>_rwit [simp]: "\<tau> (rwit \<pi> E) i = rwit_stamp \<pi> i"
  by (simp add: \<tau>.rep_eq rwit.rep_eq)

lemma rembed_rwit:
  assumes E: "\<And>i x. x \<in> E i \<Longrightarrow> (x, i) \<notin> rsettled \<pi>"
  shows "rembed \<pi> (rwit \<pi> E)"
  unfolding rembed_def
proof (rule allI, intro conjI)
  fix i
  show "case r\<tau> \<pi> i of None \<Rightarrow> True | Some t \<Rightarrow> t = \<tau> (rwit \<pi> E) i"
  proof (cases "r\<tau> \<pi> i")
    case None thus ?thesis by simp
  next
    case (Some t)
    have "i < rlength \<pi>" using Some by (intro r\<tau>_rlength) simp
    thus ?thesis using Some by (simp add: rwit_stamp_def rlower_eq_known)
  qed
  show "r\<Gamma> \<pi> i \<subseteq> \<Gamma> (rwit \<pi> E) i" by simp
  show "\<forall>x. (x, i) \<in> rsettled \<pi> \<longrightarrow> x \<in> \<Gamma> (rwit \<pi> E) i \<longrightarrow> x \<in> r\<Gamma> \<pi> i"
    using E by auto
qed

theorem rembed_exists: "\<exists>\<sigma>. rembed \<pi> \<sigma>"
proof
  show "rembed \<pi> (rwit \<pi> (\<lambda>_. {}))" by (rule rembed_rwit) simp
qed

end
