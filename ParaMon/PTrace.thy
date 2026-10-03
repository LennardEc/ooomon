theory PTrace
  imports PSyntax "Progress.RefinedCore"
begin

text \<open>The open-tail trace (decision D03a).  Transcribed from Progress's @{text RefinedCore}
  with every name given a "p" prefix, and with ONE edit: the typedef no longer bounds the
  settled pairs by the recorded length, so a claim may run ahead of the data (open tails).
  The list machinery (@{text reindex}) and the trace perturbation @{const add_fact} are reused
  from @{text RefinedCore} unchanged.\<close>

section \<open>A trace whose completeness is a set\<close>

typedef 'a ptrace =
  "{(tps :: ('a set \<times> nat option) list, st :: ('a \<times> nat) set).
     sorted (map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) tps))}"
  by (rule exI[of _ "([], {})"]) auto

setup_lifting type_definition_ptrace

lift_definition plength :: "'a ptrace \<Rightarrow> nat" is "\<lambda>(tps, _). length tps" .

lift_definition p\<Gamma> :: "'a ptrace \<Rightarrow> nat \<Rightarrow> 'a set" is
  "\<lambda>(tps, _) i. if i < length tps then fst (tps ! i) else {}" .

lift_definition p\<tau> :: "'a ptrace \<Rightarrow> nat \<Rightarrow> nat option" is
  "\<lambda>(tps, _) i. if i < length tps then snd (tps ! i) else None" .

lift_definition psettled :: "'a ptrace \<Rightarrow> ('a \<times> nat) set" is "\<lambda>(_, st). st" .

lift_definition pempty :: "'a ptrace" is "([], {})" by auto

section \<open>Embedding into a complete trace\<close>

definition pembed :: "'a ptrace \<Rightarrow> 'a trace \<Rightarrow> bool" where
  "pembed \<pi> \<sigma> \<longleftrightarrow> (\<forall>i.
     (case p\<tau> \<pi> i of None \<Rightarrow> True | Some t \<Rightarrow> t = \<tau> \<sigma> i) \<and>
     p\<Gamma> \<pi> i \<subseteq> \<Gamma> \<sigma> i \<and>
     (\<forall>x. (x, i) \<in> psettled \<pi> \<longrightarrow> x \<in> \<Gamma> \<sigma> i \<longrightarrow> x \<in> p\<Gamma> \<pi> i))"

lemma p\<Gamma>_pembed: "x \<in> p\<Gamma> \<pi> i \<Longrightarrow> pembed \<pi> \<sigma> \<Longrightarrow> x \<in> \<Gamma> \<sigma> i"
  unfolding pembed_def by blast

lemma psettled_pembed:
  "(x, i) \<in> psettled \<pi> \<Longrightarrow> x \<in> \<Gamma> \<sigma> i \<Longrightarrow> pembed \<pi> \<sigma> \<Longrightarrow> x \<in> p\<Gamma> \<pi> i"
  unfolding pembed_def by blast

lemma p\<tau>_pembed: "p\<tau> \<pi> i = Some t \<Longrightarrow> pembed \<pi> \<sigma> \<Longrightarrow> \<tau> \<sigma> i = t"
  unfolding pembed_def by (auto split: option.splits)

definition plower :: "'a ptrace \<Rightarrow> nat \<Rightarrow> nat" where
  "plower \<pi> tp = Max (insert 0 (Option.these (p\<tau> \<pi> ` {x. x \<le> tp})))"

definition pupper :: "'a ptrace \<Rightarrow> nat \<Rightarrow> enat" where
  "pupper \<pi> tp = Min (insert \<infinity> (enat ` (Option.these (p\<tau> \<pi> ` {x. x \<ge> tp \<and> x < plength \<pi>}))))"

definition pknown :: "'a ptrace \<Rightarrow> nat \<Rightarrow> bool" where
  "pknown \<pi> i \<longleftrightarrow> (\<exists>j \<ge> i. p\<Gamma> \<pi> j \<noteq> {} \<or> p\<tau> \<pi> j \<noteq> None)"

lemma pknown_antimono: "pknown \<pi> j \<Longrightarrow> i \<le> j \<Longrightarrow> pknown \<pi> i"
  unfolding pknown_def by (meson order_trans)

lemma dated_pknown: "p\<tau> \<pi> i \<noteq> None \<Longrightarrow> pknown \<pi> i"
  unfolding pknown_def by blast

lemma pknown_pempty [simp]: "\<not> pknown pempty i"
  unfolding pknown_def by transfer auto

lemma p\<tau>_Some_mono:
  assumes "p\<tau> \<pi> a = Some s" and "p\<tau> \<pi> b = Some t" and "a \<le> b"
  shows "s \<le> t"
  using assms
proof (transfer fixing: a b, goal_cases)
  case (1 \<pi> s t)
  obtain tps st where p: "\<pi> = (tps, st)" by (cases \<pi>) auto
  let ?P = "\<lambda>x. snd x \<noteq> None"
  from 1(1) p have S: "sorted (map (the \<circ> snd) (filter ?P tps))" by simp
  from 1(2) p have ha: "a < length tps" and sa: "snd (tps ! a) = Some s"
    by (auto split: if_splits)
  from 1(3) p have hb: "b < length tps" and sb: "snd (tps ! b) = Some t"
    by (auto split: if_splits)
  have Pa: "?P (tps ! a)" and Pb: "?P (tps ! b)" using sa sb by auto
  have r_le: "reindex ?P tps a \<le> reindex ?P tps b"
    by (rule reindex_mono[where P = "\<lambda>x. snd x \<noteq> None", OF hb Pa Pb 1(4)])
  have r_len: "reindex ?P tps b < length (filter ?P tps)"
    by (rule reindex_le_length[where P = "\<lambda>x. snd x \<noteq> None", OF hb Pb])
  have r_len_a: "reindex ?P tps a < length (filter ?P tps)"
    by (rule reindex_le_length[where P = "\<lambda>x. snd x \<noteq> None", OF ha Pa])
  have e1: "map (the \<circ> snd) (filter ?P tps) ! reindex ?P tps a = s"
    using filter_reindex[where P = "\<lambda>x. snd x \<noteq> None", OF ha Pa] sa r_len_a by simp
  have e2: "map (the \<circ> snd) (filter ?P tps) ! reindex ?P tps b = t"
    using filter_reindex[where P = "\<lambda>x. snd x \<noteq> None", OF hb Pb] sb r_len by simp
  from S r_le r_len e1 e2 show ?case by (metis length_map sorted_nth_mono)
qed

lemma plower_le_pupper: "enat (plower \<pi> i) \<le> pupper \<pi> i"
proof -
  let ?L = "insert 0 (Option.these (p\<tau> \<pi> ` {x. x \<le> i}))"
  let ?U = "insert \<infinity> (enat ` (Option.these (p\<tau> \<pi> ` {x. x \<ge> i \<and> x < plength \<pi>})))"
  have finL: "finite ?L" by (simp add: Option.these_def)
  have "{x. i \<le> x \<and> x < plength \<pi>} = {i ..< plength \<pi>}" by auto
  hence finU: "finite ?U" by (simp add: Option.these_def)
  have memL: "plower \<pi> i \<in> ?L" unfolding plower_def by (rule Max_in[OF finL]) simp
  have memU: "pupper \<pi> i \<in> ?U" unfolding pupper_def by (rule Min_in[OF finU]) simp
  show ?thesis
  proof (cases "pupper \<pi> i")
    case infinity thus ?thesis by simp
  next
    case (enat u)
    from memU enat obtain m where m: "i \<le> m" and mu: "p\<tau> \<pi> m = Some u"
      by (auto simp: Option.these_def)
    show ?thesis
    proof (cases "plower \<pi> i = 0")
      case True thus ?thesis unfolding enat True by simp
    next
      case False
      with memL obtain k where k: "k \<le> i" and kl: "p\<tau> \<pi> k = Some (plower \<pi> i)"
        by (auto simp: Option.these_def)
      have km: "k \<le> m" using k m by simp
      have "plower \<pi> i \<le> u" by (rule p\<tau>_Some_mono[OF kl mu km])
      thus ?thesis unfolding enat by simp
    qed
  qed
qed

lemma psettled_iff:
  assumes "(x, i) \<in> psettled \<pi>" and "pembed \<pi> \<sigma>"
  shows "(x \<in> p\<Gamma> \<pi> i) = (x \<in> \<Gamma> \<sigma> i)"
  using assms by (auto intro: p\<Gamma>_pembed psettled_pembed)

section \<open>Timestamp facts for the refined trace\<close>

lemma pembed_plower_le:
  assumes emb: "pembed \<pi> \<sigma>"
  shows "plower \<pi> i \<le> \<tau> \<sigma> i"
proof -
  have fin: "finite (Option.these (p\<tau> \<pi> ` {x. x \<le> i}))" by (simp add: Option.these_def)
  have bound: "t \<le> \<tau> \<sigma> i" if "t \<in> Option.these (p\<tau> \<pi> ` {x. x \<le> i})" for t
  proof -
    from that obtain k where k: "k \<le> i" and kt: "p\<tau> \<pi> k = Some t"
      by (auto simp: Option.these_def)
    have tk: "\<tau> \<sigma> k = t" using kt emb by (rule p\<tau>_pembed)
    have "\<tau> \<sigma> k \<le> \<tau> \<sigma> i" using k by simp
    thus ?thesis using tk by simp
  qed
  show ?thesis unfolding plower_def using fin bound by (subst Max_le_iff) auto
qed

lemma pembed_le_pupper:
  assumes emb: "pembed \<pi> \<sigma>"
  shows "enat (\<tau> \<sigma> i) \<le> pupper \<pi> i"
proof -
  have "{x. i \<le> x \<and> x < plength \<pi>} = {i ..< plength \<pi>}" by auto
  hence fin: "finite (enat ` (Option.these (p\<tau> \<pi> ` {x. x \<ge> i \<and> x < plength \<pi>})))"
    by (simp add: Option.these_def)
  have bound: "enat (\<tau> \<sigma> i) \<le> t"
    if "t \<in> enat ` (Option.these (p\<tau> \<pi> ` {x. x \<ge> i \<and> x < plength \<pi>}))" for t
  proof -
    from that obtain k u where k: "i \<le> k" and ku: "p\<tau> \<pi> k = Some u" and tu: "t = enat u"
      by (auto simp: Option.these_def)
    have uk: "\<tau> \<sigma> k = u" using ku emb by (rule p\<tau>_pembed)
    have "\<tau> \<sigma> i \<le> \<tau> \<sigma> k" using k by simp
    thus ?thesis using uk tu by simp
  qed
  show ?thesis unfolding pupper_def using fin bound by (subst Min_ge_iff) auto
qed

lemma pembed_plower_eq:
  assumes t: "p\<tau> \<pi> i = Some u" and emb: "pembed \<pi> \<sigma>"
  shows "plower \<pi> i = \<tau> \<sigma> i"
proof -
  have tu: "\<tau> \<sigma> i = u" using t emb by (rule p\<tau>_pembed)
  have fin: "finite (insert 0 (Option.these (p\<tau> \<pi> ` {x. x \<le> i})))"
    by (simp add: Option.these_def)
  have mem: "u \<in> insert 0 (Option.these (p\<tau> \<pi> ` {x. x \<le> i}))"
    using t by (force simp: Option.these_def)
  have "u \<le> plower \<pi> i" unfolding plower_def using fin mem by (rule Max_ge)
  moreover have "plower \<pi> i \<le> \<tau> \<sigma> i" using emb by (rule pembed_plower_le)
  ultimately show ?thesis using tu by simp
qed

lemma pembed_pupper_eq:
  assumes t: "p\<tau> \<pi> i = Some u" and emb: "pembed \<pi> \<sigma>" and len: "i < plength \<pi>"
  shows "pupper \<pi> i = enat (\<tau> \<sigma> i)"
proof -
  have tu: "\<tau> \<sigma> i = u" using t emb by (rule p\<tau>_pembed)
  have "{x. i \<le> x \<and> x < plength \<pi>} = {i ..< plength \<pi>}" by auto
  hence fin: "finite (insert \<infinity> (enat ` (Option.these (p\<tau> \<pi> ` {x. x \<ge> i \<and> x < plength \<pi>}))))"
    by (simp add: Option.these_def)
  have mem: "enat u \<in> insert \<infinity> (enat ` (Option.these (p\<tau> \<pi> ` {x. x \<ge> i \<and> x < plength \<pi>})))"
    using t len by (force simp: Option.these_def)
  have "pupper \<pi> i \<le> enat u" unfolding pupper_def using fin mem by (rule Min_le)
  moreover have "enat (\<tau> \<sigma> i) \<le> pupper \<pi> i" using emb by (rule pembed_le_pupper)
  ultimately show ?thesis using tu by simp
qed

section \<open>Reachable witnesses\<close>

definition preach :: "'a ptrace \<Rightarrow> Interval.\<I> \<Rightarrow> nat \<Rightarrow> nat set" where
  "preach \<pi> I i = {j. i \<le> j \<and> enat (plower \<pi> j) \<le> pupper \<pi> i + right I}"

definition preach_past :: "'a ptrace \<Rightarrow> Interval.\<I> \<Rightarrow> nat \<Rightarrow> nat set" where
  "preach_past \<pi> I i = {j. j \<le> i \<and> enat (plower \<pi> i) \<le> pupper \<pi> j + right I}"

lemma preach_witness:
  assumes emb: "pembed \<pi> \<sigma>" and ij: "i \<le> j" and mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I"
  shows "j \<in> preach \<pi> I i"
proof -
  have tij: "\<tau> \<sigma> i \<le> \<tau> \<sigma> j" using ij by simp
  have d: "enat (\<tau> \<sigma> j - \<tau> \<sigma> i) \<le> right I" using mem by simp
  have "enat (plower \<pi> j) \<le> enat (\<tau> \<sigma> j)"
    using pembed_plower_le[OF emb, of j] by simp
  also have "enat (\<tau> \<sigma> j) = enat (\<tau> \<sigma> i) + enat (\<tau> \<sigma> j - \<tau> \<sigma> i)" using tij by simp
  also have "\<dots> \<le> enat (\<tau> \<sigma> i) + right I" using d by (rule add_left_mono)
  also have "\<dots> \<le> pupper \<pi> i + right I"
    using pembed_le_pupper[OF emb, of i] by (rule add_right_mono)
  finally show ?thesis unfolding preach_def using ij by simp
qed

lemma preach_past_witness:
  assumes emb: "pembed \<pi> \<sigma>" and ji: "j \<le> i" and mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I"
  shows "j \<in> preach_past \<pi> I i"
proof -
  have tji: "\<tau> \<sigma> j \<le> \<tau> \<sigma> i" using ji by simp
  have d: "enat (\<tau> \<sigma> i - \<tau> \<sigma> j) \<le> right I" using mem by simp
  have "enat (plower \<pi> i) \<le> enat (\<tau> \<sigma> i)"
    using pembed_plower_le[OF emb, of i] by simp
  also have "enat (\<tau> \<sigma> i) = enat (\<tau> \<sigma> j) + enat (\<tau> \<sigma> i - \<tau> \<sigma> j)" using tji by simp
  also have "\<dots> \<le> enat (\<tau> \<sigma> j) + right I" using d by (rule add_left_mono)
  also have "\<dots> \<le> pupper \<pi> j + right I"
    using pembed_le_pupper[OF emb, of j] by (rule add_right_mono)
  finally show ?thesis unfolding preach_past_def using ji by simp
qed

lemma preach_unbounded:
  assumes I: "right I = \<infinity>"
  shows "preach \<pi> I i = {j. i \<le> j}"
  unfolding preach_def using I by simp

section \<open>Collapsing the timestamp condition\<close>

lemma p\<Gamma>_plength: "x \<in> p\<Gamma> \<pi> i \<Longrightarrow> i < plength \<pi>"
  by transfer (auto split: if_splits)

lemma p\<tau>_plength: "p\<tau> \<pi> i \<noteq> None \<Longrightarrow> i < plength \<pi>"
  by transfer (auto split: if_splits)

lemma pts_cond_collapse:
  assumes i: "p\<tau> \<pi> i \<noteq> None" and j: "p\<tau> \<pi> j \<noteq> None" and emb: "pembed \<pi> \<sigma>"
      and mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I"
  shows "\<forall>t t'. plower \<pi> i \<le> t \<longrightarrow> enat t \<le> pupper \<pi> i \<longrightarrow>
                plower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> pupper \<pi> j \<longrightarrow> mem (t - t') I"
proof -
  obtain u where u: "p\<tau> \<pi> i = Some u" using i by auto
  obtain w where w: "p\<tau> \<pi> j = Some w" using j by auto
  have li: "plower \<pi> i = \<tau> \<sigma> i" using u emb by (rule pembed_plower_eq)
  have ui: "pupper \<pi> i = enat (\<tau> \<sigma> i)"
    using u emb p\<tau>_plength[OF i] by (rule pembed_pupper_eq)
  have lj: "plower \<pi> j = \<tau> \<sigma> j" using w emb by (rule pembed_plower_eq)
  have uj: "pupper \<pi> j = enat (\<tau> \<sigma> j)"
    using w emb p\<tau>_plength[OF j] by (rule pembed_pupper_eq)
  show ?thesis
  proof (intro allI impI)
    fix t t'
    assume "plower \<pi> i \<le> t" and "enat t \<le> pupper \<pi> i"
       and "plower \<pi> j \<le> t'" and "enat t' \<le> pupper \<pi> j"
    hence "\<tau> \<sigma> i \<le> t" and "enat t \<le> enat (\<tau> \<sigma> i)"
      and "\<tau> \<sigma> j \<le> t'" and "enat t' \<le> enat (\<tau> \<sigma> j)"
      using li ui lj uj by simp_all
    hence "t = \<tau> \<sigma> i" and "t' = \<tau> \<sigma> j" by simp_all
    thus "mem (t - t') I" using mem by simp
  qed
qed

lemma pts_cond_collapse_fut:
  assumes i: "p\<tau> \<pi> i \<noteq> None" and j: "p\<tau> \<pi> j \<noteq> None" and emb: "pembed \<pi> \<sigma>"
      and mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I"
  shows "\<forall>t t'. plower \<pi> i \<le> t \<longrightarrow> enat t \<le> pupper \<pi> i \<longrightarrow>
                plower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> pupper \<pi> j \<longrightarrow> mem (t' - t) I"
proof -
  obtain u where u: "p\<tau> \<pi> i = Some u" using i by auto
  obtain w where w: "p\<tau> \<pi> j = Some w" using j by auto
  have li: "plower \<pi> i = \<tau> \<sigma> i" using u emb by (rule pembed_plower_eq)
  have ui: "pupper \<pi> i = enat (\<tau> \<sigma> i)"
    using u emb p\<tau>_plength[OF i] by (rule pembed_pupper_eq)
  have lj: "plower \<pi> j = \<tau> \<sigma> j" using w emb by (rule pembed_plower_eq)
  have uj: "pupper \<pi> j = enat (\<tau> \<sigma> j)"
    using w emb p\<tau>_plength[OF j] by (rule pembed_pupper_eq)
  show ?thesis
  proof (intro allI impI)
    fix t t'
    assume "plower \<pi> i \<le> t" and "enat t \<le> pupper \<pi> i"
       and "plower \<pi> j \<le> t'" and "enat t' \<le> pupper \<pi> j"
    hence "\<tau> \<sigma> i \<le> t" and "enat t \<le> enat (\<tau> \<sigma> i)"
      and "\<tau> \<sigma> j \<le> t'" and "enat t' \<le> enat (\<tau> \<sigma> j)"
      using li ui lj uj by simp_all
    hence "t = \<tau> \<sigma> i" and "t' = \<tau> \<sigma> j" by simp_all
    thus "mem (t' - t) I" using mem by simp
  qed
qed

section \<open>Growing the trace\<close>

definition pextends :: "'a ptrace \<Rightarrow> 'a ptrace \<Rightarrow> bool" where
  "pextends \<pi>' \<pi> \<longleftrightarrow>
     plength \<pi> \<le> plength \<pi>' \<and>
     (\<forall>i. p\<Gamma> \<pi> i \<subseteq> p\<Gamma> \<pi>' i) \<and>
     psettled \<pi> \<subseteq> psettled \<pi>' \<and>
     (\<forall>i t. p\<tau> \<pi> i = Some t \<longrightarrow> p\<tau> \<pi>' i = Some t)"

lemma pextends_refl: "pextends \<pi> \<pi>"
  unfolding pextends_def by simp

lemma pextends_trans:
  assumes a: "pextends \<pi>'' \<pi>'" and b: "pextends \<pi>' \<pi>"
  shows "pextends \<pi>'' \<pi>"
  unfolding pextends_def
proof (intro conjI allI impI)
  show "plength \<pi> \<le> plength \<pi>''" using a b unfolding pextends_def by (meson order_trans)
next
  fix i show "p\<Gamma> \<pi> i \<subseteq> p\<Gamma> \<pi>'' i" using a b unfolding pextends_def by (meson subset_trans)
next
  show "psettled \<pi> \<subseteq> psettled \<pi>''" using a b unfolding pextends_def by (meson subset_trans)
next
  fix i t assume "p\<tau> \<pi> i = Some t"
  thus "p\<tau> \<pi>'' i = Some t" using a b unfolding pextends_def by blast
qed

lemma pextends_p\<tau>:
  assumes e: "pextends \<pi>' \<pi>" and t: "p\<tau> \<pi> i \<noteq> None"
  shows "p\<tau> \<pi>' i \<noteq> None"
proof -
  obtain u where "p\<tau> \<pi> i = Some u" using t by (cases "p\<tau> \<pi> i") auto
  hence "p\<tau> \<pi>' i = Some u" using e unfolding pextends_def by blast
  thus ?thesis by simp
qed

lemma plower_pextends:
  assumes e: "pextends \<pi>' \<pi>"
  shows "plower \<pi> i \<le> plower \<pi>' i"
proof -
  have mono: "\<And>u. u \<in> Option.these (p\<tau> \<pi> ` {x. x \<le> i}) \<Longrightarrow>
                   u \<in> Option.these (p\<tau> \<pi>' ` {x. x \<le> i})"
  proof -
    fix u assume "u \<in> Option.these (p\<tau> \<pi> ` {x. x \<le> i})"
    then obtain k where k: "k \<le> i" and kt: "p\<tau> \<pi> k = Some u"
      by (auto simp: Option.these_def)
    have "p\<tau> \<pi>' k = Some u" using e kt unfolding pextends_def by blast
    thus "u \<in> Option.these (p\<tau> \<pi>' ` {x. x \<le> i})"
      using k by (force simp: Option.these_def)
  qed
  have sub: "insert 0 (Option.these (p\<tau> \<pi> ` {x. x \<le> i}))
             \<subseteq> insert 0 (Option.these (p\<tau> \<pi>' ` {x. x \<le> i}))"
    using mono by auto
  have fin: "finite (insert 0 (Option.these (p\<tau> \<pi>' ` {x. x \<le> i})))"
    by (simp add: Option.these_def)
  show ?thesis unfolding plower_def using sub fin by (intro Max_mono) auto
qed

lemma plower_mono_tp:
  assumes "j \<le> j'"
  shows "plower \<pi> j \<le> plower \<pi> j'"
proof -
  have "insert 0 (Option.these (p\<tau> \<pi> ` {x. x \<le> j}))
        \<subseteq> insert 0 (Option.these (p\<tau> \<pi> ` {x. x \<le> j'}))"
    using assms by (force simp: Option.these_def)
  moreover have "finite (insert 0 (Option.these (p\<tau> \<pi> ` {x. x \<le> j'})))"
    by (simp add: Option.these_def)
  ultimately show ?thesis unfolding plower_def by (intro Max_mono) auto
qed

lemma pupper_mono_tp:
  assumes "j \<le> j'"
  shows "pupper \<pi> j \<le> pupper \<pi> j'"
proof -
  have "insert \<infinity> (enat ` (Option.these (p\<tau> \<pi> ` {x. x \<ge> j' \<and> x < plength \<pi>})))
        \<subseteq> insert \<infinity> (enat ` (Option.these (p\<tau> \<pi> ` {x. x \<ge> j \<and> x < plength \<pi>})))"
    using assms by (force simp: Option.these_def)
  moreover have "finite (insert \<infinity> (enat ` (Option.these
                     (p\<tau> \<pi> ` {x. x \<ge> j \<and> x < plength \<pi>}))))"
    by (simp add: Option.these_def)
  ultimately show ?thesis unfolding pupper_def by (intro Min_antimono) auto
qed

lemma pupper_pextends:
  assumes e: "pextends \<pi>' \<pi>"
  shows "pupper \<pi>' i \<le> pupper \<pi> i"
proof -
  have mono: "\<And>u. u \<in> Option.these (p\<tau> \<pi> ` {x. i \<le> x \<and> x < plength \<pi>}) \<Longrightarrow>
                   u \<in> Option.these (p\<tau> \<pi>' ` {x. i \<le> x \<and> x < plength \<pi>'})"
  proof -
    fix u assume "u \<in> Option.these (p\<tau> \<pi> ` {x. i \<le> x \<and> x < plength \<pi>})"
    then obtain k where k1: "i \<le> k" and k2: "k < plength \<pi>" and kt: "p\<tau> \<pi> k = Some u"
      by (auto simp: Option.these_def)
    have le: "plength \<pi> \<le> plength \<pi>'" using e unfolding pextends_def by blast
    have k2': "k < plength \<pi>'" using k2 le by (rule order.strict_trans2)
    have "p\<tau> \<pi>' k = Some u" using e kt unfolding pextends_def by blast
    thus "u \<in> Option.these (p\<tau> \<pi>' ` {x. i \<le> x \<and> x < plength \<pi>'})"
      using k1 k2' by (force simp: Option.these_def)
  qed
  have sub: "insert \<infinity> (enat ` Option.these (p\<tau> \<pi> ` {x. i \<le> x \<and> x < plength \<pi>}))
             \<subseteq> insert \<infinity> (enat ` Option.these (p\<tau> \<pi>' ` {x. i \<le> x \<and> x < plength \<pi>'}))"
    using mono by auto
  have eqi: "{x. i \<le> x \<and> x < plength \<pi>'} = {i ..< plength \<pi>'}" by auto
  have fin: "finite (insert \<infinity> (enat ` Option.these (p\<tau> \<pi>' ` {x. i \<le> x \<and> x < plength \<pi>'})))"
    unfolding eqi by (simp add: Option.these_def)
  show ?thesis unfolding pupper_def using sub fin by (intro Min_antimono) auto
qed

lemma preach_pextends:
  assumes e: "pextends \<pi>' \<pi>"
  shows "preach \<pi>' I i \<subseteq> preach \<pi> I i"
proof
  fix j assume "j \<in> preach \<pi>' I i"
  hence ij: "i \<le> j" and bnd: "enat (plower \<pi>' j) \<le> pupper \<pi>' i + right I"
    unfolding preach_def by auto
  have lo: "enat (plower \<pi> j) \<le> enat (plower \<pi>' j)"
    using plower_pextends[OF e] by simp
  have up: "pupper \<pi>' i + right I \<le> pupper \<pi> i + right I"
    using pupper_pextends[OF e] by (rule add_right_mono)
  have "enat (plower \<pi> j) \<le> pupper \<pi>' i + right I" using lo bnd by (rule order_trans)
  hence "enat (plower \<pi> j) \<le> pupper \<pi> i + right I" using up by (rule order_trans)
  thus "j \<in> preach \<pi> I i" unfolding preach_def using ij by simp
qed

lemma preach_past_pextends:
  assumes e: "pextends \<pi>' \<pi>"
  shows "preach_past \<pi>' I i \<subseteq> preach_past \<pi> I i"
proof
  fix j assume "j \<in> preach_past \<pi>' I i"
  hence ji: "j \<le> i" and bnd: "enat (plower \<pi>' i) \<le> pupper \<pi>' j + right I"
    unfolding preach_past_def by auto
  have lo: "enat (plower \<pi> i) \<le> enat (plower \<pi>' i)"
    using plower_pextends[OF e] by simp
  have up: "pupper \<pi>' j + right I \<le> pupper \<pi> j + right I"
    using pupper_pextends[OF e] by (rule add_right_mono)
  have "enat (plower \<pi> i) \<le> pupper \<pi>' j + right I" using lo bnd by (rule order_trans)
  hence "enat (plower \<pi> i) \<le> pupper \<pi> j + right I" using up by (rule order_trans)
  thus "j \<in> preach_past \<pi> I i" unfolding preach_past_def using ji by simp
qed

section \<open>A two-sided window guard\<close>

definition pifail :: "'a ptrace \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> Interval.\<I> \<Rightarrow> bool" where
  "pifail \<pi> i j I \<longleftrightarrow> (i = j \<and> \<not> mem 0 I) \<or>
    (\<forall>t t'. plower \<pi> i \<le> t \<longrightarrow> enat t \<le> pupper \<pi> i \<longrightarrow>
      plower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> pupper \<pi> j \<longrightarrow> \<not> mem (t - t') I)"

definition pufail :: "'a ptrace \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> Interval.\<I> \<Rightarrow> bool" where
  "pufail \<pi> i j I \<longleftrightarrow> (i = j \<and> \<not> mem 0 I) \<or>
    (\<forall>t t'. plower \<pi> i \<le> t \<longrightarrow> enat t \<le> pupper \<pi> i \<longrightarrow>
      plower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> pupper \<pi> j \<longrightarrow> \<not> mem (t' - t) I)"

lemma pifail_self: "\<not> mem 0 I \<Longrightarrow> pifail \<pi> i i I"
  unfolding pifail_def by blast

definition pnreach_past :: "'a ptrace \<Rightarrow> Interval.\<I> \<Rightarrow> nat \<Rightarrow> nat set" where
  "pnreach_past \<pi> I i = {j. j \<le> i \<and> \<not> pifail \<pi> i j I}"

definition pnreach :: "'a ptrace \<Rightarrow> Interval.\<I> \<Rightarrow> nat \<Rightarrow> nat set" where
  "pnreach \<pi> I i = {j. i \<le> j \<and> \<not> pufail \<pi> i j I}"

lemma pnreach_past_subset: "pnreach_past \<pi> I i \<subseteq> preach_past \<pi> I i"
proof
  fix j assume "j \<in> pnreach_past \<pi> I i"
  hence ji: "j \<le> i" and nf: "\<not> pifail \<pi> i j I" unfolding pnreach_past_def by auto
  from nf obtain t t' where
    a: "plower \<pi> i \<le> t" and b: "enat t \<le> pupper \<pi> i" and
    c: "plower \<pi> j \<le> t'" and d: "enat t' \<le> pupper \<pi> j" and e: "mem (t - t') I"
    unfolding pifail_def by blast
  have key: "enat t \<le> pupper \<pi> j + right I"
  proof (cases "t' \<le> t")
    case True
    have r: "enat (t - t') \<le> right I" using e by simp
    have "enat t = enat t' + enat (t - t')" using True by simp
    also have "\<dots> \<le> pupper \<pi> j + right I" using d r by (rule add_mono)
    finally show ?thesis .
  next
    case False
    hence "enat t \<le> enat t'" by simp
    also have "\<dots> \<le> pupper \<pi> j" using d .
    also have "\<dots> \<le> pupper \<pi> j + right I" by simp
    finally show ?thesis .
  qed
  have "enat (plower \<pi> i) \<le> enat t" using a by simp
  also have "\<dots> \<le> pupper \<pi> j + right I" using key .
  finally have "enat (plower \<pi> i) \<le> pupper \<pi> j + right I" .
  thus "j \<in> preach_past \<pi> I i" unfolding preach_past_def using ji by simp
qed

lemma pnreach_subset: "pnreach \<pi> I i \<subseteq> preach \<pi> I i"
proof
  fix j assume "j \<in> pnreach \<pi> I i"
  hence ij: "i \<le> j" and nf: "\<not> pufail \<pi> i j I" unfolding pnreach_def by auto
  from nf obtain t t' where
    a: "plower \<pi> i \<le> t" and b: "enat t \<le> pupper \<pi> i" and
    c: "plower \<pi> j \<le> t'" and d: "enat t' \<le> pupper \<pi> j" and e: "mem (t' - t) I"
    unfolding pufail_def by blast
  have key: "enat t' \<le> pupper \<pi> i + right I"
  proof (cases "t \<le> t'")
    case True
    have r: "enat (t' - t) \<le> right I" using e by simp
    have "enat t' = enat t + enat (t' - t)" using True by simp
    also have "\<dots> \<le> pupper \<pi> i + right I" using b r by (rule add_mono)
    finally show ?thesis .
  next
    case False
    hence "enat t' \<le> enat t" by simp
    also have "\<dots> \<le> pupper \<pi> i" using b .
    also have "\<dots> \<le> pupper \<pi> i + right I" by simp
    finally show ?thesis .
  qed
  have "enat (plower \<pi> j) \<le> enat t'" using c by simp
  also have "\<dots> \<le> pupper \<pi> i + right I" using key .
  finally have "enat (plower \<pi> j) \<le> pupper \<pi> i + right I" .
  thus "j \<in> preach \<pi> I i" unfolding preach_def using ij by simp
qed

lemma pupper_beyond:
  assumes "plength \<pi> \<le> j"
  shows "pupper \<pi> j = \<infinity>"
proof -
  have e: "{x. j \<le> x \<and> x < plength \<pi>} = {}" using assms by auto
  have "pupper \<pi> j = Min (insert \<infinity> (enat ` (Option.these (p\<tau> \<pi> ` {}))))"
    unfolding pupper_def e ..
  thus ?thesis by simp
qed

lemma pnreach_unbounded:
  assumes I: "right I = \<infinity>" and ij: "i < j" and jl: "plength \<pi> \<le> j"
  shows "j \<in> pnreach \<pi> I i"
proof -
  let ?t = "plower \<pi> i"
  let ?t' = "max (plower \<pi> j) (plower \<pi> i + left I)"
  have uj: "pupper \<pi> j = \<infinity>" by (rule pupper_beyond[OF jl])
  have adm_t: "enat ?t \<le> pupper \<pi> i" by (rule plower_le_pupper)
  have "left I \<le> ?t' - ?t" by simp
  moreover have "enat (?t' - ?t) \<le> right I" using I by simp
  ultimately have m: "mem (?t' - ?t) I" by simp
  have "\<not> (\<forall>t t'. plower \<pi> i \<le> t \<longrightarrow> enat t \<le> pupper \<pi> i \<longrightarrow>
             plower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> pupper \<pi> j \<longrightarrow> \<not> mem (t' - t) I)"
    using adm_t m uj by (metis max.cobounded1 order_refl enat_ord_code(3))
  moreover have "\<not> (i = j \<and> \<not> mem 0 I)" using ij by simp
  ultimately have "\<not> pufail \<pi> i j I" unfolding pufail_def by blast
  thus ?thesis unfolding pnreach_def using ij by simp
qed

lemma pnreach_past_witness:
  assumes emb: "pembed \<pi> \<sigma>" and ji: "j \<le> i" and mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I"
  shows "j \<in> pnreach_past \<pi> I i"
proof -
  have "\<not> pifail \<pi> i j I"
  proof (cases "i = j")
    case True
    hence "mem 0 I" using mem by simp
    moreover have "\<not> (\<forall>t t'. plower \<pi> i \<le> t \<longrightarrow> enat t \<le> pupper \<pi> i \<longrightarrow>
                       plower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> pupper \<pi> j \<longrightarrow> \<not> mem (t - t') I)"
      using pembed_plower_le[OF emb] pembed_le_pupper[OF emb] mem by blast
    ultimately show ?thesis unfolding pifail_def by blast
  next
    case False
    have "\<not> (\<forall>t t'. plower \<pi> i \<le> t \<longrightarrow> enat t \<le> pupper \<pi> i \<longrightarrow>
                plower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> pupper \<pi> j \<longrightarrow> \<not> mem (t - t') I)"
      using pembed_plower_le[OF emb] pembed_le_pupper[OF emb] mem by blast
    thus ?thesis unfolding pifail_def using False by blast
  qed
  thus ?thesis unfolding pnreach_past_def using ji by simp
qed

lemma pnreach_witness:
  assumes emb: "pembed \<pi> \<sigma>" and ij: "i \<le> j" and mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I"
  shows "j \<in> pnreach \<pi> I i"
proof -
  have "\<not> pufail \<pi> i j I"
  proof (cases "i = j")
    case True
    hence "mem 0 I" using mem by simp
    moreover have "\<not> (\<forall>t t'. plower \<pi> i \<le> t \<longrightarrow> enat t \<le> pupper \<pi> i \<longrightarrow>
                       plower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> pupper \<pi> j \<longrightarrow> \<not> mem (t' - t) I)"
      using pembed_plower_le[OF emb] pembed_le_pupper[OF emb] mem by blast
    ultimately show ?thesis unfolding pufail_def by blast
  next
    case False
    have "\<not> (\<forall>t t'. plower \<pi> i \<le> t \<longrightarrow> enat t \<le> pupper \<pi> i \<longrightarrow>
                plower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> pupper \<pi> j \<longrightarrow> \<not> mem (t' - t) I)"
      using pembed_plower_le[OF emb] pembed_le_pupper[OF emb] mem by blast
    thus ?thesis unfolding pufail_def using False by blast
  qed
  thus ?thesis unfolding pnreach_def using ij by simp
qed

lemma pifail_pextends:
  assumes e: "pextends \<pi>' \<pi>" and f: "pifail \<pi> i j I"
  shows "pifail \<pi>' i j I"
proof (cases "i = j \<and> \<not> mem 0 I")
  case True thus ?thesis unfolding pifail_def by blast
next
  case False
  with f have all: "\<forall>t t'. plower \<pi> i \<le> t \<longrightarrow> enat t \<le> pupper \<pi> i \<longrightarrow>
      plower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> pupper \<pi> j \<longrightarrow> \<not> mem (t - t') I"
    unfolding pifail_def by blast
  have "\<forall>t t'. plower \<pi>' i \<le> t \<longrightarrow> enat t \<le> pupper \<pi>' i \<longrightarrow>
      plower \<pi>' j \<le> t' \<longrightarrow> enat t' \<le> pupper \<pi>' j \<longrightarrow> \<not> mem (t - t') I"
  proof (intro allI impI)
    fix t t'
    assume "plower \<pi>' i \<le> t" and "enat t \<le> pupper \<pi>' i"
       and "plower \<pi>' j \<le> t'" and "enat t' \<le> pupper \<pi>' j"
    hence "plower \<pi> i \<le> t" and "enat t \<le> pupper \<pi> i"
      and "plower \<pi> j \<le> t'" and "enat t' \<le> pupper \<pi> j"
      using plower_pextends[OF e] pupper_pextends[OF e] by (meson order_trans)+
    thus "\<not> mem (t - t') I" using all by blast
  qed
  thus ?thesis unfolding pifail_def by blast
qed

lemma pufail_pextends:
  assumes e: "pextends \<pi>' \<pi>" and f: "pufail \<pi> i j I"
  shows "pufail \<pi>' i j I"
proof (cases "i = j \<and> \<not> mem 0 I")
  case True thus ?thesis unfolding pufail_def by blast
next
  case False
  with f have all: "\<forall>t t'. plower \<pi> i \<le> t \<longrightarrow> enat t \<le> pupper \<pi> i \<longrightarrow>
      plower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> pupper \<pi> j \<longrightarrow> \<not> mem (t' - t) I"
    unfolding pufail_def by blast
  have "\<forall>t t'. plower \<pi>' i \<le> t \<longrightarrow> enat t \<le> pupper \<pi>' i \<longrightarrow>
      plower \<pi>' j \<le> t' \<longrightarrow> enat t' \<le> pupper \<pi>' j \<longrightarrow> \<not> mem (t' - t) I"
  proof (intro allI impI)
    fix t t'
    assume "plower \<pi>' i \<le> t" and "enat t \<le> pupper \<pi>' i"
       and "plower \<pi>' j \<le> t'" and "enat t' \<le> pupper \<pi>' j"
    hence "plower \<pi> i \<le> t" and "enat t \<le> pupper \<pi> i"
      and "plower \<pi> j \<le> t'" and "enat t' \<le> pupper \<pi> j"
      using plower_pextends[OF e] pupper_pextends[OF e] by (meson order_trans)+
    thus "\<not> mem (t' - t) I" using all by blast
  qed
  thus ?thesis unfolding pufail_def by blast
qed

lemma pnreach_past_pextends:
  assumes e: "pextends \<pi>' \<pi>"
  shows "pnreach_past \<pi>' I i \<subseteq> pnreach_past \<pi> I i"
  unfolding pnreach_past_def using pifail_pextends[OF e] by blast

lemma pnreach_pextends:
  assumes e: "pextends \<pi>' \<pi>"
  shows "pnreach \<pi>' I i \<subseteq> pnreach \<pi> I i"
  unfolding pnreach_def using pufail_pextends[OF e] by blast

lemma pembed_pextends:
  assumes e: "pextends \<pi>' \<pi>"
    and resp: "\<And>x i. (x, i) \<in> psettled \<pi> \<Longrightarrow> x \<in> p\<Gamma> \<pi>' i \<Longrightarrow> x \<in> p\<Gamma> \<pi> i"
    and emb: "pembed \<pi>' \<sigma>"
  shows "pembed \<pi> \<sigma>"
proof -
  have stamp: "\<tau> \<sigma> i = t" if "p\<tau> \<pi> i = Some t" for i t
  proof -
    have "p\<tau> \<pi>' i = Some t" using that e unfolding pextends_def by blast
    thus ?thesis using emb by (rule p\<tau>_pembed)
  qed
  have fact: "p\<Gamma> \<pi> i \<subseteq> \<Gamma> \<sigma> i" for i
  proof -
    have "p\<Gamma> \<pi> i \<subseteq> p\<Gamma> \<pi>' i" using e unfolding pextends_def by blast
    also have "\<dots> \<subseteq> \<Gamma> \<sigma> i" using emb unfolding pembed_def by blast
    finally show ?thesis .
  qed
  have settled: "x \<in> p\<Gamma> \<pi> i" if s: "(x, i) \<in> psettled \<pi>" and g: "x \<in> \<Gamma> \<sigma> i" for x i
  proof -
    have "(x, i) \<in> psettled \<pi>'" using s e unfolding pextends_def by blast
    hence "x \<in> p\<Gamma> \<pi>' i" using g emb by (rule psettled_pembed)
    thus ?thesis by (rule resp[OF s])
  qed
  show ?thesis unfolding pembed_def
    using stamp fact settled by (auto split: option.splits)
qed

lemma pembed_conflict:
  assumes s: "(x, i) \<in> psettled \<pi>"
    and a: "x \<notin> p\<Gamma> \<pi> i"
    and b: "x \<in> p\<Gamma> \<pi>' i"
    and e1: "pembed \<pi> \<sigma>" and e2: "pembed \<pi>' \<sigma>"
  shows False
proof -
  have g: "x \<in> \<Gamma> \<sigma> i" using b e2 by (rule p\<Gamma>_pembed)
  have "x \<in> p\<Gamma> \<pi> i" using s g e1 by (rule psettled_pembed)
  with a show False by simp
qed

lemma pembed_add_fact:
  assumes emb: "pembed \<pi> \<sigma>" and ns: "(x, i) \<notin> psettled \<pi>"
  shows "pembed \<pi> (add_fact x i \<sigma>)"
  unfolding pembed_def
proof (rule allI)
  fix j
  have e: "(case p\<tau> \<pi> j of None \<Rightarrow> True | Some tv \<Rightarrow> tv = \<tau> \<sigma> j) \<and>
           p\<Gamma> \<pi> j \<subseteq> \<Gamma> \<sigma> j \<and>
           (\<forall>y. (y, j) \<in> psettled \<pi> \<longrightarrow> y \<in> \<Gamma> \<sigma> j \<longrightarrow> y \<in> p\<Gamma> \<pi> j)"
    using emb unfolding pembed_def by blast
  have c1: "case p\<tau> \<pi> j of None \<Rightarrow> True | Some tv \<Rightarrow> tv = \<tau> (add_fact x i \<sigma>) j"
    using e by (metis e \<tau>_add_fact)
  have c2: "p\<Gamma> \<pi> j \<subseteq> \<Gamma> (add_fact x i \<sigma>) j"
    using e by (auto simp: \<Gamma>_add_fact)
  have c3: "\<forall>y. (y, j) \<in> psettled \<pi> \<longrightarrow> y \<in> \<Gamma> (add_fact x i \<sigma>) j \<longrightarrow> y \<in> p\<Gamma> \<pi> j"
  proof (intro allI impI)
    fix y assume st: "(y, j) \<in> psettled \<pi>" and gy: "y \<in> \<Gamma> (add_fact x i \<sigma>) j"
    have yg: "y \<in> \<Gamma> \<sigma> j"
    proof (cases "j = i")
      case True
      have "y \<in> insert x (\<Gamma> \<sigma> j)" using gy True by (simp add: \<Gamma>_add_fact)
      moreover have "y \<noteq> x" using st ns True by auto
      ultimately show ?thesis by simp
    next
      case False
      thus ?thesis using gy by (simp add: \<Gamma>_add_fact)
    qed
    show "y \<in> p\<Gamma> \<pi> j" using st yg emb by (rule psettled_pembed)
  qed
  show "(case p\<tau> \<pi> j of None \<Rightarrow> True | Some tv \<Rightarrow> tv = \<tau> (add_fact x i \<sigma>) j) \<and>
        p\<Gamma> \<pi> j \<subseteq> \<Gamma> (add_fact x i \<sigma>) j \<and>
        (\<forall>y. (y, j) \<in> psettled \<pi> \<longrightarrow> y \<in> \<Gamma> (add_fact x i \<sigma>) j \<longrightarrow> y \<in> p\<Gamma> \<pi> j)"
    using c1 c2 c3 by blast
qed

definition ptp_complete :: "'a ptrace \<Rightarrow> nat \<Rightarrow> bool" where
  "ptp_complete \<pi> i \<longleftrightarrow> (\<forall>x. (x, i) \<in> psettled \<pi>)"

lemma ptp_complete_exact:
  assumes tc: "ptp_complete \<pi> i" and emb: "pembed \<pi> \<sigma>"
  shows "p\<Gamma> \<pi> i = \<Gamma> \<sigma> i"
proof
  show "p\<Gamma> \<pi> i \<subseteq> \<Gamma> \<sigma> i" using emb unfolding pembed_def by blast
next
  show "\<Gamma> \<sigma> i \<subseteq> p\<Gamma> \<pi> i"
  proof
    fix x assume g: "x \<in> \<Gamma> \<sigma> i"
    have s: "(x, i) \<in> psettled \<pi>" using tc unfolding ptp_complete_def by blast
    show "x \<in> p\<Gamma> \<pi> i" using s g emb by (rule psettled_pembed)
  qed
qed

lemma pknown_pextends: "pextends \<pi>' \<pi> \<Longrightarrow> pknown \<pi> i \<Longrightarrow> pknown \<pi>' i"
  unfolding pknown_def pextends_def by fastforce

lemma pknown_plength: "pknown \<pi> i \<Longrightarrow> i < plength \<pi>"
proof -
  assume "pknown \<pi> i"
  then obtain j where ji: "i \<le> j" and d: "p\<Gamma> \<pi> j \<noteq> {} \<or> p\<tau> \<pi> j \<noteq> None"
    unfolding pknown_def by blast
  have "j < plength \<pi>" using d
  proof (elim disjE)
    assume "p\<Gamma> \<pi> j \<noteq> {}"
    then obtain x where "x \<in> p\<Gamma> \<pi> j" by blast
    thus ?thesis by (rule p\<Gamma>_plength)
  next
    assume "p\<tau> \<pi> j \<noteq> None" thus ?thesis by (rule p\<tau>_plength)
  qed
  with ji show ?thesis by simp
qed

end
