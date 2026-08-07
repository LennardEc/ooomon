theory RefinedTruth
  imports BaseRefined
begin

section \<open>Environment agreement: partial maps versus de Bruijn environments\<close>

text \<open>The refined monitor semantics carries a partial valuation @{typ "nat \<rightharpoonup> event_data"};
  MFODL @{const Formula.sat} carries a de Bruijn environment @{typ "event_data list"}.  The two
  are related by agreement on the free variables, which both the @{const Formula.Exists} shift
  and term evaluation preserve.\<close>

definition env_agree :: "nat set \<Rightarrow> (nat \<rightharpoonup> event_data) \<Rightarrow> event_data list \<Rightarrow> bool" where
  "env_agree X m v \<longleftrightarrow> (\<forall>x \<in> X. v ! x = the (m x))"

lemma env_agree_mono: "env_agree Y m v \<Longrightarrow> X \<subseteq> Y \<Longrightarrow> env_agree X m v"
  unfolding env_agree_def by auto

lemma eval_trm_env_agree:
  "env_agree (Formula.fv_trm t) m v \<Longrightarrow> eval_trm m t = Formula.eval_trm v t"
  unfolding env_agree_def by (induct t) auto

lemma env_agree_Exists:
  "env_agree (FV_tra (Exists \<alpha>)) m v \<Longrightarrow> env_agree (FV_tra \<alpha>) (case_nat (Some z) m) (z # v)"
  unfolding env_agree_def by (auto simp: fvi_Suc split: nat.splits)

section \<open>Coherence of a settledness family\<close>

definition coherent_rt ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data settled \<Rightarrow> bool" where
  "coherent_rt \<pi> S \<longleftrightarrow>
     (\<forall>r ts. S (Pred r ts) \<subseteq> {(v, i). ((r, map (eval_trm v) ts), i) \<in> rsettled \<pi>}) \<and>
     (\<forall>t1 t2. S (Equality t1 t2) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None}) \<and>
     (\<forall>\<alpha> x t. S (ExtendEq \<alpha> x t) \<subseteq> S \<alpha>) \<and>
     (\<forall>\<alpha> n a b. S (FilterEq \<alpha> n a b) \<subseteq> S \<alpha>) \<and>
     (\<forall>\<alpha> \<beta>. S (Union \<alpha> \<beta>) \<subseteq> S \<alpha> \<inter> S \<beta>) \<and>
     (\<forall>\<alpha> \<beta>. S (Join \<alpha> \<beta>) \<subseteq> S \<alpha> \<inter> S \<beta>) \<and>
     (\<forall>\<alpha> \<beta>. S (AntiJoin \<alpha> \<beta>) \<subseteq> S \<alpha> \<inter> S \<beta>) \<and>
     (\<forall>\<alpha>. S (Exists \<alpha>) \<subseteq> {(v, i). \<forall>z. (case_nat (Some z) v, i) \<in> S \<alpha>}) \<and>
     (\<forall>I \<beta>. S (Prev I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta>)}) \<and>
     (\<forall>I \<beta>. S (Next I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S \<beta>}) \<and>
     (\<forall>\<alpha> I \<beta>. S (Since \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> rreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))}) \<and>
     (\<forall>\<alpha> I \<beta>. S (NegSince \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> rreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))}) \<and>
     (\<forall>\<alpha> I \<beta>. S (Until \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> rreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))}) \<and>
     (\<forall>\<alpha> I \<beta>. S (NegUntil \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> rreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))})"

section \<open>Reading off a coherent family\<close>

text \<open>One destruction rule per constructor.  Each is the corresponding conjunct of
  @{const coherent_rt}, instantiated and stripped of its set comprehension, so that the
  induction below can quote a single named fact instead of unfolding a fourteen-fold
  conjunction in every case.\<close>

lemma coh_Pred:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Pred r ts)"
  shows "((r, map (eval_trm v) ts), i) \<in> rsettled \<pi>"
proof -
  have "S (Pred r ts) \<subseteq> {(v, i). ((r, map (eval_trm v) ts), i) \<in> rsettled \<pi>}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_Equality:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Equality t1 t2)"
  shows "r\<tau> \<pi> i \<noteq> None"
proof -
  have "S (Equality t1 t2) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_ExtendEq:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (ExtendEq \<alpha> x t)"
  shows "(v, i) \<in> S \<alpha>"
proof -
  have "S (ExtendEq \<alpha> x t) \<subseteq> S \<alpha>" using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_FilterEq:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (FilterEq \<alpha> n t1 t2)"
  shows "(v, i) \<in> S \<alpha>"
proof -
  have "S (FilterEq \<alpha> n t1 t2) \<subseteq> S \<alpha>" using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_Union:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (tra.Union \<alpha> \<beta>)"
  shows "(v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>"
proof -
  have "S (tra.Union \<alpha> \<beta>) \<subseteq> S \<alpha> \<inter> S \<beta>" using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_Join:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Join \<alpha> \<beta>)"
  shows "(v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>"
proof -
  have "S (Join \<alpha> \<beta>) \<subseteq> S \<alpha> \<inter> S \<beta>" using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_AntiJoin:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (AntiJoin \<alpha> \<beta>)"
  shows "(v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>"
proof -
  have "S (AntiJoin \<alpha> \<beta>) \<subseteq> S \<alpha> \<inter> S \<beta>" using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_Exists:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Exists \<alpha>)"
  shows "(case_nat (Some z) v, i) \<in> S \<alpha>"
proof -
  have "S (Exists \<alpha>) \<subseteq> {(v, i). \<forall>z. (case_nat (Some z) v, i) \<in> S \<alpha>}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_Prev:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Prev I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta>)"
proof -
  have "S (Prev I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta>)}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_Next:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Next I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S \<beta>"
proof -
  have "S (Next I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S \<beta>}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_Since:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Since \<alpha> I \<beta>)"
      and j: "j \<in> rreach_past \<pi> I i"
  shows "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and> (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>)"
proof -
  have "S (Since \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> rreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m j by auto
qed

lemma coh_NegSince:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (NegSince \<alpha> I \<beta>)"
      and j: "j \<in> rreach_past \<pi> I i"
  shows "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and> (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>)"
proof -
  have "S (NegSince \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> rreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m j by auto
qed

lemma coh_Until:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Until \<alpha> I \<beta>)" and j: "j \<in> rreach \<pi> I i"
  shows "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and> (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>)"
proof -
  have "S (Until \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> rreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))}"
    using c unfolding coherent_rt_def by blast
  thus ?thesis using m j by auto
qed

lemma coh_NegUntil:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (NegUntil \<alpha> I \<beta>)" and j: "j \<in> rreach \<pi> I i"
  shows "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and> (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>)"
proof -
  have "S (NegUntil \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> rreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))}"
    using c unfolding coherent_rt_def by blast
  thus ?thesis using m j by auto
qed

text \<open>The four temporal conditions demand a known timestamp at the query point unconditionally,
  outside the quantifier over the window.  The rules above cannot deliver that fact when the window
  is empty, since they take a member of it as a hypothesis, so the unconditional half is extracted
  separately here.\<close>

lemma coh_Since_\<tau>:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Since \<alpha> I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None"
proof -
  have "S (Since \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> rreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_NegSince_\<tau>:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (NegSince \<alpha> I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None"
proof -
  have "S (NegSince \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> rreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))}"
    using c unfolding coherent_rt_def by blast
  thus ?thesis using m by auto
qed

lemma coh_Until_\<tau>:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Until \<alpha> I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None"
proof -
  have "S (Until \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> rreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))}"
    using c unfolding coherent_rt_def by blast
  thus ?thesis using m by auto
qed

lemma coh_NegUntil_\<tau>:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (NegUntil \<alpha> I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None"
proof -
  have "S (NegUntil \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> rreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))}"
    using c unfolding coherent_rt_def by blast
  thus ?thesis using m by auto
qed

section \<open>Soundness and completeness of the refined semantics\<close>

text \<open>The main theorem of the section, and the one that decides whether the refinement is a
  generalisation or a mistake.  Both legs are proved at once, by a single induction on the
  formula, because negation swaps them: the soundness leg of @{term "AntiJoin \<alpha> \<beta>"} needs the
  completeness leg of @{term \<beta>}, and its completeness leg needs the soundness leg of
  @{term \<beta>}.

  Compare the statement with the prefix development's soundness and completeness theorem.  Soundness is unchanged.
  In completeness the hypothesis \<open>i < wm \<pi> \<alpha>\<close> has become @{term "(m, i) \<in> S \<alpha>"}: the
  monitor is required to report a satisfaction not once the whole prefix below @{term i} has
  settled, but once this valuation at this time-point has.  Everything else in the proof is
  the same argument; what changes is where each case gets its settledness from, and that is
  what the coherence conditions supply.\<close>

theorem ooomon_rt_sound_complete:
  assumes emb: "rembed \<pi> \<sigma>" and coh: "coherent_rt \<pi> S"
  shows "(\<forall>m v i. env_agree (FV_tra \<alpha>) m v \<longrightarrow> ooomon_rt S \<pi> m i \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha>) \<and>
         (\<forall>m v i. env_agree (FV_tra \<alpha>) m v \<longrightarrow> (m, i) \<in> S \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha> \<longrightarrow>
                  ooomon_rt S \<pi> m i \<alpha>)"
proof (induct \<alpha>)
  case (Pred r ts)
  have eq: "map (eval_trm m) ts = map (Formula.eval_trm v) ts"
    if "env_agree (FV_tra (Pred r ts)) m v" for m v
    using that by (intro map_cong[OF refl] eval_trm_env_agree) (force simp: env_agree_def)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Pred r ts)) m v"
      and mon: "ooomon_rt S \<pi> m i (Pred r ts)"
    have "(r, map (eval_trm m) ts) \<in> \<Gamma> \<sigma> i" using mon emb by (auto dest: r\<Gamma>_rembed)
    thus "ooosat \<sigma> v i (Pred r ts)" unfolding ooosat_def by (simp add: eq[OF ag])
  next
    fix m v i assume ag: "env_agree (FV_tra (Pred r ts)) m v"
      and s: "(m, i) \<in> S (Pred r ts)" and sat: "ooosat \<sigma> v i (Pred r ts)"
    have g: "(r, map (eval_trm m) ts) \<in> \<Gamma> \<sigma> i"
      using sat unfolding ooosat_def by (simp add: eq[OF ag])
    have st: "((r, map (eval_trm m) ts), i) \<in> rsettled \<pi>" using coh s by (rule coh_Pred)
    show "ooomon_rt S \<pi> m i (Pred r ts)" using rsettled_rembed[OF st g emb] by simp
  qed
next
  case (ExtendEq a x t)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (ExtendEq a x t)) m v"
      and mon: "ooomon_rt S \<pi> m i (ExtendEq a x t)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have et: "eval_trm m t = Formula.eval_trm v t"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have vx: "v ! x = the (m x)" using ag by (auto simp: env_agree_def)
    show "ooosat \<sigma> v i (ExtendEq a x t)"
      using ExtendEq mon aga et vx by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (ExtendEq a x t)) m v"
      and s: "(m, i) \<in> S (ExtendEq a x t)" and sat: "ooosat \<sigma> v i (ExtendEq a x t)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have sa: "(m, i) \<in> S a" using coh s by (rule coh_ExtendEq)
    have et: "eval_trm m t = Formula.eval_trm v t"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have vx: "v ! x = the (m x)" using ag by (auto simp: env_agree_def)
    show "ooomon_rt S \<pi> m i (ExtendEq a x t)"
      using ExtendEq sat sa aga et vx by (auto simp: ooosat_def)
  qed
next
  case (FilterEq a neg t1 t2)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (FilterEq a neg t1 t2)) m v"
      and mon: "ooomon_rt S \<pi> m i (FilterEq a neg t1 t2)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have e1: "eval_trm m t1 = Formula.eval_trm v t1"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have e2: "eval_trm m t2 = Formula.eval_trm v t2"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    show "ooosat \<sigma> v i (FilterEq a neg t1 t2)"
      using FilterEq mon aga e1 e2 by (auto simp: ooosat_def split: if_splits)
  next
    fix m v i assume ag: "env_agree (FV_tra (FilterEq a neg t1 t2)) m v"
      and s: "(m, i) \<in> S (FilterEq a neg t1 t2)" and sat: "ooosat \<sigma> v i (FilterEq a neg t1 t2)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have sa: "(m, i) \<in> S a" using coh s by (rule coh_FilterEq)
    have e1: "eval_trm m t1 = Formula.eval_trm v t1"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have e2: "eval_trm m t2 = Formula.eval_trm v t2"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    show "ooomon_rt S \<pi> m i (FilterEq a neg t1 t2)"
      using FilterEq sat sa aga e1 e2 by (auto simp: ooosat_def split: if_splits)
  qed
next
  case (Equality t1 t2)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Equality t1 t2)) m v"
      and mon: "ooomon_rt S \<pi> m i (Equality t1 t2)"
    have e1: "eval_trm m t1 = Formula.eval_trm v t1"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have e2: "eval_trm m t2 = Formula.eval_trm v t2"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    show "ooosat \<sigma> v i (Equality t1 t2)" using mon e1 e2 by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Equality t1 t2)) m v"
      and s: "(m, i) \<in> S (Equality t1 t2)" and sat: "ooosat \<sigma> v i (Equality t1 t2)"
    have e1: "eval_trm m t1 = Formula.eval_trm v t1"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have e2: "eval_trm m t2 = Formula.eval_trm v t2"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have "r\<tau> \<pi> i \<noteq> None" using coh s by (rule coh_Equality)
    thus "ooomon_rt S \<pi> m i (Equality t1 t2)" using sat e1 e2 by (auto simp: ooosat_def)
  qed
next
  case (Union a b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (tra.Union a b)) m v"
      and mon: "ooomon_rt S \<pi> m i (tra.Union a b)"
    have "env_agree (FV_tra a) m v" and "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    thus "ooosat \<sigma> v i (tra.Union a b)" using Union mon by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (tra.Union a b)) m v"
      and s: "(m, i) \<in> S (tra.Union a b)" and sat: "ooosat \<sigma> v i (tra.Union a b)"
    have "env_agree (FV_tra a) m v" and "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    thus "ooomon_rt S \<pi> m i (tra.Union a b)"
      using Union sat coh_Union[OF coh s] by (auto simp: ooosat_def)
  qed
next
  case (Join a b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Join a b)) m v"
      and mon: "ooomon_rt S \<pi> m i (Join a b)"
    have "env_agree (FV_tra a) m v" and "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    thus "ooosat \<sigma> v i (Join a b)" using Join mon by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Join a b)) m v"
      and s: "(m, i) \<in> S (Join a b)" and sat: "ooosat \<sigma> v i (Join a b)"
    have "env_agree (FV_tra a) m v" and "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    thus "ooomon_rt S \<pi> m i (Join a b)"
      using Join sat coh_Join[OF coh s] by (auto simp: ooosat_def)
  qed
next
  case (AntiJoin a b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (AntiJoin a b)) m v"
      and mon: "ooomon_rt S \<pi> m i (AntiJoin a b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    have sb: "(m, i) \<in> S b" using mon by simp
    have "ooosat \<sigma> v i a" using AntiJoin mon aga by (auto simp: ooosat_def)
    moreover have "\<not> ooosat \<sigma> v i b" using AntiJoin mon agb sb by auto
    ultimately show "ooosat \<sigma> v i (AntiJoin a b)" by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (AntiJoin a b)) m v"
      and s: "(m, i) \<in> S (AntiJoin a b)" and sat: "ooosat \<sigma> v i (AntiJoin a b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    have sa: "(m, i) \<in> S a" and sb: "(m, i) \<in> S b" using coh_AntiJoin[OF coh s] by auto
    have "ooomon_rt S \<pi> m i a" using AntiJoin sat sa aga by (auto simp: ooosat_def)
    moreover have "\<not> ooomon_rt S \<pi> m i b" using AntiJoin sat agb by (auto simp: ooosat_def)
    ultimately show "ooomon_rt S \<pi> m i (AntiJoin a b)" using sb by auto
  qed
next
  case (Exists a)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Exists a)) m v"
      and mon: "ooomon_rt S \<pi> m i (Exists a)"
    from mon obtain z where z: "ooomon_rt S \<pi> (case_nat (Some z) m) i a" by auto
    have "env_agree (FV_tra a) (case_nat (Some z) m) (z # v)" using ag by (rule env_agree_Exists)
    with Exists z have "ooosat \<sigma> (z # v) i a" by auto
    thus "ooosat \<sigma> v i (Exists a)" by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Exists a)) m v"
      and s: "(m, i) \<in> S (Exists a)" and sat: "ooosat \<sigma> v i (Exists a)"
    from sat obtain z where z: "ooosat \<sigma> (z # v) i a" by (auto simp: ooosat_def)
    have "env_agree (FV_tra a) (case_nat (Some z) m) (z # v)" using ag by (rule env_agree_Exists)
    moreover have "(case_nat (Some z) m, i) \<in> S a" using coh s by (rule coh_Exists)
    ultimately have "ooomon_rt S \<pi> (case_nat (Some z) m) i a" using Exists z by auto
    thus "ooomon_rt S \<pi> m i (Exists a)" by auto
  qed
next
  case (Next Iv a)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Next Iv a)) m v"
      and mon: "ooomon_rt S \<pi> m i (Next Iv a)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have "mem (\<tau> \<sigma> (Suc i) - \<tau> \<sigma> i) Iv"
      using mon rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by auto
    moreover have "ooosat \<sigma> v (Suc i) a" using Next mon aga by auto
    ultimately show "ooosat \<sigma> v i (Next Iv a)" by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Next Iv a)) m v"
      and s: "(m, i) \<in> S (Next Iv a)" and sat: "ooosat \<sigma> v i (Next Iv a)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have ti: "r\<tau> \<pi> i \<noteq> None" and ts: "r\<tau> \<pi> (Suc i) \<noteq> None" and sa: "(m, Suc i) \<in> S a"
      using coh_Next[OF coh s] by auto
    have mem: "mem (\<tau> \<sigma> (Suc i) - \<tau> \<sigma> i) Iv" using sat by (auto simp: ooosat_def)
    have "ooomon_rt S \<pi> m (Suc i) a" using Next sat sa aga by (auto simp: ooosat_def)
    thus "ooomon_rt S \<pi> m i (Next Iv a)"
      using rts_cond_collapse_fut[OF ti ts emb mem] by auto
  qed
next
  case (Prev Iv a)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Prev Iv a)) m v"
      and mon: "ooomon_rt S \<pi> m i (Prev Iv a)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    show "ooosat \<sigma> v i (Prev Iv a)"
      using Prev mon aga rembed_rlower_le[OF emb] rembed_le_rupper[OF emb]
      by (auto simp: ooosat_def split: nat.splits)
  next
    fix m v i assume ag: "env_agree (FV_tra (Prev Iv a)) m v"
      and s: "(m, i) \<in> S (Prev Iv a)" and sat: "ooosat \<sigma> v i (Prev Iv a)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    from sat obtain j where ij: "i = Suc j" by (auto simp: ooosat_def split: nat.splits)
    have ti: "r\<tau> \<pi> i \<noteq> None" and tj: "r\<tau> \<pi> j \<noteq> None" and sa: "(m, j) \<in> S a"
      using coh_Prev[OF coh s] ij by auto
    have mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv" using sat ij by (auto simp: ooosat_def)
    have "ooomon_rt S \<pi> m j a" using Prev sat sa ij aga by (auto simp: ooosat_def)
    thus "ooomon_rt S \<pi> m i (Prev Iv a)"
      using ij rts_cond_collapse[OF ti tj emb mem] by auto
  qed
next
  case (Since a Iv b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Since a Iv b)) m v"
      and mon: "ooomon_rt S \<pi> m i (Since a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from mon obtain j where ji: "j \<le> i"
      and ts: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                      rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t - t') Iv"
      and mb: "ooomon_rt S \<pi> m j b" and ma: "\<forall>k \<in> {j<..i}. ooomon_rt S \<pi> m k a" by auto
    have mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv"
      using ts rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by blast
    have "ooosat \<sigma> v j b" using Since mb agb by auto
    moreover have "\<And>k. k \<in> {j<..i} \<Longrightarrow> ooosat \<sigma> v k a" using Since ma aga by auto
    ultimately show "ooosat \<sigma> v i (Since a Iv b)" using ji mem by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Since a Iv b)) m v"
      and s: "(m, i) \<in> S (Since a Iv b)" and sat: "ooosat \<sigma> v i (Since a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from sat obtain j where ji: "j \<le> i" and mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {j<..i}. ooosat \<sigma> v k a"
      by (auto simp: ooosat_def)
    have jr: "j \<in> rreach_past \<pi> Iv i" using rreach_past_witness[OF emb ji mem] .
    have ti: "r\<tau> \<pi> i \<noteq> None" and tj: "r\<tau> \<pi> j \<noteq> None" and csb: "(m, j) \<in> S b"
      and csa: "\<forall>k \<in> {j<..i}. (m, k) \<in> S a"
      using coh_Since[OF coh s jr] by auto
    have "ooomon_rt S \<pi> m j b" using Since sb agb csb by auto
    moreover have "\<And>k. k \<in> {j<..i} \<Longrightarrow> ooomon_rt S \<pi> m k a" using Since sa aga csa by auto
    ultimately show "ooomon_rt S \<pi> m i (Since a Iv b)"
      using ji rts_cond_collapse[OF ti tj emb mem] by auto
  qed
next
  case (Until a Iv b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Until a Iv b)) m v"
      and mon: "ooomon_rt S \<pi> m i (Until a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from mon obtain j where ij: "i \<le> j"
      and ts: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                      rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t' - t) Iv"
      and mb: "ooomon_rt S \<pi> m j b" and ma: "\<forall>k \<in> {i..<j}. ooomon_rt S \<pi> m k a" by auto
    have mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) Iv"
      using ts rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by blast
    have "ooosat \<sigma> v j b" using Until mb agb by auto
    moreover have "\<And>k. k \<in> {i..<j} \<Longrightarrow> ooosat \<sigma> v k a" using Until ma aga by auto
    ultimately show "ooosat \<sigma> v i (Until a Iv b)" using ij mem by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Until a Iv b)) m v"
      and s: "(m, i) \<in> S (Until a Iv b)" and sat: "ooosat \<sigma> v i (Until a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from sat obtain j where ij: "i \<le> j" and mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) Iv"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {i..<j}. ooosat \<sigma> v k a"
      by (auto simp: ooosat_def)
    have jr: "j \<in> rreach \<pi> Iv i" using rreach_witness[OF emb ij mem] .
    have ti: "r\<tau> \<pi> i \<noteq> None" and tj: "r\<tau> \<pi> j \<noteq> None" and csb: "(m, j) \<in> S b"
      and csa: "\<forall>k \<in> {i..<j}. (m, k) \<in> S a"
      using coh_Until[OF coh s jr] by auto
    have "ooomon_rt S \<pi> m j b" using Until sb agb csb by auto
    moreover have "\<And>k. k \<in> {i..<j} \<Longrightarrow> ooomon_rt S \<pi> m k a" using Until sa aga csa by auto
    ultimately show "ooomon_rt S \<pi> m i (Until a Iv b)"
      using ij rts_cond_collapse_fut[OF ti tj emb mem] by auto
  qed
next
  case (NegSince a Iv b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (NegSince a Iv b)) m v"
      and mon: "ooomon_rt S \<pi> m i (NegSince a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from mon obtain j where ji: "j \<le> i"
      and ts: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                      rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t - t') Iv"
      and mb: "ooomon_rt S \<pi> m j b"
      and ma: "\<forall>k \<in> {j<..i}. (m, k) \<in> S a \<and> \<not> ooomon_rt S \<pi> m k a" by auto
    have mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv"
      using ts rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by blast
    have "ooosat \<sigma> v j b" using NegSince mb agb by auto
    moreover have "\<And>k. k \<in> {j<..i} \<Longrightarrow> \<not> ooosat \<sigma> v k a" using NegSince ma aga by blast
    ultimately show "ooosat \<sigma> v i (NegSince a Iv b)" using ji mem by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (NegSince a Iv b)) m v"
      and s: "(m, i) \<in> S (NegSince a Iv b)" and sat: "ooosat \<sigma> v i (NegSince a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from sat obtain j where ji: "j \<le> i" and mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {j<..i}. \<not> ooosat \<sigma> v k a"
      by (auto simp: ooosat_def)
    have jr: "j \<in> rreach_past \<pi> Iv i" using rreach_past_witness[OF emb ji mem] .
    have ti: "r\<tau> \<pi> i \<noteq> None" and tj: "r\<tau> \<pi> j \<noteq> None" and csb: "(m, j) \<in> S b"
      and csa: "\<forall>k \<in> {j<..i}. (m, k) \<in> S a"
      using coh_NegSince[OF coh s jr] by auto
    have "ooomon_rt S \<pi> m j b" using NegSince sb agb csb by auto
    moreover have "\<And>k. k \<in> {j<..i} \<Longrightarrow> (m, k) \<in> S a \<and> \<not> ooomon_rt S \<pi> m k a"
    proof -
      fix k assume k: "k \<in> {j<..i}"
      have kwa: "(m, k) \<in> S a" using k csa by auto
      have nsa: "\<not> ooosat \<sigma> v k a" using sa k by auto
      have "ooomon_rt S \<pi> m k a \<Longrightarrow> ooosat \<sigma> v k a" using NegSince(1) aga by blast
      thus "(m, k) \<in> S a \<and> \<not> ooomon_rt S \<pi> m k a" using kwa nsa by auto
    qed
    ultimately show "ooomon_rt S \<pi> m i (NegSince a Iv b)"
      using ji rts_cond_collapse[OF ti tj emb mem] by auto
  qed
next
  case (NegUntil a Iv b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (NegUntil a Iv b)) m v"
      and mon: "ooomon_rt S \<pi> m i (NegUntil a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from mon obtain j where ij: "i \<le> j"
      and ts: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                      rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t' - t) Iv"
      and mb: "ooomon_rt S \<pi> m j b"
      and ma: "\<forall>k \<in> {i..<j}. (m, k) \<in> S a \<and> \<not> ooomon_rt S \<pi> m k a" by auto
    have mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) Iv"
      using ts rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by blast
    have "ooosat \<sigma> v j b" using NegUntil mb agb by auto
    moreover have "\<And>k. k \<in> {i..<j} \<Longrightarrow> \<not> ooosat \<sigma> v k a" using NegUntil ma aga by blast
    ultimately show "ooosat \<sigma> v i (NegUntil a Iv b)" using ij mem by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (NegUntil a Iv b)) m v"
      and s: "(m, i) \<in> S (NegUntil a Iv b)" and sat: "ooosat \<sigma> v i (NegUntil a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from sat obtain j where ij: "i \<le> j" and mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) Iv"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {i..<j}. \<not> ooosat \<sigma> v k a"
      by (auto simp: ooosat_def)
    have jr: "j \<in> rreach \<pi> Iv i" using rreach_witness[OF emb ij mem] .
    have ti: "r\<tau> \<pi> i \<noteq> None" and tj: "r\<tau> \<pi> j \<noteq> None" and csb: "(m, j) \<in> S b"
      and csa: "\<forall>k \<in> {i..<j}. (m, k) \<in> S a"
      using coh_NegUntil[OF coh s jr] by auto
    have "ooomon_rt S \<pi> m j b" using NegUntil sb agb csb by auto
    moreover have "\<And>k. k \<in> {i..<j} \<Longrightarrow> (m, k) \<in> S a \<and> \<not> ooomon_rt S \<pi> m k a"
    proof -
      fix k assume k: "k \<in> {i..<j}"
      have kwa: "(m, k) \<in> S a" using k csa by auto
      have nsa: "\<not> ooosat \<sigma> v k a" using sa k by auto
      have "ooomon_rt S \<pi> m k a \<Longrightarrow> ooosat \<sigma> v k a" using NegUntil(1) aga by blast
      thus "(m, k) \<in> S a \<and> \<not> ooomon_rt S \<pi> m k a" using kwa nsa by auto
    qed
    ultimately show "ooomon_rt S \<pi> m i (NegUntil a Iv b)"
      using ij rts_cond_collapse_fut[OF ti tj emb mem] by auto
  qed
qed

text \<open>The two legs, separated.  Soundness does not depend on the verdict being SETTLED: the
  hypothesis @{term "(m, i) \<in> S \<alpha>"} is absent, so what the monitor reports is true of every
  completion whether or not the trace has committed to that verdict.

  It does still require the family to be COHERENT, and unavoidably so.  The soundness of an
  @{const AntiJoin} rests on the completeness of its right argument: the monitor may report
  @{term "\<alpha> \<and> \<not> \<beta>"} only because it has established that @{term \<beta>} would have been reported had
  it held, and that is a completeness claim, discharged by the settledness guard.  Soundness and
  completeness can be STATED apart but not PROVED apart, which is why the theorem above is a
  single induction.

  Completeness is where the refinement lives, and its hypothesis is now a statement about the
  single verdict being claimed rather than about the whole prefix beneath it.\<close>

theorem ooomon_rt_sound:
  "ooomon_rt S \<pi> m i \<alpha> \<Longrightarrow> rembed \<pi> \<sigma> \<Longrightarrow> coherent_rt \<pi> S \<Longrightarrow>
   env_agree (FV_tra \<alpha>) m v \<Longrightarrow> ooosat \<sigma> v i \<alpha>"
  using ooomon_rt_sound_complete by blast

theorem ooomon_rt_complete:
  "ooosat \<sigma> v i \<alpha> \<Longrightarrow> (m, i) \<in> S \<alpha> \<Longrightarrow> rembed \<pi> \<sigma> \<Longrightarrow> coherent_rt \<pi> S \<Longrightarrow>
   env_agree (FV_tra \<alpha>) m v \<Longrightarrow> ooomon_rt S \<pi> m i \<alpha>"
  using ooomon_rt_sound_complete by blast

end
