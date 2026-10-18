theory Hierarchy
  imports Validity
begin

text \<open>Every coherent family is valid, and every valid family settles only pairs on which all
  completions agree.  Each of the three classes has a greatest member.  Coherent families are
  closed under unions and non-empty intersections, valid families under unions only.  On a trace
  with one time-point the three greatest members differ.\<close>

section \<open>Coherence as a bound\<close>

text \<open>Each condition of @{const coherent_rt} bounds the pairs a family settles for a formula by an
  expression in the trace and in the family at the arguments.  The family occurs there only
  positively, and the escapes are computed at the empty family.  The coherent families are
  therefore exactly the families below their own bound.\<close>

primrec coh_bound ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data settled \<Rightarrow> event_data settled" where
  "coh_bound \<pi> S (Pred r ts) = {(v, i). ((r, map (Formula.eval_trm v) ts), i) \<in> rsettled \<pi> \<or>
                                         (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> i}"
| "coh_bound \<pi> S (ExtendEq \<alpha> x t) = S \<alpha>"
| "coh_bound \<pi> S (FilterEq \<alpha> n t1 t2) = S \<alpha>"
| "coh_bound \<pi> S (Equality t1 t2) = {(v, i). known \<pi> i}"
| "coh_bound \<pi> S (tra.Union \<alpha> \<beta>) = (S \<alpha> \<inter> S \<beta>) \<union> {(v, i). rdec \<pi> v i (tra.Union \<alpha> \<beta>)}"
| "coh_bound \<pi> S (Join \<alpha> \<beta>) = S \<alpha> \<inter> S \<beta>"
| "coh_bound \<pi> S (AntiJoin \<alpha> \<beta>) = (S \<alpha> \<inter> S \<beta>) \<union> {(v, i). rdec \<pi> v i \<beta>}"
| "coh_bound \<pi> S (Exists \<alpha>) = {(v, i). \<forall>z. (z # v, i) \<in> S \<alpha>} \<union> {(v, i). rdec \<pi> v i (Exists \<alpha>)}"
| "coh_bound \<pi> S (Next I \<beta>) =
     {(v, i). r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S \<beta>} \<union> {(v, i). rdec \<pi> v i (Next I \<beta>)}"
| "coh_bound \<pi> S (Prev I \<beta>) =
     {(v, i). r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta>)} \<union> {(v, i). rdec \<pi> v i (Prev I \<beta>)}"
| "coh_bound \<pi> S (Since \<alpha> I \<beta>) =
     {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                 (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Since \<alpha> I \<beta>)}"
| "coh_bound \<pi> S (Until \<alpha> I \<beta>) =
     {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                 (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Until \<alpha> I \<beta>)}"
| "coh_bound \<pi> S (NegSince \<alpha> I \<beta>) =
     {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                 (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))} \<union>
     {(v, i). killed_past \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegSince \<alpha> I \<beta>)}"
| "coh_bound \<pi> S (NegUntil \<alpha> I \<beta>) =
     {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                 (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union>
     {(v, i). killed_fut \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegUntil \<alpha> I \<beta>)}"

lemma coherent_rt_bound: "coherent_rt \<pi> S \<longleftrightarrow> (\<forall>\<alpha>. S \<alpha> \<subseteq> coh_bound \<pi> S \<alpha>)"
proof
  assume c: "coherent_rt \<pi> S"
  show "\<forall>\<alpha>. S \<alpha> \<subseteq> coh_bound \<pi> S \<alpha>"
  proof
    fix \<alpha> show "S \<alpha> \<subseteq> coh_bound \<pi> S \<alpha>"
      using c unfolding coherent_rt_def by (cases \<alpha>) simp_all
  qed
next
  assume b: "\<forall>\<alpha>. S \<alpha> \<subseteq> coh_bound \<pi> S \<alpha>"
  have b': "S \<alpha> \<subseteq> coh_bound \<pi> S \<alpha>" for \<alpha> using b by blast
  show "coherent_rt \<pi> S"
    unfolding coherent_rt_def by (intro conjI allI; rule subset_trans[OF b']; simp)
qed

text \<open>The bound grows with the family, and it commutes with non-empty intersections because the
  escapes do not depend on the family.\<close>

lemma coh_bound_mono:
  assumes le: "\<And>\<beta>. S \<beta> \<subseteq> S' \<beta>"
  shows "coh_bound \<pi> S \<alpha> \<subseteq> coh_bound \<pi> S' \<alpha>"
  using le by (cases \<alpha>) (auto simp: subset_eq)

lemma coh_bound_INF:
  assumes ne: "K \<noteq> {}"
  shows "(\<Inter>k\<in>K. coh_bound \<pi> (S k) \<alpha>) \<subseteq> coh_bound \<pi> (\<lambda>\<beta>. \<Inter>k\<in>K. S k \<beta>) \<alpha>"
  using ne by (cases \<alpha>) (auto simp: subset_eq)

theorem coherent_rt_SUP:
  assumes c: "\<And>k. k \<in> K \<Longrightarrow> coherent_rt \<pi> (S k)"
  shows "coherent_rt \<pi> (\<lambda>\<alpha>. \<Union>k\<in>K. S k \<alpha>)"
  unfolding coherent_rt_bound
proof
  fix \<alpha>
  show "(\<Union>k\<in>K. S k \<alpha>) \<subseteq> coh_bound \<pi> (\<lambda>\<alpha>. \<Union>k\<in>K. S k \<alpha>) \<alpha>"
  proof
    fix p assume "p \<in> (\<Union>k\<in>K. S k \<alpha>)"
    then obtain k where k: "k \<in> K" and p: "p \<in> S k \<alpha>" by blast
    have "p \<in> coh_bound \<pi> (S k) \<alpha>" using c[OF k] p unfolding coherent_rt_bound by blast
    moreover have "coh_bound \<pi> (S k) \<alpha> \<subseteq> coh_bound \<pi> (\<lambda>\<alpha>. \<Union>k\<in>K. S k \<alpha>) \<alpha>"
      by (rule coh_bound_mono) (use k in blast)
    ultimately show "p \<in> coh_bound \<pi> (\<lambda>\<alpha>. \<Union>k\<in>K. S k \<alpha>) \<alpha>" by blast
  qed
qed

theorem coherent_rt_INF:
  assumes ne: "K \<noteq> {}" and c: "\<And>k. k \<in> K \<Longrightarrow> coherent_rt \<pi> (S k)"
  shows "coherent_rt \<pi> (\<lambda>\<alpha>. \<Inter>k\<in>K. S k \<alpha>)"
  unfolding coherent_rt_bound
proof
  fix \<alpha>
  have "(\<Inter>k\<in>K. S k \<alpha>) \<subseteq> (\<Inter>k\<in>K. coh_bound \<pi> (S k) \<alpha>)"
    using c unfolding coherent_rt_bound by blast
  also have "\<dots> \<subseteq> coh_bound \<pi> (\<lambda>\<beta>. \<Inter>k\<in>K. S k \<beta>) \<alpha>" by (rule coh_bound_INF[OF ne])
  finally show "(\<Inter>k\<in>K. S k \<alpha>) \<subseteq> coh_bound \<pi> (\<lambda>\<alpha>. \<Inter>k\<in>K. S k \<alpha>) \<alpha>" .
qed

section \<open>The greatest coherent family\<close>

text \<open>Reading every bound as an equation defines a family by structural recursion on the formula.
  It is the greatest coherent family.\<close>

primrec finest_rt :: "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data settled" where
  "finest_rt \<pi> (Pred r ts) = {(v, i). ((r, map (Formula.eval_trm v) ts), i) \<in> rsettled \<pi> \<or>
                                       (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> i}"
| "finest_rt \<pi> (ExtendEq \<alpha> x t) = finest_rt \<pi> \<alpha>"
| "finest_rt \<pi> (FilterEq \<alpha> n t1 t2) = finest_rt \<pi> \<alpha>"
| "finest_rt \<pi> (Equality t1 t2) = {(v, i). known \<pi> i}"
| "finest_rt \<pi> (tra.Union \<alpha> \<beta>) =
     (finest_rt \<pi> \<alpha> \<inter> finest_rt \<pi> \<beta>) \<union> {(v, i). rdec \<pi> v i (tra.Union \<alpha> \<beta>)}"
| "finest_rt \<pi> (Join \<alpha> \<beta>) = finest_rt \<pi> \<alpha> \<inter> finest_rt \<pi> \<beta>"
| "finest_rt \<pi> (AntiJoin \<alpha> \<beta>) =
     (finest_rt \<pi> \<alpha> \<inter> finest_rt \<pi> \<beta>) \<union> {(v, i). rdec \<pi> v i \<beta>}"
| "finest_rt \<pi> (Exists \<alpha>) =
     {(v, i). \<forall>z. (z # v, i) \<in> finest_rt \<pi> \<alpha>} \<union>
     {(v, i). rdec \<pi> v i (Exists \<alpha>)}"
| "finest_rt \<pi> (Next I \<beta>) =
     {(v, i). r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> finest_rt \<pi> \<beta>} \<union>
     {(v, i). rdec \<pi> v i (Next I \<beta>)}"
| "finest_rt \<pi> (Prev I \<beta>) =
     {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> finest_rt \<pi> \<beta>)} \<union>
     {(v, i). rdec \<pi> v i (Prev I \<beta>)}"
| "finest_rt \<pi> (Since \<alpha> I \<beta>) =
     {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> finest_rt \<pi> \<beta> \<and>
                 (\<forall>k \<in> {j <.. i}. (v, k) \<in> finest_rt \<pi> \<alpha>))} \<union>
     {(v, i). rdec \<pi> v i (Since \<alpha> I \<beta>)}"
| "finest_rt \<pi> (Until \<alpha> I \<beta>) =
     {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> finest_rt \<pi> \<beta> \<and>
                 (\<forall>k \<in> {i ..< j}. (v, k) \<in> finest_rt \<pi> \<alpha>))} \<union>
     {(v, i). rdec \<pi> v i (Until \<alpha> I \<beta>)}"
| "finest_rt \<pi> (NegSince \<alpha> I \<beta>) =
     {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> finest_rt \<pi> \<beta> \<and>
                 (\<forall>k \<in> {j <.. i}. (v, k) \<in> finest_rt \<pi> \<alpha>))} \<union>
     {(v, i). killed_past \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegSince \<alpha> I \<beta>)}"
| "finest_rt \<pi> (NegUntil \<alpha> I \<beta>) =
     {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> finest_rt \<pi> \<beta> \<and>
                 (\<forall>k \<in> {i ..< j}. (v, k) \<in> finest_rt \<pi> \<alpha>))} \<union>
     {(v, i). killed_fut \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegUntil \<alpha> I \<beta>)}"

lemma finest_rt_bound: "finest_rt \<pi> \<alpha> = coh_bound \<pi> (finest_rt \<pi>) \<alpha>"
  by (cases \<alpha>) simp_all

theorem coherent_rt_finest: "coherent_rt \<pi> (finest_rt \<pi>)"
  unfolding coherent_rt_def by auto

theorem coherent_rt_le_finest:
  assumes c: "coherent_rt \<pi> S"
  shows "S \<phi> \<subseteq> finest_rt \<pi> \<phi>"
proof (induction \<phi>)
  case (Pred r ts)
  have "S (Pred r ts) \<subseteq> {(v, i). ((r, map (Formula.eval_trm v) ts), i) \<in> rsettled \<pi> \<or>
                                  (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> i}"
    using c unfolding coherent_rt_def by auto
  thus ?case by simp
next
  case (ExtendEq \<alpha> x t)
  have "S (ExtendEq \<alpha> x t) \<subseteq> S \<alpha>" using c unfolding coherent_rt_def by auto
  with ExtendEq.IH show ?case by simp
next
  case (FilterEq \<alpha> n t1 t2)
  have "S (FilterEq \<alpha> n t1 t2) \<subseteq> S \<alpha>" using c unfolding coherent_rt_def by auto
  with FilterEq.IH show ?case by simp
next
  case (Equality t1 t2)
  have "S (Equality t1 t2) \<subseteq> {(v, i). known \<pi> i}"
    using c unfolding coherent_rt_def by auto
  thus ?case by simp
next
  case (Union \<alpha> \<beta>)
  have "S (tra.Union \<alpha> \<beta>) \<subseteq> (S \<alpha> \<inter> S \<beta>) \<union> {(v, i). rdec \<pi> v i (tra.Union \<alpha> \<beta>)}"
    using c unfolding coherent_rt_def by auto
  with Union.IH show ?case by auto
next
  case (Join \<alpha> \<beta>)
  have "S (Join \<alpha> \<beta>) \<subseteq> S \<alpha> \<inter> S \<beta>" using c unfolding coherent_rt_def by auto
  with Join.IH show ?case by auto
next
  case (AntiJoin \<alpha> \<beta>)
  have "S (AntiJoin \<alpha> \<beta>) \<subseteq> (S \<alpha> \<inter> S \<beta>) \<union> {(v, i). rdec \<pi> v i \<beta>}" using c unfolding coherent_rt_def by auto
  with AntiJoin.IH show ?case by auto
next
  case (Exists \<alpha>)
  have "S (Exists \<alpha>) \<subseteq> {(v, i). \<forall>z. (z # v, i) \<in> S \<alpha>} \<union> {(v, i). rdec \<pi> v i (Exists \<alpha>)}"
    using c unfolding coherent_rt_def by auto
  with Exists.IH show ?case by auto
next
  case (Next I \<beta>)
  have "S (Next I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S \<beta>} \<union> {(v, i). rdec \<pi> v i (Next I \<beta>)}"
    using c unfolding coherent_rt_def by auto
  with Next.IH show ?case by auto
next
  case (Prev I \<beta>)
  have "S (Prev I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta>)} \<union> {(v, i). rdec \<pi> v i (Prev I \<beta>)}"
    using c unfolding coherent_rt_def by auto
  with Prev.IH show ?case by auto
next
  case (Since \<alpha> I \<beta>)
  have "S (Since \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Since \<alpha> I \<beta>)}"
    using c unfolding coherent_rt_def by auto
  with Since.IH show ?case by (auto simp: subset_eq)
next
  case (Until \<alpha> I \<beta>)
  have "S (Until \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Until \<alpha> I \<beta>)}"
    using c unfolding coherent_rt_def by auto
  with Until.IH show ?case by (auto simp: subset_eq)
next
  case (NegSince \<alpha> I \<beta>)
  have "S (NegSince \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). killed_past \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegSince \<alpha> I \<beta>)}"
    using c unfolding coherent_rt_def by auto
  with NegSince.IH show ?case by (auto simp: subset_eq)
next
  case (NegUntil \<alpha> I \<beta>)
  have "S (NegUntil \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). killed_fut \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegUntil \<alpha> I \<beta>)}"
    using c unfolding coherent_rt_def by auto
  with NegUntil.IH show ?case by (auto simp: subset_eq)
qed

section \<open>The completion-invariant pairs\<close>

text \<open>The pairs on which all completions agree bound every valid family.  If a completion
  satisfies a settled pair, completeness turns the satisfaction into a verdict, and soundness
  carries the verdict to every other completion.\<close>

definition frontier_rt ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data settled" where
  "frontier_rt \<pi> \<alpha> =
     {(v, i). \<forall>\<sigma> \<sigma>'. rembed \<pi> \<sigma> \<longrightarrow> rembed \<pi> \<sigma>' \<longrightarrow>
        (ooosat \<sigma> v i \<alpha> \<longleftrightarrow> ooosat \<sigma>' v i \<alpha>)}"

text \<open>A pair is completion-invariant exactly when every completion satisfies it or none does.
  By @{thm [source] valid_rt_iff_frontier}, the verdicts of a valid family lie on the first side
  and the pairs it settles without a verdict on the second.\<close>

lemma frontier_rt_iff:
  "(v, i) \<in> frontier_rt \<pi> \<alpha> \<longleftrightarrow>
     (\<forall>\<sigma>. rembed \<pi> \<sigma> \<longrightarrow> ooosat \<sigma> v i \<alpha>) \<or> (\<forall>\<sigma>. rembed \<pi> \<sigma> \<longrightarrow> \<not> ooosat \<sigma> v i \<alpha>)"
  unfolding frontier_rt_def by blast

theorem valid_rt_le_frontier:
  assumes val: "valid_rt \<pi> S"
  shows "S \<alpha> \<subseteq> frontier_rt \<pi> \<alpha>"
proof (rule subsetI)
  fix p assume p: "p \<in> S \<alpha>"
  obtain v i where vi: "p = (v, i)" by (cases p)
  have agree: "ooosat \<sigma> v i \<alpha> \<longleftrightarrow> ooosat \<sigma>' v i \<alpha>"
    if e: "rembed \<pi> \<sigma>" and e': "rembed \<pi> \<sigma>'" for \<sigma> \<sigma>'
  proof
    assume "ooosat \<sigma> v i \<alpha>"
    hence "ooomon_rt S \<pi> v i \<alpha>" by (rule valid_rtD[OF val e p[unfolded vi]])
    thus "ooosat \<sigma>' v i \<alpha>" by (rule valid_rt_sound[OF val e'])
  next
    assume "ooosat \<sigma>' v i \<alpha>"
    hence "ooomon_rt S \<pi> v i \<alpha>" by (rule valid_rtD[OF val e' p[unfolded vi]])
    thus "ooosat \<sigma> v i \<alpha>" by (rule valid_rt_sound[OF val e])
  qed
  show "p \<in> frontier_rt \<pi> \<alpha>" unfolding vi frontier_rt_def using agree by blast
qed

corollary coherent_rt_le_frontier:
  assumes "coherent_rt \<pi> S"
  shows "S \<alpha> \<subseteq> frontier_rt \<pi> \<alpha>"
  by (rule valid_rt_le_frontier[OF coherent_rt_valid[OF assms]])

section \<open>The chain of greatest members\<close>

text \<open>The greatest coherent family, the greatest valid family and the completion-invariant pairs
  form a chain, and every verdict under the greatest coherent family is a verdict under the
  greatest valid one.\<close>

corollary finest_rt_le_top: "finest_rt \<pi> \<alpha> \<subseteq> top_rt \<pi> \<alpha>"
  by (rule valid_rt_le_top[OF coherent_rt_valid[OF coherent_rt_finest]])

corollary top_rt_le_frontier: "top_rt \<pi> \<alpha> \<subseteq> frontier_rt \<pi> \<alpha>"
  by (rule valid_rt_le_frontier[OF valid_rt_top])

corollary finest_rt_verdicts:
  "ooomon_rt (finest_rt \<pi>) \<pi> v i \<alpha> \<Longrightarrow> ooomon_rt (top_rt \<pi>) \<pi> v i \<alpha>"
  by (rule top_rt_verdicts[OF coherent_rt_valid[OF coherent_rt_finest]])

section \<open>A trace separating the chain\<close>

text \<open>The trace has one time-point with time-stamp 0, which carries the fact r(0).  The fact p(0)
  is settled there and absent, so every completion refutes it, while q(0) is open.\<close>

lift_definition gap_rt :: "(Formula.name \<times> event_data list) rtrace" is
  "([({(STR ''r'', [EInt 0])}, Some 0)], {((STR ''p'', [EInt 0]), 0)})"
  by auto

lemma r\<Gamma>_gap: "r\<Gamma> gap_rt i = (if i = 0 then {(STR ''r'', [EInt 0])} else {})"
  by transfer auto

lemma r\<tau>_gap: "r\<tau> gap_rt i = (if i = 0 then Some 0 else None)"
  by transfer auto

lemma rsettled_gap: "rsettled gap_rt = {((STR ''p'', [EInt 0]), 0)}"
  by transfer simp

lemma known_gap: "known gap_rt 0"
  by (rule dated_known) (simp add: r\<tau>_gap)

text \<open>The completions used below carry the given facts at the first time-point and nothing
  later.\<close>

lift_definition at0 :: "'a set \<Rightarrow> 'a trace" is
  "\<lambda>X. smap (\<lambda>i. (if i = 0 then X else {}, i)) nats"
  by (auto simp: stream.map_comp stream.map_ident cong: stream.map_cong)

lemma \<Gamma>_at0: "\<Gamma> (at0 X) i = (if i = 0 then X else {})"
  by transfer simp

lemma \<tau>_at0: "\<tau> (at0 X) i = i"
  by transfer simp

lemma rembed_gap:
  assumes "(STR ''r'', [EInt 0]) \<in> X" and "(STR ''p'', [EInt 0]) \<notin> X"
  shows "rembed gap_rt (at0 X)"
  using assms unfolding rembed_def
  by (auto simp: r\<Gamma>_gap r\<tau>_gap rsettled_gap \<Gamma>_at0 \<tau>_at0 split: if_splits option.splits)

lemma gap_p_absent:
  assumes emb: "rembed gap_rt \<sigma>"
  shows "(STR ''p'', [EInt 0]) \<notin> \<Gamma> \<sigma> 0"
proof
  assume p: "(STR ''p'', [EInt 0]) \<in> \<Gamma> \<sigma> 0"
  have "(STR ''p'', [EInt 0]) \<in> r\<Gamma> gap_rt 0"
    by (rule rsettled_rembed[OF _ p emb]) (simp add: rsettled_gap)
  thus False by (simp add: r\<Gamma>_gap)
qed

abbreviation gap_p :: tra where "gap_p \<equiv> Pred (STR ''p'') [Formula.Var 0]"
abbreviation gap_q :: tra where "gap_q \<equiv> Pred (STR ''q'') [Formula.Var 0]"
abbreviation gap_r :: tra where "gap_r \<equiv> Pred (STR ''r'') [Formula.Var 0]"
abbreviation gap_tt :: tra where "gap_tt \<equiv> Equality (Formula.Var 0) (Formula.Var 0)"

subsection \<open>Valid beyond coherent\<close>

text \<open>Every completion refutes the conjunction of p(x) and q(x) at x = 0, so the greatest valid
  family settles it there.  A coherent family settles a conjunction only where it settles both
  arguments, and it cannot settle q(0).\<close>

abbreviation gap_and :: tra where "gap_and \<equiv> Join gap_p gap_q"

lemma gap_and_refuted: "rembed gap_rt \<sigma> \<Longrightarrow> \<not> ooosat \<sigma> [EInt 0] 0 gap_and"
  by (drule gap_p_absent) (simp add: ooosat_def)

lemma gap_and_top: "([EInt 0], 0) \<in> top_rt gap_rt gap_and"
  using top_rt_iff[of "[EInt 0]" 0 gap_rt gap_and] gap_and_refuted by blast

lemma gap_and_not_finest: "([EInt 0], 0) \<notin> finest_rt gap_rt gap_and"
  by (simp add: rsettled_gap r\<Gamma>_gap)

theorem finest_top_strict: "finest_rt gap_rt gap_and \<subset> top_rt gap_rt gap_and"
proof (rule psubsetI)
  show "finest_rt gap_rt gap_and \<subseteq> top_rt gap_rt gap_and" by (rule finest_rt_le_top)
  show "finest_rt gap_rt gap_and \<noteq> top_rt gap_rt gap_and"
    using gap_and_top gap_and_not_finest by blast
qed

text \<open>The difference reaches the verdicts.  At x = 0 the formula r(x) without the conjunction of
  p(x) and q(x) is reported under the greatest valid family and under no coherent family.\<close>

abbreviation gap_sc :: tra where "gap_sc \<equiv> AntiJoin gap_r gap_and"

lemma gap_sc_top: "ooomon_rt (top_rt gap_rt) gap_rt [EInt 0] 0 gap_sc"
  using gap_and_top by (simp add: r\<Gamma>_gap)

theorem gap_sc_coherent:
  assumes c: "coherent_rt gap_rt S"
  shows "\<not> ooomon_rt S gap_rt [EInt 0] 0 gap_sc"
proof
  assume "ooomon_rt S gap_rt [EInt 0] 0 gap_sc"
  hence "([EInt 0], 0) \<in> S gap_and" by simp
  hence sq: "([EInt 0], 0) \<in> S gap_q" using coh_Join[OF c] by blast
  have "((STR ''q'', [EInt 0]), 0) \<in> rsettled gap_rt \<or> (STR ''q'', [EInt 0]) \<in> r\<Gamma> gap_rt 0"
    using coh_Pred[OF c sq] by simp
  thus False by (simp add: rsettled_gap r\<Gamma>_gap)
qed

corollary gap_sc_finest: "\<not> ooomon_rt (finest_rt gap_rt) gap_rt [EInt 0] 0 gap_sc"
  by (rule gap_sc_coherent[OF coherent_rt_finest])

subsection \<open>Completion-invariant beyond valid\<close>

text \<open>The disjunction of q(x) with its negation, guarded by x = x, holds at x = 0 in every
  completion.  While q(0) is open the semantics under the greatest valid family reports neither
  disjunct, so no valid family settles the disjunction there.\<close>

abbreviation gap_em :: tra where "gap_em \<equiv> tra.Union gap_q (AntiJoin gap_tt gap_q)"

lemma gap_em_frontier: "([EInt 0], 0) \<in> frontier_rt gap_rt gap_em"
  unfolding frontier_rt_def by (simp add: ooosat_def)

lemma gap_q_not_top: "([EInt 0], 0) \<notin> top_rt gap_rt gap_q"
proof
  assume "([EInt 0], 0) \<in> top_rt gap_rt gap_q"
  moreover have "\<not> ooomon_rt (top_rt gap_rt) gap_rt [EInt 0] 0 gap_q" by (simp add: r\<Gamma>_gap)
  moreover have "rembed gap_rt (at0 {(STR ''r'', [EInt 0]), (STR ''q'', [EInt 0])})"
    by (rule rembed_gap) simp_all
  moreover have "ooosat (at0 {(STR ''r'', [EInt 0]), (STR ''q'', [EInt 0])}) [EInt 0] 0 gap_q"
    by (simp add: ooosat_def \<Gamma>_at0)
  ultimately show False using top_rt_iff[of "[EInt 0]" 0 gap_rt gap_q] by blast
qed

lemma gap_em_not_top: "([EInt 0], 0) \<notin> top_rt gap_rt gap_em"
proof
  assume "([EInt 0], 0) \<in> top_rt gap_rt gap_em"
  moreover have "\<not> ooomon_rt (top_rt gap_rt) gap_rt [EInt 0] 0 gap_em"
    using gap_q_not_top by (simp add: r\<Gamma>_gap)
  moreover have "rembed gap_rt (at0 {(STR ''r'', [EInt 0])})" by (rule rembed_gap) simp_all
  moreover have "ooosat (at0 {(STR ''r'', [EInt 0])}) [EInt 0] 0 gap_em" by (simp add: ooosat_def)
  ultimately show False using top_rt_iff[of "[EInt 0]" 0 gap_rt gap_em] by blast
qed

theorem top_frontier_strict: "top_rt gap_rt gap_em \<subset> frontier_rt gap_rt gap_em"
proof (rule psubsetI)
  show "top_rt gap_rt gap_em \<subseteq> frontier_rt gap_rt gap_em" by (rule top_rt_le_frontier)
  show "top_rt gap_rt gap_em \<noteq> frontier_rt gap_rt gap_em"
    using gap_em_frontier gap_em_not_top by blast
qed

subsection \<open>Valid families and intersections\<close>

text \<open>Two valid families settle the same disjunction, each through a different refuted
  conjunction.  Their intersection settles the disjunction but neither conjunction, so the
  semantics under it reports nothing at a pair that every completion satisfies.\<close>

abbreviation gap_and' :: tra where "gap_and' \<equiv> Join gap_q gap_p"
abbreviation gap_or :: tra where
  "gap_or \<equiv> tra.Union (AntiJoin gap_tt gap_and) (AntiJoin gap_tt gap_and')"

lemma gap_and'_refuted: "rembed gap_rt \<sigma> \<Longrightarrow> \<not> ooosat \<sigma> [EInt 0] 0 gap_and'"
  by (drule gap_p_absent) (simp add: ooosat_def)

definition gap_S1 :: "event_data settled" where
  "gap_S1 \<alpha> = (if \<alpha> = gap_and \<or> \<alpha> = gap_or then {([EInt 0], 0)} else {})"

definition gap_S2 :: "event_data settled" where
  "gap_S2 \<alpha> = (if \<alpha> = gap_and' \<or> \<alpha> = gap_or then {([EInt 0], 0)} else {})"

lemma gap_S1_valid: "valid_rt gap_rt gap_S1"
  unfolding valid_rt_def
proof (intro allI subsetI)
  fix \<alpha> p assume p: "p \<in> gap_S1 \<alpha>"
  hence pv: "p = ([EInt 0], 0)" and a: "\<alpha> = gap_and \<or> \<alpha> = gap_or"
    by (auto simp: gap_S1_def split: if_splits)
  show "p \<in> complete_at gap_rt gap_S1 \<alpha>"
    unfolding pv
  proof (rule complete_atI)
    fix \<sigma> assume emb: "rembed gap_rt \<sigma>" and sat: "ooosat \<sigma> [EInt 0] 0 \<alpha>"
    from a show "ooomon_rt gap_S1 gap_rt [EInt 0] 0 \<alpha>"
    proof
      assume "\<alpha> = gap_and"
      thus ?thesis using sat gap_and_refuted[OF emb] by simp
    next
      assume "\<alpha> = gap_or"
      thus ?thesis using known_gap by (simp add: gap_S1_def r\<Gamma>_gap)
    qed
  qed
qed

lemma gap_S2_valid: "valid_rt gap_rt gap_S2"
  unfolding valid_rt_def
proof (intro allI subsetI)
  fix \<alpha> p assume p: "p \<in> gap_S2 \<alpha>"
  hence pv: "p = ([EInt 0], 0)" and a: "\<alpha> = gap_and' \<or> \<alpha> = gap_or"
    by (auto simp: gap_S2_def split: if_splits)
  show "p \<in> complete_at gap_rt gap_S2 \<alpha>"
    unfolding pv
  proof (rule complete_atI)
    fix \<sigma> assume emb: "rembed gap_rt \<sigma>" and sat: "ooosat \<sigma> [EInt 0] 0 \<alpha>"
    from a show "ooomon_rt gap_S2 gap_rt [EInt 0] 0 \<alpha>"
    proof
      assume "\<alpha> = gap_and'"
      thus ?thesis using sat gap_and'_refuted[OF emb] by simp
    next
      assume "\<alpha> = gap_or"
      thus ?thesis using known_gap by (simp add: gap_S2_def r\<Gamma>_gap)
    qed
  qed
qed

lemma gap_S12_invalid: "\<not> valid_rt gap_rt (\<lambda>\<alpha>. gap_S1 \<alpha> \<inter> gap_S2 \<alpha>)"
proof
  assume val: "valid_rt gap_rt (\<lambda>\<alpha>. gap_S1 \<alpha> \<inter> gap_S2 \<alpha>)"
  have emb: "rembed gap_rt (at0 {(STR ''r'', [EInt 0])})" by (rule rembed_gap) simp_all
  have sat: "ooosat (at0 {(STR ''r'', [EInt 0])}) [EInt 0] 0 gap_or"
    by (simp add: ooosat_def \<Gamma>_at0)
  have "ooomon_rt (\<lambda>\<alpha>. gap_S1 \<alpha> \<inter> gap_S2 \<alpha>) gap_rt [EInt 0] 0 gap_or"
    by (rule valid_rtD[OF val emb _ sat]) (simp add: gap_S1_def gap_S2_def)
  thus False by (simp add: gap_S1_def gap_S2_def)
qed

theorem valid_rt_not_closed_Int:
  "\<exists>\<pi> S1 S2. valid_rt \<pi> S1 \<and> valid_rt \<pi> S2 \<and> \<not> valid_rt \<pi> (\<lambda>\<alpha>. S1 \<alpha> \<inter> S2 \<alpha>)"
  using gap_S1_valid gap_S2_valid gap_S12_invalid by blast

end
