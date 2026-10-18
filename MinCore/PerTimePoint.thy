theory PerTimePoint
  imports Semantics
begin

section \<open>Families induced by time-points\<close>

text \<open>A map from formulas to sets of time-points induces a family that does not distinguish
  valuations.  The conditions below on the map mention time-points only.\<close>

definition tp_settled :: "(tra \<Rightarrow> nat set) \<Rightarrow> event_data settled" where
  "tp_settled D \<alpha> = {(v, i). i \<in> D \<alpha>}"

definition tp_coherent ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> (tra \<Rightarrow> nat set) \<Rightarrow> bool" where
  "tp_coherent \<pi> D \<longleftrightarrow>
     (\<forall>r ts i. i \<in> D (Pred r ts) \<longrightarrow> tp_complete \<pi> i) \<and>
     (\<forall>t1 t2 i. i \<in> D (Equality t1 t2) \<longrightarrow> known \<pi> i) \<and>
     (\<forall>\<alpha> x t i. i \<in> D (ExtendEq \<alpha> x t) \<longrightarrow> i \<in> D \<alpha>) \<and>
     (\<forall>\<alpha> n a b i. i \<in> D (FilterEq \<alpha> n a b) \<longrightarrow> i \<in> D \<alpha>) \<and>
     (\<forall>\<alpha> \<beta> i. i \<in> D (tra.Union \<alpha> \<beta>) \<longrightarrow> i \<in> D \<alpha> \<and> i \<in> D \<beta>) \<and>
     (\<forall>\<alpha> \<beta> i. i \<in> D (Join \<alpha> \<beta>) \<longrightarrow> i \<in> D \<alpha> \<and> i \<in> D \<beta>) \<and>
     (\<forall>\<alpha> \<beta> i. i \<in> D (AntiJoin \<alpha> \<beta>) \<longrightarrow> i \<in> D \<alpha> \<and> i \<in> D \<beta>) \<and>
     (\<forall>\<alpha> i. i \<in> D (Exists \<alpha>) \<longrightarrow> i \<in> D \<alpha>) \<and>
     (\<forall>I \<beta> i. i \<in> D (Prev I \<beta>) \<longrightarrow>
        r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta>)) \<and>
     (\<forall>I \<beta> i. i \<in> D (Next I \<beta>) \<longrightarrow>
        r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> Suc i \<in> D \<beta>) \<and>
     (\<forall>\<alpha> I \<beta> i. i \<in> D (Since \<alpha> I \<beta>) \<longrightarrow> r\<tau> \<pi> i \<noteq> None \<and>
        (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and>
           (\<forall>k \<in> {j <.. i}. k \<in> D \<alpha>))) \<and>
     (\<forall>\<alpha> I \<beta> i. i \<in> D (NegSince \<alpha> I \<beta>) \<longrightarrow> r\<tau> \<pi> i \<noteq> None \<and>
        (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and>
           (\<forall>k \<in> {j <.. i}. k \<in> D \<alpha>))) \<and>
     (\<forall>\<alpha> I \<beta> i. i \<in> D (Until \<alpha> I \<beta>) \<longrightarrow> r\<tau> \<pi> i \<noteq> None \<and>
        (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and>
           (\<forall>k \<in> {i ..< j}. k \<in> D \<alpha>))) \<and>
     (\<forall>\<alpha> I \<beta> i. i \<in> D (NegUntil \<alpha> I \<beta>) \<longrightarrow> r\<tau> \<pi> i \<noteq> None \<and>
        (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and>
           (\<forall>k \<in> {i ..< j}. k \<in> D \<alpha>)))"

lemma tp_settled_iff [simp]: "(v, i) \<in> tp_settled D \<alpha> \<longleftrightarrow> i \<in> D \<alpha>"
  by (simp add: tp_settled_def)

section \<open>The decided set\<close>

text \<open>The decided set of a per-time-point trace is built from its decided time-points by recursion
  on the formula.  It meets the conditions above for the refined trace the per-time-point
  trace denotes.\<close>

primrec compl_set ::
  "(Formula.name \<times> event_data list) ctrace \<Rightarrow> tra \<Rightarrow> nat set" where
  "compl_set \<pi> (Pred _ _) = cdset \<pi>"
| "compl_set \<pi> (Equality _ _) = cdset \<pi>"
| "compl_set \<pi> (ExtendEq \<alpha> _ _) = compl_set \<pi> \<alpha>"
| "compl_set \<pi> (FilterEq \<alpha> _ _ _) = compl_set \<pi> \<alpha>"
| "compl_set \<pi> (tra.Union \<alpha> \<beta>) = compl_set \<pi> \<alpha> \<inter> compl_set \<pi> \<beta>"
| "compl_set \<pi> (Join \<alpha> \<beta>) = compl_set \<pi> \<alpha> \<inter> compl_set \<pi> \<beta>"
| "compl_set \<pi> (AntiJoin \<alpha> \<beta>) = compl_set \<pi> \<alpha> \<inter> compl_set \<pi> \<beta>"
| "compl_set \<pi> (Exists \<alpha>) = compl_set \<pi> \<alpha>"
| "compl_set \<pi> (Prev _ \<beta>) =
     {i \<in> compl_set \<pi> \<beta>. i = 0 \<or> (i - 1) \<in> compl_set \<pi> \<beta>}"
| "compl_set \<pi> (Next _ \<beta>) =
     {i \<in> compl_set \<pi> \<beta>. Suc i \<in> compl_set \<pi> \<beta>}"
| "compl_set \<pi> (Since \<alpha> I \<beta>) =
     {i. i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta> \<and>
         (\<forall>j\<le>i. \<not> all_gaps (rt_of_ctrace \<pi>) i j (\<lambda>d. \<not> mem d I) \<longrightarrow>
            j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha>))}"
| "compl_set \<pi> (Until \<alpha> I \<beta>) =
     {i. i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta> \<and>
         (\<forall>j\<ge>i. \<not> all_gaps (rt_of_ctrace \<pi>) j i (\<lambda>d. \<not> mem d I) \<longrightarrow>
            j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> \<alpha>))}"
| "compl_set \<pi> (NegSince \<alpha> I \<beta>) =
     {i. i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta> \<and>
         (\<forall>j\<le>i. \<not> all_gaps (rt_of_ctrace \<pi>) i j (\<lambda>d. \<not> mem d I) \<longrightarrow>
            j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha>))}"
| "compl_set \<pi> (NegUntil \<alpha> I \<beta>) =
     {i. i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta> \<and>
         (\<forall>j\<ge>i. \<not> all_gaps (rt_of_ctrace \<pi>) j i (\<lambda>d. \<not> mem d I) \<longrightarrow>
            j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> \<alpha>))}"

lemma compl_set_cdset: "compl_set \<pi> \<phi> \<subseteq> cdset \<pi>"
  by (induction \<phi>) auto

lemma cdset_r\<tau>: "i \<in> cdset \<pi> \<Longrightarrow> r\<tau> (rt_of_ctrace \<pi>) i \<noteq> None"
  by (simp add: r\<tau>_rt_of_ctrace cdset_c\<tau>)

lemma cdset_known: "i \<in> cdset \<pi> \<Longrightarrow> known (rt_of_ctrace \<pi>) i"
  by (rule dated_known[OF cdset_r\<tau>])

lemma compl_set_c\<tau>:
  assumes "i \<in> compl_set \<pi> \<phi>"
  shows "r\<tau> (rt_of_ctrace \<pi>) i \<noteq> None"
proof -
  have "i \<in> cdset \<pi>" using assms compl_set_cdset by blast
  thus ?thesis by (simp add: r\<tau>_rt_of_ctrace cdset_c\<tau>)
qed

theorem compl_set_tp_coherent: "tp_coherent (rt_of_ctrace \<pi>) (compl_set \<pi>)"
  unfolding tp_coherent_def
proof (intro conjI allI impI)
  fix r ts i assume "i \<in> compl_set \<pi> (Pred r ts)"
  thus "tp_complete (rt_of_ctrace \<pi>) i" by (simp add: tp_complete_rt_of_ctrace)
qed (auto simp: nreach_past_def nreach_def
          dest: cdset_known compl_set_c\<tau> compl_set_cdset[THEN subsetD])

end
