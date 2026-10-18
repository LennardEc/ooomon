theory Coherence
  imports Semantics
begin

section \<open>Verdicts the data decides\<close>

text \<open>The data alone decides the pairs at which the semantics holds under the empty family.  Such
  a verdict holds under every family.\<close>

definition rdec ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data list \<Rightarrow> nat \<Rightarrow> tra \<Rightarrow> bool" where
  "rdec \<pi> v i \<alpha> \<longleftrightarrow> ooomon_rt (\<lambda>_. {}) \<pi> v i \<alpha>"

lemma rdec_Pred [simp]:
  "rdec \<pi> v i (Pred r ts) \<longleftrightarrow> (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> i"
  by (simp add: rdec_def)

lemma ooomon_rt_bot_le: "ooomon_rt (\<lambda>_. {}) \<pi> v i \<alpha> \<Longrightarrow> ooomon_rt S \<pi> v i \<alpha>"
proof (induction \<alpha> arbitrary: v i)
  case (Since a I b)
  from Since.prems obtain j where ji: "j \<le> i"
    and it: "\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
               rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I"
    and ob: "ooomon_rt (\<lambda>_. {}) \<pi> v j b"
    and oa: "\<forall>k \<in> {j <.. i}. ooomon_rt (\<lambda>_. {}) \<pi> v k a"
    by auto
  have "ooomon_rt S \<pi> v j b" by (rule Since.IH(2)[OF ob])
  moreover have "\<forall>k \<in> {j <.. i}. ooomon_rt S \<pi> v k a" using oa Since.IH(1) by blast
  ultimately show ?case using ji it by auto
next
  case (Until a I b)
  from Until.prems obtain j where ji: "i \<le> j"
    and it: "\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
               rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau>' - \<tau>) I"
    and ob: "ooomon_rt (\<lambda>_. {}) \<pi> v j b"
    and oa: "\<forall>k \<in> {i ..< j}. ooomon_rt (\<lambda>_. {}) \<pi> v k a"
    by auto
  have "ooomon_rt S \<pi> v j b" by (rule Until.IH(2)[OF ob])
  moreover have "\<forall>k \<in> {i ..< j}. ooomon_rt S \<pi> v k a" using oa Until.IH(1) by blast
  ultimately show ?case using ji it by auto
next
  case (NegSince a I b)
  from NegSince.prems obtain j where ji: "j \<le> i"
    and it: "\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
               rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I"
    and ob: "ooomon_rt (\<lambda>_. {}) \<pi> v j b"
    and emp: "\<forall>k \<in> {j <.. i}. False"
    by auto
  have jei: "j = i" using emp ji by auto
  have it2: "\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
               rlower \<pi> i \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> i \<longrightarrow> mem (\<tau> - \<tau>') I"
    using it by (simp add: jei)
  have ob2: "ooomon_rt S \<pi> v i b" using NegSince.IH(2)[OF ob] by (simp add: jei)
  show ?case using it2 ob2 by auto
next
  case (NegUntil a I b)
  from NegUntil.prems obtain j where ji: "i \<le> j"
    and it: "\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
               rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau>' - \<tau>) I"
    and ob: "ooomon_rt (\<lambda>_. {}) \<pi> v j b"
    and emp: "\<forall>k \<in> {i ..< j}. False"
    by auto
  have jei: "j = i" using emp ji by auto
  have it2: "\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
               rlower \<pi> i \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> i \<longrightarrow> mem (\<tau>' - \<tau>) I"
    using it by (simp add: jei)
  have ob2: "ooomon_rt S \<pi> v i b" using NegUntil.IH(2)[OF ob] by (simp add: jei)
  show ?case using it2 ob2 by auto
qed (auto split: nat.splits)

lemma rdec_ooomon: "rdec \<pi> v i \<alpha> \<Longrightarrow> ooomon_rt S \<pi> v i \<alpha>"
  unfolding rdec_def by (rule ooomon_rt_bot_le)

text \<open>A negated window is decided false by the data when every candidate window contains a point at
  which the data decides the negated argument.\<close>

definition killed_past ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data list \<Rightarrow> nat \<Rightarrow>
   tra \<Rightarrow> Interval.\<I> \<Rightarrow> bool" where
  "killed_past \<pi> v i \<alpha> I \<longleftrightarrow>
     (\<forall>j \<in> nreach_past \<pi> I i. \<exists>k \<in> {j <.. i}. rdec \<pi> v k \<alpha>)"

definition killed_fut ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data list \<Rightarrow> nat \<Rightarrow>
   tra \<Rightarrow> Interval.\<I> \<Rightarrow> bool" where
  "killed_fut \<pi> v i \<alpha> I \<longleftrightarrow>
     (\<forall>j \<in> nreach \<pi> I i. \<exists>k \<in> {i ..< j}. rdec \<pi> v k \<alpha>)"

section \<open>Coherent families\<close>

text \<open>A family is coherent for a refined trace when the pairs it settles for a formula are bounded
  by what the trace and the families of the arguments decide.  At a predicate the bound is the
  settled set together with the facts present, and at an equality it is the heard-of
  time-points.  Every compound bound except those of @{const ExtendEq}, @{const FilterEq} and
  @{const Join} also admits the pairs the data decides.\<close>

definition coherent_rt ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data settled \<Rightarrow> bool" where
  "coherent_rt \<pi> S \<longleftrightarrow>
     (\<forall>r ts. S (Pred r ts) \<subseteq> {(v, i). ((r, map (Formula.eval_trm v) ts), i) \<in> rsettled \<pi> \<or>
                                             (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> i}) \<and>
     (\<forall>t1 t2. S (Equality t1 t2) \<subseteq> {(v, i). known \<pi> i}) \<and>
     (\<forall>\<alpha> x t. S (ExtendEq \<alpha> x t) \<subseteq> S \<alpha>) \<and>
     (\<forall>\<alpha> n a b. S (FilterEq \<alpha> n a b) \<subseteq> S \<alpha>) \<and>
     (\<forall>\<alpha> \<beta>. S (Union \<alpha> \<beta>) \<subseteq> (S \<alpha> \<inter> S \<beta>) \<union> {(v, i). rdec \<pi> v i (tra.Union \<alpha> \<beta>)}) \<and>
     (\<forall>\<alpha> \<beta>. S (Join \<alpha> \<beta>) \<subseteq> S \<alpha> \<inter> S \<beta>) \<and>
     (\<forall>\<alpha> \<beta>. S (AntiJoin \<alpha> \<beta>) \<subseteq> (S \<alpha> \<inter> S \<beta>) \<union> {(v, i). rdec \<pi> v i \<beta>}) \<and>
     (\<forall>\<alpha>. S (Exists \<alpha>) \<subseteq> {(v, i). \<forall>z. (z # v, i) \<in> S \<alpha>} \<union> {(v, i). rdec \<pi> v i (Exists \<alpha>)}) \<and>
     (\<forall>I \<beta>. S (Prev I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta>)} \<union> {(v, i). rdec \<pi> v i (Prev I \<beta>)}) \<and>
     (\<forall>I \<beta>. S (Next I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S \<beta>} \<union> {(v, i). rdec \<pi> v i (Next I \<beta>)}) \<and>
     (\<forall>\<alpha> I \<beta>. S (Since \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Since \<alpha> I \<beta>)}) \<and>
     (\<forall>\<alpha> I \<beta>. S (NegSince \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))} \<union>
        {(v, i). killed_past \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegSince \<alpha> I \<beta>)}) \<and>
     (\<forall>\<alpha> I \<beta>. S (Until \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Until \<alpha> I \<beta>)}) \<and>
     (\<forall>\<alpha> I \<beta>. S (NegUntil \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union>
        {(v, i). killed_fut \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegUntil \<alpha> I \<beta>)})"

text \<open>One rule per constructor reads its conjunct off.\<close>

lemma coh_Pred:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Pred r ts)"
  shows "((r, map (Formula.eval_trm v) ts), i) \<in> rsettled \<pi> \<or> (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> i"
proof -
  have "S (Pred r ts) \<subseteq> {(v, i). ((r, map (Formula.eval_trm v) ts), i) \<in> rsettled \<pi> \<or>
                                  (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> i}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_Equality:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Equality t1 t2)"
  shows "known \<pi> i"
proof -
  have "S (Equality t1 t2) \<subseteq> {(v, i). known \<pi> i}"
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
  shows "((v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>) \<or> rdec \<pi> v i (tra.Union \<alpha> \<beta>)"
proof -
  have "S (tra.Union \<alpha> \<beta>) \<subseteq> (S \<alpha> \<inter> S \<beta>) \<union> {(v, i). rdec \<pi> v i (tra.Union \<alpha> \<beta>)}"
    using c unfolding coherent_rt_def by auto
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
  shows "((v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>) \<or> rdec \<pi> v i \<beta>"
proof -
  have "S (AntiJoin \<alpha> \<beta>) \<subseteq> (S \<alpha> \<inter> S \<beta>) \<union> {(v, i). rdec \<pi> v i \<beta>}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_AntiJoin_absent:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (AntiJoin \<alpha> \<beta>)"
      and a: "\<not> rdec \<pi> v i \<beta>"
  shows "(v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>"
  using coh_AntiJoin[OF c m] a by blast

lemma coh_Exists:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Exists \<alpha>)"
  shows "(z # v, i) \<in> S \<alpha> \<or> rdec \<pi> v i (Exists \<alpha>)"
proof -
  have "S (Exists \<alpha>) \<subseteq> {(v, i). \<forall>z. (z # v, i) \<in> S \<alpha>} \<union> {(v, i). rdec \<pi> v i (Exists \<alpha>)}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_Exists_absent:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Exists \<alpha>)"
      and a: "\<not> rdec \<pi> v i (Exists \<alpha>)"
  shows "(z # v, i) \<in> S \<alpha>"
  using coh_Exists[OF c m] a by blast

lemma coh_Prev:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Prev I \<beta>)"
  shows "(r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta>)) \<or>
         rdec \<pi> v i (Prev I \<beta>)"
proof -
  have "S (Prev I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta>)} \<union> {(v, i). rdec \<pi> v i (Prev I \<beta>)}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_Prev_absent:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Prev I \<beta>)"
      and a: "\<not> rdec \<pi> v i (Prev I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta>)"
  using coh_Prev[OF c m] a by blast

lemma coh_Next:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Next I \<beta>)"
  shows "(r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S \<beta>) \<or>
         rdec \<pi> v i (Next I \<beta>)"
proof -
  have "S (Next I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S \<beta>} \<union> {(v, i). rdec \<pi> v i (Next I \<beta>)}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_Next_absent:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Next I \<beta>)"
      and a: "\<not> rdec \<pi> v i (Next I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S \<beta>"
  using coh_Next[OF c m] a by blast

lemma coh_Since:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Since \<alpha> I \<beta>)"
      and j: "j \<in> nreach_past \<pi> I i"
  shows "(r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
          (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>)) \<or> rdec \<pi> v i (Since \<alpha> I \<beta>)"
proof -
  have "S (Since \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Since \<alpha> I \<beta>)}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m j by auto
qed

lemma coh_Since_absent:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Since \<alpha> I \<beta>)"
      and j: "j \<in> nreach_past \<pi> I i" and a: "\<not> rdec \<pi> v i (Since \<alpha> I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
         (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>)"
  using coh_Since[OF c m j] a by blast

lemma coh_NegSince:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (NegSince \<alpha> I \<beta>)"
      and j: "j \<in> nreach_past \<pi> I i"
  shows "(r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
          (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>)) \<or> killed_past \<pi> v i \<alpha> I \<or>
         rdec \<pi> v i (NegSince \<alpha> I \<beta>)"
proof -
  have "S (NegSince \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). killed_past \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegSince \<alpha> I \<beta>)}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m j by auto
qed

lemma coh_NegSince_absent:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (NegSince \<alpha> I \<beta>)"
      and j: "j \<in> nreach_past \<pi> I i" and a: "\<not> killed_past \<pi> v i \<alpha> I"
      and a2: "\<not> rdec \<pi> v i (NegSince \<alpha> I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
         (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>)"
  using coh_NegSince[OF c m j] a a2 by blast

lemma coh_Until:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Until \<alpha> I \<beta>)" and j: "j \<in> nreach \<pi> I i"
  shows "(r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
          (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>)) \<or> rdec \<pi> v i (Until \<alpha> I \<beta>)"
proof -
  have "S (Until \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Until \<alpha> I \<beta>)}"
    using c unfolding coherent_rt_def by blast
  thus ?thesis using m j by auto
qed

lemma coh_Until_absent:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Until \<alpha> I \<beta>)"
      and j: "j \<in> nreach \<pi> I i" and a: "\<not> rdec \<pi> v i (Until \<alpha> I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
         (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>)"
  using coh_Until[OF c m j] a by blast

lemma coh_NegUntil:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (NegUntil \<alpha> I \<beta>)" and j: "j \<in> nreach \<pi> I i"
  shows "(r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
          (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>)) \<or> killed_fut \<pi> v i \<alpha> I \<or>
         rdec \<pi> v i (NegUntil \<alpha> I \<beta>)"
proof -
  have "S (NegUntil \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). killed_fut \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegUntil \<alpha> I \<beta>)}"
    using c unfolding coherent_rt_def by blast
  thus ?thesis using m j by auto
qed

lemma coh_NegUntil_absent:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (NegUntil \<alpha> I \<beta>)"
      and j: "j \<in> nreach \<pi> I i" and a: "\<not> killed_fut \<pi> v i \<alpha> I"
      and a2: "\<not> rdec \<pi> v i (NegUntil \<alpha> I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
         (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>)"
  using coh_NegUntil[OF c m j] a a2 by blast

end
