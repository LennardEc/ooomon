theory Evaluator
  imports Hierarchy
begin

text \<open>The evaluator reads the data and the settled set of a refined trace and gives every pair of a
  valuation and a time-point one of three values.  A present fact confirms a predicate and a
  settled absence refutes it, and every operator combines the values of its arguments without a
  case split.  The pairs it decides form a valid family, and the semantics under that family
  reports exactly the confirmed pairs.  A family that settles only decided pairs is valid exactly
  when it reports every confirmed pair it settles.  No such family reports more than the decided
  pairs, and every coherent family is one of them.\<close>

section \<open>The evaluator\<close>

datatype verdict3 = Confirmed | Refuted | Open

lemma verdict3_not_Open: "x \<noteq> Open \<longleftrightarrow> x = Confirmed \<or> x = Refuted"
  by (cases x) simp_all

lemma verdict3_Confirmed: "x \<noteq> Open \<Longrightarrow> x \<noteq> Refuted \<Longrightarrow> x = Confirmed"
  by (cases x) simp_all

lemma verdict3_Refuted: "x \<noteq> Open \<Longrightarrow> x \<noteq> Confirmed \<Longrightarrow> x = Refuted"
  by (cases x) simp_all

lemma verdict3_Refuted_iff [simp]: "(x \<noteq> Open \<and> x \<noteq> Confirmed) \<longleftrightarrow> x = Refuted"
  by (cases x) simp_all

lemma if3_simps [simp]:
  "(if P then Confirmed else if Q then Refuted else Open) = Confirmed \<longleftrightarrow> P"
  "(if P then Confirmed else if Q then Refuted else Open) = Refuted \<longleftrightarrow> \<not> P \<and> Q"
  "(if P then Confirmed else if Q then Refuted else Open) = Open \<longleftrightarrow> \<not> P \<and> \<not> Q"
  by simp_all

text \<open>A window condition is certain when it holds for every pair of admissible time-stamps.\<close>

definition pbox :: "'a rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "pbox \<pi> I i j \<longleftrightarrow> (\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
      rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I)"

definition fbox :: "'a rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "fbox \<pi> I i j \<longleftrightarrow> (\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
      rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau>' - \<tau>) I)"

text \<open>A window refutes when every candidate fails.  The candidates are those of the reach, as in
  the escapes of coherence.\<close>

primrec kleene ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data list \<Rightarrow> nat \<Rightarrow> tra \<Rightarrow> verdict3" where
  "kleene \<pi> v i (Pred r ts) =
     (if (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> i then Confirmed
      else if ((r, map (Formula.eval_trm v) ts), i) \<in> rsettled \<pi> then Refuted else Open)"
| "kleene \<pi> v i (ExtendEq \<alpha> x t) =
     (if v ! x = Formula.eval_trm v t then kleene \<pi> v i \<alpha> else Refuted)"
| "kleene \<pi> v i (FilterEq \<alpha> n t1 t2) =
     (if (if n then Not else id) (Formula.eval_trm v t1 = Formula.eval_trm v t2)
      then kleene \<pi> v i \<alpha> else Refuted)"
| "kleene \<pi> v i (Equality t1 t2) =
     (if Formula.eval_trm v t1 = Formula.eval_trm v t2 \<and> known \<pi> i then Confirmed
      else if Formula.eval_trm v t1 \<noteq> Formula.eval_trm v t2 then Refuted else Open)"
| "kleene \<pi> v i (tra.Union \<alpha> \<beta>) =
     (if kleene \<pi> v i \<alpha> = Confirmed \<or> kleene \<pi> v i \<beta> = Confirmed then Confirmed
      else if kleene \<pi> v i \<alpha> = Refuted \<and> kleene \<pi> v i \<beta> = Refuted then Refuted else Open)"
| "kleene \<pi> v i (Join \<alpha> \<beta>) =
     (if kleene \<pi> v i \<alpha> = Confirmed \<and> kleene \<pi> v i \<beta> = Confirmed then Confirmed
      else if kleene \<pi> v i \<alpha> = Refuted \<or> kleene \<pi> v i \<beta> = Refuted then Refuted else Open)"
| "kleene \<pi> v i (AntiJoin \<alpha> \<beta>) =
     (if kleene \<pi> v i \<alpha> = Confirmed \<and> kleene \<pi> v i \<beta> = Refuted then Confirmed
      else if kleene \<pi> v i \<alpha> = Refuted \<or> kleene \<pi> v i \<beta> = Confirmed then Refuted else Open)"
| "kleene \<pi> v i (Exists \<alpha>) =
     (if \<exists>z. kleene \<pi> (z # v) i \<alpha> = Confirmed then Confirmed
      else if \<forall>z. kleene \<pi> (z # v) i \<alpha> = Refuted then Refuted else Open)"
| "kleene \<pi> v i (Next I \<beta>) =
     (if fbox \<pi> I i (Suc i) \<and> kleene \<pi> v (Suc i) \<beta> = Confirmed then Confirmed
      else if kleene \<pi> v (Suc i) \<beta> = Refuted \<or> Suc i \<notin> nreach \<pi> I i then Refuted else Open)"
| "kleene \<pi> v i (Prev I \<beta>) = (case i of 0 \<Rightarrow> Refuted | Suc j \<Rightarrow>
     (if pbox \<pi> I i j \<and> kleene \<pi> v j \<beta> = Confirmed then Confirmed
      else if kleene \<pi> v j \<beta> = Refuted \<or> j \<notin> nreach_past \<pi> I i then Refuted else Open))"
| "kleene \<pi> v i (Since \<alpha> I \<beta>) =
     (if \<exists>j\<le>i. pbox \<pi> I i j \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
               (\<forall>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Confirmed) then Confirmed
      else if \<forall>j \<in> nreach_past \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
               (\<exists>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Refuted) then Refuted else Open)"
| "kleene \<pi> v i (Until \<alpha> I \<beta>) =
     (if \<exists>j\<ge>i. fbox \<pi> I i j \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
               (\<forall>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Confirmed) then Confirmed
      else if \<forall>j \<in> nreach \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
               (\<exists>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Refuted) then Refuted else Open)"
| "kleene \<pi> v i (NegSince \<alpha> I \<beta>) =
     (if \<exists>j\<le>i. pbox \<pi> I i j \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
               (\<forall>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Refuted) then Confirmed
      else if \<forall>j \<in> nreach_past \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
               (\<exists>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Confirmed) then Refuted else Open)"
| "kleene \<pi> v i (NegUntil \<alpha> I \<beta>) =
     (if \<exists>j\<ge>i. fbox \<pi> I i j \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
               (\<forall>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Refuted) then Confirmed
      else if \<forall>j \<in> nreach \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
               (\<exists>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Confirmed) then Refuted else Open)"

text \<open>The family the evaluator induces settles exactly the pairs it decides.\<close>

definition kleene_settled :: "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data settled" where
  "kleene_settled \<pi> \<alpha> = {(v, i). kleene \<pi> v i \<alpha> \<noteq> Open}"

lemma kleene_settled_iff [simp]: "(v, i) \<in> kleene_settled \<pi> \<alpha> \<longleftrightarrow> kleene \<pi> v i \<alpha> \<noteq> Open"
  by (simp add: kleene_settled_def)

subsection \<open>The values of the temporal operators\<close>

lemma kleene_Next_C:
  "kleene \<pi> v i (Next I \<beta>) = Confirmed \<longleftrightarrow>
     fbox \<pi> I i (Suc i) \<and> kleene \<pi> v (Suc i) \<beta> = Confirmed"
  by simp

lemma kleene_Prev_C:
  "kleene \<pi> v i (Prev I \<beta>) = Confirmed \<longleftrightarrow>
     (\<exists>j. i = Suc j \<and> pbox \<pi> I i j \<and> kleene \<pi> v j \<beta> = Confirmed)"
  by (cases i) simp_all

lemma kleene_Since_C:
  "kleene \<pi> v i (Since \<alpha> I \<beta>) = Confirmed \<longleftrightarrow>
     (\<exists>j\<le>i. pbox \<pi> I i j \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
        (\<forall>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Confirmed))"
  by simp

lemma kleene_Since_decided:
  "kleene \<pi> v i (Since \<alpha> I \<beta>) \<noteq> Open \<longleftrightarrow>
     (\<exists>j\<le>i. pbox \<pi> I i j \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
        (\<forall>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Confirmed)) \<or>
     (\<forall>j \<in> nreach_past \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
        (\<exists>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Refuted))"
  by (simp only: kleene.simps if3_simps) blast

lemma kleene_Until_C:
  "kleene \<pi> v i (Until \<alpha> I \<beta>) = Confirmed \<longleftrightarrow>
     (\<exists>j\<ge>i. fbox \<pi> I i j \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
        (\<forall>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Confirmed))"
  by simp

lemma kleene_Until_decided:
  "kleene \<pi> v i (Until \<alpha> I \<beta>) \<noteq> Open \<longleftrightarrow>
     (\<exists>j\<ge>i. fbox \<pi> I i j \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
        (\<forall>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Confirmed)) \<or>
     (\<forall>j \<in> nreach \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
        (\<exists>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Refuted))"
  by (simp only: kleene.simps if3_simps) blast

lemma kleene_NegSince_C:
  "kleene \<pi> v i (NegSince \<alpha> I \<beta>) = Confirmed \<longleftrightarrow>
     (\<exists>j\<le>i. pbox \<pi> I i j \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
        (\<forall>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Refuted))"
  by simp

lemma kleene_NegSince_decided:
  "kleene \<pi> v i (NegSince \<alpha> I \<beta>) \<noteq> Open \<longleftrightarrow>
     (\<exists>j\<le>i. pbox \<pi> I i j \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
        (\<forall>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Refuted)) \<or>
     (\<forall>j \<in> nreach_past \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
        (\<exists>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Confirmed))"
  by (simp only: kleene.simps if3_simps) blast

lemma kleene_NegUntil_C:
  "kleene \<pi> v i (NegUntil \<alpha> I \<beta>) = Confirmed \<longleftrightarrow>
     (\<exists>j\<ge>i. fbox \<pi> I i j \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
        (\<forall>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Refuted))"
  by simp

lemma kleene_NegUntil_decided:
  "kleene \<pi> v i (NegUntil \<alpha> I \<beta>) \<noteq> Open \<longleftrightarrow>
     (\<exists>j\<ge>i. fbox \<pi> I i j \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
        (\<forall>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Refuted)) \<or>
     (\<forall>j \<in> nreach \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
        (\<exists>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Confirmed))"
  by (simp only: kleene.simps if3_simps) blast

text \<open>The semantics states its window conditions with the same certain windows.\<close>

lemma ooomon_rt_Next_box:
  "ooomon_rt S \<pi> v i (Next I \<beta>) \<longleftrightarrow> fbox \<pi> I i (Suc i) \<and> ooomon_rt S \<pi> v (Suc i) \<beta>"
  by (simp add: fbox_def)

lemma ooomon_rt_Prev_box:
  "ooomon_rt S \<pi> v i (Prev I \<beta>) \<longleftrightarrow> (\<exists>j. i = Suc j \<and> pbox \<pi> I i j \<and> ooomon_rt S \<pi> v j \<beta>)"
  by (cases i) (simp_all add: pbox_def)

lemma ooomon_rt_Since_box:
  "ooomon_rt S \<pi> v i (Since \<alpha> I \<beta>) \<longleftrightarrow>
     (\<exists>j\<le>i. pbox \<pi> I i j \<and> ooomon_rt S \<pi> v j \<beta> \<and> (\<forall>k \<in> {j<..i}. ooomon_rt S \<pi> v k \<alpha>))"
  by (simp add: pbox_def)

lemma ooomon_rt_Until_box:
  "ooomon_rt S \<pi> v i (Until \<alpha> I \<beta>) \<longleftrightarrow>
     (\<exists>j\<ge>i. fbox \<pi> I i j \<and> ooomon_rt S \<pi> v j \<beta> \<and> (\<forall>k \<in> {i..<j}. ooomon_rt S \<pi> v k \<alpha>))"
  by (simp add: fbox_def)

lemma ooomon_rt_NegSince_box:
  "ooomon_rt S \<pi> v i (NegSince \<alpha> I \<beta>) \<longleftrightarrow>
     (\<exists>j\<le>i. pbox \<pi> I i j \<and> ooomon_rt S \<pi> v j \<beta> \<and>
        (\<forall>k \<in> {j<..i}. (v, k) \<in> S \<alpha> \<and> \<not> ooomon_rt S \<pi> v k \<alpha>))"
  by (simp add: pbox_def)

lemma ooomon_rt_NegUntil_box:
  "ooomon_rt S \<pi> v i (NegUntil \<alpha> I \<beta>) \<longleftrightarrow>
     (\<exists>j\<ge>i. fbox \<pi> I i j \<and> ooomon_rt S \<pi> v j \<beta> \<and>
        (\<forall>k \<in> {i..<j}. (v, k) \<in> S \<alpha> \<and> \<not> ooomon_rt S \<pi> v k \<alpha>))"
  by (simp add: fbox_def)

section \<open>Windows at known time-stamps\<close>

lemma pbox_rembed:
  assumes "pbox \<pi> I i j" and "rembed \<pi> \<sigma>"
  shows "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I"
  using assms(1) rembed_rlower_le[OF assms(2)] rembed_le_rupper[OF assms(2)]
  unfolding pbox_def by blast

lemma fbox_rembed:
  assumes "fbox \<pi> I i j" and "rembed \<pi> \<sigma>"
  shows "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I"
  using assms(1) rembed_rlower_le[OF assms(2)] rembed_le_rupper[OF assms(2)]
  unfolding fbox_def by blast

lemma pbox_nreach_past:
  assumes "pbox \<pi> I i j" and "j \<le> i"
  shows "j \<in> nreach_past \<pi> I i"
proof -
  obtain \<sigma> where e: "rembed \<pi> \<sigma>" using rembed_exists by blast
  show ?thesis by (rule nreach_past_witness[OF e assms(2) pbox_rembed[OF assms(1) e]])
qed

lemma fbox_nreach:
  assumes "fbox \<pi> I i j" and "i \<le> j"
  shows "j \<in> nreach \<pi> I i"
proof -
  obtain \<sigma> where e: "rembed \<pi> \<sigma>" using rembed_exists by blast
  show ?thesis by (rule nreach_witness[OF e assms(2) fbox_rembed[OF assms(1) e]])
qed

lemma rupper_eq_known:
  assumes t: "r\<tau> \<pi> i = Some u"
  shows "rupper \<pi> i = enat u"
proof -
  obtain \<sigma> where e: "rembed \<pi> \<sigma>" using rembed_exists by blast
  have tu: "\<tau> \<sigma> i = u" by (rule r\<tau>_rembed[OF t e])
  have "rupper \<pi> i = enat (\<tau> \<sigma> i)"
    by (rule rembed_rupper_eq[OF t e r\<tau>_rlength]) (simp add: t)
  thus ?thesis using tu by simp
qed

text \<open>At time-points with known time-stamps the admissible time-stamps are exact, so a condition
  quantified over them reduces to the known time-stamps.\<close>

lemma dated_box:
  assumes ti: "r\<tau> \<pi> i = Some a" and tj: "r\<tau> \<pi> j = Some b"
  shows "(\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
           rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> Q t t') \<longleftrightarrow> Q a b"
proof -
  have li: "rlower \<pi> i = a" by (rule rlower_eq_known[OF ti])
  have lj: "rlower \<pi> j = b" by (rule rlower_eq_known[OF tj])
  have ui: "rupper \<pi> i = enat a" by (rule rupper_eq_known[OF ti])
  have uj: "rupper \<pi> j = enat b" by (rule rupper_eq_known[OF tj])
  show ?thesis
  proof
    assume H: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                 rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> Q t t'"
    have "rlower \<pi> i \<le> a \<longrightarrow> enat a \<le> rupper \<pi> i \<longrightarrow>
          rlower \<pi> j \<le> b \<longrightarrow> enat b \<le> rupper \<pi> j \<longrightarrow> Q a b"
      using H by blast
    thus "Q a b" using li lj ui uj by simp
  next
    assume q: "Q a b"
    show "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
            rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> Q t t'"
    proof (intro allI impI)
      fix t t'
      assume "rlower \<pi> i \<le> t" "enat t \<le> rupper \<pi> i" "rlower \<pi> j \<le> t'" "enat t' \<le> rupper \<pi> j"
      hence "a \<le> t" "enat t \<le> enat a" "b \<le> t'" "enat t' \<le> enat b"
        using li lj ui uj by simp_all
      hence "t = a" "t' = b" by simp_all
      thus "Q t t'" using q by simp
    qed
  qed
qed

lemma all_gaps_dated:
  assumes ti: "r\<tau> \<pi> i = Some a" and tj: "r\<tau> \<pi> j = Some b"
  shows "all_gaps \<pi> i j P \<longleftrightarrow> P (a - b)"
proof -
  have box: "(\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
               rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> P (t - t')) \<longleftrightarrow> P (a - b)"
    by (rule dated_box[OF ti tj, where Q = "\<lambda>t t'. P (t - t')"])
  have ab: "i = j \<Longrightarrow> a = b" using ti tj by simp
  show ?thesis unfolding all_gaps_def box using ab by auto
qed

lemma pbox_dated:
  assumes ti: "r\<tau> \<pi> i = Some a" and tj: "r\<tau> \<pi> j = Some b"
  shows "pbox \<pi> I i j \<longleftrightarrow> mem (a - b) I"
  unfolding pbox_def by (rule dated_box[OF ti tj, where Q = "\<lambda>t t'. mem (t - t') I"])

lemma fbox_dated:
  assumes ti: "r\<tau> \<pi> i = Some a" and tj: "r\<tau> \<pi> j = Some b"
  shows "fbox \<pi> I i j \<longleftrightarrow> mem (b - a) I"
  unfolding fbox_def by (rule dated_box[OF ti tj, where Q = "\<lambda>t t'. mem (t' - t) I"])

lemma nreach_past_dated:
  assumes ti: "r\<tau> \<pi> i = Some a" and tj: "r\<tau> \<pi> j = Some b" and ji: "j \<le> i"
  shows "j \<in> nreach_past \<pi> I i \<longleftrightarrow> mem (a - b) I"
  unfolding nreach_past_def using ji all_gaps_dated[OF ti tj, of "\<lambda>d. \<not> mem d I"] by simp

lemma nreach_dated:
  assumes ti: "r\<tau> \<pi> i = Some a" and tj: "r\<tau> \<pi> j = Some b" and ij: "i \<le> j"
  shows "j \<in> nreach \<pi> I i \<longleftrightarrow> mem (b - a) I"
  unfolding nreach_def using ij all_gaps_dated[OF tj ti, of "\<lambda>d. \<not> mem d I"] by simp

section \<open>Soundness of the evaluator\<close>

text \<open>A confirmed pair holds in every completion and a refuted pair holds in none.\<close>

theorem kleene_sound:
  assumes emb: "rembed \<pi> \<sigma>"
  shows "(kleene \<pi> v i \<alpha> = Confirmed \<longrightarrow> ooosat \<sigma> v i \<alpha>) \<and>
         (kleene \<pi> v i \<alpha> = Refuted \<longrightarrow> \<not> ooosat \<sigma> v i \<alpha>)"
proof (induction \<alpha> arbitrary: v i)
  case (Pred r ts)
  show ?case
    using r\<Gamma>_rembed[OF _ emb] rsettled_rembed[OF _ _ emb]
    by (auto simp: ooosat_def)
next
  case (ExtendEq \<alpha> x t)
  show ?case using ExtendEq.IH[of v i] by (auto simp: ooosat_def)
next
  case (FilterEq \<alpha> n t1 t2)
  show ?case using FilterEq.IH[of v i] by (cases n) (auto simp: ooosat_def)
next
  case (Equality t1 t2)
  show ?case by (auto simp: ooosat_def)
next
  case (Union \<alpha> \<beta>)
  show ?case using Union.IH(1)[of v i] Union.IH(2)[of v i] by (auto simp: ooosat_def)
next
  case (Join \<alpha> \<beta>)
  show ?case using Join.IH(1)[of v i] Join.IH(2)[of v i] by (auto simp: ooosat_def)
next
  case (AntiJoin \<alpha> \<beta>)
  show ?case using AntiJoin.IH(1)[of v i] AntiJoin.IH(2)[of v i] by (auto simp: ooosat_def)
next
  case (Exists \<alpha>)
  have C: "\<And>z. kleene \<pi> (z # v) i \<alpha> = Confirmed \<Longrightarrow> ooosat \<sigma> (z # v) i \<alpha>"
    using Exists.IH by blast
  have R: "\<And>z. kleene \<pi> (z # v) i \<alpha> = Refuted \<Longrightarrow> \<not> ooosat \<sigma> (z # v) i \<alpha>"
    using Exists.IH by blast
  show ?case
  proof (intro conjI impI)
    assume "kleene \<pi> v i (Exists \<alpha>) = Confirmed"
    then obtain z where "kleene \<pi> (z # v) i \<alpha> = Confirmed" by auto
    hence "ooosat \<sigma> (z # v) i \<alpha>" by (rule C)
    thus "ooosat \<sigma> v i (Exists \<alpha>)" by (auto simp: ooosat_def)
  next
    assume "kleene \<pi> v i (Exists \<alpha>) = Refuted"
    hence "\<forall>z. kleene \<pi> (z # v) i \<alpha> = Refuted" by auto
    hence "\<forall>z. \<not> ooosat \<sigma> (z # v) i \<alpha>" using R by blast
    thus "\<not> ooosat \<sigma> v i (Exists \<alpha>)" by (simp add: ooosat_def)
  qed
next
  case (Next I \<beta>)
  have IH: "(kleene \<pi> v (Suc i) \<beta> = Confirmed \<longrightarrow> ooosat \<sigma> v (Suc i) \<beta>) \<and>
            (kleene \<pi> v (Suc i) \<beta> = Refuted \<longrightarrow> \<not> ooosat \<sigma> v (Suc i) \<beta>)"
    by (rule Next.IH)
  have nr: "\<not> mem (\<tau> \<sigma> (Suc i) - \<tau> \<sigma> i) I" if "Suc i \<notin> nreach \<pi> I i"
    using nreach_witness[OF emb, of i "Suc i" I] that by auto
  have fb: "mem (\<tau> \<sigma> (Suc i) - \<tau> \<sigma> i) I" if "fbox \<pi> I i (Suc i)"
    by (rule fbox_rembed[OF that emb])
  show ?case using IH nr fb by (auto simp: ooosat_def)
next
  case (Prev I \<beta>)
  show ?case
  proof (cases i)
    case 0 thus ?thesis by (simp add: ooosat_def)
  next
    case (Suc j)
    have IH: "(kleene \<pi> v j \<beta> = Confirmed \<longrightarrow> ooosat \<sigma> v j \<beta>) \<and>
              (kleene \<pi> v j \<beta> = Refuted \<longrightarrow> \<not> ooosat \<sigma> v j \<beta>)"
      by (rule Prev.IH)
    have nr: "\<not> mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I" if "j \<notin> nreach_past \<pi> I i"
      using nreach_past_witness[OF emb, of j i I] that Suc by auto
    have pb: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I" if "pbox \<pi> I i j"
      by (rule pbox_rembed[OF that emb])
    show ?thesis using IH nr pb Suc by (auto simp: ooosat_def)
  qed
next
  case (Since \<alpha> I \<beta>)
  have Ca: "\<And>k. kleene \<pi> v k \<alpha> = Confirmed \<Longrightarrow> ooosat \<sigma> v k \<alpha>" using Since.IH(1) by blast
  have Ra: "\<And>k. kleene \<pi> v k \<alpha> = Refuted \<Longrightarrow> \<not> ooosat \<sigma> v k \<alpha>" using Since.IH(1) by blast
  have Cb: "\<And>k. kleene \<pi> v k \<beta> = Confirmed \<Longrightarrow> ooosat \<sigma> v k \<beta>" using Since.IH(2) by blast
  have Rb: "\<And>k. kleene \<pi> v k \<beta> = Refuted \<Longrightarrow> \<not> ooosat \<sigma> v k \<beta>" using Since.IH(2) by blast
  show ?case
  proof (intro conjI impI)
    assume "kleene \<pi> v i (Since \<alpha> I \<beta>) = Confirmed"
    then obtain j where ji: "j \<le> i" and pb: "pbox \<pi> I i j"
      and bj: "kleene \<pi> v j \<beta> = Confirmed" and ak: "\<forall>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Confirmed"
      unfolding kleene_Since_C by blast
    have "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I" by (rule pbox_rembed[OF pb emb])
    moreover have "ooosat \<sigma> v j \<beta>" by (rule Cb[OF bj])
    moreover have "\<forall>k \<in> {j<..i}. ooosat \<sigma> v k \<alpha>" using Ca ak by blast
    ultimately show "ooosat \<sigma> v i (Since \<alpha> I \<beta>)" using ji by (auto simp: ooosat_def)
  next
    assume "kleene \<pi> v i (Since \<alpha> I \<beta>) = Refuted"
    hence r: "\<forall>j \<in> nreach_past \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
                (\<exists>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Refuted)"
      by (simp only: kleene.simps if3_simps) blast
    show "\<not> ooosat \<sigma> v i (Since \<alpha> I \<beta>)"
    proof
      assume "ooosat \<sigma> v i (Since \<alpha> I \<beta>)"
      then obtain j where ji: "j \<le> i" and m: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I"
        and sb: "ooosat \<sigma> v j \<beta>" and sa: "\<forall>k \<in> {j<..i}. ooosat \<sigma> v k \<alpha>"
        by (auto simp: ooosat_def)
      have "j \<in> nreach_past \<pi> I i" by (rule nreach_past_witness[OF emb ji m])
      thus False using r Rb sb Ra sa by blast
    qed
  qed
next
  case (Until \<alpha> I \<beta>)
  have Ca: "\<And>k. kleene \<pi> v k \<alpha> = Confirmed \<Longrightarrow> ooosat \<sigma> v k \<alpha>" using Until.IH(1) by blast
  have Ra: "\<And>k. kleene \<pi> v k \<alpha> = Refuted \<Longrightarrow> \<not> ooosat \<sigma> v k \<alpha>" using Until.IH(1) by blast
  have Cb: "\<And>k. kleene \<pi> v k \<beta> = Confirmed \<Longrightarrow> ooosat \<sigma> v k \<beta>" using Until.IH(2) by blast
  have Rb: "\<And>k. kleene \<pi> v k \<beta> = Refuted \<Longrightarrow> \<not> ooosat \<sigma> v k \<beta>" using Until.IH(2) by blast
  show ?case
  proof (intro conjI impI)
    assume "kleene \<pi> v i (Until \<alpha> I \<beta>) = Confirmed"
    then obtain j where ij: "i \<le> j" and fb: "fbox \<pi> I i j"
      and bj: "kleene \<pi> v j \<beta> = Confirmed" and ak: "\<forall>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Confirmed"
      unfolding kleene_Until_C by blast
    have "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I" by (rule fbox_rembed[OF fb emb])
    moreover have "ooosat \<sigma> v j \<beta>" by (rule Cb[OF bj])
    moreover have "\<forall>k \<in> {i..<j}. ooosat \<sigma> v k \<alpha>" using Ca ak by blast
    ultimately show "ooosat \<sigma> v i (Until \<alpha> I \<beta>)" using ij by (auto simp: ooosat_def)
  next
    assume "kleene \<pi> v i (Until \<alpha> I \<beta>) = Refuted"
    hence r: "\<forall>j \<in> nreach \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
                (\<exists>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Refuted)"
      by (simp only: kleene.simps if3_simps) blast
    show "\<not> ooosat \<sigma> v i (Until \<alpha> I \<beta>)"
    proof
      assume "ooosat \<sigma> v i (Until \<alpha> I \<beta>)"
      then obtain j where ij: "i \<le> j" and m: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I"
        and sb: "ooosat \<sigma> v j \<beta>" and sa: "\<forall>k \<in> {i..<j}. ooosat \<sigma> v k \<alpha>"
        by (auto simp: ooosat_def)
      have "j \<in> nreach \<pi> I i" by (rule nreach_witness[OF emb ij m])
      thus False using r Rb sb Ra sa by blast
    qed
  qed
next
  case (NegSince \<alpha> I \<beta>)
  have Ca: "\<And>k. kleene \<pi> v k \<alpha> = Confirmed \<Longrightarrow> ooosat \<sigma> v k \<alpha>" using NegSince.IH(1) by blast
  have Ra: "\<And>k. kleene \<pi> v k \<alpha> = Refuted \<Longrightarrow> \<not> ooosat \<sigma> v k \<alpha>" using NegSince.IH(1) by blast
  have Cb: "\<And>k. kleene \<pi> v k \<beta> = Confirmed \<Longrightarrow> ooosat \<sigma> v k \<beta>" using NegSince.IH(2) by blast
  have Rb: "\<And>k. kleene \<pi> v k \<beta> = Refuted \<Longrightarrow> \<not> ooosat \<sigma> v k \<beta>" using NegSince.IH(2) by blast
  show ?case
  proof (intro conjI impI)
    assume "kleene \<pi> v i (NegSince \<alpha> I \<beta>) = Confirmed"
    then obtain j where ji: "j \<le> i" and pb: "pbox \<pi> I i j"
      and bj: "kleene \<pi> v j \<beta> = Confirmed" and ak: "\<forall>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Refuted"
      unfolding kleene_NegSince_C by blast
    have "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I" by (rule pbox_rembed[OF pb emb])
    moreover have "ooosat \<sigma> v j \<beta>" by (rule Cb[OF bj])
    moreover have "\<forall>k \<in> {j<..i}. \<not> ooosat \<sigma> v k \<alpha>" using Ra ak by blast
    ultimately show "ooosat \<sigma> v i (NegSince \<alpha> I \<beta>)" using ji by (auto simp: ooosat_def)
  next
    assume "kleene \<pi> v i (NegSince \<alpha> I \<beta>) = Refuted"
    hence r: "\<forall>j \<in> nreach_past \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
                (\<exists>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Confirmed)"
      by (simp only: kleene.simps if3_simps) blast
    show "\<not> ooosat \<sigma> v i (NegSince \<alpha> I \<beta>)"
    proof
      assume "ooosat \<sigma> v i (NegSince \<alpha> I \<beta>)"
      then obtain j where ji: "j \<le> i" and m: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I"
        and sb: "ooosat \<sigma> v j \<beta>" and sa: "\<forall>k \<in> {j<..i}. \<not> ooosat \<sigma> v k \<alpha>"
        by (auto simp: ooosat_def)
      have "j \<in> nreach_past \<pi> I i" by (rule nreach_past_witness[OF emb ji m])
      thus False using r Rb sb Ca sa by blast
    qed
  qed
next
  case (NegUntil \<alpha> I \<beta>)
  have Ca: "\<And>k. kleene \<pi> v k \<alpha> = Confirmed \<Longrightarrow> ooosat \<sigma> v k \<alpha>" using NegUntil.IH(1) by blast
  have Ra: "\<And>k. kleene \<pi> v k \<alpha> = Refuted \<Longrightarrow> \<not> ooosat \<sigma> v k \<alpha>" using NegUntil.IH(1) by blast
  have Cb: "\<And>k. kleene \<pi> v k \<beta> = Confirmed \<Longrightarrow> ooosat \<sigma> v k \<beta>" using NegUntil.IH(2) by blast
  have Rb: "\<And>k. kleene \<pi> v k \<beta> = Refuted \<Longrightarrow> \<not> ooosat \<sigma> v k \<beta>" using NegUntil.IH(2) by blast
  show ?case
  proof (intro conjI impI)
    assume "kleene \<pi> v i (NegUntil \<alpha> I \<beta>) = Confirmed"
    then obtain j where ij: "i \<le> j" and fb: "fbox \<pi> I i j"
      and bj: "kleene \<pi> v j \<beta> = Confirmed" and ak: "\<forall>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Refuted"
      unfolding kleene_NegUntil_C by blast
    have "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I" by (rule fbox_rembed[OF fb emb])
    moreover have "ooosat \<sigma> v j \<beta>" by (rule Cb[OF bj])
    moreover have "\<forall>k \<in> {i..<j}. \<not> ooosat \<sigma> v k \<alpha>" using Ra ak by blast
    ultimately show "ooosat \<sigma> v i (NegUntil \<alpha> I \<beta>)" using ij by (auto simp: ooosat_def)
  next
    assume "kleene \<pi> v i (NegUntil \<alpha> I \<beta>) = Refuted"
    hence r: "\<forall>j \<in> nreach \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
                (\<exists>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Confirmed)"
      by (simp only: kleene.simps if3_simps) blast
    show "\<not> ooosat \<sigma> v i (NegUntil \<alpha> I \<beta>)"
    proof
      assume "ooosat \<sigma> v i (NegUntil \<alpha> I \<beta>)"
      then obtain j where ij: "i \<le> j" and m: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I"
        and sb: "ooosat \<sigma> v j \<beta>" and sa: "\<forall>k \<in> {i..<j}. \<not> ooosat \<sigma> v k \<alpha>"
        by (auto simp: ooosat_def)
      have "j \<in> nreach \<pi> I i" by (rule nreach_witness[OF emb ij m])
      thus False using r Rb sb Ca sa by blast
    qed
  qed
qed

section \<open>The family of decided pairs\<close>

text \<open>Under the decided pairs the semantics reports exactly what the evaluator confirms.  At the
  negated argument of an anti-join and in a negated window, a decided pair that is not reported is
  refuted.\<close>

theorem kleene_adequate:
  "ooomon_rt (kleene_settled \<pi>) \<pi> v i \<alpha> \<longleftrightarrow> kleene \<pi> v i \<alpha> = Confirmed"
proof (induction \<alpha> arbitrary: v i)
  case (Pred r ts)
  show ?case by simp
next
  case (ExtendEq \<alpha> x t)
  show ?case using ExtendEq.IH[of v i] by auto
next
  case (FilterEq \<alpha> n t1 t2)
  show ?case using FilterEq.IH[of v i] by auto
next
  case (Equality t1 t2)
  show ?case by auto
next
  case (Union \<alpha> \<beta>)
  show ?case using Union.IH(1)[of v i] Union.IH(2)[of v i] by simp
next
  case (Join \<alpha> \<beta>)
  show ?case using Join.IH(1)[of v i] Join.IH(2)[of v i] by simp
next
  case (AntiJoin \<alpha> \<beta>)
  show ?case using AntiJoin.IH(1)[of v i] AntiJoin.IH(2)[of v i]
    by (auto simp: verdict3_not_Open)
next
  case (Exists \<alpha>)
  show ?case using Exists.IH by simp
next
  case (Next I \<beta>)
  show ?case unfolding ooomon_rt_Next_box kleene_Next_C using Next.IH by simp
next
  case (Prev I \<beta>)
  show ?case unfolding ooomon_rt_Prev_box kleene_Prev_C using Prev.IH by simp
next
  case (Since \<alpha> I \<beta>)
  show ?case unfolding ooomon_rt_Since_box kleene_Since_C using Since.IH by simp
next
  case (Until \<alpha> I \<beta>)
  show ?case unfolding ooomon_rt_Until_box kleene_Until_C using Until.IH by simp
next
  case (NegSince \<alpha> I \<beta>)
  show ?case unfolding ooomon_rt_NegSince_box kleene_NegSince_C using NegSince.IH by simp
next
  case (NegUntil \<alpha> I \<beta>)
  show ?case unfolding ooomon_rt_NegUntil_box kleene_NegUntil_C using NegUntil.IH by simp
qed

section \<open>The family as two sets\<close>

text \<open>A refutation excludes a confirmation, because a candidate with a certain window is
  reachable.\<close>

lemma kleene_Next_R:
  "kleene \<pi> v i (Next I \<beta>) = Refuted \<longleftrightarrow>
     kleene \<pi> v (Suc i) \<beta> = Refuted \<or> Suc i \<notin> nreach \<pi> I i"
proof
  assume "kleene \<pi> v i (Next I \<beta>) = Refuted"
  thus "kleene \<pi> v (Suc i) \<beta> = Refuted \<or> Suc i \<notin> nreach \<pi> I i" by simp
next
  assume r: "kleene \<pi> v (Suc i) \<beta> = Refuted \<or> Suc i \<notin> nreach \<pi> I i"
  have "\<not> (fbox \<pi> I i (Suc i) \<and> kleene \<pi> v (Suc i) \<beta> = Confirmed)"
    using r fbox_nreach[of \<pi> I i "Suc i"] by auto
  thus "kleene \<pi> v i (Next I \<beta>) = Refuted" using r by simp
qed

lemma kleene_Prev_R:
  "kleene \<pi> v i (Prev I \<beta>) = Refuted \<longleftrightarrow>
     (case i of 0 \<Rightarrow> True | Suc j \<Rightarrow> kleene \<pi> v j \<beta> = Refuted \<or> j \<notin> nreach_past \<pi> I i)"
proof (cases i)
  case 0 thus ?thesis by simp
next
  case (Suc j)
  have "\<not> (pbox \<pi> I i j \<and> kleene \<pi> v j \<beta> = Confirmed)"
    if "kleene \<pi> v j \<beta> = Refuted \<or> j \<notin> nreach_past \<pi> I i"
    using that pbox_nreach_past[of \<pi> I i j] Suc by auto
  thus ?thesis using Suc by auto
qed

lemma kleene_Since_R:
  "kleene \<pi> v i (Since \<alpha> I \<beta>) = Refuted \<longleftrightarrow>
     (\<forall>j \<in> nreach_past \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
        (\<exists>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Refuted))"
proof
  assume "kleene \<pi> v i (Since \<alpha> I \<beta>) = Refuted"
  thus "\<forall>j \<in> nreach_past \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
          (\<exists>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Refuted)"
    by (simp only: kleene.simps if3_simps) blast
next
  assume r: "\<forall>j \<in> nreach_past \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
               (\<exists>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Refuted)"
  have nc: "\<not> (\<exists>j\<le>i. pbox \<pi> I i j \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
               (\<forall>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Confirmed))"
  proof
    assume "\<exists>j\<le>i. pbox \<pi> I i j \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
              (\<forall>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Confirmed)"
    then obtain j where ji: "j \<le> i" and pb: "pbox \<pi> I i j"
      and bj: "kleene \<pi> v j \<beta> = Confirmed" and ak: "\<forall>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Confirmed"
      by blast
    have "j \<in> nreach_past \<pi> I i" by (rule pbox_nreach_past[OF pb ji])
    hence "kleene \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Refuted)"
      using r by blast
    thus False using bj ak by auto
  qed
  show "kleene \<pi> v i (Since \<alpha> I \<beta>) = Refuted"
    using nc r by (simp only: kleene.simps if3_simps) blast
qed

lemma kleene_Until_R:
  "kleene \<pi> v i (Until \<alpha> I \<beta>) = Refuted \<longleftrightarrow>
     (\<forall>j \<in> nreach \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
        (\<exists>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Refuted))"
proof
  assume "kleene \<pi> v i (Until \<alpha> I \<beta>) = Refuted"
  thus "\<forall>j \<in> nreach \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
          (\<exists>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Refuted)"
    by (simp only: kleene.simps if3_simps) blast
next
  assume r: "\<forall>j \<in> nreach \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
               (\<exists>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Refuted)"
  have nc: "\<not> (\<exists>j\<ge>i. fbox \<pi> I i j \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
               (\<forall>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Confirmed))"
  proof
    assume "\<exists>j\<ge>i. fbox \<pi> I i j \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
              (\<forall>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Confirmed)"
    then obtain j where ij: "i \<le> j" and fb: "fbox \<pi> I i j"
      and bj: "kleene \<pi> v j \<beta> = Confirmed" and ak: "\<forall>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Confirmed"
      by blast
    have "j \<in> nreach \<pi> I i" by (rule fbox_nreach[OF fb ij])
    hence "kleene \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Refuted)"
      using r by blast
    thus False using bj ak by auto
  qed
  show "kleene \<pi> v i (Until \<alpha> I \<beta>) = Refuted"
    using nc r by (simp only: kleene.simps if3_simps) blast
qed

lemma kleene_NegSince_R:
  "kleene \<pi> v i (NegSince \<alpha> I \<beta>) = Refuted \<longleftrightarrow>
     (\<forall>j \<in> nreach_past \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
        (\<exists>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Confirmed))"
proof
  assume "kleene \<pi> v i (NegSince \<alpha> I \<beta>) = Refuted"
  thus "\<forall>j \<in> nreach_past \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
          (\<exists>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Confirmed)"
    by (simp only: kleene.simps if3_simps) blast
next
  assume r: "\<forall>j \<in> nreach_past \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
               (\<exists>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Confirmed)"
  have nc: "\<not> (\<exists>j\<le>i. pbox \<pi> I i j \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
               (\<forall>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Refuted))"
  proof
    assume "\<exists>j\<le>i. pbox \<pi> I i j \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
              (\<forall>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Refuted)"
    then obtain j where ji: "j \<le> i" and pb: "pbox \<pi> I i j"
      and bj: "kleene \<pi> v j \<beta> = Confirmed" and ak: "\<forall>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Refuted"
      by blast
    have "j \<in> nreach_past \<pi> I i" by (rule pbox_nreach_past[OF pb ji])
    hence "kleene \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Confirmed)"
      using r by blast
    thus False using bj ak by auto
  qed
  show "kleene \<pi> v i (NegSince \<alpha> I \<beta>) = Refuted"
    using nc r by (simp only: kleene.simps if3_simps) blast
qed

lemma kleene_NegUntil_R:
  "kleene \<pi> v i (NegUntil \<alpha> I \<beta>) = Refuted \<longleftrightarrow>
     (\<forall>j \<in> nreach \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
        (\<exists>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Confirmed))"
proof
  assume "kleene \<pi> v i (NegUntil \<alpha> I \<beta>) = Refuted"
  thus "\<forall>j \<in> nreach \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
          (\<exists>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Confirmed)"
    by (simp only: kleene.simps if3_simps) blast
next
  assume r: "\<forall>j \<in> nreach \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
               (\<exists>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Confirmed)"
  have nc: "\<not> (\<exists>j\<ge>i. fbox \<pi> I i j \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
               (\<forall>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Refuted))"
  proof
    assume "\<exists>j\<ge>i. fbox \<pi> I i j \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
              (\<forall>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Refuted)"
    then obtain j where ij: "i \<le> j" and fb: "fbox \<pi> I i j"
      and bj: "kleene \<pi> v j \<beta> = Confirmed" and ak: "\<forall>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Refuted"
      by blast
    have "j \<in> nreach \<pi> I i" by (rule fbox_nreach[OF fb ij])
    hence "kleene \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Confirmed)"
      using r by blast
    thus False using bj ak by auto
  qed
  show "kleene \<pi> v i (NegUntil \<alpha> I \<beta>) = Refuted"
    using nc r by (simp only: kleene.simps if3_simps) blast
qed

text \<open>The pairs at which a formula is surely true and those at which it is surely false are
  defined by recursion on the formula, without the three values.  The flag selects the side.\<close>

primrec sure :: "(Formula.name \<times> event_data list) rtrace \<Rightarrow> bool \<Rightarrow> event_data settled" where
  "sure \<pi> b (Pred r ts) =
     (if b then {(v, i). (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> i}
      else {(v, i). ((r, map (Formula.eval_trm v) ts), i) \<in> rsettled \<pi> \<and>
                    (r, map (Formula.eval_trm v) ts) \<notin> r\<Gamma> \<pi> i})"
| "sure \<pi> b (ExtendEq \<alpha> x t) =
     (if b then sure \<pi> True \<alpha> \<inter> {(v, i). v ! x = Formula.eval_trm v t}
      else sure \<pi> False \<alpha> \<union> {(v, i). v ! x \<noteq> Formula.eval_trm v t})"
| "sure \<pi> b (FilterEq \<alpha> n t1 t2) =
     (if b then sure \<pi> True \<alpha> \<inter>
                {(v, i). (if n then Not else id) (Formula.eval_trm v t1 = Formula.eval_trm v t2)}
      else sure \<pi> False \<alpha> \<union>
                {(v, i). \<not> (if n then Not else id) (Formula.eval_trm v t1 = Formula.eval_trm v t2)})"
| "sure \<pi> b (Equality t1 t2) =
     (if b then {(v, i). Formula.eval_trm v t1 = Formula.eval_trm v t2 \<and> known \<pi> i}
      else {(v, i). Formula.eval_trm v t1 \<noteq> Formula.eval_trm v t2})"
| "sure \<pi> b (tra.Union \<alpha> \<beta>) =
     (if b then sure \<pi> True \<alpha> \<union> sure \<pi> True \<beta> else sure \<pi> False \<alpha> \<inter> sure \<pi> False \<beta>)"
| "sure \<pi> b (Join \<alpha> \<beta>) =
     (if b then sure \<pi> True \<alpha> \<inter> sure \<pi> True \<beta> else sure \<pi> False \<alpha> \<union> sure \<pi> False \<beta>)"
| "sure \<pi> b (AntiJoin \<alpha> \<beta>) =
     (if b then sure \<pi> True \<alpha> \<inter> sure \<pi> False \<beta> else sure \<pi> False \<alpha> \<union> sure \<pi> True \<beta>)"
| "sure \<pi> b (Exists \<alpha>) =
     (if b then {(v, i). \<exists>z. (z # v, i) \<in> sure \<pi> True \<alpha>}
      else {(v, i). \<forall>z. (z # v, i) \<in> sure \<pi> False \<alpha>})"
| "sure \<pi> b (Next I \<beta>) =
     (if b then {(v, i). fbox \<pi> I i (Suc i) \<and> (v, Suc i) \<in> sure \<pi> True \<beta>}
      else {(v, i). (v, Suc i) \<in> sure \<pi> False \<beta> \<or> Suc i \<notin> nreach \<pi> I i})"
| "sure \<pi> b (Prev I \<beta>) =
     (if b then {(v, i). \<exists>j. i = Suc j \<and> pbox \<pi> I i j \<and> (v, j) \<in> sure \<pi> True \<beta>}
      else {(v, i). case i of 0 \<Rightarrow> True
                     | Suc j \<Rightarrow> (v, j) \<in> sure \<pi> False \<beta> \<or> j \<notin> nreach_past \<pi> I i})"
| "sure \<pi> b (Since \<alpha> I \<beta>) =
     (if b then {(v, i). \<exists>j\<le>i. pbox \<pi> I i j \<and> (v, j) \<in> sure \<pi> True \<beta> \<and>
                   (\<forall>k \<in> {j<..i}. (v, k) \<in> sure \<pi> True \<alpha>)}
      else {(v, i). \<forall>j \<in> nreach_past \<pi> I i. (v, j) \<in> sure \<pi> False \<beta> \<or>
                   (\<exists>k \<in> {j<..i}. (v, k) \<in> sure \<pi> False \<alpha>)})"
| "sure \<pi> b (Until \<alpha> I \<beta>) =
     (if b then {(v, i). \<exists>j\<ge>i. fbox \<pi> I i j \<and> (v, j) \<in> sure \<pi> True \<beta> \<and>
                   (\<forall>k \<in> {i..<j}. (v, k) \<in> sure \<pi> True \<alpha>)}
      else {(v, i). \<forall>j \<in> nreach \<pi> I i. (v, j) \<in> sure \<pi> False \<beta> \<or>
                   (\<exists>k \<in> {i..<j}. (v, k) \<in> sure \<pi> False \<alpha>)})"
| "sure \<pi> b (NegSince \<alpha> I \<beta>) =
     (if b then {(v, i). \<exists>j\<le>i. pbox \<pi> I i j \<and> (v, j) \<in> sure \<pi> True \<beta> \<and>
                   (\<forall>k \<in> {j<..i}. (v, k) \<in> sure \<pi> False \<alpha>)}
      else {(v, i). \<forall>j \<in> nreach_past \<pi> I i. (v, j) \<in> sure \<pi> False \<beta> \<or>
                   (\<exists>k \<in> {j<..i}. (v, k) \<in> sure \<pi> True \<alpha>)})"
| "sure \<pi> b (NegUntil \<alpha> I \<beta>) =
     (if b then {(v, i). \<exists>j\<ge>i. fbox \<pi> I i j \<and> (v, j) \<in> sure \<pi> True \<beta> \<and>
                   (\<forall>k \<in> {i..<j}. (v, k) \<in> sure \<pi> False \<alpha>)}
      else {(v, i). \<forall>j \<in> nreach \<pi> I i. (v, j) \<in> sure \<pi> False \<beta> \<or>
                   (\<exists>k \<in> {i..<j}. (v, k) \<in> sure \<pi> True \<alpha>)})"

definition sure_settled :: "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data settled" where
  "sure_settled \<pi> \<alpha> = sure \<pi> True \<alpha> \<union> sure \<pi> False \<alpha>"

text \<open>The surely true pairs are the confirmed ones and the surely false pairs the refuted ones.\<close>

theorem sure_kleene:
  "((v, i) \<in> sure \<pi> True \<alpha> \<longleftrightarrow> kleene \<pi> v i \<alpha> = Confirmed) \<and>
   ((v, i) \<in> sure \<pi> False \<alpha> \<longleftrightarrow> kleene \<pi> v i \<alpha> = Refuted)"
proof (induction \<alpha> arbitrary: v i)
  case (Pred r ts)
  show ?case by auto
next
  case (ExtendEq \<alpha> x t)
  show ?case using ExtendEq.IH[of v i] by auto
next
  case (FilterEq \<alpha> n t1 t2)
  show ?case using FilterEq.IH[of v i] by auto
next
  case (Equality t1 t2)
  show ?case by auto
next
  case (Union \<alpha> \<beta>)
  show ?case using Union.IH(1)[of v i] Union.IH(2)[of v i] by auto
next
  case (Join \<alpha> \<beta>)
  show ?case using Join.IH(1)[of v i] Join.IH(2)[of v i] by auto
next
  case (AntiJoin \<alpha> \<beta>)
  show ?case using AntiJoin.IH(1)[of v i] AntiJoin.IH(2)[of v i] by auto
next
  case (Exists \<alpha>)
  have C: "\<And>z. (z # v, i) \<in> sure \<pi> True \<alpha> \<longleftrightarrow> kleene \<pi> (z # v) i \<alpha> = Confirmed"
    using Exists.IH by blast
  have R: "\<And>z. (z # v, i) \<in> sure \<pi> False \<alpha> \<longleftrightarrow> kleene \<pi> (z # v) i \<alpha> = Refuted"
    using Exists.IH by blast
  show ?case by (auto simp: C R)
next
  case (Next I \<beta>)
  have C: "\<And>v i. (v, i) \<in> sure \<pi> True \<beta> \<longleftrightarrow> kleene \<pi> v i \<beta> = Confirmed"
    using Next.IH by blast
  have R: "\<And>v i. (v, i) \<in> sure \<pi> False \<beta> \<longleftrightarrow> kleene \<pi> v i \<beta> = Refuted"
    using Next.IH by blast
  show ?case unfolding kleene_Next_C kleene_Next_R by (simp add: C R)
next
  case (Prev I \<beta>)
  have C: "\<And>v i. (v, i) \<in> sure \<pi> True \<beta> \<longleftrightarrow> kleene \<pi> v i \<beta> = Confirmed"
    using Prev.IH by blast
  have R: "\<And>v i. (v, i) \<in> sure \<pi> False \<beta> \<longleftrightarrow> kleene \<pi> v i \<beta> = Refuted"
    using Prev.IH by blast
  show ?case unfolding kleene_Prev_C kleene_Prev_R by (simp add: C R split: nat.splits)
next
  case (Since \<alpha> I \<beta>)
  have Ca: "\<And>v i. (v, i) \<in> sure \<pi> True \<alpha> \<longleftrightarrow> kleene \<pi> v i \<alpha> = Confirmed"
    using Since.IH(1) by blast
  have Ra: "\<And>v i. (v, i) \<in> sure \<pi> False \<alpha> \<longleftrightarrow> kleene \<pi> v i \<alpha> = Refuted"
    using Since.IH(1) by blast
  have Cb: "\<And>v i. (v, i) \<in> sure \<pi> True \<beta> \<longleftrightarrow> kleene \<pi> v i \<beta> = Confirmed"
    using Since.IH(2) by blast
  have Rb: "\<And>v i. (v, i) \<in> sure \<pi> False \<beta> \<longleftrightarrow> kleene \<pi> v i \<beta> = Refuted"
    using Since.IH(2) by blast
  show ?case unfolding kleene_Since_C kleene_Since_R by (simp add: Ca Ra Cb Rb)
next
  case (Until \<alpha> I \<beta>)
  have Ca: "\<And>v i. (v, i) \<in> sure \<pi> True \<alpha> \<longleftrightarrow> kleene \<pi> v i \<alpha> = Confirmed"
    using Until.IH(1) by blast
  have Ra: "\<And>v i. (v, i) \<in> sure \<pi> False \<alpha> \<longleftrightarrow> kleene \<pi> v i \<alpha> = Refuted"
    using Until.IH(1) by blast
  have Cb: "\<And>v i. (v, i) \<in> sure \<pi> True \<beta> \<longleftrightarrow> kleene \<pi> v i \<beta> = Confirmed"
    using Until.IH(2) by blast
  have Rb: "\<And>v i. (v, i) \<in> sure \<pi> False \<beta> \<longleftrightarrow> kleene \<pi> v i \<beta> = Refuted"
    using Until.IH(2) by blast
  show ?case unfolding kleene_Until_C kleene_Until_R by (simp add: Ca Ra Cb Rb)
next
  case (NegSince \<alpha> I \<beta>)
  have Ca: "\<And>v i. (v, i) \<in> sure \<pi> True \<alpha> \<longleftrightarrow> kleene \<pi> v i \<alpha> = Confirmed"
    using NegSince.IH(1) by blast
  have Ra: "\<And>v i. (v, i) \<in> sure \<pi> False \<alpha> \<longleftrightarrow> kleene \<pi> v i \<alpha> = Refuted"
    using NegSince.IH(1) by blast
  have Cb: "\<And>v i. (v, i) \<in> sure \<pi> True \<beta> \<longleftrightarrow> kleene \<pi> v i \<beta> = Confirmed"
    using NegSince.IH(2) by blast
  have Rb: "\<And>v i. (v, i) \<in> sure \<pi> False \<beta> \<longleftrightarrow> kleene \<pi> v i \<beta> = Refuted"
    using NegSince.IH(2) by blast
  show ?case unfolding kleene_NegSince_C kleene_NegSince_R by (simp add: Ca Ra Cb Rb)
next
  case (NegUntil \<alpha> I \<beta>)
  have Ca: "\<And>v i. (v, i) \<in> sure \<pi> True \<alpha> \<longleftrightarrow> kleene \<pi> v i \<alpha> = Confirmed"
    using NegUntil.IH(1) by blast
  have Ra: "\<And>v i. (v, i) \<in> sure \<pi> False \<alpha> \<longleftrightarrow> kleene \<pi> v i \<alpha> = Refuted"
    using NegUntil.IH(1) by blast
  have Cb: "\<And>v i. (v, i) \<in> sure \<pi> True \<beta> \<longleftrightarrow> kleene \<pi> v i \<beta> = Confirmed"
    using NegUntil.IH(2) by blast
  have Rb: "\<And>v i. (v, i) \<in> sure \<pi> False \<beta> \<longleftrightarrow> kleene \<pi> v i \<beta> = Refuted"
    using NegUntil.IH(2) by blast
  show ?case unfolding kleene_NegUntil_C kleene_NegUntil_R by (simp add: Ca Ra Cb Rb)
qed

corollary sure_settled_kleene: "sure_settled \<pi> = kleene_settled \<pi>"
proof (intro ext set_eqI)
  fix \<alpha> and p :: "event_data list \<times> nat"
  obtain v i where vi: "p = (v, i)" by (cases p)
  show "p \<in> sure_settled \<pi> \<alpha> \<longleftrightarrow> p \<in> kleene_settled \<pi> \<alpha>"
    unfolding vi sure_settled_def using sure_kleene[of v i \<pi> \<alpha>]
    by (auto simp: verdict3_not_Open)
qed

corollary sure_settled_reports: "ooomon_rt (sure_settled \<pi>) \<pi> v i \<alpha> \<longleftrightarrow> (v, i) \<in> sure \<pi> True \<alpha>"
  unfolding sure_settled_kleene kleene_adequate using sure_kleene[of v i \<pi> \<alpha>] by blast

text \<open>The family settles exactly the pairs the semantics under it reports and the pairs that are
  surely false.  The greatest valid family has the same shape, with the pairs every completion
  refutes in place of the surely false ones (@{thm [source] top_rt_iff}).\<close>

theorem kleene_settled_reported:
  "(v, i) \<in> kleene_settled \<pi> \<alpha> \<longleftrightarrow>
     ooomon_rt (kleene_settled \<pi>) \<pi> v i \<alpha> \<or> kleene \<pi> v i \<alpha> = Refuted"
  by (auto simp: kleene_adequate verdict3_not_Open)

corollary sure_settled_fixpoint:
  "sure_settled \<pi> \<alpha> = {(v, i). ooomon_rt (sure_settled \<pi>) \<pi> v i \<alpha>} \<union> sure \<pi> False \<alpha>"
proof (intro set_eqI)
  fix p :: "event_data list \<times> nat"
  obtain v i where vi: "p = (v, i)" by (cases p)
  have r: "ooomon_rt (sure_settled \<pi>) \<pi> v i \<alpha> \<longleftrightarrow> (v, i) \<in> sure \<pi> True \<alpha>"
    by (rule sure_settled_reports)
  show "p \<in> sure_settled \<pi> \<alpha> \<longleftrightarrow>
          p \<in> {(v, i). ooomon_rt (sure_settled \<pi>) \<pi> v i \<alpha>} \<union> sure \<pi> False \<alpha>"
    unfolding vi using r unfolding sure_settled_def by auto
qed

section \<open>Coherence relative to the evaluator\<close>

text \<open>A family is coherent relative to the evaluator when it settles only decided pairs and the
  semantics under it reports every confirmed pair it settles.  Both conditions read the prefix
  and the family and nothing else.  On families that settle only decided pairs the condition is
  validity, because a refuted pair holds in no completion and a confirmed pair holds in all of
  them.\<close>

definition kleene_coherent ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data settled \<Rightarrow> bool" where
  "kleene_coherent \<pi> S \<longleftrightarrow>
     (\<forall>\<alpha>. S \<alpha> \<subseteq> kleene_settled \<pi> \<alpha>) \<and>
     (\<forall>\<alpha> v i. (v, i) \<in> S \<alpha> \<longrightarrow> kleene \<pi> v i \<alpha> = Confirmed \<longrightarrow> ooomon_rt S \<pi> v i \<alpha>)"

theorem kleene_coherent_iff_valid:
  "kleene_coherent \<pi> S \<longleftrightarrow> valid_rt \<pi> S \<and> (\<forall>\<alpha>. S \<alpha> \<subseteq> kleene_settled \<pi> \<alpha>)"
proof
  assume kc: "kleene_coherent \<pi> S"
  have sub: "\<forall>\<alpha>. S \<alpha> \<subseteq> kleene_settled \<pi> \<alpha>" using kc unfolding kleene_coherent_def by blast
  have del: "\<And>\<alpha> v i. (v, i) \<in> S \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> = Confirmed \<Longrightarrow> ooomon_rt S \<pi> v i \<alpha>"
    using kc unfolding kleene_coherent_def by blast
  have "valid_rt \<pi> S"
    unfolding valid_rt_def
  proof (intro allI subsetI)
    fix \<alpha> p assume p: "p \<in> S \<alpha>"
    obtain v i where vi: "p = (v, i)" by (cases p)
    have s: "(v, i) \<in> S \<alpha>" using p vi by simp
    show "p \<in> complete_at \<pi> S \<alpha>"
      unfolding vi
    proof (rule complete_atI)
      fix \<sigma> assume emb: "rembed \<pi> \<sigma>" and sat: "ooosat \<sigma> v i \<alpha>"
      have "kleene \<pi> v i \<alpha> \<noteq> Open" using subsetD[OF spec[OF sub] s] by simp
      moreover have "kleene \<pi> v i \<alpha> \<noteq> Refuted" using kleene_sound[OF emb, of v i \<alpha>] sat by blast
      ultimately have "kleene \<pi> v i \<alpha> = Confirmed" by (rule verdict3_Confirmed)
      thus "ooomon_rt S \<pi> v i \<alpha>" by (rule del[OF s])
    qed
  qed
  thus "valid_rt \<pi> S \<and> (\<forall>\<alpha>. S \<alpha> \<subseteq> kleene_settled \<pi> \<alpha>)" using sub by blast
next
  assume "valid_rt \<pi> S \<and> (\<forall>\<alpha>. S \<alpha> \<subseteq> kleene_settled \<pi> \<alpha>)"
  hence val: "valid_rt \<pi> S" and sub: "\<forall>\<alpha>. S \<alpha> \<subseteq> kleene_settled \<pi> \<alpha>" by blast+
  show "kleene_coherent \<pi> S"
    unfolding kleene_coherent_def
  proof (intro conjI allI impI)
    fix \<alpha> show "S \<alpha> \<subseteq> kleene_settled \<pi> \<alpha>" using sub by blast
  next
    fix \<alpha> v i assume s: "(v, i) \<in> S \<alpha>" and k: "kleene \<pi> v i \<alpha> = Confirmed"
    obtain \<sigma> where emb: "rembed \<pi> \<sigma>" using rembed_exists by blast
    have "ooosat \<sigma> v i \<alpha>" using kleene_sound[OF emb, of v i \<alpha>] k by blast
    thus "ooomon_rt S \<pi> v i \<alpha>" by (rule valid_rtD[OF val emb s])
  qed
qed

theorem kleene_coherent_kleene_settled: "kleene_coherent \<pi> (kleene_settled \<pi>)"
  unfolding kleene_coherent_def by (simp add: kleene_adequate)

corollary kleene_settled_valid: "valid_rt \<pi> (kleene_settled \<pi>)"
  using kleene_coherent_kleene_settled unfolding kleene_coherent_iff_valid by blast

corollary kleene_settled_le_top: "kleene_settled \<pi> \<alpha> \<subseteq> top_rt \<pi> \<alpha>"
  by (rule valid_rt_le_top[OF kleene_settled_valid])

text \<open>No family coherent relative to the evaluator reports a pair the evaluator does not confirm,
  so the decided pairs form the greatest such family and report the most.\<close>

theorem kleene_coherent_verdicts:
  assumes kc: "kleene_coherent \<pi> S" and mon: "ooomon_rt S \<pi> v i \<alpha>"
  shows "kleene \<pi> v i \<alpha> = Confirmed"
proof -
  have val: "valid_rt \<pi> S" and sub: "\<And>\<beta>. S \<beta> \<subseteq> kleene_settled \<pi> \<beta>"
    using kc unfolding kleene_coherent_iff_valid by blast+
  have valE: "valid_rt \<pi> (kleene_settled \<pi>)" by (rule kleene_settled_valid)
  obtain \<sigma> where emb: "rembed \<pi> \<sigma>" using rembed_exists by blast
  have "(\<forall>\<sigma>'. rembed \<pi> \<sigma>' \<longrightarrow> ooomon_rt (kleene_settled \<pi>) \<pi> v i \<alpha> \<longrightarrow> ooosat \<sigma>' v i \<alpha>) \<and>
        (\<forall>k \<in> {S, kleene_settled \<pi>}. ooomon_rt k \<pi> v i \<alpha> \<longrightarrow>
           ooomon_rt (kleene_settled \<pi>) \<pi> v i \<alpha>)"
  proof (rule valid_rt_lift[where K = "{S, kleene_settled \<pi>}" and S = "\<lambda>S. S"
                               and U = "kleene_settled \<pi>" and \<rho> = \<sigma>])
    show "\<And>k. k \<in> {S, kleene_settled \<pi>} \<Longrightarrow> valid_rt \<pi> k" using val valE by blast
    show "\<And>k \<beta>. k \<in> {S, kleene_settled \<pi>} \<Longrightarrow> k \<beta> \<subseteq> kleene_settled \<pi> \<beta>" using sub by blast
    show "\<And>\<beta>. kleene_settled \<pi> \<beta> \<subseteq> (\<Union>k\<in>{S, kleene_settled \<pi>}. complete_at \<pi> k \<beta>)"
      using valE unfolding valid_rt_def by blast
    show "rembed \<pi> \<sigma>" by (rule emb)
  qed
  hence "ooomon_rt (kleene_settled \<pi>) \<pi> v i \<alpha>" using mon by blast
  thus ?thesis by (simp add: kleene_adequate)
qed

corollary kleene_coherent_le: "kleene_coherent \<pi> S \<Longrightarrow> S \<alpha> \<subseteq> kleene_settled \<pi> \<alpha>"
  unfolding kleene_coherent_def by blast

text \<open>Every valid family that settles only decided pairs is therefore below the decided pairs in
  its verdicts as well.\<close>

corollary valid_decided_verdicts:
  assumes "valid_rt \<pi> S" and "\<And>\<beta>. S \<beta> \<subseteq> kleene_settled \<pi> \<beta>"
      and "ooomon_rt S \<pi> v i \<alpha>"
  shows "ooomon_rt (kleene_settled \<pi>) \<pi> v i \<alpha>"
proof -
  have "kleene_coherent \<pi> S" unfolding kleene_coherent_iff_valid using assms(1,2) by blast
  hence "kleene \<pi> v i \<alpha> = Confirmed" using assms(3) by (rule kleene_coherent_verdicts)
  thus ?thesis by (simp add: kleene_adequate)
qed

text \<open>The decided pairs therefore give a correct and eager family.  The semantics under them is
  sound in every completion and complete at every pair they settle, it reports every pair the
  evaluator confirms, and no family coherent relative to the evaluator reports more.\<close>

theorem kleene_settled_correct_eager:
  assumes emb: "rembed \<pi> \<sigma>"
  shows "(ooomon_rt (kleene_settled \<pi>) \<pi> v i \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha>) \<and>
         ((v, i) \<in> kleene_settled \<pi> \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha> \<longrightarrow>
            ooomon_rt (kleene_settled \<pi>) \<pi> v i \<alpha>) \<and>
         (kleene \<pi> v i \<alpha> = Confirmed \<longrightarrow> ooomon_rt (kleene_settled \<pi>) \<pi> v i \<alpha>) \<and>
         (\<forall>S. kleene_coherent \<pi> S \<longrightarrow> ooomon_rt S \<pi> v i \<alpha> \<longrightarrow>
            ooomon_rt (kleene_settled \<pi>) \<pi> v i \<alpha>)"
proof -
  have c: "\<forall>\<sigma>. rembed \<pi> \<sigma> \<longrightarrow> (\<forall>\<alpha> v i.
        (ooomon_rt (kleene_settled \<pi>) \<pi> v i \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha>) \<and>
        ((v, i) \<in> kleene_settled \<pi> \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha> \<longrightarrow>
           ooomon_rt (kleene_settled \<pi>) \<pi> v i \<alpha>))"
    using kleene_settled_valid unfolding valid_rt_iff_correct .
  have e: "\<forall>S. kleene_coherent \<pi> S \<longrightarrow> ooomon_rt S \<pi> v i \<alpha> \<longrightarrow>
             ooomon_rt (kleene_settled \<pi>) \<pi> v i \<alpha>"
    using kleene_coherent_verdicts kleene_adequate by blast
  show ?thesis using c emb e kleene_adequate by blast
qed

lemma kleene_coherent_empty: "kleene_coherent \<pi> (\<lambda>_. {})"
  unfolding kleene_coherent_def by simp

corollary rdec_kleene: "rdec \<pi> v i \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> = Confirmed"
  unfolding rdec_def by (erule kleene_coherent_verdicts[OF kleene_coherent_empty])

section \<open>A rulebook below the evaluator\<close>

text \<open>Coherence relative to the evaluator reads the semantics at the settled pair.  A rulebook
  that bounds each formula by its arguments implies it.  The bound of coherence gains two
  summands.  A pair the evaluator refutes may always be settled.  A pair the evaluator confirms
  may be settled through the arguments that carry the confirmation, provided the family settles
  them.\<close>

primrec fold_back ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data settled \<Rightarrow> event_data settled" where
  "fold_back \<pi> S (Pred r ts) = {}"
| "fold_back \<pi> S (ExtendEq \<alpha> x t) = {}"
| "fold_back \<pi> S (FilterEq \<alpha> n t1 t2) = {}"
| "fold_back \<pi> S (Equality t1 t2) = {}"
| "fold_back \<pi> S (tra.Union \<alpha> \<beta>) =
     {(v, i). ((v, i) \<in> S \<alpha> \<and> kleene \<pi> v i \<alpha> = Confirmed) \<or>
              ((v, i) \<in> S \<beta> \<and> kleene \<pi> v i \<beta> = Confirmed)}"
| "fold_back \<pi> S (Join \<alpha> \<beta>) = {}"
| "fold_back \<pi> S (AntiJoin \<alpha> \<beta>) = {}"
| "fold_back \<pi> S (Exists \<alpha>) = {(v, i). \<exists>z. (z # v, i) \<in> S \<alpha> \<and> kleene \<pi> (z # v) i \<alpha> = Confirmed}"
| "fold_back \<pi> S (Next I \<beta>) =
     {(v, i). fbox \<pi> I i (Suc i) \<and> (v, Suc i) \<in> S \<beta> \<and> kleene \<pi> v (Suc i) \<beta> = Confirmed}"
| "fold_back \<pi> S (Prev I \<beta>) =
     {(v, i). \<exists>j. i = Suc j \<and> pbox \<pi> I i j \<and> (v, j) \<in> S \<beta> \<and> kleene \<pi> v j \<beta> = Confirmed}"
| "fold_back \<pi> S (Since \<alpha> I \<beta>) =
     {(v, i). \<exists>j\<le>i. pbox \<pi> I i j \<and> (v, j) \<in> S \<beta> \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
        (\<forall>k \<in> {j<..i}. (v, k) \<in> S \<alpha> \<and> kleene \<pi> v k \<alpha> = Confirmed)}"
| "fold_back \<pi> S (Until \<alpha> I \<beta>) =
     {(v, i). \<exists>j\<ge>i. fbox \<pi> I i j \<and> (v, j) \<in> S \<beta> \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
        (\<forall>k \<in> {i..<j}. (v, k) \<in> S \<alpha> \<and> kleene \<pi> v k \<alpha> = Confirmed)}"
| "fold_back \<pi> S (NegSince \<alpha> I \<beta>) =
     {(v, i). \<exists>j\<le>i. pbox \<pi> I i j \<and> (v, j) \<in> S \<beta> \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
        (\<forall>k \<in> {j<..i}. (v, k) \<in> S \<alpha> \<and> kleene \<pi> v k \<alpha> = Refuted)}"
| "fold_back \<pi> S (NegUntil \<alpha> I \<beta>) =
     {(v, i). \<exists>j\<ge>i. fbox \<pi> I i j \<and> (v, j) \<in> S \<beta> \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
        (\<forall>k \<in> {i..<j}. (v, k) \<in> S \<alpha> \<and> kleene \<pi> v k \<alpha> = Refuted)}"

definition coh_bound3 ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data settled \<Rightarrow> event_data settled" where
  "coh_bound3 \<pi> S \<alpha> = coh_bound \<pi> S \<alpha> \<union> {(v, i). kleene \<pi> v i \<alpha> = Refuted} \<union> fold_back \<pi> S \<alpha>"

definition coherent3 :: "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data settled \<Rightarrow> bool" where
  "coherent3 \<pi> S \<longleftrightarrow> (\<forall>\<alpha>. S \<alpha> \<subseteq> coh_bound3 \<pi> S \<alpha>)"

lemma coherent3D:
  assumes "coherent3 \<pi> S" and "(v, i) \<in> S \<alpha>"
  shows "(v, i) \<in> coh_bound \<pi> S \<alpha> \<or> kleene \<pi> v i \<alpha> = Refuted \<or> (v, i) \<in> fold_back \<pi> S \<alpha>"
  using assms unfolding coherent3_def coh_bound3_def by auto

theorem coherent_rt_coherent3: "coherent_rt \<pi> S \<Longrightarrow> coherent3 \<pi> S"
  unfolding coherent3_def coh_bound3_def coherent_rt_bound by blast

text \<open>Under the rulebook the semantics reports only confirmed pairs, the family settles only
  decided pairs, and the semantics reports every confirmed pair the family settles.  The three
  statements are proved together, because the negated arguments of the semantics need the
  second and the third at the arguments.\<close>

theorem coherent3_kleene:
  assumes c: "coherent3 \<pi> S"
  shows "(ooomon_rt S \<pi> v i \<alpha> \<longrightarrow> kleene \<pi> v i \<alpha> = Confirmed) \<and>
         ((v, i) \<in> S \<alpha> \<longrightarrow> kleene \<pi> v i \<alpha> \<noteq> Open) \<and>
         ((v, i) \<in> S \<alpha> \<longrightarrow> kleene \<pi> v i \<alpha> = Confirmed \<longrightarrow> ooomon_rt S \<pi> v i \<alpha>)"
proof (induction \<alpha> arbitrary: v i)
  case (Pred r ts)
  show ?case
  proof (intro conjI impI)
    assume s: "(v, i) \<in> S (Pred r ts)"
    show "kleene \<pi> v i (Pred r ts) \<noteq> Open" using coherent3D[OF c s] by auto
  qed auto
next
  case (ExtendEq \<alpha> x t)
  have Ma: "ooomon_rt S \<pi> v i \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> = Confirmed" using ExtendEq.IH by blast
  have Da: "(v, i) \<in> S \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> \<noteq> Open" using ExtendEq.IH by blast
  have La: "(v, i) \<in> S \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> = Confirmed \<Longrightarrow> ooomon_rt S \<pi> v i \<alpha>"
    using ExtendEq.IH by blast
  show ?case
  proof (intro conjI impI)
    assume "ooomon_rt S \<pi> v i (ExtendEq \<alpha> x t)"
    thus "kleene \<pi> v i (ExtendEq \<alpha> x t) = Confirmed" using Ma by simp
  next
    assume s: "(v, i) \<in> S (ExtendEq \<alpha> x t)"
    have "(v, i) \<in> S \<alpha> \<or> kleene \<pi> v i (ExtendEq \<alpha> x t) = Refuted"
      using coherent3D[OF c s] by simp
    thus "kleene \<pi> v i (ExtendEq \<alpha> x t) \<noteq> Open" using Da by auto
  next
    assume s: "(v, i) \<in> S (ExtendEq \<alpha> x t)" and k: "kleene \<pi> v i (ExtendEq \<alpha> x t) = Confirmed"
    have "(v, i) \<in> S \<alpha> \<or> kleene \<pi> v i (ExtendEq \<alpha> x t) = Refuted"
      using coherent3D[OF c s] by simp
    thus "ooomon_rt S \<pi> v i (ExtendEq \<alpha> x t)" using k La by (auto split: if_splits)
  qed
next
  case (FilterEq \<alpha> n t1 t2)
  have Ma: "ooomon_rt S \<pi> v i \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> = Confirmed" using FilterEq.IH by blast
  have Da: "(v, i) \<in> S \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> \<noteq> Open" using FilterEq.IH by blast
  have La: "(v, i) \<in> S \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> = Confirmed \<Longrightarrow> ooomon_rt S \<pi> v i \<alpha>"
    using FilterEq.IH by blast
  show ?case
  proof (intro conjI impI)
    assume "ooomon_rt S \<pi> v i (FilterEq \<alpha> n t1 t2)"
    thus "kleene \<pi> v i (FilterEq \<alpha> n t1 t2) = Confirmed" using Ma by simp
  next
    assume s: "(v, i) \<in> S (FilterEq \<alpha> n t1 t2)"
    have "(v, i) \<in> S \<alpha> \<or> kleene \<pi> v i (FilterEq \<alpha> n t1 t2) = Refuted"
      using coherent3D[OF c s] by simp
    thus "kleene \<pi> v i (FilterEq \<alpha> n t1 t2) \<noteq> Open" using Da by auto
  next
    assume s: "(v, i) \<in> S (FilterEq \<alpha> n t1 t2)"
      and k: "kleene \<pi> v i (FilterEq \<alpha> n t1 t2) = Confirmed"
    have "(v, i) \<in> S \<alpha> \<or> kleene \<pi> v i (FilterEq \<alpha> n t1 t2) = Refuted"
      using coherent3D[OF c s] by simp
    thus "ooomon_rt S \<pi> v i (FilterEq \<alpha> n t1 t2)" using k La by (auto split: if_splits)
  qed
next
  case (Equality t1 t2)
  show ?case
  proof (intro conjI impI)
    assume s: "(v, i) \<in> S (Equality t1 t2)"
    show "kleene \<pi> v i (Equality t1 t2) \<noteq> Open" using coherent3D[OF c s] by auto
  qed auto
next
  case (Union \<alpha> \<beta>)
  have Ma: "ooomon_rt S \<pi> v i \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> = Confirmed" using Union.IH(1) by blast
  have Da: "(v, i) \<in> S \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> \<noteq> Open" using Union.IH(1) by blast
  have La: "(v, i) \<in> S \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> = Confirmed \<Longrightarrow> ooomon_rt S \<pi> v i \<alpha>"
    using Union.IH(1) by blast
  have Mb: "ooomon_rt S \<pi> v i \<beta> \<Longrightarrow> kleene \<pi> v i \<beta> = Confirmed" using Union.IH(2) by blast
  have Db: "(v, i) \<in> S \<beta> \<Longrightarrow> kleene \<pi> v i \<beta> \<noteq> Open" using Union.IH(2) by blast
  have Lb: "(v, i) \<in> S \<beta> \<Longrightarrow> kleene \<pi> v i \<beta> = Confirmed \<Longrightarrow> ooomon_rt S \<pi> v i \<beta>"
    using Union.IH(2) by blast
  have m: "kleene \<pi> v i (tra.Union \<alpha> \<beta>) = Confirmed" if "ooomon_rt S \<pi> v i (tra.Union \<alpha> \<beta>)"
    using that Ma Mb by auto
  show ?case
  proof (intro conjI impI)
    assume "ooomon_rt S \<pi> v i (tra.Union \<alpha> \<beta>)"
    thus "kleene \<pi> v i (tra.Union \<alpha> \<beta>) = Confirmed" by (rule m)
  next
    assume s: "(v, i) \<in> S (tra.Union \<alpha> \<beta>)"
    from coherent3D[OF c s] show "kleene \<pi> v i (tra.Union \<alpha> \<beta>) \<noteq> Open"
    proof (elim disjE)
      assume "(v, i) \<in> coh_bound \<pi> S (tra.Union \<alpha> \<beta>)"
      hence "((v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>) \<or> rdec \<pi> v i (tra.Union \<alpha> \<beta>)" by simp
      thus ?thesis
      proof
        assume "(v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>"
        hence da: "kleene \<pi> v i \<alpha> \<noteq> Open" and db: "kleene \<pi> v i \<beta> \<noteq> Open" using Da Db by blast+
        show ?thesis using da db by (auto simp: verdict3_not_Open)
      next
        assume "rdec \<pi> v i (tra.Union \<alpha> \<beta>)"
        hence "ooomon_rt S \<pi> v i (tra.Union \<alpha> \<beta>)" by (rule rdec_ooomon)
        thus ?thesis using m by simp
      qed
    next
      assume "kleene \<pi> v i (tra.Union \<alpha> \<beta>) = Refuted"
      thus ?thesis by simp
    next
      assume "(v, i) \<in> fold_back \<pi> S (tra.Union \<alpha> \<beta>)"
      thus ?thesis by auto
    qed
  next
    assume s: "(v, i) \<in> S (tra.Union \<alpha> \<beta>)" and k: "kleene \<pi> v i (tra.Union \<alpha> \<beta>) = Confirmed"
    have kab: "kleene \<pi> v i \<alpha> = Confirmed \<or> kleene \<pi> v i \<beta> = Confirmed" using k by simp
    from coherent3D[OF c s] show "ooomon_rt S \<pi> v i (tra.Union \<alpha> \<beta>)"
    proof (elim disjE)
      assume "(v, i) \<in> coh_bound \<pi> S (tra.Union \<alpha> \<beta>)"
      hence "((v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>) \<or> rdec \<pi> v i (tra.Union \<alpha> \<beta>)" by simp
      thus ?thesis
      proof
        assume "(v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>"
        thus ?thesis using kab La Lb by auto
      next
        assume "rdec \<pi> v i (tra.Union \<alpha> \<beta>)"
        thus ?thesis by (rule rdec_ooomon)
      qed
    next
      assume "kleene \<pi> v i (tra.Union \<alpha> \<beta>) = Refuted"
      thus ?thesis using k by simp
    next
      assume "(v, i) \<in> fold_back \<pi> S (tra.Union \<alpha> \<beta>)"
      thus ?thesis using La Lb by auto
    qed
  qed
next
  case (Join \<alpha> \<beta>)
  have Ma: "ooomon_rt S \<pi> v i \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> = Confirmed" using Join.IH(1) by blast
  have Da: "(v, i) \<in> S \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> \<noteq> Open" using Join.IH(1) by blast
  have La: "(v, i) \<in> S \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> = Confirmed \<Longrightarrow> ooomon_rt S \<pi> v i \<alpha>"
    using Join.IH(1) by blast
  have Mb: "ooomon_rt S \<pi> v i \<beta> \<Longrightarrow> kleene \<pi> v i \<beta> = Confirmed" using Join.IH(2) by blast
  have Db: "(v, i) \<in> S \<beta> \<Longrightarrow> kleene \<pi> v i \<beta> \<noteq> Open" using Join.IH(2) by blast
  have Lb: "(v, i) \<in> S \<beta> \<Longrightarrow> kleene \<pi> v i \<beta> = Confirmed \<Longrightarrow> ooomon_rt S \<pi> v i \<beta>"
    using Join.IH(2) by blast
  show ?case
  proof (intro conjI impI)
    assume "ooomon_rt S \<pi> v i (Join \<alpha> \<beta>)"
    thus "kleene \<pi> v i (Join \<alpha> \<beta>) = Confirmed" using Ma Mb by simp
  next
    assume s: "(v, i) \<in> S (Join \<alpha> \<beta>)"
    have "((v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>) \<or> kleene \<pi> v i (Join \<alpha> \<beta>) = Refuted"
      using coherent3D[OF c s] by simp
    thus "kleene \<pi> v i (Join \<alpha> \<beta>) \<noteq> Open"
    proof
      assume "(v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>"
      hence da: "kleene \<pi> v i \<alpha> \<noteq> Open" and db: "kleene \<pi> v i \<beta> \<noteq> Open" using Da Db by blast+
      show ?thesis using da db by (auto simp: verdict3_not_Open)
    next
      assume "kleene \<pi> v i (Join \<alpha> \<beta>) = Refuted"
      thus ?thesis by simp
    qed
  next
    assume s: "(v, i) \<in> S (Join \<alpha> \<beta>)" and k: "kleene \<pi> v i (Join \<alpha> \<beta>) = Confirmed"
    have "((v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>) \<or> kleene \<pi> v i (Join \<alpha> \<beta>) = Refuted"
      using coherent3D[OF c s] by simp
    thus "ooomon_rt S \<pi> v i (Join \<alpha> \<beta>)" using k La Lb by auto
  qed
next
  case (AntiJoin \<alpha> \<beta>)
  have Ma: "ooomon_rt S \<pi> v i \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> = Confirmed" using AntiJoin.IH(1) by blast
  have Da: "(v, i) \<in> S \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> \<noteq> Open" using AntiJoin.IH(1) by blast
  have La: "(v, i) \<in> S \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> = Confirmed \<Longrightarrow> ooomon_rt S \<pi> v i \<alpha>"
    using AntiJoin.IH(1) by blast
  have Mb: "ooomon_rt S \<pi> v i \<beta> \<Longrightarrow> kleene \<pi> v i \<beta> = Confirmed" using AntiJoin.IH(2) by blast
  have Db: "(v, i) \<in> S \<beta> \<Longrightarrow> kleene \<pi> v i \<beta> \<noteq> Open" using AntiJoin.IH(2) by blast
  have Lb: "(v, i) \<in> S \<beta> \<Longrightarrow> kleene \<pi> v i \<beta> = Confirmed \<Longrightarrow> ooomon_rt S \<pi> v i \<beta>"
    using AntiJoin.IH(2) by blast
  show ?case
  proof (intro conjI impI)
    assume "ooomon_rt S \<pi> v i (AntiJoin \<alpha> \<beta>)"
    hence ma: "ooomon_rt S \<pi> v i \<alpha>" and nm: "\<not> ooomon_rt S \<pi> v i \<beta>" and sb: "(v, i) \<in> S \<beta>"
      by simp_all
    have "kleene \<pi> v i \<alpha> = Confirmed" by (rule Ma[OF ma])
    moreover have "kleene \<pi> v i \<beta> = Refuted"
    proof (rule verdict3_Refuted)
      show "kleene \<pi> v i \<beta> \<noteq> Open" by (rule Db[OF sb])
      show "kleene \<pi> v i \<beta> \<noteq> Confirmed" using Lb[OF sb] nm by blast
    qed
    ultimately show "kleene \<pi> v i (AntiJoin \<alpha> \<beta>) = Confirmed" by simp
  next
    assume s: "(v, i) \<in> S (AntiJoin \<alpha> \<beta>)"
    from coherent3D[OF c s] show "kleene \<pi> v i (AntiJoin \<alpha> \<beta>) \<noteq> Open"
    proof (elim disjE)
      assume "(v, i) \<in> coh_bound \<pi> S (AntiJoin \<alpha> \<beta>)"
      hence "((v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>) \<or> rdec \<pi> v i \<beta>" by simp
      thus ?thesis
      proof
        assume "(v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>"
        hence da: "kleene \<pi> v i \<alpha> \<noteq> Open" and db: "kleene \<pi> v i \<beta> \<noteq> Open" using Da Db by blast+
        show ?thesis using da db by (auto simp: verdict3_not_Open)
      next
        assume r: "rdec \<pi> v i \<beta>"
        have "kleene \<pi> v i \<beta> = Confirmed" by (rule Mb[OF rdec_ooomon[OF r]])
        thus ?thesis by simp
      qed
    next
      assume "kleene \<pi> v i (AntiJoin \<alpha> \<beta>) = Refuted"
      thus ?thesis by simp
    next
      assume "(v, i) \<in> fold_back \<pi> S (AntiJoin \<alpha> \<beta>)"
      thus ?thesis by simp
    qed
  next
    assume s: "(v, i) \<in> S (AntiJoin \<alpha> \<beta>)" and k: "kleene \<pi> v i (AntiJoin \<alpha> \<beta>) = Confirmed"
    have ka: "kleene \<pi> v i \<alpha> = Confirmed" and kb: "kleene \<pi> v i \<beta> = Refuted" using k by simp_all
    have nb: "\<not> ooomon_rt S \<pi> v i \<beta>"
    proof
      assume "ooomon_rt S \<pi> v i \<beta>"
      hence "kleene \<pi> v i \<beta> = Confirmed" by (rule Mb)
      thus False using kb by simp
    qed
    from coherent3D[OF c s] show "ooomon_rt S \<pi> v i (AntiJoin \<alpha> \<beta>)"
    proof (elim disjE)
      assume "(v, i) \<in> coh_bound \<pi> S (AntiJoin \<alpha> \<beta>)"
      hence "((v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>) \<or> rdec \<pi> v i \<beta>" by simp
      thus ?thesis
      proof
        assume sab: "(v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>"
        have "ooomon_rt S \<pi> v i \<alpha>" using La sab ka by blast
        thus ?thesis using sab nb by simp
      next
        assume r: "rdec \<pi> v i \<beta>"
        have "ooomon_rt S \<pi> v i \<beta>" by (rule rdec_ooomon[OF r])
        thus ?thesis using nb by simp
      qed
    next
      assume "kleene \<pi> v i (AntiJoin \<alpha> \<beta>) = Refuted"
      thus ?thesis using k by simp
    next
      assume "(v, i) \<in> fold_back \<pi> S (AntiJoin \<alpha> \<beta>)"
      thus ?thesis by simp
    qed
  qed
next
  case (Exists \<alpha>)
  have M: "\<And>z. ooomon_rt S \<pi> (z # v) i \<alpha> \<Longrightarrow> kleene \<pi> (z # v) i \<alpha> = Confirmed"
    using Exists.IH by blast
  have D: "\<And>z. (z # v, i) \<in> S \<alpha> \<Longrightarrow> kleene \<pi> (z # v) i \<alpha> \<noteq> Open"
    using Exists.IH by blast
  have L: "\<And>z. (z # v, i) \<in> S \<alpha> \<Longrightarrow> kleene \<pi> (z # v) i \<alpha> = Confirmed \<Longrightarrow>
              ooomon_rt S \<pi> (z # v) i \<alpha>"
    using Exists.IH by blast
  have m: "kleene \<pi> v i (Exists \<alpha>) = Confirmed" if "ooomon_rt S \<pi> v i (Exists \<alpha>)"
    using that M by auto
  show ?case
  proof (intro conjI impI)
    assume "ooomon_rt S \<pi> v i (Exists \<alpha>)"
    thus "kleene \<pi> v i (Exists \<alpha>) = Confirmed" by (rule m)
  next
    assume s: "(v, i) \<in> S (Exists \<alpha>)"
    from coherent3D[OF c s] show "kleene \<pi> v i (Exists \<alpha>) \<noteq> Open"
    proof (elim disjE)
      assume "(v, i) \<in> coh_bound \<pi> S (Exists \<alpha>)"
      hence "(\<forall>z. (z # v, i) \<in> S \<alpha>) \<or> rdec \<pi> v i (Exists \<alpha>)" by simp
      thus ?thesis
      proof
        assume all: "\<forall>z. (z # v, i) \<in> S \<alpha>"
        show ?thesis
        proof (cases "\<exists>z. kleene \<pi> (z # v) i \<alpha> = Confirmed")
          case True thus ?thesis by simp
        next
          case False
          have "\<forall>z. kleene \<pi> (z # v) i \<alpha> = Refuted"
          proof
            fix z
            show "kleene \<pi> (z # v) i \<alpha> = Refuted"
            proof (rule verdict3_Refuted)
              show "kleene \<pi> (z # v) i \<alpha> \<noteq> Open" using D all by blast
              show "kleene \<pi> (z # v) i \<alpha> \<noteq> Confirmed" using False by blast
            qed
          qed
          thus ?thesis by simp
        qed
      next
        assume "rdec \<pi> v i (Exists \<alpha>)"
        hence "ooomon_rt S \<pi> v i (Exists \<alpha>)" by (rule rdec_ooomon)
        thus ?thesis using m by simp
      qed
    next
      assume "kleene \<pi> v i (Exists \<alpha>) = Refuted"
      thus ?thesis by simp
    next
      assume "(v, i) \<in> fold_back \<pi> S (Exists \<alpha>)"
      thus ?thesis by auto
    qed
  next
    assume s: "(v, i) \<in> S (Exists \<alpha>)" and k: "kleene \<pi> v i (Exists \<alpha>) = Confirmed"
    from coherent3D[OF c s] show "ooomon_rt S \<pi> v i (Exists \<alpha>)"
    proof (elim disjE)
      assume "(v, i) \<in> coh_bound \<pi> S (Exists \<alpha>)"
      hence "(\<forall>z. (z # v, i) \<in> S \<alpha>) \<or> rdec \<pi> v i (Exists \<alpha>)" by simp
      thus ?thesis
      proof
        assume all: "\<forall>z. (z # v, i) \<in> S \<alpha>"
        from k obtain z where "kleene \<pi> (z # v) i \<alpha> = Confirmed" by auto
        hence "ooomon_rt S \<pi> (z # v) i \<alpha>" using L all by blast
        thus ?thesis by auto
      next
        assume "rdec \<pi> v i (Exists \<alpha>)"
        thus ?thesis by (rule rdec_ooomon)
      qed
    next
      assume "kleene \<pi> v i (Exists \<alpha>) = Refuted"
      thus ?thesis using k by simp
    next
      assume "(v, i) \<in> fold_back \<pi> S (Exists \<alpha>)"
      then obtain z where "(z # v, i) \<in> S \<alpha>" and "kleene \<pi> (z # v) i \<alpha> = Confirmed" by auto
      hence "ooomon_rt S \<pi> (z # v) i \<alpha>" by (rule L)
      thus ?thesis by auto
    qed
  qed
next
  case (Next I \<beta>)
  have Mb: "\<And>v i. ooomon_rt S \<pi> v i \<beta> \<Longrightarrow> kleene \<pi> v i \<beta> = Confirmed" using Next.IH by blast
  have Db: "\<And>v i. (v, i) \<in> S \<beta> \<Longrightarrow> kleene \<pi> v i \<beta> \<noteq> Open" using Next.IH by blast
  have Lb: "\<And>v i. (v, i) \<in> S \<beta> \<Longrightarrow> kleene \<pi> v i \<beta> = Confirmed \<Longrightarrow> ooomon_rt S \<pi> v i \<beta>"
    using Next.IH by blast
  have m: "kleene \<pi> v i (Next I \<beta>) = Confirmed" if mon: "ooomon_rt S \<pi> v i (Next I \<beta>)"
  proof -
    from mon[unfolded ooomon_rt_Next_box] have fb: "fbox \<pi> I i (Suc i)"
      and mb: "ooomon_rt S \<pi> v (Suc i) \<beta>" by blast+
    have "kleene \<pi> v (Suc i) \<beta> = Confirmed" by (rule Mb[OF mb])
    thus ?thesis unfolding kleene_Next_C using fb by blast
  qed
  show ?case
  proof (intro conjI impI)
    assume "ooomon_rt S \<pi> v i (Next I \<beta>)"
    thus "kleene \<pi> v i (Next I \<beta>) = Confirmed" by (rule m)
  next
    assume s: "(v, i) \<in> S (Next I \<beta>)"
    from coherent3D[OF c s] show "kleene \<pi> v i (Next I \<beta>) \<noteq> Open"
    proof (elim disjE)
      assume "(v, i) \<in> coh_bound \<pi> S (Next I \<beta>)"
      hence "(r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S \<beta>) \<or>
             rdec \<pi> v i (Next I \<beta>)"
        by simp
      thus ?thesis
      proof
        assume fwd: "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S \<beta>"
        obtain a where a: "r\<tau> \<pi> i = Some a" using fwd by auto
        obtain b where b: "r\<tau> \<pi> (Suc i) = Some b" using fwd by auto
        have fb: "fbox \<pi> I i (Suc i) \<longleftrightarrow> mem (b - a) I" by (rule fbox_dated[OF a b])
        have nr: "Suc i \<in> nreach \<pi> I i \<longleftrightarrow> mem (b - a) I" by (rule nreach_dated[OF a b]) simp
        have "kleene \<pi> v (Suc i) \<beta> \<noteq> Open" using Db fwd by blast
        thus ?thesis using fb nr by (auto simp: verdict3_not_Open)
      next
        assume "rdec \<pi> v i (Next I \<beta>)"
        hence "ooomon_rt S \<pi> v i (Next I \<beta>)" by (rule rdec_ooomon)
        thus ?thesis using m by simp
      qed
    next
      assume "kleene \<pi> v i (Next I \<beta>) = Refuted"
      thus ?thesis by simp
    next
      assume "(v, i) \<in> fold_back \<pi> S (Next I \<beta>)"
      hence "kleene \<pi> v i (Next I \<beta>) = Confirmed" unfolding kleene_Next_C by auto
      thus ?thesis by simp
    qed
  next
    assume s: "(v, i) \<in> S (Next I \<beta>)" and k: "kleene \<pi> v i (Next I \<beta>) = Confirmed"
    from k[unfolded kleene_Next_C] have fb: "fbox \<pi> I i (Suc i)"
      and kb: "kleene \<pi> v (Suc i) \<beta> = Confirmed" by blast+
    from coherent3D[OF c s] show "ooomon_rt S \<pi> v i (Next I \<beta>)"
    proof (elim disjE)
      assume "(v, i) \<in> coh_bound \<pi> S (Next I \<beta>)"
      hence "(r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S \<beta>) \<or>
             rdec \<pi> v i (Next I \<beta>)"
        by simp
      thus ?thesis
      proof
        assume fwd: "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S \<beta>"
        have "ooomon_rt S \<pi> v (Suc i) \<beta>" using Lb fwd kb by blast
        thus ?thesis unfolding ooomon_rt_Next_box using fb by blast
      next
        assume "rdec \<pi> v i (Next I \<beta>)"
        thus ?thesis by (rule rdec_ooomon)
      qed
    next
      assume "kleene \<pi> v i (Next I \<beta>) = Refuted"
      thus ?thesis using k by simp
    next
      assume "(v, i) \<in> fold_back \<pi> S (Next I \<beta>)"
      hence "(v, Suc i) \<in> S \<beta>" by simp
      hence "ooomon_rt S \<pi> v (Suc i) \<beta>" using Lb kb by blast
      thus ?thesis unfolding ooomon_rt_Next_box using fb by blast
    qed
  qed
next
  case (Prev I \<beta>)
  have Mb: "\<And>v i. ooomon_rt S \<pi> v i \<beta> \<Longrightarrow> kleene \<pi> v i \<beta> = Confirmed" using Prev.IH by blast
  have Db: "\<And>v i. (v, i) \<in> S \<beta> \<Longrightarrow> kleene \<pi> v i \<beta> \<noteq> Open" using Prev.IH by blast
  have Lb: "\<And>v i. (v, i) \<in> S \<beta> \<Longrightarrow> kleene \<pi> v i \<beta> = Confirmed \<Longrightarrow> ooomon_rt S \<pi> v i \<beta>"
    using Prev.IH by blast
  have m: "kleene \<pi> v i (Prev I \<beta>) = Confirmed" if mon: "ooomon_rt S \<pi> v i (Prev I \<beta>)"
  proof -
    from mon[unfolded ooomon_rt_Prev_box] obtain j where ij: "i = Suc j" and pb: "pbox \<pi> I i j"
      and mb: "ooomon_rt S \<pi> v j \<beta>" by blast
    have "kleene \<pi> v j \<beta> = Confirmed" by (rule Mb[OF mb])
    thus ?thesis unfolding kleene_Prev_C using ij pb by blast
  qed
  show ?case
  proof (intro conjI impI)
    assume "ooomon_rt S \<pi> v i (Prev I \<beta>)"
    thus "kleene \<pi> v i (Prev I \<beta>) = Confirmed" by (rule m)
  next
    assume s: "(v, i) \<in> S (Prev I \<beta>)"
    from coherent3D[OF c s] show "kleene \<pi> v i (Prev I \<beta>) \<noteq> Open"
    proof (elim disjE)
      assume "(v, i) \<in> coh_bound \<pi> S (Prev I \<beta>)"
      hence "(r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta>)) \<or>
             rdec \<pi> v i (Prev I \<beta>)"
        by simp
      thus ?thesis
      proof
        assume fwd: "r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta>)"
        show ?thesis
        proof (cases i)
          case 0 thus ?thesis by simp
        next
          case (Suc j)
          obtain a where a: "r\<tau> \<pi> i = Some a" using fwd by auto
          obtain b where b: "r\<tau> \<pi> j = Some b" using fwd Suc by auto
          have pb: "pbox \<pi> I i j \<longleftrightarrow> mem (a - b) I" by (rule pbox_dated[OF a b])
          have nr: "j \<in> nreach_past \<pi> I i \<longleftrightarrow> mem (a - b) I"
            by (rule nreach_past_dated[OF a b]) (simp add: Suc)
          have "kleene \<pi> v j \<beta> \<noteq> Open" using Db fwd Suc by blast
          thus ?thesis using pb nr Suc by (auto simp: verdict3_not_Open)
        qed
      next
        assume "rdec \<pi> v i (Prev I \<beta>)"
        hence "ooomon_rt S \<pi> v i (Prev I \<beta>)" by (rule rdec_ooomon)
        thus ?thesis using m by simp
      qed
    next
      assume "kleene \<pi> v i (Prev I \<beta>) = Refuted"
      thus ?thesis by simp
    next
      assume "(v, i) \<in> fold_back \<pi> S (Prev I \<beta>)"
      hence "kleene \<pi> v i (Prev I \<beta>) = Confirmed" unfolding kleene_Prev_C by auto
      thus ?thesis by simp
    qed
  next
    assume s: "(v, i) \<in> S (Prev I \<beta>)" and k: "kleene \<pi> v i (Prev I \<beta>) = Confirmed"
    from k[unfolded kleene_Prev_C] obtain j where ij: "i = Suc j" and pb: "pbox \<pi> I i j"
      and kb: "kleene \<pi> v j \<beta> = Confirmed" by blast
    from coherent3D[OF c s] show "ooomon_rt S \<pi> v i (Prev I \<beta>)"
    proof (elim disjE)
      assume "(v, i) \<in> coh_bound \<pi> S (Prev I \<beta>)"
      hence "(r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta>)) \<or>
             rdec \<pi> v i (Prev I \<beta>)"
        by simp
      thus ?thesis
      proof
        assume fwd: "r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta>)"
        have "ooomon_rt S \<pi> v j \<beta>" using Lb fwd ij kb by blast
        thus ?thesis unfolding ooomon_rt_Prev_box using ij pb by blast
      next
        assume "rdec \<pi> v i (Prev I \<beta>)"
        thus ?thesis by (rule rdec_ooomon)
      qed
    next
      assume "kleene \<pi> v i (Prev I \<beta>) = Refuted"
      thus ?thesis using k by simp
    next
      assume "(v, i) \<in> fold_back \<pi> S (Prev I \<beta>)"
      then obtain j' where "i = Suc j'" "pbox \<pi> I i j'" "(v, j') \<in> S \<beta>"
        "kleene \<pi> v j' \<beta> = Confirmed"
        by auto
      thus ?thesis unfolding ooomon_rt_Prev_box using Lb by blast
    qed
  qed
next
  case (Since \<alpha> I \<beta>)
  have Ma: "\<And>v i. ooomon_rt S \<pi> v i \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> = Confirmed" using Since.IH(1) by blast
  have Da: "\<And>v i. (v, i) \<in> S \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> \<noteq> Open" using Since.IH(1) by blast
  have La: "\<And>v i. (v, i) \<in> S \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> = Confirmed \<Longrightarrow> ooomon_rt S \<pi> v i \<alpha>"
    using Since.IH(1) by blast
  have Mb: "\<And>v i. ooomon_rt S \<pi> v i \<beta> \<Longrightarrow> kleene \<pi> v i \<beta> = Confirmed" using Since.IH(2) by blast
  have Db: "\<And>v i. (v, i) \<in> S \<beta> \<Longrightarrow> kleene \<pi> v i \<beta> \<noteq> Open" using Since.IH(2) by blast
  have Lb: "\<And>v i. (v, i) \<in> S \<beta> \<Longrightarrow> kleene \<pi> v i \<beta> = Confirmed \<Longrightarrow> ooomon_rt S \<pi> v i \<beta>"
    using Since.IH(2) by blast
  have m: "kleene \<pi> v i (Since \<alpha> I \<beta>) = Confirmed" if mon: "ooomon_rt S \<pi> v i (Since \<alpha> I \<beta>)"
  proof -
    from mon[unfolded ooomon_rt_Since_box] obtain j where ji: "j \<le> i" and pb: "pbox \<pi> I i j"
      and mb: "ooomon_rt S \<pi> v j \<beta>" and ma: "\<forall>k \<in> {j<..i}. ooomon_rt S \<pi> v k \<alpha>" by blast
    have "kleene \<pi> v j \<beta> = Confirmed" by (rule Mb[OF mb])
    moreover have "\<forall>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Confirmed" using ma Ma by blast
    ultimately show ?thesis unfolding kleene_Since_C using ji pb by blast
  qed
  show ?case
  proof (intro conjI impI)
    assume "ooomon_rt S \<pi> v i (Since \<alpha> I \<beta>)"
    thus "kleene \<pi> v i (Since \<alpha> I \<beta>) = Confirmed" by (rule m)
  next
    assume s: "(v, i) \<in> S (Since \<alpha> I \<beta>)"
    from coherent3D[OF c s] show "kleene \<pi> v i (Since \<alpha> I \<beta>) \<noteq> Open"
    proof (elim disjE)
      assume "(v, i) \<in> coh_bound \<pi> S (Since \<alpha> I \<beta>)"
      hence "(r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                (\<forall>k \<in> {j<..i}. (v, k) \<in> S \<alpha>))) \<or> rdec \<pi> v i (Since \<alpha> I \<beta>)"
        by simp
      thus ?thesis
      proof
        assume fwd: "r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and>
                       (v, j) \<in> S \<beta> \<and> (\<forall>k \<in> {j<..i}. (v, k) \<in> S \<alpha>))"
        obtain a where a: "r\<tau> \<pi> i = Some a" using fwd by auto
        show ?thesis
        proof (cases "\<exists>j\<le>i. pbox \<pi> I i j \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
                        (\<forall>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Confirmed)")
          case True thus ?thesis unfolding kleene_Since_decided by blast
        next
          case nc: False
          have "\<forall>j \<in> nreach_past \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
                  (\<exists>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Refuted)"
          proof
            fix j assume jr: "j \<in> nreach_past \<pi> I i"
            have ji: "j \<le> i" using jr by (simp add: nreach_past_def)
            obtain b where b: "r\<tau> \<pi> j = Some b" using fwd jr by auto
            have pb: "pbox \<pi> I i j"
              using jr unfolding nreach_past_dated[OF a b ji] pbox_dated[OF a b] .
            have sb: "(v, j) \<in> S \<beta>" and sa: "\<forall>k \<in> {j<..i}. (v, k) \<in> S \<alpha>" using fwd jr by auto
            show "kleene \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Refuted)"
            proof (rule ccontr)
              assume "\<not> (kleene \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Refuted))"
              hence nb: "kleene \<pi> v j \<beta> \<noteq> Refuted"
                and na: "\<forall>k \<in> {j<..i}. kleene \<pi> v k \<alpha> \<noteq> Refuted" by auto
              have "kleene \<pi> v j \<beta> = Confirmed" by (rule verdict3_Confirmed[OF Db[OF sb] nb])
              moreover have "\<forall>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Confirmed"
              proof
                fix k assume kk: "k \<in> {j<..i}"
                have "kleene \<pi> v k \<alpha> \<noteq> Open" using Da sa kk by blast
                moreover have "kleene \<pi> v k \<alpha> \<noteq> Refuted" using na kk by blast
                ultimately show "kleene \<pi> v k \<alpha> = Confirmed" by (rule verdict3_Confirmed)
              qed
              ultimately show False using nc ji pb by blast
            qed
          qed
          thus ?thesis unfolding kleene_Since_decided by blast
        qed
      next
        assume "rdec \<pi> v i (Since \<alpha> I \<beta>)"
        hence "ooomon_rt S \<pi> v i (Since \<alpha> I \<beta>)" by (rule rdec_ooomon)
        thus ?thesis using m by simp
      qed
    next
      assume "kleene \<pi> v i (Since \<alpha> I \<beta>) = Refuted"
      thus ?thesis by simp
    next
      assume "(v, i) \<in> fold_back \<pi> S (Since \<alpha> I \<beta>)"
      thus ?thesis unfolding kleene_Since_decided by auto
    qed
  next
    assume s: "(v, i) \<in> S (Since \<alpha> I \<beta>)" and k: "kleene \<pi> v i (Since \<alpha> I \<beta>) = Confirmed"
    from k[unfolded kleene_Since_C] obtain j where ji: "j \<le> i" and pb: "pbox \<pi> I i j"
      and kb: "kleene \<pi> v j \<beta> = Confirmed" and ka: "\<forall>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Confirmed"
      by blast
    from coherent3D[OF c s] show "ooomon_rt S \<pi> v i (Since \<alpha> I \<beta>)"
    proof (elim disjE)
      assume "(v, i) \<in> coh_bound \<pi> S (Since \<alpha> I \<beta>)"
      hence "(r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                (\<forall>k \<in> {j<..i}. (v, k) \<in> S \<alpha>))) \<or> rdec \<pi> v i (Since \<alpha> I \<beta>)"
        by simp
      thus ?thesis
      proof
        assume fwd: "r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and>
                       (v, j) \<in> S \<beta> \<and> (\<forall>k \<in> {j<..i}. (v, k) \<in> S \<alpha>))"
        have jr: "j \<in> nreach_past \<pi> I i" by (rule pbox_nreach_past[OF pb ji])
        have "ooomon_rt S \<pi> v j \<beta>" using Lb fwd jr kb by blast
        moreover have "\<forall>k \<in> {j<..i}. ooomon_rt S \<pi> v k \<alpha>" using La fwd jr ka by blast
        ultimately show ?thesis unfolding ooomon_rt_Since_box using ji pb by blast
      next
        assume "rdec \<pi> v i (Since \<alpha> I \<beta>)"
        thus ?thesis by (rule rdec_ooomon)
      qed
    next
      assume "kleene \<pi> v i (Since \<alpha> I \<beta>) = Refuted"
      thus ?thesis using k by (simp only: verdict3.distinct)
    next
      assume "(v, i) \<in> fold_back \<pi> S (Since \<alpha> I \<beta>)"
      then obtain j' where "j' \<le> i" "pbox \<pi> I i j'" "(v, j') \<in> S \<beta>"
        "kleene \<pi> v j' \<beta> = Confirmed"
        "\<forall>k \<in> {j'<..i}. (v, k) \<in> S \<alpha> \<and> kleene \<pi> v k \<alpha> = Confirmed"
        by auto
      thus ?thesis unfolding ooomon_rt_Since_box using La Lb by blast
    qed
  qed
next
  case (Until \<alpha> I \<beta>)
  have Ma: "\<And>v i. ooomon_rt S \<pi> v i \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> = Confirmed" using Until.IH(1) by blast
  have Da: "\<And>v i. (v, i) \<in> S \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> \<noteq> Open" using Until.IH(1) by blast
  have La: "\<And>v i. (v, i) \<in> S \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> = Confirmed \<Longrightarrow> ooomon_rt S \<pi> v i \<alpha>"
    using Until.IH(1) by blast
  have Mb: "\<And>v i. ooomon_rt S \<pi> v i \<beta> \<Longrightarrow> kleene \<pi> v i \<beta> = Confirmed" using Until.IH(2) by blast
  have Db: "\<And>v i. (v, i) \<in> S \<beta> \<Longrightarrow> kleene \<pi> v i \<beta> \<noteq> Open" using Until.IH(2) by blast
  have Lb: "\<And>v i. (v, i) \<in> S \<beta> \<Longrightarrow> kleene \<pi> v i \<beta> = Confirmed \<Longrightarrow> ooomon_rt S \<pi> v i \<beta>"
    using Until.IH(2) by blast
  have m: "kleene \<pi> v i (Until \<alpha> I \<beta>) = Confirmed" if mon: "ooomon_rt S \<pi> v i (Until \<alpha> I \<beta>)"
  proof -
    from mon[unfolded ooomon_rt_Until_box] obtain j where ij: "i \<le> j" and fb: "fbox \<pi> I i j"
      and mb: "ooomon_rt S \<pi> v j \<beta>" and ma: "\<forall>k \<in> {i..<j}. ooomon_rt S \<pi> v k \<alpha>" by blast
    have "kleene \<pi> v j \<beta> = Confirmed" by (rule Mb[OF mb])
    moreover have "\<forall>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Confirmed" using ma Ma by blast
    ultimately show ?thesis unfolding kleene_Until_C using ij fb by blast
  qed
  show ?case
  proof (intro conjI impI)
    assume "ooomon_rt S \<pi> v i (Until \<alpha> I \<beta>)"
    thus "kleene \<pi> v i (Until \<alpha> I \<beta>) = Confirmed" by (rule m)
  next
    assume s: "(v, i) \<in> S (Until \<alpha> I \<beta>)"
    from coherent3D[OF c s] show "kleene \<pi> v i (Until \<alpha> I \<beta>) \<noteq> Open"
    proof (elim disjE)
      assume "(v, i) \<in> coh_bound \<pi> S (Until \<alpha> I \<beta>)"
      hence "(r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                (\<forall>k \<in> {i..<j}. (v, k) \<in> S \<alpha>))) \<or> rdec \<pi> v i (Until \<alpha> I \<beta>)"
        by simp
      thus ?thesis
      proof
        assume fwd: "r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and>
                       (v, j) \<in> S \<beta> \<and> (\<forall>k \<in> {i..<j}. (v, k) \<in> S \<alpha>))"
        obtain a where a: "r\<tau> \<pi> i = Some a" using fwd by auto
        show ?thesis
        proof (cases "\<exists>j\<ge>i. fbox \<pi> I i j \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
                        (\<forall>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Confirmed)")
          case True thus ?thesis unfolding kleene_Until_decided by blast
        next
          case nc: False
          have "\<forall>j \<in> nreach \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
                  (\<exists>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Refuted)"
          proof
            fix j assume jr: "j \<in> nreach \<pi> I i"
            have ij: "i \<le> j" using jr by (simp add: nreach_def)
            obtain b where b: "r\<tau> \<pi> j = Some b" using fwd jr by auto
            have fb: "fbox \<pi> I i j"
              using jr unfolding nreach_dated[OF a b ij] fbox_dated[OF a b] .
            have sb: "(v, j) \<in> S \<beta>" and sa: "\<forall>k \<in> {i..<j}. (v, k) \<in> S \<alpha>" using fwd jr by auto
            show "kleene \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Refuted)"
            proof (rule ccontr)
              assume "\<not> (kleene \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Refuted))"
              hence nb: "kleene \<pi> v j \<beta> \<noteq> Refuted"
                and na: "\<forall>k \<in> {i..<j}. kleene \<pi> v k \<alpha> \<noteq> Refuted" by auto
              have "kleene \<pi> v j \<beta> = Confirmed" by (rule verdict3_Confirmed[OF Db[OF sb] nb])
              moreover have "\<forall>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Confirmed"
              proof
                fix k assume kk: "k \<in> {i..<j}"
                have "kleene \<pi> v k \<alpha> \<noteq> Open" using Da sa kk by blast
                moreover have "kleene \<pi> v k \<alpha> \<noteq> Refuted" using na kk by blast
                ultimately show "kleene \<pi> v k \<alpha> = Confirmed" by (rule verdict3_Confirmed)
              qed
              ultimately show False using nc ij fb by blast
            qed
          qed
          thus ?thesis unfolding kleene_Until_decided by blast
        qed
      next
        assume "rdec \<pi> v i (Until \<alpha> I \<beta>)"
        hence "ooomon_rt S \<pi> v i (Until \<alpha> I \<beta>)" by (rule rdec_ooomon)
        thus ?thesis using m by simp
      qed
    next
      assume "kleene \<pi> v i (Until \<alpha> I \<beta>) = Refuted"
      thus ?thesis by simp
    next
      assume "(v, i) \<in> fold_back \<pi> S (Until \<alpha> I \<beta>)"
      thus ?thesis unfolding kleene_Until_decided by auto
    qed
  next
    assume s: "(v, i) \<in> S (Until \<alpha> I \<beta>)" and k: "kleene \<pi> v i (Until \<alpha> I \<beta>) = Confirmed"
    from k[unfolded kleene_Until_C] obtain j where ij: "i \<le> j" and fb: "fbox \<pi> I i j"
      and kb: "kleene \<pi> v j \<beta> = Confirmed" and ka: "\<forall>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Confirmed"
      by blast
    from coherent3D[OF c s] show "ooomon_rt S \<pi> v i (Until \<alpha> I \<beta>)"
    proof (elim disjE)
      assume "(v, i) \<in> coh_bound \<pi> S (Until \<alpha> I \<beta>)"
      hence "(r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                (\<forall>k \<in> {i..<j}. (v, k) \<in> S \<alpha>))) \<or> rdec \<pi> v i (Until \<alpha> I \<beta>)"
        by simp
      thus ?thesis
      proof
        assume fwd: "r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and>
                       (v, j) \<in> S \<beta> \<and> (\<forall>k \<in> {i..<j}. (v, k) \<in> S \<alpha>))"
        have jr: "j \<in> nreach \<pi> I i" by (rule fbox_nreach[OF fb ij])
        have "ooomon_rt S \<pi> v j \<beta>" using Lb fwd jr kb by blast
        moreover have "\<forall>k \<in> {i..<j}. ooomon_rt S \<pi> v k \<alpha>" using La fwd jr ka by blast
        ultimately show ?thesis unfolding ooomon_rt_Until_box using ij fb by blast
      next
        assume "rdec \<pi> v i (Until \<alpha> I \<beta>)"
        thus ?thesis by (rule rdec_ooomon)
      qed
    next
      assume "kleene \<pi> v i (Until \<alpha> I \<beta>) = Refuted"
      thus ?thesis using k by (simp only: verdict3.distinct)
    next
      assume "(v, i) \<in> fold_back \<pi> S (Until \<alpha> I \<beta>)"
      then obtain j' where "i \<le> j'" "fbox \<pi> I i j'" "(v, j') \<in> S \<beta>"
        "kleene \<pi> v j' \<beta> = Confirmed"
        "\<forall>k \<in> {i..<j'}. (v, k) \<in> S \<alpha> \<and> kleene \<pi> v k \<alpha> = Confirmed"
        by auto
      thus ?thesis unfolding ooomon_rt_Until_box using La Lb by blast
    qed
  qed
next
  case (NegSince \<alpha> I \<beta>)
  have Ma: "\<And>v i. ooomon_rt S \<pi> v i \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> = Confirmed"
    using NegSince.IH(1) by blast
  have Da: "\<And>v i. (v, i) \<in> S \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> \<noteq> Open" using NegSince.IH(1) by blast
  have La: "\<And>v i. (v, i) \<in> S \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> = Confirmed \<Longrightarrow> ooomon_rt S \<pi> v i \<alpha>"
    using NegSince.IH(1) by blast
  have Mb: "\<And>v i. ooomon_rt S \<pi> v i \<beta> \<Longrightarrow> kleene \<pi> v i \<beta> = Confirmed"
    using NegSince.IH(2) by blast
  have Db: "\<And>v i. (v, i) \<in> S \<beta> \<Longrightarrow> kleene \<pi> v i \<beta> \<noteq> Open" using NegSince.IH(2) by blast
  have Lb: "\<And>v i. (v, i) \<in> S \<beta> \<Longrightarrow> kleene \<pi> v i \<beta> = Confirmed \<Longrightarrow> ooomon_rt S \<pi> v i \<beta>"
    using NegSince.IH(2) by blast
  have ra: "kleene \<pi> v k \<alpha> = Refuted" if sa: "(v, k) \<in> S \<alpha>" and nm: "\<not> ooomon_rt S \<pi> v k \<alpha>"
    for k
  proof (rule verdict3_Refuted)
    show "kleene \<pi> v k \<alpha> \<noteq> Open" by (rule Da[OF sa])
    show "kleene \<pi> v k \<alpha> \<noteq> Confirmed" using La[OF sa] nm by blast
  qed
  have na: "\<not> ooomon_rt S \<pi> v k \<alpha>" if "kleene \<pi> v k \<alpha> = Refuted" for k
  proof
    assume "ooomon_rt S \<pi> v k \<alpha>"
    hence "kleene \<pi> v k \<alpha> = Confirmed" by (rule Ma)
    thus False using that by simp
  qed
  have m: "kleene \<pi> v i (NegSince \<alpha> I \<beta>) = Confirmed"
    if mon: "ooomon_rt S \<pi> v i (NegSince \<alpha> I \<beta>)"
  proof -
    from mon[unfolded ooomon_rt_NegSince_box] obtain j where ji: "j \<le> i" and pb: "pbox \<pi> I i j"
      and mb: "ooomon_rt S \<pi> v j \<beta>"
      and ma: "\<forall>k \<in> {j<..i}. (v, k) \<in> S \<alpha> \<and> \<not> ooomon_rt S \<pi> v k \<alpha>" by blast
    have "kleene \<pi> v j \<beta> = Confirmed" by (rule Mb[OF mb])
    moreover have "\<forall>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Refuted" using ma ra by blast
    ultimately show ?thesis unfolding kleene_NegSince_C using ji pb by blast
  qed
  show ?case
  proof (intro conjI impI)
    assume "ooomon_rt S \<pi> v i (NegSince \<alpha> I \<beta>)"
    thus "kleene \<pi> v i (NegSince \<alpha> I \<beta>) = Confirmed" by (rule m)
  next
    assume s: "(v, i) \<in> S (NegSince \<alpha> I \<beta>)"
    from coherent3D[OF c s] show "kleene \<pi> v i (NegSince \<alpha> I \<beta>) \<noteq> Open"
    proof (elim disjE)
      assume "(v, i) \<in> coh_bound \<pi> S (NegSince \<alpha> I \<beta>)"
      hence "(r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                (\<forall>k \<in> {j<..i}. (v, k) \<in> S \<alpha>))) \<or> killed_past \<pi> v i \<alpha> I \<or>
             rdec \<pi> v i (NegSince \<alpha> I \<beta>)"
        by simp
      thus ?thesis
      proof (elim disjE)
        assume fwd: "r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and>
                       (v, j) \<in> S \<beta> \<and> (\<forall>k \<in> {j<..i}. (v, k) \<in> S \<alpha>))"
        obtain a where a: "r\<tau> \<pi> i = Some a" using fwd by auto
        show ?thesis
        proof (cases "\<exists>j\<le>i. pbox \<pi> I i j \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
                        (\<forall>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Refuted)")
          case True thus ?thesis unfolding kleene_NegSince_decided by blast
        next
          case nc: False
          have "\<forall>j \<in> nreach_past \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
                  (\<exists>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Confirmed)"
          proof
            fix j assume jr: "j \<in> nreach_past \<pi> I i"
            have ji: "j \<le> i" using jr by (simp add: nreach_past_def)
            obtain b where b: "r\<tau> \<pi> j = Some b" using fwd jr by auto
            have pb: "pbox \<pi> I i j"
              using jr unfolding nreach_past_dated[OF a b ji] pbox_dated[OF a b] .
            have sb: "(v, j) \<in> S \<beta>" and sa: "\<forall>k \<in> {j<..i}. (v, k) \<in> S \<alpha>" using fwd jr by auto
            show "kleene \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Confirmed)"
            proof (rule ccontr)
              assume "\<not> (kleene \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Confirmed))"
              hence nb: "kleene \<pi> v j \<beta> \<noteq> Refuted"
                and nc': "\<forall>k \<in> {j<..i}. kleene \<pi> v k \<alpha> \<noteq> Confirmed" by auto
              have "kleene \<pi> v j \<beta> = Confirmed" by (rule verdict3_Confirmed[OF Db[OF sb] nb])
              moreover have "\<forall>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Refuted"
              proof
                fix k assume kk: "k \<in> {j<..i}"
                have "kleene \<pi> v k \<alpha> \<noteq> Open" using Da sa kk by blast
                moreover have "kleene \<pi> v k \<alpha> \<noteq> Confirmed" using nc' kk by blast
                ultimately show "kleene \<pi> v k \<alpha> = Refuted" by (rule verdict3_Refuted)
              qed
              ultimately show False using nc ji pb by blast
            qed
          qed
          thus ?thesis unfolding kleene_NegSince_decided by blast
        qed
      next
        assume kp: "killed_past \<pi> v i \<alpha> I"
        have "\<forall>j \<in> nreach_past \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
                (\<exists>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Confirmed)"
        proof
          fix j assume jr: "j \<in> nreach_past \<pi> I i"
          obtain k where kk: "k \<in> {j<..i}" and rk: "rdec \<pi> v k \<alpha>"
            using kp jr unfolding killed_past_def by blast
          have "kleene \<pi> v k \<alpha> = Confirmed" by (rule Ma[OF rdec_ooomon[OF rk]])
          thus "kleene \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Confirmed)"
            using kk by blast
        qed
        thus ?thesis unfolding kleene_NegSince_decided by blast
      next
        assume "rdec \<pi> v i (NegSince \<alpha> I \<beta>)"
        hence "ooomon_rt S \<pi> v i (NegSince \<alpha> I \<beta>)" by (rule rdec_ooomon)
        thus ?thesis using m by simp
      qed
    next
      assume "kleene \<pi> v i (NegSince \<alpha> I \<beta>) = Refuted"
      thus ?thesis by simp
    next
      assume "(v, i) \<in> fold_back \<pi> S (NegSince \<alpha> I \<beta>)"
      thus ?thesis unfolding kleene_NegSince_decided by auto
    qed
  next
    assume s: "(v, i) \<in> S (NegSince \<alpha> I \<beta>)"
      and k: "kleene \<pi> v i (NegSince \<alpha> I \<beta>) = Confirmed"
    from k[unfolded kleene_NegSince_C] obtain j where ji: "j \<le> i" and pb: "pbox \<pi> I i j"
      and kb: "kleene \<pi> v j \<beta> = Confirmed" and ka: "\<forall>k \<in> {j<..i}. kleene \<pi> v k \<alpha> = Refuted"
      by blast
    have jr: "j \<in> nreach_past \<pi> I i" by (rule pbox_nreach_past[OF pb ji])
    from coherent3D[OF c s] show "ooomon_rt S \<pi> v i (NegSince \<alpha> I \<beta>)"
    proof (elim disjE)
      assume "(v, i) \<in> coh_bound \<pi> S (NegSince \<alpha> I \<beta>)"
      hence "(r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                (\<forall>k \<in> {j<..i}. (v, k) \<in> S \<alpha>))) \<or> killed_past \<pi> v i \<alpha> I \<or>
             rdec \<pi> v i (NegSince \<alpha> I \<beta>)"
        by simp
      thus ?thesis
      proof (elim disjE)
        assume fwd: "r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and>
                       (v, j) \<in> S \<beta> \<and> (\<forall>k \<in> {j<..i}. (v, k) \<in> S \<alpha>))"
        have "ooomon_rt S \<pi> v j \<beta>" using Lb fwd jr kb by blast
        moreover have "\<forall>k \<in> {j<..i}. (v, k) \<in> S \<alpha> \<and> \<not> ooomon_rt S \<pi> v k \<alpha>"
          using fwd jr ka na by blast
        ultimately show ?thesis unfolding ooomon_rt_NegSince_box using ji pb by blast
      next
        assume kp: "killed_past \<pi> v i \<alpha> I"
        then obtain k where kk: "k \<in> {j<..i}" and rk: "rdec \<pi> v k \<alpha>"
          using jr unfolding killed_past_def by blast
        have "kleene \<pi> v k \<alpha> = Confirmed" by (rule Ma[OF rdec_ooomon[OF rk]])
        moreover have "kleene \<pi> v k \<alpha> = Refuted" using ka kk by blast
        ultimately show ?thesis by simp
      next
        assume "rdec \<pi> v i (NegSince \<alpha> I \<beta>)"
        thus ?thesis by (rule rdec_ooomon)
      qed
    next
      assume "kleene \<pi> v i (NegSince \<alpha> I \<beta>) = Refuted"
      thus ?thesis using k by (simp only: verdict3.distinct)
    next
      assume "(v, i) \<in> fold_back \<pi> S (NegSince \<alpha> I \<beta>)"
      then obtain j' where "j' \<le> i" "pbox \<pi> I i j'" "(v, j') \<in> S \<beta>"
        "kleene \<pi> v j' \<beta> = Confirmed"
        "\<forall>k \<in> {j'<..i}. (v, k) \<in> S \<alpha> \<and> kleene \<pi> v k \<alpha> = Refuted"
        by auto
      thus ?thesis unfolding ooomon_rt_NegSince_box using Lb na by blast
    qed
  qed
next
  case (NegUntil \<alpha> I \<beta>)
  have Ma: "\<And>v i. ooomon_rt S \<pi> v i \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> = Confirmed"
    using NegUntil.IH(1) by blast
  have Da: "\<And>v i. (v, i) \<in> S \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> \<noteq> Open" using NegUntil.IH(1) by blast
  have La: "\<And>v i. (v, i) \<in> S \<alpha> \<Longrightarrow> kleene \<pi> v i \<alpha> = Confirmed \<Longrightarrow> ooomon_rt S \<pi> v i \<alpha>"
    using NegUntil.IH(1) by blast
  have Mb: "\<And>v i. ooomon_rt S \<pi> v i \<beta> \<Longrightarrow> kleene \<pi> v i \<beta> = Confirmed"
    using NegUntil.IH(2) by blast
  have Db: "\<And>v i. (v, i) \<in> S \<beta> \<Longrightarrow> kleene \<pi> v i \<beta> \<noteq> Open" using NegUntil.IH(2) by blast
  have Lb: "\<And>v i. (v, i) \<in> S \<beta> \<Longrightarrow> kleene \<pi> v i \<beta> = Confirmed \<Longrightarrow> ooomon_rt S \<pi> v i \<beta>"
    using NegUntil.IH(2) by blast
  have ra: "kleene \<pi> v k \<alpha> = Refuted" if sa: "(v, k) \<in> S \<alpha>" and nm: "\<not> ooomon_rt S \<pi> v k \<alpha>"
    for k
  proof (rule verdict3_Refuted)
    show "kleene \<pi> v k \<alpha> \<noteq> Open" by (rule Da[OF sa])
    show "kleene \<pi> v k \<alpha> \<noteq> Confirmed" using La[OF sa] nm by blast
  qed
  have na: "\<not> ooomon_rt S \<pi> v k \<alpha>" if "kleene \<pi> v k \<alpha> = Refuted" for k
  proof
    assume "ooomon_rt S \<pi> v k \<alpha>"
    hence "kleene \<pi> v k \<alpha> = Confirmed" by (rule Ma)
    thus False using that by simp
  qed
  have m: "kleene \<pi> v i (NegUntil \<alpha> I \<beta>) = Confirmed"
    if mon: "ooomon_rt S \<pi> v i (NegUntil \<alpha> I \<beta>)"
  proof -
    from mon[unfolded ooomon_rt_NegUntil_box] obtain j where ij: "i \<le> j" and fb: "fbox \<pi> I i j"
      and mb: "ooomon_rt S \<pi> v j \<beta>"
      and ma: "\<forall>k \<in> {i..<j}. (v, k) \<in> S \<alpha> \<and> \<not> ooomon_rt S \<pi> v k \<alpha>" by blast
    have "kleene \<pi> v j \<beta> = Confirmed" by (rule Mb[OF mb])
    moreover have "\<forall>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Refuted" using ma ra by blast
    ultimately show ?thesis unfolding kleene_NegUntil_C using ij fb by blast
  qed
  show ?case
  proof (intro conjI impI)
    assume "ooomon_rt S \<pi> v i (NegUntil \<alpha> I \<beta>)"
    thus "kleene \<pi> v i (NegUntil \<alpha> I \<beta>) = Confirmed" by (rule m)
  next
    assume s: "(v, i) \<in> S (NegUntil \<alpha> I \<beta>)"
    from coherent3D[OF c s] show "kleene \<pi> v i (NegUntil \<alpha> I \<beta>) \<noteq> Open"
    proof (elim disjE)
      assume "(v, i) \<in> coh_bound \<pi> S (NegUntil \<alpha> I \<beta>)"
      hence "(r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                (\<forall>k \<in> {i..<j}. (v, k) \<in> S \<alpha>))) \<or> killed_fut \<pi> v i \<alpha> I \<or>
             rdec \<pi> v i (NegUntil \<alpha> I \<beta>)"
        by simp
      thus ?thesis
      proof (elim disjE)
        assume fwd: "r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and>
                       (v, j) \<in> S \<beta> \<and> (\<forall>k \<in> {i..<j}. (v, k) \<in> S \<alpha>))"
        obtain a where a: "r\<tau> \<pi> i = Some a" using fwd by auto
        show ?thesis
        proof (cases "\<exists>j\<ge>i. fbox \<pi> I i j \<and> kleene \<pi> v j \<beta> = Confirmed \<and>
                        (\<forall>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Refuted)")
          case True thus ?thesis unfolding kleene_NegUntil_decided by blast
        next
          case nc: False
          have "\<forall>j \<in> nreach \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
                  (\<exists>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Confirmed)"
          proof
            fix j assume jr: "j \<in> nreach \<pi> I i"
            have ij: "i \<le> j" using jr by (simp add: nreach_def)
            obtain b where b: "r\<tau> \<pi> j = Some b" using fwd jr by auto
            have fb: "fbox \<pi> I i j"
              using jr unfolding nreach_dated[OF a b ij] fbox_dated[OF a b] .
            have sb: "(v, j) \<in> S \<beta>" and sa: "\<forall>k \<in> {i..<j}. (v, k) \<in> S \<alpha>" using fwd jr by auto
            show "kleene \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Confirmed)"
            proof (rule ccontr)
              assume "\<not> (kleene \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Confirmed))"
              hence nb: "kleene \<pi> v j \<beta> \<noteq> Refuted"
                and nc': "\<forall>k \<in> {i..<j}. kleene \<pi> v k \<alpha> \<noteq> Confirmed" by auto
              have "kleene \<pi> v j \<beta> = Confirmed" by (rule verdict3_Confirmed[OF Db[OF sb] nb])
              moreover have "\<forall>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Refuted"
              proof
                fix k assume kk: "k \<in> {i..<j}"
                have "kleene \<pi> v k \<alpha> \<noteq> Open" using Da sa kk by blast
                moreover have "kleene \<pi> v k \<alpha> \<noteq> Confirmed" using nc' kk by blast
                ultimately show "kleene \<pi> v k \<alpha> = Refuted" by (rule verdict3_Refuted)
              qed
              ultimately show False using nc ij fb by blast
            qed
          qed
          thus ?thesis unfolding kleene_NegUntil_decided by blast
        qed
      next
        assume kf: "killed_fut \<pi> v i \<alpha> I"
        have "\<forall>j \<in> nreach \<pi> I i. kleene \<pi> v j \<beta> = Refuted \<or>
                (\<exists>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Confirmed)"
        proof
          fix j assume jr: "j \<in> nreach \<pi> I i"
          obtain k where kk: "k \<in> {i..<j}" and rk: "rdec \<pi> v k \<alpha>"
            using kf jr unfolding killed_fut_def by blast
          have "kleene \<pi> v k \<alpha> = Confirmed" by (rule Ma[OF rdec_ooomon[OF rk]])
          thus "kleene \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Confirmed)"
            using kk by blast
        qed
        thus ?thesis unfolding kleene_NegUntil_decided by blast
      next
        assume "rdec \<pi> v i (NegUntil \<alpha> I \<beta>)"
        hence "ooomon_rt S \<pi> v i (NegUntil \<alpha> I \<beta>)" by (rule rdec_ooomon)
        thus ?thesis using m by simp
      qed
    next
      assume "kleene \<pi> v i (NegUntil \<alpha> I \<beta>) = Refuted"
      thus ?thesis by simp
    next
      assume "(v, i) \<in> fold_back \<pi> S (NegUntil \<alpha> I \<beta>)"
      thus ?thesis unfolding kleene_NegUntil_decided by auto
    qed
  next
    assume s: "(v, i) \<in> S (NegUntil \<alpha> I \<beta>)"
      and k: "kleene \<pi> v i (NegUntil \<alpha> I \<beta>) = Confirmed"
    from k[unfolded kleene_NegUntil_C] obtain j where ij: "i \<le> j" and fb: "fbox \<pi> I i j"
      and kb: "kleene \<pi> v j \<beta> = Confirmed" and ka: "\<forall>k \<in> {i..<j}. kleene \<pi> v k \<alpha> = Refuted"
      by blast
    have jr: "j \<in> nreach \<pi> I i" by (rule fbox_nreach[OF fb ij])
    from coherent3D[OF c s] show "ooomon_rt S \<pi> v i (NegUntil \<alpha> I \<beta>)"
    proof (elim disjE)
      assume "(v, i) \<in> coh_bound \<pi> S (NegUntil \<alpha> I \<beta>)"
      hence "(r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                (\<forall>k \<in> {i..<j}. (v, k) \<in> S \<alpha>))) \<or> killed_fut \<pi> v i \<alpha> I \<or>
             rdec \<pi> v i (NegUntil \<alpha> I \<beta>)"
        by simp
      thus ?thesis
      proof (elim disjE)
        assume fwd: "r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and>
                       (v, j) \<in> S \<beta> \<and> (\<forall>k \<in> {i..<j}. (v, k) \<in> S \<alpha>))"
        have "ooomon_rt S \<pi> v j \<beta>" using Lb fwd jr kb by blast
        moreover have "\<forall>k \<in> {i..<j}. (v, k) \<in> S \<alpha> \<and> \<not> ooomon_rt S \<pi> v k \<alpha>"
          using fwd jr ka na by blast
        ultimately show ?thesis unfolding ooomon_rt_NegUntil_box using ij fb by blast
      next
        assume kf: "killed_fut \<pi> v i \<alpha> I"
        then obtain k where kk: "k \<in> {i..<j}" and rk: "rdec \<pi> v k \<alpha>"
          using jr unfolding killed_fut_def by blast
        have "kleene \<pi> v k \<alpha> = Confirmed" by (rule Ma[OF rdec_ooomon[OF rk]])
        moreover have "kleene \<pi> v k \<alpha> = Refuted" using ka kk by blast
        ultimately show ?thesis by simp
      next
        assume "rdec \<pi> v i (NegUntil \<alpha> I \<beta>)"
        thus ?thesis by (rule rdec_ooomon)
      qed
    next
      assume "kleene \<pi> v i (NegUntil \<alpha> I \<beta>) = Refuted"
      thus ?thesis using k by (simp only: verdict3.distinct)
    next
      assume "(v, i) \<in> fold_back \<pi> S (NegUntil \<alpha> I \<beta>)"
      then obtain j' where "i \<le> j'" "fbox \<pi> I i j'" "(v, j') \<in> S \<beta>"
        "kleene \<pi> v j' \<beta> = Confirmed"
        "\<forall>k \<in> {i..<j'}. (v, k) \<in> S \<alpha> \<and> kleene \<pi> v k \<alpha> = Refuted"
        by auto
      thus ?thesis unfolding ooomon_rt_NegUntil_box using Lb na by blast
    qed
  qed
qed

corollary coherent3_kleene_coherent:
  assumes c: "coherent3 \<pi> S"
  shows "kleene_coherent \<pi> S"
  unfolding kleene_coherent_def
proof (intro conjI allI impI)
  fix \<alpha> show "S \<alpha> \<subseteq> kleene_settled \<pi> \<alpha>"
  proof
    fix p assume p: "p \<in> S \<alpha>"
    obtain v i where vi: "p = (v, i)" by (cases p)
    have "kleene \<pi> v i \<alpha> \<noteq> Open" using coherent3_kleene[OF c, of v i \<alpha>] p vi by blast
    thus "p \<in> kleene_settled \<pi> \<alpha>" using vi by simp
  qed
next
  fix \<alpha> v i assume "(v, i) \<in> S \<alpha>" and "kleene \<pi> v i \<alpha> = Confirmed"
  thus "ooomon_rt S \<pi> v i \<alpha>" using coherent3_kleene[OF c, of v i \<alpha>] by blast
qed

corollary coherent_rt_kleene_coherent: "coherent_rt \<pi> S \<Longrightarrow> kleene_coherent \<pi> S"
  by (rule coherent3_kleene_coherent[OF coherent_rt_coherent3])

text \<open>The decided pairs satisfy the rulebook, so they form its greatest member too.\<close>

theorem kleene_settled_coherent3: "coherent3 \<pi> (kleene_settled \<pi>)"
  unfolding coherent3_def
proof (intro allI subsetI)
  fix \<alpha> p assume p: "p \<in> kleene_settled \<pi> \<alpha>"
  obtain v i where vi: "p = (v, i)" by (cases p)
  have d: "kleene \<pi> v i \<alpha> \<noteq> Open" using p vi by simp
  have conf: "(v, i) \<in> coh_bound \<pi> (kleene_settled \<pi>) \<alpha> \<union> fold_back \<pi> (kleene_settled \<pi>) \<alpha>"
    if k: "kleene \<pi> v i \<alpha> = Confirmed"
  proof (cases \<alpha>)
    case (Exists \<beta>)
    from k obtain z where z: "kleene \<pi> (z # v) i \<beta> = Confirmed" unfolding Exists by auto
    have "\<exists>z. (z # v, i) \<in> kleene_settled \<pi> \<beta> \<and> kleene \<pi> (z # v) i \<beta> = Confirmed"
      by (rule exI[of _ z]) (simp add: z)
    hence "(v, i) \<in> fold_back \<pi> (kleene_settled \<pi>) (Exists \<beta>)" by simp
    thus ?thesis unfolding Exists by blast
  qed (use k in \<open>auto split: if_splits nat.splits\<close>)
  show "p \<in> coh_bound3 \<pi> (kleene_settled \<pi>) \<alpha>"
    unfolding vi coh_bound3_def using d conf by (auto simp: verdict3_not_Open)
qed

section \<open>The chain of families\<close>

corollary finest_rt_le_kleene_settled: "finest_rt \<pi> \<alpha> \<subseteq> kleene_settled \<pi> \<alpha>"
  by (rule kleene_coherent_le[OF coherent_rt_kleene_coherent[OF coherent_rt_finest]])

corollary coherent_rt_verdicts_kleene:
  assumes "coherent_rt \<pi> S" and "ooomon_rt S \<pi> v i \<alpha>"
  shows "ooomon_rt (kleene_settled \<pi>) \<pi> v i \<alpha>"
  using kleene_coherent_verdicts[OF coherent_rt_kleene_coherent[OF assms(1)] assms(2)]
  by (simp add: kleene_adequate)

section \<open>Witnesses on the separating trace\<close>

text \<open>At x = 0 the evaluator confirms r(x) without the conjunction of p(x) and q(x), because the
  settled absence of p(0) refutes the conjunction.  The decided pairs report it, and no coherent
  family does.\<close>

lemma kleene_gap_and: "kleene gap_rt [EInt 0] 0 gap_and = Refuted"
  by (simp add: r\<Gamma>_gap rsettled_gap)

lemma kleene_gap_sc: "kleene gap_rt [EInt 0] 0 gap_sc = Confirmed"
  by (simp add: r\<Gamma>_gap rsettled_gap)

theorem gap_sc_kleene: "ooomon_rt (kleene_settled gap_rt) gap_rt [EInt 0] 0 gap_sc"
  unfolding kleene_adequate by (rule kleene_gap_sc)

theorem kleene_beyond_coherent:
  "ooomon_rt (kleene_settled gap_rt) gap_rt [EInt 0] 0 gap_sc \<and>
   (\<forall>S. coherent_rt gap_rt S \<longrightarrow> \<not> ooomon_rt S gap_rt [EInt 0] 0 gap_sc)"
  using gap_sc_kleene gap_sc_coherent by blast

lemma gap_and_kleene: "([EInt 0], 0) \<in> kleene_settled gap_rt gap_and"
  by (simp add: r\<Gamma>_gap rsettled_gap)

theorem finest_kleene_strict: "finest_rt gap_rt gap_and \<subset> kleene_settled gap_rt gap_and"
proof (rule psubsetI)
  show "finest_rt gap_rt gap_and \<subseteq> kleene_settled gap_rt gap_and"
    by (rule finest_rt_le_kleene_settled)
  show "finest_rt gap_rt gap_and \<noteq> kleene_settled gap_rt gap_and"
    using gap_and_kleene gap_and_not_finest by blast
qed

text \<open>The conjunction of q(x) with its negation is refuted at x = 0 by every completion, so the
  greatest valid family settles it.  The evaluator leaves it open, because both arguments are
  open.  Guarding r(x) with it gives a verdict under the greatest valid family that the decided
  pairs do not report.\<close>

abbreviation gap_contra :: tra where "gap_contra \<equiv> AntiJoin gap_q gap_q"

abbreviation gap_guard :: tra where "gap_guard \<equiv> AntiJoin gap_r gap_contra"

lemma kleene_gap_contra: "kleene gap_rt [EInt 0] 0 gap_contra = Open"
  by (simp add: r\<Gamma>_gap rsettled_gap)

lemma gap_contra_top: "([EInt 0], 0) \<in> top_rt gap_rt gap_contra"
  using top_rt_iff[of "[EInt 0]" 0 gap_rt gap_contra] by (simp add: ooosat_def)

theorem kleene_top_strict: "kleene_settled gap_rt gap_contra \<subset> top_rt gap_rt gap_contra"
proof (rule psubsetI)
  show "kleene_settled gap_rt gap_contra \<subseteq> top_rt gap_rt gap_contra"
    by (rule kleene_settled_le_top)
  have "([EInt 0], 0) \<notin> kleene_settled gap_rt gap_contra" by (simp add: r\<Gamma>_gap rsettled_gap)
  thus "kleene_settled gap_rt gap_contra \<noteq> top_rt gap_rt gap_contra" using gap_contra_top by blast
qed

lemma gap_guard_top: "ooomon_rt (top_rt gap_rt) gap_rt [EInt 0] 0 gap_guard"
  using gap_contra_top by (simp add: r\<Gamma>_gap)

lemma gap_guard_kleene: "\<not> ooomon_rt (kleene_settled gap_rt) gap_rt [EInt 0] 0 gap_guard"
  unfolding kleene_adequate by (simp add: r\<Gamma>_gap rsettled_gap)

text \<open>Settling only decided pairs is not enough for validity.  The family below settles r(x)
  without p(x) at x = 0 and nothing else.  The evaluator confirms that pair, but the semantics
  under the family cannot report it, because the anti-join reads the family at p(x).\<close>

definition gap_S0 :: "event_data settled" where
  "gap_S0 \<alpha> = (if \<alpha> = AntiJoin gap_r gap_p then {([EInt 0], 0)} else {})"

lemma gap_S0_decided: "gap_S0 \<alpha> \<subseteq> kleene_settled gap_rt \<alpha>"
  by (auto simp: gap_S0_def r\<Gamma>_gap rsettled_gap)

theorem gap_S0_not_valid: "\<not> valid_rt gap_rt gap_S0"
proof
  assume val: "valid_rt gap_rt gap_S0"
  have emb: "rembed gap_rt (at0 {(STR ''r'', [EInt 0])})" by (rule rembed_gap) simp_all
  have sat: "ooosat (at0 {(STR ''r'', [EInt 0])}) [EInt 0] 0 (AntiJoin gap_r gap_p)"
    by (simp add: ooosat_def \<Gamma>_at0)
  have s: "([EInt 0], 0) \<in> gap_S0 (AntiJoin gap_r gap_p)" by (simp add: gap_S0_def)
  have "ooomon_rt gap_S0 gap_rt [EInt 0] 0 (AntiJoin gap_r gap_p)"
    by (rule valid_rtD[OF val emb s sat])
  thus False by (simp add: gap_S0_def)
qed

corollary gap_S0_not_kleene_coherent: "\<not> kleene_coherent gap_rt gap_S0"
  unfolding kleene_coherent_iff_valid using gap_S0_not_valid by blast

end
