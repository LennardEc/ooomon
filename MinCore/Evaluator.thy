theory Evaluator
  imports Validity
begin

text \<open>The notion S_ev settles a pair of a valuation and a time-point when the data and the settled
  set decide the formula there, read operator by operator by a three-valued evaluator.  S_ev is
  valid, and the semantics under it reports exactly the pairs the evaluator confirms.  No valid
  notion that settles only pairs S_ev settles reports more, while a valid notion that also settles a
  pair only a case split decides can.  S_ev can be written as two sets defined by recursion on the
  formula, the surely true and the surely false pairs.\<close>

section \<open>The evaluator\<close>

datatype value3 = Confirmed | Refuted | Open

lemma value3_not_Open: "x \<noteq> Open \<longleftrightarrow> x = Confirmed \<or> x = Refuted"
  by (cases x) simp_all

lemma value3_Confirmed: "x \<noteq> Open \<Longrightarrow> x \<noteq> Refuted \<Longrightarrow> x = Confirmed"
  by (cases x) simp_all

lemma value3_Refuted: "x \<noteq> Open \<Longrightarrow> x \<noteq> Confirmed \<Longrightarrow> x = Refuted"
  by (cases x) simp_all

lemma value3_Refuted_iff [simp]: "(x \<noteq> Open \<and> x \<noteq> Confirmed) \<longleftrightarrow> x = Refuted"
  by (cases x) simp_all

lemma if3_simps [simp]:
  "(if P then Confirmed else if Q then Refuted else Open) = Confirmed \<longleftrightarrow> P"
  "(if P then Confirmed else if Q then Refuted else Open) = Refuted \<longleftrightarrow> \<not> P \<and> Q"
  "(if P then Confirmed else if Q then Refuted else Open) = Open \<longleftrightarrow> \<not> P \<and> \<not> Q"
  by simp_all

text \<open>A window condition is certain when the candidate is the time-point itself and the interval
  contains 0, or when it holds for every pair of admissible time-stamps.  A window refutes when
  every candidate of its reach fails.\<close>

definition pbox :: "'a rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "pbox \<pi> I i j \<longleftrightarrow> (i = j \<and> mem 0 I) \<or> (\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
      rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I)"

definition fbox :: "'a rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "fbox \<pi> I i j \<longleftrightarrow> (i = j \<and> mem 0 I) \<or> (\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
      rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau>' - \<tau>) I)"

primrec eval_rt ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data list \<Rightarrow> nat \<Rightarrow> tra \<Rightarrow> value3" where
  "eval_rt \<pi> v i (Pred r ts) =
     (if (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> i then Confirmed
      else if ((r, map (Formula.eval_trm v) ts), i) \<in> rsettled \<pi> then Refuted else Open)"
| "eval_rt \<pi> v i (ExtendEq \<alpha> x t) =
     (if v ! x = Formula.eval_trm v t then eval_rt \<pi> v i \<alpha> else Refuted)"
| "eval_rt \<pi> v i (FilterEq \<alpha> n t1 t2) =
     (if (if n then Not else id) (Formula.eval_trm v t1 = Formula.eval_trm v t2)
      then eval_rt \<pi> v i \<alpha> else Refuted)"
| "eval_rt \<pi> v i (Equality t1 t2) =
     (if Formula.eval_trm v t1 = Formula.eval_trm v t2 \<and> known \<pi> i then Confirmed
      else if Formula.eval_trm v t1 \<noteq> Formula.eval_trm v t2 then Refuted else Open)"
| "eval_rt \<pi> v i (tra.Union \<alpha> \<beta>) =
     (if eval_rt \<pi> v i \<alpha> = Confirmed \<or> eval_rt \<pi> v i \<beta> = Confirmed then Confirmed
      else if eval_rt \<pi> v i \<alpha> = Refuted \<and> eval_rt \<pi> v i \<beta> = Refuted then Refuted else Open)"
| "eval_rt \<pi> v i (Join \<alpha> \<beta>) =
     (if eval_rt \<pi> v i \<alpha> = Confirmed \<and> eval_rt \<pi> v i \<beta> = Confirmed then Confirmed
      else if eval_rt \<pi> v i \<alpha> = Refuted \<or> eval_rt \<pi> v i \<beta> = Refuted then Refuted else Open)"
| "eval_rt \<pi> v i (AntiJoin \<alpha> \<beta>) =
     (if eval_rt \<pi> v i \<alpha> = Confirmed \<and> eval_rt \<pi> v i \<beta> = Refuted then Confirmed
      else if eval_rt \<pi> v i \<alpha> = Refuted \<or> eval_rt \<pi> v i \<beta> = Confirmed then Refuted else Open)"
| "eval_rt \<pi> v i (Exists \<alpha>) =
     (if \<exists>z. eval_rt \<pi> (z # v) i \<alpha> = Confirmed then Confirmed
      else if \<forall>z. eval_rt \<pi> (z # v) i \<alpha> = Refuted then Refuted else Open)"
| "eval_rt \<pi> v i (Next I \<beta>) =
     (if fbox \<pi> I i (Suc i) \<and> eval_rt \<pi> v (Suc i) \<beta> = Confirmed then Confirmed
      else if eval_rt \<pi> v (Suc i) \<beta> = Refuted \<or> Suc i \<notin> nreach \<pi> I i then Refuted else Open)"
| "eval_rt \<pi> v i (Prev I \<beta>) = (case i of 0 \<Rightarrow> Refuted | Suc j \<Rightarrow>
     (if pbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed then Confirmed
      else if eval_rt \<pi> v j \<beta> = Refuted \<or> j \<notin> nreach_past \<pi> I i then Refuted else Open))"
| "eval_rt \<pi> v i (Since \<alpha> I \<beta>) =
     (if \<exists>j\<le>i. pbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
               (\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed) then Confirmed
      else if \<forall>j \<in> nreach_past \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
               (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted) then Refuted else Open)"
| "eval_rt \<pi> v i (Until \<alpha> I \<beta>) =
     (if \<exists>j\<ge>i. fbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
               (\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed) then Confirmed
      else if \<forall>j \<in> nreach \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
               (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted) then Refuted else Open)"
| "eval_rt \<pi> v i (NegSince \<alpha> I \<beta>) =
     (if \<exists>j\<le>i. pbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
               (\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted) then Confirmed
      else if \<forall>j \<in> nreach_past \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
               (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed) then Refuted else Open)"
| "eval_rt \<pi> v i (NegUntil \<alpha> I \<beta>) =
     (if \<exists>j\<ge>i. fbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
               (\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted) then Confirmed
      else if \<forall>j \<in> nreach \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
               (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed) then Refuted else Open)"

subsection \<open>Confirmation at the temporal operators\<close>

lemma eval_rt_Next_C:
  "eval_rt \<pi> v i (Next I \<beta>) = Confirmed \<longleftrightarrow>
     fbox \<pi> I i (Suc i) \<and> eval_rt \<pi> v (Suc i) \<beta> = Confirmed"
  by simp

lemma eval_rt_Prev_C:
  "eval_rt \<pi> v i (Prev I \<beta>) = Confirmed \<longleftrightarrow>
     (\<exists>j. i = Suc j \<and> pbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed)"
  by (cases i) simp_all

lemma eval_rt_Since_C:
  "eval_rt \<pi> v i (Since \<alpha> I \<beta>) = Confirmed \<longleftrightarrow>
     (\<exists>j\<le>i. pbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
        (\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed))"
  by simp

lemma eval_rt_Until_C:
  "eval_rt \<pi> v i (Until \<alpha> I \<beta>) = Confirmed \<longleftrightarrow>
     (\<exists>j\<ge>i. fbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
        (\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed))"
  by simp

lemma eval_rt_NegSince_C:
  "eval_rt \<pi> v i (NegSince \<alpha> I \<beta>) = Confirmed \<longleftrightarrow>
     (\<exists>j\<le>i. pbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
        (\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted))"
  by simp

lemma eval_rt_NegUntil_C:
  "eval_rt \<pi> v i (NegUntil \<alpha> I \<beta>) = Confirmed \<longleftrightarrow>
     (\<exists>j\<ge>i. fbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
        (\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted))"
  by simp

lemma eval_rt_Since_decided:
  "eval_rt \<pi> v i (Since \<alpha> I \<beta>) \<noteq> Open \<longleftrightarrow>
     (\<exists>j\<le>i. pbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
        (\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed)) \<or>
     (\<forall>j \<in> nreach_past \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
        (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted))"
  by (simp only: eval_rt.simps if3_simps) blast

lemma eval_rt_Until_decided:
  "eval_rt \<pi> v i (Until \<alpha> I \<beta>) \<noteq> Open \<longleftrightarrow>
     (\<exists>j\<ge>i. fbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
        (\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed)) \<or>
     (\<forall>j \<in> nreach \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
        (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted))"
  by (simp only: eval_rt.simps if3_simps) blast

lemma eval_rt_NegSince_decided:
  "eval_rt \<pi> v i (NegSince \<alpha> I \<beta>) \<noteq> Open \<longleftrightarrow>
     (\<exists>j\<le>i. pbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
        (\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted)) \<or>
     (\<forall>j \<in> nreach_past \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
        (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed))"
  by (simp only: eval_rt.simps if3_simps) blast

lemma eval_rt_NegUntil_decided:
  "eval_rt \<pi> v i (NegUntil \<alpha> I \<beta>) \<noteq> Open \<longleftrightarrow>
     (\<exists>j\<ge>i. fbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
        (\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted)) \<or>
     (\<forall>j \<in> nreach \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
        (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed))"
  by (simp only: eval_rt.simps if3_simps) blast

text \<open>The semantics states its window conditions with the same certain windows.\<close>

lemma ooomon_rt_Next_box:
  "ooomon_rt T \<pi> v i (Next I \<beta>) \<longleftrightarrow> fbox \<pi> I i (Suc i) \<and> ooomon_rt T \<pi> v (Suc i) \<beta>"
  by (simp add: fbox_def)

lemma ooomon_rt_Prev_box:
  "ooomon_rt T \<pi> v i (Prev I \<beta>) \<longleftrightarrow> (\<exists>j. i = Suc j \<and> pbox \<pi> I i j \<and> ooomon_rt T \<pi> v j \<beta>)"
  by (cases i) (simp_all add: pbox_def)

lemma ooomon_rt_Since_box:
  "ooomon_rt T \<pi> v i (Since \<alpha> I \<beta>) \<longleftrightarrow>
     (\<exists>j\<le>i. pbox \<pi> I i j \<and> ooomon_rt T \<pi> v j \<beta> \<and> (\<forall>k \<in> {j<..i}. ooomon_rt T \<pi> v k \<alpha>))"
  by (simp add: pbox_def)

lemma ooomon_rt_Until_box:
  "ooomon_rt T \<pi> v i (Until \<alpha> I \<beta>) \<longleftrightarrow>
     (\<exists>j\<ge>i. fbox \<pi> I i j \<and> ooomon_rt T \<pi> v j \<beta> \<and> (\<forall>k \<in> {i..<j}. ooomon_rt T \<pi> v k \<alpha>))"
  by (simp add: fbox_def)

lemma ooomon_rt_NegSince_box:
  "ooomon_rt T \<pi> v i (NegSince \<alpha> I \<beta>) \<longleftrightarrow>
     (\<exists>j\<le>i. pbox \<pi> I i j \<and> ooomon_rt T \<pi> v j \<beta> \<and>
        (\<forall>k \<in> {j<..i}. (v, k) \<in> T \<alpha> \<and> \<not> ooomon_rt T \<pi> v k \<alpha>))"
  by (simp add: pbox_def)

lemma ooomon_rt_NegUntil_box:
  "ooomon_rt T \<pi> v i (NegUntil \<alpha> I \<beta>) \<longleftrightarrow>
     (\<exists>j\<ge>i. fbox \<pi> I i j \<and> ooomon_rt T \<pi> v j \<beta> \<and>
        (\<forall>k \<in> {i..<j}. (v, k) \<in> T \<alpha> \<and> \<not> ooomon_rt T \<pi> v k \<alpha>))"
  by (simp add: fbox_def)

section \<open>Windows at known time-stamps\<close>

lemma pbox_rembed:
  assumes "pbox \<pi> I i j" and "rembed \<pi> \<sigma>"
  shows "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I"
proof (cases "i = j \<and> mem 0 I")
  case True thus ?thesis by simp
next
  case False
  hence "\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
           rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I"
    using assms(1) unfolding pbox_def by blast
  thus ?thesis using rembed_rlower_le[OF assms(2)] rembed_le_rupper[OF assms(2)] by blast
qed

lemma fbox_rembed:
  assumes "fbox \<pi> I i j" and "rembed \<pi> \<sigma>"
  shows "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I"
proof (cases "i = j \<and> mem 0 I")
  case True thus ?thesis by simp
next
  case False
  hence "\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
           rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau>' - \<tau>) I"
    using assms(1) unfolding fbox_def by blast
  thus ?thesis using rembed_rlower_le[OF assms(2)] rembed_le_rupper[OF assms(2)] by blast
qed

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
proof -
  have box: "(\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
               rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t - t') I) \<longleftrightarrow> mem (a - b) I"
    by (rule dated_box[OF ti tj, where Q = "\<lambda>t t'. mem (t - t') I"])
  have ab: "i = j \<Longrightarrow> a = b" using ti tj by simp
  show ?thesis unfolding pbox_def box using ab by auto
qed

lemma fbox_dated:
  assumes ti: "r\<tau> \<pi> i = Some a" and tj: "r\<tau> \<pi> j = Some b"
  shows "fbox \<pi> I i j \<longleftrightarrow> mem (b - a) I"
proof -
  have box: "(\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
               rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t' - t) I) \<longleftrightarrow> mem (b - a) I"
    by (rule dated_box[OF ti tj, where Q = "\<lambda>t t'. mem (t' - t) I"])
  have ab: "i = j \<Longrightarrow> a = b" using ti tj by simp
  show ?thesis unfolding fbox_def box using ab by auto
qed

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

theorem eval_rt_sound:
  assumes emb: "rembed \<pi> \<sigma>"
  shows "(eval_rt \<pi> v i \<alpha> = Confirmed \<longrightarrow> ooosat \<sigma> v i \<alpha>) \<and>
         (eval_rt \<pi> v i \<alpha> = Refuted \<longrightarrow> \<not> ooosat \<sigma> v i \<alpha>)"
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
  have C: "\<And>z. eval_rt \<pi> (z # v) i \<alpha> = Confirmed \<Longrightarrow> ooosat \<sigma> (z # v) i \<alpha>"
    using Exists.IH by blast
  have R: "\<And>z. eval_rt \<pi> (z # v) i \<alpha> = Refuted \<Longrightarrow> \<not> ooosat \<sigma> (z # v) i \<alpha>"
    using Exists.IH by blast
  show ?case
  proof (intro conjI impI)
    assume "eval_rt \<pi> v i (Exists \<alpha>) = Confirmed"
    then obtain z where "eval_rt \<pi> (z # v) i \<alpha> = Confirmed" by auto
    hence "ooosat \<sigma> (z # v) i \<alpha>" by (rule C)
    thus "ooosat \<sigma> v i (Exists \<alpha>)" by (auto simp: ooosat_def)
  next
    assume "eval_rt \<pi> v i (Exists \<alpha>) = Refuted"
    hence "\<forall>z. eval_rt \<pi> (z # v) i \<alpha> = Refuted" by auto
    hence "\<forall>z. \<not> ooosat \<sigma> (z # v) i \<alpha>" using R by blast
    thus "\<not> ooosat \<sigma> v i (Exists \<alpha>)" by (simp add: ooosat_def)
  qed
next
  case (Next I \<beta>)
  have IH: "(eval_rt \<pi> v (Suc i) \<beta> = Confirmed \<longrightarrow> ooosat \<sigma> v (Suc i) \<beta>) \<and>
            (eval_rt \<pi> v (Suc i) \<beta> = Refuted \<longrightarrow> \<not> ooosat \<sigma> v (Suc i) \<beta>)"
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
    have IH: "(eval_rt \<pi> v j \<beta> = Confirmed \<longrightarrow> ooosat \<sigma> v j \<beta>) \<and>
              (eval_rt \<pi> v j \<beta> = Refuted \<longrightarrow> \<not> ooosat \<sigma> v j \<beta>)"
      by (rule Prev.IH)
    have nr: "\<not> mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I" if "j \<notin> nreach_past \<pi> I i"
      using nreach_past_witness[OF emb, of j i I] that Suc by auto
    have pb: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I" if "pbox \<pi> I i j"
      by (rule pbox_rembed[OF that emb])
    show ?thesis using IH nr pb Suc by (auto simp: ooosat_def)
  qed
next
  case (Since \<alpha> I \<beta>)
  have Ca: "\<And>k. eval_rt \<pi> v k \<alpha> = Confirmed \<Longrightarrow> ooosat \<sigma> v k \<alpha>" using Since.IH(1) by blast
  have Ra: "\<And>k. eval_rt \<pi> v k \<alpha> = Refuted \<Longrightarrow> \<not> ooosat \<sigma> v k \<alpha>" using Since.IH(1) by blast
  have Cb: "\<And>k. eval_rt \<pi> v k \<beta> = Confirmed \<Longrightarrow> ooosat \<sigma> v k \<beta>" using Since.IH(2) by blast
  have Rb: "\<And>k. eval_rt \<pi> v k \<beta> = Refuted \<Longrightarrow> \<not> ooosat \<sigma> v k \<beta>" using Since.IH(2) by blast
  show ?case
  proof (intro conjI impI)
    assume "eval_rt \<pi> v i (Since \<alpha> I \<beta>) = Confirmed"
    then obtain j where ji: "j \<le> i" and pb: "pbox \<pi> I i j"
      and bj: "eval_rt \<pi> v j \<beta> = Confirmed" and ak: "\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed"
      unfolding eval_rt_Since_C by blast
    have "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I" by (rule pbox_rembed[OF pb emb])
    moreover have "ooosat \<sigma> v j \<beta>" by (rule Cb[OF bj])
    moreover have "\<forall>k \<in> {j<..i}. ooosat \<sigma> v k \<alpha>" using Ca ak by blast
    ultimately show "ooosat \<sigma> v i (Since \<alpha> I \<beta>)" using ji by (auto simp: ooosat_def)
  next
    assume "eval_rt \<pi> v i (Since \<alpha> I \<beta>) = Refuted"
    hence r: "\<forall>j \<in> nreach_past \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
                (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted)"
      by (simp only: eval_rt.simps if3_simps) blast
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
  have Ca: "\<And>k. eval_rt \<pi> v k \<alpha> = Confirmed \<Longrightarrow> ooosat \<sigma> v k \<alpha>" using Until.IH(1) by blast
  have Ra: "\<And>k. eval_rt \<pi> v k \<alpha> = Refuted \<Longrightarrow> \<not> ooosat \<sigma> v k \<alpha>" using Until.IH(1) by blast
  have Cb: "\<And>k. eval_rt \<pi> v k \<beta> = Confirmed \<Longrightarrow> ooosat \<sigma> v k \<beta>" using Until.IH(2) by blast
  have Rb: "\<And>k. eval_rt \<pi> v k \<beta> = Refuted \<Longrightarrow> \<not> ooosat \<sigma> v k \<beta>" using Until.IH(2) by blast
  show ?case
  proof (intro conjI impI)
    assume "eval_rt \<pi> v i (Until \<alpha> I \<beta>) = Confirmed"
    then obtain j where ij: "i \<le> j" and fb: "fbox \<pi> I i j"
      and bj: "eval_rt \<pi> v j \<beta> = Confirmed" and ak: "\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed"
      unfolding eval_rt_Until_C by blast
    have "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I" by (rule fbox_rembed[OF fb emb])
    moreover have "ooosat \<sigma> v j \<beta>" by (rule Cb[OF bj])
    moreover have "\<forall>k \<in> {i..<j}. ooosat \<sigma> v k \<alpha>" using Ca ak by blast
    ultimately show "ooosat \<sigma> v i (Until \<alpha> I \<beta>)" using ij by (auto simp: ooosat_def)
  next
    assume "eval_rt \<pi> v i (Until \<alpha> I \<beta>) = Refuted"
    hence r: "\<forall>j \<in> nreach \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
                (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted)"
      by (simp only: eval_rt.simps if3_simps) blast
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
  have Ca: "\<And>k. eval_rt \<pi> v k \<alpha> = Confirmed \<Longrightarrow> ooosat \<sigma> v k \<alpha>" using NegSince.IH(1) by blast
  have Ra: "\<And>k. eval_rt \<pi> v k \<alpha> = Refuted \<Longrightarrow> \<not> ooosat \<sigma> v k \<alpha>" using NegSince.IH(1) by blast
  have Cb: "\<And>k. eval_rt \<pi> v k \<beta> = Confirmed \<Longrightarrow> ooosat \<sigma> v k \<beta>" using NegSince.IH(2) by blast
  have Rb: "\<And>k. eval_rt \<pi> v k \<beta> = Refuted \<Longrightarrow> \<not> ooosat \<sigma> v k \<beta>" using NegSince.IH(2) by blast
  show ?case
  proof (intro conjI impI)
    assume "eval_rt \<pi> v i (NegSince \<alpha> I \<beta>) = Confirmed"
    then obtain j where ji: "j \<le> i" and pb: "pbox \<pi> I i j"
      and bj: "eval_rt \<pi> v j \<beta> = Confirmed" and ak: "\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted"
      unfolding eval_rt_NegSince_C by blast
    have "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I" by (rule pbox_rembed[OF pb emb])
    moreover have "ooosat \<sigma> v j \<beta>" by (rule Cb[OF bj])
    moreover have "\<forall>k \<in> {j<..i}. \<not> ooosat \<sigma> v k \<alpha>" using Ra ak by blast
    ultimately show "ooosat \<sigma> v i (NegSince \<alpha> I \<beta>)" using ji by (auto simp: ooosat_def)
  next
    assume "eval_rt \<pi> v i (NegSince \<alpha> I \<beta>) = Refuted"
    hence r: "\<forall>j \<in> nreach_past \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
                (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed)"
      by (simp only: eval_rt.simps if3_simps) blast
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
  have Ca: "\<And>k. eval_rt \<pi> v k \<alpha> = Confirmed \<Longrightarrow> ooosat \<sigma> v k \<alpha>" using NegUntil.IH(1) by blast
  have Ra: "\<And>k. eval_rt \<pi> v k \<alpha> = Refuted \<Longrightarrow> \<not> ooosat \<sigma> v k \<alpha>" using NegUntil.IH(1) by blast
  have Cb: "\<And>k. eval_rt \<pi> v k \<beta> = Confirmed \<Longrightarrow> ooosat \<sigma> v k \<beta>" using NegUntil.IH(2) by blast
  have Rb: "\<And>k. eval_rt \<pi> v k \<beta> = Refuted \<Longrightarrow> \<not> ooosat \<sigma> v k \<beta>" using NegUntil.IH(2) by blast
  show ?case
  proof (intro conjI impI)
    assume "eval_rt \<pi> v i (NegUntil \<alpha> I \<beta>) = Confirmed"
    then obtain j where ij: "i \<le> j" and fb: "fbox \<pi> I i j"
      and bj: "eval_rt \<pi> v j \<beta> = Confirmed" and ak: "\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted"
      unfolding eval_rt_NegUntil_C by blast
    have "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I" by (rule fbox_rembed[OF fb emb])
    moreover have "ooosat \<sigma> v j \<beta>" by (rule Cb[OF bj])
    moreover have "\<forall>k \<in> {i..<j}. \<not> ooosat \<sigma> v k \<alpha>" using Ra ak by blast
    ultimately show "ooosat \<sigma> v i (NegUntil \<alpha> I \<beta>)" using ij by (auto simp: ooosat_def)
  next
    assume "eval_rt \<pi> v i (NegUntil \<alpha> I \<beta>) = Refuted"
    hence r: "\<forall>j \<in> nreach \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
                (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed)"
      by (simp only: eval_rt.simps if3_simps) blast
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

section \<open>The notion S_ev\<close>

text \<open>The notion S_ev settles exactly the pairs the evaluator decides.\<close>

definition S_ev :: "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data settled" where
  "S_ev \<pi> \<alpha> = {(v, i). eval_rt \<pi> v i \<alpha> \<noteq> Open}"

lemma S_ev_iff [simp]: "(v, i) \<in> S_ev \<pi> \<alpha> \<longleftrightarrow> eval_rt \<pi> v i \<alpha> \<noteq> Open"
  by (simp add: S_ev_def)

text \<open>Under S_ev the semantics reports exactly what the evaluator confirms.  At the negated argument
  of an anti-join and in a negated window, a settled pair that is not reported is refuted.\<close>

theorem S_ev_adequate: "ooomon_rt (S_ev \<pi>) \<pi> v i \<alpha> \<longleftrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed"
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
    by (auto simp: value3_not_Open)
next
  case (Exists \<alpha>)
  show ?case using Exists.IH by simp
next
  case (Next I \<beta>)
  show ?case unfolding ooomon_rt_Next_box eval_rt_Next_C using Next.IH by simp
next
  case (Prev I \<beta>)
  show ?case unfolding ooomon_rt_Prev_box eval_rt_Prev_C using Prev.IH by simp
next
  case (Since \<alpha> I \<beta>)
  show ?case unfolding ooomon_rt_Since_box eval_rt_Since_C using Since.IH by simp
next
  case (Until \<alpha> I \<beta>)
  show ?case unfolding ooomon_rt_Until_box eval_rt_Until_C using Until.IH by simp
next
  case (NegSince \<alpha> I \<beta>)
  show ?case unfolding ooomon_rt_NegSince_box eval_rt_NegSince_C using NegSince.IH by simp
next
  case (NegUntil \<alpha> I \<beta>)
  show ?case unfolding ooomon_rt_NegUntil_box eval_rt_NegUntil_C using NegUntil.IH by simp
qed

section \<open>Validity, eagerness and optimality\<close>

text \<open>A notion is grounded when it settles only pairs S_ev settles and the semantics under it
  reports every confirmed pair it settles.  Both conditions read the prefix
  and the notion and nothing else.  For notions that settle only pairs S_ev settles, the condition
  is validity, because a refuted pair holds in no completion and a confirmed pair holds in all of
  them.\<close>

definition grounded ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data settled \<Rightarrow> bool" where
  "grounded \<pi> T \<longleftrightarrow>
     (\<forall>\<alpha>. T \<alpha> \<subseteq> S_ev \<pi> \<alpha>) \<and>
     (\<forall>\<alpha> v i. (v, i) \<in> T \<alpha> \<longrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed \<longrightarrow> ooomon_rt T \<pi> v i \<alpha>)"

theorem grounded_iff_valid:
  "grounded \<pi> T \<longleftrightarrow> valid_rt \<pi> T \<and> (\<forall>\<alpha>. T \<alpha> \<subseteq> S_ev \<pi> \<alpha>)"
proof
  assume kc: "grounded \<pi> T"
  have sub: "\<forall>\<alpha>. T \<alpha> \<subseteq> S_ev \<pi> \<alpha>" using kc unfolding grounded_def by blast
  have del: "\<And>\<alpha> v i. (v, i) \<in> T \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed \<Longrightarrow> ooomon_rt T \<pi> v i \<alpha>"
    using kc unfolding grounded_def by blast
  have "valid_rt \<pi> T"
    unfolding valid_rt_def
  proof (intro allI subsetI)
    fix \<alpha> p assume p: "p \<in> T \<alpha>"
    obtain v i where vi: "p = (v, i)" by (cases p)
    have s: "(v, i) \<in> T \<alpha>" using p vi by simp
    show "p \<in> complete_at \<pi> T \<alpha>"
      unfolding vi
    proof (rule complete_atI)
      fix \<sigma> assume emb: "rembed \<pi> \<sigma>" and sat: "ooosat \<sigma> v i \<alpha>"
      have "eval_rt \<pi> v i \<alpha> \<noteq> Open" using subsetD[OF spec[OF sub] s] by simp
      moreover have "eval_rt \<pi> v i \<alpha> \<noteq> Refuted" using eval_rt_sound[OF emb, of v i \<alpha>] sat by blast
      ultimately have "eval_rt \<pi> v i \<alpha> = Confirmed" by (rule value3_Confirmed)
      thus "ooomon_rt T \<pi> v i \<alpha>" by (rule del[OF s])
    qed
  qed
  thus "valid_rt \<pi> T \<and> (\<forall>\<alpha>. T \<alpha> \<subseteq> S_ev \<pi> \<alpha>)" using sub by blast
next
  assume "valid_rt \<pi> T \<and> (\<forall>\<alpha>. T \<alpha> \<subseteq> S_ev \<pi> \<alpha>)"
  hence val: "valid_rt \<pi> T" and sub: "\<forall>\<alpha>. T \<alpha> \<subseteq> S_ev \<pi> \<alpha>" by blast+
  show "grounded \<pi> T"
    unfolding grounded_def
  proof (intro conjI allI impI)
    fix \<alpha> show "T \<alpha> \<subseteq> S_ev \<pi> \<alpha>" using sub by blast
  next
    fix \<alpha> v i assume s: "(v, i) \<in> T \<alpha>" and k: "eval_rt \<pi> v i \<alpha> = Confirmed"
    obtain \<sigma> where emb: "rembed \<pi> \<sigma>" using rembed_exists by blast
    have "ooosat \<sigma> v i \<alpha>" using eval_rt_sound[OF emb, of v i \<alpha>] k by blast
    thus "ooomon_rt T \<pi> v i \<alpha>" by (rule valid_rtD[OF val emb s])
  qed
qed

theorem grounded_S_ev: "grounded \<pi> (S_ev \<pi>)"
  unfolding grounded_def by (simp add: S_ev_adequate)

corollary S_ev_valid: "valid_rt \<pi> (S_ev \<pi>)"
  using grounded_S_ev unfolding grounded_iff_valid by blast

corollary grounded_le: "grounded \<pi> T \<Longrightarrow> T \<alpha> \<subseteq> S_ev \<pi> \<alpha>"
  unfolding grounded_def by blast

text \<open>No grounded notion reports a pair the evaluator does not confirm.  S_ev is therefore the
  greatest grounded notion and reports the most.\<close>

theorem grounded_verdicts:
  assumes kc: "grounded \<pi> T" and mon: "ooomon_rt T \<pi> v i \<alpha>"
  shows "eval_rt \<pi> v i \<alpha> = Confirmed"
proof -
  have val: "valid_rt \<pi> T" and sub: "\<And>\<beta>. T \<beta> \<subseteq> S_ev \<pi> \<beta>"
    using kc unfolding grounded_iff_valid by blast+
  have valE: "valid_rt \<pi> (S_ev \<pi>)" by (rule S_ev_valid)
  obtain \<sigma> where emb: "rembed \<pi> \<sigma>" using rembed_exists by blast
  have "(\<forall>\<sigma>'. rembed \<pi> \<sigma>' \<longrightarrow> ooomon_rt (S_ev \<pi>) \<pi> v i \<alpha> \<longrightarrow> ooosat \<sigma>' v i \<alpha>) \<and>
        (\<forall>k \<in> {T, S_ev \<pi>}. ooomon_rt k \<pi> v i \<alpha> \<longrightarrow> ooomon_rt (S_ev \<pi>) \<pi> v i \<alpha>)"
  proof (rule valid_rt_lift[where K = "{T, S_ev \<pi>}" and S = "\<lambda>k. k" and U = "S_ev \<pi>" and \<rho> = \<sigma>])
    show "\<And>k. k \<in> {T, S_ev \<pi>} \<Longrightarrow> valid_rt \<pi> k" using val valE by blast
    show "\<And>k \<beta>. k \<in> {T, S_ev \<pi>} \<Longrightarrow> k \<beta> \<subseteq> S_ev \<pi> \<beta>" using sub by blast
    show "\<And>\<beta>. S_ev \<pi> \<beta> \<subseteq> (\<Union>k\<in>{T, S_ev \<pi>}. complete_at \<pi> k \<beta>)"
      using valE unfolding valid_rt_def by blast
    show "rembed \<pi> \<sigma>" by (rule emb)
  qed
  hence "ooomon_rt (S_ev \<pi>) \<pi> v i \<alpha>" using mon by blast
  thus ?thesis by (simp add: S_ev_adequate)
qed

text \<open>Every valid notion that settles only pairs S_ev settles reports only verdicts S_ev reports.\<close>

corollary S_ev_optimal:
  assumes "valid_rt \<pi> T" and "\<And>\<beta>. T \<beta> \<subseteq> S_ev \<pi> \<beta>" and "ooomon_rt T \<pi> v i \<alpha>"
  shows "ooomon_rt (S_ev \<pi>) \<pi> v i \<alpha>"
proof -
  have "grounded \<pi> T" unfolding grounded_iff_valid using assms(1,2) by blast
  hence "eval_rt \<pi> v i \<alpha> = Confirmed" using assms(3) by (rule grounded_verdicts)
  thus ?thesis by (simp add: S_ev_adequate)
qed

text \<open>The main theorem.  The semantics under S_ev is sound in every completion and complete at every
  pair S_ev settles, it reports every pair the evaluator confirms, and no grounded notion reports
  more.\<close>

theorem S_ev_correct_eager:
  assumes emb: "rembed \<pi> \<sigma>"
  shows "(ooomon_rt (S_ev \<pi>) \<pi> v i \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha>) \<and>
         ((v, i) \<in> S_ev \<pi> \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha> \<longrightarrow> ooomon_rt (S_ev \<pi>) \<pi> v i \<alpha>) \<and>
         (eval_rt \<pi> v i \<alpha> = Confirmed \<longrightarrow> ooomon_rt (S_ev \<pi>) \<pi> v i \<alpha>) \<and>
         (\<forall>T. grounded \<pi> T \<longrightarrow> ooomon_rt T \<pi> v i \<alpha> \<longrightarrow> ooomon_rt (S_ev \<pi>) \<pi> v i \<alpha>)"
proof -
  have c: "\<forall>\<sigma>. rembed \<pi> \<sigma> \<longrightarrow> (\<forall>\<alpha> v i.
        (ooomon_rt (S_ev \<pi>) \<pi> v i \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha>) \<and>
        ((v, i) \<in> S_ev \<pi> \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha> \<longrightarrow> ooomon_rt (S_ev \<pi>) \<pi> v i \<alpha>))"
    using S_ev_valid unfolding valid_rt_iff_correct .
  have e: "\<forall>T. grounded \<pi> T \<longrightarrow> ooomon_rt T \<pi> v i \<alpha> \<longrightarrow> ooomon_rt (S_ev \<pi>) \<pi> v i \<alpha>"
    using grounded_verdicts S_ev_adequate by blast
  show ?thesis using c emb e S_ev_adequate by blast
qed

text \<open>A grounded notion is valid, settles only pairs S_ev settles, and reports only verdicts S_ev
  reports.\<close>

corollary grounded_member:
  assumes kc: "grounded \<pi> T"
  shows "valid_rt \<pi> T \<and> (\<forall>\<alpha>. T \<alpha> \<subseteq> S_ev \<pi> \<alpha>) \<and>
         (\<forall>\<alpha> v i. ooomon_rt T \<pi> v i \<alpha> \<longrightarrow> ooomon_rt (S_ev \<pi>) \<pi> v i \<alpha>)"
proof (intro conjI allI impI)
  show "valid_rt \<pi> T" using kc unfolding grounded_iff_valid by blast
next
  fix \<alpha> show "T \<alpha> \<subseteq> S_ev \<pi> \<alpha>" by (rule grounded_le[OF kc])
next
  fix \<alpha> v i assume "ooomon_rt T \<pi> v i \<alpha>"
  hence "eval_rt \<pi> v i \<alpha> = Confirmed" by (rule grounded_verdicts[OF kc])
  thus "ooomon_rt (S_ev \<pi>) \<pi> v i \<alpha>" by (simp add: S_ev_adequate)
qed

section \<open>The family as two sets\<close>

text \<open>A refutation excludes a confirmation, because a candidate with a certain window is
  reachable.\<close>

lemma eval_rt_Next_R:
  "eval_rt \<pi> v i (Next I \<beta>) = Refuted \<longleftrightarrow>
     eval_rt \<pi> v (Suc i) \<beta> = Refuted \<or> Suc i \<notin> nreach \<pi> I i"
proof
  assume "eval_rt \<pi> v i (Next I \<beta>) = Refuted"
  thus "eval_rt \<pi> v (Suc i) \<beta> = Refuted \<or> Suc i \<notin> nreach \<pi> I i" by simp
next
  assume r: "eval_rt \<pi> v (Suc i) \<beta> = Refuted \<or> Suc i \<notin> nreach \<pi> I i"
  have "\<not> (fbox \<pi> I i (Suc i) \<and> eval_rt \<pi> v (Suc i) \<beta> = Confirmed)"
    using r fbox_nreach[of \<pi> I i "Suc i"] by auto
  thus "eval_rt \<pi> v i (Next I \<beta>) = Refuted" using r by simp
qed

lemma eval_rt_Prev_R:
  "eval_rt \<pi> v i (Prev I \<beta>) = Refuted \<longleftrightarrow>
     (case i of 0 \<Rightarrow> True | Suc j \<Rightarrow> eval_rt \<pi> v j \<beta> = Refuted \<or> j \<notin> nreach_past \<pi> I i)"
proof (cases i)
  case 0 thus ?thesis by simp
next
  case (Suc j)
  have "\<not> (pbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed)"
    if "eval_rt \<pi> v j \<beta> = Refuted \<or> j \<notin> nreach_past \<pi> I i"
    using that pbox_nreach_past[of \<pi> I i j] Suc by auto
  thus ?thesis using Suc by auto
qed

lemma eval_rt_Since_R:
  "eval_rt \<pi> v i (Since \<alpha> I \<beta>) = Refuted \<longleftrightarrow>
     (\<forall>j \<in> nreach_past \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
        (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted))"
proof
  assume "eval_rt \<pi> v i (Since \<alpha> I \<beta>) = Refuted"
  thus "\<forall>j \<in> nreach_past \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
          (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted)"
    by (simp only: eval_rt.simps if3_simps) blast
next
  assume r: "\<forall>j \<in> nreach_past \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
               (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted)"
  have nc: "\<not> (\<exists>j\<le>i. pbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
               (\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed))"
  proof
    assume "\<exists>j\<le>i. pbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
              (\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed)"
    then obtain j where ji: "j \<le> i" and pb: "pbox \<pi> I i j"
      and bj: "eval_rt \<pi> v j \<beta> = Confirmed" and ak: "\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed"
      by blast
    have "j \<in> nreach_past \<pi> I i" by (rule pbox_nreach_past[OF pb ji])
    hence "eval_rt \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted)"
      using r by blast
    thus False using bj ak by auto
  qed
  show "eval_rt \<pi> v i (Since \<alpha> I \<beta>) = Refuted"
    using nc r by (simp only: eval_rt.simps if3_simps) blast
qed

lemma eval_rt_Until_R:
  "eval_rt \<pi> v i (Until \<alpha> I \<beta>) = Refuted \<longleftrightarrow>
     (\<forall>j \<in> nreach \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
        (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted))"
proof
  assume "eval_rt \<pi> v i (Until \<alpha> I \<beta>) = Refuted"
  thus "\<forall>j \<in> nreach \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
          (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted)"
    by (simp only: eval_rt.simps if3_simps) blast
next
  assume r: "\<forall>j \<in> nreach \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
               (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted)"
  have nc: "\<not> (\<exists>j\<ge>i. fbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
               (\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed))"
  proof
    assume "\<exists>j\<ge>i. fbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
              (\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed)"
    then obtain j where ij: "i \<le> j" and fb: "fbox \<pi> I i j"
      and bj: "eval_rt \<pi> v j \<beta> = Confirmed" and ak: "\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed"
      by blast
    have "j \<in> nreach \<pi> I i" by (rule fbox_nreach[OF fb ij])
    hence "eval_rt \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted)"
      using r by blast
    thus False using bj ak by auto
  qed
  show "eval_rt \<pi> v i (Until \<alpha> I \<beta>) = Refuted"
    using nc r by (simp only: eval_rt.simps if3_simps) blast
qed

lemma eval_rt_NegSince_R:
  "eval_rt \<pi> v i (NegSince \<alpha> I \<beta>) = Refuted \<longleftrightarrow>
     (\<forall>j \<in> nreach_past \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
        (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed))"
proof
  assume "eval_rt \<pi> v i (NegSince \<alpha> I \<beta>) = Refuted"
  thus "\<forall>j \<in> nreach_past \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
          (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed)"
    by (simp only: eval_rt.simps if3_simps) blast
next
  assume r: "\<forall>j \<in> nreach_past \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
               (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed)"
  have nc: "\<not> (\<exists>j\<le>i. pbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
               (\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted))"
  proof
    assume "\<exists>j\<le>i. pbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
              (\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted)"
    then obtain j where ji: "j \<le> i" and pb: "pbox \<pi> I i j"
      and bj: "eval_rt \<pi> v j \<beta> = Confirmed" and ak: "\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted"
      by blast
    have "j \<in> nreach_past \<pi> I i" by (rule pbox_nreach_past[OF pb ji])
    hence "eval_rt \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed)"
      using r by blast
    thus False using bj ak by auto
  qed
  show "eval_rt \<pi> v i (NegSince \<alpha> I \<beta>) = Refuted"
    using nc r by (simp only: eval_rt.simps if3_simps) blast
qed

lemma eval_rt_NegUntil_R:
  "eval_rt \<pi> v i (NegUntil \<alpha> I \<beta>) = Refuted \<longleftrightarrow>
     (\<forall>j \<in> nreach \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
        (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed))"
proof
  assume "eval_rt \<pi> v i (NegUntil \<alpha> I \<beta>) = Refuted"
  thus "\<forall>j \<in> nreach \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
          (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed)"
    by (simp only: eval_rt.simps if3_simps) blast
next
  assume r: "\<forall>j \<in> nreach \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
               (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed)"
  have nc: "\<not> (\<exists>j\<ge>i. fbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
               (\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted))"
  proof
    assume "\<exists>j\<ge>i. fbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
              (\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted)"
    then obtain j where ij: "i \<le> j" and fb: "fbox \<pi> I i j"
      and bj: "eval_rt \<pi> v j \<beta> = Confirmed" and ak: "\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted"
      by blast
    have "j \<in> nreach \<pi> I i" by (rule fbox_nreach[OF fb ij])
    hence "eval_rt \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed)"
      using r by blast
    thus False using bj ak by auto
  qed
  show "eval_rt \<pi> v i (NegUntil \<alpha> I \<beta>) = Refuted"
    using nc r by (simp only: eval_rt.simps if3_simps) blast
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

theorem sure_eval_rt:
  "((v, i) \<in> sure \<pi> True \<alpha> \<longleftrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed) \<and>
   ((v, i) \<in> sure \<pi> False \<alpha> \<longleftrightarrow> eval_rt \<pi> v i \<alpha> = Refuted)"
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
  have C: "\<And>z. (z # v, i) \<in> sure \<pi> True \<alpha> \<longleftrightarrow> eval_rt \<pi> (z # v) i \<alpha> = Confirmed"
    using Exists.IH by blast
  have R: "\<And>z. (z # v, i) \<in> sure \<pi> False \<alpha> \<longleftrightarrow> eval_rt \<pi> (z # v) i \<alpha> = Refuted"
    using Exists.IH by blast
  show ?case by (auto simp: C R)
next
  case (Next I \<beta>)
  have C: "\<And>v i. (v, i) \<in> sure \<pi> True \<beta> \<longleftrightarrow> eval_rt \<pi> v i \<beta> = Confirmed"
    using Next.IH by blast
  have R: "\<And>v i. (v, i) \<in> sure \<pi> False \<beta> \<longleftrightarrow> eval_rt \<pi> v i \<beta> = Refuted"
    using Next.IH by blast
  show ?case unfolding eval_rt_Next_C eval_rt_Next_R by (simp add: C R)
next
  case (Prev I \<beta>)
  have C: "\<And>v i. (v, i) \<in> sure \<pi> True \<beta> \<longleftrightarrow> eval_rt \<pi> v i \<beta> = Confirmed"
    using Prev.IH by blast
  have R: "\<And>v i. (v, i) \<in> sure \<pi> False \<beta> \<longleftrightarrow> eval_rt \<pi> v i \<beta> = Refuted"
    using Prev.IH by blast
  show ?case unfolding eval_rt_Prev_C eval_rt_Prev_R by (simp add: C R split: nat.splits)
next
  case (Since \<alpha> I \<beta>)
  have Ca: "\<And>v i. (v, i) \<in> sure \<pi> True \<alpha> \<longleftrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed"
    using Since.IH(1) by blast
  have Ra: "\<And>v i. (v, i) \<in> sure \<pi> False \<alpha> \<longleftrightarrow> eval_rt \<pi> v i \<alpha> = Refuted"
    using Since.IH(1) by blast
  have Cb: "\<And>v i. (v, i) \<in> sure \<pi> True \<beta> \<longleftrightarrow> eval_rt \<pi> v i \<beta> = Confirmed"
    using Since.IH(2) by blast
  have Rb: "\<And>v i. (v, i) \<in> sure \<pi> False \<beta> \<longleftrightarrow> eval_rt \<pi> v i \<beta> = Refuted"
    using Since.IH(2) by blast
  show ?case unfolding eval_rt_Since_C eval_rt_Since_R by (simp add: Ca Ra Cb Rb)
next
  case (Until \<alpha> I \<beta>)
  have Ca: "\<And>v i. (v, i) \<in> sure \<pi> True \<alpha> \<longleftrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed"
    using Until.IH(1) by blast
  have Ra: "\<And>v i. (v, i) \<in> sure \<pi> False \<alpha> \<longleftrightarrow> eval_rt \<pi> v i \<alpha> = Refuted"
    using Until.IH(1) by blast
  have Cb: "\<And>v i. (v, i) \<in> sure \<pi> True \<beta> \<longleftrightarrow> eval_rt \<pi> v i \<beta> = Confirmed"
    using Until.IH(2) by blast
  have Rb: "\<And>v i. (v, i) \<in> sure \<pi> False \<beta> \<longleftrightarrow> eval_rt \<pi> v i \<beta> = Refuted"
    using Until.IH(2) by blast
  show ?case unfolding eval_rt_Until_C eval_rt_Until_R by (simp add: Ca Ra Cb Rb)
next
  case (NegSince \<alpha> I \<beta>)
  have Ca: "\<And>v i. (v, i) \<in> sure \<pi> True \<alpha> \<longleftrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed"
    using NegSince.IH(1) by blast
  have Ra: "\<And>v i. (v, i) \<in> sure \<pi> False \<alpha> \<longleftrightarrow> eval_rt \<pi> v i \<alpha> = Refuted"
    using NegSince.IH(1) by blast
  have Cb: "\<And>v i. (v, i) \<in> sure \<pi> True \<beta> \<longleftrightarrow> eval_rt \<pi> v i \<beta> = Confirmed"
    using NegSince.IH(2) by blast
  have Rb: "\<And>v i. (v, i) \<in> sure \<pi> False \<beta> \<longleftrightarrow> eval_rt \<pi> v i \<beta> = Refuted"
    using NegSince.IH(2) by blast
  show ?case unfolding eval_rt_NegSince_C eval_rt_NegSince_R by (simp add: Ca Ra Cb Rb)
next
  case (NegUntil \<alpha> I \<beta>)
  have Ca: "\<And>v i. (v, i) \<in> sure \<pi> True \<alpha> \<longleftrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed"
    using NegUntil.IH(1) by blast
  have Ra: "\<And>v i. (v, i) \<in> sure \<pi> False \<alpha> \<longleftrightarrow> eval_rt \<pi> v i \<alpha> = Refuted"
    using NegUntil.IH(1) by blast
  have Cb: "\<And>v i. (v, i) \<in> sure \<pi> True \<beta> \<longleftrightarrow> eval_rt \<pi> v i \<beta> = Confirmed"
    using NegUntil.IH(2) by blast
  have Rb: "\<And>v i. (v, i) \<in> sure \<pi> False \<beta> \<longleftrightarrow> eval_rt \<pi> v i \<beta> = Refuted"
    using NegUntil.IH(2) by blast
  show ?case unfolding eval_rt_NegUntil_C eval_rt_NegUntil_R by (simp add: Ca Ra Cb Rb)
qed

corollary sure_settled_S_ev: "sure_settled \<pi> = S_ev \<pi>"
proof (intro ext set_eqI)
  fix \<alpha> and p :: "event_data list \<times> nat"
  obtain v i where vi: "p = (v, i)" by (cases p)
  show "p \<in> sure_settled \<pi> \<alpha> \<longleftrightarrow> p \<in> S_ev \<pi> \<alpha>"
    unfolding vi sure_settled_def using sure_eval_rt[of v i \<pi> \<alpha>]
    by (auto simp: value3_not_Open)
qed

corollary sure_settled_reports: "ooomon_rt (sure_settled \<pi>) \<pi> v i \<alpha> \<longleftrightarrow> (v, i) \<in> sure \<pi> True \<alpha>"
  unfolding sure_settled_S_ev S_ev_adequate using sure_eval_rt[of v i \<pi> \<alpha>] by blast

text \<open>S_ev settles exactly the pairs the semantics under it reports and the pairs the evaluator
  refutes.  Written with the two sets, S_ev is the union of what the semantics under it reports and
  the surely false pairs.\<close>

theorem S_ev_reported:
  "(v, i) \<in> S_ev \<pi> \<alpha> \<longleftrightarrow> ooomon_rt (S_ev \<pi>) \<pi> v i \<alpha> \<or> eval_rt \<pi> v i \<alpha> = Refuted"
  by (auto simp: S_ev_adequate value3_not_Open)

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

section \<open>Optimality needs the restriction to decided pairs\<close>

text \<open>The separating trace has one time-point with time-stamp 0, which carries the fact r(0).  The
  fact p(0) is settled there and absent, while q(0) is open.\<close>

lift_definition gap_rt :: "(Formula.name \<times> event_data list) rtrace" is
  "([({(STR ''r'', [EInt 0])}, Some 0)], {((STR ''p'', [EInt 0]), 0)})"
  by auto

lemma r\<Gamma>_gap: "r\<Gamma> gap_rt i = (if i = 0 then {(STR ''r'', [EInt 0])} else {})"
  by transfer auto

lemma rsettled_gap: "rsettled gap_rt = {((STR ''p'', [EInt 0]), 0)}"
  by transfer simp

abbreviation gap_q :: tra where "gap_q \<equiv> Pred (STR ''q'') [Formula.Var 0]"
abbreviation gap_r :: tra where "gap_r \<equiv> Pred (STR ''r'') [Formula.Var 0]"
abbreviation gap_contra :: tra where "gap_contra \<equiv> AntiJoin gap_q gap_q"
abbreviation gap_guard :: tra where "gap_guard \<equiv> AntiJoin gap_r gap_contra"

text \<open>Every completion refutes the conjunction of q(x) with its negation at x = 0, but the
  evaluator leaves it open, because both arguments are open.  Seeing the refutation takes a case
  split on q(0).  The notion that adds this one pair to S_ev is valid, and under it the semantics
  reports r(x) without the conjunction, which it does not report under S_ev.\<close>

definition gap_T :: "event_data settled" where
  "gap_T \<alpha> = S_ev gap_rt \<alpha> \<union> (if \<alpha> = gap_contra then {([EInt 0], 0)} else {})"

theorem gap_T_valid: "valid_rt gap_rt gap_T"
proof (rule valid_rt_join[where K = "{()}" and S = "\<lambda>_. S_ev gap_rt"])
  show "\<And>k. k \<in> {()} \<Longrightarrow> valid_rt gap_rt (S_ev gap_rt)" by (rule S_ev_valid)
  show "\<And>k \<beta>. k \<in> {()} \<Longrightarrow> S_ev gap_rt \<beta> \<subseteq> gap_T \<beta>" unfolding gap_T_def by blast
  show "\<And>\<beta>. gap_T \<beta> \<subseteq> (\<Union>k\<in>{()}. complete_at gap_rt (S_ev gap_rt) \<beta>)"
  proof
    fix \<beta> p assume p: "p \<in> gap_T \<beta>"
    show "p \<in> (\<Union>k\<in>{()}. complete_at gap_rt (S_ev gap_rt) \<beta>)"
    proof (cases "p \<in> S_ev gap_rt \<beta>")
      case True
      hence "p \<in> complete_at gap_rt (S_ev gap_rt) \<beta>" using S_ev_valid unfolding valid_rt_def by blast
      thus ?thesis by simp
    next
      case False
      hence b: "\<beta> = gap_contra" and pv: "p = ([EInt 0], 0)"
        using p unfolding gap_T_def by (auto split: if_splits)
      have "([EInt 0], 0) \<in> complete_at gap_rt (S_ev gap_rt) gap_contra"
        by (rule complete_atI) (simp add: ooosat_def)
      thus ?thesis using b pv by simp
    qed
  qed
qed

lemma gap_T_reports: "ooomon_rt gap_T gap_rt [EInt 0] 0 gap_guard"
  by (simp add: gap_T_def r\<Gamma>_gap)

lemma S_ev_misses_guard: "\<not> ooomon_rt (S_ev gap_rt) gap_rt [EInt 0] 0 gap_guard"
  unfolding S_ev_adequate by (simp add: r\<Gamma>_gap rsettled_gap)

theorem case_split_beyond_S_ev:
  "valid_rt gap_rt gap_T \<and> ooomon_rt gap_T gap_rt [EInt 0] 0 gap_guard \<and>
   \<not> ooomon_rt (S_ev gap_rt) gap_rt [EInt 0] 0 gap_guard"
  using gap_T_valid gap_T_reports S_ev_misses_guard by blast

end
