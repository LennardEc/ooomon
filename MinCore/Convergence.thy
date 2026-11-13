theory Convergence
  imports Persistence Watermark
begin

text \<open>If the facts of every time-point are eventually settled and its time-stamp eventually known,
  then S_ev eventually settles every pair of a formula with bounded future windows, and the verdict
  the semantics reports under S_ev is then the truth in the complete trace the data come from.  A
  pair of such a formula depends on finitely many time-points, its horizon, and the evaluator
  decides it once they are all complete and dated.\<close>

section \<open>Bounded future\<close>

primrec bounded_future :: "tra \<Rightarrow> bool" where
  "bounded_future (Pred r ts) = True"
| "bounded_future (ExtendEq \<alpha> x t) = bounded_future \<alpha>"
| "bounded_future (FilterEq \<alpha> n t1 t2) = bounded_future \<alpha>"
| "bounded_future (Equality t1 t2) = True"
| "bounded_future (tra.Union \<alpha> \<beta>) = (bounded_future \<alpha> \<and> bounded_future \<beta>)"
| "bounded_future (Join \<alpha> \<beta>) = (bounded_future \<alpha> \<and> bounded_future \<beta>)"
| "bounded_future (AntiJoin \<alpha> \<beta>) = (bounded_future \<alpha> \<and> bounded_future \<beta>)"
| "bounded_future (Exists \<alpha>) = bounded_future \<alpha>"
| "bounded_future (Next I \<beta>) = bounded_future \<beta>"
| "bounded_future (Prev I \<beta>) = bounded_future \<beta>"
| "bounded_future (Since \<alpha> I \<beta>) = (bounded_future \<alpha> \<and> bounded_future \<beta>)"
| "bounded_future (Until \<alpha> I \<beta>) = (right I \<noteq> \<infinity> \<and> bounded_future \<alpha> \<and> bounded_future \<beta>)"
| "bounded_future (NegSince \<alpha> I \<beta>) = (bounded_future \<alpha> \<and> bounded_future \<beta>)"
| "bounded_future (NegUntil \<alpha> I \<beta>) = (right I \<noteq> \<infinity> \<and> bounded_future \<alpha> \<and> bounded_future \<beta>)"

text \<open>These are the formulas whose translation has bounded future in the sense of MFODL.\<close>

lemma bounded_future_iff: "bounded_future \<alpha> \<longleftrightarrow> Formula.future_bounded (mfotl_of_tra \<alpha>)"
proof (induction \<alpha>)
  case (FilterEq \<alpha> n t1 t2)
  thus ?case by (cases n) simp_all
qed auto

section \<open>The horizon\<close>

text \<open>The first time-point whose time-stamp lies beyond a bounded future window opened at
  @{term i}.\<close>

definition fut_end :: "'a trace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> nat" where
  "fut_end \<sigma> I i = (LEAST k. i \<le> k \<and> right I < enat (\<tau> \<sigma> k - \<tau> \<sigma> i))"

lemma fut_end:
  assumes "right I \<noteq> \<infinity>"
  shows "i \<le> fut_end \<sigma> I i \<and> right I < enat (\<tau> \<sigma> (fut_end \<sigma> I i) - \<tau> \<sigma> i)"
proof -
  obtain b where b: "right I = enat b" using assms by (cases "right I") auto
  obtain k where k: "i \<le> k" "\<tau> \<sigma> i + Suc b \<le> \<tau> \<sigma> k"
    using ex_le_\<tau>[of i "\<tau> \<sigma> i + Suc b" \<sigma>] by blast
  have "b < \<tau> \<sigma> k - \<tau> \<sigma> i" using k(2) by linarith
  hence "i \<le> k \<and> right I < enat (\<tau> \<sigma> k - \<tau> \<sigma> i)" using k(1) b by simp
  thus ?thesis unfolding fut_end_def by (rule LeastI)
qed

text \<open>The horizon of a pair is the last time-point the evaluator may read to decide it.\<close>

primrec hz :: "'a trace \<Rightarrow> tra \<Rightarrow> nat \<Rightarrow> nat" where
  "hz \<sigma> (Pred r ts) i = i"
| "hz \<sigma> (ExtendEq \<alpha> x t) i = hz \<sigma> \<alpha> i"
| "hz \<sigma> (FilterEq \<alpha> n t1 t2) i = hz \<sigma> \<alpha> i"
| "hz \<sigma> (Equality t1 t2) i = i"
| "hz \<sigma> (tra.Union \<alpha> \<beta>) i = max (hz \<sigma> \<alpha> i) (hz \<sigma> \<beta> i)"
| "hz \<sigma> (Join \<alpha> \<beta>) i = max (hz \<sigma> \<alpha> i) (hz \<sigma> \<beta> i)"
| "hz \<sigma> (AntiJoin \<alpha> \<beta>) i = max (hz \<sigma> \<alpha> i) (hz \<sigma> \<beta> i)"
| "hz \<sigma> (Exists \<alpha>) i = hz \<sigma> \<alpha> i"
| "hz \<sigma> (Next I \<beta>) i = hz \<sigma> \<beta> (Suc i)"
| "hz \<sigma> (Prev I \<beta>) i = max i (hz \<sigma> \<beta> (i - 1))"
| "hz \<sigma> (Since \<alpha> I \<beta>) i = Max ((\<lambda>j. max (hz \<sigma> \<alpha> j) (hz \<sigma> \<beta> j)) ` {..i})"
| "hz \<sigma> (Until \<alpha> I \<beta>) i =
     Max (insert i ((\<lambda>j. max (hz \<sigma> \<alpha> j) (hz \<sigma> \<beta> j)) ` {i..fut_end \<sigma> I i}))"
| "hz \<sigma> (NegSince \<alpha> I \<beta>) i = Max ((\<lambda>j. max (hz \<sigma> \<alpha> j) (hz \<sigma> \<beta> j)) ` {..i})"
| "hz \<sigma> (NegUntil \<alpha> I \<beta>) i =
     Max (insert i ((\<lambda>j. max (hz \<sigma> \<alpha> j) (hz \<sigma> \<beta> j)) ` {i..fut_end \<sigma> I i}))"

lemma le_Max_window:
  assumes "finite A" and "j \<in> A"
  shows "f j \<le> Max ((\<lambda>j. max (f j) (g j)) ` A) \<and> g j \<le> Max ((\<lambda>j. max (f j) (g j)) ` A)"
proof -
  have "max (f j) (g j) \<le> Max ((\<lambda>j. max (f j) (g j)) ` A)" by (rule Max_ge) (use assms in auto)
  thus ?thesis by simp
qed

lemma le_Max_window':
  assumes "finite A" and "j \<in> A"
  shows "f j \<le> Max (insert i ((\<lambda>j. max (f j) (g j)) ` A)) \<and>
         g j \<le> Max (insert i ((\<lambda>j. max (f j) (g j)) ` A))"
proof -
  have "max (f j) (g j) \<le> Max (insert i ((\<lambda>j. max (f j) (g j)) ` A))"
    by (rule Max_ge) (use assms in auto)
  thus ?thesis by simp
qed

lemma hz_ge: "i \<le> hz \<sigma> \<alpha> i"
proof (induction \<alpha> arbitrary: i)
  case (Next I \<beta>)
  show ?case using Next.IH[of "Suc i"] by simp
next
  case (Since \<alpha> I \<beta>)
  have "hz \<sigma> \<alpha> i \<le> hz \<sigma> (Since \<alpha> I \<beta>) i"
    unfolding hz.simps by (rule conjunct1[OF le_Max_window]) auto
  thus ?case using Since.IH(1)[of i] by linarith
next
  case (NegSince \<alpha> I \<beta>)
  have "hz \<sigma> \<alpha> i \<le> hz \<sigma> (NegSince \<alpha> I \<beta>) i"
    unfolding hz.simps by (rule conjunct1[OF le_Max_window]) auto
  thus ?case using NegSince.IH(1)[of i] by linarith
next
  case (Until \<alpha> I \<beta>)
  have "i \<le> Max (insert i ((\<lambda>j. max (hz \<sigma> \<alpha> j) (hz \<sigma> \<beta> j)) ` {i..fut_end \<sigma> I i}))"
    by (rule Max_ge) auto
  thus ?case by simp
next
  case (NegUntil \<alpha> I \<beta>)
  have "i \<le> Max (insert i ((\<lambda>j. max (hz \<sigma> \<alpha> j) (hz \<sigma> \<beta> j)) ` {i..fut_end \<sigma> I i}))"
    by (rule Max_ge) auto
  thus ?case by simp
qed (auto simp: le_max_iff_disj)

section \<open>Complete and dated prefixes\<close>

definition complete_upto :: "'a rtrace \<Rightarrow> nat \<Rightarrow> bool" where
  "complete_upto \<pi> h \<longleftrightarrow> (\<forall>k \<le> h. tp_complete \<pi> k \<and> r\<tau> \<pi> k \<noteq> None)"

lemma complete_upto_mono: "complete_upto \<pi> h \<Longrightarrow> h' \<le> h \<Longrightarrow> complete_upto \<pi> h'"
  unfolding complete_upto_def by auto

lemma complete_upto_tp: "complete_upto \<pi> h \<Longrightarrow> k \<le> h \<Longrightarrow> tp_complete \<pi> k"
  unfolding complete_upto_def by auto

lemma complete_upto_dated: "complete_upto \<pi> h \<Longrightarrow> k \<le> h \<Longrightarrow> r\<tau> \<pi> k \<noteq> None"
  unfolding complete_upto_def by auto

text \<open>Between dated time-points a window is certain exactly when its candidate is reachable.\<close>

lemma pbox_iff_nreach_past:
  assumes "r\<tau> \<pi> i \<noteq> None" and "r\<tau> \<pi> j \<noteq> None" and "j \<le> i"
  shows "pbox \<pi> I i j \<longleftrightarrow> j \<in> nreach_past \<pi> I i"
proof -
  obtain a b where a: "r\<tau> \<pi> i = Some a" and b: "r\<tau> \<pi> j = Some b" using assms(1,2) by auto
  show ?thesis using pbox_dated[OF a b] nreach_past_dated[OF a b assms(3)] by simp
qed

lemma fbox_iff_nreach:
  assumes "r\<tau> \<pi> i \<noteq> None" and "r\<tau> \<pi> j \<noteq> None" and "i \<le> j"
  shows "fbox \<pi> I i j \<longleftrightarrow> j \<in> nreach \<pi> I i"
proof -
  obtain a b where a: "r\<tau> \<pi> i = Some a" and b: "r\<tau> \<pi> j = Some b" using assms(1,2) by auto
  show ?thesis using fbox_dated[OF a b] nreach_dated[OF a b assms(3)] by simp
qed

text \<open>Once the end of a bounded future window is dated, every reachable candidate lies before it.\<close>

lemma nreach_before_fut_end:
  assumes emb: "rembed \<pi> \<sigma>" and r: "right I \<noteq> \<infinity>"
      and ti: "r\<tau> \<pi> i \<noteq> None" and te: "r\<tau> \<pi> (fut_end \<sigma> I i) \<noteq> None"
      and j: "j \<in> nreach \<pi> I i"
  shows "j < fut_end \<sigma> I i"
proof (rule ccontr)
  let ?e = "fut_end \<sigma> I i"
  assume "\<not> j < ?e"
  hence ej: "?e \<le> j" by simp
  have fe: "right I < enat (\<tau> \<sigma> ?e - \<tau> \<sigma> i)" using fut_end[OF r] by blast
  obtain a where a: "r\<tau> \<pi> i = Some a" using ti by auto
  obtain u where u: "r\<tau> \<pi> ?e = Some u" using te by auto
  have a': "\<tau> \<sigma> i = a" by (rule r\<tau>_rembed[OF a emb])
  have u': "\<tau> \<sigma> ?e = u" by (rule r\<tau>_rembed[OF u emb])
  have lo_i: "rlower \<pi> i = a" by (rule rlower_eq_known[OF a])
  have up_i: "rupper \<pi> i = enat a" by (rule rupper_eq_known[OF a])
  have lo_j: "u \<le> rlower \<pi> j" by (rule rlower_ge_dated[OF u ej])
  have "all_gaps \<pi> j i (\<lambda>d. \<not> mem d I)"
    unfolding all_gaps_def
  proof (rule disjI2, intro allI impI)
    fix t t'
    assume t: "rlower \<pi> j \<le> t" and "enat t \<le> rupper \<pi> j"
       and t'1: "rlower \<pi> i \<le> t'" and t'2: "enat t' \<le> rupper \<pi> i"
    have t': "t' = a" using t'1 t'2 unfolding lo_i up_i by simp
    have "u \<le> t" using lo_j t by (rule order_trans)
    hence "\<tau> \<sigma> ?e - \<tau> \<sigma> i \<le> t - t'" unfolding a' u' t' by (rule diff_le_mono)
    hence "enat (\<tau> \<sigma> ?e - \<tau> \<sigma> i) \<le> enat (t - t')" by simp
    with fe have "right I < enat (t - t')" by (rule less_le_trans)
    thus "\<not> mem (t - t') I" by auto
  qed
  thus False using j ej unfolding nreach_def by simp
qed

section \<open>Decided once the horizon is complete\<close>

theorem complete_upto_decided:
  assumes emb: "rembed \<pi> \<sigma>"
  shows "bounded_future \<alpha> \<Longrightarrow> complete_upto \<pi> (hz \<sigma> \<alpha> i) \<Longrightarrow> eval_rt \<pi> v i \<alpha> \<noteq> Open"
proof (induction \<alpha> arbitrary: v i)
  case (Pred r ts)
  have "tp_complete \<pi> i" by (rule complete_upto_tp[OF Pred.prems(2)]) simp
  thus ?case unfolding tp_complete_def by simp
next
  case (ExtendEq \<alpha> x t)
  have "eval_rt \<pi> v i \<alpha> \<noteq> Open" by (rule ExtendEq.IH) (use ExtendEq.prems in simp_all)
  thus ?case by simp
next
  case (FilterEq \<alpha> n t1 t2)
  have "eval_rt \<pi> v i \<alpha> \<noteq> Open" by (rule FilterEq.IH) (use FilterEq.prems in simp_all)
  thus ?case by simp
next
  case (Equality t1 t2)
  have "r\<tau> \<pi> i \<noteq> None" by (rule complete_upto_dated[OF Equality.prems(2)]) simp
  hence "known \<pi> i" by (rule dated_known)
  thus ?case by simp
next
  case (Union \<alpha> \<beta>)
  have u: "complete_upto \<pi> (max (hz \<sigma> \<alpha> i) (hz \<sigma> \<beta> i))" using Union.prems(2) by simp
  have a: "eval_rt \<pi> v i \<alpha> \<noteq> Open"
    by (rule Union.IH(1)) (use Union.prems(1) complete_upto_mono[OF u] in auto)
  have b: "eval_rt \<pi> v i \<beta> \<noteq> Open"
    by (rule Union.IH(2)) (use Union.prems(1) complete_upto_mono[OF u] in auto)
  show ?case using a b by (cases "eval_rt \<pi> v i \<alpha>"; cases "eval_rt \<pi> v i \<beta>") simp_all
next
  case (Join \<alpha> \<beta>)
  have u: "complete_upto \<pi> (max (hz \<sigma> \<alpha> i) (hz \<sigma> \<beta> i))" using Join.prems(2) by simp
  have a: "eval_rt \<pi> v i \<alpha> \<noteq> Open"
    by (rule Join.IH(1)) (use Join.prems(1) complete_upto_mono[OF u] in auto)
  have b: "eval_rt \<pi> v i \<beta> \<noteq> Open"
    by (rule Join.IH(2)) (use Join.prems(1) complete_upto_mono[OF u] in auto)
  show ?case using a b by (cases "eval_rt \<pi> v i \<alpha>"; cases "eval_rt \<pi> v i \<beta>") simp_all
next
  case (AntiJoin \<alpha> \<beta>)
  have u: "complete_upto \<pi> (max (hz \<sigma> \<alpha> i) (hz \<sigma> \<beta> i))" using AntiJoin.prems(2) by simp
  have a: "eval_rt \<pi> v i \<alpha> \<noteq> Open"
    by (rule AntiJoin.IH(1)) (use AntiJoin.prems(1) complete_upto_mono[OF u] in auto)
  have b: "eval_rt \<pi> v i \<beta> \<noteq> Open"
    by (rule AntiJoin.IH(2)) (use AntiJoin.prems(1) complete_upto_mono[OF u] in auto)
  show ?case using a b by (cases "eval_rt \<pi> v i \<alpha>"; cases "eval_rt \<pi> v i \<beta>") simp_all
next
  case (Exists \<alpha>)
  have d: "eval_rt \<pi> (z # v) i \<alpha> \<noteq> Open" for z
    by (rule Exists.IH) (use Exists.prems in simp_all)
  show ?case
  proof (cases "\<exists>z. eval_rt \<pi> (z # v) i \<alpha> = Confirmed")
    case True thus ?thesis by simp
  next
    case False
    hence "\<forall>z. eval_rt \<pi> (z # v) i \<alpha> = Refuted" using d value3_Refuted by blast
    thus ?thesis by simp
  qed
next
  case (Next I \<beta>)
  have u: "complete_upto \<pi> (hz \<sigma> \<beta> (Suc i))" using Next.prems(2) by simp
  have d: "eval_rt \<pi> v (Suc i) \<beta> \<noteq> Open"
    by (rule Next.IH) (use Next.prems(1) u in simp_all)
  have le: "Suc i \<le> hz \<sigma> \<beta> (Suc i)" by (rule hz_ge)
  have ti: "r\<tau> \<pi> i \<noteq> None" by (rule complete_upto_dated[OF u]) (use le in linarith)
  have ts: "r\<tau> \<pi> (Suc i) \<noteq> None" by (rule complete_upto_dated[OF u le])
  have w: "fbox \<pi> I i (Suc i) \<longleftrightarrow> Suc i \<in> nreach \<pi> I i"
    by (rule fbox_iff_nreach[OF ti ts]) simp
  show ?case using d w by (cases "eval_rt \<pi> v (Suc i) \<beta>") auto
next
  case (Prev I \<beta>)
  show ?case
  proof (cases i)
    case 0 thus ?thesis by simp
  next
    case (Suc j)
    have u: "complete_upto \<pi> (max (Suc j) (hz \<sigma> \<beta> j))" using Prev.prems(2) Suc by simp
    have d: "eval_rt \<pi> v j \<beta> \<noteq> Open"
      by (rule Prev.IH) (use Prev.prems(1) complete_upto_mono[OF u] in auto)
    have ti: "r\<tau> \<pi> (Suc j) \<noteq> None" by (rule complete_upto_dated[OF u]) simp
    have tj: "r\<tau> \<pi> j \<noteq> None" by (rule complete_upto_dated[OF u]) simp
    have w: "pbox \<pi> I (Suc j) j \<longleftrightarrow> j \<in> nreach_past \<pi> I (Suc j)"
      by (rule pbox_iff_nreach_past[OF ti tj]) simp
    show ?thesis using d w Suc by (cases "eval_rt \<pi> v j \<beta>") auto
  qed
next
  case (Since \<alpha> I \<beta>)
  have u: "complete_upto \<pi> (hz \<sigma> (Since \<alpha> I \<beta>) i)" by (rule Since.prems(2))
  have bf: "bounded_future \<alpha>" "bounded_future \<beta>" using Since.prems(1) by simp_all
  have hk: "hz \<sigma> \<alpha> k \<le> hz \<sigma> (Since \<alpha> I \<beta>) i \<and> hz \<sigma> \<beta> k \<le> hz \<sigma> (Since \<alpha> I \<beta>) i"
    if "k \<le> i" for k
    unfolding hz.simps by (rule le_Max_window) (use that in auto)
  have da: "eval_rt \<pi> v k \<alpha> \<noteq> Open" if "k \<le> i" for k
    by (rule Since.IH(1)[OF bf(1)], rule complete_upto_mono[OF u]) (use hk[OF that] in blast)
  have db: "eval_rt \<pi> v k \<beta> \<noteq> Open" if "k \<le> i" for k
    by (rule Since.IH(2)[OF bf(2)], rule complete_upto_mono[OF u]) (use hk[OF that] in blast)
  have dt: "r\<tau> \<pi> k \<noteq> None" if "k \<le> i" for k
    by (rule complete_upto_dated[OF u]) (use that hz_ge[of i \<sigma> "Since \<alpha> I \<beta>"] in linarith)
  show ?case
  proof (cases "eval_rt \<pi> v i (Since \<alpha> I \<beta>) = Confirmed")
    case True thus ?thesis by simp
  next
    case False
    hence nc: "\<not> (\<exists>j\<le>i. pbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
                 (\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed))"
      unfolding eval_rt_Since_C by blast
    have "eval_rt \<pi> v i (Since \<alpha> I \<beta>) = Refuted"
      unfolding eval_rt_Since_R
    proof
      fix j assume j: "j \<in> nreach_past \<pi> I i"
      have ji: "j \<le> i" using j unfolding nreach_past_def by simp
      have pb: "pbox \<pi> I i j" using pbox_iff_nreach_past[OF dt[of i] dt[OF ji] ji] j by simp
      show "eval_rt \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted)"
      proof (cases "eval_rt \<pi> v j \<beta> = Confirmed")
        case False thus ?thesis using db[OF ji] value3_Refuted by blast
      next
        case True
        then obtain k where k: "k \<in> {j<..i}" and nk: "eval_rt \<pi> v k \<alpha> \<noteq> Confirmed"
          using nc ji pb by blast
        have "eval_rt \<pi> v k \<alpha> = Refuted" using da[of k] k nk value3_Refuted by auto
        thus ?thesis using k by blast
      qed
    qed
    thus ?thesis by simp
  qed
next
  case (NegSince \<alpha> I \<beta>)
  have u: "complete_upto \<pi> (hz \<sigma> (NegSince \<alpha> I \<beta>) i)" by (rule NegSince.prems(2))
  have bf: "bounded_future \<alpha>" "bounded_future \<beta>" using NegSince.prems(1) by simp_all
  have hk: "hz \<sigma> \<alpha> k \<le> hz \<sigma> (NegSince \<alpha> I \<beta>) i \<and> hz \<sigma> \<beta> k \<le> hz \<sigma> (NegSince \<alpha> I \<beta>) i"
    if "k \<le> i" for k
    unfolding hz.simps by (rule le_Max_window) (use that in auto)
  have da: "eval_rt \<pi> v k \<alpha> \<noteq> Open" if "k \<le> i" for k
    by (rule NegSince.IH(1)[OF bf(1)], rule complete_upto_mono[OF u]) (use hk[OF that] in blast)
  have db: "eval_rt \<pi> v k \<beta> \<noteq> Open" if "k \<le> i" for k
    by (rule NegSince.IH(2)[OF bf(2)], rule complete_upto_mono[OF u]) (use hk[OF that] in blast)
  have dt: "r\<tau> \<pi> k \<noteq> None" if "k \<le> i" for k
    by (rule complete_upto_dated[OF u]) (use that hz_ge[of i \<sigma> "NegSince \<alpha> I \<beta>"] in linarith)
  show ?case
  proof (cases "eval_rt \<pi> v i (NegSince \<alpha> I \<beta>) = Confirmed")
    case True thus ?thesis by simp
  next
    case False
    hence nc: "\<not> (\<exists>j\<le>i. pbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
                 (\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted))"
      unfolding eval_rt_NegSince_C by blast
    have "eval_rt \<pi> v i (NegSince \<alpha> I \<beta>) = Refuted"
      unfolding eval_rt_NegSince_R
    proof
      fix j assume j: "j \<in> nreach_past \<pi> I i"
      have ji: "j \<le> i" using j unfolding nreach_past_def by simp
      have pb: "pbox \<pi> I i j" using pbox_iff_nreach_past[OF dt[of i] dt[OF ji] ji] j by simp
      show "eval_rt \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed)"
      proof (cases "eval_rt \<pi> v j \<beta> = Confirmed")
        case False thus ?thesis using db[OF ji] value3_Refuted by blast
      next
        case True
        then obtain k where k: "k \<in> {j<..i}" and nk: "eval_rt \<pi> v k \<alpha> \<noteq> Refuted"
          using nc ji pb by blast
        have "eval_rt \<pi> v k \<alpha> = Confirmed" using da[of k] k nk value3_Confirmed by auto
        thus ?thesis using k by blast
      qed
    qed
    thus ?thesis by simp
  qed
next
  case (Until \<alpha> I \<beta>)
  let ?e = "fut_end \<sigma> I i"
  have u: "complete_upto \<pi> (hz \<sigma> (Until \<alpha> I \<beta>) i)" by (rule Until.prems(2))
  have r: "right I \<noteq> \<infinity>" and bf: "bounded_future \<alpha>" "bounded_future \<beta>"
    using Until.prems(1) by simp_all
  have ie: "i \<le> ?e" using fut_end[OF r] by blast
  have hk: "hz \<sigma> \<alpha> k \<le> hz \<sigma> (Until \<alpha> I \<beta>) i \<and> hz \<sigma> \<beta> k \<le> hz \<sigma> (Until \<alpha> I \<beta>) i"
    if "i \<le> k" "k \<le> ?e" for k
    unfolding hz.simps by (rule le_Max_window') (use that in auto)
  have da: "eval_rt \<pi> v k \<alpha> \<noteq> Open" if "i \<le> k" "k \<le> ?e" for k
    by (rule Until.IH(1)[OF bf(1)], rule complete_upto_mono[OF u]) (use hk[OF that] in blast)
  have db: "eval_rt \<pi> v k \<beta> \<noteq> Open" if "i \<le> k" "k \<le> ?e" for k
    by (rule Until.IH(2)[OF bf(2)], rule complete_upto_mono[OF u]) (use hk[OF that] in blast)
  have eh: "?e \<le> hz \<sigma> (Until \<alpha> I \<beta>) i"
    using hz_ge[of ?e \<sigma> \<alpha>] hk[OF ie order_refl] by linarith
  have dt: "r\<tau> \<pi> k \<noteq> None" if "k \<le> ?e" for k
    by (rule complete_upto_dated[OF u]) (use that eh in linarith)
  have reach: "j < ?e" if "j \<in> nreach \<pi> I i" for j
    by (rule nreach_before_fut_end[OF emb r dt[OF ie] dt[OF order_refl] that])
  show ?case
  proof (cases "eval_rt \<pi> v i (Until \<alpha> I \<beta>) = Confirmed")
    case True thus ?thesis by simp
  next
    case False
    hence nc: "\<not> (\<exists>j\<ge>i. fbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
                 (\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed))"
      unfolding eval_rt_Until_C by blast
    have "eval_rt \<pi> v i (Until \<alpha> I \<beta>) = Refuted"
      unfolding eval_rt_Until_R
    proof
      fix j assume j: "j \<in> nreach \<pi> I i"
      have ij: "i \<le> j" using j unfolding nreach_def by simp
      have je: "j < ?e" by (rule reach[OF j])
      have tj: "r\<tau> \<pi> j \<noteq> None" using dt je by simp
      have fb: "fbox \<pi> I i j" using fbox_iff_nreach[OF dt[OF ie] tj ij] j by simp
      show "eval_rt \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted)"
      proof (cases "eval_rt \<pi> v j \<beta> = Confirmed")
        case False thus ?thesis using db[of j] ij je value3_Refuted by auto
      next
        case True
        then obtain k where k: "k \<in> {i..<j}" and nk: "eval_rt \<pi> v k \<alpha> \<noteq> Confirmed"
          using nc ij fb by blast
        have "eval_rt \<pi> v k \<alpha> = Refuted" using da[of k] k je nk value3_Refuted by auto
        thus ?thesis using k by blast
      qed
    qed
    thus ?thesis by simp
  qed
next
  case (NegUntil \<alpha> I \<beta>)
  let ?e = "fut_end \<sigma> I i"
  have u: "complete_upto \<pi> (hz \<sigma> (NegUntil \<alpha> I \<beta>) i)" by (rule NegUntil.prems(2))
  have r: "right I \<noteq> \<infinity>" and bf: "bounded_future \<alpha>" "bounded_future \<beta>"
    using NegUntil.prems(1) by simp_all
  have ie: "i \<le> ?e" using fut_end[OF r] by blast
  have hk: "hz \<sigma> \<alpha> k \<le> hz \<sigma> (NegUntil \<alpha> I \<beta>) i \<and> hz \<sigma> \<beta> k \<le> hz \<sigma> (NegUntil \<alpha> I \<beta>) i"
    if "i \<le> k" "k \<le> ?e" for k
    unfolding hz.simps by (rule le_Max_window') (use that in auto)
  have da: "eval_rt \<pi> v k \<alpha> \<noteq> Open" if "i \<le> k" "k \<le> ?e" for k
    by (rule NegUntil.IH(1)[OF bf(1)], rule complete_upto_mono[OF u]) (use hk[OF that] in blast)
  have db: "eval_rt \<pi> v k \<beta> \<noteq> Open" if "i \<le> k" "k \<le> ?e" for k
    by (rule NegUntil.IH(2)[OF bf(2)], rule complete_upto_mono[OF u]) (use hk[OF that] in blast)
  have eh: "?e \<le> hz \<sigma> (NegUntil \<alpha> I \<beta>) i"
    using hz_ge[of ?e \<sigma> \<alpha>] hk[OF ie order_refl] by linarith
  have dt: "r\<tau> \<pi> k \<noteq> None" if "k \<le> ?e" for k
    by (rule complete_upto_dated[OF u]) (use that eh in linarith)
  have reach: "j < ?e" if "j \<in> nreach \<pi> I i" for j
    by (rule nreach_before_fut_end[OF emb r dt[OF ie] dt[OF order_refl] that])
  show ?case
  proof (cases "eval_rt \<pi> v i (NegUntil \<alpha> I \<beta>) = Confirmed")
    case True thus ?thesis by simp
  next
    case False
    hence nc: "\<not> (\<exists>j\<ge>i. fbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
                 (\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted))"
      unfolding eval_rt_NegUntil_C by blast
    have "eval_rt \<pi> v i (NegUntil \<alpha> I \<beta>) = Refuted"
      unfolding eval_rt_NegUntil_R
    proof
      fix j assume j: "j \<in> nreach \<pi> I i"
      have ij: "i \<le> j" using j unfolding nreach_def by simp
      have je: "j < ?e" by (rule reach[OF j])
      have tj: "r\<tau> \<pi> j \<noteq> None" using dt je by simp
      have fb: "fbox \<pi> I i j" using fbox_iff_nreach[OF dt[OF ie] tj ij] j by simp
      show "eval_rt \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed)"
      proof (cases "eval_rt \<pi> v j \<beta> = Confirmed")
        case False thus ?thesis using db[of j] ij je value3_Refuted by auto
      next
        case True
        then obtain k where k: "k \<in> {i..<j}" and nk: "eval_rt \<pi> v k \<alpha> \<noteq> Refuted"
          using nc ij fb by blast
        have "eval_rt \<pi> v k \<alpha> = Confirmed" using da[of k] k je nk value3_Confirmed by auto
        thus ?thesis using k by blast
      qed
    qed
    thus ?thesis by simp
  qed
qed

section \<open>Convergence along growing prefixes\<close>

text \<open>The prefixes grow, all are prefixes of one complete trace, and every time-point eventually
  has all its facts settled and its time-stamp known.  Then for every time-point and every
  formula with bounded future windows there is a prefix from which on S_ev settles the pair at
  every valuation, and the semantics under S_ev reports it exactly when it holds.\<close>

lemma tp_complete_extends: "extends \<pi> \<pi>' \<Longrightarrow> tp_complete \<pi> k \<Longrightarrow> tp_complete \<pi>' k"
  unfolding extends_def tp_complete_def by blast

theorem S_ev_converges:
  fixes \<pi>s :: "nat \<Rightarrow> (Formula.name \<times> event_data list) rtrace"
  assumes emb: "\<And>n. rembed (\<pi>s n) \<sigma>"
      and grow: "\<And>n. extends (\<pi>s n) (\<pi>s (Suc n))"
      and facts: "\<And>k. \<exists>n. tp_complete (\<pi>s n) k"
      and stamps: "\<And>k. \<exists>n. r\<tau> (\<pi>s n) k \<noteq> None"
      and bf: "bounded_future \<alpha>"
  shows "\<exists>n. \<forall>m \<ge> n. \<forall>v. (v, i) \<in> S_ev (\<pi>s m) \<alpha> \<and>
           (ooomon_rt (S_ev (\<pi>s m)) (\<pi>s m) v i \<alpha> \<longleftrightarrow> ooosat \<sigma> v i \<alpha>)"
proof -
  have chain: "extends (\<pi>s n) (\<pi>s m)" if "n \<le> m" for n m
    using that
  proof (induction m)
    case 0 thus ?case using extends_refl by simp
  next
    case (Suc m)
    show ?case
    proof (cases "n = Suc m")
      case True thus ?thesis using extends_refl by simp
    next
      case False
      hence "n \<le> m" using Suc.prems by simp
      thus ?thesis using Suc.IH grow extends_trans by blast
    qed
  qed
  obtain F where F: "\<And>k. tp_complete (\<pi>s (F k)) k" using facts by metis
  obtain G where G: "\<And>k. r\<tau> (\<pi>s (G k)) k \<noteq> None" using stamps by metis
  define h where "h = hz \<sigma> \<alpha> i"
  define N where "N = Max (F ` {..h} \<union> G ` {..h})"
  have up: "complete_upto (\<pi>s m) h" if m: "N \<le> m" for m
    unfolding complete_upto_def
  proof (intro allI impI conjI)
    fix k assume k: "k \<le> h"
    have "F k \<le> N" unfolding N_def by (rule Max_ge) (use k in auto)
    hence "F k \<le> m" using m by linarith
    hence "extends (\<pi>s (F k)) (\<pi>s m)" by (rule chain)
    thus "tp_complete (\<pi>s m) k" using F[of k] by (rule tp_complete_extends)
    have "G k \<le> N" unfolding N_def by (rule Max_ge) (use k in auto)
    hence "G k \<le> m" using m by linarith
    hence x: "extends (\<pi>s (G k)) (\<pi>s m)" by (rule chain)
    obtain u where "r\<tau> (\<pi>s (G k)) k = Some u" using G[of k] by auto
    hence "r\<tau> (\<pi>s m) k = Some u" by (rule extends_r\<tau>[OF x])
    thus "r\<tau> (\<pi>s m) k \<noteq> None" by simp
  qed
  have "\<forall>m \<ge> N. \<forall>v. (v, i) \<in> S_ev (\<pi>s m) \<alpha> \<and>
          (ooomon_rt (S_ev (\<pi>s m)) (\<pi>s m) v i \<alpha> \<longleftrightarrow> ooosat \<sigma> v i \<alpha>)"
  proof (intro allI impI)
    fix m v assume m: "N \<le> m"
    have d: "eval_rt (\<pi>s m) v i \<alpha> \<noteq> Open"
      using complete_upto_decided[OF emb bf] up[OF m] unfolding h_def by blast
    have s: "(eval_rt (\<pi>s m) v i \<alpha> = Confirmed \<longrightarrow> ooosat \<sigma> v i \<alpha>) \<and>
             (eval_rt (\<pi>s m) v i \<alpha> = Refuted \<longrightarrow> \<not> ooosat \<sigma> v i \<alpha>)"
      by (rule eval_rt_sound[OF emb])
    show "(v, i) \<in> S_ev (\<pi>s m) \<alpha> \<and> (ooomon_rt (S_ev (\<pi>s m)) (\<pi>s m) v i \<alpha> \<longleftrightarrow> ooosat \<sigma> v i \<alpha>)"
      using d s by (cases "eval_rt (\<pi>s m) v i \<alpha>") (simp_all add: S_ev_adequate)
  qed
  thus ?thesis by blast
qed

end
