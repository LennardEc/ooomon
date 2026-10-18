theory Watermark
  imports Hierarchy "MFODL_Monitor_Optimized.Monitor"
begin

text \<open>VeriMon reports the verdicts of a formula on a trace prefix of length @{term j} for the
  time-points below its progress, and the watermark of the prefix development was derived from
  it.  On a per-time-point trace whose first @{term j} time-points are decided, progress read
  through any completion induces a coherent family.  Promising every valuation below the
  watermark at every formula instead is not valid as soon as a formula looks ahead.\<close>

section \<open>Progress as a family of time-points\<close>

definition progress_set :: "Formula.trace \<Rightarrow> nat \<Rightarrow> tra \<Rightarrow> nat set" where
  "progress_set \<sigma> j \<alpha> = {..< progress \<sigma> Map.empty (mfotl_of_tra \<alpha>) j}"

text \<open>The formulas without @{const Next}, @{const Until} and @{const NegUntil} look only at the
  present and the past.  Their progress is the length of the prefix, and a next-operator over
  such a formula lowers it by one.\<close>

primrec past_only :: "tra \<Rightarrow> bool" where
  "past_only (Pred _ _) = True"
| "past_only (ExtendEq \<alpha> _ _) = past_only \<alpha>"
| "past_only (FilterEq \<alpha> _ _ _) = past_only \<alpha>"
| "past_only (Equality _ _) = True"
| "past_only (tra.Union \<alpha> \<beta>) = (past_only \<alpha> \<and> past_only \<beta>)"
| "past_only (Join \<alpha> \<beta>) = (past_only \<alpha> \<and> past_only \<beta>)"
| "past_only (AntiJoin \<alpha> \<beta>) = (past_only \<alpha> \<and> past_only \<beta>)"
| "past_only (Exists \<alpha>) = past_only \<alpha>"
| "past_only (Next _ _) = False"
| "past_only (Prev _ \<beta>) = past_only \<beta>"
| "past_only (Since \<alpha> _ \<beta>) = (past_only \<alpha> \<and> past_only \<beta>)"
| "past_only (Until _ _ _) = False"
| "past_only (NegSince \<alpha> _ \<beta>) = (past_only \<alpha> \<and> past_only \<beta>)"
| "past_only (NegUntil _ _ _) = False"

lemma progress_past_only:
  "past_only \<alpha> \<Longrightarrow> progress \<sigma> Map.empty (mfotl_of_tra \<alpha>) j = j"
proof (induction \<alpha>)
  case (FilterEq \<alpha> n t1 t2)
  thus ?case by (cases n) simp_all
qed auto

lemma progress_set_past_only: "past_only \<alpha> \<Longrightarrow> progress_set \<sigma> j \<alpha> = {..<j}"
  by (simp add: progress_set_def progress_past_only)

lemma progress_set_Next: "past_only \<beta> \<Longrightarrow> progress_set \<sigma> j (Next I \<beta>) = {..< j - 1}"
  by (simp add: progress_set_def progress_past_only)

section \<open>Progress is coherent\<close>

text \<open>On a trace whose decided set is the prefix below @{term j}, every time-point of the prefix
  carries its time-stamp, and every completion agrees with it there.\<close>

lemma prefix_dated:
  assumes d: "cdset \<pi> = {..<j}" and k: "k < j"
  obtains u where "r\<tau> (rt_of_ctrace \<pi>) k = Some u"
proof -
  have "k \<in> cdset \<pi>" using d k by simp
  hence "c\<tau> \<pi> k \<noteq> None" by (rule cdset_c\<tau>)
  thus ?thesis using that by (auto simp: r\<tau>_rt_of_ctrace)
qed

lemma prefix_r\<tau>:
  assumes d: "cdset \<pi> = {..<j}" and emb: "rembed (rt_of_ctrace \<pi>) \<sigma>" and k: "k < j"
  shows "r\<tau> (rt_of_ctrace \<pi>) k = Some (\<tau> \<sigma> k)"
proof -
  obtain u where u: "r\<tau> (rt_of_ctrace \<pi>) k = Some u" by (rule prefix_dated[OF d k])
  have "\<tau> \<sigma> k = u" using u emb by (rule r\<tau>_rembed)
  thus ?thesis using u by simp
qed

text \<open>So progress does not depend on the completion it is read through.\<close>

lemma progress_set_completion:
  assumes d: "cdset \<pi> = {..<j}"
      and e: "rembed (rt_of_ctrace \<pi>) \<sigma>" and e': "rembed (rt_of_ctrace \<pi>) \<sigma>'"
  shows "progress_set \<sigma> j = progress_set \<sigma>' j"
proof -
  have tt: "\<forall>k<j. \<tau> \<sigma> k = \<tau> \<sigma>' k"
    using prefix_r\<tau>[OF d e] prefix_r\<tau>[OF d e'] by simp
  have "progress \<sigma> Map.empty \<phi> j = progress \<sigma>' Map.empty \<phi> j" for \<phi>
    by (rule progress_time_conv[OF tt])
  thus ?thesis unfolding progress_set_def by (simp add: fun_eq_iff)
qed

lemma rlower_ge_dated:
  assumes t: "r\<tau> \<pi> k = Some u" and kj: "k \<le> j"
  shows "u \<le> rlower \<pi> j"
proof -
  have fin: "finite (insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> j})))"
    by (simp add: Option.these_def)
  have mem: "u \<in> insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> j}))"
    using t kj by (force simp: Option.these_def)
  show ?thesis unfolding rlower_def using fin mem by (rule Max_ge)
qed

text \<open>The only operator whose condition needs an argument is the future window.  Below the
  progress of an until-formula some decided time-point of the prefix already lies beyond the
  window, so every candidate that the time-stamps still allow lies before it, inside the prefix
  and below the progress of both arguments.\<close>

lemma progress_Until_reach:
  assumes d: "cdset \<pi> = {..<j}" and emb: "rembed (rt_of_ctrace \<pi>) \<sigma>"
      and i: "i < progress \<sigma> Map.empty (Formula.Until \<phi> I \<psi>) j"
      and jr: "j' \<in> nreach (rt_of_ctrace \<pi>) I i"
  shows "j' < progress \<sigma> Map.empty \<phi> j \<and> j' < progress \<sigma> Map.empty \<psi> j \<and> j' < j"
proof -
  let ?\<pi> = "rt_of_ctrace \<pi>"
  let ?m = "min (progress \<sigma> Map.empty \<phi> j) (progress \<sigma> Map.empty \<psi> j)"
  let ?S = "{i. \<forall>k. k < j \<and> k \<le> ?m \<longrightarrow> \<tau> \<sigma> i + right I \<ge> \<tau> \<sigma> k}"
  have pU: "progress \<sigma> Map.empty (Formula.Until \<phi> I \<psi>) j = Inf ?S" by simp
  have ij: "i < j" by (rule less_le_trans[OF i progress_le])
  have "i \<notin> ?S"
  proof
    assume "i \<in> ?S"
    hence "Inf ?S \<le> i" by (rule cInf_lower) simp
    thus False using i pU by simp
  qed
  then obtain k where k: "k < j" "k \<le> ?m" and gap: "\<not> (\<tau> \<sigma> i + right I \<ge> \<tau> \<sigma> k)"
    by blast
  obtain r where r: "right I = enat r" using gap by (cases "right I") auto
  have kgt: "\<tau> \<sigma> i + r < \<tau> \<sigma> k" using gap r by simp
  have "j' < k"
  proof (rule ccontr)
    assume "\<not> j' < k"
    hence kj: "k \<le> j'" by simp
    have ti: "r\<tau> ?\<pi> i = Some (\<tau> \<sigma> i)" by (rule prefix_r\<tau>[OF d emb ij])
    have lo_i: "rlower ?\<pi> i = \<tau> \<sigma> i" by (rule rembed_rlower_eq[OF ti emb])
    have up_i: "rupper ?\<pi> i = enat (\<tau> \<sigma> i)"
      by (rule rembed_rupper_eq[OF ti emb r\<tau>_rlength]) (simp add: ti)
    have lo_j: "\<tau> \<sigma> k \<le> rlower ?\<pi> j'"
      by (rule rlower_ge_dated[OF prefix_r\<tau>[OF d emb k(1)] kj])
    have "all_gaps ?\<pi> j' i (\<lambda>d. \<not> mem d I)"
      unfolding all_gaps_def
    proof (rule disjI2, intro allI impI)
      fix t t'
      assume t: "rlower ?\<pi> j' \<le> t" and "enat t \<le> rupper ?\<pi> j'"
         and t'1: "rlower ?\<pi> i \<le> t'" and t'2: "enat t' \<le> rupper ?\<pi> i"
      have t'eq: "t' = \<tau> \<sigma> i" using t'1 t'2 unfolding lo_i up_i by simp
      have "\<tau> \<sigma> k \<le> t" using lo_j t by (rule order_trans)
      hence "r < t - t'" using kgt t'eq by arith
      thus "\<not> mem (t - t') I" using r by simp
    qed
    thus False using jr unfolding nreach_def by simp
  qed
  thus ?thesis using k by simp
qed

theorem progress_tp_coherent:
  assumes d: "cdset \<pi> = {..<j}" and emb: "rembed (rt_of_ctrace \<pi>) \<sigma>"
  shows "tp_coherent (rt_of_ctrace \<pi>) (progress_set \<sigma> j)"
proof -
  let ?\<pi> = "rt_of_ctrace \<pi>"
  define D where "D = progress_set \<sigma> j"
  have D_iff: "i \<in> D \<alpha> \<longleftrightarrow> i < progress \<sigma> Map.empty (mfotl_of_tra \<alpha>) j" for i \<alpha>
    by (simp add: D_def progress_set_def)
  have dt: "r\<tau> ?\<pi> k \<noteq> None" if "k < j" for k
    using prefix_r\<tau>[OF d emb that] by simp
  have c1: "\<forall>r ts i. i \<in> D (Pred r ts) \<longrightarrow> tp_complete ?\<pi> i"
    by (simp add: D_iff tp_complete_rt_of_ctrace d)
  have c2: "\<forall>t1 t2 i. i \<in> D (Equality t1 t2) \<longrightarrow> known ?\<pi> i"
    using dt by (auto simp: D_iff intro: dated_known)
  have c3: "\<forall>\<alpha> x t i. i \<in> D (ExtendEq \<alpha> x t) \<longrightarrow> i \<in> D \<alpha>"
    by (simp add: D_iff)
  have c4: "\<forall>\<alpha> n a b i. i \<in> D (FilterEq \<alpha> n a b) \<longrightarrow> i \<in> D \<alpha>"
  proof (intro allI impI)
    fix \<alpha> n a b i assume "i \<in> D (FilterEq \<alpha> n a b)"
    thus "i \<in> D \<alpha>" by (cases n) (simp_all add: D_iff)
  qed
  have c5: "\<forall>\<alpha> \<beta> i. i \<in> D (tra.Union \<alpha> \<beta>) \<longrightarrow> i \<in> D \<alpha> \<and> i \<in> D \<beta>"
    by (simp add: D_iff)
  have c6: "\<forall>\<alpha> \<beta> i. i \<in> D (Join \<alpha> \<beta>) \<longrightarrow> i \<in> D \<alpha> \<and> i \<in> D \<beta>"
    by (simp add: D_iff)
  have c7: "\<forall>\<alpha> \<beta> i. i \<in> D (AntiJoin \<alpha> \<beta>) \<longrightarrow> i \<in> D \<alpha> \<and> i \<in> D \<beta>"
    by (simp add: D_iff)
  have c8: "\<forall>\<alpha> i. i \<in> D (Exists \<alpha>) \<longrightarrow> i \<in> D \<alpha>"
    by (simp add: D_iff)
  have c9: "\<forall>I \<beta> i. i \<in> D (Prev I \<beta>) \<longrightarrow>
      r\<tau> ?\<pi> i \<noteq> None \<and> (\<forall>j'. i = Suc j' \<longrightarrow> r\<tau> ?\<pi> j' \<noteq> None \<and> j' \<in> D \<beta>)"
  proof (intro allI impI)
    fix I \<beta> i assume "i \<in> D (Prev I \<beta>)"
    hence i: "i < (if j = 0 then 0 else min (Suc (progress \<sigma> Map.empty (mfotl_of_tra \<beta>) j)) j)"
      by (simp add: D_iff)
    hence ij: "i < j" by (simp split: if_splits)
    show "r\<tau> ?\<pi> i \<noteq> None \<and> (\<forall>j'. i = Suc j' \<longrightarrow> r\<tau> ?\<pi> j' \<noteq> None \<and> j' \<in> D \<beta>)"
    proof (intro conjI allI impI)
      show "r\<tau> ?\<pi> i \<noteq> None" by (rule dt[OF ij])
    next
      fix j' assume s: "i = Suc j'"
      show "r\<tau> ?\<pi> j' \<noteq> None" using s ij by (intro dt) simp
      show "j' \<in> D \<beta>" using s i by (simp add: D_iff split: if_splits)
    qed
  qed
  have c10: "\<forall>I \<beta> i. i \<in> D (Next I \<beta>) \<longrightarrow>
      r\<tau> ?\<pi> i \<noteq> None \<and> r\<tau> ?\<pi> (Suc i) \<noteq> None \<and> Suc i \<in> D \<beta>"
  proof (intro allI impI)
    fix I \<beta> i assume "i \<in> D (Next I \<beta>)"
    hence "i < progress \<sigma> Map.empty (mfotl_of_tra \<beta>) j - 1" by (simp add: D_iff)
    hence i: "Suc i < progress \<sigma> Map.empty (mfotl_of_tra \<beta>) j" by arith
    have si: "Suc i < j" by (rule less_le_trans[OF i progress_le])
    show "r\<tau> ?\<pi> i \<noteq> None \<and> r\<tau> ?\<pi> (Suc i) \<noteq> None \<and> Suc i \<in> D \<beta>"
      using dt[of i] dt[OF si] si i by (simp add: D_iff)
  qed
  have c11: "\<forall>\<alpha> I \<beta> i. i \<in> D (Since \<alpha> I \<beta>) \<longrightarrow> r\<tau> ?\<pi> i \<noteq> None \<and>
      (\<forall>j' \<in> nreach_past ?\<pi> I i. r\<tau> ?\<pi> j' \<noteq> None \<and> j' \<in> D \<beta> \<and>
         (\<forall>k \<in> {j' <.. i}. k \<in> D \<alpha>))"
  proof (intro allI impI)
    fix \<alpha> I \<beta> i assume "i \<in> D (Since \<alpha> I \<beta>)"
    hence ia: "i < progress \<sigma> Map.empty (mfotl_of_tra \<alpha>) j"
      and ib: "i < progress \<sigma> Map.empty (mfotl_of_tra \<beta>) j" by (simp_all add: D_iff)
    have ij: "i < j" by (rule less_le_trans[OF ia progress_le])
    show "r\<tau> ?\<pi> i \<noteq> None \<and>
      (\<forall>j' \<in> nreach_past ?\<pi> I i. r\<tau> ?\<pi> j' \<noteq> None \<and> j' \<in> D \<beta> \<and>
         (\<forall>k \<in> {j' <.. i}. k \<in> D \<alpha>))"
    proof (rule conjI)
      show "r\<tau> ?\<pi> i \<noteq> None" by (rule dt[OF ij])
      show "\<forall>j' \<in> nreach_past ?\<pi> I i. r\<tau> ?\<pi> j' \<noteq> None \<and> j' \<in> D \<beta> \<and>
         (\<forall>k \<in> {j' <.. i}. k \<in> D \<alpha>)"
      proof
        fix j' assume "j' \<in> nreach_past ?\<pi> I i"
        hence ji: "j' \<le> i" by (simp add: nreach_past_def)
        show "r\<tau> ?\<pi> j' \<noteq> None \<and> j' \<in> D \<beta> \<and> (\<forall>k \<in> {j' <.. i}. k \<in> D \<alpha>)"
          using dt[of j'] ji ij ia ib by (auto simp: D_iff)
      qed
    qed
  qed
  have c12: "\<forall>\<alpha> I \<beta> i. i \<in> D (NegSince \<alpha> I \<beta>) \<longrightarrow> r\<tau> ?\<pi> i \<noteq> None \<and>
      (\<forall>j' \<in> nreach_past ?\<pi> I i. r\<tau> ?\<pi> j' \<noteq> None \<and> j' \<in> D \<beta> \<and>
         (\<forall>k \<in> {j' <.. i}. k \<in> D \<alpha>))"
  proof (intro allI impI)
    fix \<alpha> I \<beta> i assume "i \<in> D (NegSince \<alpha> I \<beta>)"
    hence ia: "i < progress \<sigma> Map.empty (mfotl_of_tra \<alpha>) j"
      and ib: "i < progress \<sigma> Map.empty (mfotl_of_tra \<beta>) j" by (simp_all add: D_iff)
    have ij: "i < j" by (rule less_le_trans[OF ia progress_le])
    show "r\<tau> ?\<pi> i \<noteq> None \<and>
      (\<forall>j' \<in> nreach_past ?\<pi> I i. r\<tau> ?\<pi> j' \<noteq> None \<and> j' \<in> D \<beta> \<and>
         (\<forall>k \<in> {j' <.. i}. k \<in> D \<alpha>))"
    proof (rule conjI)
      show "r\<tau> ?\<pi> i \<noteq> None" by (rule dt[OF ij])
      show "\<forall>j' \<in> nreach_past ?\<pi> I i. r\<tau> ?\<pi> j' \<noteq> None \<and> j' \<in> D \<beta> \<and>
         (\<forall>k \<in> {j' <.. i}. k \<in> D \<alpha>)"
      proof
        fix j' assume "j' \<in> nreach_past ?\<pi> I i"
        hence ji: "j' \<le> i" by (simp add: nreach_past_def)
        show "r\<tau> ?\<pi> j' \<noteq> None \<and> j' \<in> D \<beta> \<and> (\<forall>k \<in> {j' <.. i}. k \<in> D \<alpha>)"
          using dt[of j'] ji ij ia ib by (auto simp: D_iff)
      qed
    qed
  qed
  have c13: "\<forall>\<alpha> I \<beta> i. i \<in> D (Until \<alpha> I \<beta>) \<longrightarrow> r\<tau> ?\<pi> i \<noteq> None \<and>
      (\<forall>j' \<in> nreach ?\<pi> I i. r\<tau> ?\<pi> j' \<noteq> None \<and> j' \<in> D \<beta> \<and>
         (\<forall>k \<in> {i ..< j'}. k \<in> D \<alpha>))"
  proof (intro allI impI)
    fix \<alpha> I \<beta> i assume "i \<in> D (Until \<alpha> I \<beta>)"
    hence iU: "i < progress \<sigma> Map.empty (Formula.Until (mfotl_of_tra \<alpha>) I (mfotl_of_tra \<beta>)) j"
      by (simp add: D_iff)
    have ij: "i < j" by (rule less_le_trans[OF iU progress_le])
    show "r\<tau> ?\<pi> i \<noteq> None \<and>
      (\<forall>j' \<in> nreach ?\<pi> I i. r\<tau> ?\<pi> j' \<noteq> None \<and> j' \<in> D \<beta> \<and>
         (\<forall>k \<in> {i ..< j'}. k \<in> D \<alpha>))"
    proof (rule conjI)
      show "r\<tau> ?\<pi> i \<noteq> None" by (rule dt[OF ij])
      show "\<forall>j' \<in> nreach ?\<pi> I i. r\<tau> ?\<pi> j' \<noteq> None \<and> j' \<in> D \<beta> \<and>
         (\<forall>k \<in> {i ..< j'}. k \<in> D \<alpha>)"
      proof
        fix j' assume "j' \<in> nreach ?\<pi> I i"
        note r = progress_Until_reach[OF d emb iU this]
        show "r\<tau> ?\<pi> j' \<noteq> None \<and> j' \<in> D \<beta> \<and> (\<forall>k \<in> {i ..< j'}. k \<in> D \<alpha>)"
          using dt[of j'] r by (auto simp: D_iff)
      qed
    qed
  qed
  have c14: "\<forall>\<alpha> I \<beta> i. i \<in> D (NegUntil \<alpha> I \<beta>) \<longrightarrow> r\<tau> ?\<pi> i \<noteq> None \<and>
      (\<forall>j' \<in> nreach ?\<pi> I i. r\<tau> ?\<pi> j' \<noteq> None \<and> j' \<in> D \<beta> \<and>
         (\<forall>k \<in> {i ..< j'}. k \<in> D \<alpha>))"
  proof (intro allI impI)
    fix \<alpha> I \<beta> i assume "i \<in> D (NegUntil \<alpha> I \<beta>)"
    hence iU: "i < progress \<sigma> Map.empty
                 (Formula.Until (Formula.Neg (mfotl_of_tra \<alpha>)) I (mfotl_of_tra \<beta>)) j"
      by (simp add: D_iff)
    have ij: "i < j" by (rule less_le_trans[OF iU progress_le])
    show "r\<tau> ?\<pi> i \<noteq> None \<and>
      (\<forall>j' \<in> nreach ?\<pi> I i. r\<tau> ?\<pi> j' \<noteq> None \<and> j' \<in> D \<beta> \<and>
         (\<forall>k \<in> {i ..< j'}. k \<in> D \<alpha>))"
    proof (rule conjI)
      show "r\<tau> ?\<pi> i \<noteq> None" by (rule dt[OF ij])
      show "\<forall>j' \<in> nreach ?\<pi> I i. r\<tau> ?\<pi> j' \<noteq> None \<and> j' \<in> D \<beta> \<and>
         (\<forall>k \<in> {i ..< j'}. k \<in> D \<alpha>)"
      proof
        fix j' assume "j' \<in> nreach ?\<pi> I i"
        note r = progress_Until_reach[OF d emb iU this]
        show "r\<tau> ?\<pi> j' \<noteq> None \<and> j' \<in> D \<beta> \<and> (\<forall>k \<in> {i ..< j'}. k \<in> D \<alpha>)"
          using dt[of j'] r by (auto simp: D_iff)
      qed
    qed
  qed
  have "tp_coherent ?\<pi> D"
    unfolding tp_coherent_def
    by (intro conjI c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14)
  thus ?thesis unfolding D_def .
qed

corollary progress_coherent_rt:
  assumes "cdset \<pi> = {..<j}" and "rembed (rt_of_ctrace \<pi>) \<sigma>"
  shows "coherent_rt (rt_of_ctrace \<pi>) (tp_settled (progress_set \<sigma> j))"
  by (rule tp_coherent_coherent_rt[OF progress_tp_coherent[OF assms]])

corollary progress_valid:
  assumes "cdset \<pi> = {..<j}" and "rembed (rt_of_ctrace \<pi>) \<sigma>"
  shows "valid_rt (rt_of_ctrace \<pi>) (tp_settled (progress_set \<sigma> j))"
  by (rule coherent_rt_valid[OF progress_coherent_rt[OF assms]])

corollary progress_le_finest:
  assumes "cdset \<pi> = {..<j}" and "rembed (rt_of_ctrace \<pi>) \<sigma>"
  shows "tp_settled (progress_set \<sigma> j) \<alpha> \<subseteq> finest_rt (rt_of_ctrace \<pi>) \<alpha>"
  by (rule coherent_rt_le_finest[OF progress_coherent_rt[OF assms]])

section \<open>The uniform watermark\<close>

text \<open>The uniform watermark promises every valuation below @{term w} at every formula.  On
  formulas without lookahead it coincides with the family progress induces.\<close>

definition uniform_wm :: "nat \<Rightarrow> event_data settled" where
  "uniform_wm w \<alpha> = {(v, i). i < w}"

corollary progress_uniform_past:
  "past_only \<alpha> \<Longrightarrow> tp_settled (progress_set \<sigma> j) \<alpha> = uniform_wm j \<alpha>"
  by (simp add: tp_settled_def uniform_wm_def progress_set_past_only)

text \<open>Once a formula looks ahead, the uniform watermark is not valid.  On the one-time-point trace
  of the validity theory, whose decided set is the prefix below 1, a completion with p(0) at
  time-point 1 satisfies the next-operator over p at time-point 0.  The semantics cannot report
  it, because time-point 1 has not arrived, so the promise at time-point 0 answers no to a true
  question.  Progress lowers the watermark of that formula to 0 and promises nothing there.\<close>

lift_definition ex_sigma_all :: "(Formula.name \<times> event_data list) trace" is
  "smap (\<lambda>i. ({(STR ''p'', [EInt 0])}, i)) nats"
  by (auto simp: stream.map_comp stream.map_ident cong: stream.map_cong)

lemma \<Gamma>_ex_sigma_all: "\<Gamma> ex_sigma_all i = {(STR ''p'', [EInt 0])}"
  by transfer simp

lemma \<tau>_ex_sigma_all: "\<tau> ex_sigma_all i = i"
  by transfer simp

lemma rembed_ex_all: "rembed (rt_of_ctrace ex_ctrace) ex_sigma_all"
  unfolding rembed_def
  by (auto simp: r\<Gamma>_rt_of_ctrace r\<tau>_rt_of_ctrace rsettled_rt_of_ctrace c\<Gamma>_ex_ctrace
                 c\<tau>_ex_ctrace \<Gamma>_ex_sigma_all \<tau>_ex_sigma_all split: option.splits if_splits)

lemma cdset_ex_ctrace_prefix: "cdset ex_ctrace = {..<1}"
  by auto

theorem uniform_wm_not_valid: "\<not> valid_rt (rt_of_ctrace ex_ctrace) (uniform_wm 1)"
proof
  assume val: "valid_rt (rt_of_ctrace ex_ctrace) (uniform_wm 1)"
  have mall: "mem n Interval.all" for n by transfer simp
  have sat: "ooosat ex_sigma_all [EInt 0] 0 (Next Interval.all (Pred (STR ''p'') [Formula.Var 0]))"
    using mall by (simp add: ooosat_def \<Gamma>_ex_sigma_all \<tau>_ex_sigma_all)
  have "ooomon_rt (uniform_wm 1) (rt_of_ctrace ex_ctrace) [EInt 0] 0
          (Next Interval.all (Pred (STR ''p'') [Formula.Var 0]))"
    by (rule valid_rtD[OF val rembed_ex_all _ sat]) (simp add: uniform_wm_def)
  thus False by (simp add: r\<Gamma>_rt_of_ctrace c\<Gamma>_ex_ctrace)
qed

corollary progress_ex_Next:
  "progress_set \<sigma> 1 (Next I (Pred r ts)) = {}"
  by (simp add: progress_set_Next)

corollary progress_ex_valid:
  "valid_rt (rt_of_ctrace ex_ctrace) (tp_settled (progress_set ex_sigma_all 1))"
  by (rule progress_valid[OF cdset_ex_ctrace_prefix rembed_ex_all])

end
