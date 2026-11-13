theory ProgressLe
  imports Members
begin

text \<open>VeriMon reports the verdicts of a formula below its progress.  Reading progress inclusively
  also settles the time-point at the progress itself.  This notion is not grounded.  On a prefix
  of length @{term j} the progress of a predicate is @{term j}, the first time-point the prefix
  does not decide.  A fact not received there is neither present nor settled, so the evaluator
  leaves the pair open while the inclusive reading settles it.  The empty prefix already shows
  this.\<close>

section \<open>Progress read inclusively\<close>

definition progress_set_le :: "Formula.trace \<Rightarrow> nat \<Rightarrow> tra \<Rightarrow> nat set" where
  "progress_set_le \<sigma> j \<alpha> = {.. progress \<sigma> Map.empty (mfotl_of_tra \<alpha>) j}"

abbreviation S_pg_le :: "Formula.trace \<Rightarrow> nat \<Rightarrow> event_data settled" where
  "S_pg_le \<sigma> j \<equiv> tp_settled (progress_set_le \<sigma> j)"

section \<open>The time-point at the progress is open\<close>

text \<open>On a prefix of length @{term j} the inclusive reading settles every pair of a predicate at
  @{term j}.  When the fact of the pair was not received at @{term j}, the evaluator leaves the
  pair open, because @{term j} is not decided.\<close>

lemma S_pg_le_Open:
  assumes d: "cdset \<pi> = {..<j}"
      and m: "(r, map (Formula.eval_trm v) ts) \<notin> c\<Gamma> \<pi> j"
  shows "(v, j) \<in> S_pg_le \<sigma> j (Pred r ts)"
    and "(v, j) \<notin> S_ev (rt_of_ctrace \<pi>) (Pred r ts)"
proof -
  show "(v, j) \<in> S_pg_le \<sigma> j (Pred r ts)" by (simp add: progress_set_le_def)
  have "eval_rt (rt_of_ctrace \<pi>) v j (Pred r ts) = Open"
    using d m by (simp add: r\<Gamma>_rt_of_ctrace rsettled_rt_of_ctrace)
  thus "(v, j) \<notin> S_ev (rt_of_ctrace \<pi>) (Pred r ts)" by simp
qed

corollary S_pg_le_not_grounded_at:
  assumes "cdset \<pi> = {..<j}"
      and "(r, map (Formula.eval_trm v) ts) \<notin> c\<Gamma> \<pi> j"
  shows "\<not> grounded (rt_of_ctrace \<pi>) (S_pg_le \<sigma> j)"
  using grounded_le S_pg_le_Open[OF assms] by blast

section \<open>The empty prefix\<close>

text \<open>The empty per-time-point trace has no time-points and decides none.  Every trace is a
  completion of it.\<close>

lift_definition empty_ctrace :: "'a ctrace" is "([], {})" by simp

lemma cdset_empty_ctrace [simp]: "cdset empty_ctrace = {}"
  by transfer simp

lemma c\<Gamma>_empty_ctrace [simp]: "c\<Gamma> empty_ctrace i = {}"
  by transfer simp

lemma c\<tau>_empty_ctrace [simp]: "c\<tau> empty_ctrace i = None"
  by transfer simp

lemma rembed_empty_ctrace: "rembed (rt_of_ctrace empty_ctrace) \<sigma>"
  unfolding rembed_def by (simp add: r\<tau>_rt_of_ctrace r\<Gamma>_rt_of_ctrace rsettled_rt_of_ctrace)

text \<open>On the empty prefix the assumptions of @{thm [source] progress_member} hold for every
  completion, and the inclusive reading is not grounded.  It settles every predicate at
  time-point 0, where the evaluator leaves every pair open.\<close>

theorem S_pg_le_not_grounded:
  fixes \<sigma> :: Formula.trace
  shows "cdset (empty_ctrace :: (Formula.name \<times> event_data list) ctrace) = {..<0} \<and>
         rembed (rt_of_ctrace (empty_ctrace :: (Formula.name \<times> event_data list) ctrace)) \<sigma> \<and>
         \<not> grounded (rt_of_ctrace (empty_ctrace :: (Formula.name \<times> event_data list) ctrace))
                    (S_pg_le \<sigma> 0)"
proof (intro conjI)
  show "cdset (empty_ctrace :: (Formula.name \<times> event_data list) ctrace) = {..<0}" by simp
  show "rembed (rt_of_ctrace (empty_ctrace :: (Formula.name \<times> event_data list) ctrace)) \<sigma>"
    by (rule rembed_empty_ctrace)
  show "\<not> grounded (rt_of_ctrace (empty_ctrace :: (Formula.name \<times> event_data list) ctrace))
                    (S_pg_le \<sigma> 0)"
    by (rule S_pg_le_not_grounded_at[where r = "STR ''p''" and ts = "[]" and v = "[]"]) simp_all
qed

text \<open>So the analogue of @{thm [source] progress_member} for the inclusive reading fails.\<close>

corollary S_pg_le_member_fails:
  "\<not> (\<forall>(\<pi> :: (Formula.name \<times> event_data list) ctrace) \<sigma> j.
        cdset \<pi> = {..<j} \<longrightarrow> rembed (rt_of_ctrace \<pi>) \<sigma> \<longrightarrow>
        grounded (rt_of_ctrace \<pi>) (S_pg_le \<sigma> j))"
  using S_pg_le_not_grounded by blast

end
