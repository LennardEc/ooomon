theory Gain
  imports Members
begin

text \<open>On a per-time-point trace S reports a verdict that neither the decided set nor the watermark
  reports.  Both are members, so by @{thm [source] grounded_rt_member} every verdict under them
  is a verdict under S, and on this trace the inclusion is strict.\<close>

section \<open>The trace\<close>

text \<open>Time-point 0 has time-stamp 0, carries no fact and is decided.  Time-point 1 has time-stamp 1,
  carries the fact r(0) and is not decided.\<close>

lift_definition gain_ct :: "(Formula.name \<times> event_data list) ctrace" is
  "([({}, Some 0), ({(STR ''r'', [EInt 0])}, Some 1)], {0})"
  by simp

abbreviation gain_rt :: "(Formula.name \<times> event_data list) rtrace" where
  "gain_rt \<equiv> rt_of_ctrace gain_ct"

lemma cdset_gain: "cdset gain_ct = {0}"
  by transfer simp

lemma r\<Gamma>_gain: "r\<Gamma> gain_rt i = (if i = 1 then {(STR ''r'', [EInt 0])} else {})"
  unfolding r\<Gamma>_rt_of_ctrace by transfer (simp add: nth_Cons')

lemma r\<tau>_gain: "r\<tau> gain_rt i = (if i = 0 then Some 0 else if i = 1 then Some 1 else None)"
  unfolding r\<tau>_rt_of_ctrace by transfer (simp add: nth_Cons')

lemma rsettled_gain: "rsettled gain_rt = {(x, i). i = 0}"
  unfolding rsettled_rt_of_ctrace cdset_gain by simp

section \<open>The formula\<close>

text \<open>The formula asks for r(x) at a time-point whose predecessor carries no p(x).\<close>

abbreviation gain_p :: tra where "gain_p \<equiv> Pred (STR ''p'') [Formula.Var 0]"
abbreviation gain_\<alpha> :: tra where "gain_\<alpha> \<equiv> AntiJoin gap_r (Prev (point 1) gain_p)"

text \<open>At time-point 1 the evaluator confirms the formula for x = 0.  The fact r(0) is present
  there, and p(0) is absent at the decided time-point 0.\<close>

lemma eval_rt_gain: "eval_rt gain_rt [EInt 0] 1 gain_\<alpha> = Confirmed"
proof -
  have r: "eval_rt gain_rt [EInt 0] 1 gap_r = Confirmed" by (simp add: r\<Gamma>_gain)
  have p: "eval_rt gain_rt [EInt 0] 0 gain_p = Refuted" by (simp add: r\<Gamma>_gain rsettled_gain)
  have "eval_rt gain_rt [EInt 0] 1 (Prev (point 1) gain_p) = Refuted"
    using p by (simp add: One_nat_def)
  thus ?thesis using r by simp
qed

section \<open>The gain\<close>

lemma S_reports_gain: "ooomon_rt (S gain_rt) gain_rt [EInt 0] 1 gain_\<alpha>"
  unfolding S_adequate by (rule eval_rt_gain)

text \<open>The decided set does not settle the negated argument at time-point 1, because time-point 1
  is not decided.\<close>

lemma compl_set_misses_gain:
  "\<not> ooomon_rt (tp_settled (compl_set gain_ct)) gain_rt [EInt 0] 1 gain_\<alpha>"
  by (simp add: cdset_gain)

text \<open>The watermark of the decided prefix, of length 1, settles no pair at time-point 1, whatever
  completion it is read through, because progress never exceeds the length of the prefix.\<close>

lemma progress_set_le: "j \<notin> progress_set \<sigma> j \<beta>"
  unfolding progress_set_def by (simp add: not_less progress_le)

lemma progress_misses_gain:
  "\<not> ooomon_rt (tp_settled (progress_set \<sigma> 1)) gain_rt [EInt 0] 1 gain_\<alpha>"
  using progress_set_le[of 1 \<sigma> "Prev (point 1) gain_p"] by simp

text \<open>Both existing notions are members on this trace, and S reports a verdict neither of them
  reports.\<close>

theorem S_strict_gain:
  assumes emb: "rembed gain_rt \<sigma>"
  shows "grounded_rt gain_rt (tp_settled (compl_set gain_ct)) \<and>
         grounded_rt gain_rt (tp_settled (progress_set \<sigma> 1)) \<and>
         ooomon_rt (S gain_rt) gain_rt [EInt 0] 1 gain_\<alpha> \<and>
         \<not> ooomon_rt (tp_settled (compl_set gain_ct)) gain_rt [EInt 0] 1 gain_\<alpha> \<and>
         \<not> ooomon_rt (tp_settled (progress_set \<sigma> 1)) gain_rt [EInt 0] 1 gain_\<alpha>"
proof (intro conjI)
  show "grounded_rt gain_rt (tp_settled (compl_set gain_ct))" by (rule compl_set_member)
  have "cdset gain_ct = {..<1}" by (auto simp: cdset_gain)
  thus "grounded_rt gain_rt (tp_settled (progress_set \<sigma> 1))" by (rule progress_member[OF _ emb])
qed (rule S_reports_gain compl_set_misses_gain progress_misses_gain)+

end
