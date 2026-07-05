theory Equality
  imports
    Base
begin

definition "eq_ok t1 t2 = (case t1 of (Formula.Const x) \<Rightarrow> (case t2 of (Formula.Const y) \<Rightarrow> x = y | _ \<Rightarrow> False ) | _ \<Rightarrow> False)"

definition get_val :: "Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> event_data" where
  "get_val t1 t2 = (case t1 of Formula.Const x \<Rightarrow> x | _ \<Rightarrow> (case t2 of Formula.Const y \<Rightarrow> y | _ \<Rightarrow> undefined))"

primcorec equality_op :: "Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> event_data poperator" where
  "equality_op t1 t2 = Op (\<lambda>input. case input of
       pinput.Val q i v \<Rightarrow> ([], equality_op t1 t2)
     | pinput.Adv i \<Rightarrow> ([output.Adv i], equality_op t1 t2)
     | pinput.TS i s \<Rightarrow> (if Formula.is_Const t1 \<and> Formula.is_Const t2
                          then (if eq_ok t1 t2 then ([output.Val i []], equality_op t1 t2) else ([], equality_op t1 t2))
                          else ([output.Val i [get_val t1 t2]], equality_op t1 t2)))"

lemma eq_ok_eval:
  "Formula.is_Const t1 \<Longrightarrow> Formula.is_Const t2 \<Longrightarrow>
   eq_ok t1 t2 = (eval_trm v t1 = eval_trm v t2)"
  by (cases t1; cases t2) (auto simp: eq_ok_def)

lemma fv_tra_Equality[simp]:
  "Formula.is_Const t1 \<Longrightarrow> Formula.is_Const t2 \<Longrightarrow> fv_tra (Equality t1 t2) = []"
  by (cases t1; cases t2) (auto simp: List.union_def fv_tra_def sane_union_def)

lemma fv_len_Equality_vc:
  "wf_tra (Equality t1 t2) \<Longrightarrow> \<not> (Formula.is_Const t1 \<and> Formula.is_Const t2) \<Longrightarrow>
   length (fv_tra (Equality t1 t2)) = Suc 0"
  by (cases t1; cases t2) (auto simp: fv_tra_def)

lemma map_eval_Equality_vc:
  "wf_tra (Equality t1 t2) \<Longrightarrow> \<not> (Formula.is_Const t1 \<and> Formula.is_Const t2) \<Longrightarrow>
   eval_trm v t1 = eval_trm v t2 \<Longrightarrow>
   map (the \<circ> v) (fv_tra (Equality t1 t2)) = [get_val t1 t2]"
  by (cases t1; cases t2) (auto simp: fv_tra_def get_val_def)

lemma oooverdicts_Equality_vc:
  assumes wf: "wf_tra (Equality t1 t2)" and nc: "\<not> (Formula.is_Const t1 \<and> Formula.is_Const t2)"
  shows "oooverdicts \<pi> (Equality t1 t2) = {([get_val t1 t2], j) | j. ooo\<tau> \<pi> j \<noteq> None}"
proof -
  have ev: "eval_trm (\<lambda>_. Some (get_val t1 t2)) t1 = eval_trm (\<lambda>_. Some (get_val t1 t2)) t2"
    using wf nc by (cases t1; cases t2) (auto simp: get_val_def)
  have m: "\<And>w. eval_trm w t1 = eval_trm w t2 \<Longrightarrow> map (the \<circ> w) (fv_tra (Equality t1 t2)) = [get_val t1 t2]"
    using map_eval_Equality_vc[OF wf nc] by blast
  show ?thesis
    unfolding oooverdicts_def
    by (auto simp: m ev) (metis domI ev m subset_eq)
qed

end