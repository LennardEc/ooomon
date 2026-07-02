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

end
