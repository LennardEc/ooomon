theory Equality
  imports
    Base
begin

definition "eq_ok t1 t2 = (case t1 of (Formula.Const x) ⇒ (case t2 of (Formula.Const y) ⇒ x = y | _ ⇒ False ) | _ ⇒ False)"

definition get_val :: "Formula.trm ⇒ Formula.trm ⇒ event_data" where
  "get_val t1 t2 = (case t1 of Formula.Const x ⇒ x | _ ⇒ (case t2 of Formula.Const y ⇒ y | _ ⇒ undefined))"

primcorec equality_op :: "Formula.trm ⇒ Formula.trm ⇒ event_data poperator" where
  "equality_op t1 t2 = Op (λinput. case input of
       pinput.Val q i v ⇒ ([], equality_op t1 t2)
     | pinput.Adv i ⇒ ([output.Adv i], equality_op t1 t2)
     | pinput.TS i s ⇒ (if Formula.is_Const t1 ∧ Formula.is_Const t2
                          then (if eq_ok t1 t2 then ([output.Val i []], equality_op t1 t2) else ([], equality_op t1 t2))
                          else ([output.Val i [get_val t1 t2]], equality_op t1 t2)))"

end
