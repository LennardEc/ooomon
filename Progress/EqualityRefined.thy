theory EqualityRefined
  imports BaseRefined
begin

section ‹The equality leaf on per-valuation progress›

text ‹‹Equality t1 t2› is a LEAF like ‹Pred›, but timestamp-driven: its verdicts and its
  settledness at a point ‹i› depend only on the timestamp of ‹i› being known (‹rτ π i ≠ None›),
  never on trace facts.  Well-formedness admits only ‹(Const, Const)› and one-‹Var›-one-‹Const›
  shapes, so at every known-timestamp point the verdict set is a fixed witness list: empty or the
  empty tuple for constants, the singleton ‹[get_val t1 t2]› for the variable case.  On a ‹TS i t›
  token the operator emits exactly those witnesses plus the co-finite claim that EVERY tuple of
  the node's arity is now settled at ‹i› — which is what lets a parent settle non-witness pairs
  (an anti-join, say, needs ‹(proj v, i)› settled to conclude absence).›

subsection ‹Pure witness combinatorics (decoupled copy from the frozen Equality theory)›

definition "eq_ok t1 t2 = (case t1 of (Formula.Const x) ⇒
    (case t2 of (Formula.Const y) ⇒ x = y | _ ⇒ False) | _ ⇒ False)"

definition get_val :: "Formula.trm ⇒ Formula.trm ⇒ event_data" where
  "get_val t1 t2 = (case t1 of Formula.Const x ⇒ x | _ ⇒ (case t2 of Formula.Const y ⇒ y | _ ⇒ undefined))"

lemma eq_ok_eval:
  "Formula.is_Const t1 ⟹ Formula.is_Const t2 ⟹
   eq_ok t1 t2 = (eval_trm v t1 = eval_trm v t2)"
  by (cases t1; cases t2) (auto simp: eq_ok_def)

lemma fv_tra_Equality[simp]:
  "Formula.is_Const t1 ⟹ Formula.is_Const t2 ⟹ fv_tra (Equality t1 t2) = []"
  by (cases t1; cases t2) (auto simp: List.union_def fv_tra_def sane_union_def)

lemma fv_len_Equality_vc:
  "wf_tra (Equality t1 t2) ⟹ ¬ (Formula.is_Const t1 ∧ Formula.is_Const t2) ⟹
   length (fv_tra (Equality t1 t2)) = Suc 0"
  by (cases t1; cases t2) (auto simp: fv_tra_def)

lemma map_eval_Equality_vc:
  "wf_tra (Equality t1 t2) ⟹ ¬ (Formula.is_Const t1 ∧ Formula.is_Const t2) ⟹
   eval_trm v t1 = eval_trm v t2 ⟹
   map (the ∘ v) (fv_tra (Equality t1 t2)) = [get_val t1 t2]"
  by (cases t1; cases t2) (auto simp: fv_tra_def get_val_def)

subsection ‹The witness tuples›

definition "eq_witness t1 t2 = (if Formula.is_Const t1 ∧ Formula.is_Const t2
    then (if eq_ok t1 t2 then [[]] else [])
    else [[get_val t1 t2]])"

lemma eq_witness_length:
  assumes wf: "wf_tra (Equality t1 t2)" and w: "w ∈ set (eq_witness t1 t2)"
  shows "length w = length (fv_tra (Equality t1 t2))"
proof (cases "Formula.is_Const t1 ∧ Formula.is_Const t2")
  case True
  then have "w = []" using w by (auto simp: eq_witness_def split: if_splits)
  then show ?thesis using True by (simp del: length_fv_tra)
next
  case False
  then have "w = [get_val t1 t2]" using w by (auto simp: eq_witness_def)
  then show ?thesis using fv_len_Equality_vc[OF wf False] by (simp del: length_fv_tra)
qed

subsection ‹The operator›

primcorec equality_op_r :: "Formula.trm ⇒ Formula.trm ⇒ event_data rpoperator" where
  "equality_op_r t1 t2 = Op (λx. case x of
     rpin.Val q i v ⇒ ([], equality_op_r t1 t2)
   | rpin.Adv A ⇒ ([], equality_op_r t1 t2)
   | rpin.TS i t ⇒
       (map (routput.Val i) (eq_witness t1 t2) @
        [routput.Adv {(v, j). j = i ∧ length v = length (fv_tra (Equality t1 t2))}],
        equality_op_r t1 t2))"

subsection ‹The announced sets›

text ‹Settled: every tuple of the node's arity at a known-timestamp point.  Verdicts: the
  valuation-level reading, with the witness characterisation below.›

definition "equality_settled t1 t2 π =
  {(v, i). rτ π i ≠ None ∧ length v = length (fv_tra (Equality t1 t2))}"

definition "equality_verdicts t1 t2 π =
  {(map (the ∘ v) (fv_tra (Equality t1 t2)), i) | v i.
     rτ π i ≠ None ∧ eval_trm v t1 = eval_trm v t2 ∧ FV_tra (Equality t1 t2) ⊆ dom v}"

lemma equality_verdicts_char:
  assumes wf: "wf_tra (Equality t1 t2)"
  shows "equality_verdicts t1 t2 π = {(w, i) | w i. rτ π i ≠ None ∧ w ∈ set (eq_witness t1 t2)}"
proof (cases "Formula.is_Const t1 ∧ Formula.is_Const t2")
  case cc: True
  show ?thesis
  proof (cases "eq_ok t1 t2")
    case True
    have ev: "⋀v. eval_trm v t1 = eval_trm v t2" using eq_ok_eval cc True by blast
    have fv: "fv_tra (Equality t1 t2) = []" using cc by simp
    show ?thesis
      unfolding equality_verdicts_def eq_witness_def using cc True ev fv
      by (auto intro: exI[of _ Map.empty])
  next
    case False
    have nev: "⋀v. eval_trm v t1 ≠ eval_trm v t2" using eq_ok_eval cc False by blast
    show ?thesis unfolding equality_verdicts_def eq_witness_def using cc False nev by auto
  qed
next
  case vc: False
  have gv: "eval_trm (λ_. Some (get_val t1 t2)) t1 = eval_trm (λ_. Some (get_val t1 t2)) t2"
    using wf vc by (cases t1; cases t2) (auto simp: get_val_def)
  have m: "⋀w. eval_trm w t1 = eval_trm w t2 ⟹
      map (the ∘ w) (fv_tra (Equality t1 t2)) = [get_val t1 t2]"
    using map_eval_Equality_vc[OF wf] vc by blast
  show ?thesis
  proof (intro equalityI subsetI)
    fix y assume "y ∈ equality_verdicts t1 t2 π"
    then obtain v j where y: "y = (map (the ∘ v) (fv_tra (Equality t1 t2)), j)"
      and ts: "rτ π j ≠ None" and ev: "eval_trm v t1 = eval_trm v t2"
      unfolding equality_verdicts_def by blast
    have "map (the ∘ v) (fv_tra (Equality t1 t2)) = [get_val t1 t2]" by (rule m[OF ev])
    then show "y ∈ {(w, i) | w i. rτ π i ≠ None ∧ w ∈ set (eq_witness t1 t2)}"
      using y ts vc by (auto simp: eq_witness_def)
  next
    fix y assume "y ∈ {(w, i) | w i. rτ π i ≠ None ∧ w ∈ set (eq_witness t1 t2)}"
    then obtain j where y: "y = ([get_val t1 t2], j)" and ts: "rτ π j ≠ None"
      using vc by (auto simp: eq_witness_def)
    have mp: "map (the ∘ (λ_. Some (get_val t1 t2))) (fv_tra (Equality t1 t2)) = [get_val t1 t2]"
      by (rule m[OF gv])
    have dm: "FV_tra (Equality t1 t2) ⊆ dom (λ_. Some (get_val t1 t2))" by auto
    have pe: "([get_val t1 t2], j) = (map (the ∘ (λ_. Some (get_val t1 t2))) (fv_tra (Equality t1 t2)), j)"
      using mp by simp
    have "∃v i'. ([get_val t1 t2], j) = (map (the ∘ v) (fv_tra (Equality t1 t2)), i') ∧
           rτ π i' ≠ None ∧ eval_trm v t1 = eval_trm v t2 ∧ FV_tra (Equality t1 t2) ⊆ dom v"
      by (rule exI[of _ "λ_. Some (get_val t1 t2)"], rule exI[of _ j], intro conjI)
         (rule pe, rule ts, rule gv, rule dm)
    then show "y ∈ equality_verdicts t1 t2 π"
      unfolding equality_verdicts_def y by blast
  qed
qed

subsection ‹How the sets move under the protocol›

lemma equality_settled_cong:
  "rτ π' = rτ π ⟹ equality_settled t1 t2 π' = equality_settled t1 t2 π"
  by (simp add: equality_settled_def)

lemma equality_verdicts_cong:
  "rτ π' = rτ π ⟹ equality_verdicts t1 t2 π' = equality_verdicts t1 t2 π"
  by (simp add: equality_verdicts_def)

lemma equality_settled_TS:
  assumes ext: "extend_rt (rpin.TS i t) π = Some π'"
  shows "equality_settled t1 t2 π' = equality_settled t1 t2 π ∪
           {(v, j). j = i ∧ length v = length (fv_tra (Equality t1 t2))}"
  using extend_rt_TS_facts(1)[OF ext] by (auto simp: equality_settled_def)

lemma equality_verdicts_TS:
  assumes wf: "wf_tra (Equality t1 t2)"
  assumes ext: "extend_rt (rpin.TS i t) π = Some π'"
  shows "equality_verdicts t1 t2 π' = equality_verdicts t1 t2 π ∪
           {(w, j) | w j. j = i ∧ w ∈ set (eq_witness t1 t2)}"
  unfolding equality_verdicts_char[OF wf] using extend_rt_TS_facts(1)[OF ext] by auto

end
