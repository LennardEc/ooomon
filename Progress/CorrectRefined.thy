theory CorrectRefined  imports BaseRefined AntiJoinRefined UnionRefined JoinRefined FilterEqRefined ExtendEqRefined
EqualityRefined ExistsRefined PrevNextRefined SinceRefined UntilRefined NegTemporalRefined
begin

section ‹Composition machinery for binary operators›

text ‹A binary node is @{const comp_op_r} over the two children; @{const roi} tags a child's
  outputs with its channel and feeds them to the inner operator.  The input Val-pairs / Adv-claims
  the inner operator receives on channel ‹k› are exactly the child's emitted verdicts / claims.›

lemma roi_Val_mem: "(rinput.Val k' i v ∈ set (map (roi k) os)) ⟷ (k' = k ∧ routput.Val i v ∈ set os)"
proof (induct os)
  case (Cons a os) then show ?case by (cases a) auto
qed simp

lemma roi_Adv_mem: "(rinput.Adv k' A ∈ set (map (roi k) os)) ⟷ (k' = k ∧ routput.Adv A ∈ set os)"
proof (induct os)
  case (Cons a os) then show ?case by (cases a) auto
qed simp

lemma claims_of_eq_UN: "claims_of os = ⋃ {A. routput.Adv A ∈ set os}"
  by (induct os rule: claims_of.induct) auto

lemma InV_map_roi[simp]:
  "InV k' (map (roi k) os) = (if k' = k then {(v, i). routput.Val i v ∈ set os} else {})"
proof (induct os)
  case (Cons a os) then show ?case by (cases a) (auto simp: InV_Cons_Val)
qed simp

lemma InA_map_roi[simp]:
  "InA k' (map (roi k) os) = (if k' = k then claims_of os else {})"
proof (induct os)
  case (Cons a os) then show ?case by (cases a) (auto simp: InA_Cons_Adv)
qed simp

lemma InV_rii[simp]: "InV k (rii x) = {}" by (cases x) (auto simp: InV_def)
lemma InA_rii[simp]: "InA k (rii x) = {}" by (cases x) (auto simp: InA_def)

lemma InV_append[simp]: "InV k (xs @ ys) = InV k xs ∪ InV k ys" by (auto simp: InV_def)
lemma InA_append[simp]: "InA k (xs @ ys) = InA k xs ∪ InA k ys" by (auto simp: InA_def)

fun rin_D :: "('k ⇒ ('a list × nat) set) ⇒ ('k, 'a) rinput list ⇒ ('k ⇒ ('a list × nat) set)" where
  "rin_D D [] = D"
| "rin_D D (rinput.Val k i v # is) = rin_D D is"
| "rin_D D (rinput.Adv k A # is) = rin_D (D(k := D k ∪ A)) is"
| "rin_D D (rinput.TS tp ts # is) = rin_D D is"

lemma rvalid_inputs_append:
  "rvalid_inputs D attrs (xs @ ys) ⟷ rvalid_inputs D attrs xs ∧ rvalid_inputs (rin_D D xs) attrs ys"
proof (induct xs arbitrary: D)
  case (Cons a xs)
  show ?case by (cases a) (simp_all add: Cons.hyps fun_upd_def)
qed simp

text ‹The step of a two-child @{const comp_op_r}: the children step on the monitor input, and the
  inner operator consumes the ‹TS› pass-through then each child's channel-tagged outputs.  With
  @{thm enum_2'} the fold visits channel ‹2› before ‹1›.›

lemma comp_op_r_step_2:
  fixes ops :: "2 ⇒ 'a rpoperator"
  assumes α: "step (ops 1) x = (oα, Mα')"
  assumes β: "step (ops 2) x = (oβ, Mβ')"
  assumes inner: "steps op (rii x @ map (roi 2) oβ @ map (roi 1) oα) = (out, op')"
  shows "step (comp_op_r ops op) x = (out, comp_op_r (ops(1 := Mα', 2 := Mβ')) op')"
proof -
  obtain vsi opi where si: "steps op (rii x) = (vsi, opi)" by (metis surj_pair)
  obtain vs2 op2 where s2: "steps opi (map (roi 2) oβ) = (vs2, op2)" by (metis surj_pair)
  obtain vs1 op1 where s1: "steps op2 (map (roi 1) oα) = (vs1, op1)" by (metis surj_pair)
  have io1: "out = vsi @ vs2 @ vs1" and io2: "op' = op1"
    using inner by (simp_all add: steps_append si s2 s1 Let_def split_beta)
  have fu: "ops(2 := Mβ', 1 := Mα') = ops(1 := Mα', 2 := Mβ')"
    by (rule ext) (auto simp: fun_upd_def)
  show ?thesis
    unfolding comp_op_r.sel
    by (simp add: si enum_2' α β s2 s1 fu io1 io2 Let_def split_beta)
qed

text ‹The unary analogue: a single child on channel @{term "0::1"} (@{thm enum_1}), the inner
  operator consumes the ‹TS› pass-through then that child's channel-‹0› outputs.›

lemma comp_op_r_step_1:
  fixes ops :: "1 ⇒ 'a rpoperator"
  assumes α: "step (ops 0) x = (oα, Mα')"
  assumes inner: "steps op (rii x @ map (roi 0) oα) = (out, op')"
  shows "step (comp_op_r ops op) x = (out, comp_op_r (ops(0 := Mα')) op')"
proof -
  obtain vsi opi where si: "steps op (rii x) = (vsi, opi)" by (metis surj_pair)
  obtain vs1 op1 where s1: "steps opi (map (roi 0) oα) = (vs1, op1)" by (metis surj_pair)
  have io1: "out = vsi @ vs1" and io2: "op' = op1"
    using inner by (simp_all add: steps_append si s1 Let_def split_beta)
  show ?thesis
    unfolding comp_op_r.sel
    by (simp add: si enum_1 α s1 io1 io2 Let_def split_beta)
qed

text ‹Channel locality: a channel-‹k› batch touches only ‹D k›, so it is valid exactly against
  ‹D k› and leaves every other channel of the done-carrier untouched.›

lemma rin_D_map_roi_other:
  "k' ≠ k ⟹ rin_D D (map (roi k) os) k' = D k'"
proof (induct os arbitrary: D)
  case (Cons a os) then show ?case by (cases a) (auto simp: Cons)
qed simp

lemma rvalid_inputs_map_roi_cong:
  "D k = D' k ⟹ rvalid_inputs D attrs (map (roi k) os) = rvalid_inputs D' attrs (map (roi k) os)"
proof (induct os arbitrary: D D')
  case (Cons a os)
  note IH = Cons.hyps and pk = Cons.prems
  show ?case
  proof (cases a)
    case (Val j w)
    have "rvalid_inputs D attrs (map (roi k) os) = rvalid_inputs D' attrs (map (roi k) os)"
      using IH pk by blast
    then show ?thesis using Val pk by simp
  next
    case (Adv A)
    have "(D(k := D k ∪ A)) k = (D'(k := D' k ∪ A)) k" using pk by simp
    then have "rvalid_inputs (D(k := D k ∪ A)) attrs (map (roi k) os)
             = rvalid_inputs (D'(k := D' k ∪ A)) attrs (map (roi k) os)" using IH by blast
    then show ?thesis using Adv pk by simp
  qed
qed simp

lemma rvalid_inputs_rii[simp]: "rvalid_inputs D attrs (rii x)" by (cases x) auto

lemma rin_D_rii[simp]: "rin_D D (rii x) = D" by (cases x) auto

lemma jvalid_inputs_append:
  "jvalid_inputs D attrs (xs @ ys) ⟷ jvalid_inputs D attrs xs ∧ jvalid_inputs (rin_D D xs) attrs ys"
proof (induct xs arbitrary: D)
  case (Cons a xs)
  show ?case by (cases a) (simp_all add: Cons.hyps fun_upd_def)
qed simp

lemma jvalid_inputs_rii[simp]: "jvalid_inputs D attrs (rii x)" by (cases x) auto

lemma jvalid_inputs_map_roi_cong:
  "D k = D' k ⟹ jvalid_inputs D attrs (map (roi k) os) = jvalid_inputs D' attrs (map (roi k) os)"
proof (induct os arbitrary: D D')
  case (Cons a os)
  note IH = Cons.hyps and pk = Cons.prems
  show ?case
  proof (cases a)
    case (Val j w)
    have "jvalid_inputs D attrs (map (roi k) os) = jvalid_inputs D' attrs (map (roi k) os)" using IH pk by blast
    then show ?thesis using Val pk by simp
  next
    case (Adv A)
    have "(D(k := D k ∪ A)) k = (D'(k := D' k ∪ A)) k" using pk by simp
    then have "jvalid_inputs (D(k := D k ∪ A)) attrs (map (roi k) os)
             = jvalid_inputs (D'(k := D' k ∪ A)) attrs (map (roi k) os)" using IH by blast
    then show ?thesis using Adv pk by simp
  qed
qed simp

lemma Adv_sub_claims_of: "routput.Adv A ∈ set os ⟹ A ⊆ claims_of os"
proof (induct os)
  case (Cons a os) then show ?case by (cases a) auto
qed simp

lemma rvalid_outputs_jvalid_inputs:
  "rvalid_outputs (D k) n os ⟹ (∀A. routput.Adv A ∈ set os ⟶ (∀(v,_) ∈ A. length v = n)) ⟹
   n = length (attrs k) ⟹ jvalid_inputs D attrs (map (roi k) os)"
proof (induct os arbitrary: D)
  case Nil then show ?case by simp
next
  case (Cons a os)
  show ?case
  proof (cases a)
    case (Val i v)
    have "(v, i) ∉ D k" and "length v = n" using Cons.prems(1) Val by auto
    moreover have "jvalid_inputs D attrs (map (roi k) os)"
      using Cons.prems Val by (intro Cons.hyps) auto
    ultimately show ?thesis using Val Cons.prems(3) by simp
  next
    case (Adv A)
    have dis: "A ∩ D k = {}" using Cons.prems(1) Adv by simp
    have lenA: "∀(v,_) ∈ A. length v = n" using Cons.prems(2) Adv by simp
    have "rvalid_outputs ((D(k := D k ∪ A)) k) n os" using Cons.prems(1) Adv by simp
    then have "jvalid_inputs (D(k := D k ∪ A)) attrs (map (roi k) os)"
      using Cons.prems(2,3) Adv by (intro Cons.hyps) auto
    then show ?thesis using Adv dis lenA Cons.prems(3) by simp
  qed
qed

lemma rvalid_outputs_Val_disjoint:
  "rvalid_outputs D n os ⟹ {(v, i). routput.Val i v ∈ set os} ∩ D = {}"
proof (induct D n os rule: rvalid_outputs.induct)
  case (3 D n A os) then show ?case by auto
qed auto

section ‹Correctness of the rebuilt pipeline›

text ‹The same statement shape as the original ‹Correct.thy›: a coupling invariant between
  monitor state and trace, preserved by every step, with the outputs characterised exactly.
  The trace is the refined trace itself and the protocol is ‹extend_rt›, so progress enters
  as claims over (fact, time-point) pairs.  The invariant threads both the announced
  settledness ‹SS› and the emitted-verdict set ‹VV› of each node, pinned per constructor, so
  the pipeline is proven at the per-valuation granularity of the semantics and every coarser
  instance is a special case, the per-time-point tool in particular.  The inductive predicate
  grows one constructor per rebuilt operator.›

definition pred_verdicts ::
  "Formula.name ⇒ Formula.trm list ⇒ (Formula.name × event_data list) rtrace ⇒ (event_data list × nat) set" where
  "pred_verdicts p ts π = {(map (the o v) (fv_tra (Pred p ts)), i) | v i.
      (p, map (eval_trm v) ts) ∈ rΓ π i ∧ FV_tra (Pred p ts) ⊆ dom v}"

text ‹The verdicts of a predicate are settledness-free, so this is its @{const ooomon_rt}
  verdict set at every settledness family alike.›

lemma pred_verdicts_ooomon_rt:
  "pred_verdicts p ts π = {(map (the o v) (fv_tra (Pred p ts)), i) | v i.
      ooomon_rt S π v i (Pred p ts) ∧ FV_tra (Pred p ts) ⊆ dom v}"
  unfolding pred_verdicts_def by simp

definition pred_settled ::
  "Formula.name ⇒ Formula.trm list ⇒ (Formula.name × event_data list) rtrace ⇒ (event_data list × nat) set" where
  "pred_settled p ts π = {(u, i). ∃w f. ((p, w), i) ∈ rsettled π ∧ Monitor.match ts w = Some f ∧
      u = map (the ∘ f) (fv_tra (Pred p ts))}"

text ‹Over variable-and-constant argument lists a verdict tuple determines the fact it came
  from, which is what makes the per-fact claims of the trace translate injectively into
  verdict-pair claims.›

lemma match_args_eq:
  assumes vc: "∀t∈set ts. trm.is_Var t ∨ trm.is_Const t"
      and m: "Monitor.match ts w = Some f"
      and m': "Monitor.match ts w' = Some f'"
      and eq: "map (the ∘ f) (fv_tra (Pred p ts)) = map (the ∘ f') (fv_tra (Pred p ts))"
  shows "w = w'"
proof -
  have fvname: "fv_tra (Pred STR '''' ts) = fv_tra (Pred p ts)" by simp
  have sd: "dom f = FV_tra (Pred p ts)" "map (eval_trm f) ts = w"
    using match_SomeD[OF m vc] by (auto simp: fvname[symmetric])
  have sd': "dom f' = FV_tra (Pred p ts)" "map (eval_trm f') ts = w'"
    using match_SomeD[OF m' vc] by (auto simp: fvname[symmetric])
  have ff': "f x = f' x" if xf: "x ∈ FV_tra (Pred p ts)" for x
  proof -
    have "∀t∈set (fv_tra (Pred p ts)). (the ∘ f) t = (the ∘ f') t" using eq by simp
    then have "the (f x) = the (f' x)" using xf by (auto simp: comp_def)
    moreover have "f x ≠ None" "f' x ≠ None" using sd(1) sd'(1) xf by (auto simp: domIff)
    ultimately show ?thesis by (cases "f x"; cases "f' x") auto
  qed
  have "map (eval_trm f) ts = map (eval_trm f') ts"
    by (intro map_cong refl eval_trm_cong ballI ff') (auto simp: fv_tra_def)
  then show ?thesis using sd(2) sd'(2) by simp
qed

lemma claims_of_all_Val[simp]: "claims_of (map (routput.Val i) ws) = {}"
  by (induct ws) auto

inductive wf_rstate where
  wf_Pred: "M = pred_op_r p ts ⟹ (∀t ∈ set ts. Formula.is_Const t ∨ Formula.is_Var t) ⟹
    wf_rstate π M (Pred p ts) (pred_settled p ts π) (pred_verdicts p ts π)"
| wf_AntiJoin: "M = comp_op_r (λk. if k = 1 then M_α else M_β) (antijoin_op_r dn proj bufs) ⟹
    wf_rstate π M_α α dnα ooovα ⟹
    wf_rstate π M_β β dnβ ooovβ ⟹
    wf_antijoini_r dnα dnβ ooovα ooovβ α β dn proj attrs bufs ⟹
    wf_rstate π M (AntiJoin α β) (SSA dnα dnβ proj) (VVA ooovα ooovβ dnβ proj)"
| wf_Union: "M = comp_op_r (λk. if k = 1 then M_α else M_β) (union_op_r dn attrs X) ⟹
    wf_rstate π M_α α dnα ooovα ⟹
    wf_rstate π M_β β dnβ ooovβ ⟹
    wf_unioni_r dnα dnβ (UNION attrs ooovα ooovβ) α β dn attrs X ⟹
    wf_rstate π M (Union α β) (SSU dnα dnβ attrs) (UNION attrs ooovα ooovβ)"
| wf_Join: "M = comp_op_r (λk. if k = 1 then M_α else M_β) (join_op_r dn attrs bufs) ⟹
    wf_rstate π M_α α dnα ooovα ⟹
    wf_rstate π M_β β dnβ ooovβ ⟹
    wf_joini_r dnα dnβ ooovα ooovβ α β dn attrs bufs ⟹
    wf_rstate π M (Join α β) (SSJ dnα dnβ attrs) (JOIN attrs ooovα ooovβ)"
| wf_FilterEq: "M = comp_op_r (λk::1. M_α) (filtereq_op_r attrs neg t1 t2) ⟹
    wf_rstate π M_α α dnα ooovα ⟹
    attrs = fv_tra α ⟹
    Formula.fv_trm t1 ⊆ FV_tra α ⟹
    Formula.fv_trm t2 ⊆ FV_tra α ⟹
    wf_rstate π M (FilterEq α neg t1 t2) dnα (FILTER neg t1 t2 attrs ooovα)"
| wf_ExtendEq: "M = comp_op_r (λk::1. M_α) (extendeq_op_r attrs out_attrs x t) ⟹
    wf_rstate π M_α α dnα ooovα ⟹
    attrs = fv_tra α ⟹
    out_attrs = fv_tra (ExtendEq α x t) ⟹
    Formula.fv_trm t ⊆ FV_tra α ⟹
    wf_rstate π M (ExtendEq α x t) (EXTEND out_attrs attrs x t dnα) (EXTEND out_attrs attrs x t ooovα)"
| wf_Equality: "M = equality_op_r t1 t2 ⟹
    wf_tra (Equality t1 t2) ⟹
    wf_rstate π M (Equality t1 t2) (equality_settled t1 t2 π) (equality_verdicts t1 t2 π)"
| wf_Exists: "M = comp_op_r (λk::1. M_α) (exists_op_r attrs dnα X) ⟹
    wf_rstate π M_α α dnα ooovα ⟹
    wf_existsi_r α ooovα attrs X ⟹
    wf_rstate π M (Exists α) (SSE attrs dnα) (EXISTS attrs ooovα)"
| wf_Prev: "M = comp_op_r (λk::1. M_β) (prev_op_r I n obs dnβ pend) ⟹
    wf_rstate π M_β β dnβ ooovβ ⟹
    wf_previ_r I obs dnβ ooovβ n pend ⟹
    robs_reflects π obs ⟹
    n = card (FV_tra β) ⟹
    wf_rstate π M (Prev I β) (prev_settled (rτ π) n dnβ) (prev_emitted I (rτ π) ooovβ)"
| wf_Next: "M = comp_op_r (λk::1. M_β) (next_op_r I n obs dnβ pend) ⟹
    wf_rstate π M_β β dnβ ooovβ ⟹
    wf_nexti_r I obs dnβ ooovβ n pend ⟹
    robs_reflects π obs ⟹
    n = card (FV_tra β) ⟹
    wf_rstate π M (Next I β) (next_settled (rτ π) n dnβ) (next_emitted I (rτ π) ooovβ)"
| wf_Since: "M = comp_op_r (λk. if k = 1 then M_α else M_β)
      (relayout_op outp (since_op_r proj I n obs dnα dnβ vα vβ)) ⟹
    wf_rstate π M_α α dnα ooovα ⟹
    wf_rstate π M_β β dnβ ooovβ ⟹
    wf_sincei_r I obs ooovα ooovβ n vα vβ ⟹
    robs_reflects π obs ⟹
    n = card (FV_tra β) ⟹
    proj = perm_tuple (fv_tra β) (fv_tra α) ⟹
    outp = perm_tuple (fv_tra β) (fv_tra (Since α I β)) ⟹
    FV_tra α ⊆ FV_tra β ⟹
    wf_rstate π M (Since α I β)
      (apfst outp ` since_settled proj (rτ π) n dnα dnβ)
      (apfst outp ` since_emitted proj I (rτ π) ooovα ooovβ)"
| wf_Until: "M = comp_op_r (λk. if k = 1 then M_α else M_β)
      (relayout_op outp (until_op_r proj I n obs dnα dnβ vα vβ)) ⟹
    wf_rstate π M_α α dnα ooovα ⟹
    wf_rstate π M_β β dnβ ooovβ ⟹
    wf_untili_r I obs ooovα ooovβ n vα vβ ⟹
    robs_reflects π obs ⟹
    n = card (FV_tra β) ⟹
    proj = perm_tuple (fv_tra β) (fv_tra α) ⟹
    outp = perm_tuple (fv_tra β) (fv_tra (Until α I β)) ⟹
    FV_tra α ⊆ FV_tra β ⟹
    wf_rstate π M (Until α I β)
      (apfst outp ` until_settled proj I (rτ π) n dnα dnβ)
      (apfst outp ` until_emitted proj I (rτ π) ooovα ooovβ)"
| wf_NegSince: "M = comp_op_r (λk. if k = 1 then M_α else M_β)
      (relayout_op outp (negsince_op_r proj I n obs dnα dnβ vα vβ)) ⟹
    wf_rstate π M_α α dnα ooovα ⟹
    wf_rstate π M_β β dnβ ooovβ ⟹
    wf_negi_r I obs ooovα ooovβ n vα vβ ⟹
    robs_reflects π obs ⟹
    n = card (FV_tra β) ⟹
    proj = perm_tuple (fv_tra β) (fv_tra α) ⟹
    outp = perm_tuple (fv_tra β) (fv_tra (NegSince α I β)) ⟹
    FV_tra α ⊆ FV_tra β ⟹
    wf_rstate π M (NegSince α I β)
      (apfst outp ` since_settled proj (rτ π) n dnα dnβ)
      (apfst outp ` negsince_emitted proj I (rτ π) dnα ooovα ooovβ)"
| wf_NegUntil: "M = comp_op_r (λk. if k = 1 then M_α else M_β)
      (relayout_op outp (neguntil_op_r proj I n obs dnα dnβ vα vβ)) ⟹
    wf_rstate π M_α α dnα ooovα ⟹
    wf_rstate π M_β β dnβ ooovβ ⟹
    wf_negi_r I obs ooovα ooovβ n vα vβ ⟹
    robs_reflects π obs ⟹
    n = card (FV_tra β) ⟹
    proj = perm_tuple (fv_tra β) (fv_tra α) ⟹
    outp = perm_tuple (fv_tra β) (fv_tra (NegUntil α I β)) ⟹
    FV_tra α ⊆ FV_tra β ⟹
    wf_rstate π M (NegUntil α I β)
      (apfst outp ` until_settled proj I (rτ π) n dnα dnβ)
      (apfst outp ` neguntil_emitted proj I (rτ π) dnα ooovα ooovβ)"

lemma rτ_Some_rlength': "rτ π i = Some t ⟹ i < rlength π"
  by (simp add: rτ_Some_rlength)

lemma since_settled_index_rlength:
  assumes "(v, i) ∈ since_settled proj (rτ π) n dnα dnβ"
  shows "i < rlength π"
proof -
  have "rτ π i ≠ None" using assms unfolding since_settled_def by auto
  then show ?thesis by (rule rτ_Some_rlength)
qed

lemma until_settled_index_rlength:
  assumes "(v, i) ∈ until_settled proj I (rτ π) n dnα dnβ"
  shows "i < rlength π"
proof -
  obtain h where "i ≤ h" "∀j ≤ h. rτ π j ≠ None"
    using assms unfolding until_settled_def by blast
  then have "rτ π i ≠ None" by auto
  then show ?thesis by (rule rτ_Some_rlength)
qed

lemma SSE_pbnd:
  assumes d: "distinct attrs" and pb: "pbnd dn"
  shows "pbnd (SSE attrs dn)"
proof -
  obtain N where N: "∀(a, k) ∈ dn. k < N" using pb unfolding pbnd_def by blast
  have "∀(u, i) ∈ SSE attrs dn. i < N"
  proof clarify
    fix u i assume "(u, i) ∈ SSE attrs dn"
    then have len: "length u = length (filter (λx. x ≠ 0) attrs)"
      and allv: "∀v. length v = length attrs ∧
          perm_tuple attrs (filter (λx. x ≠ 0) attrs) v = u ⟶ (v, i) ∈ dn"
      unfolding SSE_def by auto
    define f where "f = the ∘ (Map.empty(filter (λx. x ≠ 0) attrs [↦] u))"
    define v where "v = map f attrs"
    have lv: "length v = length attrs" unfolding v_def by simp
    have pv: "perm_tuple attrs (filter (λx. x ≠ 0) attrs) v = u"
    proof -
      have sub: "set (filter (λx. x ≠ 0) attrs) ⊆ set attrs" by auto
      have "perm_tuple attrs (filter (λx. x ≠ 0) attrs) v = map f (filter (λx. x ≠ 0) attrs)"
        unfolding v_def by (rule perm_tuple_restrict[OF sub])
      also have "… = u"
        unfolding f_def using len d by (simp add: map_upds_map_same distinct_filter)
      finally show ?thesis .
    qed
    have "(v, i) ∈ dn" using allv lv pv by blast
    then show "i < N" using N by auto
  qed
  then show ?thesis unfolding pbnd_def by blast
qed

lemma wf_rstate_SS_pbnd:
  "wf_rstate π M φ SS VV ⟹ pbnd SS"
proof (induction rule: wf_rstate.induct)
  case (wf_Pred M p ts π)
  show ?case unfolding pbnd_def
    by (rule exI[of _ "rlength π"]) (auto simp: pred_settled_def dest: rsettled_rlength)
next
  case (wf_AntiJoin M M_α M_β dn proj bufs π α dnα ooovα β dnβ ooovβ attrs)
  have "SSA dnα dnβ proj ⊆ dnα" by (auto simp: SSA_def)
  then show ?case using pbnd_subset wf_AntiJoin.IH(1) by blast
next
  case (wf_Union M M_α M_β dn attrs X π α dnα ooovα β dnβ ooovβ)
  have "SSU dnα dnβ attrs ⊆ dnα" by (auto simp: SSU_def)
  then show ?case using pbnd_subset wf_Union.IH(1) by blast
next
  case (wf_Join M M_α M_β dn attrs bufs π α dnα ooovα β dnβ ooovβ)
  obtain N where N: "∀(a, k) ∈ dnα. k < N" using wf_Join.IH(1) unfolding pbnd_def by blast
  have "∀(u, i) ∈ SSJ dnα dnβ attrs. i < N" using N by (fastforce simp: SSJ_def JOIN_def)
  then show ?case unfolding pbnd_def by blast
next
  case (wf_FilterEq M M_α attrs neg t1 t2 π α dnα ooovα)
  show ?case using wf_FilterEq.IH by simp
next
  case (wf_ExtendEq M M_α attrs out_attrs x t π α dnα ooovα)
  obtain N where N: "∀(a, k) ∈ dnα. k < N" using wf_ExtendEq.IH unfolding pbnd_def by blast
  have "∀(u, i) ∈ EXTEND out_attrs attrs x t dnα. i < N" using N by (fastforce simp: EXTEND_def)
  then show ?case unfolding pbnd_def by blast
next
  case (wf_Equality M t1 t2 π)
  show ?case unfolding pbnd_def
    by (rule exI[of _ "rlength π"]) (auto simp: equality_settled_def dest: rτ_Some_rlength')
next
  case (wf_Exists M M_α attrs dnα X π α ooovα)
  have "attrs = fv_tra α" using wf_Exists.hyps(3) unfolding wf_existsi_r_def by simp
  then have d: "distinct attrs" by (simp add: distinct_fv_tra)
  show ?case by (rule SSE_pbnd[OF d wf_Exists.IH])
next
  case (wf_Prev M M_β I n obs dnβ pend π β ooovβ)
  show ?case unfolding pbnd_def
    by (rule exI[of _ "rlength π"]) (auto simp: prev_settled_def dest: rτ_Some_rlength')
next
  case (wf_Next M M_β I n obs dnβ pend π β ooovβ)
  show ?case unfolding pbnd_def
    by (rule exI[of _ "rlength π"]) (auto simp: next_settled_def dest: rτ_Some_rlength')
next
  case (wf_Since M M_α M_β outp proj I n obs dnα dnβ vα vβ π α ooovα β ooovβ)
  have "∀(u, i) ∈ apfst outp ` since_settled proj (rτ π) n dnα dnβ. i < rlength π"
    using since_settled_index_rlength by fastforce
  then show ?case unfolding pbnd_def by blast
next
  case (wf_Until M M_α M_β outp proj I n obs dnα dnβ vα vβ π α ooovα β ooovβ)
  have "∀(u, i) ∈ apfst outp ` until_settled proj I (rτ π) n dnα dnβ. i < rlength π"
    using until_settled_index_rlength by fastforce
  then show ?case unfolding pbnd_def by blast
next
  case (wf_NegSince M M_α M_β outp proj I n obs dnα dnβ vα vβ π α ooovα β ooovβ)
  have "∀(u, i) ∈ apfst outp ` since_settled proj (rτ π) n dnα dnβ. i < rlength π"
    using since_settled_index_rlength by fastforce
  then show ?case unfolding pbnd_def by blast
next
  case (wf_NegUntil M M_α M_β outp proj I n obs dnα dnβ vα vβ π α ooovα β ooovβ)
  have "∀(u, i) ∈ apfst outp ` until_settled proj I (rτ π) n dnα dnβ. i < rlength π"
    using until_settled_index_rlength by fastforce
  then show ?case unfolding pbnd_def by blast
qed

lemma wf_rstate_SS_arity:
  "wf_rstate π M φ SS VV ⟹ ∀(v, i) ∈ SS. length v = card (FV_tra φ)"
proof (induction rule: wf_rstate.induct)
  case (wf_Pred M p ts π)
  show ?case
  proof clarify
    fix v i assume "(v, i) ∈ pred_settled p ts π"
    then obtain w f where veq: "v = map (the ∘ f) (fv_tra (Pred p ts))" by (auto simp: pred_settled_def)
    show "length v = card (FV_tra (Pred p ts))"
      unfolding veq by (metis distinct_card distinct_fv_tra length_map)
  qed
next
  case (wf_AntiJoin M M_α M_β dn proj bufs π α dnα ooovα β dnβ ooovβ attrs)
  have fvsub: "FV_tra β ⊆ FV_tra α" using wf_AntiJoin.hyps(4) unfolding wf_antijoini_r_def by simp
  have fveq: "FV_tra (AntiJoin α β) = FV_tra α"
    using sane_union_absorb[OF fvsub distinct_fv_tra] by simp
  show ?case
  proof clarify
    fix v i assume "(v, i) ∈ SSA dnα dnβ proj"
    then have "(v, i) ∈ dnα" by (auto simp: SSA_def)
    then have "length v = card (FV_tra α)" using wf_AntiJoin.IH(1) by auto
    then show "length v = card (FV_tra (AntiJoin α β))" using fveq by simp
  qed
next
  case (wf_Union M M_α M_β dn attrs X π α dnα ooovα β dnβ ooovβ)
  have fveqαβ: "FV_tra α = FV_tra β" using wf_Union.hyps(4) unfolding wf_unioni_r_def by simp
  have sub: "FV_tra β ⊆ FV_tra α" using fveqαβ by blast
  have fveq: "FV_tra (Union α β) = FV_tra α"
    using sane_union_absorb[OF sub distinct_fv_tra] by simp
  show ?case
  proof clarify
    fix v i assume "(v, i) ∈ SSU dnα dnβ attrs"
    then have "(v, i) ∈ dnα" by (auto simp: SSU_def)
    then have "length v = card (FV_tra α)" using wf_Union.IH(1) by auto
    then show "length v = card (FV_tra (Union α β))" using fveq by simp
  qed
next
  case (wf_Join M M_α M_β dn attrs bufs π α dnα ooovα β dnβ ooovβ)
  have at1: "attrs 1 = fv_tra α" and at2: "attrs 2 = fv_tra β"
    using wf_Join.hyps(4) unfolding wf_joini_r_def by simp_all
  have cardj: "card (FV_tra (Join α β)) = length (sane_union (attrs 1) (attrs 2))"
    unfolding at1 at2 using distinct_card[OF distinct_fv_tra, of "Join α β"] by (simp del: set_fv_tra)
  show ?case
  proof clarify
    fix v i assume "(v, i) ∈ SSJ dnα dnβ attrs"
    then have "length v = length (sane_union (attrs 1) (attrs 2))"
      unfolding SSJ_def by (auto simp: JOIN_def)
    then show "length v = card (FV_tra (Join α β))" unfolding cardj .
  qed
next
  case (wf_FilterEq M M_α attrs neg t1 t2 π α dnα ooovα)
  have fveq: "FV_tra (FilterEq α neg t1 t2) = FV_tra α"
    using fv_tra_FilterEq[OF wf_FilterEq.hyps(4) wf_FilterEq.hyps(5)] by simp
  show ?case
  proof clarify
    fix v i assume "(v, i) ∈ dnα"
    then have "length v = card (FV_tra α)" using wf_FilterEq.IH by auto
    then show "length v = card (FV_tra (FilterEq α neg t1 t2))" using fveq by simp
  qed
next
  case (wf_ExtendEq M M_α attrs out_attrs x t π α dnα ooovα)
  have oa: "out_attrs = fv_tra (ExtendEq α x t)" by (rule wf_ExtendEq.hyps(4))
  have cardE: "card (FV_tra (ExtendEq α x t)) = length out_attrs"
    unfolding oa by (simp add: distinct_card[OF distinct_fv_tra] del: set_fv_tra)
  show ?case
  proof clarify
    fix v i assume "(v, i) ∈ EXTEND out_attrs attrs x t dnα"
    then have "length v = length out_attrs" by (auto simp: EXTEND_def ext_tuple_length)
    then show "length v = card (FV_tra (ExtendEq α x t))" using cardE by simp
  qed
next
  case (wf_Equality M t1 t2 π)
  have cardEq: "card (FV_tra (Equality t1 t2)) = length (fv_tra (Equality t1 t2))"
    using distinct_card[OF distinct_fv_tra, of "Equality t1 t2"] by (simp del: set_fv_tra)
  show ?case
  proof clarify
    fix v i assume "(v, i) ∈ equality_settled t1 t2 π"
    then have "length v = length (fv_tra (Equality t1 t2))" by (auto simp: equality_settled_def)
    then show "length v = card (FV_tra (Equality t1 t2))" using cardEq by simp
  qed
next
  case (wf_Exists M M_α attrs dnα X π α ooovα)
  have attrs_eq: "attrs = fv_tra α" using wf_Exists.hyps(3) unfolding wf_existsi_r_def by simp
  have cardE: "card (FV_tra (Exists α)) = length (filter (λx. x ≠ 0) attrs)"
    unfolding attrs_eq by (rule card_FV_tra_Exists)
  show ?case
  proof clarify
    fix v i assume "(v, i) ∈ SSE attrs dnα"
    then have "length v = length (filter (λx. x ≠ 0) attrs)" by (rule SSE_length)
    then show "length v = card (FV_tra (Exists α))" using cardE by simp
  qed
next
  case (wf_Prev M M_β I n obs dnβ pend π β ooovβ)
  show ?case using wf_Prev.hyps(5) by (auto simp: prev_settled_def fv_tra_def)
next
  case (wf_Next M M_β I n obs dnβ pend π β ooovβ)
  show ?case using wf_Next.hyps(5) by (auto simp: next_settled_def fv_tra_def)
next
  case (wf_Since M M_α M_β outp proj I n obs dnα dnβ vα vβ π α ooovα β ooovβ)
  have cardl: "card (FV_tra (Since α I β)) = length (fv_tra (Since α I β))"
    by (metis distinct_card distinct_fv_tra)
  show ?case unfolding wf_Since.hyps(8) cardl by (auto simp: since_settled_def)
next
  case (wf_Until M M_α M_β outp proj I n obs dnα dnβ vα vβ π α ooovα β ooovβ)
  have cardl: "card (FV_tra (Until α I β)) = length (fv_tra (Until α I β))"
    by (metis distinct_card distinct_fv_tra)
  show ?case unfolding wf_Until.hyps(8) cardl by (auto simp: until_settled_def)
next
  case (wf_NegSince M M_α M_β outp proj I n obs dnα dnβ vα vβ π α ooovα β ooovβ)
  have cardl: "card (FV_tra (NegSince α I β)) = length (fv_tra (NegSince α I β))"
    by (metis distinct_card distinct_fv_tra)
  show ?case unfolding wf_NegSince.hyps(8) cardl by (auto simp: since_settled_def)
next
  case (wf_NegUntil M M_α M_β outp proj I n obs dnα dnβ vα vβ π α ooovα β ooovβ)
  have cardl: "card (FV_tra (NegUntil α I β)) = length (fv_tra (NegUntil α I β))"
    by (metis distinct_card distinct_fv_tra)
  show ?case unfolding wf_NegUntil.hyps(8) cardl by (auto simp: until_settled_def)
qed

lemma wf_rstate_VV_arity:
  "wf_rstate π M φ SS VV ⟹ ∀(v, i) ∈ VV. length v = card (FV_tra φ)"
proof (induction rule: wf_rstate.induct)
  case (wf_Pred M p ts π)
  show ?case
  proof clarify
    fix v i assume "(v, i) ∈ pred_verdicts p ts π"
    then obtain u where veq: "v = map (the ∘ u) (fv_tra (Pred p ts))" by (auto simp: pred_verdicts_def)
    show "length v = card (FV_tra (Pred p ts))" unfolding veq by (simp del: fv_tra_simps)
  qed
next
  case (wf_AntiJoin M M_α M_β dn proj bufs π α dnα ooovα β dnβ ooovβ attrs)
  have fvsub: "FV_tra β ⊆ FV_tra α" using wf_AntiJoin.hyps(4) unfolding wf_antijoini_r_def by simp
  have fveq: "FV_tra (AntiJoin α β) = FV_tra α" using sane_union_absorb[OF fvsub distinct_fv_tra] by simp
  show ?case
  proof clarify
    fix v i assume "(v, i) ∈ VVA ooovα ooovβ dnβ proj"
    then have "(v, i) ∈ ooovα" by (auto simp: VVA_def ANTIJOIN_alt)
    then have "length v = card (FV_tra α)" using wf_AntiJoin.IH(1) by auto
    then show "length v = card (FV_tra (AntiJoin α β))" using fveq by simp
  qed
next
  case (wf_Union M M_α M_β dn attrs X π α dnα ooovα β dnβ ooovβ)
  have fveqαβ: "FV_tra α = FV_tra β" and at1: "attrs 1 = fv_tra α"
    using wf_Union.hyps(4) unfolding wf_unioni_r_def by simp_all
  have sub: "FV_tra β ⊆ FV_tra α" using fveqαβ by blast
  have fveq: "FV_tra (Union α β) = FV_tra α" using sane_union_absorb[OF sub distinct_fv_tra] by simp
  have cardU: "card (FV_tra (Union α β)) = length (attrs 1)"
    using fveq unfolding at1 by (simp add: distinct_card[OF distinct_fv_tra] del: set_fv_tra)
  show ?case
  proof clarify
    fix v i assume "(v, i) ∈ UNION attrs ooovα ooovβ"
    then consider (a) "(v, i) ∈ ooovα"
      | (b) w where "(w, i) ∈ ooovβ" "v = perm_tuple (attrs 2) (attrs 1) w"
      by (auto simp: UNION_def)
    then show "length v = card (FV_tra (Union α β))"
    proof cases
      case a
      then have "length v = card (FV_tra α)" using wf_Union.IH(1) by auto
      then show ?thesis using fveq by simp
    next
      case b
      then show ?thesis unfolding cardU by simp
    qed
  qed
next
  case (wf_Join M M_α M_β dn attrs bufs π α dnα ooovα β dnβ ooovβ)
  have at1: "attrs 1 = fv_tra α" and at2: "attrs 2 = fv_tra β"
    using wf_Join.hyps(4) unfolding wf_joini_r_def by simp_all
  have cardj: "card (FV_tra (Join α β)) = length (sane_union (attrs 1) (attrs 2))"
    unfolding at1 at2 using distinct_card[OF distinct_fv_tra, of "Join α β"] by (simp del: set_fv_tra)
  show ?case
  proof clarify
    fix v i assume "(v, i) ∈ JOIN attrs ooovα ooovβ"
    then have "length v = length (sane_union (attrs 1) (attrs 2))" by (auto simp: JOIN_def)
    then show "length v = card (FV_tra (Join α β))" unfolding cardj .
  qed
next
  case (wf_FilterEq M M_α attrs neg t1 t2 π α dnα ooovα)
  have fveq: "FV_tra (FilterEq α neg t1 t2) = FV_tra α"
    using fv_tra_FilterEq[OF wf_FilterEq.hyps(4) wf_FilterEq.hyps(5)] by simp
  show ?case
  proof clarify
    fix v i assume "(v, i) ∈ FILTER neg t1 t2 attrs ooovα"
    then have "(v, i) ∈ ooovα" by (auto simp: FILTER_def)
    then have "length v = card (FV_tra α)" using wf_FilterEq.IH by auto
    then show "length v = card (FV_tra (FilterEq α neg t1 t2))" using fveq by simp
  qed
next
  case (wf_ExtendEq M M_α attrs out_attrs x t π α dnα ooovα)
  have oa: "out_attrs = fv_tra (ExtendEq α x t)" by (rule wf_ExtendEq.hyps(4))
  have cardE: "card (FV_tra (ExtendEq α x t)) = length out_attrs"
    unfolding oa by (simp add: distinct_card[OF distinct_fv_tra] del: set_fv_tra)
  show ?case
  proof clarify
    fix v i assume "(v, i) ∈ EXTEND out_attrs attrs x t ooovα"
    then have "length v = length out_attrs" by (auto simp: EXTEND_def ext_tuple_length)
    then show "length v = card (FV_tra (ExtendEq α x t))" using cardE by simp
  qed
next
  case (wf_Equality M t1 t2 π)
  have cardEq: "card (FV_tra (Equality t1 t2)) = length (fv_tra (Equality t1 t2))"
    using distinct_card[OF distinct_fv_tra, of "Equality t1 t2"] by (simp del: set_fv_tra)
  show ?case
  proof clarify
    fix v i assume "(v, i) ∈ equality_verdicts t1 t2 π"
    then obtain u where veq: "v = map (the ∘ u) (fv_tra (Equality t1 t2))"
      by (auto simp: equality_verdicts_def)
    then have "length v = length (fv_tra (Equality t1 t2))" by simp
    then show "length v = card (FV_tra (Equality t1 t2))" using cardEq by simp
  qed
next
  case (wf_Exists M M_α attrs dnα X π α ooovα)
  have attrs_eq: "attrs = fv_tra α" using wf_Exists.hyps(3) unfolding wf_existsi_r_def by simp
  have cardE: "card (FV_tra (Exists α)) = length (filter (λx. x ≠ 0) attrs)"
    unfolding attrs_eq by (rule card_FV_tra_Exists)
  show ?case
  proof clarify
    fix v i assume "(v, i) ∈ EXISTS attrs ooovα"
    then have "length v = length (filter (λx. x ≠ 0) attrs)"
      by (auto simp: EXISTS_def length_perm_tuple)
    then show "length v = card (FV_tra (Exists α))" using cardE by simp
  qed
next
  case (wf_Prev M M_β I n obs dnβ pend π β ooovβ)
  show ?case using wf_Prev.IH by (auto simp: prev_emitted_def fv_tra_def)
next
  case (wf_Next M M_β I n obs dnβ pend π β ooovβ)
  show ?case using wf_Next.IH by (auto simp: next_emitted_def fv_tra_def)
next
  case (wf_Since M M_α M_β outp proj I n obs dnα dnβ vα vβ π α ooovα β ooovβ)
  have cardl: "card (FV_tra (Since α I β)) = length (fv_tra (Since α I β))"
    by (metis distinct_card distinct_fv_tra)
  show ?case unfolding wf_Since.hyps(8) cardl by (auto simp: since_emitted_def)
next
  case (wf_Until M M_α M_β outp proj I n obs dnα dnβ vα vβ π α ooovα β ooovβ)
  have cardl: "card (FV_tra (Until α I β)) = length (fv_tra (Until α I β))"
    by (metis distinct_card distinct_fv_tra)
  show ?case unfolding wf_Until.hyps(8) cardl by (auto simp: until_emitted_def)
next
  case (wf_NegSince M M_α M_β outp proj I n obs dnα dnβ vα vβ π α ooovα β ooovβ)
  have arβ: "∀(u, k) ∈ ooovβ. length u = n"
    using wf_NegSince.IH(2) wf_NegSince.hyps(6) by auto
  have cardl: "card (FV_tra (NegSince α I β)) = length (fv_tra (NegSince α I β))"
    by (metis distinct_card distinct_fv_tra)
  show ?case unfolding cardl
    using negsince_emitted_arity[OF arβ] wf_NegSince.hyps(6,8) by fastforce
next
  case (wf_NegUntil M M_α M_β outp proj I n obs dnα dnβ vα vβ π α ooovα β ooovβ)
  have arβ: "∀(u, k) ∈ ooovβ. length u = n"
    using wf_NegUntil.IH(2) wf_NegUntil.hyps(6) by auto
  have cardl: "card (FV_tra (NegUntil α I β)) = length (fv_tra (NegUntil α I β))"
    by (metis distinct_card distinct_fv_tra)
  show ?case unfolding cardl
    using neguntil_emitted_arity[OF arβ] wf_NegUntil.hyps(6,8) by fastforce
qed

theorem step_correct_r:
  "wf_rstate π M φ SS VV ⟹ extend_rt x π = Some π' ⟹ step M x = (out, M') ⟹
   ∃SS' VV'. wf_rstate π' M' φ SS' VV' ∧
   rvalid_outputs SS (card (FV_tra φ)) out ∧
   VV ⊆ VV' ∧
   {(v, i). routput.Val i v ∈ set out} = VV' - VV ∧
   rvalid_claims (claims_of out) SS SS'"
proof (induct π M φ SS VV arbitrary: x π' out M' rule: wf_rstate.induct)
  case (wf_Pred M_Pred pred terms π)
  have vc': "∀t∈set terms. trm.is_Var t ∨ trm.is_Const t" using wf_Pred(2) by blast
  show ?case
  proof (cases x)
    case (Val q i v)
    have ext: "extend_rt (rpin.Val q i v) π = Some π'"
      using wf_Pred(3) Val by simp
    have step: "step M_Pred x = (if pred = q then map (routput.Val i) (match terms v) else [], pred_op_r pred terms)"
      using wf_Pred(1) Val by simp
    with wf_Pred(4) have out: "out = (if pred = q then map (routput.Val i) (match terms v) else [])"
      and m': "M' = pred_op_r pred terms" by auto
    have wf: "wf_rstate π' M' (Pred pred terms) (pred_settled pred terms π') (pred_verdicts pred terms π')"
      unfolding m' by (rule wf_rstate.wf_Pred[OF refl wf_Pred(2)])
    have gam: "rΓ π' j = (if j = i then insert (q, v) (rΓ π j) else rΓ π j)" for j
      by (rule extend_rt_Val_facts(1)[OF ext])
    have vl: "rvalid_pin (rpin.Val q i v) π" by (rule extend_rt_Some_valid[OF ext])
    have gnew: "(q, v) ∉ rΓ π i" and uns: "((q, v), i) ∉ rsettled π" using vl by simp_all
    have st': "rsettled π' = rsettled π" by (rule extend_rt_Val_facts(3)[OF ext])
    have SSeq: "pred_settled pred terms π' = pred_settled pred terms π"
      unfolding pred_settled_def st' by (rule refl)
    have fvname: "fv_tra (Pred STR '''' terms) = fv_tra (Pred pred terms)" by simp
    have vals: "⋀w. routput.Val i w ∈ set out ⟹ length w = card (FV_tra (Pred pred terms))"
      unfolding out by (auto simp del: fv_tra_simps simp: fvname distinct_card[OF distinct_fv_tra] split: option.splits if_splits)
    have pairfresh: "(map (the ∘ f) (fv_tra (Pred pred terms)), i) ∉ pred_settled pred terms π"
      if m: "Monitor.match terms v = Some f" and pq: "pred = q" for f
    proof
      assume "(map (the ∘ f) (fv_tra (Pred pred terms)), i) ∈ pred_settled pred terms π"
      then obtain w' f' where w': "((pred, w'), i) ∈ rsettled π"
        and m'': "Monitor.match terms w' = Some f'"
        and tup: "map (the ∘ f) (fv_tra (Pred pred terms)) = map (the ∘ f') (fv_tra (Pred pred terms))"
        unfolding pred_settled_def by auto
      have "v = w'" by (rule match_args_eq[OF vc' m m'' tup])
      then show False using w' uns pq by simp
    qed
    have vo: "rvalid_outputs (pred_settled pred terms π) (card (FV_tra (Pred pred terms))) out"
    proof (cases "pred = q")
      case False then show ?thesis unfolding out by simp
    next
      case True
      show ?thesis
      proof (cases "Monitor.match terms v")
        case None then show ?thesis unfolding out using True by simp
      next
        case (Some f)
        show ?thesis unfolding out using True Some vals[unfolded out] pairfresh[OF Some True]
          by (auto simp: fvname)
      qed
    qed
    have cl: "claims_of out = {}"
      unfolding out by (simp split: if_splits)
    have va: "rvalid_claims (claims_of out) (pred_settled pred terms π) (pred_settled pred terms π')"
      unfolding cl SSeq by (rule rvalid_claims_empty)
    have mono: "pred_verdicts pred terms π ⊆ pred_verdicts pred terms π'"
      unfolding pred_verdicts_def using gam by auto
    have oe: "{(w, j). routput.Val j w ∈ set out} = pred_verdicts pred terms π' - pred_verdicts pred terms π"
    proof (cases "pred = q")
      case False
      then have "out = []" unfolding out by simp
      moreover have "pred_verdicts pred terms π' = pred_verdicts pred terms π"
        using False by (auto simp: pred_verdicts_def gam)
      ultimately show ?thesis by simp
    next
      case True
      show ?thesis
      proof (cases "Monitor.match terms v")
        case None
        have o: "out = []" unfolding out using True None by simp
        have nomatch: "map (eval_trm u) terms ≠ v" if "FV_tra (Pred pred terms) ⊆ dom u" for u
          using match_NoneD[OF None vc'] that
          by (auto simp: fvname[symmetric] dest: map_eq_imp_length_eq)
        have "pred_verdicts pred terms π' = pred_verdicts pred terms π"
          using gam gnew True nomatch by (auto simp: pred_verdicts_def)
        then show ?thesis unfolding o by simp
      next
        case (Some f)
        have sd: "dom f = FV_tra (Pred pred terms)" "map (eval_trm f) terms = v"
          using match_SomeD[OF Some vc'] by (auto simp: fvname[symmetric])
        have o: "out = [routput.Val i (map (the o f) (fv_tra (Pred pred terms)))]"
          unfolding out using True Some by (simp add: fvname)
        have tvar: "trm.Var x ∈ set terms" if "x ∈ FV_tra (Pred pred terms)" for x
        proof -
          from that obtain t where "t ∈ set terms" "x ∈ fv_trm t" by (auto simp: fv_tra_def)
          with vc' show ?thesis by (cases t) auto
        qed
        have vw: "map (the o u) (fv_tra (Pred pred terms)) = map (the o f) (fv_tra (Pred pred terms))"
          if "map (eval_trm u) terms = v" for u
          by (smt (verit, del_insts) Base.eval_trm.simps(1) comp_def map_eq_conv sd(2) that tvar)
        have veval: "map (eval_trm u) terms = v"
          if uv: "map (the o u) (fv_tra (Pred pred terms)) = map (the o f) (fv_tra (Pred pred terms))"
          and du: "FV_tra (Pred pred terms) ⊆ dom u" for u
        proof -
          have uf: "u x = f x" if xf: "x ∈ FV_tra (Pred pred terms)" for x
          proof -
            have "∀t∈set (fv_tra (Pred pred terms)). (the o u) t = (the o f) t"
              using uv by simp
            then have "the (u x) = the (f x)" using xf by (auto simp: comp_def)
            moreover have "u x ≠ None" "f x ≠ None" using du sd(1) xf by (auto simp: domIff)
            ultimately show ?thesis by (cases "u x"; cases "f x") auto
          qed
          have "map (eval_trm u) terms = map (eval_trm f) terms"
            by (intro map_cong refl eval_trm_cong ballI uf) (auto simp: fv_tra_def)
          then show ?thesis using sd(2) by simp
        qed
        have diff: "pred_verdicts pred terms π' - pred_verdicts pred terms π
            = {(map (the o f) (fv_tra (Pred pred terms)), i)}"
        proof (intro equalityI subsetI)
          fix y assume "y ∈ pred_verdicts pred terms π' - pred_verdicts pred terms π"
          then obtain u j where u: "y = (map (the o u) (fv_tra (Pred pred terms)), j)"
              "(pred, map (eval_trm u) terms) ∈ rΓ π' j" "FV_tra (Pred pred terms) ⊆ dom u"
              and ni: "(map (the o u) (fv_tra (Pred pred terms)), j) ∉ pred_verdicts pred terms π"
            by (auto simp: pred_verdicts_def) metis
          have "(pred, map (eval_trm u) terms) ∉ rΓ π j"
            using u(3) ni by (auto simp: pred_verdicts_def)
          with u(2) gam True have "j = i" "map (eval_trm u) terms = v" by (auto split: if_splits)
          then show "y ∈ {(map (the o f) (fv_tra (Pred pred terms)), i)}" using u(1) vw by simp
        next
          fix y assume "y ∈ {(map (the o f) (fv_tra (Pred pred terms)), i)}"
          then have y: "y = (map (the o f) (fv_tra (Pred pred terms)), i)" by simp
          have in': "y ∈ pred_verdicts pred terms π'"
            unfolding y using sd gam True by (auto simp: pred_verdicts_def) blast
          have "y ∉ pred_verdicts pred terms π"
          proof
            assume "y ∈ pred_verdicts pred terms π"
            then obtain u where "map (the o u) (fv_tra (Pred pred terms)) = map (the o f) (fv_tra (Pred pred terms))"
                "(pred, map (eval_trm u) terms) ∈ rΓ π i" "FV_tra (Pred pred terms) ⊆ dom u"
              unfolding y by (auto simp: pred_verdicts_def) blast
            then have "(q, v) ∈ rΓ π i" using veval True by simp
            with gnew show False by simp
          qed
          with in' show "y ∈ pred_verdicts pred terms π' - pred_verdicts pred terms π" by simp
        qed
        show ?thesis unfolding o diff by auto
      qed
    qed
    from wf vo mono oe va show ?thesis
      by (intro exI[of _ "pred_settled pred terms π'"] exI[of _ "pred_verdicts pred terms π'"]) blast
  next
    case (Adv A)
    have ext: "extend_rt (rpin.Adv A) π = Some π'"
      using wf_Pred(3) Adv by simp
    define C where "C = {(u, i). ∃w f. ((pred, w), i) ∈ A ∧ Monitor.match terms w = Some f ∧
                          u = map (the ∘ f) (fv_tra (Pred pred terms))}"
    have step: "step M_Pred x = ([routput.Adv C], pred_op_r pred terms)"
      using wf_Pred(1) Adv unfolding C_def by simp
    with wf_Pred(4) have out: "out = [routput.Adv C]" and m': "M' = pred_op_r pred terms" by auto
    have wf: "wf_rstate π' M' (Pred pred terms) (pred_settled pred terms π') (pred_verdicts pred terms π')"
      unfolding m' by (rule wf_rstate.wf_Pred[OF refl wf_Pred(2)])
    have vl: "rvalid_pin (rpin.Adv A) π" by (rule extend_rt_Some_valid[OF ext])
    have AS: "A ∩ rsettled π = {}" using vl by simp
    note facts = extend_rt_Adv_facts[OF ext]
    have veq: "pred_verdicts pred terms π' = pred_verdicts pred terms π"
      unfolding pred_verdicts_def facts(1) by (rule refl)
    have SS'eq: "pred_settled pred terms π' = pred_settled pred terms π ∪ C"
      unfolding pred_settled_def C_def facts(4) by auto
    have fresh: "C ∩ pred_settled pred terms π = {}"
    proof (rule equals0I)
      fix y assume "y ∈ C ∩ pred_settled pred terms π"
      then obtain u i where y: "y = (u, i)"
        and inC: "(u, i) ∈ C" and inS: "(u, i) ∈ pred_settled pred terms π" by (cases y) auto
      from inC obtain w f where w: "((pred, w), i) ∈ A" "Monitor.match terms w = Some f"
        and uf: "u = map (the ∘ f) (fv_tra (Pred pred terms))" unfolding C_def by auto
      from inS obtain w' f' where w': "((pred, w'), i) ∈ rsettled π" "Monitor.match terms w' = Some f'"
        and uf': "u = map (the ∘ f') (fv_tra (Pred pred terms))" unfolding pred_settled_def by auto
      have tup: "map (the ∘ f) (fv_tra (Pred pred terms)) = map (the ∘ f') (fv_tra (Pred pred terms))"
        by (metis uf uf')
      have "w = w'" by (rule match_args_eq[OF vc' w(2) w'(2) tup])
      then show False using w(1) w'(1) AS by auto
    qed
    have vo: "rvalid_outputs (pred_settled pred terms π) (card (FV_tra (Pred pred terms))) out"
      unfolding out using fresh by simp
    have va: "rvalid_claims (claims_of out) (pred_settled pred terms π) (pred_settled pred terms π')"
      unfolding out SS'eq using fresh by (auto simp: rvalid_claims_def)
    from wf vo veq va show ?thesis unfolding out
      by (intro exI[of _ "pred_settled pred terms π'"] exI[of _ "pred_verdicts pred terms π'"]) simp
  next
    case (TS i t)
    have ext: "extend_rt (rpin.TS i t) π = Some π'"
      using wf_Pred(3) TS by simp
    have step: "step M_Pred x = ([], pred_op_r pred terms)"
      using wf_Pred(1) TS by simp
    with wf_Pred(4) have out: "out = []" and m': "M' = pred_op_r pred terms" by auto
    have wf: "wf_rstate π' M' (Pred pred terms) (pred_settled pred terms π') (pred_verdicts pred terms π')"
      unfolding m' by (rule wf_rstate.wf_Pred[OF refl wf_Pred(2)])
    note facts = extend_rt_TS_facts[OF ext]
    have veq: "pred_verdicts pred terms π' = pred_verdicts pred terms π"
      unfolding pred_verdicts_def facts(2) by (rule refl)
    have SSeq: "pred_settled pred terms π' = pred_settled pred terms π"
      unfolding pred_settled_def facts(3) by (rule refl)
    from wf veq SSeq show ?thesis unfolding out
      by (intro exI[of _ "pred_settled pred terms π'"] exI[of _ "pred_verdicts pred terms π'"])
         (simp add: rvalid_claims_empty)
  qed
next
  case (wf_AntiJoin M M_α M_β dn proj bufs π α dnα ooovα β dnβ ooovβ attrs)
  obtain oα Mα' where sα: "step M_α x = (oα, Mα')" by (metis surj_pair)
  obtain oβ Mβ' where sβ: "step M_β x = (oβ, Mβ')" by (metis surj_pair)
  define insq :: "(2, event_data) rinput list" where "insq = rii x @ map (roi 2) oβ @ map (roi 1) oα"
  obtain outI opI where sI: "steps (antijoin_op_r dn proj bufs) insq = (outI, opI)" by (metis surj_pair)
  have sα': "step ((λk::2. if k = 1 then M_α else M_β) 1) x = (oα, Mα')" using sα by simp
  have sβ': "step ((λk::2. if k = 1 then M_α else M_β) 2) x = (oβ, Mβ')" using sβ by simp
  have fnup: "((λk::2. if k = 1 then M_α else M_β)(1 := Mα', 2 := Mβ')) = (λk. if k = 1 then Mα' else Mβ')"
    by (rule ext) (auto simp: fun_upd_def dest: not1_2_eq_2)
  have compstep: "step M x = (outI, comp_op_r (λk::2. if k = 1 then Mα' else Mβ') opI)"
    using comp_op_r_step_2[OF sα' sβ' sI[unfolded insq_def]] wf_AntiJoin(1) fnup by simp
  have outeq: "out = outI" and M'eq: "M' = comp_op_r (λk::2. if k = 1 then Mα' else Mβ') opI"
    using wf_AntiJoin(8) compstep by auto
  from wf_AntiJoin(3)[OF wf_AntiJoin(7) sα] obtain SSα' VVα' where
    wfα': "wf_rstate π' Mα' α SSα' VVα'" and
    voα: "rvalid_outputs dnα (card (FV_tra α)) oα" and
    monα: "ooovα ⊆ VVα'" and
    vdα: "{(v, i). routput.Val i v ∈ set oα} = VVα' - ooovα" and
    vcα: "rvalid_claims (claims_of oα) dnα SSα'" by blast
  from wf_AntiJoin(5)[OF wf_AntiJoin(7) sβ] obtain SSβ' VVβ' where
    wfβ': "wf_rstate π' Mβ' β SSβ' VVβ'" and
    voβ: "rvalid_outputs dnβ (card (FV_tra β)) oβ" and
    monβ: "ooovβ ⊆ VVβ'" and
    vdβ: "{(v, i). routput.Val i v ∈ set oβ} = VVβ' - ooovβ" and
    vcβ: "rvalid_claims (claims_of oβ) dnβ SSβ'" by blast
  have dn1: "dn 1 = dnα" and dn2: "dn 2 = dnβ" and attrs1: "attrs 1 = fv_tra α"
    and attrs2: "attrs 2 = fv_tra β" and fv_sub: "FV_tra β ⊆ FV_tra α"
    using wf_AntiJoin(6) unfolding wf_antijoini_r_def by simp_all
  have cardα: "card (FV_tra α) = length (attrs 1)" unfolding attrs1 by (simp add: distinct_card)
  have cardβ: "card (FV_tra β) = length (attrs 2)" unfolding attrs2 by (simp add: distinct_card)
  have v2: "rvalid_inputs dn attrs (map (roi 2) oβ)"
    by (rule rvalid_outputs_rvalid_inputs[OF voβ]) (rule dn2[symmetric], rule cardβ)
  have v1: "rvalid_inputs dn attrs (map (roi 1) oα)"
    by (rule rvalid_outputs_rvalid_inputs[OF voα]) (rule dn1[symmetric], rule cardα)
  have loc1: "rin_D dn (map (roi 2) oβ) 1 = dn 1" by (rule rin_D_map_roi_other) simp
  have v1': "rvalid_inputs (rin_D dn (map (roi 2) oβ)) attrs (map (roi 1) oα)"
  proof -
    have "rvalid_inputs (rin_D dn (map (roi 2) oβ)) attrs (map (roi 1) oα) = rvalid_inputs dn attrs (map (roi 1) oα)"
      by (rule rvalid_inputs_map_roi_cong) (rule loc1)
    then show ?thesis using v1 by simp
  qed
  have vinsq: "rvalid_inputs dn attrs insq"
    unfolding insq_def by (simp add: rvalid_inputs_append v2 v1')
  note ajall = antijoin_op_r_steps[OF wf_AntiJoin(6) vinsq sI]
  note ajVO = ajall[THEN conjunct1]
  note ajState = ajall[THEN conjunct2, THEN conjunct1]
  note ajVD = ajall[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note ajClaim = ajall[THEN conjunct2, THEN conjunct2, THEN conjunct2]
  have inA1: "InA 1 insq = claims_of oα" and inA2: "InA 2 insq = claims_of oβ"
    and inV1: "InV 1 insq = {(v, i). routput.Val i v ∈ set oα}"
    and inV2: "InV 2 insq = {(v, i). routput.Val i v ∈ set oβ}"
    unfolding insq_def by simp_all
  have SSα'eq: "dnα ∪ InA 1 insq = SSα'" using vcα unfolding rvalid_claims_def inA1 by auto
  have SSβ'eq: "dnβ ∪ InA 2 insq = SSβ'" using vcβ unfolding rvalid_claims_def inA2 by auto
  have VVα'eq: "ooovα ∪ InV 1 insq = VVα'" using vdα monα unfolding inV1 by auto
  have VVβ'eq: "ooovβ ∪ InV 2 insq = VVβ'" using vdβ monβ unfolding inV2 by auto
  from ajState obtain dn' bufs' where opI_eq: "opI = antijoin_op_r dn' proj bufs'"
    and wfaj': "wf_antijoini_r (dnα ∪ InA 1 insq) (dnβ ∪ InA 2 insq)
          (ooovα ∪ InV 1 insq) (ooovβ ∪ InV 2 insq) α β dn' proj attrs bufs'" by blast
  have wfstate: "wf_rstate π' M' (AntiJoin α β) (SSA SSα' SSβ' proj) (VVA VVα' VVβ' SSβ' proj)"
  proof (rule wf_rstate.wf_AntiJoin)
    show "M' = comp_op_r (λk. if k = 1 then Mα' else Mβ') (antijoin_op_r dn' proj bufs')"
      using M'eq opI_eq by simp
    show "wf_rstate π' Mα' α SSα' VVα'" by (rule wfα')
    show "wf_rstate π' Mβ' β SSβ' VVβ'" by (rule wfβ')
    show "wf_antijoini_r SSα' SSβ' VVα' VVβ' α β dn' proj attrs bufs'"
      using wfaj' unfolding SSα'eq SSβ'eq VVα'eq VVβ'eq .
  qed
  have card_aj: "card (FV_tra (AntiJoin α β)) = length (attrs 1)"
  proof -
    have "fv_tra (AntiJoin α β) = fv_tra α" using fv_sub by (simp add: sane_union_absorb)
    then show ?thesis unfolding attrs1 by (simp add: distinct_card)
  qed
  have vo: "rvalid_outputs (SSA dnα dnβ proj) (card (FV_tra (AntiJoin α β))) out"
    using ajVO outeq card_aj by simp
  have valdisjβ: "{(v, i). routput.Val i v ∈ set oβ} ∩ dnβ = {}"
    by (rule rvalid_outputs_Val_disjoint[OF voβ])
  have VVβ'_alt: "VVβ' = ooovβ ∪ {(v, i). routput.Val i v ∈ set oβ}" using VVβ'eq inV2 by simp
  have dnβsub: "dnβ ⊆ SSβ'" using vcβ unfolding rvalid_claims_def by simp
  have mono: "VVA ooovα ooovβ dnβ proj ⊆ VVA VVα' VVβ' SSβ' proj"
    unfolding VVA_def ANTIJOIN_alt VVβ'_alt using monα dnβsub valdisjβ by auto
  have freshα: "{(v, i). routput.Val i v ∈ set oα} ∩ ooovα = {}" using vdα by auto
  have oldα: "ooovα - InV 1 insq = ooovα" using freshα unfolding inV1 by auto
  have vd: "{(v, i). routput.Val i v ∈ set out} = VVA VVα' VVβ' SSβ' proj - VVA ooovα ooovβ dnβ proj"
    using ajVD outeq oldα VVα'eq VVβ'eq SSβ'eq by simp
  have vc: "rvalid_claims (claims_of out) (SSA dnα dnβ proj) (SSA SSα' SSβ' proj)"
    using ajClaim outeq SSα'eq SSβ'eq by simp
  show ?case
  proof (rule exI[of _ "SSA SSα' SSβ' proj"], rule exI[of _ "VVA VVα' VVβ' SSβ' proj"], intro conjI)
    show "wf_rstate π' M' (AntiJoin α β) (SSA SSα' SSβ' proj) (VVA VVα' VVβ' SSβ' proj)" by (rule wfstate)
    show "rvalid_outputs (SSA dnα dnβ proj) (card (FV_tra (AntiJoin α β))) out" by (rule vo)
    show "VVA ooovα ooovβ dnβ proj ⊆ VVA VVα' VVβ' SSβ' proj" by (rule mono)
    show "{(v, i). routput.Val i v ∈ set out} = VVA VVα' VVβ' SSβ' proj - VVA ooovα ooovβ dnβ proj" by (rule vd)
    show "rvalid_claims (claims_of out) (SSA dnα dnβ proj) (SSA SSα' SSβ' proj)" by (rule vc)
  qed
next
  case (wf_Union M M_α M_β dn attrs X π α dnα ooovα β dnβ ooovβ)
  obtain oα Mα' where sα: "step M_α x = (oα, Mα')" by (metis surj_pair)
  obtain oβ Mβ' where sβ: "step M_β x = (oβ, Mβ')" by (metis surj_pair)
  define insq :: "(2, event_data) rinput list" where "insq = rii x @ map (roi 2) oβ @ map (roi 1) oα"
  obtain outI opI where sI: "steps (union_op_r dn attrs X) insq = (outI, opI)" by (metis surj_pair)
  have sα': "step ((λk::2. if k = 1 then M_α else M_β) 1) x = (oα, Mα')" using sα by simp
  have sβ': "step ((λk::2. if k = 1 then M_α else M_β) 2) x = (oβ, Mβ')" using sβ by simp
  have fnup: "((λk::2. if k = 1 then M_α else M_β)(1 := Mα', 2 := Mβ')) = (λk. if k = 1 then Mα' else Mβ')"
    by (rule ext) (auto simp: fun_upd_def dest: not1_2_eq_2)
  have compstep: "step M x = (outI, comp_op_r (λk::2. if k = 1 then Mα' else Mβ') opI)"
    using comp_op_r_step_2[OF sα' sβ' sI[unfolded insq_def]] wf_Union(1) fnup by simp
  have outeq: "out = outI" and M'eq: "M' = comp_op_r (λk::2. if k = 1 then Mα' else Mβ') opI"
    using wf_Union(8) compstep by auto
  from wf_Union(3)[OF wf_Union(7) sα] obtain SSα' VVα' where
    wfα': "wf_rstate π' Mα' α SSα' VVα'" and voα: "rvalid_outputs dnα (card (FV_tra α)) oα" and
    monα: "ooovα ⊆ VVα'" and vdα: "{(v, i). routput.Val i v ∈ set oα} = VVα' - ooovα" and
    vcα: "rvalid_claims (claims_of oα) dnα SSα'" by blast
  from wf_Union(5)[OF wf_Union(7) sβ] obtain SSβ' VVβ' where
    wfβ': "wf_rstate π' Mβ' β SSβ' VVβ'" and voβ: "rvalid_outputs dnβ (card (FV_tra β)) oβ" and
    monβ: "ooovβ ⊆ VVβ'" and vdβ: "{(v, i). routput.Val i v ∈ set oβ} = VVβ' - ooovβ" and
    vcβ: "rvalid_claims (claims_of oβ) dnβ SSβ'" by blast
  have dn1: "dn 1 = dnα" and dn2: "dn 2 = dnβ" and attrs1: "attrs 1 = fv_tra α"
    and attrs2: "attrs 2 = fv_tra β" and afv: "FV_tra α = FV_tra β"
    using wf_Union(6) unfolding wf_unioni_r_def by simp_all
  have cardα: "card (FV_tra α) = length (attrs 1)" unfolding attrs1 by (simp add: distinct_card)
  have cardβ: "card (FV_tra β) = length (attrs 2)" unfolding attrs2 by (simp add: distinct_card)
  have v2: "rvalid_inputs dn attrs (map (roi 2) oβ)"
    by (rule rvalid_outputs_rvalid_inputs[OF voβ]) (rule dn2[symmetric], rule cardβ)
  have v1: "rvalid_inputs dn attrs (map (roi 1) oα)"
    by (rule rvalid_outputs_rvalid_inputs[OF voα]) (rule dn1[symmetric], rule cardα)
  have loc1: "rin_D dn (map (roi 2) oβ) 1 = dn 1" by (rule rin_D_map_roi_other) simp
  have v1': "rvalid_inputs (rin_D dn (map (roi 2) oβ)) attrs (map (roi 1) oα)"
  proof -
    have "rvalid_inputs (rin_D dn (map (roi 2) oβ)) attrs (map (roi 1) oα) = rvalid_inputs dn attrs (map (roi 1) oα)"
      by (rule rvalid_inputs_map_roi_cong) (rule loc1)
    then show ?thesis using v1 by simp
  qed
  have vinsq: "rvalid_inputs dn attrs insq"
    unfolding insq_def by (simp add: rvalid_inputs_append v2 v1')
  note ujall = union_op_r_steps[OF wf_Union(6) vinsq sI]
  note ujVO = ujall[THEN conjunct1]
  note ujState = ujall[THEN conjunct2, THEN conjunct1]
  note ujVD = ujall[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note ujClaim = ujall[THEN conjunct2, THEN conjunct2, THEN conjunct2]
  have inA1: "InA 1 insq = claims_of oα" and inA2: "InA 2 insq = claims_of oβ"
    and inV1: "InV 1 insq = {(v, i). routput.Val i v ∈ set oα}"
    and inV2: "InV 2 insq = {(v, i). routput.Val i v ∈ set oβ}"
    unfolding insq_def by simp_all
  have SSα'eq: "dnα ∪ InA 1 insq = SSα'" using vcα unfolding rvalid_claims_def inA1 by auto
  have SSβ'eq: "dnβ ∪ InA 2 insq = SSβ'" using vcβ unfolding rvalid_claims_def inA2 by auto
  have VVα'eq: "ooovα ∪ {(v, i). routput.Val i v ∈ set oα} = VVα'" using vdα monα by auto
  have VVβ'eq: "ooovβ ∪ {(v, i). routput.Val i v ∈ set oβ} = VVβ'" using vdβ monβ by auto
  have ooovUN: "UNION attrs ooovα ooovβ ∪ UNION attrs (InV 1 insq) (InV 2 insq) = UNION attrs VVα' VVβ'"
    unfolding inV1 inV2 VVα'eq[symmetric] VVβ'eq[symmetric] by (auto simp: UNION_def)
  from ujState obtain dn' X' where opI_eq: "opI = union_op_r dn' attrs X'" and
    wfuj': "wf_unioni_r (dnα ∪ InA 1 insq) (dnβ ∪ InA 2 insq)
          (UNION attrs ooovα ooovβ ∪ UNION attrs (InV 1 insq) (InV 2 insq)) α β dn' attrs X'" by blast
  have wfstate: "wf_rstate π' M' (Union α β) (SSU SSα' SSβ' attrs) (UNION attrs VVα' VVβ')"
  proof (rule wf_rstate.wf_Union)
    show "M' = comp_op_r (λk. if k = 1 then Mα' else Mβ') (union_op_r dn' attrs X')"
      using M'eq opI_eq by simp
    show "wf_rstate π' Mα' α SSα' VVα'" by (rule wfα')
    show "wf_rstate π' Mβ' β SSβ' VVβ'" by (rule wfβ')
    show "wf_unioni_r SSα' SSβ' (UNION attrs VVα' VVβ') α β dn' attrs X'"
      using wfuj' unfolding SSα'eq SSβ'eq ooovUN .
  qed
  have card_u: "card (FV_tra (Union α β)) = length (attrs 1)"
  proof -
    have "fv_tra (Union α β) = fv_tra α" using afv by (simp add: sane_union_absorb)
    then show ?thesis unfolding attrs1 by (simp add: distinct_card)
  qed
  have vo: "rvalid_outputs (SSU dnα dnβ attrs) (card (FV_tra (Union α β))) out"
    using ujVO outeq card_u by simp
  have vd: "{(v, i). routput.Val i v ∈ set out} = UNION attrs VVα' VVβ' - UNION attrs ooovα ooovβ"
  proof -
    have "{(v, i). routput.Val i v ∈ set out} = UNION attrs (InV 1 insq) (InV 2 insq) - UNION attrs ooovα ooovβ"
      using ujVD outeq by simp
    also have "… = UNION attrs VVα' VVβ' - UNION attrs ooovα ooovβ"
      unfolding inV1 inV2 VVα'eq[symmetric] VVβ'eq[symmetric] by (auto simp: UNION_def)
    finally show ?thesis .
  qed
  have mono: "UNION attrs ooovα ooovβ ⊆ UNION attrs VVα' VVβ'"
    using monα monβ unfolding VVα'eq[symmetric] VVβ'eq[symmetric] by (auto simp: UNION_def)
  have vc: "rvalid_claims (claims_of out) (SSU dnα dnβ attrs) (SSU SSα' SSβ' attrs)"
    using ujClaim outeq SSα'eq SSβ'eq by simp
  show ?case
  proof (rule exI[of _ "SSU SSα' SSβ' attrs"], rule exI[of _ "UNION attrs VVα' VVβ'"], intro conjI)
    show "wf_rstate π' M' (Union α β) (SSU SSα' SSβ' attrs) (UNION attrs VVα' VVβ')" by (rule wfstate)
    show "rvalid_outputs (SSU dnα dnβ attrs) (card (FV_tra (Union α β))) out" by (rule vo)
    show "UNION attrs ooovα ooovβ ⊆ UNION attrs VVα' VVβ'" by (rule mono)
    show "{(v, i). routput.Val i v ∈ set out} = UNION attrs VVα' VVβ' - UNION attrs ooovα ooovβ" by (rule vd)
    show "rvalid_claims (claims_of out) (SSU dnα dnβ attrs) (SSU SSα' SSβ' attrs)" by (rule vc)
  qed
next
  case (wf_Join M M_α M_β dn attrs bufs π α dnα ooovα β dnβ ooovβ)
  obtain oα Mα' where sα: "step M_α x = (oα, Mα')" by (metis surj_pair)
  obtain oβ Mβ' where sβ: "step M_β x = (oβ, Mβ')" by (metis surj_pair)
  define insq :: "(2, event_data) rinput list" where "insq = rii x @ map (roi 2) oβ @ map (roi 1) oα"
  obtain outI opI where sI: "steps (join_op_r dn attrs bufs) insq = (outI, opI)" by (metis surj_pair)
  have sα': "step ((λk::2. if k = 1 then M_α else M_β) 1) x = (oα, Mα')" using sα by simp
  have sβ': "step ((λk::2. if k = 1 then M_α else M_β) 2) x = (oβ, Mβ')" using sβ by simp
  have fnup: "((λk::2. if k = 1 then M_α else M_β)(1 := Mα', 2 := Mβ')) = (λk. if k = 1 then Mα' else Mβ')"
    by (rule ext) (auto simp: fun_upd_def dest: not1_2_eq_2)
  have compstep: "step M x = (outI, comp_op_r (λk::2. if k = 1 then Mα' else Mβ') opI)"
    using comp_op_r_step_2[OF sα' sβ' sI[unfolded insq_def]] wf_Join(1) fnup by simp
  have outeq: "out = outI" and M'eq: "M' = comp_op_r (λk::2. if k = 1 then Mα' else Mβ') opI"
    using wf_Join(8) compstep by auto
  from wf_Join(3)[OF wf_Join(7) sα] obtain SSα' VVα' where
    wfα': "wf_rstate π' Mα' α SSα' VVα'" and
    voα: "rvalid_outputs dnα (card (FV_tra α)) oα" and
    monα: "ooovα ⊆ VVα'" and
    vdα: "{(v, i). routput.Val i v ∈ set oα} = VVα' - ooovα" and
    vcα: "rvalid_claims (claims_of oα) dnα SSα'" by blast
  from wf_Join(5)[OF wf_Join(7) sβ] obtain SSβ' VVβ' where
    wfβ': "wf_rstate π' Mβ' β SSβ' VVβ'" and
    voβ: "rvalid_outputs dnβ (card (FV_tra β)) oβ" and
    monβ: "ooovβ ⊆ VVβ'" and
    vdβ: "{(v, i). routput.Val i v ∈ set oβ} = VVβ' - ooovβ" and
    vcβ: "rvalid_claims (claims_of oβ) dnβ SSβ'" by blast
  have dn1: "dn 1 = dnα" and dn2: "dn 2 = dnβ" and attrs1: "attrs 1 = fv_tra α"
    and attrs2: "attrs 2 = fv_tra β" and dist1: "distinct (attrs 1)" and dist2: "distinct (attrs 2)"
    using wf_Join(6) unfolding wf_joini_r_def by simp_all
  have cardα: "card (FV_tra α) = length (attrs 1)" unfolding attrs1 by (simp add: distinct_card)
  have cardβ: "card (FV_tra β) = length (attrs 2)" unfolding attrs2 by (simp add: distinct_card)
  have ardnα: "∀(v,_) ∈ dnα. length v = length (attrs 1)"
    using wf_rstate_SS_arity[OF wf_Join(2)] cardα by auto
  have ardnβ: "∀(v,_) ∈ dnβ. length v = length (attrs 2)"
    using wf_rstate_SS_arity[OF wf_Join(4)] cardβ by auto
  have clenβ: "∀A. routput.Adv A ∈ set oβ ⟶ (∀(v,_) ∈ A. length v = card (FV_tra β))"
  proof (intro allI impI)
    fix A assume "routput.Adv A ∈ set oβ"
    then have s1: "A ⊆ claims_of oβ" by (rule Adv_sub_claims_of)
    have s2: "claims_of oβ ⊆ SSβ'" using vcβ unfolding rvalid_claims_def by auto
    show "∀(v,_) ∈ A. length v = card (FV_tra β)" using wf_rstate_SS_arity[OF wfβ'] s1 s2 by auto
  qed
  have clenα: "∀A. routput.Adv A ∈ set oα ⟶ (∀(v,_) ∈ A. length v = card (FV_tra α))"
  proof (intro allI impI)
    fix A assume "routput.Adv A ∈ set oα"
    then have s1: "A ⊆ claims_of oα" by (rule Adv_sub_claims_of)
    have s2: "claims_of oα ⊆ SSα'" using vcα unfolding rvalid_claims_def by auto
    show "∀(v,_) ∈ A. length v = card (FV_tra α)" using wf_rstate_SS_arity[OF wfα'] s1 s2 by auto
  qed
  have j2: "jvalid_inputs dn attrs (map (roi 2) oβ)"
    by (rule rvalid_outputs_jvalid_inputs[where n="card (FV_tra β)" and k=2]) (use voβ clenβ dn2 cardβ in auto)
  have j1: "jvalid_inputs dn attrs (map (roi 1) oα)"
    by (rule rvalid_outputs_jvalid_inputs[where n="card (FV_tra α)" and k=1]) (use voα clenα dn1 cardα in auto)
  have loc1: "rin_D dn (map (roi 2) oβ) 1 = dn 1" by (rule rin_D_map_roi_other) simp
  have j1': "jvalid_inputs (rin_D dn (map (roi 2) oβ)) attrs (map (roi 1) oα)"
  proof -
    have "jvalid_inputs (rin_D dn (map (roi 2) oβ)) attrs (map (roi 1) oα) = jvalid_inputs dn attrs (map (roi 1) oα)"
      by (rule jvalid_inputs_map_roi_cong) (rule loc1)
    then show ?thesis using j1 by simp
  qed
  have vinsq: "jvalid_inputs dn attrs insq"
    unfolding insq_def by (simp add: jvalid_inputs_append j2 j1')
  note jall = join_op_r_steps[OF wf_Join(6) vinsq ardnα ardnβ sI]
  note jVO = jall[THEN conjunct1]
  note jState = jall[THEN conjunct2, THEN conjunct1]
  note jVD = jall[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note jClaim = jall[THEN conjunct2, THEN conjunct2, THEN conjunct2]
  have inA1: "InA 1 insq = claims_of oα" and inA2: "InA 2 insq = claims_of oβ"
    and inV1: "InV 1 insq = {(v, i). routput.Val i v ∈ set oα}"
    and inV2: "InV 2 insq = {(v, i). routput.Val i v ∈ set oβ}"
    unfolding insq_def by simp_all
  have SSα'eq: "dnα ∪ InA 1 insq = SSα'" using vcα unfolding rvalid_claims_def inA1 by auto
  have SSβ'eq: "dnβ ∪ InA 2 insq = SSβ'" using vcβ unfolding rvalid_claims_def inA2 by auto
  have VVα'eq: "ooovα ∪ InV 1 insq = VVα'" using vdα monα unfolding inV1 by auto
  have VVβ'eq: "ooovβ ∪ InV 2 insq = VVβ'" using vdβ monβ unfolding inV2 by auto
  from jState obtain dn' bufs' where opI_eq: "opI = join_op_r dn' attrs bufs'"
    and wfj': "wf_joini_r (dnα ∪ InA 1 insq) (dnβ ∪ InA 2 insq)
          (ooovα ∪ InV 1 insq) (ooovβ ∪ InV 2 insq) α β dn' attrs bufs'" by blast
  have wfstate: "wf_rstate π' M' (Join α β) (SSJ SSα' SSβ' attrs) (JOIN attrs VVα' VVβ')"
  proof (rule wf_rstate.wf_Join)
    show "M' = comp_op_r (λk. if k = 1 then Mα' else Mβ') (join_op_r dn' attrs bufs')"
      using M'eq opI_eq by simp
    show "wf_rstate π' Mα' α SSα' VVα'" by (rule wfα')
    show "wf_rstate π' Mβ' β SSβ' VVβ'" by (rule wfβ')
    show "wf_joini_r SSα' SSβ' VVα' VVβ' α β dn' attrs bufs'"
      using wfj' unfolding SSα'eq SSβ'eq VVα'eq VVβ'eq .
  qed
  have card_j: "card (FV_tra (Join α β)) = length (sane_union (attrs 1) (attrs 2))"
    unfolding attrs1 attrs2 using distinct_card[OF distinct_fv_tra, of "Join α β"] by (simp del: set_fv_tra)
  have vo: "rvalid_outputs (SSJ dnα dnβ attrs) (card (FV_tra (Join α β))) out"
    using jVO outeq card_j by simp
  have mono: "JOIN attrs ooovα ooovβ ⊆ JOIN attrs VVα' VVβ'"
    using monα monβ by (auto simp: JOIN_def)
  have vd: "{(v, i). routput.Val i v ∈ set out} = JOIN attrs VVα' VVβ' - JOIN attrs ooovα ooovβ"
    using jVD outeq by (simp add: VVα'eq VVβ'eq)
  have vc: "rvalid_claims (claims_of out) (SSJ dnα dnβ attrs) (SSJ SSα' SSβ' attrs)"
    using jClaim outeq SSα'eq SSβ'eq by simp
  show ?case
  proof (rule exI[of _ "SSJ SSα' SSβ' attrs"], rule exI[of _ "JOIN attrs VVα' VVβ'"], intro conjI)
    show "wf_rstate π' M' (Join α β) (SSJ SSα' SSβ' attrs) (JOIN attrs VVα' VVβ')" by (rule wfstate)
    show "rvalid_outputs (SSJ dnα dnβ attrs) (card (FV_tra (Join α β))) out" by (rule vo)
    show "JOIN attrs ooovα ooovβ ⊆ JOIN attrs VVα' VVβ'" by (rule mono)
    show "{(v, i). routput.Val i v ∈ set out} = JOIN attrs VVα' VVβ' - JOIN attrs ooovα ooovβ" by (rule vd)
    show "rvalid_claims (claims_of out) (SSJ dnα dnβ attrs) (SSJ SSα' SSβ' attrs)" by (rule vc)
  qed
next
  case (wf_FilterEq M M_α attrs neg t1 t2 π α dnα ooovα)
  obtain oα Mα' where sα: "step M_α x = (oα, Mα')" by (metis surj_pair)
  define insq :: "(1, event_data) rinput list" where "insq = rii x @ map (roi 0) oα"
  obtain outI opI where sI: "steps (filtereq_op_r attrs neg t1 t2) insq = (outI, opI)" by (metis surj_pair)
  have sα': "step ((λk::1. M_α) 0) x = (oα, Mα')" using sα by simp
  have fnup: "((λk::1. M_α)(0 := Mα')) = (λk. Mα')" by (rule ext) (simp add: num1_eq_iff)
  have compstep: "step M x = (outI, comp_op_r (λk::1. Mα') opI)"
    using comp_op_r_step_1[OF sα' sI[unfolded insq_def]] wf_FilterEq(1) fnup by simp
  have outeq: "out = outI" and M'eq: "M' = comp_op_r (λk::1. Mα') opI"
    using wf_FilterEq(8) compstep by auto
  from wf_FilterEq(3)[OF wf_FilterEq(7) sα] obtain SSα' VVα' where
    wfα': "wf_rstate π' Mα' α SSα' VVα'" and
    voα: "rvalid_outputs dnα (card (FV_tra α)) oα" and
    monα: "ooovα ⊆ VVα'" and
    vdα: "{(v, i). routput.Val i v ∈ set oα} = VVα' - ooovα" and
    vcα: "rvalid_claims (claims_of oα) dnα SSα'" by blast
  have attrs_eq: "attrs = fv_tra α" by (rule wf_FilterEq(4))
  have fvt1: "Formula.fv_trm t1 ⊆ FV_tra α" by (rule wf_FilterEq(5))
  have fvt2: "Formula.fv_trm t2 ⊆ FV_tra α" by (rule wf_FilterEq(6))
  have sI': "steps (filtereq_op_r attrs neg t1 t2) (map (roi (0::1)) oα) = (outI, opI)"
    using sI unfolding insq_def by (simp only: filtereq_op_r_rii)
  note FS = filtereq_op_r_steps[OF voα sI']
  have opI_eq: "opI = filtereq_op_r attrs neg t1 t2"
    and voI: "rvalid_outputs dnα (card (FV_tra α)) outI"
    and valI: "{(v, i). routput.Val i v ∈ set outI} = FILTER neg t1 t2 attrs {(v, i). routput.Val i v ∈ set oα}"
    and clI: "claims_of outI = claims_of oα" using FS by blast+
  have fveq: "FV_tra (FilterEq α neg t1 t2) = FV_tra α" using fv_tra_FilterEq[OF fvt1 fvt2] by simp
  have wfstate: "wf_rstate π' M' (FilterEq α neg t1 t2) SSα' (FILTER neg t1 t2 attrs VVα')"
  proof (rule wf_rstate.wf_FilterEq)
    show "M' = comp_op_r (λk::1. Mα') (filtereq_op_r attrs neg t1 t2)" using M'eq opI_eq by simp
    show "wf_rstate π' Mα' α SSα' VVα'" by (rule wfα')
    show "attrs = fv_tra α" by (rule attrs_eq)
    show "Formula.fv_trm t1 ⊆ FV_tra α" by (rule fvt1)
    show "Formula.fv_trm t2 ⊆ FV_tra α" by (rule fvt2)
  qed
  have vo: "rvalid_outputs dnα (card (FV_tra (FilterEq α neg t1 t2))) out"
    using voI outeq fveq by simp
  have mono: "FILTER neg t1 t2 attrs ooovα ⊆ FILTER neg t1 t2 attrs VVα'"
    by (rule FILTER_mono[OF monα])
  have vd: "{(v, i). routput.Val i v ∈ set out} = FILTER neg t1 t2 attrs VVα' - FILTER neg t1 t2 attrs ooovα"
    unfolding outeq using valI vdα by (simp add: FILTER_Diff)
  have vc: "rvalid_claims (claims_of out) dnα SSα'" using vcα clI outeq by simp
  show ?case
  proof (rule exI[of _ SSα'], rule exI[of _ "FILTER neg t1 t2 attrs VVα'"], intro conjI)
    show "wf_rstate π' M' (FilterEq α neg t1 t2) SSα' (FILTER neg t1 t2 attrs VVα')" by (rule wfstate)
    show "rvalid_outputs dnα (card (FV_tra (FilterEq α neg t1 t2))) out" by (rule vo)
    show "FILTER neg t1 t2 attrs ooovα ⊆ FILTER neg t1 t2 attrs VVα'" by (rule mono)
    show "{(v, i). routput.Val i v ∈ set out} = FILTER neg t1 t2 attrs VVα' - FILTER neg t1 t2 attrs ooovα" by (rule vd)
    show "rvalid_claims (claims_of out) dnα SSα'" by (rule vc)
  qed
next
  case (wf_ExtendEq M M_α attrs out_attrs xb t π α dnα ooovα)
  obtain oα Mα' where sα: "step M_α x = (oα, Mα')" by (metis surj_pair)
  define insq :: "(1, event_data) rinput list" where "insq = rii x @ map (roi 0) oα"
  obtain outI opI where sI: "steps (extendeq_op_r attrs out_attrs xb t) insq = (outI, opI)" by (metis surj_pair)
  have sα': "step ((λk::1. M_α) 0) x = (oα, Mα')" using sα by simp
  have fnup: "((λk::1. M_α)(0 := Mα')) = (λk. Mα')" by (rule ext) (simp add: num1_eq_iff)
  have compstep: "step M x = (outI, comp_op_r (λk::1. Mα') opI)"
    using comp_op_r_step_1[OF sα' sI[unfolded insq_def]] wf_ExtendEq(1) fnup by simp
  have outeq: "out = outI" and M'eq: "M' = comp_op_r (λk::1. Mα') opI"
    using wf_ExtendEq(8) compstep by auto
  from wf_ExtendEq(3)[OF wf_ExtendEq(7) sα] obtain SSα' VVα' where
    wfα': "wf_rstate π' Mα' α SSα' VVα'" and
    voα: "rvalid_outputs dnα (card (FV_tra α)) oα" and
    monα: "ooovα ⊆ VVα'" and
    vdα: "{(v, i). routput.Val i v ∈ set oα} = VVα' - ooovα" and
    vcα: "rvalid_claims (claims_of oα) dnα SSα'" by blast
  have attrs_eq: "attrs = fv_tra α" by (rule wf_ExtendEq(4))
  have oa_eq: "out_attrs = fv_tra (ExtendEq α xb t)" by (rule wf_ExtendEq(5))
  have fvt: "Formula.fv_trm t ⊆ FV_tra α" by (rule wf_ExtendEq(6))
  have dist_attrs: "distinct attrs" unfolding attrs_eq by (rule distinct_fv_tra)
  have sub: "set attrs ⊆ set out_attrs" unfolding attrs_eq oa_eq
    using fv_tra_ExtendEq_set[OF fvt] by auto
  have cardα: "card (FV_tra α) = length attrs" unfolding attrs_eq by (simp add: distinct_card)
  have cardE: "card (FV_tra (ExtendEq α xb t)) = length out_attrs"
    unfolding oa_eq by (simp add: distinct_card[OF distinct_fv_tra] del: set_fv_tra)
  have ardnα: "⋀w i. (w, i) ∈ dnα ⟹ length w = length attrs"
    using wf_rstate_SS_arity[OF wf_ExtendEq(2)] cardα by auto
  have arSSα': "⋀w i. (w, i) ∈ SSα' ⟹ length w = length attrs"
    using wf_rstate_SS_arity[OF wfα'] cardα by auto
  have arooovα: "⋀w i. (w, i) ∈ ooovα ⟹ length w = length attrs"
    using wf_rstate_VV_arity[OF wf_ExtendEq(2)] cardα by auto
  have arVVα': "⋀w i. (w, i) ∈ VVα' ⟹ length w = length attrs"
    using wf_rstate_VV_arity[OF wfα'] cardα by auto
  have clenα: "⋀A' w j. routput.Adv A' ∈ set oα ⟹ (w, j) ∈ A' ⟹ length w = length attrs"
  proof -
    fix A' w j assume aA': "routput.Adv A' ∈ set oα" and wj: "(w, j) ∈ A'"
    have "A' ⊆ claims_of oα" by (rule Adv_sub_claims_of[OF aA'])
    then have "(w, j) ∈ SSα'" using wj vcα unfolding rvalid_claims_def by auto
    then show "length w = length attrs" using arSSα' by simp
  qed
  have voα': "rvalid_outputs dnα (length attrs) oα" using voα cardα by simp
  have sI': "steps (extendeq_op_r attrs out_attrs xb t) (map (roi (0::1)) oα) = (outI, opI)"
    using sI unfolding insq_def by (simp only: extendeq_op_r_rii)
  have ES: "opI = extendeq_op_r attrs out_attrs xb t ∧
      rvalid_outputs (EXTEND out_attrs attrs xb t dnα) (length out_attrs) outI ∧
      {(v, i). routput.Val i v ∈ set outI} = EXTEND out_attrs attrs xb t {(v, i). routput.Val i v ∈ set oα} ∧
      claims_of outI = EXTEND out_attrs attrs xb t (claims_of oα)"
  proof (rule extendeq_op_r_steps)
    show "distinct attrs" by (rule dist_attrs)
    show "set attrs ⊆ set out_attrs" by (rule sub)
    show "⋀w j. (w, j) ∈ dnα ⟹ length w = length attrs" using ardnα by blast
    show "⋀A' w j. routput.Adv A' ∈ set oα ⟹ (w, j) ∈ A' ⟹ length w = length attrs" using clenα by blast
    show "rvalid_outputs dnα (length attrs) oα" by (rule voα')
    show "steps (extendeq_op_r attrs out_attrs xb t) (map (roi (0::1)) oα) = (outI, opI)" by (rule sI')
  qed
  have opI_eq: "opI = extendeq_op_r attrs out_attrs xb t"
    and voI: "rvalid_outputs (EXTEND out_attrs attrs xb t dnα) (length out_attrs) outI"
    and valI: "{(v, i). routput.Val i v ∈ set outI} = EXTEND out_attrs attrs xb t {(v, i). routput.Val i v ∈ set oα}"
    and clI: "claims_of outI = EXTEND out_attrs attrs xb t (claims_of oα)" using ES by blast+
  have wfstate: "wf_rstate π' M' (ExtendEq α xb t) (EXTEND out_attrs attrs xb t SSα') (EXTEND out_attrs attrs xb t VVα')"
  proof (rule wf_rstate.wf_ExtendEq)
    show "M' = comp_op_r (λk::1. Mα') (extendeq_op_r attrs out_attrs xb t)" using M'eq opI_eq by simp
    show "wf_rstate π' Mα' α SSα' VVα'" by (rule wfα')
    show "attrs = fv_tra α" by (rule attrs_eq)
    show "out_attrs = fv_tra (ExtendEq α xb t)" by (rule oa_eq)
    show "Formula.fv_trm t ⊆ FV_tra α" by (rule fvt)
  qed
  have vo: "rvalid_outputs (EXTEND out_attrs attrs xb t dnα) (card (FV_tra (ExtendEq α xb t))) out"
    using voI outeq cardE by simp
  have mono: "EXTEND out_attrs attrs xb t ooovα ⊆ EXTEND out_attrs attrs xb t VVα'"
    by (rule EXTEND_mono[OF monα])
  have vd: "{(v, i). routput.Val i v ∈ set out}
          = EXTEND out_attrs attrs xb t VVα' - EXTEND out_attrs attrs xb t ooovα"
  proof -
    have "{(v, i). routput.Val i v ∈ set out} = EXTEND out_attrs attrs xb t (VVα' - ooovα)"
      using valI vdα by (simp add: outeq)
    also have "... = EXTEND out_attrs attrs xb t VVα' - EXTEND out_attrs attrs xb t ooovα"
      by (rule EXTEND_Diff[OF arVVα' arooovα dist_attrs sub])
    finally show ?thesis .
  qed
  have vc: "rvalid_claims (claims_of out) (EXTEND out_attrs attrs xb t dnα) (EXTEND out_attrs attrs xb t SSα')"
  proof -
    have D_sub: "dnα ⊆ SSα'" and cl_eq: "claims_of oα = SSα' - dnα"
      using vcα unfolding rvalid_claims_def by simp_all
    have "claims_of out = EXTEND out_attrs attrs xb t SSα' - EXTEND out_attrs attrs xb t dnα"
      using clI cl_eq EXTEND_Diff[OF arSSα' ardnα dist_attrs sub] by (simp add: outeq)
    moreover have "EXTEND out_attrs attrs xb t dnα ⊆ EXTEND out_attrs attrs xb t SSα'"
      by (rule EXTEND_mono[OF D_sub])
    ultimately show ?thesis unfolding rvalid_claims_def by blast
  qed
  show ?case
  proof (rule exI[of _ "EXTEND out_attrs attrs xb t SSα'"],
         rule exI[of _ "EXTEND out_attrs attrs xb t VVα'"], intro conjI)
    show "wf_rstate π' M' (ExtendEq α xb t) (EXTEND out_attrs attrs xb t SSα') (EXTEND out_attrs attrs xb t VVα')" by (rule wfstate)
    show "rvalid_outputs (EXTEND out_attrs attrs xb t dnα) (card (FV_tra (ExtendEq α xb t))) out" by (rule vo)
    show "EXTEND out_attrs attrs xb t ooovα ⊆ EXTEND out_attrs attrs xb t VVα'" by (rule mono)
    show "{(v, i). routput.Val i v ∈ set out} = EXTEND out_attrs attrs xb t VVα' - EXTEND out_attrs attrs xb t ooovα" by (rule vd)
    show "rvalid_claims (claims_of out) (EXTEND out_attrs attrs xb t dnα) (EXTEND out_attrs attrs xb t SSα')" by (rule vc)
  qed
next
  case (wf_Equality M_Eq t1 t2 π)
  show ?case
  proof (cases x)
    case (Val q i v)
    have step: "step M_Eq x = ([], equality_op_r t1 t2)"
      using wf_Equality(1) Val by simp
    with wf_Equality(4) have out: "out = []" and m': "M' = equality_op_r t1 t2" by auto
    have wf: "wf_rstate π' M' (Equality t1 t2) (equality_settled t1 t2 π') (equality_verdicts t1 t2 π')"
      unfolding m' by (rule wf_rstate.wf_Equality[OF refl wf_Equality(2)])
    have ext: "extend_rt (rpin.Val q i v) π = Some π'" using wf_Equality(3) Val by simp
    have tau: "rτ π' = rτ π" by (rule extend_rt_Val_facts(2)[OF ext])
    have SSeq: "equality_settled t1 t2 π' = equality_settled t1 t2 π"
      by (rule equality_settled_cong[OF tau])
    have VVeq: "equality_verdicts t1 t2 π' = equality_verdicts t1 t2 π"
      by (rule equality_verdicts_cong[OF tau])
    have wf2: "wf_rstate π' M' (Equality t1 t2) (equality_settled t1 t2 π) (equality_verdicts t1 t2 π)"
      using wf unfolding SSeq VVeq .
    show ?thesis unfolding out
      by (intro exI[of _ "equality_settled t1 t2 π"] exI[of _ "equality_verdicts t1 t2 π"])
         (simp add: wf2 rvalid_claims_empty)
  next
    case (Adv A)
    have step: "step M_Eq x = ([], equality_op_r t1 t2)"
      using wf_Equality(1) Adv by simp
    with wf_Equality(4) have out: "out = []" and m': "M' = equality_op_r t1 t2" by auto
    have wf: "wf_rstate π' M' (Equality t1 t2) (equality_settled t1 t2 π') (equality_verdicts t1 t2 π')"
      unfolding m' by (rule wf_rstate.wf_Equality[OF refl wf_Equality(2)])
    have ext: "extend_rt (rpin.Adv A) π = Some π'" using wf_Equality(3) Adv by simp
    have tau: "rτ π' = rτ π" by (rule extend_rt_Adv_facts(2)[OF ext])
    have SSeq: "equality_settled t1 t2 π' = equality_settled t1 t2 π"
      by (rule equality_settled_cong[OF tau])
    have VVeq: "equality_verdicts t1 t2 π' = equality_verdicts t1 t2 π"
      by (rule equality_verdicts_cong[OF tau])
    have wf2: "wf_rstate π' M' (Equality t1 t2) (equality_settled t1 t2 π) (equality_verdicts t1 t2 π)"
      using wf unfolding SSeq VVeq .
    show ?thesis unfolding out
      by (intro exI[of _ "equality_settled t1 t2 π"] exI[of _ "equality_verdicts t1 t2 π"])
         (simp add: wf2 rvalid_claims_empty)
  next
    case (TS i t)
    have ext: "extend_rt (rpin.TS i t) π = Some π'" using wf_Equality(3) TS by simp
    define W :: "(event_data list × nat) set" where
      "W = {(v, j). j = i ∧ length v = length (fv_tra (Equality t1 t2))}"
    have step: "step M_Eq x = (map (routput.Val i) (eq_witness t1 t2) @ [routput.Adv W], equality_op_r t1 t2)"
      using wf_Equality(1) TS unfolding W_def by simp
    with wf_Equality(4) have out: "out = map (routput.Val i) (eq_witness t1 t2) @ [routput.Adv W]"
      and m': "M' = equality_op_r t1 t2" by auto
    have wf: "wf_rstate π' M' (Equality t1 t2) (equality_settled t1 t2 π') (equality_verdicts t1 t2 π')"
      unfolding m' by (rule wf_rstate.wf_Equality[OF refl wf_Equality(2)])
    have tn: "rτ π i = None" using extend_rt_Some_valid[OF ext] by simp
    have SS'eq: "equality_settled t1 t2 π' = equality_settled t1 t2 π ∪ W"
      unfolding W_def by (rule equality_settled_TS[OF ext])
    have freshSS: "W ∩ equality_settled t1 t2 π = {}"
      unfolding W_def equality_settled_def using tn by auto
    have VV'eq: "equality_verdicts t1 t2 π' = equality_verdicts t1 t2 π ∪
        {(w, j) | w j. j = i ∧ w ∈ set (eq_witness t1 t2)}"
      by (rule equality_verdicts_TS[OF wf_Equality(2) ext])
    have freshVV: "{(w, j) | w j. j = i ∧ w ∈ set (eq_witness t1 t2)} ∩ equality_verdicts t1 t2 π = {}"
      unfolding equality_verdicts_char[OF wf_Equality(2)] using tn by auto
    have cardEq: "card (FV_tra (Equality t1 t2)) = length (fv_tra (Equality t1 t2))"
      using distinct_card[OF distinct_fv_tra, of "Equality t1 t2"] by (simp del: set_fv_tra)
    have mono: "equality_verdicts t1 t2 π ⊆ equality_verdicts t1 t2 π'" unfolding VV'eq by auto
    have vd: "{(v, j). routput.Val j v ∈ set out} = equality_verdicts t1 t2 π' - equality_verdicts t1 t2 π"
    proof -
      have so: "{(v, j). routput.Val j v ∈ set out} = {(w, j) | w j. j = i ∧ w ∈ set (eq_witness t1 t2)}"
        unfolding out by auto
      show ?thesis unfolding so VV'eq using freshVV by auto
    qed
    have rdgen: "rout_D D (map (routput.Val i) ws) = D" for D and ws :: "event_data list list"
      by (induct ws) auto
    have voW: "rvalid_outputs (equality_settled t1 t2 π) (card (FV_tra (Equality t1 t2)))
                 (map (routput.Val i) (eq_witness t1 t2))"
    proof (rule rvalid_outputs_all_Val_gen)
      show "∀z ∈ set (map (routput.Val i) (eq_witness t1 t2)). ∃j w. z = routput.Val j w ∧
              (w, j) ∉ equality_settled t1 t2 π ∧ length w = card (FV_tra (Equality t1 t2))"
      proof
        fix z assume "z ∈ set (map (routput.Val i) (eq_witness t1 t2))"
        then obtain w where zw: "z = routput.Val i w" and w: "w ∈ set (eq_witness t1 t2)" by auto
        have "(w, i) ∉ equality_settled t1 t2 π" unfolding equality_settled_def using tn by auto
        moreover have "length w = card (FV_tra (Equality t1 t2))"
          using eq_witness_length[OF wf_Equality(2) w] cardEq by simp
        ultimately show "∃j w'. z = routput.Val j w' ∧ (w', j) ∉ equality_settled t1 t2 π ∧
              length w' = card (FV_tra (Equality t1 t2))"
          using zw by blast
      qed
    qed
    have vo: "rvalid_outputs (equality_settled t1 t2 π) (card (FV_tra (Equality t1 t2))) out"
      unfolding out rvalid_outputs_append_iff rdgen using voW freshSS by simp
    have cl: "claims_of out = W" unfolding out by (simp add: claims_of_append)
    have va: "rvalid_claims (claims_of out) (equality_settled t1 t2 π) (equality_settled t1 t2 π')"
      unfolding cl SS'eq rvalid_claims_def using freshSS by auto
    from wf vo mono vd va show ?thesis
      by (intro exI[of _ "equality_settled t1 t2 π'"] exI[of _ "equality_verdicts t1 t2 π'"]) simp
  qed
next
  case (wf_Exists M M_α attrs dnα X π α ooovα)
  obtain oα Mα' where sα: "step M_α x = (oα, Mα')" by (metis surj_pair)
  define insq :: "(1, event_data) rinput list" where "insq = rii x @ map (roi 0) oα"
  obtain outI opI where sI: "steps (exists_op_r attrs dnα X) insq = (outI, opI)" by (metis surj_pair)
  have sα': "step ((λk::1. M_α) 0) x = (oα, Mα')" using sα by simp
  have fnup: "((λk::1. M_α)(0 := Mα')) = (λk. Mα')" by (rule ext) (simp add: num1_eq_iff)
  have compstep: "step M x = (outI, comp_op_r (λk::1. Mα') opI)"
    using comp_op_r_step_1[OF sα' sI[unfolded insq_def]] wf_Exists(1) fnup by simp
  have outeq: "out = outI" and M'eq: "M' = comp_op_r (λk::1. Mα') opI"
    using wf_Exists(6) compstep by auto
  from wf_Exists(3)[OF wf_Exists(5) sα] obtain SSα' VVα' where
    wfα': "wf_rstate π' Mα' α SSα' VVα'" and
    voα: "rvalid_outputs dnα (card (FV_tra α)) oα" and
    monα: "ooovα ⊆ VVα'" and
    vdα: "{(v, i). routput.Val i v ∈ set oα} = VVα' - ooovα" and
    vcα: "rvalid_claims (claims_of oα) dnα SSα'" by blast
  have wfe: "wf_existsi_r α ooovα attrs X" by (rule wf_Exists(4))
  have attrs_eq: "attrs = fv_tra α" using wfe unfolding wf_existsi_r_def by simp
  have cardα: "card (FV_tra α) = length attrs" unfolding attrs_eq by (simp add: distinct_card)
  have voα': "rvalid_outputs dnα (length attrs) oα" using voα cardα by simp
  have sI': "steps (exists_op_r attrs dnα X) (map (roi (0::1)) oα) = (outI, opI)"
    using sI unfolding insq_def by (simp only: exists_op_r_rii)
  note ES = exists_op_r_steps[OF wfe voα' sI']
  from ES obtain X' where
    opI_eq: "opI = exists_op_r attrs (dnα ∪ claims_of oα) X'" and
    wfX': "wf_existsi_r α (ooovα ∪ {(v, i). routput.Val i v ∈ set oα}) attrs X'" by blast
  have voI: "rvalid_outputs (SSE attrs dnα) (length (filter (λx. x ≠ 0) attrs)) outI" using ES by blast
  have vdI: "{(u, j). routput.Val j u ∈ set outI}
           = EXISTS attrs (ooovα ∪ {(v, i). routput.Val i v ∈ set oα}) - EXISTS attrs ooovα" using ES by blast
  have clI: "claims_of outI = SSE attrs (dnα ∪ claims_of oα) - SSE attrs dnα" using ES by blast
  have SSeq: "dnα ∪ claims_of oα = SSα'" using vcα unfolding rvalid_claims_def by auto
  have VVeq: "ooovα ∪ {(v, i). routput.Val i v ∈ set oα} = VVα'" using vdα monα by auto
  have cardE: "card (FV_tra (Exists α)) = length (filter (λx. x ≠ 0) attrs)"
    unfolding attrs_eq by (rule card_FV_tra_Exists)
  have wfstate: "wf_rstate π' M' (Exists α) (SSE attrs SSα') (EXISTS attrs VVα')"
  proof (rule wf_rstate.wf_Exists)
    show "M' = comp_op_r (λk::1. Mα') (exists_op_r attrs SSα' X')"
      using M'eq opI_eq SSeq by simp
    show "wf_rstate π' Mα' α SSα' VVα'" by (rule wfα')
    show "wf_existsi_r α VVα' attrs X'" using wfX' VVeq by simp
  qed
  have vo: "rvalid_outputs (SSE attrs dnα) (card (FV_tra (Exists α))) out"
    using voI outeq cardE by simp
  have mono: "EXISTS attrs ooovα ⊆ EXISTS attrs VVα'" by (rule EXISTS_mono[OF monα])
  have vd: "{(v, i). routput.Val i v ∈ set out} = EXISTS attrs VVα' - EXISTS attrs ooovα"
    using vdI outeq VVeq by simp
  have vc: "rvalid_claims (claims_of out) (SSE attrs dnα) (SSE attrs SSα')"
  proof -
    have dsub: "dnα ⊆ SSα'" using SSeq by auto
    have "claims_of out = SSE attrs SSα' - SSE attrs dnα" using clI outeq SSeq by simp
    moreover have "SSE attrs dnα ⊆ SSE attrs SSα'" by (rule SSE_mono[OF dsub])
    ultimately show ?thesis unfolding rvalid_claims_def by simp
  qed
  show ?case
  proof (rule exI[of _ "SSE attrs SSα'"], rule exI[of _ "EXISTS attrs VVα'"], intro conjI)
    show "wf_rstate π' M' (Exists α) (SSE attrs SSα') (EXISTS attrs VVα')" by (rule wfstate)
    show "rvalid_outputs (SSE attrs dnα) (card (FV_tra (Exists α))) out" by (rule vo)
    show "EXISTS attrs ooovα ⊆ EXISTS attrs VVα'" by (rule mono)
    show "{(v, i). routput.Val i v ∈ set out} = EXISTS attrs VVα' - EXISTS attrs ooovα" by (rule vd)
    show "rvalid_claims (claims_of out) (SSE attrs dnα) (SSE attrs SSα')" by (rule vc)
  qed
next
  case (wf_Prev M M_β I n obs dnβ pend π β ooovβ)
  obtain oβ Mβ' where sβ: "step M_β x = (oβ, Mβ')" by (metis surj_pair)
  define insq :: "(1, event_data) rinput list" where "insq = rii x @ map (roi 0) oβ"
  obtain outI opI where sI: "steps (prev_op_r I n obs dnβ pend) insq = (outI, opI)" by (metis surj_pair)
  have sβ': "step ((λk::1. M_β) 0) x = (oβ, Mβ')" using sβ by simp
  have fnup: "((λk::1. M_β)(0 := Mβ')) = (λk. Mβ')" by (rule ext) (simp add: num1_eq_iff)
  have compstep: "step M x = (outI, comp_op_r (λk::1. Mβ') opI)"
    using comp_op_r_step_1[OF sβ' sI[unfolded insq_def]] wf_Prev(1) fnup by simp
  have outeq: "out = outI" and M'eq: "M' = comp_op_r (λk::1. Mβ') opI"
    using wf_Prev(8) compstep by auto
  from wf_Prev(3)[OF wf_Prev(7) sβ] obtain SSβ' VVβ' where
    wfβ': "wf_rstate π' Mβ' β SSβ' VVβ'" and
    voβ: "rvalid_outputs dnβ (card (FV_tra β)) oβ" and
    monβ: "ooovβ ⊆ VVβ'" and
    vdβ: "{(v, k). routput.Val k v ∈ set oβ} = VVβ' - ooovβ" and
    vcβ: "rvalid_claims (claims_of oβ) dnβ SSβ'" by blast
  have voβ': "rvalid_outputs dnβ n oβ" using voβ wf_Prev(6) by simp
  have SSeq: "dnβ ∪ claims_of oβ = SSβ'" using vcβ unfolding rvalid_claims_def by auto
  have VVeq: "ooovβ ∪ {(v, k). routput.Val k v ∈ set oβ} = VVβ'" using vdβ monβ by auto
  have wfobs: "wf_obs_seq obs" using wf_Prev(4) unfolding wf_previ_r_def by blast
  have cardP: "card (FV_tra (Prev I β)) = n" using wf_Prev(6) by (simp add: fv_tra_def)
  have So: "prev_settled_o obs n X = prev_settled (rτ π) n X"
    for X :: "(event_data list × nat) set" by (rule prev_settled_o_rt[OF wf_Prev(5)])
  have Eo: "prev_emitted_o I obs X = prev_emitted I (rτ π) X"
    for X :: "(event_data list × nat) set" by (rule prev_emitted_o_rt[OF wf_Prev(5)])
  have VA_main: "∃SS' VV'. wf_rstate π' M' (Prev I β) SS' VV' ∧
     rvalid_outputs (prev_settled (rτ π) n dnβ) (card (FV_tra (Prev I β))) out ∧
     prev_emitted I (rτ π) ooovβ ⊆ VV' ∧
     {(v, k). routput.Val k v ∈ set out} = VV' - prev_emitted I (rτ π) ooovβ ∧
     rvalid_claims (claims_of out) (prev_settled (rτ π) n dnβ) SS'"
    if taueq: "rτ π' = rτ π" and refl': "robs_reflects π' obs"
       and riie: "rii x = ([] :: (1, event_data) rinput list)"
  proof -
    have sI': "steps (prev_op_r I n obs dnβ pend) (map (roi (0::1)) oβ) = (outI, opI)"
      using sI riie unfolding insq_def by (metis append_Nil)
    from prev_op_r_steps_VA[OF wf_Prev(4) voβ' sI'] obtain pend2 where
      Pstate: "opI = prev_op_r I n obs (dnβ ∪ claims_of oβ) pend2"
        "wf_previ_r I obs (dnβ ∪ claims_of oβ) (ooovβ ∪ {(v, k). routput.Val k v ∈ set oβ}) n pend2" and
      Pvo: "rvalid_outputs (prev_settled_o obs n dnβ) n outI" and
      Pvd: "{(v, k). routput.Val k v ∈ set outI} = prev_emitted_o I obs {(v, k). routput.Val k v ∈ set oβ}" and
      Pcl: "claims_of outI = prev_settled_o obs n (dnβ ∪ claims_of oβ) - prev_settled_o obs n dnβ" by blast
    have wfstate: "wf_rstate π' M' (Prev I β) (prev_settled (rτ π') n SSβ') (prev_emitted I (rτ π') VVβ')"
    proof (rule wf_rstate.wf_Prev)
      show "M' = comp_op_r (λk::1. Mβ') (prev_op_r I n obs SSβ' pend2)"
        using M'eq Pstate(1) SSeq by simp
      show "wf_rstate π' Mβ' β SSβ' VVβ'" by (rule wfβ')
      show "wf_previ_r I obs SSβ' VVβ' n pend2" using Pstate(2) SSeq VVeq by simp
      show "robs_reflects π' obs" by (rule refl')
      show "n = card (FV_tra β)" by (rule wf_Prev(6))
    qed
    have vo: "rvalid_outputs (prev_settled (rτ π) n dnβ) (card (FV_tra (Prev I β))) out"
      using Pvo outeq cardP unfolding So by simp
    have mono: "prev_emitted I (rτ π) ooovβ ⊆ prev_emitted I (rτ π') VVβ'"
      unfolding taueq by (rule prev_emitted_mono[OF monβ])
    have spl: "prev_emitted I (rτ π) VVβ' - prev_emitted I (rτ π) ooovβ
        = (prev_emitted I (rτ π) ooovβ - prev_emitted I (rτ π) ooovβ) ∪ prev_emitted I (rτ π) (VVβ' - ooovβ)"
      by (rule prev_emitted_split[OF monβ])
    have vd: "{(v, k). routput.Val k v ∈ set out}
            = prev_emitted I (rτ π') VVβ' - prev_emitted I (rτ π) ooovβ"
    proof -
      have "{(v, k). routput.Val k v ∈ set out} = prev_emitted I (rτ π) (VVβ' - ooovβ)"
        using Pvd outeq vdβ unfolding Eo by simp
      also have "… = prev_emitted I (rτ π) VVβ' - prev_emitted I (rτ π) ooovβ"
        unfolding spl by auto
      finally show ?thesis unfolding taueq .
    qed
    have vc: "rvalid_claims (claims_of out) (prev_settled (rτ π) n dnβ) (prev_settled (rτ π') n SSβ')"
    proof -
      have cl: "claims_of out = prev_settled (rτ π') n SSβ' - prev_settled (rτ π) n dnβ"
        using Pcl outeq SSeq unfolding So taueq by simp
      have sub: "prev_settled (rτ π) n dnβ ⊆ prev_settled (rτ π') n SSβ'"
        unfolding taueq using SSeq by (intro prev_settled_mono_dn) auto
      show ?thesis unfolding rvalid_claims_def cl using sub by simp
    qed
    show ?thesis
      by (rule exI[of _ "prev_settled (rτ π') n SSβ'"], rule exI[of _ "prev_emitted I (rτ π') VVβ'"])
         (use wfstate vo mono vd vc in simp)
  qed
  show ?case
  proof (cases x)
    case (Val p i v)
    have e: "extend_rt (rpin.Val p i v) π = Some π'" using wf_Prev(7) Val by simp
    show ?thesis
      using VA_main[OF extend_rt_Val_facts(2)[OF e] robs_reflects_Val[OF wf_Prev(5) e]] Val by simp
  next
    case (Adv A)
    have e: "extend_rt (rpin.Adv A) π = Some π'" using wf_Prev(7) Adv by simp
    show ?thesis
      using VA_main[OF extend_rt_Adv_facts(2)[OF e] robs_reflects_Adv[OF wf_Prev(5) e]] Adv by simp
  next
    case (TS i t)
    have extTS: "extend_rt (rpin.TS i t) π = Some π'" using wf_Prev(7) TS by simp
    have sI': "steps (prev_op_r I n obs dnβ pend) (rinput.TS i t # map (roi (0::1)) oβ) = (outI, opI)"
      using sI unfolding insq_def TS by simp
    from prev_op_r_steps_TS_batch[OF wf_Prev(4) wf_Prev(5) extTS voβ' sI'] obtain pend2 where
      Tstate: "opI = prev_op_r I n (insert_into_obsseq i t obs) (dnβ ∪ claims_of oβ) pend2"
        "wf_previ_r I (insert_into_obsseq i t obs) (dnβ ∪ claims_of oβ)
           (ooovβ ∪ {(v, k). routput.Val k v ∈ set oβ}) n pend2" and
      Tvo: "rvalid_outputs (prev_settled_o obs n dnβ) n outI" and
      Tvd: "{(v, k). routput.Val k v ∈ set outI}
          = (prev_emitted_o I (insert_into_obsseq i t obs) ooovβ - prev_emitted_o I obs ooovβ)
            ∪ prev_emitted_o I (insert_into_obsseq i t obs) {(v, k). routput.Val k v ∈ set oβ}" and
      Tcl: "claims_of outI = prev_settled_o (insert_into_obsseq i t obs) n (dnβ ∪ claims_of oβ)
                 - prev_settled_o obs n dnβ" by blast
    have refl': "robs_reflects π' (insert_into_obsseq i t obs)"
      by (rule robs_reflects_TS[OF wf_Prev(5) wfobs extTS])
    have So': "prev_settled_o (insert_into_obsseq i t obs) n X = prev_settled (rτ π') n X"
      for X :: "(event_data list × nat) set" by (rule prev_settled_o_rt[OF refl'])
    have Eo': "prev_emitted_o I (insert_into_obsseq i t obs) X = prev_emitted I (rτ π') X"
      for X :: "(event_data list × nat) set" by (rule prev_emitted_o_rt[OF refl'])
    have wfstate: "wf_rstate π' M' (Prev I β) (prev_settled (rτ π') n SSβ') (prev_emitted I (rτ π') VVβ')"
    proof (rule wf_rstate.wf_Prev)
      show "M' = comp_op_r (λk::1. Mβ') (prev_op_r I n (insert_into_obsseq i t obs) SSβ' pend2)"
        using M'eq Tstate(1) SSeq by simp
      show "wf_rstate π' Mβ' β SSβ' VVβ'" by (rule wfβ')
      show "wf_previ_r I (insert_into_obsseq i t obs) SSβ' VVβ' n pend2"
        using Tstate(2) SSeq VVeq by simp
      show "robs_reflects π' (insert_into_obsseq i t obs)" by (rule refl')
      show "n = card (FV_tra β)" by (rule wf_Prev(6))
    qed
    have vo: "rvalid_outputs (prev_settled (rτ π) n dnβ) (card (FV_tra (Prev I β))) out"
      using Tvo outeq cardP unfolding So by simp
    have emono: "prev_emitted I (rτ π) ooovβ ⊆ prev_emitted I (rτ π') ooovβ"
      unfolding Eo[symmetric] Eo'[symmetric]
      using special_certain_TS_mono[OF wf_Prev(5) wfobs extTS] by (auto simp: prev_emitted_o_def)
    have mono: "prev_emitted I (rτ π) ooovβ ⊆ prev_emitted I (rτ π') VVβ'"
      using emono prev_emitted_mono[OF monβ, of I "rτ π'"] by blast
    have spl: "prev_emitted I (rτ π') VVβ' - prev_emitted I (rτ π) ooovβ
        = (prev_emitted I (rτ π') ooovβ - prev_emitted I (rτ π) ooovβ) ∪ prev_emitted I (rτ π') (VVβ' - ooovβ)"
      by (rule prev_emitted_split[OF monβ])
    have vd: "{(v, k). routput.Val k v ∈ set out}
            = prev_emitted I (rτ π') VVβ' - prev_emitted I (rτ π) ooovβ"
    proof -
      have "{(v, k). routput.Val k v ∈ set out}
          = (prev_emitted I (rτ π') ooovβ - prev_emitted I (rτ π) ooovβ)
            ∪ prev_emitted I (rτ π') (VVβ' - ooovβ)"
        using Tvd outeq vdβ unfolding Eo Eo' by simp
      then show ?thesis unfolding spl by simp
    qed
    have vc: "rvalid_claims (claims_of out) (prev_settled (rτ π) n dnβ) (prev_settled (rτ π') n SSβ')"
    proof -
      have cl: "claims_of out = prev_settled (rτ π') n SSβ' - prev_settled (rτ π) n dnβ"
        using Tcl outeq SSeq unfolding So So' by simp
      have s1: "prev_settled (rτ π) n dnβ ⊆ prev_settled (rτ π') n dnβ"
        by (rule prev_settled_mono_tm[OF extend_rt_TS_rτ_le[OF extTS]])
      have s2: "prev_settled (rτ π') n dnβ ⊆ prev_settled (rτ π') n SSβ'"
        using SSeq by (intro prev_settled_mono_dn) auto
      show ?thesis unfolding rvalid_claims_def cl using s1 s2 by auto
    qed
    show ?thesis
      by (rule exI[of _ "prev_settled (rτ π') n SSβ'"], rule exI[of _ "prev_emitted I (rτ π') VVβ'"])
         (use wfstate vo mono vd vc in simp)
  qed
next
  case (wf_Next M M_β I n obs dnβ pend π β ooovβ)
  obtain oβ Mβ' where sβ: "step M_β x = (oβ, Mβ')" by (metis surj_pair)
  define insq :: "(1, event_data) rinput list" where "insq = rii x @ map (roi 0) oβ"
  obtain outI opI where sI: "steps (next_op_r I n obs dnβ pend) insq = (outI, opI)" by (metis surj_pair)
  have sβ': "step ((λk::1. M_β) 0) x = (oβ, Mβ')" using sβ by simp
  have fnup: "((λk::1. M_β)(0 := Mβ')) = (λk. Mβ')" by (rule ext) (simp add: num1_eq_iff)
  have compstep: "step M x = (outI, comp_op_r (λk::1. Mβ') opI)"
    using comp_op_r_step_1[OF sβ' sI[unfolded insq_def]] wf_Next(1) fnup by simp
  have outeq: "out = outI" and M'eq: "M' = comp_op_r (λk::1. Mβ') opI"
    using wf_Next(8) compstep by auto
  from wf_Next(3)[OF wf_Next(7) sβ] obtain SSβ' VVβ' where
    wfβ': "wf_rstate π' Mβ' β SSβ' VVβ'" and
    voβ: "rvalid_outputs dnβ (card (FV_tra β)) oβ" and
    monβ: "ooovβ ⊆ VVβ'" and
    vdβ: "{(v, k). routput.Val k v ∈ set oβ} = VVβ' - ooovβ" and
    vcβ: "rvalid_claims (claims_of oβ) dnβ SSβ'" by blast
  have voβ': "rvalid_outputs dnβ n oβ" using voβ wf_Next(6) by simp
  have SSeq: "dnβ ∪ claims_of oβ = SSβ'" using vcβ unfolding rvalid_claims_def by auto
  have VVeq: "ooovβ ∪ {(v, k). routput.Val k v ∈ set oβ} = VVβ'" using vdβ monβ by auto
  have wfobs: "wf_obs_seq obs" using wf_Next(4) unfolding wf_nexti_r_def by blast
  have cardN: "card (FV_tra (Next I β)) = n" using wf_Next(6) by (simp add: fv_tra_def)
  have So: "next_settled_o obs n X = next_settled (rτ π) n X"
    for X :: "(event_data list × nat) set" by (rule next_settled_o_rt[OF wf_Next(5)])
  have Eo: "next_emitted_o I obs X = next_emitted I (rτ π) X"
    for X :: "(event_data list × nat) set" by (rule next_emitted_o_rt[OF wf_Next(5)])
  have VA_main: "∃SS' VV'. wf_rstate π' M' (Next I β) SS' VV' ∧
     rvalid_outputs (next_settled (rτ π) n dnβ) (card (FV_tra (Next I β))) out ∧
     next_emitted I (rτ π) ooovβ ⊆ VV' ∧
     {(v, k). routput.Val k v ∈ set out} = VV' - next_emitted I (rτ π) ooovβ ∧
     rvalid_claims (claims_of out) (next_settled (rτ π) n dnβ) SS'"
    if taueq: "rτ π' = rτ π" and refl': "robs_reflects π' obs"
       and riie: "rii x = ([] :: (1, event_data) rinput list)"
  proof -
    have sI': "steps (next_op_r I n obs dnβ pend) (map (roi (0::1)) oβ) = (outI, opI)"
      using sI riie unfolding insq_def by (metis append_Nil)
    from next_op_r_steps_VA[OF wf_Next(4) voβ' sI'] obtain pend2 where
      Pstate: "opI = next_op_r I n obs (dnβ ∪ claims_of oβ) pend2"
        "wf_nexti_r I obs (dnβ ∪ claims_of oβ) (ooovβ ∪ {(v, k). routput.Val k v ∈ set oβ}) n pend2" and
      Pvo: "rvalid_outputs (next_settled_o obs n dnβ) n outI" and
      Pvd: "{(v, k). routput.Val k v ∈ set outI} = next_emitted_o I obs {(v, k). routput.Val k v ∈ set oβ}" and
      Pcl: "claims_of outI = next_settled_o obs n (dnβ ∪ claims_of oβ) - next_settled_o obs n dnβ" by blast
    have wfstate: "wf_rstate π' M' (Next I β) (next_settled (rτ π') n SSβ') (next_emitted I (rτ π') VVβ')"
    proof (rule wf_rstate.wf_Next)
      show "M' = comp_op_r (λk::1. Mβ') (next_op_r I n obs SSβ' pend2)"
        using M'eq Pstate(1) SSeq by simp
      show "wf_rstate π' Mβ' β SSβ' VVβ'" by (rule wfβ')
      show "wf_nexti_r I obs SSβ' VVβ' n pend2" using Pstate(2) SSeq VVeq by simp
      show "robs_reflects π' obs" by (rule refl')
      show "n = card (FV_tra β)" by (rule wf_Next(6))
    qed
    have vo: "rvalid_outputs (next_settled (rτ π) n dnβ) (card (FV_tra (Next I β))) out"
      using Pvo outeq cardN unfolding So by simp
    have mono: "next_emitted I (rτ π) ooovβ ⊆ next_emitted I (rτ π') VVβ'"
      unfolding taueq by (rule next_emitted_mono[OF monβ])
    have spl: "next_emitted I (rτ π) VVβ' - next_emitted I (rτ π) ooovβ
        = (next_emitted I (rτ π) ooovβ - next_emitted I (rτ π) ooovβ) ∪ next_emitted I (rτ π) (VVβ' - ooovβ)"
      by (rule next_emitted_split[OF monβ])
    have vd: "{(v, k). routput.Val k v ∈ set out}
            = next_emitted I (rτ π') VVβ' - next_emitted I (rτ π) ooovβ"
    proof -
      have "{(v, k). routput.Val k v ∈ set out} = next_emitted I (rτ π) (VVβ' - ooovβ)"
        using Pvd outeq vdβ unfolding Eo by simp
      also have "… = next_emitted I (rτ π) VVβ' - next_emitted I (rτ π) ooovβ"
        unfolding spl by auto
      finally show ?thesis unfolding taueq .
    qed
    have vc: "rvalid_claims (claims_of out) (next_settled (rτ π) n dnβ) (next_settled (rτ π') n SSβ')"
    proof -
      have cl: "claims_of out = next_settled (rτ π') n SSβ' - next_settled (rτ π) n dnβ"
        using Pcl outeq SSeq unfolding So taueq by simp
      have sub: "next_settled (rτ π) n dnβ ⊆ next_settled (rτ π') n SSβ'"
        unfolding taueq using SSeq by (intro next_settled_mono_dn) auto
      show ?thesis unfolding rvalid_claims_def cl using sub by simp
    qed
    show ?thesis
      by (rule exI[of _ "next_settled (rτ π') n SSβ'"], rule exI[of _ "next_emitted I (rτ π') VVβ'"])
         (use wfstate vo mono vd vc in simp)
  qed
  show ?case
  proof (cases x)
    case (Val p i v)
    have e: "extend_rt (rpin.Val p i v) π = Some π'" using wf_Next(7) Val by simp
    show ?thesis
      using VA_main[OF extend_rt_Val_facts(2)[OF e] robs_reflects_Val[OF wf_Next(5) e]] Val by simp
  next
    case (Adv A)
    have e: "extend_rt (rpin.Adv A) π = Some π'" using wf_Next(7) Adv by simp
    show ?thesis
      using VA_main[OF extend_rt_Adv_facts(2)[OF e] robs_reflects_Adv[OF wf_Next(5) e]] Adv by simp
  next
    case (TS i t)
    have extTS: "extend_rt (rpin.TS i t) π = Some π'" using wf_Next(7) TS by simp
    have sI': "steps (next_op_r I n obs dnβ pend) (rinput.TS i t # map (roi (0::1)) oβ) = (outI, opI)"
      using sI unfolding insq_def TS by simp
    from next_op_r_steps_TS_batch[OF wf_Next(4) wf_Next(5) extTS voβ' sI'] obtain pend2 where
      Tstate: "opI = next_op_r I n (insert_into_obsseq i t obs) (dnβ ∪ claims_of oβ) pend2"
        "wf_nexti_r I (insert_into_obsseq i t obs) (dnβ ∪ claims_of oβ)
           (ooovβ ∪ {(v, k). routput.Val k v ∈ set oβ}) n pend2" and
      Tvo: "rvalid_outputs (next_settled_o obs n dnβ) n outI" and
      Tvd: "{(v, k). routput.Val k v ∈ set outI}
          = (next_emitted_o I (insert_into_obsseq i t obs) ooovβ - next_emitted_o I obs ooovβ)
            ∪ next_emitted_o I (insert_into_obsseq i t obs) {(v, k). routput.Val k v ∈ set oβ}" and
      Tcl: "claims_of outI = next_settled_o (insert_into_obsseq i t obs) n (dnβ ∪ claims_of oβ)
                 - next_settled_o obs n dnβ" by blast
    have refl': "robs_reflects π' (insert_into_obsseq i t obs)"
      by (rule robs_reflects_TS[OF wf_Next(5) wfobs extTS])
    have So': "next_settled_o (insert_into_obsseq i t obs) n X = next_settled (rτ π') n X"
      for X :: "(event_data list × nat) set" by (rule next_settled_o_rt[OF refl'])
    have Eo': "next_emitted_o I (insert_into_obsseq i t obs) X = next_emitted I (rτ π') X"
      for X :: "(event_data list × nat) set" by (rule next_emitted_o_rt[OF refl'])
    have wfstate: "wf_rstate π' M' (Next I β) (next_settled (rτ π') n SSβ') (next_emitted I (rτ π') VVβ')"
    proof (rule wf_rstate.wf_Next)
      show "M' = comp_op_r (λk::1. Mβ') (next_op_r I n (insert_into_obsseq i t obs) SSβ' pend2)"
        using M'eq Tstate(1) SSeq by simp
      show "wf_rstate π' Mβ' β SSβ' VVβ'" by (rule wfβ')
      show "wf_nexti_r I (insert_into_obsseq i t obs) SSβ' VVβ' n pend2"
        using Tstate(2) SSeq VVeq by simp
      show "robs_reflects π' (insert_into_obsseq i t obs)" by (rule refl')
      show "n = card (FV_tra β)" by (rule wf_Next(6))
    qed
    have vo: "rvalid_outputs (next_settled (rτ π) n dnβ) (card (FV_tra (Next I β))) out"
      using Tvo outeq cardN unfolding So by simp
    have emono: "next_emitted I (rτ π) ooovβ ⊆ next_emitted I (rτ π') ooovβ"
      unfolding Eo[symmetric] Eo'[symmetric]
      using special_certain_TS_mono[OF wf_Next(5) wfobs extTS] by (auto simp: next_emitted_o_def)
    have mono: "next_emitted I (rτ π) ooovβ ⊆ next_emitted I (rτ π') VVβ'"
      using emono next_emitted_mono[OF monβ, of I "rτ π'"] by blast
    have spl: "next_emitted I (rτ π') VVβ' - next_emitted I (rτ π) ooovβ
        = (next_emitted I (rτ π') ooovβ - next_emitted I (rτ π) ooovβ) ∪ next_emitted I (rτ π') (VVβ' - ooovβ)"
      by (rule next_emitted_split[OF monβ])
    have vd: "{(v, k). routput.Val k v ∈ set out}
            = next_emitted I (rτ π') VVβ' - next_emitted I (rτ π) ooovβ"
    proof -
      have "{(v, k). routput.Val k v ∈ set out}
          = (next_emitted I (rτ π') ooovβ - next_emitted I (rτ π) ooovβ)
            ∪ next_emitted I (rτ π') (VVβ' - ooovβ)"
        using Tvd outeq vdβ unfolding Eo Eo' by simp
      then show ?thesis unfolding spl by simp
    qed
    have vc: "rvalid_claims (claims_of out) (next_settled (rτ π) n dnβ) (next_settled (rτ π') n SSβ')"
    proof -
      have cl: "claims_of out = next_settled (rτ π') n SSβ' - next_settled (rτ π) n dnβ"
        using Tcl outeq SSeq unfolding So So' by simp
      have s1: "next_settled (rτ π) n dnβ ⊆ next_settled (rτ π') n dnβ"
        by (rule next_settled_mono_tm[OF extend_rt_TS_rτ_le[OF extTS]])
      have s2: "next_settled (rτ π') n dnβ ⊆ next_settled (rτ π') n SSβ'"
        using SSeq by (intro next_settled_mono_dn) auto
      show ?thesis unfolding rvalid_claims_def cl using s1 s2 by auto
    qed
    show ?thesis
      by (rule exI[of _ "next_settled (rτ π') n SSβ'"], rule exI[of _ "next_emitted I (rτ π') VVβ'"])
         (use wfstate vo mono vd vc in simp)
  qed
next
  case (wf_Since M M_α M_β outp proj I n obs dnα dnβ vα vβ π α ooovα β ooovβ)
  obtain oα Mα' where sα: "step M_α x = (oα, Mα')" by (metis surj_pair)
  obtain oβ Mβ' where sβ: "step M_β x = (oβ, Mβ')" by (metis surj_pair)
  define insq :: "(2, event_data) rinput list" where "insq = rii x @ map (roi 2) oβ @ map (roi 1) oα"
  obtain outI opI where sI: "steps (since_op_r proj I n obs dnα dnβ vα vβ) insq = (outI, opI)"
    by (metis surj_pair)
  have sIr: "steps (relayout_op outp (since_op_r proj I n obs dnα dnβ vα vβ)) insq
           = (map (rout_map outp) outI, relayout_op outp opI)"
    by (rule relayout_op_steps[OF sI])
  have sα': "step ((λk::2. if k = 1 then M_α else M_β) 1) x = (oα, Mα')" using sα by simp
  have sβ': "step ((λk::2. if k = 1 then M_α else M_β) 2) x = (oβ, Mβ')" using sβ by simp
  have fnup: "((λk::2. if k = 1 then M_α else M_β)(1 := Mα', 2 := Mβ')) = (λk. if k = 1 then Mα' else Mβ')"
    by (rule ext) (auto simp: fun_upd_def dest: not1_2_eq_2)
  have compstep: "step M x = (map (rout_map outp) outI,
      comp_op_r (λk::2. if k = 1 then Mα' else Mβ') (relayout_op outp opI))"
    using comp_op_r_step_2[OF sα' sβ' sIr[unfolded insq_def]] wf_Since(1) fnup by simp
  have outeq: "out = map (rout_map outp) outI"
    and M'eq: "M' = comp_op_r (λk::2. if k = 1 then Mα' else Mβ') (relayout_op outp opI)"
    using wf_Since(13) compstep by auto
  from wf_Since(3)[OF wf_Since(12) sα] obtain SSα' VVα' where
    wfα': "wf_rstate π' Mα' α SSα' VVα'" and
    voα: "rvalid_outputs dnα (card (FV_tra α)) oα" and
    monα: "ooovα ⊆ VVα'" and
    vdα: "{(v, k). routput.Val k v ∈ set oα} = VVα' - ooovα" and
    vcα: "rvalid_claims (claims_of oα) dnα SSα'" by blast
  from wf_Since(5)[OF wf_Since(12) sβ] obtain SSβ' VVβ' where
    wfβ': "wf_rstate π' Mβ' β SSβ' VVβ'" and
    voβ: "rvalid_outputs dnβ (card (FV_tra β)) oβ" and
    monβ: "ooovβ ⊆ VVβ'" and
    vdβ: "{(v, k). routput.Val k v ∈ set oβ} = VVβ' - ooovβ" and
    vcβ: "rvalid_claims (claims_of oβ) dnβ SSβ'" by blast
  have voβ': "rvalid_outputs dnβ n oβ" using voβ wf_Since(8) by simp
  have SSαeq: "dnα ∪ claims_of oα = SSα'" using vcα unfolding rvalid_claims_def by auto
  have SSβeq: "dnβ ∪ claims_of oβ = SSβ'" using vcβ unfolding rvalid_claims_def by auto
  have VVαeq: "ooovα ∪ {(v, k). routput.Val k v ∈ set oα} = VVα'" using vdα monα by auto
  have VVβeq: "ooovβ ∪ {(v, k). routput.Val k v ∈ set oβ} = VVβ'" using vdβ monβ by auto
  have wfobs: "wf_obs_seq obs" using wf_Since(6) unfolding wf_sincei_r_def by blast
  have fveq: "FV_tra (Since α I β) = FV_tra β" using wf_Since(11) by auto
  have cardS: "card (FV_tra (Since α I β)) = n" using wf_Since(8) fveq by simp
  have lenβ: "length (fv_tra β) = n"
    using wf_Since(8) by (metis distinct_card distinct_fv_tra)
  have lenS: "length (fv_tra (Since α I β)) = n"
    using cardS by (metis distinct_card distinct_fv_tra)
  have lenf: "length (outp u) = n" if "length u = n" for u
    unfolding wf_Since(10) using lenS by simp
  have injn: "u = w" if lu: "length u = n" and lw: "length w = n" and e: "outp u = outp w" for u w
  proof (rule perm_tuple_inj_on[of "fv_tra β" "fv_tra (Since α I β)"])
    show "distinct (fv_tra β)" by (rule distinct_fv_tra)
    show "set (fv_tra (Since α I β)) = set (fv_tra β)" using fveq by simp
    show "length u = length (fv_tra β)" using lu lenβ by simp
    show "length w = length (fv_tra β)" using lw lenβ by simp
    show "perm_tuple (fv_tra β) (fv_tra (Since α I β)) u
        = perm_tuple (fv_tra β) (fv_tra (Since α I β)) w"
      using e unfolding wf_Since(10) .
  qed
  have inj_ap: "inj_on (apfst outp) {p. length (fst p) = n}"
  proof (rule inj_onI)
    fix p q assume p: "p ∈ {p. length (fst p) = n}" and q: "q ∈ {p. length (fst p) = n}"
      and e: "apfst outp p = apfst outp q"
    obtain a i where pp: "p = (a, i)" by fastforce
    obtain b j where qq: "q = (b, j)" by fastforce
    have "outp a = outp b" "i = j" using e unfolding pp qq by auto
    then show "p = q" using injn p q unfolding pp qq by auto
  qed
  have arβn: "∀(u, k) ∈ ooovβ. length u = n"
    using wf_rstate_VV_arity[OF wf_Since(4)] wf_Since(8) by auto
  have arβ'n: "∀(u, k) ∈ VVβ'. length u = n"
    using wf_rstate_VV_arity[OF wfβ'] wf_Since(8) by auto
  have Ear: "since_emitted proj I tm X Y ⊆ {p. length (fst p) = n}"
    if "∀(u, k) ∈ Y. length u = n" for tm X Y
    using since_emitted_arity[OF that] by fastforce
  have Sar: "since_settled proj tm n X Y ⊆ {p. length (fst p) = n}" for tm X Y
    using since_settled_arity by fastforce
  have imdiff: "apfst outp ` (A - B) = apfst outp ` A - apfst outp ` B"
    if As: "A ⊆ {p. length (fst p) = n}" and Bs: "B ⊆ {p. length (fst p) = n}" for A B
  proof (intro equalityI subsetI)
    fix q assume "q ∈ apfst outp ` (A - B)"
    then obtain p where pA: "p ∈ A" and pB: "p ∉ B" and q: "q = apfst outp p" by auto
    have "q ∉ apfst outp ` B"
    proof
      assume "q ∈ apfst outp ` B"
      then obtain p' where p'B: "p' ∈ B" and q': "q = apfst outp p'" by auto
      have "p = p'"
        by (rule inj_onD[OF inj_ap]) (use q q' As Bs pA p'B in auto)
      then show False using pB p'B by simp
    qed
    then show "q ∈ apfst outp ` A - apfst outp ` B" using pA q by auto
  next
    fix q assume "q ∈ apfst outp ` A - apfst outp ` B"
    then obtain p where pA: "p ∈ A" and q: "q = apfst outp p" and nB: "q ∉ apfst outp ` B" by auto
    have "p ∉ B" using nB q by auto
    then show "q ∈ apfst outp ` (A - B)" using pA q by auto
  qed
  define obs2 where "obs2 = (case x of rpin.TS i t ⇒ insert_into_obsseq i t obs | _ ⇒ obs)"
  from since_op_r_steps_full[OF wf_Since(6) wf_Since(7) wf_Since(12) voβ' voα
      sI[unfolded insq_def] obs2_def] obtain vα2 vβ2 where
    opIeq: "opI = since_op_r proj I n obs2 (dnα ∪ claims_of oα) (dnβ ∪ claims_of oβ) vα2 vβ2" and
    Cwf: "wf_sincei_r I obs2 (ooovα ∪ {(v, k). routput.Val k v ∈ set oα})
            (ooovβ ∪ {(v, k). routput.Val k v ∈ set oβ}) n vα2 vβ2" and
    refl': "robs_reflects π' obs2" and
    Cvo: "rvalid_outputs (since_settled_o proj obs n dnα dnβ) n outI" and
    Cvd: "{(v, k). routput.Val k v ∈ set outI}
        = since_emitted_o proj I obs2 (ooovα ∪ {(v, k). routput.Val k v ∈ set oα})
            (ooovβ ∪ {(v, k). routput.Val k v ∈ set oβ})
          - since_emitted_o proj I obs ooovα ooovβ" and
    Ccl: "claims_of outI = since_settled_o proj obs2 n (dnα ∪ claims_of oα) (dnβ ∪ claims_of oβ)
        - since_settled_o proj obs n dnα dnβ" by blast
  have So: "since_settled_o proj obs n X Y = since_settled proj (rτ π) n X Y"
    for X Y :: "(event_data list × nat) set" by (rule since_settled_o_rt[OF wf_Since(7)])
  have Eo: "since_emitted_o proj I obs X Y = since_emitted proj I (rτ π) X Y"
    for X Y :: "(event_data list × nat) set" by (rule since_emitted_o_rt[OF wf_Since(7)])
  have So': "since_settled_o proj obs2 n X Y = since_settled proj (rτ π') n X Y"
    for X Y :: "(event_data list × nat) set" by (rule since_settled_o_rt[OF refl'])
  have Eo': "since_emitted_o proj I obs2 X Y = since_emitted proj I (rτ π') X Y"
    for X Y :: "(event_data list × nat) set" by (rule since_emitted_o_rt[OF refl'])
  have qmono: "tp_qualifies I obs2 j k" if q: "tp_qualifies I obs j k" for j k
  proof (cases x)
    case (Val p i v)
    have "obs2 = obs" unfolding obs2_def Val by simp
    then show ?thesis using q by simp
  next
    case (Adv A)
    have "obs2 = obs" unfolding obs2_def Adv by simp
    then show ?thesis using q by simp
  next
    case (TS i t)
    have extTS: "extend_rt (rpin.TS i t) π = Some π'" using wf_Since(12) TS by simp
    have o2: "obs2 = insert_into_obsseq i t obs" unfolding obs2_def TS by simp
    show ?thesis unfolding o2
      using tp_qualifies_TS_mono[OF wf_Since(7) wfobs extTS] q by blast
  qed
  have taumono: "rτ π ⊆⇩m rτ π'"
  proof (cases x)
    case (Val p i v)
    have e: "extend_rt (rpin.Val p i v) π = Some π'" using wf_Since(12) Val by simp
    show ?thesis by (simp add: extend_rt_Val_facts(2)[OF e] map_le_refl)
  next
    case (Adv A)
    have e: "extend_rt (rpin.Adv A) π = Some π'" using wf_Since(12) Adv by simp
    show ?thesis by (simp add: extend_rt_Adv_facts(2)[OF e] map_le_refl)
  next
    case (TS i t)
    have extTS: "extend_rt (rpin.TS i t) π = Some π'" using wf_Since(12) TS by simp
    show ?thesis by (rule extend_rt_TS_rτ_le[OF extTS])
  qed
  have wfstate: "wf_rstate π' M' (Since α I β)
      (apfst outp ` since_settled proj (rτ π') n SSα' SSβ')
      (apfst outp ` since_emitted proj I (rτ π') VVα' VVβ')"
  proof (rule wf_rstate.wf_Since)
    show "M' = comp_op_r (λk. if k = 1 then Mα' else Mβ')
            (relayout_op outp (since_op_r proj I n obs2 SSα' SSβ' vα2 vβ2))"
      using M'eq opIeq SSαeq SSβeq by simp
    show "wf_rstate π' Mα' α SSα' VVα'" by (rule wfα')
    show "wf_rstate π' Mβ' β SSβ' VVβ'" by (rule wfβ')
    show "wf_sincei_r I obs2 VVα' VVβ' n vα2 vβ2" using Cwf VVαeq VVβeq by simp
    show "robs_reflects π' obs2" by (rule refl')
    show "n = card (FV_tra β)" by (rule wf_Since(8))
    show "proj = perm_tuple (fv_tra β) (fv_tra α)" by (rule wf_Since(9))
    show "outp = perm_tuple (fv_tra β) (fv_tra (Since α I β))" by (rule wf_Since(10))
    show "FV_tra α ⊆ FV_tra β" by (rule wf_Since(11))
  qed
  have Aar: "∀A. routput.Adv A ∈ set outI ⟶ (∀(u, k) ∈ A. length u = n)"
  proof (intro allI impI)
    fix A assume "routput.Adv A ∈ set outI"
    then have "A ⊆ claims_of outI" by (rule Adv_sub_claims_of)
    then have "A ⊆ since_settled_o proj obs2 n (dnα ∪ claims_of oα) (dnβ ∪ claims_of oβ)"
      unfolding Ccl by auto
    then show "∀(u, k) ∈ A. length u = n" by (auto simp: since_settled_o_def)
  qed
  have Dar: "∀(u, k) ∈ since_settled proj (rτ π) n dnα dnβ. length u = n"
    using since_settled_arity by fastforce
  have vo: "rvalid_outputs (apfst outp ` since_settled proj (rτ π) n dnα dnβ)
      (card (FV_tra (Since α I β))) out"
    unfolding outeq cardS
    by (rule rvalid_outputs_rout_map[OF injn lenf Cvo[unfolded So] Dar Aar])
  have monocore: "since_emitted proj I (rτ π) ooovα ooovβ
                ⊆ since_emitted proj I (rτ π') VVα' VVβ'"
  proof -
    have "since_emitted_o proj I obs ooovα ooovβ ⊆ since_emitted_o proj I obs2 ooovα ooovβ"
      by (rule since_emitted_o_obs_mono) (rule qmono)
    also have "… ⊆ since_emitted_o proj I obs2 VVα' VVβ'"
      by (intro since_emitted_o_mono) (use monα monβ in auto)
    finally show ?thesis unfolding Eo Eo' .
  qed
  have mono: "apfst outp ` since_emitted proj I (rτ π) ooovα ooovβ
            ⊆ apfst outp ` since_emitted proj I (rτ π') VVα' VVβ'"
    by (rule image_mono[OF monocore])
  have vdcore: "{(v, k). routput.Val k v ∈ set outI}
          = since_emitted proj I (rτ π') VVα' VVβ' - since_emitted proj I (rτ π) ooovα ooovβ"
    using Cvd unfolding Eo Eo' VVαeq VVβeq by simp
  have vd: "{(w, k). routput.Val k w ∈ set out}
          = apfst outp ` since_emitted proj I (rτ π') VVα' VVβ'
            - apfst outp ` since_emitted proj I (rτ π) ooovα ooovβ"
  proof -
    have "{(w, k). routput.Val k w ∈ set out}
        = apfst outp ` {(v, k). routput.Val k v ∈ set outI}"
      unfolding outeq by (rule val_set_rout_map)
    also have "… = apfst outp ` (since_emitted proj I (rτ π') VVα' VVβ'
                    - since_emitted proj I (rτ π) ooovα ooovβ)"
      unfolding vdcore by (rule refl)
    also have "… = apfst outp ` since_emitted proj I (rτ π') VVα' VVβ'
                  - apfst outp ` since_emitted proj I (rτ π) ooovα ooovβ"
      by (rule imdiff[OF Ear[OF arβ'n] Ear[OF arβn]])
    finally show ?thesis .
  qed
  have vc: "rvalid_claims (claims_of out)
      (apfst outp ` since_settled proj (rτ π) n dnα dnβ)
      (apfst outp ` since_settled proj (rτ π') n SSα' SSβ')"
  proof -
    have clcore: "claims_of outI = since_settled proj (rτ π') n SSα' SSβ'
                                 - since_settled proj (rτ π) n dnα dnβ"
      using Ccl unfolding So So' SSαeq SSβeq by simp
    have cl: "claims_of out = apfst outp ` since_settled proj (rτ π') n SSα' SSβ'
                            - apfst outp ` since_settled proj (rτ π) n dnα dnβ"
    proof -
      have "claims_of out = apfst outp ` claims_of outI"
        unfolding outeq by (rule claims_of_rout_map)
      also have "… = apfst outp ` (since_settled proj (rτ π') n SSα' SSβ'
                      - since_settled proj (rτ π) n dnα dnβ)"
        unfolding clcore by (rule refl)
      also have "… = apfst outp ` since_settled proj (rτ π') n SSα' SSβ'
                    - apfst outp ` since_settled proj (rτ π) n dnα dnβ"
        by (rule imdiff[OF Sar Sar])
      finally show ?thesis .
    qed
    have s1: "since_settled proj (rτ π) n dnα dnβ ⊆ since_settled proj (rτ π') n dnα dnβ"
      by (rule since_settled_mono_tm[OF taumono])
    have s2: "since_settled proj (rτ π') n dnα dnβ ⊆ since_settled proj (rτ π') n SSα' SSβ'"
      using SSαeq SSβeq by (intro since_settled_mono_dn) auto
    have sub: "apfst outp ` since_settled proj (rτ π) n dnα dnβ
             ⊆ apfst outp ` since_settled proj (rτ π') n SSα' SSβ'"
      by (rule image_mono) (use s1 s2 in auto)
    show ?thesis unfolding rvalid_claims_def cl using sub by auto
  qed
  show ?case
    by (rule exI[of _ "apfst outp ` since_settled proj (rτ π') n SSα' SSβ'"],
        rule exI[of _ "apfst outp ` since_emitted proj I (rτ π') VVα' VVβ'"])
       (use wfstate vo mono vd vc in simp)
next
  case (wf_Until M M_α M_β outp proj I n obs dnα dnβ vα vβ π α ooovα β ooovβ)
  obtain oα Mα' where sα: "step M_α x = (oα, Mα')" by (metis surj_pair)
  obtain oβ Mβ' where sβ: "step M_β x = (oβ, Mβ')" by (metis surj_pair)
  define insq :: "(2, event_data) rinput list" where "insq = rii x @ map (roi 2) oβ @ map (roi 1) oα"
  obtain outI opI where sI: "steps (until_op_r proj I n obs dnα dnβ vα vβ) insq = (outI, opI)"
    by (metis surj_pair)
  have sIr: "steps (relayout_op outp (until_op_r proj I n obs dnα dnβ vα vβ)) insq
           = (map (rout_map outp) outI, relayout_op outp opI)"
    by (rule relayout_op_steps[OF sI])
  have sα': "step ((λk::2. if k = 1 then M_α else M_β) 1) x = (oα, Mα')" using sα by simp
  have sβ': "step ((λk::2. if k = 1 then M_α else M_β) 2) x = (oβ, Mβ')" using sβ by simp
  have fnup: "((λk::2. if k = 1 then M_α else M_β)(1 := Mα', 2 := Mβ')) = (λk. if k = 1 then Mα' else Mβ')"
    by (rule ext) (auto simp: fun_upd_def dest: not1_2_eq_2)
  have compstep: "step M x = (map (rout_map outp) outI,
      comp_op_r (λk::2. if k = 1 then Mα' else Mβ') (relayout_op outp opI))"
    using comp_op_r_step_2[OF sα' sβ' sIr[unfolded insq_def]] wf_Until(1) fnup by simp
  have outeq: "out = map (rout_map outp) outI"
    and M'eq: "M' = comp_op_r (λk::2. if k = 1 then Mα' else Mβ') (relayout_op outp opI)"
    using wf_Until(13) compstep by auto
  from wf_Until(3)[OF wf_Until(12) sα] obtain SSα' VVα' where
    wfα': "wf_rstate π' Mα' α SSα' VVα'" and
    voα: "rvalid_outputs dnα (card (FV_tra α)) oα" and
    monα: "ooovα ⊆ VVα'" and
    vdα: "{(v, k). routput.Val k v ∈ set oα} = VVα' - ooovα" and
    vcα: "rvalid_claims (claims_of oα) dnα SSα'" by blast
  from wf_Until(5)[OF wf_Until(12) sβ] obtain SSβ' VVβ' where
    wfβ': "wf_rstate π' Mβ' β SSβ' VVβ'" and
    voβ: "rvalid_outputs dnβ (card (FV_tra β)) oβ" and
    monβ: "ooovβ ⊆ VVβ'" and
    vdβ: "{(v, k). routput.Val k v ∈ set oβ} = VVβ' - ooovβ" and
    vcβ: "rvalid_claims (claims_of oβ) dnβ SSβ'" by blast
  have voβ': "rvalid_outputs dnβ n oβ" using voβ wf_Until(8) by simp
  have SSαeq: "dnα ∪ claims_of oα = SSα'" using vcα unfolding rvalid_claims_def by auto
  have SSβeq: "dnβ ∪ claims_of oβ = SSβ'" using vcβ unfolding rvalid_claims_def by auto
  have VVαeq: "ooovα ∪ {(v, k). routput.Val k v ∈ set oα} = VVα'" using vdα monα by auto
  have VVβeq: "ooovβ ∪ {(v, k). routput.Val k v ∈ set oβ} = VVβ'" using vdβ monβ by auto
  have wfobs: "wf_obs_seq obs" using wf_Until(6) unfolding wf_untili_r_def by blast
  have fveq: "FV_tra (Until α I β) = FV_tra β" using wf_Until(11) by auto
  have cardS: "card (FV_tra (Until α I β)) = n" using wf_Until(8) fveq by simp
  have lenβ: "length (fv_tra β) = n"
    using wf_Until(8) by (metis distinct_card distinct_fv_tra)
  have lenS: "length (fv_tra (Until α I β)) = n"
    using cardS by (metis distinct_card distinct_fv_tra)
  have lenf: "length (outp u) = n" if "length u = n" for u
    unfolding wf_Until(10) using lenS by simp
  have injn: "u = w" if lu: "length u = n" and lw: "length w = n" and e: "outp u = outp w" for u w
  proof (rule perm_tuple_inj_on[of "fv_tra β" "fv_tra (Until α I β)"])
    show "distinct (fv_tra β)" by (rule distinct_fv_tra)
    show "set (fv_tra (Until α I β)) = set (fv_tra β)" using fveq by simp
    show "length u = length (fv_tra β)" using lu lenβ by simp
    show "length w = length (fv_tra β)" using lw lenβ by simp
    show "perm_tuple (fv_tra β) (fv_tra (Until α I β)) u
        = perm_tuple (fv_tra β) (fv_tra (Until α I β)) w"
      using e unfolding wf_Until(10) .
  qed
  have inj_ap: "inj_on (apfst outp) {p. length (fst p) = n}"
  proof (rule inj_onI)
    fix p q assume p: "p ∈ {p. length (fst p) = n}" and q: "q ∈ {p. length (fst p) = n}"
      and e: "apfst outp p = apfst outp q"
    obtain a i where pp: "p = (a, i)" by fastforce
    obtain b j where qq: "q = (b, j)" by fastforce
    have "outp a = outp b" "i = j" using e unfolding pp qq by auto
    then show "p = q" using injn p q unfolding pp qq by auto
  qed
  have arβn: "∀(u, k) ∈ ooovβ. length u = n"
    using wf_rstate_VV_arity[OF wf_Until(4)] wf_Until(8) by auto
  have arβ'n: "∀(u, k) ∈ VVβ'. length u = n"
    using wf_rstate_VV_arity[OF wfβ'] wf_Until(8) by auto
  have Ear: "until_emitted proj I tm X Y ⊆ {p. length (fst p) = n}"
    if "∀(u, k) ∈ Y. length u = n" for tm X Y
    using until_emitted_arity[OF that] by fastforce
  have Sar: "until_settled proj I tm n X Y ⊆ {p. length (fst p) = n}" for tm X Y
    using until_settled_arity by fastforce
  have imdiff: "apfst outp ` (A - B) = apfst outp ` A - apfst outp ` B"
    if As: "A ⊆ {p. length (fst p) = n}" and Bs: "B ⊆ {p. length (fst p) = n}" for A B
  proof (intro equalityI subsetI)
    fix q assume "q ∈ apfst outp ` (A - B)"
    then obtain p where pA: "p ∈ A" and pB: "p ∉ B" and q: "q = apfst outp p" by auto
    have "q ∉ apfst outp ` B"
    proof
      assume "q ∈ apfst outp ` B"
      then obtain p' where p'B: "p' ∈ B" and q': "q = apfst outp p'" by auto
      have "p = p'"
        by (rule inj_onD[OF inj_ap]) (use q q' As Bs pA p'B in auto)
      then show False using pB p'B by simp
    qed
    then show "q ∈ apfst outp ` A - apfst outp ` B" using pA q by auto
  next
    fix q assume "q ∈ apfst outp ` A - apfst outp ` B"
    then obtain p where pA: "p ∈ A" and q: "q = apfst outp p" and nB: "q ∉ apfst outp ` B" by auto
    have "p ∉ B" using nB q by auto
    then show "q ∈ apfst outp ` (A - B)" using pA q by auto
  qed
  define obs2 where "obs2 = (case x of rpin.TS i t ⇒ insert_into_obsseq i t obs | _ ⇒ obs)"
  from until_op_r_steps_full[OF wf_Until(6) wf_Until(7) wf_Until(12) voβ' voα
      sI[unfolded insq_def] obs2_def] obtain vα2 vβ2 where
    opIeq: "opI = until_op_r proj I n obs2 (dnα ∪ claims_of oα) (dnβ ∪ claims_of oβ) vα2 vβ2" and
    Cwf: "wf_untili_r I obs2 (ooovα ∪ {(v, k). routput.Val k v ∈ set oα})
            (ooovβ ∪ {(v, k). routput.Val k v ∈ set oβ}) n vα2 vβ2" and
    refl': "robs_reflects π' obs2" and
    Cvo: "rvalid_outputs (until_settled_o proj I obs n dnα dnβ) n outI" and
    Cvd: "{(v, k). routput.Val k v ∈ set outI}
        = until_emitted_o proj I obs2 (ooovα ∪ {(v, k). routput.Val k v ∈ set oα})
            (ooovβ ∪ {(v, k). routput.Val k v ∈ set oβ})
          - until_emitted_o proj I obs ooovα ooovβ" and
    Ccl: "claims_of outI = until_settled_o proj I obs2 n (dnα ∪ claims_of oα) (dnβ ∪ claims_of oβ)
        - until_settled_o proj I obs n dnα dnβ" by blast
  have So: "until_settled_o proj I obs n X Y = until_settled proj I (rτ π) n X Y"
    for X Y :: "(event_data list × nat) set" by (rule until_settled_o_rt[OF wf_Until(7)])
  have Eo: "until_emitted_o proj I obs X Y = until_emitted proj I (rτ π) X Y"
    for X Y :: "(event_data list × nat) set" by (rule until_emitted_o_rt[OF wf_Until(7)])
  have So': "until_settled_o proj I obs2 n X Y = until_settled proj I (rτ π') n X Y"
    for X Y :: "(event_data list × nat) set" by (rule until_settled_o_rt[OF refl'])
  have Eo': "until_emitted_o proj I obs2 X Y = until_emitted proj I (rτ π') X Y"
    for X Y :: "(event_data list × nat) set" by (rule until_emitted_o_rt[OF refl'])
  have qmono: "tp_qualifies I obs2 j k" if q: "tp_qualifies I obs j k" for j k
  proof (cases x)
    case (Val p i v)
    have "obs2 = obs" unfolding obs2_def Val by simp
    then show ?thesis using q by simp
  next
    case (Adv A)
    have "obs2 = obs" unfolding obs2_def Adv by simp
    then show ?thesis using q by simp
  next
    case (TS i t)
    have extTS: "extend_rt (rpin.TS i t) π = Some π'" using wf_Until(12) TS by simp
    have o2: "obs2 = insert_into_obsseq i t obs" unfolding obs2_def TS by simp
    show ?thesis unfolding o2
      using tp_qualifies_TS_mono[OF wf_Until(7) wfobs extTS] q by blast
  qed
  have taumono: "rτ π ⊆⇩m rτ π'"
  proof (cases x)
    case (Val p i v)
    have e: "extend_rt (rpin.Val p i v) π = Some π'" using wf_Until(12) Val by simp
    show ?thesis by (simp add: extend_rt_Val_facts(2)[OF e] map_le_refl)
  next
    case (Adv A)
    have e: "extend_rt (rpin.Adv A) π = Some π'" using wf_Until(12) Adv by simp
    show ?thesis by (simp add: extend_rt_Adv_facts(2)[OF e] map_le_refl)
  next
    case (TS i t)
    have extTS: "extend_rt (rpin.TS i t) π = Some π'" using wf_Until(12) TS by simp
    show ?thesis by (rule extend_rt_TS_rτ_le[OF extTS])
  qed
  have wfstate: "wf_rstate π' M' (Until α I β)
      (apfst outp ` until_settled proj I (rτ π') n SSα' SSβ')
      (apfst outp ` until_emitted proj I (rτ π') VVα' VVβ')"
  proof (rule wf_rstate.wf_Until)
    show "M' = comp_op_r (λk. if k = 1 then Mα' else Mβ')
            (relayout_op outp (until_op_r proj I n obs2 SSα' SSβ' vα2 vβ2))"
      using M'eq opIeq SSαeq SSβeq by simp
    show "wf_rstate π' Mα' α SSα' VVα'" by (rule wfα')
    show "wf_rstate π' Mβ' β SSβ' VVβ'" by (rule wfβ')
    show "wf_untili_r I obs2 VVα' VVβ' n vα2 vβ2" using Cwf VVαeq VVβeq by simp
    show "robs_reflects π' obs2" by (rule refl')
    show "n = card (FV_tra β)" by (rule wf_Until(8))
    show "proj = perm_tuple (fv_tra β) (fv_tra α)" by (rule wf_Until(9))
    show "outp = perm_tuple (fv_tra β) (fv_tra (Until α I β))" by (rule wf_Until(10))
    show "FV_tra α ⊆ FV_tra β" by (rule wf_Until(11))
  qed
  have Aar: "∀A. routput.Adv A ∈ set outI ⟶ (∀(u, k) ∈ A. length u = n)"
  proof (intro allI impI)
    fix A assume "routput.Adv A ∈ set outI"
    then have "A ⊆ claims_of outI" by (rule Adv_sub_claims_of)
    then have "A ⊆ until_settled_o proj I obs2 n (dnα ∪ claims_of oα) (dnβ ∪ claims_of oβ)"
      unfolding Ccl by auto
    then show "∀(u, k) ∈ A. length u = n" by (auto simp: until_settled_o_def)
  qed
  have Dar: "∀(u, k) ∈ until_settled proj I (rτ π) n dnα dnβ. length u = n"
    using until_settled_arity by fastforce
  have vo: "rvalid_outputs (apfst outp ` until_settled proj I (rτ π) n dnα dnβ)
      (card (FV_tra (Until α I β))) out"
    unfolding outeq cardS
    by (rule rvalid_outputs_rout_map[OF injn lenf Cvo[unfolded So] Dar Aar])
  have monocore: "until_emitted proj I (rτ π) ooovα ooovβ
                ⊆ until_emitted proj I (rτ π') VVα' VVβ'"
  proof -
    have "until_emitted_o proj I obs ooovα ooovβ ⊆ until_emitted_o proj I obs2 ooovα ooovβ"
      by (rule until_emitted_o_obs_mono) (rule qmono)
    also have "… ⊆ until_emitted_o proj I obs2 VVα' VVβ'"
      by (intro until_emitted_o_mono) (use monα monβ in auto)
    finally show ?thesis unfolding Eo Eo' .
  qed
  have mono: "apfst outp ` until_emitted proj I (rτ π) ooovα ooovβ
            ⊆ apfst outp ` until_emitted proj I (rτ π') VVα' VVβ'"
    by (rule image_mono[OF monocore])
  have vdcore: "{(v, k). routput.Val k v ∈ set outI}
          = until_emitted proj I (rτ π') VVα' VVβ' - until_emitted proj I (rτ π) ooovα ooovβ"
    using Cvd unfolding Eo Eo' VVαeq VVβeq by simp
  have vd: "{(w, k). routput.Val k w ∈ set out}
          = apfst outp ` until_emitted proj I (rτ π') VVα' VVβ'
            - apfst outp ` until_emitted proj I (rτ π) ooovα ooovβ"
  proof -
    have "{(w, k). routput.Val k w ∈ set out}
        = apfst outp ` {(v, k). routput.Val k v ∈ set outI}"
      unfolding outeq by (rule val_set_rout_map)
    also have "… = apfst outp ` (until_emitted proj I (rτ π') VVα' VVβ'
                    - until_emitted proj I (rτ π) ooovα ooovβ)"
      unfolding vdcore by (rule refl)
    also have "… = apfst outp ` until_emitted proj I (rτ π') VVα' VVβ'
                  - apfst outp ` until_emitted proj I (rτ π) ooovα ooovβ"
      by (rule imdiff[OF Ear[OF arβ'n] Ear[OF arβn]])
    finally show ?thesis .
  qed
  have vc: "rvalid_claims (claims_of out)
      (apfst outp ` until_settled proj I (rτ π) n dnα dnβ)
      (apfst outp ` until_settled proj I (rτ π') n SSα' SSβ')"
  proof -
    have clcore: "claims_of outI = until_settled proj I (rτ π') n SSα' SSβ'
                                 - until_settled proj I (rτ π) n dnα dnβ"
      using Ccl unfolding So So' SSαeq SSβeq by simp
    have cl: "claims_of out = apfst outp ` until_settled proj I (rτ π') n SSα' SSβ'
                            - apfst outp ` until_settled proj I (rτ π) n dnα dnβ"
    proof -
      have "claims_of out = apfst outp ` claims_of outI"
        unfolding outeq by (rule claims_of_rout_map)
      also have "… = apfst outp ` (until_settled proj I (rτ π') n SSα' SSβ'
                      - until_settled proj I (rτ π) n dnα dnβ)"
        unfolding clcore by (rule refl)
      also have "… = apfst outp ` until_settled proj I (rτ π') n SSα' SSβ'
                    - apfst outp ` until_settled proj I (rτ π) n dnα dnβ"
        by (rule imdiff[OF Sar Sar])
      finally show ?thesis .
    qed
    have s1: "until_settled proj I (rτ π) n dnα dnβ ⊆ until_settled proj I (rτ π') n dnα dnβ"
      by (rule until_settled_mono_tm[OF taumono])
    have s2: "until_settled proj I (rτ π') n dnα dnβ ⊆ until_settled proj I (rτ π') n SSα' SSβ'"
      using SSαeq SSβeq by (intro until_settled_mono_dn) auto
    have sub: "apfst outp ` until_settled proj I (rτ π) n dnα dnβ
             ⊆ apfst outp ` until_settled proj I (rτ π') n SSα' SSβ'"
      by (rule image_mono) (use s1 s2 in auto)
    show ?thesis unfolding rvalid_claims_def cl using sub by auto
  qed
  show ?case
    by (rule exI[of _ "apfst outp ` until_settled proj I (rτ π') n SSα' SSβ'"],
        rule exI[of _ "apfst outp ` until_emitted proj I (rτ π') VVα' VVβ'"])
       (use wfstate vo mono vd vc in simp)
next
  case (wf_NegSince M M_α M_β outp proj I n obs dnα dnβ vα vβ π α ooovα β ooovβ)
  obtain oα Mα' where sα: "step M_α x = (oα, Mα')" by (metis surj_pair)
  obtain oβ Mβ' where sβ: "step M_β x = (oβ, Mβ')" by (metis surj_pair)
  define insq :: "(2, event_data) rinput list" where "insq = rii x @ map (roi 2) oβ @ map (roi 1) oα"
  obtain outI opI where sI: "steps (negsince_op_r proj I n obs dnα dnβ vα vβ) insq = (outI, opI)"
    by (metis surj_pair)
  have sIr: "steps (relayout_op outp (negsince_op_r proj I n obs dnα dnβ vα vβ)) insq
           = (map (rout_map outp) outI, relayout_op outp opI)"
    by (rule relayout_op_steps[OF sI])
  have sα': "step ((λk::2. if k = 1 then M_α else M_β) 1) x = (oα, Mα')" using sα by simp
  have sβ': "step ((λk::2. if k = 1 then M_α else M_β) 2) x = (oβ, Mβ')" using sβ by simp
  have fnup: "((λk::2. if k = 1 then M_α else M_β)(1 := Mα', 2 := Mβ')) = (λk. if k = 1 then Mα' else Mβ')"
    by (rule ext) (auto simp: fun_upd_def dest: not1_2_eq_2)
  have compstep: "step M x = (map (rout_map outp) outI,
      comp_op_r (λk::2. if k = 1 then Mα' else Mβ') (relayout_op outp opI))"
    using comp_op_r_step_2[OF sα' sβ' sIr[unfolded insq_def]] wf_NegSince(1) fnup by simp
  have outeq: "out = map (rout_map outp) outI"
    and M'eq: "M' = comp_op_r (λk::2. if k = 1 then Mα' else Mβ') (relayout_op outp opI)"
    using wf_NegSince(13) compstep by auto
  from wf_NegSince(3)[OF wf_NegSince(12) sα] obtain SSα' VVα' where
    wfα': "wf_rstate π' Mα' α SSα' VVα'" and
    voα: "rvalid_outputs dnα (card (FV_tra α)) oα" and
    monα: "ooovα ⊆ VVα'" and
    vdα: "{(v, k). routput.Val k v ∈ set oα} = VVα' - ooovα" and
    vcα: "rvalid_claims (claims_of oα) dnα SSα'" by blast
  from wf_NegSince(5)[OF wf_NegSince(12) sβ] obtain SSβ' VVβ' where
    wfβ': "wf_rstate π' Mβ' β SSβ' VVβ'" and
    voβ: "rvalid_outputs dnβ (card (FV_tra β)) oβ" and
    monβ: "ooovβ ⊆ VVβ'" and
    vdβ: "{(v, k). routput.Val k v ∈ set oβ} = VVβ' - ooovβ" and
    vcβ: "rvalid_claims (claims_of oβ) dnβ SSβ'" by blast
  have voβ': "rvalid_outputs dnβ n oβ" using voβ wf_NegSince(8) by simp
  have SSαeq: "dnα ∪ claims_of oα = SSα'" using vcα unfolding rvalid_claims_def by auto
  have SSβeq: "dnβ ∪ claims_of oβ = SSβ'" using vcβ unfolding rvalid_claims_def by auto
  have VVαeq: "ooovα ∪ {(v, k). routput.Val k v ∈ set oα} = VVα'" using vdα monα by auto
  have VVβeq: "ooovβ ∪ {(v, k). routput.Val k v ∈ set oβ} = VVβ'" using vdβ monβ by auto
  have wfobs: "wf_obs_seq obs" using wf_NegSince(6) unfolding wf_negi_r_def by blast
  have fveq: "FV_tra (NegSince α I β) = FV_tra β" using wf_NegSince(11) by auto
  have cardS: "card (FV_tra (NegSince α I β)) = n" using wf_NegSince(8) fveq by simp
  have lenβ: "length (fv_tra β) = n"
    using wf_NegSince(8) by (metis distinct_card distinct_fv_tra)
  have lenS: "length (fv_tra (NegSince α I β)) = n"
    using cardS by (metis distinct_card distinct_fv_tra)
  have lenf: "length (outp u) = n" if "length u = n" for u
    unfolding wf_NegSince(10) using lenS by simp
  have injn: "u = w" if lu: "length u = n" and lw: "length w = n" and e: "outp u = outp w" for u w
  proof (rule perm_tuple_inj_on[of "fv_tra β" "fv_tra (NegSince α I β)"])
    show "distinct (fv_tra β)" by (rule distinct_fv_tra)
    show "set (fv_tra (NegSince α I β)) = set (fv_tra β)" using fveq by simp
    show "length u = length (fv_tra β)" using lu lenβ by simp
    show "length w = length (fv_tra β)" using lw lenβ by simp
    show "perm_tuple (fv_tra β) (fv_tra (NegSince α I β)) u
        = perm_tuple (fv_tra β) (fv_tra (NegSince α I β)) w"
      using e unfolding wf_NegSince(10) .
  qed
  have inj_ap: "inj_on (apfst outp) {p. length (fst p) = n}"
  proof (rule inj_onI)
    fix p q assume p: "p ∈ {p. length (fst p) = n}" and q: "q ∈ {p. length (fst p) = n}"
      and e: "apfst outp p = apfst outp q"
    obtain a i where pp: "p = (a, i)" by fastforce
    obtain b j where qq: "q = (b, j)" by fastforce
    have "outp a = outp b" "i = j" using e unfolding pp qq by auto
    then show "p = q" using injn p q unfolding pp qq by auto
  qed
  have arβn: "∀(u, k) ∈ ooovβ. length u = n"
    using wf_rstate_VV_arity[OF wf_NegSince(4)] wf_NegSince(8) by auto
  have arβ'n: "∀(u, k) ∈ VVβ'. length u = n"
    using wf_rstate_VV_arity[OF wfβ'] wf_NegSince(8) by auto
  have Ear: "negsince_emitted proj I tm dn X Y ⊆ {p. length (fst p) = n}"
    if "∀(u, k) ∈ Y. length u = n" for tm dn X Y
    using negsince_emitted_arity[OF that] by fastforce
  have Sar: "since_settled proj tm n X Y ⊆ {p. length (fst p) = n}" for tm X Y
    using since_settled_arity by fastforce
  have imdiff: "apfst outp ` (A - B) = apfst outp ` A - apfst outp ` B"
    if As: "A ⊆ {p. length (fst p) = n}" and Bs: "B ⊆ {p. length (fst p) = n}" for A B
  proof (intro equalityI subsetI)
    fix q assume "q ∈ apfst outp ` (A - B)"
    then obtain p where pA: "p ∈ A" and pB: "p ∉ B" and q: "q = apfst outp p" by auto
    have "q ∉ apfst outp ` B"
    proof
      assume "q ∈ apfst outp ` B"
      then obtain p' where p'B: "p' ∈ B" and q': "q = apfst outp p'" by auto
      have "p = p'" by (rule inj_onD[OF inj_ap]) (use q q' As Bs pA p'B in auto)
      then show False using pB p'B by simp
    qed
    then show "q ∈ apfst outp ` A - apfst outp ` B" using pA q by auto
  next
    fix q assume "q ∈ apfst outp ` A - apfst outp ` B"
    then obtain p where pA: "p ∈ A" and q: "q = apfst outp p" and nB: "q ∉ apfst outp ` B" by auto
    have "p ∉ B" using nB q by auto
    then show "q ∈ apfst outp ` (A - B)" using pA q by auto
  qed
  have pbα: "pbnd dnα" by (rule wf_rstate_SS_pbnd[OF wf_NegSince(2)])
  have advα: "∀A. routput.Adv A ∈ set oα ⟶ pbnd A"
  proof (intro allI impI)
    fix A assume "routput.Adv A ∈ set oα"
    then have "A ⊆ claims_of oα" by (rule Adv_sub_claims_of)
    also have "… ⊆ SSα'" using vcα unfolding rvalid_claims_def by auto
    finally show "pbnd A" using pbnd_subset wf_rstate_SS_pbnd[OF wfα'] by blast
  qed
  have freshα: "⋀w k. routput.Val k w ∈ set oα ⟹ (w, k) ∉ dnα"
    using rvalid_outputs_val_fresh[OF voα] by blast
  define obs2 where "obs2 = (case x of rpin.TS i t ⇒ insert_into_obsseq i t obs | _ ⇒ obs)"
  from negsince_op_r_steps_full[OF wf_NegSince(6) wf_NegSince(7) wf_NegSince(12) voβ' voα
      pbα advα sI[unfolded insq_def] obs2_def] obtain vα2 vβ2 where
    opIeq: "opI = negsince_op_r proj I n obs2 (dnα ∪ claims_of oα) (dnβ ∪ claims_of oβ) vα2 vβ2" and
    Cwf: "wf_negi_r I obs2 (ooovα ∪ {(v, k). routput.Val k v ∈ set oα})
            (ooovβ ∪ {(v, k). routput.Val k v ∈ set oβ}) n vα2 vβ2" and
    refl': "robs_reflects π' obs2" and
    Cvo: "rvalid_outputs (since_settled_o proj obs n dnα dnβ) n outI" and
    Cvd: "{(v, k). routput.Val k v ∈ set outI}
        = negsince_emitted_o proj I obs2 (dnα ∪ claims_of oα)
            (ooovα ∪ {(v, k). routput.Val k v ∈ set oα})
            (ooovβ ∪ {(v, k). routput.Val k v ∈ set oβ})
          - negsince_emitted_o proj I obs dnα ooovα ooovβ" and
    Ccl: "claims_of outI = since_settled_o proj obs2 n (dnα ∪ claims_of oα) (dnβ ∪ claims_of oβ)
        - since_settled_o proj obs n dnα dnβ" and
    Cpb: "pbnd (dnα ∪ claims_of oα)" by blast
  have So: "since_settled_o proj obs n X Y = since_settled proj (rτ π) n X Y"
    for X Y :: "(event_data list × nat) set" by (rule since_settled_o_rt[OF wf_NegSince(7)])
  have So': "since_settled_o proj obs2 n X Y = since_settled proj (rτ π') n X Y"
    for X Y :: "(event_data list × nat) set" by (rule since_settled_o_rt[OF refl'])
  have Eo: "negsince_emitted_o proj I obs dn X Y = negsince_emitted proj I (rτ π) dn X Y"
    for dn X Y :: "(event_data list × nat) set" by (rule negsince_emitted_o_rt[OF wf_NegSince(7)])
  have Eo': "negsince_emitted_o proj I obs2 dn X Y = negsince_emitted proj I (rτ π') dn X Y"
    for dn X Y :: "(event_data list × nat) set" by (rule negsince_emitted_o_rt[OF refl'])
  have qmono: "tp_qualifies I obs2 j k" if q: "tp_qualifies I obs j k" for j k
  proof (cases x)
    case (Val p i v)
    have "obs2 = obs" unfolding obs2_def Val by simp
    then show ?thesis using q by simp
  next
    case (Adv A)
    have "obs2 = obs" unfolding obs2_def Adv by simp
    then show ?thesis using q by simp
  next
    case (TS i t)
    have extTS: "extend_rt (rpin.TS i t) π = Some π'" using wf_NegSince(12) TS by simp
    have o2: "obs2 = insert_into_obsseq i t obs" unfolding obs2_def TS by simp
    show ?thesis unfolding o2 using tp_qualifies_TS_mono[OF wf_NegSince(7) wfobs extTS] q by blast
  qed
  have taumono: "rτ π ⊆⇩m rτ π'"
  proof (cases x)
    case (Val p i v)
    have e: "extend_rt (rpin.Val p i v) π = Some π'" using wf_NegSince(12) Val by simp
    show ?thesis by (simp add: extend_rt_Val_facts(2)[OF e] map_le_refl)
  next
    case (Adv A)
    have e: "extend_rt (rpin.Adv A) π = Some π'" using wf_NegSince(12) Adv by simp
    show ?thesis by (simp add: extend_rt_Adv_facts(2)[OF e] map_le_refl)
  next
    case (TS i t)
    have extTS: "extend_rt (rpin.TS i t) π = Some π'" using wf_NegSince(12) TS by simp
    show ?thesis by (rule extend_rt_TS_rτ_le[OF extTS])
  qed
  have wfstate: "wf_rstate π' M' (NegSince α I β)
      (apfst outp ` since_settled proj (rτ π') n SSα' SSβ')
      (apfst outp ` negsince_emitted proj I (rτ π') SSα' VVα' VVβ')"
  proof (rule wf_rstate.wf_NegSince)
    show "M' = comp_op_r (λk. if k = 1 then Mα' else Mβ')
            (relayout_op outp (negsince_op_r proj I n obs2 SSα' SSβ' vα2 vβ2))"
      using M'eq opIeq SSαeq SSβeq by simp
    show "wf_rstate π' Mα' α SSα' VVα'" by (rule wfα')
    show "wf_rstate π' Mβ' β SSβ' VVβ'" by (rule wfβ')
    show "wf_negi_r I obs2 VVα' VVβ' n vα2 vβ2" using Cwf VVαeq VVβeq by simp
    show "robs_reflects π' obs2" by (rule refl')
    show "n = card (FV_tra β)" by (rule wf_NegSince(8))
    show "proj = perm_tuple (fv_tra β) (fv_tra α)" by (rule wf_NegSince(9))
    show "outp = perm_tuple (fv_tra β) (fv_tra (NegSince α I β))" by (rule wf_NegSince(10))
    show "FV_tra α ⊆ FV_tra β" by (rule wf_NegSince(11))
  qed
  have Aar: "∀A. routput.Adv A ∈ set outI ⟶ (∀(u, k) ∈ A. length u = n)"
  proof (intro allI impI)
    fix A assume "routput.Adv A ∈ set outI"
    then have "A ⊆ claims_of outI" by (rule Adv_sub_claims_of)
    then have "A ⊆ since_settled_o proj obs2 n (dnα ∪ claims_of oα) (dnβ ∪ claims_of oβ)"
      unfolding Ccl by auto
    then show "∀(u, k) ∈ A. length u = n" by (auto simp: since_settled_o_def)
  qed
  have Dar: "∀(u, k) ∈ since_settled proj (rτ π) n dnα dnβ. length u = n"
    using since_settled_arity by fastforce
  have vo: "rvalid_outputs (apfst outp ` since_settled proj (rτ π) n dnα dnβ)
      (card (FV_tra (NegSince α I β))) out"
    unfolding outeq cardS
    by (rule rvalid_outputs_rout_map[OF injn lenf Cvo[unfolded So] Dar Aar])
  have embed: "negsince_emitted proj I (rτ π) dnα ooovα ooovβ
             ⊆ negsince_emitted proj I (rτ π') SSα' VVα' VVβ'"
  proof -
    have "negsince_emitted_o proj I obs dnα ooovα ooovβ
        ⊆ negsince_emitted_o proj I obs2 (dnα ∪ claims_of oα) VVα' VVβ'"
    proof (rule negsince_emitted_o_embed[OF qmono])
      show "dnα ⊆ dnα ∪ claims_of oα" by blast
      show "ooovβ ⊆ VVβ'" using monβ .
      fix p assume pV: "p ∈ VVα'" and pn: "p ∉ ooovα"
      have "p ∈ {(v, k). routput.Val k v ∈ set oα}" using pV pn VVαeq by blast
      then show "p ∉ dnα" using freshα by auto
    qed
    then show ?thesis unfolding Eo Eo' SSαeq[symmetric] .
  qed
  have mono: "apfst outp ` negsince_emitted proj I (rτ π) dnα ooovα ooovβ
            ⊆ apfst outp ` negsince_emitted proj I (rτ π') SSα' VVα' VVβ'"
    by (rule image_mono[OF embed])
  have vdcore: "{(v, k). routput.Val k v ∈ set outI}
          = negsince_emitted proj I (rτ π') SSα' VVα' VVβ'
            - negsince_emitted proj I (rτ π) dnα ooovα ooovβ"
    using Cvd unfolding Eo Eo' SSαeq VVαeq VVβeq by simp
  have vd: "{(w, k). routput.Val k w ∈ set out}
          = apfst outp ` negsince_emitted proj I (rτ π') SSα' VVα' VVβ'
            - apfst outp ` negsince_emitted proj I (rτ π) dnα ooovα ooovβ"
  proof -
    have "{(w, k). routput.Val k w ∈ set out}
        = apfst outp ` {(v, k). routput.Val k v ∈ set outI}"
      unfolding outeq by (rule val_set_rout_map)
    also have "… = apfst outp ` (negsince_emitted proj I (rτ π') SSα' VVα' VVβ'
                    - negsince_emitted proj I (rτ π) dnα ooovα ooovβ)"
      unfolding vdcore by (rule refl)
    also have "… = apfst outp ` negsince_emitted proj I (rτ π') SSα' VVα' VVβ'
                  - apfst outp ` negsince_emitted proj I (rτ π) dnα ooovα ooovβ"
      by (rule imdiff[OF Ear[OF arβ'n] Ear[OF arβn]])
    finally show ?thesis .
  qed
  have vc: "rvalid_claims (claims_of out)
      (apfst outp ` since_settled proj (rτ π) n dnα dnβ)
      (apfst outp ` since_settled proj (rτ π') n SSα' SSβ')"
  proof -
    have clcore: "claims_of outI = since_settled proj (rτ π') n SSα' SSβ'
                                 - since_settled proj (rτ π) n dnα dnβ"
      using Ccl unfolding So So' SSαeq SSβeq by simp
    have cl: "claims_of out = apfst outp ` since_settled proj (rτ π') n SSα' SSβ'
                            - apfst outp ` since_settled proj (rτ π) n dnα dnβ"
    proof -
      have "claims_of out = apfst outp ` claims_of outI"
        unfolding outeq by (rule claims_of_rout_map)
      also have "… = apfst outp ` (since_settled proj (rτ π') n SSα' SSβ'
                      - since_settled proj (rτ π) n dnα dnβ)"
        unfolding clcore by (rule refl)
      also have "… = apfst outp ` since_settled proj (rτ π') n SSα' SSβ'
                    - apfst outp ` since_settled proj (rτ π) n dnα dnβ"
        by (rule imdiff[OF Sar Sar])
      finally show ?thesis .
    qed
    have s1: "since_settled proj (rτ π) n dnα dnβ ⊆ since_settled proj (rτ π') n dnα dnβ"
      by (rule since_settled_mono_tm[OF taumono])
    have s2: "since_settled proj (rτ π') n dnα dnβ ⊆ since_settled proj (rτ π') n SSα' SSβ'"
      using SSαeq SSβeq by (intro since_settled_mono_dn) auto
    have sub: "apfst outp ` since_settled proj (rτ π) n dnα dnβ
             ⊆ apfst outp ` since_settled proj (rτ π') n SSα' SSβ'"
      by (rule image_mono) (use s1 s2 in auto)
    show ?thesis unfolding rvalid_claims_def cl using sub by auto
  qed
  show ?case
    by (rule exI[of _ "apfst outp ` since_settled proj (rτ π') n SSα' SSβ'"],
        rule exI[of _ "apfst outp ` negsince_emitted proj I (rτ π') SSα' VVα' VVβ'"])
       (use wfstate vo mono vd vc in simp)
next
  case (wf_NegUntil M M_α M_β outp proj I n obs dnα dnβ vα vβ π α ooovα β ooovβ)
  obtain oα Mα' where sα: "step M_α x = (oα, Mα')" by (metis surj_pair)
  obtain oβ Mβ' where sβ: "step M_β x = (oβ, Mβ')" by (metis surj_pair)
  define insq :: "(2, event_data) rinput list" where "insq = rii x @ map (roi 2) oβ @ map (roi 1) oα"
  obtain outI opI where sI: "steps (neguntil_op_r proj I n obs dnα dnβ vα vβ) insq = (outI, opI)"
    by (metis surj_pair)
  have sIr: "steps (relayout_op outp (neguntil_op_r proj I n obs dnα dnβ vα vβ)) insq
           = (map (rout_map outp) outI, relayout_op outp opI)"
    by (rule relayout_op_steps[OF sI])
  have sα': "step ((λk::2. if k = 1 then M_α else M_β) 1) x = (oα, Mα')" using sα by simp
  have sβ': "step ((λk::2. if k = 1 then M_α else M_β) 2) x = (oβ, Mβ')" using sβ by simp
  have fnup: "((λk::2. if k = 1 then M_α else M_β)(1 := Mα', 2 := Mβ')) = (λk. if k = 1 then Mα' else Mβ')"
    by (rule ext) (auto simp: fun_upd_def dest: not1_2_eq_2)
  have compstep: "step M x = (map (rout_map outp) outI,
      comp_op_r (λk::2. if k = 1 then Mα' else Mβ') (relayout_op outp opI))"
    using comp_op_r_step_2[OF sα' sβ' sIr[unfolded insq_def]] wf_NegUntil(1) fnup by simp
  have outeq: "out = map (rout_map outp) outI"
    and M'eq: "M' = comp_op_r (λk::2. if k = 1 then Mα' else Mβ') (relayout_op outp opI)"
    using wf_NegUntil(13) compstep by auto
  from wf_NegUntil(3)[OF wf_NegUntil(12) sα] obtain SSα' VVα' where
    wfα': "wf_rstate π' Mα' α SSα' VVα'" and
    voα: "rvalid_outputs dnα (card (FV_tra α)) oα" and
    monα: "ooovα ⊆ VVα'" and
    vdα: "{(v, k). routput.Val k v ∈ set oα} = VVα' - ooovα" and
    vcα: "rvalid_claims (claims_of oα) dnα SSα'" by blast
  from wf_NegUntil(5)[OF wf_NegUntil(12) sβ] obtain SSβ' VVβ' where
    wfβ': "wf_rstate π' Mβ' β SSβ' VVβ'" and
    voβ: "rvalid_outputs dnβ (card (FV_tra β)) oβ" and
    monβ: "ooovβ ⊆ VVβ'" and
    vdβ: "{(v, k). routput.Val k v ∈ set oβ} = VVβ' - ooovβ" and
    vcβ: "rvalid_claims (claims_of oβ) dnβ SSβ'" by blast
  have voβ': "rvalid_outputs dnβ n oβ" using voβ wf_NegUntil(8) by simp
  have SSαeq: "dnα ∪ claims_of oα = SSα'" using vcα unfolding rvalid_claims_def by auto
  have SSβeq: "dnβ ∪ claims_of oβ = SSβ'" using vcβ unfolding rvalid_claims_def by auto
  have VVαeq: "ooovα ∪ {(v, k). routput.Val k v ∈ set oα} = VVα'" using vdα monα by auto
  have VVβeq: "ooovβ ∪ {(v, k). routput.Val k v ∈ set oβ} = VVβ'" using vdβ monβ by auto
  have wfobs: "wf_obs_seq obs" using wf_NegUntil(6) unfolding wf_negi_r_def by blast
  have fveq: "FV_tra (NegUntil α I β) = FV_tra β" using wf_NegUntil(11) by auto
  have cardS: "card (FV_tra (NegUntil α I β)) = n" using wf_NegUntil(8) fveq by simp
  have lenβ: "length (fv_tra β) = n"
    using wf_NegUntil(8) by (metis distinct_card distinct_fv_tra)
  have lenS: "length (fv_tra (NegUntil α I β)) = n"
    using cardS by (metis distinct_card distinct_fv_tra)
  have lenf: "length (outp u) = n" if "length u = n" for u
    unfolding wf_NegUntil(10) using lenS by simp
  have injn: "u = w" if lu: "length u = n" and lw: "length w = n" and e: "outp u = outp w" for u w
  proof (rule perm_tuple_inj_on[of "fv_tra β" "fv_tra (NegUntil α I β)"])
    show "distinct (fv_tra β)" by (rule distinct_fv_tra)
    show "set (fv_tra (NegUntil α I β)) = set (fv_tra β)" using fveq by simp
    show "length u = length (fv_tra β)" using lu lenβ by simp
    show "length w = length (fv_tra β)" using lw lenβ by simp
    show "perm_tuple (fv_tra β) (fv_tra (NegUntil α I β)) u
        = perm_tuple (fv_tra β) (fv_tra (NegUntil α I β)) w"
      using e unfolding wf_NegUntil(10) .
  qed
  have inj_ap: "inj_on (apfst outp) {p. length (fst p) = n}"
  proof (rule inj_onI)
    fix p q assume p: "p ∈ {p. length (fst p) = n}" and q: "q ∈ {p. length (fst p) = n}"
      and e: "apfst outp p = apfst outp q"
    obtain a i where pp: "p = (a, i)" by fastforce
    obtain b j where qq: "q = (b, j)" by fastforce
    have "outp a = outp b" "i = j" using e unfolding pp qq by auto
    then show "p = q" using injn p q unfolding pp qq by auto
  qed
  have arβn: "∀(u, k) ∈ ooovβ. length u = n"
    using wf_rstate_VV_arity[OF wf_NegUntil(4)] wf_NegUntil(8) by auto
  have arβ'n: "∀(u, k) ∈ VVβ'. length u = n"
    using wf_rstate_VV_arity[OF wfβ'] wf_NegUntil(8) by auto
  have Ear: "neguntil_emitted proj I tm dn X Y ⊆ {p. length (fst p) = n}"
    if "∀(u, k) ∈ Y. length u = n" for tm dn X Y
    using neguntil_emitted_arity[OF that] by fastforce
  have Sar: "until_settled proj I tm n X Y ⊆ {p. length (fst p) = n}" for tm X Y
    using until_settled_arity by fastforce
  have imdiff: "apfst outp ` (A - B) = apfst outp ` A - apfst outp ` B"
    if As: "A ⊆ {p. length (fst p) = n}" and Bs: "B ⊆ {p. length (fst p) = n}" for A B
  proof (intro equalityI subsetI)
    fix q assume "q ∈ apfst outp ` (A - B)"
    then obtain p where pA: "p ∈ A" and pB: "p ∉ B" and q: "q = apfst outp p" by auto
    have "q ∉ apfst outp ` B"
    proof
      assume "q ∈ apfst outp ` B"
      then obtain p' where p'B: "p' ∈ B" and q': "q = apfst outp p'" by auto
      have "p = p'" by (rule inj_onD[OF inj_ap]) (use q q' As Bs pA p'B in auto)
      then show False using pB p'B by simp
    qed
    then show "q ∈ apfst outp ` A - apfst outp ` B" using pA q by auto
  next
    fix q assume "q ∈ apfst outp ` A - apfst outp ` B"
    then obtain p where pA: "p ∈ A" and q: "q = apfst outp p" and nB: "q ∉ apfst outp ` B" by auto
    have "p ∉ B" using nB q by auto
    then show "q ∈ apfst outp ` (A - B)" using pA q by auto
  qed
  have pbα: "pbnd dnα" by (rule wf_rstate_SS_pbnd[OF wf_NegUntil(2)])
  have advα: "∀A. routput.Adv A ∈ set oα ⟶ pbnd A"
  proof (intro allI impI)
    fix A assume "routput.Adv A ∈ set oα"
    then have "A ⊆ claims_of oα" by (rule Adv_sub_claims_of)
    also have "… ⊆ SSα'" using vcα unfolding rvalid_claims_def by auto
    finally show "pbnd A" using pbnd_subset wf_rstate_SS_pbnd[OF wfα'] by blast
  qed
  have freshα: "⋀w k. routput.Val k w ∈ set oα ⟹ (w, k) ∉ dnα"
    using rvalid_outputs_val_fresh[OF voα] by blast
  define obs2 where "obs2 = (case x of rpin.TS i t ⇒ insert_into_obsseq i t obs | _ ⇒ obs)"
  from neguntil_op_r_steps_full[OF wf_NegUntil(6) wf_NegUntil(7) wf_NegUntil(12) voβ' voα
      pbα advα sI[unfolded insq_def] obs2_def] obtain vα2 vβ2 where
    opIeq: "opI = neguntil_op_r proj I n obs2 (dnα ∪ claims_of oα) (dnβ ∪ claims_of oβ) vα2 vβ2" and
    Cwf: "wf_negi_r I obs2 (ooovα ∪ {(v, k). routput.Val k v ∈ set oα})
            (ooovβ ∪ {(v, k). routput.Val k v ∈ set oβ}) n vα2 vβ2" and
    refl': "robs_reflects π' obs2" and
    Cvo: "rvalid_outputs (until_settled_o proj I obs n dnα dnβ) n outI" and
    Cvd: "{(v, k). routput.Val k v ∈ set outI}
        = neguntil_emitted_o proj I obs2 (dnα ∪ claims_of oα)
            (ooovα ∪ {(v, k). routput.Val k v ∈ set oα})
            (ooovβ ∪ {(v, k). routput.Val k v ∈ set oβ})
          - neguntil_emitted_o proj I obs dnα ooovα ooovβ" and
    Ccl: "claims_of outI = until_settled_o proj I obs2 n (dnα ∪ claims_of oα) (dnβ ∪ claims_of oβ)
        - until_settled_o proj I obs n dnα dnβ" and
    Cpb: "pbnd (dnα ∪ claims_of oα)" by blast
  have So: "until_settled_o proj I obs n X Y = until_settled proj I (rτ π) n X Y"
    for X Y :: "(event_data list × nat) set" by (rule until_settled_o_rt[OF wf_NegUntil(7)])
  have So': "until_settled_o proj I obs2 n X Y = until_settled proj I (rτ π') n X Y"
    for X Y :: "(event_data list × nat) set" by (rule until_settled_o_rt[OF refl'])
  have Eo: "neguntil_emitted_o proj I obs dn X Y = neguntil_emitted proj I (rτ π) dn X Y"
    for dn X Y :: "(event_data list × nat) set" by (rule neguntil_emitted_o_rt[OF wf_NegUntil(7)])
  have Eo': "neguntil_emitted_o proj I obs2 dn X Y = neguntil_emitted proj I (rτ π') dn X Y"
    for dn X Y :: "(event_data list × nat) set" by (rule neguntil_emitted_o_rt[OF refl'])
  have qmono: "tp_qualifies I obs2 j k" if q: "tp_qualifies I obs j k" for j k
  proof (cases x)
    case (Val p i v)
    have "obs2 = obs" unfolding obs2_def Val by simp
    then show ?thesis using q by simp
  next
    case (Adv A)
    have "obs2 = obs" unfolding obs2_def Adv by simp
    then show ?thesis using q by simp
  next
    case (TS i t)
    have extTS: "extend_rt (rpin.TS i t) π = Some π'" using wf_NegUntil(12) TS by simp
    have o2: "obs2 = insert_into_obsseq i t obs" unfolding obs2_def TS by simp
    show ?thesis unfolding o2 using tp_qualifies_TS_mono[OF wf_NegUntil(7) wfobs extTS] q by blast
  qed
  have taumono: "rτ π ⊆⇩m rτ π'"
  proof (cases x)
    case (Val p i v)
    have e: "extend_rt (rpin.Val p i v) π = Some π'" using wf_NegUntil(12) Val by simp
    show ?thesis by (simp add: extend_rt_Val_facts(2)[OF e] map_le_refl)
  next
    case (Adv A)
    have e: "extend_rt (rpin.Adv A) π = Some π'" using wf_NegUntil(12) Adv by simp
    show ?thesis by (simp add: extend_rt_Adv_facts(2)[OF e] map_le_refl)
  next
    case (TS i t)
    have extTS: "extend_rt (rpin.TS i t) π = Some π'" using wf_NegUntil(12) TS by simp
    show ?thesis by (rule extend_rt_TS_rτ_le[OF extTS])
  qed
  have wfstate: "wf_rstate π' M' (NegUntil α I β)
      (apfst outp ` until_settled proj I (rτ π') n SSα' SSβ')
      (apfst outp ` neguntil_emitted proj I (rτ π') SSα' VVα' VVβ')"
  proof (rule wf_rstate.wf_NegUntil)
    show "M' = comp_op_r (λk. if k = 1 then Mα' else Mβ')
            (relayout_op outp (neguntil_op_r proj I n obs2 SSα' SSβ' vα2 vβ2))"
      using M'eq opIeq SSαeq SSβeq by simp
    show "wf_rstate π' Mα' α SSα' VVα'" by (rule wfα')
    show "wf_rstate π' Mβ' β SSβ' VVβ'" by (rule wfβ')
    show "wf_negi_r I obs2 VVα' VVβ' n vα2 vβ2" using Cwf VVαeq VVβeq by simp
    show "robs_reflects π' obs2" by (rule refl')
    show "n = card (FV_tra β)" by (rule wf_NegUntil(8))
    show "proj = perm_tuple (fv_tra β) (fv_tra α)" by (rule wf_NegUntil(9))
    show "outp = perm_tuple (fv_tra β) (fv_tra (NegUntil α I β))" by (rule wf_NegUntil(10))
    show "FV_tra α ⊆ FV_tra β" by (rule wf_NegUntil(11))
  qed
  have Aar: "∀A. routput.Adv A ∈ set outI ⟶ (∀(u, k) ∈ A. length u = n)"
  proof (intro allI impI)
    fix A assume "routput.Adv A ∈ set outI"
    then have "A ⊆ claims_of outI" by (rule Adv_sub_claims_of)
    then have "A ⊆ until_settled_o proj I obs2 n (dnα ∪ claims_of oα) (dnβ ∪ claims_of oβ)"
      unfolding Ccl by auto
    then show "∀(u, k) ∈ A. length u = n" by (auto simp: until_settled_o_def)
  qed
  have Dar: "∀(u, k) ∈ until_settled proj I (rτ π) n dnα dnβ. length u = n"
    using until_settled_arity by fastforce
  have vo: "rvalid_outputs (apfst outp ` until_settled proj I (rτ π) n dnα dnβ)
      (card (FV_tra (NegUntil α I β))) out"
    unfolding outeq cardS
    by (rule rvalid_outputs_rout_map[OF injn lenf Cvo[unfolded So] Dar Aar])
  have embed: "neguntil_emitted proj I (rτ π) dnα ooovα ooovβ
             ⊆ neguntil_emitted proj I (rτ π') SSα' VVα' VVβ'"
  proof -
    have "neguntil_emitted_o proj I obs dnα ooovα ooovβ
        ⊆ neguntil_emitted_o proj I obs2 (dnα ∪ claims_of oα) VVα' VVβ'"
    proof (rule neguntil_emitted_o_embed[OF qmono])
      show "dnα ⊆ dnα ∪ claims_of oα" by blast
      show "ooovβ ⊆ VVβ'" using monβ .
      fix p assume pV: "p ∈ VVα'" and pn: "p ∉ ooovα"
      have "p ∈ {(v, k). routput.Val k v ∈ set oα}" using pV pn VVαeq by blast
      then show "p ∉ dnα" using freshα by auto
    qed
    then show ?thesis unfolding Eo Eo' SSαeq[symmetric] .
  qed
  have mono: "apfst outp ` neguntil_emitted proj I (rτ π) dnα ooovα ooovβ
            ⊆ apfst outp ` neguntil_emitted proj I (rτ π') SSα' VVα' VVβ'"
    by (rule image_mono[OF embed])
  have vdcore: "{(v, k). routput.Val k v ∈ set outI}
          = neguntil_emitted proj I (rτ π') SSα' VVα' VVβ'
            - neguntil_emitted proj I (rτ π) dnα ooovα ooovβ"
    using Cvd unfolding Eo Eo' SSαeq VVαeq VVβeq by simp
  have vd: "{(w, k). routput.Val k w ∈ set out}
          = apfst outp ` neguntil_emitted proj I (rτ π') SSα' VVα' VVβ'
            - apfst outp ` neguntil_emitted proj I (rτ π) dnα ooovα ooovβ"
  proof -
    have "{(w, k). routput.Val k w ∈ set out}
        = apfst outp ` {(v, k). routput.Val k v ∈ set outI}"
      unfolding outeq by (rule val_set_rout_map)
    also have "… = apfst outp ` (neguntil_emitted proj I (rτ π') SSα' VVα' VVβ'
                    - neguntil_emitted proj I (rτ π) dnα ooovα ooovβ)"
      unfolding vdcore by (rule refl)
    also have "… = apfst outp ` neguntil_emitted proj I (rτ π') SSα' VVα' VVβ'
                  - apfst outp ` neguntil_emitted proj I (rτ π) dnα ooovα ooovβ"
      by (rule imdiff[OF Ear[OF arβ'n] Ear[OF arβn]])
    finally show ?thesis .
  qed
  have vc: "rvalid_claims (claims_of out)
      (apfst outp ` until_settled proj I (rτ π) n dnα dnβ)
      (apfst outp ` until_settled proj I (rτ π') n SSα' SSβ')"
  proof -
    have clcore: "claims_of outI = until_settled proj I (rτ π') n SSα' SSβ'
                                 - until_settled proj I (rτ π) n dnα dnβ"
      using Ccl unfolding So So' SSαeq SSβeq by simp
    have cl: "claims_of out = apfst outp ` until_settled proj I (rτ π') n SSα' SSβ'
                            - apfst outp ` until_settled proj I (rτ π) n dnα dnβ"
    proof -
      have "claims_of out = apfst outp ` claims_of outI"
        unfolding outeq by (rule claims_of_rout_map)
      also have "… = apfst outp ` (until_settled proj I (rτ π') n SSα' SSβ'
                      - until_settled proj I (rτ π) n dnα dnβ)"
        unfolding clcore by (rule refl)
      also have "… = apfst outp ` until_settled proj I (rτ π') n SSα' SSβ'
                    - apfst outp ` until_settled proj I (rτ π) n dnα dnβ"
        by (rule imdiff[OF Sar Sar])
      finally show ?thesis .
    qed
    have s1: "until_settled proj I (rτ π) n dnα dnβ ⊆ until_settled proj I (rτ π') n dnα dnβ"
      by (rule until_settled_mono_tm[OF taumono])
    have s2: "until_settled proj I (rτ π') n dnα dnβ ⊆ until_settled proj I (rτ π') n SSα' SSβ'"
      using SSαeq SSβeq by (intro until_settled_mono_dn) auto
    have sub: "apfst outp ` until_settled proj I (rτ π) n dnα dnβ
             ⊆ apfst outp ` until_settled proj I (rτ π') n SSα' SSβ'"
      by (rule image_mono) (use s1 s2 in auto)
    show ?thesis unfolding rvalid_claims_def cl using sub by auto
  qed
  show ?case
    by (rule exI[of _ "apfst outp ` until_settled proj I (rτ π') n SSα' SSβ'"],
        rule exI[of _ "apfst outp ` neguntil_emitted proj I (rτ π') SSα' VVα' VVβ'"])
       (use wfstate vo mono vd vc in simp)
qed

theorem steps_correct_r:
  "wf_rstate π M φ SS VV ⟹ extend_rts xs π = Some π' ⟹ steps M xs = (out, M') ⟹
   ∃SS' VV'. wf_rstate π' M' φ SS' VV' ∧
   rvalid_outputs SS (card (FV_tra φ)) out ∧
   VV ⊆ VV' ∧
   {(v, i). routput.Val i v ∈ set out} = VV' - VV ∧
   rvalid_claims (claims_of out) SS SS'"
proof (induct xs arbitrary: π M SS VV out M')
  case Nil
  then have pp: "π' = π" and oo: "out = []" and MM: "M' = M" by auto
  show ?case unfolding oo MM pp
    using Nil(1) by (intro exI[of _ SS] exI[of _ VV]) (auto simp: rvalid_claims_empty)
next
  case (Cons y ys)
  from Cons(3) obtain π1 where y: "extend_rt y π = Some π1"
    and rest: "extend_rts ys π1 = Some π'"
    by (auto split: option.splits)
  obtain o1 M1 where s1: "step M y = (o1, M1)" by (cases "step M y") auto
  obtain o2 M2 where s2: "steps M1 ys = (o2, M2)" by (cases "steps M1 ys") auto
  have out: "out = o1 @ o2" and M'eq: "M' = M2"
    using Cons(4) by (auto simp: steps_Cons s1 s2)
  from step_correct_r[OF Cons(2) y s1] obtain SS1 VV1 where
    wf1: "wf_rstate π1 M1 φ SS1 VV1" and
    vo1: "rvalid_outputs SS (card (FV_tra φ)) o1" and
    mo1: "VV ⊆ VV1" and
    vd1: "{(v, i). routput.Val i v ∈ set o1} = VV1 - VV" and
    vC1: "rvalid_claims (claims_of o1) SS SS1" by blast
  from Cons(1)[OF wf1 rest s2] obtain SS2 VV2 where
    wf2: "wf_rstate π' M2 φ SS2 VV2" and
    vo2: "rvalid_outputs SS1 (card (FV_tra φ)) o2" and
    mo2: "VV1 ⊆ VV2" and
    vd2: "{(v, i). routput.Val i v ∈ set o2} = VV2 - VV1" and
    vC2: "rvalid_claims (claims_of o2) SS1 SS2" by blast
  have vo: "rvalid_outputs SS (card (FV_tra φ)) out"
    unfolding out rvalid_outputs_append_iff rout_D_rvalid_claims[OF vC1]
    using vo1 vo2 by blast
  have mono: "VV ⊆ VV2" using mo1 mo2 by blast
  have vd: "{(v, i). routput.Val i v ∈ set out} = VV2 - VV"
    unfolding out using vd1 vd2 mo1 mo2 by auto
  have vC: "rvalid_claims (claims_of out) SS SS2"
    unfolding out claims_of_append by (rule rvalid_claims_trans[OF vC1 vC2])
  from wf2 vo mono vd vC show ?case unfolding M'eq by blast
qed

end
