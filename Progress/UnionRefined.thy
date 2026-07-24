theory UnionRefined
  imports BaseRefined
begin

section ‹The union operator on per-valuation progress›

text ‹The positive disjunction ‹α ∨ β› at pair granularity.  A tuple ‹u› (in ‹α›'s attribute
  order) is a verdict as soon as it appears on either side; a per-time-point dedup buffer ‹X›
  suppresses the second appearance, so no re-arrival subtraction is needed.  ‹u› is SETTLED only
  when both sides have settled it: ‹(u, tp) ∈ dn 1 ∧ (perm u, tp) ∈ dn 2›, where ‹perm› reorders
  an ‹α›-tuple into ‹β›'s attribute order.  A claim carries the pairs newly settled by the
  incoming ‹Adv›.›

definition "UNION attrs A B = A ∪ map_prod (perm_tuple (attrs 2) (attrs 1)) id ` B"

definition "SSU dnα dnβ attrs = {(u, tp). (u, tp) ∈ dnα ∧ (perm_tuple (attrs 1) (attrs 2) u, tp) ∈ dnβ}"

primcorec union_op_r ::
  "(2 ⇒ ('a list × nat) set) ⇒ (2 ⇒ nat list) ⇒ (tp ⇀ 'a list set) ⇒ 'a rbinary_operator" where
  "union_op_r dn attrs X = Op (λx. case x of
     rinput.Val k i v ⇒
      (let v' = (if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v) in
       (if v' ∈ (case X i of Some S ⇒ S | None ⇒ {}) then [] else [routput.Val i v'],
        union_op_r dn attrs (X(i ↦ (case X i of Some S ⇒ insert v' S | None ⇒ {v'})))))
   | rinput.Adv k A ⇒
       ([routput.Adv (if k = 1 then {(u, tp). (u, tp) ∈ A ∧ (perm_tuple (attrs 1) (attrs 2) u, tp) ∈ dn 2}
                       else {(u, tp). (u, tp) ∈ dn 1 ∧ (perm_tuple (attrs 1) (attrs 2) u, tp) ∈ A})],
        union_op_r (dn(k := dn k ∪ A)) attrs X)
   | rinput.TS i t ⇒ ([], union_op_r dn attrs X))"

section ‹The invariant›

text ‹The buffer holds exactly the union verdicts already emitted, which is the whole announced
  verdict set ‹ooov› (dedup keeps it a set).›

definition "wf_unioni_r dnα dnβ ooov α β dn attrs X ⟷
  dn (1 :: 2) = dnα ∧
  dn (2 :: 2) = dnβ ∧
  attrs (1 :: 2) = fv_tra α ∧
  attrs (2 :: 2) = fv_tra β ∧
  FV_tra α = FV_tra β ∧
  length (attrs 1) = length (attrs 2) ∧
  distinct (attrs 1) ∧ distinct (attrs 2) ∧
  (∀(v,_) ∈ ooov. length v = length (attrs 1)) ∧
  {(v, tp). v ∈ case_option {} id (X tp)} = ooov"

lemma wf_unioni_r_cong_ooov:
  assumes "wf_unioni_r dnα dnβ ooov α β dn attrs X"
  assumes "ooov' = ooov"
  shows "wf_unioni_r dnα dnβ ooov' α β dn attrs X"
  unfolding assms(2) by (rule assms(1))

section ‹The timestamp step›

lemma union_op_r_step_TS:
  "wf_unioni_r dnα dnβ ooov α β dn attrs X ⟹
   step (union_op_r dn attrs X) (rinput.TS i ts) = (out, M) ⟹
   M = union_op_r dn attrs X ∧ wf_unioni_r dnα dnβ ooov α β dn attrs X ∧ out = []"
  unfolding union_op_r.simps rinput.case by blast

section ‹Announced set and verdict set›

lemma SSU_alt: "SSU dnα dnβ attrs = {(u, tp) ∈ dnα. (perm_tuple (attrs 1) (attrs 2) u, tp) ∈ dnβ}"
  unfolding SSU_def by auto

section ‹The verdict step›

lemma union_op_r_step_Val:
  assumes wf: "wf_unioni_r dnα dnβ ooov α β dn attrs X"
  assumes len_v: "length v = length (attrs k)"
  assumes step: "step (union_op_r dn attrs X) (rinput.Val k i v) = (out, M)"
  shows "∃X'. M = union_op_r dn attrs X' ∧
     wf_unioni_r dnα dnβ (insert ((if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v), i) ooov) α β dn attrs X' ∧
     out = (if ((if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v), i) ∈ ooov then []
            else [routput.Val i (if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v)]) ∧
     claims_of out = {}"
proof -
  define v' where "v' = (if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v)"
  have alen: "length (attrs 1) = length (attrs 2)" using wf unfolding wf_unioni_r_def by simp
  have lenv': "length v' = length (attrs 1)"
  proof (cases "k = 1")
    case True then show ?thesis using len_v unfolding v'_def by simp
  next
    case False then have "k = 2" using not1_2_eq_2 by blast
    then show ?thesis unfolding v'_def by simp
  qed
  have bufrel: "⋀u tp. u ∈ case_option {} id (X tp) ⟷ (u, tp) ∈ ooov"
    using wf unfolding wf_unioni_r_def by (auto simp: set_eq_iff)
  have inXi: "(v' ∈ (case X i of Some S ⇒ S | None ⇒ {})) ⟷ (v', i) ∈ ooov"
    using bufrel[of v' i] by (simp split: option.splits)
  define X' where "X' = X(i ↦ (case X i of Some S ⇒ insert v' S | None ⇒ {v'}))"
  have step': "(if v' ∈ (case X i of Some S ⇒ S | None ⇒ {}) then [] else [routput.Val i v'],
                union_op_r dn attrs X') = (out, M)"
    using step unfolding union_op_r.simps rinput.case Let_def v'_def[symmetric] X'_def[symmetric] by simp
  have out_eq: "out = (if (v', i) ∈ ooov then [] else [routput.Val i v'])"
    using step' inXi by (auto split: if_splits)
  have M_eq: "M = union_op_r dn attrs X'" using step' by simp
  have bufX': "{(u, tp). u ∈ case_option {} id (X' tp)} = insert (v', i) ooov"
  proof -
    have "{(u, tp). u ∈ case_option {} id (X' tp)} = insert (v', i) {(u, tp). u ∈ case_option {} id (X tp)}"
      unfolding X'_def by (auto split: option.splits if_splits)
    then show ?thesis using wf unfolding wf_unioni_r_def by simp
  qed
  have oolen: "⋀u tp. (u, tp) ∈ ooov ⟹ length u = length (attrs 1)"
    using wf unfolding wf_unioni_r_def by (elim conjE) blast
  have wf': "wf_unioni_r dnα dnβ (insert (v', i) ooov) α β dn attrs X'"
    unfolding wf_unioni_r_def
  proof (intro conjI)
    show "dn (1::2) = dnα" "dn (2::2) = dnβ" "attrs (1::2) = fv_tra α" "attrs (2::2) = fv_tra β"
      "FV_tra α = FV_tra β" "length (attrs 1) = length (attrs 2)" "distinct (attrs 1)" "distinct (attrs 2)"
      using wf unfolding wf_unioni_r_def by auto
    show "∀(u,_) ∈ insert (v', i) ooov. length u = length (attrs 1)"
      using oolen lenv' by auto
    show "{(u, tp). u ∈ case_option {} id (X' tp)} = insert (v', i) ooov" by (rule bufX')
  qed
  show ?thesis
    using M_eq wf' out_eq unfolding v'_def[symmetric] by (intro exI[of _ X']) simp
qed

section ‹The completion step›

lemma union_op_r_step_Adv:
  assumes wf: "wf_unioni_r dnα dnβ ooov α β dn attrs X"
  assumes fresh: "A ∩ dn k = {}"
  assumes step: "step (union_op_r dn attrs X) (rinput.Adv k A) = (out, M)"
  shows "M = union_op_r (dn(k := dn k ∪ A)) attrs X ∧
     wf_unioni_r (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ) ooov α β
       (dn(k := dn k ∪ A)) attrs X ∧
     out = [routput.Adv (if k = 1 then {(u, tp). (u, tp) ∈ A ∧ (perm_tuple (attrs 1) (attrs 2) u, tp) ∈ dnβ}
                          else {(u, tp). (u, tp) ∈ dnα ∧ (perm_tuple (attrs 1) (attrs 2) u, tp) ∈ A})] ∧
     claims_of out = (if k = 1 then {(u, tp). (u, tp) ∈ A ∧ (perm_tuple (attrs 1) (attrs 2) u, tp) ∈ dnβ}
                       else {(u, tp). (u, tp) ∈ dnα ∧ (perm_tuple (attrs 1) (attrs 2) u, tp) ∈ A})"
proof -
  have dn1: "dn 1 = dnα" and dn2: "dn 2 = dnβ" using wf unfolding wf_unioni_r_def by simp_all
  have step': "([routput.Adv (if k = 1 then {(u, tp). (u, tp) ∈ A ∧ (perm_tuple (attrs 1) (attrs 2) u, tp) ∈ dn 2}
                               else {(u, tp). (u, tp) ∈ dn 1 ∧ (perm_tuple (attrs 1) (attrs 2) u, tp) ∈ A})],
                union_op_r (dn(k := dn k ∪ A)) attrs X) = (out, M)"
    using step unfolding union_op_r.simps rinput.case by simp
  have out_eq: "out = [routput.Adv (if k = 1 then {(u, tp). (u, tp) ∈ A ∧ (perm_tuple (attrs 1) (attrs 2) u, tp) ∈ dnβ}
                                     else {(u, tp). (u, tp) ∈ dnα ∧ (perm_tuple (attrs 1) (attrs 2) u, tp) ∈ A})]"
    using step' unfolding dn1 dn2 by simp
  have M_eq: "M = union_op_r (dn(k := dn k ∪ A)) attrs X" using step' by simp
  have wf': "wf_unioni_r (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ) ooov α β
       (dn(k := dn k ∪ A)) attrs X"
    unfolding wf_unioni_r_def
  proof (intro conjI)
    show "(dn(k := dn k ∪ A)) (1::2) = (if k = 1 then dnα ∪ A else dnα)"
      using dn1 by (cases "k = 1") (auto dest: not1_2_eq_2)
    show "(dn(k := dn k ∪ A)) (2::2) = (if k = 2 then dnβ ∪ A else dnβ)"
      using dn2 by (cases "k = 2") (auto dest: not1_2_eq_2)
    show "attrs (1::2) = fv_tra α" "attrs (2::2) = fv_tra β" "FV_tra α = FV_tra β"
      "length (attrs 1) = length (attrs 2)" "distinct (attrs 1)" "distinct (attrs 2)"
      "{(u, tp). u ∈ case_option {} id (X tp)} = ooov"
      using wf unfolding wf_unioni_r_def by auto
    show "∀(u,_) ∈ ooov. length u = length (attrs 1)"
      using wf unfolding wf_unioni_r_def by (elim conjE) blast
  qed
  show ?thesis using M_eq wf' out_eq by (simp add: claims_of_append)
qed

section ‹Batch accumulators›

lemma UNION_insert_left[simp]: "UNION attrs (insert x A) B = insert x (UNION attrs A B)"
  by (auto simp: UNION_def)

lemma UNION_insert_right:
  "UNION attrs A (insert x B) = insert (map_prod (perm_tuple (attrs 2) (attrs 1)) id x) (UNION attrs A B)"
  by (auto simp: UNION_def)

lemma UNION_empty[simp]: "UNION attrs {} {} = {}"
  by (simp add: UNION_def)

section ‹The completion capstone: state evolution›

lemma union_op_r_steps_state:
  "wf_unioni_r dnα dnβ ooov α β dn attrs X ⟹ rvalid_inputs dn attrs is ⟹
   steps (union_op_r dn attrs X) is = (out, M) ⟹
   ∃dn' X'. M = union_op_r dn' attrs X' ∧
     wf_unioni_r (dnα ∪ InA 1 is) (dnβ ∪ InA 2 is)
       (ooov ∪ UNION attrs (InV 1 is) (InV 2 is)) α β dn' attrs X'"
proof (induct "is" arbitrary: dnα dnβ ooov dn X out M)
  case Nil
  then have "M = union_op_r dn attrs X" by simp
  then show ?case using Nil.prems(1) by (intro exI[of _ dn] exI[of _ X]) simp
next
  case (Cons x xs)
  obtain o1 M1 where s1: "step (union_op_r dn attrs X) x = (o1, M1)" by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 xs = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (union_op_r dn attrs X) (x # xs) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have MM: "M = M2" using Cons.prems(3) decomp by simp
  show ?case
  proof (cases x)
    case (Val k i v)
    have len_v: "length v = length (attrs k)" and vit: "rvalid_inputs dn attrs xs"
      using Cons.prems(2) unfolding Val by auto
    from union_op_r_step_Val[OF Cons.prems(1) len_v s1[unfolded Val]] obtain X1 where
      M1: "M1 = union_op_r dn attrs X1" and
      wf1: "wf_unioni_r dnα dnβ (insert ((if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v), i) ooov) α β dn attrs X1"
      by auto
    from Cons.hyps[OF wf1 vit s2[unfolded M1]] obtain dn' X' where
      IH: "M2 = union_op_r dn' attrs X'"
      "wf_unioni_r (dnα ∪ InA 1 xs) (dnβ ∪ InA 2 xs)
         (insert ((if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v), i) ooov ∪ UNION attrs (InV 1 xs) (InV 2 xs))
         α β dn' attrs X'" by auto
    have sets: "insert ((if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v), i) ooov ∪ UNION attrs (InV 1 xs) (InV 2 xs)
              = ooov ∪ UNION attrs (InV 1 (x # xs)) (InV 2 (x # xs))"
      "dnα ∪ InA 1 xs = dnα ∪ InA 1 (x # xs)" "dnβ ∪ InA 2 xs = dnβ ∪ InA 2 (x # xs)"
      unfolding Val by (auto simp: InV_Cons_Val UNION_insert_right map_prod_def dest: not1_2_eq_2)
    show ?thesis using IH unfolding MM sets by (intro exI[of _ dn'] exI[of _ X']) simp
  next
    case (Adv k A)
    have fresh: "A ∩ dn k = {}" and vit: "rvalid_inputs (dn(k := dn k ∪ A)) attrs xs"
      using Cons.prems(2) unfolding Adv by auto
    from union_op_r_step_Adv[OF Cons.prems(1) fresh s1[unfolded Adv]] have
      M1: "M1 = union_op_r (dn(k := dn k ∪ A)) attrs X" and
      wf1: "wf_unioni_r (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ) ooov α β
              (dn(k := dn k ∪ A)) attrs X" by blast+
    from Cons.hyps[OF wf1 vit s2[unfolded M1]] obtain dn' X' where
      IH: "M2 = union_op_r dn' attrs X'"
      "wf_unioni_r ((if k = 1 then dnα ∪ A else dnα) ∪ InA 1 xs) ((if k = 2 then dnβ ∪ A else dnβ) ∪ InA 2 xs)
         (ooov ∪ UNION attrs (InV 1 xs) (InV 2 xs)) α β dn' attrs X'" by auto
    have sets: "(if k = 1 then dnα ∪ A else dnα) ∪ InA 1 xs = dnα ∪ InA 1 (x # xs)"
      "(if k = 2 then dnβ ∪ A else dnβ) ∪ InA 2 xs = dnβ ∪ InA 2 (x # xs)"
      "ooov ∪ UNION attrs (InV 1 xs) (InV 2 xs) = ooov ∪ UNION attrs (InV 1 (x # xs)) (InV 2 (x # xs))"
      unfolding Adv by (auto simp: InA_Cons_Adv)
    show ?thesis using IH unfolding MM sets by (intro exI[of _ dn'] exI[of _ X']) simp
  next
    case (TS i t)
    have vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding TS by auto
    from union_op_r_step_TS[OF Cons.prems(1) s1[unfolded TS]] have
      M1: "M1 = union_op_r dn attrs X" and
      wf1: "wf_unioni_r dnα dnβ ooov α β dn attrs X" by blast+
    from Cons.hyps[OF wf1 vit s2[unfolded M1]] obtain dn' X' where
      IH: "M2 = union_op_r dn' attrs X'"
      "wf_unioni_r (dnα ∪ InA 1 xs) (dnβ ∪ InA 2 xs) (ooov ∪ UNION attrs (InV 1 xs) (InV 2 xs)) α β dn' attrs X'"
      by auto
    show ?thesis using IH unfolding MM TS by (intro exI[of _ dn'] exI[of _ X']) simp
  qed
qed

section ‹The completion capstone: claim delta›

lemma union_op_r_steps_claims:
  "wf_unioni_r dnα dnβ ooov α β dn attrs X ⟹ rvalid_inputs dn attrs is ⟹
   steps (union_op_r dn attrs X) is = (out, M) ⟹
   rvalid_claims (claims_of out) (SSU dnα dnβ attrs) (SSU (dnα ∪ InA 1 is) (dnβ ∪ InA 2 is) attrs)"
proof (induct "is" arbitrary: dnα dnβ ooov dn X out M)
  case Nil then have "out = []" by simp
  then show ?case by (simp add: rvalid_claims_empty)
next
  case (Cons x xs)
  obtain o1 M1 where s1: "step (union_op_r dn attrs X) x = (o1, M1)" by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 xs = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (union_op_r dn attrs X) (x # xs) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" using Cons.prems(3) decomp by simp
  have dn1: "dn 1 = dnα" and dn2: "dn 2 = dnβ" using Cons.prems(1) unfolding wf_unioni_r_def by simp_all
  show ?case
  proof (cases x)
    case (Val k i v)
    have len_v: "length v = length (attrs k)" and vit: "rvalid_inputs dn attrs xs"
      using Cons.prems(2) unfolding Val by auto
    from union_op_r_step_Val[OF Cons.prems(1) len_v s1[unfolded Val]] obtain X1 where
      M1: "M1 = union_op_r dn attrs X1" and
      wf1: "wf_unioni_r dnα dnβ (insert ((if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v), i) ooov) α β dn attrs X1" and
      cl1: "claims_of o1 = {}" by auto
    from Cons.hyps[OF wf1 vit s2[unfolded M1]]
    have IH: "rvalid_claims (claims_of o2) (SSU dnα dnβ attrs) (SSU (dnα ∪ InA 1 xs) (dnβ ∪ InA 2 xs) attrs)" .
    have step_claim: "rvalid_claims (claims_of (o1 @ o2)) (SSU dnα dnβ attrs) (SSU (dnα ∪ InA 1 xs) (dnβ ∪ InA 2 xs) attrs)"
      unfolding claims_of_append cl1 using IH by simp
    show ?thesis unfolding OUT Val using step_claim by simp
  next
    case (Adv k A)
    have fresh: "A ∩ dn k = {}" and vit: "rvalid_inputs (dn(k := dn k ∪ A)) attrs xs"
      using Cons.prems(2) unfolding Adv by auto
    from union_op_r_step_Adv[OF Cons.prems(1) fresh s1[unfolded Adv]] have
      M1: "M1 = union_op_r (dn(k := dn k ∪ A)) attrs X" and
      wf1: "wf_unioni_r (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ) ooov α β (dn(k := dn k ∪ A)) attrs X" and
      cl1: "claims_of o1 = (if k = 1 then {(u, tp). (u, tp) ∈ A ∧ (perm_tuple (attrs 1) (attrs 2) u, tp) ∈ dnβ}
                            else {(u, tp). (u, tp) ∈ dnα ∧ (perm_tuple (attrs 1) (attrs 2) u, tp) ∈ A})" by blast+
    have psc: "rvalid_claims (claims_of o1) (SSU dnα dnβ attrs)
                 (SSU (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ) attrs)"
    proof (cases "k = 1")
      case True
      then have "A ∩ dnα = {}" using fresh dn1 by simp
      then show ?thesis using True cl1 unfolding rvalid_claims_def SSU_def by auto
    next
      case False
      then have k2: "k = 2" using not1_2_eq_2 by blast
      then have "A ∩ dnβ = {}" using fresh dn2 by simp
      then show ?thesis using False k2 cl1 unfolding rvalid_claims_def SSU_def by auto
    qed
    from Cons.hyps[OF wf1 vit s2[unfolded M1]]
    have IH: "rvalid_claims (claims_of o2)
                (SSU (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ) attrs)
                (SSU ((if k = 1 then dnα ∪ A else dnα) ∪ InA 1 xs) ((if k = 2 then dnβ ∪ A else dnβ) ∪ InA 2 xs) attrs)" .
    have trans: "rvalid_claims (claims_of o1 ∪ claims_of o2) (SSU dnα dnβ attrs)
                (SSU ((if k = 1 then dnα ∪ A else dnα) ∪ InA 1 xs) ((if k = 2 then dnβ ∪ A else dnβ) ∪ InA 2 xs) attrs)"
      by (rule rvalid_claims_trans[OF psc IH])
    have sets: "(if k = 1 then dnα ∪ A else dnα) ∪ InA 1 xs = dnα ∪ InA 1 (x # xs)"
      "(if k = 2 then dnβ ∪ A else dnβ) ∪ InA 2 xs = dnβ ∪ InA 2 (x # xs)"
      unfolding Adv by (auto simp: InA_Cons_Adv)
    show ?thesis unfolding OUT claims_of_append sets[symmetric] by (rule trans)
  next
    case (TS i t)
    have vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding TS by auto
    from union_op_r_step_TS[OF Cons.prems(1) s1[unfolded TS]] have
      M1: "M1 = union_op_r dn attrs X" and o1e: "o1 = []" by blast+
    from Cons.hyps[OF Cons.prems(1) vit s2[unfolded M1]]
    have IH: "rvalid_claims (claims_of o2) (SSU dnα dnβ attrs) (SSU (dnα ∪ InA 1 xs) (dnβ ∪ InA 2 xs) attrs)" .
    show ?thesis unfolding OUT TS o1e using IH by (simp add: claims_of_append)
  qed
qed

section ‹The completion capstone: output validity›

lemma union_op_r_steps_vo:
  "wf_unioni_r dnα dnβ ooov α β dn attrs X ⟹ rvalid_inputs dn attrs is ⟹
   steps (union_op_r dn attrs X) is = (out, M) ⟹
   rvalid_outputs (SSU dnα dnβ attrs) (length (attrs 1)) out"
proof (induct "is" arbitrary: dnα dnβ ooov dn X out M)
  case Nil then have "out = []" by simp
  then show ?case by simp
next
  case (Cons x xs)
  obtain o1 M1 where s1: "step (union_op_r dn attrs X) x = (o1, M1)" by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 xs = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (union_op_r dn attrs X) (x # xs) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" using Cons.prems(3) decomp by simp
  have dn1: "dn 1 = dnα" and dn2: "dn 2 = dnβ" and adistinct2: "distinct (attrs 2)"
    and alen: "length (attrs 1) = length (attrs 2)" and afv: "FV_tra α = FV_tra β"
    and aa1: "attrs 1 = fv_tra α" and aa2: "attrs 2 = fv_tra β"
    using Cons.prems(1) unfolding wf_unioni_r_def by simp_all
  have setattrs: "set (attrs 2) ⊆ set (attrs 1)" using afv aa1 aa2 by auto
  show ?case
  proof (cases x)
    case (Val k i v)
    have len_v: "length v = length (attrs k)" and notin: "(v, i) ∉ dn k" and vit: "rvalid_inputs dn attrs xs"
      using Cons.prems(2) unfolding Val by auto
    define v' where "v' = (if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v)"
    have lenv': "length v' = length (attrs 1)"
      using len_v alen unfolding v'_def by (cases "k = 1") (auto dest: not1_2_eq_2)
    have ssu_fresh: "(v', i) ∉ SSU dnα dnβ attrs"
    proof (cases "k = 1")
      case True
      then have "(v', i) ∉ dnα" using notin dn1 unfolding v'_def by simp
      then show ?thesis unfolding SSU_def by auto
    next
      case False
      then have k2: "k = 2" using not1_2_eq_2 by blast
      have "perm_tuple (attrs 1) (attrs 2) v' = v"
        unfolding v'_def using k2 adistinct2 setattrs len_v by (simp add: perm_tuple_cancel)
      then have "(perm_tuple (attrs 1) (attrs 2) v', i) ∉ dnβ" using notin dn2 k2 by simp
      then show ?thesis unfolding SSU_def by auto
    qed
    from union_op_r_step_Val[OF Cons.prems(1) len_v s1[unfolded Val], folded v'_def] obtain X1 where
      M1: "M1 = union_op_r dn attrs X1" and
      wf1: "wf_unioni_r dnα dnβ (insert (v', i) ooov) α β dn attrs X1" and
      out1: "o1 = (if (v', i) ∈ ooov then [] else [routput.Val i v'])" and
      cl1: "claims_of o1 = {}" by auto
    have vo1: "rvalid_outputs (SSU dnα dnβ attrs) (length (attrs 1)) o1"
      using out1 ssu_fresh lenv' by (auto split: if_splits)
    from Cons.hyps[OF wf1 vit s2[unfolded M1]]
    have vo2: "rvalid_outputs (SSU dnα dnβ attrs) (length (attrs 1)) o2" .
    show ?thesis unfolding OUT rvalid_outputs_append_iff using vo1 vo2 cl1 by (simp add: rout_D_conv)
  next
    case (Adv k A)
    have fresh: "A ∩ dn k = {}" and vit: "rvalid_inputs (dn(k := dn k ∪ A)) attrs xs"
      using Cons.prems(2) unfolding Adv by auto
    from union_op_r_step_Adv[OF Cons.prems(1) fresh s1[unfolded Adv]] have
      M1: "M1 = union_op_r (dn(k := dn k ∪ A)) attrs X" and
      wf1: "wf_unioni_r (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ) ooov α β (dn(k := dn k ∪ A)) attrs X" and
      cl1: "claims_of o1 = (if k = 1 then {(u, tp). (u, tp) ∈ A ∧ (perm_tuple (attrs 1) (attrs 2) u, tp) ∈ dnβ}
                            else {(u, tp). (u, tp) ∈ dnα ∧ (perm_tuple (attrs 1) (attrs 2) u, tp) ∈ A})" and
      out1: "o1 = [routput.Adv (if k = 1 then {(u, tp). (u, tp) ∈ A ∧ (perm_tuple (attrs 1) (attrs 2) u, tp) ∈ dnβ}
                                 else {(u, tp). (u, tp) ∈ dnα ∧ (perm_tuple (attrs 1) (attrs 2) u, tp) ∈ A})]" by blast+
    have advfresh: "claims_of o1 ∩ SSU dnα dnβ attrs = {}"
      using fresh dn1 dn2 unfolding cl1 SSU_def by (cases "k = 1") (auto dest: not1_2_eq_2)
    have vo1: "rvalid_outputs (SSU dnα dnβ attrs) (length (attrs 1)) o1"
      using out1 advfresh unfolding cl1 by (simp split: if_splits)
    have psc: "rvalid_claims (claims_of o1) (SSU dnα dnβ attrs)
                 (SSU (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ) attrs)"
    proof (cases "k = 1")
      case True
      then have "A ∩ dnα = {}" using fresh dn1 by simp
      then show ?thesis using True cl1 unfolding rvalid_claims_def SSU_def by auto
    next
      case False
      then have k2: "k = 2" using not1_2_eq_2 by blast
      then have "A ∩ dnβ = {}" using fresh dn2 by simp
      then show ?thesis using False k2 cl1 unfolding rvalid_claims_def SSU_def by auto
    qed
    from Cons.hyps[OF wf1 vit s2[unfolded M1]]
    have vo2: "rvalid_outputs (SSU (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ) attrs) (length (attrs 1)) o2" .
    show ?thesis unfolding OUT rvalid_outputs_append_iff rout_D_rvalid_claims[OF psc] using vo1 vo2 by blast
  next
    case (TS i t)
    have vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding TS by auto
    from union_op_r_step_TS[OF Cons.prems(1) s1[unfolded TS]] have
      M1: "M1 = union_op_r dn attrs X" and o1e: "o1 = []" by blast+
    from Cons.hyps[OF Cons.prems(1) vit s2[unfolded M1]]
    have vo2: "rvalid_outputs (SSU dnα dnβ attrs) (length (attrs 1)) o2" .
    show ?thesis unfolding OUT TS o1e using vo2 by simp
  qed
qed

section ‹The completion capstone: verdict delta›

lemma union_op_r_steps_vd:
  "wf_unioni_r dnα dnβ ooov α β dn attrs X ⟹ rvalid_inputs dn attrs is ⟹
   steps (union_op_r dn attrs X) is = (out, M) ⟹
   {(w, j). routput.Val j w ∈ set out} = UNION attrs (InV 1 is) (InV 2 is) - ooov"
proof (induct "is" arbitrary: dnα dnβ ooov dn X out M)
  case Nil then have "out = []" by simp
  then show ?case by (simp add: UNION_def)
next
  case (Cons x xs)
  obtain o1 M1 where s1: "step (union_op_r dn attrs X) x = (o1, M1)" by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 xs = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (union_op_r dn attrs X) (x # xs) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" using Cons.prems(3) decomp by simp
  have setout: "{(w, j). routput.Val j w ∈ set out}
      = {(w, j). routput.Val j w ∈ set o1} ∪ {(w, j). routput.Val j w ∈ set o2}"
    unfolding OUT by auto
  show ?case
  proof (cases x)
    case (Val k i v)
    have len_v: "length v = length (attrs k)" and vit: "rvalid_inputs dn attrs xs"
      using Cons.prems(2) unfolding Val by auto
    define v' where "v' = (if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v)"
    from union_op_r_step_Val[OF Cons.prems(1) len_v s1[unfolded Val], folded v'_def] obtain X1 where
      M1: "M1 = union_op_r dn attrs X1" and
      wf1: "wf_unioni_r dnα dnβ (insert (v', i) ooov) α β dn attrs X1" and
      out1: "o1 = (if (v', i) ∈ ooov then [] else [routput.Val i v'])" by auto
    have v1: "{(w, j). routput.Val j w ∈ set o1} = (if (v', i) ∈ ooov then {} else {(v', i)})"
      using out1 by (auto split: if_splits)
    from Cons.hyps[OF wf1 vit s2[unfolded M1]]
    have ih: "{(w, j). routput.Val j w ∈ set o2} = UNION attrs (InV 1 xs) (InV 2 xs) - insert (v', i) ooov" .
    have setUN: "UNION attrs (InV 1 (x # xs)) (InV 2 (x # xs)) = insert (v', i) (UNION attrs (InV 1 xs) (InV 2 xs))"
      unfolding Val v'_def by (cases "k = 1") (auto simp: InV_Cons_Val UNION_insert_right map_prod_def dest: not1_2_eq_2)
    show ?thesis unfolding setout v1 ih setUN by (auto split: if_splits)
  next
    case (Adv k A)
    have fresh: "A ∩ dn k = {}" and vit: "rvalid_inputs (dn(k := dn k ∪ A)) attrs xs"
      using Cons.prems(2) unfolding Adv by auto
    from union_op_r_step_Adv[OF Cons.prems(1) fresh s1[unfolded Adv]] have
      M1: "M1 = union_op_r (dn(k := dn k ∪ A)) attrs X" and
      wf1: "wf_unioni_r (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ) ooov α β (dn(k := dn k ∪ A)) attrs X" and
      out1: "o1 = [routput.Adv (if k = 1 then {(u, tp). (u, tp) ∈ A ∧ (perm_tuple (attrs 1) (attrs 2) u, tp) ∈ dnβ}
                                 else {(u, tp). (u, tp) ∈ dnα ∧ (perm_tuple (attrs 1) (attrs 2) u, tp) ∈ A})]" by blast+
    have v1: "{(w, j). routput.Val j w ∈ set o1} = {}" unfolding out1 by simp
    from Cons.hyps[OF wf1 vit s2[unfolded M1]]
    have ih: "{(w, j). routput.Val j w ∈ set o2} = UNION attrs (InV 1 xs) (InV 2 xs) - ooov" .
    show ?thesis unfolding setout v1 Adv using ih by simp
  next
    case (TS i t)
    have vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding TS by auto
    from union_op_r_step_TS[OF Cons.prems(1) s1[unfolded TS]] have
      M1: "M1 = union_op_r dn attrs X" and o1e: "o1 = []" by blast+
    from Cons.hyps[OF Cons.prems(1) vit s2[unfolded M1]]
    have ih: "{(w, j). routput.Val j w ∈ set o2} = UNION attrs (InV 1 xs) (InV 2 xs) - ooov" .
    show ?thesis unfolding setout TS o1e using ih by simp
  qed
qed

section ‹The completion capstone›

lemma union_op_r_steps:
  assumes wf: "wf_unioni_r dnα dnβ ooov α β dn attrs X"
  assumes vi: "rvalid_inputs dn attrs is"
  assumes step: "steps (union_op_r dn attrs X) is = (out, M)"
  shows "rvalid_outputs (SSU dnα dnβ attrs) (length (attrs 1)) out ∧
    (∃dn' X'. M = union_op_r dn' attrs X' ∧
      wf_unioni_r (dnα ∪ InA 1 is) (dnβ ∪ InA 2 is) (ooov ∪ UNION attrs (InV 1 is) (InV 2 is)) α β dn' attrs X') ∧
    {(w, j). routput.Val j w ∈ set out} = UNION attrs (InV 1 is) (InV 2 is) - ooov ∧
    rvalid_claims (claims_of out) (SSU dnα dnβ attrs) (SSU (dnα ∪ InA 1 is) (dnβ ∪ InA 2 is) attrs)"
  using union_op_r_steps_vo[OF wf vi step] union_op_r_steps_state[OF wf vi step]
        union_op_r_steps_vd[OF wf vi step] union_op_r_steps_claims[OF wf vi step]
  by blast

end
