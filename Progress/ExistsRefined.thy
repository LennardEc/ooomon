theory ExistsRefined
  imports BaseRefined
begin

section ‹The existential projection on per-valuation progress›

text ‹‹Exists α› projects the innermost bound variable (de Bruijn 0) out of every child tuple and
  DEDUPLICATES.  Its verdicts are the projected child verdicts.  Settledness is finer than a full
  time-point: a projected pair ‹(u, i)› is decided as soon as EVERY child pre-image of ‹u› at ‹i›
  is decided — ‹{(v,i). proj v = u} ⊆ dnα› — with no reference to the trace time-point or to other
  predicates.  That pre-image-closure is ‹SSE›; the operator emits its exact growth on each child
  claim.›

subsection ‹Pure projection combinatorics (decoupled copy from the frozen Exists theory)›

definition "EXISTS attrs A = map_prod (perm_tuple attrs (filter (λx. x ≠ 0) attrs)) id ` A"

lemma EXISTS_Un: "EXISTS attrs (A ∪ B) = EXISTS attrs A ∪ EXISTS attrs B"
  by (auto simp: EXISTS_def)

lemma EXISTS_mono: "A ⊆ B ⟹ EXISTS attrs A ⊆ EXISTS attrs B"
  by (auto simp: EXISTS_def)

definition shift_fvs :: "nat list \<Rightarrow> nat list" where
  "shift_fvs xs = map (\<lambda>x. x - 1) (filter (\<lambda>x. 0 < x) xs)"

lemma shift_fvs_Nil[simp]: "shift_fvs [] = []"
  by (simp add: shift_fvs_def)
lemma shift_fvs_single[simp]: "shift_fvs [x] = (if 0 < x then [x - 1] else [])"
  by (simp add: shift_fvs_def)
lemma shift_fvs_append[simp]: "shift_fvs (xs @ ys) = shift_fvs xs @ shift_fvs ys"
  by (simp add: shift_fvs_def)
lemma shift_fvs_rev[simp]: "shift_fvs (rev xs) = rev (shift_fvs xs)"
  by (simp add: shift_fvs_def rev_map rev_filter)
lemma shift_fvs_concat: "shift_fvs (concat xss) = concat (map shift_fvs xss)"
  by (simp add: shift_fvs_def filter_concat map_concat o_def) (metis One_nat_def shift_fvs_def)
lemma in_set_shift_fvs_pos: "0 < x \<Longrightarrow> ((x - 1) \<in> set (shift_fvs xs)) = (x \<in> set xs)"
  by (auto simp: shift_fvs_def image_iff) (metis Suc_pred)

lemma shift_fvs_insert: "shift_fvs (List.insert x xs) = (if 0 < x then List.insert (x - 1) (shift_fvs xs) else shift_fvs xs)"
proof (cases "0 < x")
  case True show ?thesis
  proof (cases "x \<in> set xs")
    case True
    with \<open>0 < x\<close> have "(x - 1) \<in> set (shift_fvs xs)" using in_set_shift_fvs_pos by blast
    with \<open>x \<in> set xs\<close> \<open>0 < x\<close> show ?thesis by (simp add: List.insert_def)
  next
    case False
    with \<open>0 < x\<close> have "(x - 1) \<notin> set (shift_fvs xs)" using in_set_shift_fvs_pos by blast
    with \<open>x \<notin> set xs\<close> \<open>0 < x\<close> show ?thesis by (simp add: List.insert_def shift_fvs_def)
  qed
next
  case False then show ?thesis by (auto simp: List.insert_def shift_fvs_def)
qed

lemma shift_fvs_union[simp]:
  "shift_fvs (List.union xs ys) = List.union (shift_fvs xs) (shift_fvs ys)"
proof (induct xs arbitrary: ys)
  case Nil
  show ?case by (simp add: List.union_def)
next
  case (Cons a xs)
  have "shift_fvs (List.union (a # xs) ys) = shift_fvs (List.union xs (List.insert a ys))"
    by (simp add: List.union_def)
  also have "\<dots> = List.union (shift_fvs xs) (shift_fvs (List.insert a ys))"
    by (rule Cons.hyps)
  also have "\<dots> = List.union (shift_fvs xs)
                     (if 0 < a then List.insert (a - 1) (shift_fvs ys) else shift_fvs ys)"
    by (simp add: shift_fvs_insert)
  also have "\<dots> = List.union (shift_fvs (a # xs)) (shift_fvs ys)"
    by (cases "0 < a") (simp_all add: List.union_def shift_fvs_def)
  finally show ?case .
qed

lemma shift_fvs_sane_union[simp]:
  "shift_fvs (sane_union xs ys) = sane_union (shift_fvs xs) (shift_fvs ys)"
  by (simp add: sane_union_def)

lemma shift_fvs_remdups: "shift_fvs (remdups xs) = remdups (shift_fvs xs)"
  unfolding shift_fvs_def
  by (auto simp: remdups_filter[symmetric] map_remdups_inj inj_on_def)
     (smt (verit) Suc_pred inj_on_def map_remdups_inj mem_Collect_eq set_filter)

lemma shift_fvs_sane_remdups[simp]:
  "shift_fvs (sane_remdups xs) = sane_remdups (shift_fvs xs)"
  by (simp add: sane_remdups_def shift_fvs_remdups)

lemma fvi_trm_Suc: "fvi_trm (Suc b) t = shift_fvs (fvi_trm b t)"
  by (induct t) (auto simp: Suc_le_eq)

lemma fvi_tra_Suc: "fvi_tra (Suc b) \<alpha> = shift_fvs (fvi_tra b \<alpha>)"
  by (induct \<alpha> arbitrary: b)
     (auto simp: fvi_trm_Suc shift_fvs_concat o_def cong: map_cong)

lemma fv_tra_Exists_shift:
  "fv_tra (Exists \<alpha>) = map (\<lambda>x. x - 1) (filter (\<lambda>x. 0 < x) (fv_tra \<alpha>))"
  using fvi_tra_Suc[of 0 \<alpha>] by (simp add: fv_tra_def shift_fvs_def)
  
lemma exists_tuple:
  "perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. 0 < x) (fv_tra \<alpha>)) (map (the \<circ> w) (fv_tra \<alpha>))
   = map (the \<circ> (\<lambda>n. w (Suc n))) (fv_tra (Exists \<alpha>))"
proof -
  have "perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. 0 < x) (fv_tra \<alpha>)) (map (the \<circ> w) (fv_tra \<alpha>))
      = map (the \<circ> w) (filter (\<lambda>x. 0 < x) (fv_tra \<alpha>))"
      by (simp add: perm_tuple_def comp_def)
  also have "\<dots> = map (the \<circ> (\<lambda>n. w (Suc n))) (fv_tra (Exists \<alpha>))"
    unfolding fv_tra_Exists_shift map_map
    by (intro map_cong[OF refl]) (auto simp: comp_def)
  finally show ?thesis .
qed

lemma card_FV_tra_Exists: "card (FV_tra (Exists \<alpha>)) = length (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>))"
  using distinct_card[OF distinct_fv_tra, of "Exists \<alpha>"] by (simp add: fv_tra_Exists_shift)

subsection ‹The settled set: pre-image closure in the child's pair space›

text ‹A projected tuple ‹u› at ‹i› is settled once every child valuation of the node's parent
  arity that projects to ‹u› is settled at ‹i›.  Monotone in the child's done-set, so its growth
  on an incoming claim is a valid exact delta.›

definition "SSE attrs dn =
  {(u, i). length u = length (filter (λx. x ≠ 0) attrs) ∧
     (∀v. length v = length attrs ∧ perm_tuple attrs (filter (λx. x ≠ 0) attrs) v = u ⟶ (v, i) ∈ dn)}"

lemma SSE_mono: "dn ⊆ dn' ⟹ SSE attrs dn ⊆ SSE attrs dn'"
  by (auto simp: SSE_def)

lemma SSE_length: "(u, i) ∈ SSE attrs dn ⟹ length u = length (filter (λx. x ≠ 0) attrs)"
  by (simp add: SSE_def)

subsection ‹The operator›

primcorec exists_op_r ::
  "nat list ⇒ ('a list × nat) set ⇒ (tp ⇀ 'a list set) ⇒ 'a runary_operator" where
  "exists_op_r attrs dn X = Op (λy. case y of
     rinput.Val k i v ⇒
       (let u = perm_tuple attrs (filter (λx. x ≠ 0) attrs) v
        in (if u ∈ (case X i of Some s ⇒ s | None ⇒ {}) then [] else [routput.Val i u],
            exists_op_r attrs dn (X(i ↦ (case X i of Some s ⇒ insert u s | None ⇒ {u})))))
   | rinput.Adv k A ⇒ ([routput.Adv (SSE attrs (dn ∪ A) - SSE attrs dn)], exists_op_r attrs (dn ∪ A) X)
   | rinput.TS i t ⇒ ([], exists_op_r attrs dn X))"

subsection ‹The invariant: the dedup buffer holds the projected verdicts so far›

definition "wf_existsi_r α ooovα attrs X ⟷
  attrs = fv_tra α ∧
  {(u, tp). u ∈ case_option {} id (X tp)} = EXISTS attrs ooovα"

subsection ‹The step lemmas›

lemma exists_op_r_step_TS:
  "step (exists_op_r attrs dn X) (rinput.TS i t) = (out, M) ⟹
   M = exists_op_r attrs dn X ∧ out = []"
  unfolding exists_op_r.simps rinput.case by blast

lemma exists_op_r_step_Adv:
  assumes "step (exists_op_r attrs dn X) (rinput.Adv k A) = (out, M)"
  shows "M = exists_op_r attrs (dn ∪ A) X ∧
   out = [routput.Adv (SSE attrs (dn ∪ A) - SSE attrs dn)] ∧
   claims_of out = SSE attrs (dn ∪ A) - SSE attrs dn"
proof -
  have "out = [routput.Adv (SSE attrs (dn ∪ A) - SSE attrs dn)] ∧ M = exists_op_r attrs (dn ∪ A) X"
    using assms unfolding exists_op_r.simps rinput.case by auto
  then show ?thesis by simp
qed

lemma exists_op_r_step_Val:
  assumes wf: "wf_existsi_r α ooovα attrs X"
  assumes step: "step (exists_op_r attrs dn X) (rinput.Val k i v) = (out, M)"
  shows "∃X'. M = exists_op_r attrs dn X' ∧
     wf_existsi_r α (insert (v, i) ooovα) attrs X' ∧
     out = (if (perm_tuple attrs (filter (λx. x ≠ 0) attrs) v, i) ∈ EXISTS attrs ooovα then []
            else [routput.Val i (perm_tuple attrs (filter (λx. x ≠ 0) attrs) v)]) ∧
     claims_of out = {}"
proof -
  define u where "u = perm_tuple attrs (filter (λx. x ≠ 0) attrs) v"
  have bufrel: "⋀w tp. w ∈ case_option {} id (X tp) ⟷ (w, tp) ∈ EXISTS attrs ooovα"
    using wf unfolding wf_existsi_r_def by (auto simp: set_eq_iff)
  have inXi: "(u ∈ (case X i of Some s ⇒ s | None ⇒ {})) ⟷ (u, i) ∈ EXISTS attrs ooovα"
    using bufrel[of u i] by (simp split: option.splits)
  define X' where "X' = X(i ↦ (case X i of Some s ⇒ insert u s | None ⇒ {u}))"
  have step': "(if u ∈ (case X i of Some s ⇒ s | None ⇒ {}) then [] else [routput.Val i u],
                exists_op_r attrs dn X') = (out, M)"
    using step unfolding exists_op_r.simps rinput.case Let_def u_def[symmetric] X'_def[symmetric] by simp
  have out_eq: "out = (if (u, i) ∈ EXISTS attrs ooovα then [] else [routput.Val i u])"
    using step' inXi by (auto split: if_splits)
  have M_eq: "M = exists_op_r attrs dn X'" using step' by simp
  have bufX': "{(w, tp). w ∈ case_option {} id (X' tp)} = insert (u, i) (EXISTS attrs ooovα)"
  proof -
    have "{(w, tp). w ∈ case_option {} id (X' tp)} = insert (u, i) {(w, tp). w ∈ case_option {} id (X tp)}"
      unfolding X'_def by (auto split: option.splits if_splits)
    then show ?thesis using wf unfolding wf_existsi_r_def by simp
  qed
  have wf': "wf_existsi_r α (insert (v, i) ooovα) attrs X'"
    unfolding wf_existsi_r_def
  proof (intro conjI)
    show "attrs = fv_tra α" using wf unfolding wf_existsi_r_def by simp
    show "{(w, tp). w ∈ case_option {} id (X' tp)} = EXISTS attrs (insert (v, i) ooovα)"
      unfolding bufX' u_def by (auto simp: EXISTS_def)
  qed
  have cl: "claims_of out = {}" unfolding out_eq by (auto split: if_splits)
  show ?thesis using M_eq wf' out_eq cl unfolding u_def[symmetric] by (intro exI[of _ X']) simp
qed

subsection ‹The completion capstone›

lemma exists_op_r_steps:
  "wf_existsi_r α ooovα attrs X ⟹ rvalid_outputs dn (length attrs) oα ⟹
   steps (exists_op_r attrs dn X) (map (roi (0::1)) oα) = (out, M) ⟹
   (∃X'. M = exists_op_r attrs (dn ∪ claims_of oα) X' ∧
      wf_existsi_r α (ooovα ∪ {(v, i). routput.Val i v ∈ set oα}) attrs X') ∧
   rvalid_outputs (SSE attrs dn) (length (filter (λx. x ≠ 0) attrs)) out ∧
   {(u, j). routput.Val j u ∈ set out}
      = EXISTS attrs (ooovα ∪ {(v, i). routput.Val i v ∈ set oα}) - EXISTS attrs ooovα ∧
   claims_of out = SSE attrs (dn ∪ claims_of oα) - SSE attrs dn"
proof (induct oα arbitrary: dn X ooovα out M)
  case Nil
  then have e: "out = []" "M = exists_op_r attrs dn X" by simp_all
  show ?case using Nil.prems(1) e by (auto simp: EXISTS_def)
next
  case (Cons z os)
  obtain o1 M1 where s1: "step (exists_op_r attrs dn X) (roi (0::1) z) = (o1, M1)" by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 (map (roi (0::1)) os) = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (exists_op_r attrs dn X) (map (roi (0::1)) (z # os)) = (o1 @ o2, M2)"
    by (simp only: list.map steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" and MM: "M = M2" using Cons.prems(3) decomp by simp_all
  have setout: "{(u, j). routput.Val j u ∈ set out}
      = {(u, j). routput.Val j u ∈ set o1} ∪ {(u, j). routput.Val j u ∈ set o2}"
    unfolding OUT by auto
  show ?case
  proof (cases z)
    case (Val i v)
    define u where "u = perm_tuple attrs (filter (λx. x ≠ 0) attrs) v"
    have hv: "(v, i) ∉ dn" and lv: "length v = length attrs" and vo': "rvalid_outputs dn (length attrs) os"
      using Cons.prems(2) unfolding Val by auto
    have s1v: "step (exists_op_r attrs dn X) (rinput.Val 0 i v) = (o1, M1)"
      using s1 unfolding Val roi.simps .
    from exists_op_r_step_Val[OF Cons.prems(1) s1v] obtain X1 where
      M1eq: "M1 = exists_op_r attrs dn X1" and
      wf1: "wf_existsi_r α (insert (v, i) ooovα) attrs X1" and
      o1eq: "o1 = (if (u, i) ∈ EXISTS attrs ooovα then [] else [routput.Val i u])"
      unfolding u_def by auto
    from Cons.hyps[OF wf1 vo' s2[unfolded M1eq]] obtain X2 where
      IHstate: "M2 = exists_op_r attrs (dn ∪ claims_of os) X2"
        "wf_existsi_r α (insert (v, i) ooovα ∪ {(w, j). routput.Val j w ∈ set os}) attrs X2" and
      IHvo: "rvalid_outputs (SSE attrs dn) (length (filter (λx. x ≠ 0) attrs)) o2" and
      IHvd: "{(w, j). routput.Val j w ∈ set o2}
           = EXISTS attrs (insert (v, i) ooovα ∪ {(w, j). routput.Val j w ∈ set os})
             - EXISTS attrs (insert (v, i) ooovα)" and
      IHcl: "claims_of o2 = SSE attrs (dn ∪ claims_of os) - SSE attrs dn" by blast
    have setarg: "insert (v, i) ooovα ∪ {(w, j). routput.Val j w ∈ set os}
                = ooovα ∪ {(w, j). routput.Val j w ∈ set (z # os)}"
      unfolding Val by auto
    have exins: "EXISTS attrs (insert (v, i) ooovα) = insert (u, i) (EXISTS attrs ooovα)"
      unfolding u_def by (auto simp: EXISTS_def)
    have notin: "(u, i) ∉ SSE attrs dn"
    proof
      assume "(u, i) ∈ SSE attrs dn"
      then have "(v, i) ∈ dn" using lv unfolding SSE_def u_def by blast
      then show False using hv by simp
    qed
    show ?thesis
    proof (intro conjI)
      show "∃X'. M = exists_op_r attrs (dn ∪ claims_of (z # os)) X' ∧
          wf_existsi_r α (ooovα ∪ {(w, j). routput.Val j w ∈ set (z # os)}) attrs X'"
        using IHstate MM setarg unfolding Val by (auto simp: claims_of_append)
      have vo_o1: "rvalid_outputs (SSE attrs dn) (length (filter (λx. x ≠ 0) attrs)) o1"
        unfolding o1eq u_def using notin[unfolded u_def] by (auto simp: length_perm_tuple)
      have rd: "rout_D (SSE attrs dn) o1 = SSE attrs dn" unfolding o1eq by (simp split: if_splits)
      show "rvalid_outputs (SSE attrs dn) (length (filter (λx. x ≠ 0) attrs)) out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      have o1set: "{(w, j). routput.Val j w ∈ set o1}
                 = (if (u, i) ∈ EXISTS attrs ooovα then {} else {(u, i)})"
        unfolding o1eq by (auto split: if_splits)
      have uinC: "(u, i) ∈ EXISTS attrs (ooovα ∪ {(w, j). routput.Val j w ∈ set (z # os)})"
        using exins EXISTS_mono[of "insert (v, i) ooovα" "ooovα ∪ {(w, j). routput.Val j w ∈ set (z # os)}" attrs]
        unfolding Val by auto
      show "{(u, j). routput.Val j u ∈ set out}
          = EXISTS attrs (ooovα ∪ {(w, j). routput.Val j w ∈ set (z # os)}) - EXISTS attrs ooovα"
        unfolding setout o1set IHvd setarg exins using uinC by auto
      show "claims_of out = SSE attrs (dn ∪ claims_of (z # os)) - SSE attrs dn"
        unfolding OUT o1eq Val using IHcl by (auto simp: claims_of_append split: if_splits)
    qed
  next
    case (Adv A)
    have hA: "A ∩ dn = {}" and vo': "rvalid_outputs (dn ∪ A) (length attrs) os"
      using Cons.prems(2) unfolding Adv by auto
    have s1a: "step (exists_op_r attrs dn X) (rinput.Adv 0 A) = (o1, M1)"
      using s1 unfolding Adv roi.simps .
    from exists_op_r_step_Adv[OF s1a] have
      M1eq: "M1 = exists_op_r attrs (dn ∪ A) X" and
      o1eq: "o1 = [routput.Adv (SSE attrs (dn ∪ A) - SSE attrs dn)]" and
      o1cl: "claims_of o1 = SSE attrs (dn ∪ A) - SSE attrs dn" by blast+
    from Cons.hyps[OF Cons.prems(1) vo' s2[unfolded M1eq]] obtain X2 where
      IHstate: "M2 = exists_op_r attrs ((dn ∪ A) ∪ claims_of os) X2"
        "wf_existsi_r α (ooovα ∪ {(w, j). routput.Val j w ∈ set os}) attrs X2" and
      IHvo: "rvalid_outputs (SSE attrs (dn ∪ A)) (length (filter (λx. x ≠ 0) attrs)) o2" and
      IHvd: "{(w, j). routput.Val j w ∈ set o2}
           = EXISTS attrs (ooovα ∪ {(w, j). routput.Val j w ∈ set os}) - EXISTS attrs ooovα" and
      IHcl: "claims_of o2 = SSE attrs ((dn ∪ A) ∪ claims_of os) - SSE attrs (dn ∪ A)" by blast
    have setarg: "ooovα ∪ {(w, j). routput.Val j w ∈ set os}
                = ooovα ∪ {(w, j). routput.Val j w ∈ set (z # os)}"
      unfolding Adv by auto
    have dncl: "dn ∪ claims_of (z # os) = (dn ∪ A) ∪ claims_of os"
      unfolding Adv by (auto simp: claims_of_append)
    have m0: "SSE attrs dn ⊆ SSE attrs (dn ∪ A)" by (rule SSE_mono) auto
    have m1: "SSE attrs (dn ∪ A) ⊆ SSE attrs ((dn ∪ A) ∪ claims_of os)" by (rule SSE_mono) auto
    show ?thesis
    proof (intro conjI)
      show "∃X'. M = exists_op_r attrs (dn ∪ claims_of (z # os)) X' ∧
          wf_existsi_r α (ooovα ∪ {(w, j). routput.Val j w ∈ set (z # os)}) attrs X'"
        using IHstate MM setarg dncl by auto
      have Ddisj: "(SSE attrs (dn ∪ A) - SSE attrs dn) ∩ SSE attrs dn = {}" by auto
      have vo_o1: "rvalid_outputs (SSE attrs dn) (length (filter (λx. x ≠ 0) attrs)) o1"
        unfolding o1eq using Ddisj by simp
      have rd: "rout_D (SSE attrs dn) o1 = SSE attrs (dn ∪ A)"
        unfolding o1eq using m0 by auto
      show "rvalid_outputs (SSE attrs dn) (length (filter (λx. x ≠ 0) attrs)) out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      show "{(u, j). routput.Val j u ∈ set out}
          = EXISTS attrs (ooovα ∪ {(w, j). routput.Val j w ∈ set (z # os)}) - EXISTS attrs ooovα"
        unfolding setout o1eq IHvd setarg by simp
      show "claims_of out = SSE attrs (dn ∪ claims_of (z # os)) - SSE attrs dn"
        unfolding OUT dncl claims_of_append o1cl IHcl using m0 m1 by blast
    qed
  qed
qed

lemma exists_op_r_rii:
  "steps (exists_op_r attrs dn X) (rii y @ ys) = steps (exists_op_r attrs dn X) ys"
proof (cases y)
  case (TS i t)
  have "step (exists_op_r attrs dn X) (rinput.TS i t) = ([], exists_op_r attrs dn X)"
    unfolding exists_op_r.simps rinput.case by simp
  then show ?thesis unfolding TS by (simp add: steps_Cons)
qed simp_all

end
