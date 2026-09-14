theory UnionRefined
  imports BaseRefined
begin

section \<open>The union operator on per-valuation progress\<close>

text \<open>The positive disjunction \<open>\<alpha> \<or> \<beta>\<close> at pair granularity.  A tuple \<open>u\<close> (in \<open>\<alpha>\<close>'s attribute
  order) is a verdict as soon as it appears on either side; a per-time-point dedup buffer \<open>X\<close>
  suppresses the second appearance, so no re-arrival subtraction is needed.  \<open>u\<close> is SETTLED only
  when both sides have settled it: \<open>(u, tp) \<in> dn 1 \<and> (perm u, tp) \<in> dn 2\<close>, where \<open>perm\<close> reorders
  an \<open>\<alpha>\<close>-tuple into \<open>\<beta>\<close>'s attribute order.  A claim carries the pairs newly settled by the
  incoming \<open>Adv\<close>.\<close>

definition "UNION attrs A B = A \<union> map_prod (perm_tuple (attrs 2) (attrs 1)) id ` B"

definition "SSU dn\<alpha> dn\<beta> attrs = {(u, tp). (u, tp) \<in> dn\<alpha> \<and> (perm_tuple (attrs 1) (attrs 2) u, tp) \<in> dn\<beta>}"

primcorec union_op_r ::
  "(2 \<Rightarrow> ('a list \<times> nat) set) \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> (tp \<rightharpoonup> 'a list set) \<Rightarrow> 'a rbinary_operator" where
  "union_op_r dn attrs X = Op (\<lambda>x. case x of
     rinput.Val k i v \<Rightarrow>
      (let v' = (if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v) in
       (if v' \<in> (case X i of Some S \<Rightarrow> S | None \<Rightarrow> {}) then [] else [routput.Val i v'],
        union_op_r dn attrs (X(i \<mapsto> (case X i of Some S \<Rightarrow> insert v' S | None \<Rightarrow> {v'})))))
   | rinput.Adv k A \<Rightarrow>
       ([routput.Adv (if k = 1 then {(u, tp). (u, tp) \<in> A \<and> (perm_tuple (attrs 1) (attrs 2) u, tp) \<in> dn 2}
                       else {(u, tp). (u, tp) \<in> dn 1 \<and> (perm_tuple (attrs 1) (attrs 2) u, tp) \<in> A})],
        union_op_r (dn(k := dn k \<union> A)) attrs X)
   | rinput.TS i t \<Rightarrow> ([], union_op_r dn attrs X))"

section \<open>The invariant\<close>

text \<open>The buffer holds exactly the union verdicts already emitted, which is the whole announced
  verdict set \<open>ooov\<close> (dedup keeps it a set).\<close>

definition "wf_unioni_r dn\<alpha> dn\<beta> ooov \<alpha> \<beta> dn attrs X \<longleftrightarrow>
  dn (1 :: 2) = dn\<alpha> \<and>
  dn (2 :: 2) = dn\<beta> \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  FV_tra \<alpha> = FV_tra \<beta> \<and>
  length (attrs 1) = length (attrs 2) \<and>
  distinct (attrs 1) \<and> distinct (attrs 2) \<and>
  (\<forall>(v,_) \<in> ooov. length v = length (attrs 1)) \<and>
  {(v, tp). v \<in> case_option {} id (X tp)} = ooov"

lemma wf_unioni_r_cong_ooov:
  assumes "wf_unioni_r dn\<alpha> dn\<beta> ooov \<alpha> \<beta> dn attrs X"
  assumes "ooov' = ooov"
  shows "wf_unioni_r dn\<alpha> dn\<beta> ooov' \<alpha> \<beta> dn attrs X"
  unfolding assms(2) by (rule assms(1))

section \<open>The timestamp step\<close>

lemma union_op_r_step_TS:
  "wf_unioni_r dn\<alpha> dn\<beta> ooov \<alpha> \<beta> dn attrs X \<Longrightarrow>
   step (union_op_r dn attrs X) (rinput.TS i ts) = (out, M) \<Longrightarrow>
   M = union_op_r dn attrs X \<and> wf_unioni_r dn\<alpha> dn\<beta> ooov \<alpha> \<beta> dn attrs X \<and> out = []"
  unfolding union_op_r.simps rinput.case by blast

section \<open>Announced set and verdict set\<close>

lemma SSU_alt: "SSU dn\<alpha> dn\<beta> attrs = {(u, tp) \<in> dn\<alpha>. (perm_tuple (attrs 1) (attrs 2) u, tp) \<in> dn\<beta>}"
  unfolding SSU_def by auto

section \<open>The verdict step\<close>

lemma union_op_r_step_Val:
  assumes wf: "wf_unioni_r dn\<alpha> dn\<beta> ooov \<alpha> \<beta> dn attrs X"
  assumes len_v: "length v = length (attrs k)"
  assumes step: "step (union_op_r dn attrs X) (rinput.Val k i v) = (out, M)"
  shows "\<exists>X'. M = union_op_r dn attrs X' \<and>
     wf_unioni_r dn\<alpha> dn\<beta> (insert ((if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v), i) ooov) \<alpha> \<beta> dn attrs X' \<and>
     out = (if ((if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v), i) \<in> ooov then []
            else [routput.Val i (if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v)]) \<and>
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
  have bufrel: "\<And>u tp. u \<in> case_option {} id (X tp) \<longleftrightarrow> (u, tp) \<in> ooov"
    using wf unfolding wf_unioni_r_def by (auto simp: set_eq_iff)
  have inXi: "(v' \<in> (case X i of Some S \<Rightarrow> S | None \<Rightarrow> {})) \<longleftrightarrow> (v', i) \<in> ooov"
    using bufrel[of v' i] by (simp split: option.splits)
  define X' where "X' = X(i \<mapsto> (case X i of Some S \<Rightarrow> insert v' S | None \<Rightarrow> {v'}))"
  have step': "(if v' \<in> (case X i of Some S \<Rightarrow> S | None \<Rightarrow> {}) then [] else [routput.Val i v'],
                union_op_r dn attrs X') = (out, M)"
    using step unfolding union_op_r.simps rinput.case Let_def v'_def[symmetric] X'_def[symmetric] by simp
  have out_eq: "out = (if (v', i) \<in> ooov then [] else [routput.Val i v'])"
    using step' inXi by (auto split: if_splits)
  have M_eq: "M = union_op_r dn attrs X'" using step' by simp
  have bufX': "{(u, tp). u \<in> case_option {} id (X' tp)} = insert (v', i) ooov"
  proof -
    have "{(u, tp). u \<in> case_option {} id (X' tp)} = insert (v', i) {(u, tp). u \<in> case_option {} id (X tp)}"
      unfolding X'_def by (auto split: option.splits if_splits)
    then show ?thesis using wf unfolding wf_unioni_r_def by simp
  qed
  have oolen: "\<And>u tp. (u, tp) \<in> ooov \<Longrightarrow> length u = length (attrs 1)"
    using wf unfolding wf_unioni_r_def by (elim conjE) blast
  have wf': "wf_unioni_r dn\<alpha> dn\<beta> (insert (v', i) ooov) \<alpha> \<beta> dn attrs X'"
    unfolding wf_unioni_r_def
  proof (intro conjI)
    show "dn (1::2) = dn\<alpha>" "dn (2::2) = dn\<beta>" "attrs (1::2) = fv_tra \<alpha>" "attrs (2::2) = fv_tra \<beta>"
      "FV_tra \<alpha> = FV_tra \<beta>" "length (attrs 1) = length (attrs 2)" "distinct (attrs 1)" "distinct (attrs 2)"
      using wf unfolding wf_unioni_r_def by auto
    show "\<forall>(u,_) \<in> insert (v', i) ooov. length u = length (attrs 1)"
      using oolen lenv' by auto
    show "{(u, tp). u \<in> case_option {} id (X' tp)} = insert (v', i) ooov" by (rule bufX')
  qed
  show ?thesis
    using M_eq wf' out_eq unfolding v'_def[symmetric] by (intro exI[of _ X']) simp
qed

section \<open>The completion step\<close>

lemma union_op_r_step_Adv:
  assumes wf: "wf_unioni_r dn\<alpha> dn\<beta> ooov \<alpha> \<beta> dn attrs X"
  assumes fresh: "A \<inter> dn k = {}"
  assumes step: "step (union_op_r dn attrs X) (rinput.Adv k A) = (out, M)"
  shows "M = union_op_r (dn(k := dn k \<union> A)) attrs X \<and>
     wf_unioni_r (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) ooov \<alpha> \<beta>
       (dn(k := dn k \<union> A)) attrs X \<and>
     out = [routput.Adv (if k = 1 then {(u, tp). (u, tp) \<in> A \<and> (perm_tuple (attrs 1) (attrs 2) u, tp) \<in> dn\<beta>}
                          else {(u, tp). (u, tp) \<in> dn\<alpha> \<and> (perm_tuple (attrs 1) (attrs 2) u, tp) \<in> A})] \<and>
     claims_of out = (if k = 1 then {(u, tp). (u, tp) \<in> A \<and> (perm_tuple (attrs 1) (attrs 2) u, tp) \<in> dn\<beta>}
                       else {(u, tp). (u, tp) \<in> dn\<alpha> \<and> (perm_tuple (attrs 1) (attrs 2) u, tp) \<in> A})"
proof -
  have dn1: "dn 1 = dn\<alpha>" and dn2: "dn 2 = dn\<beta>" using wf unfolding wf_unioni_r_def by simp_all
  have step': "([routput.Adv (if k = 1 then {(u, tp). (u, tp) \<in> A \<and> (perm_tuple (attrs 1) (attrs 2) u, tp) \<in> dn 2}
                               else {(u, tp). (u, tp) \<in> dn 1 \<and> (perm_tuple (attrs 1) (attrs 2) u, tp) \<in> A})],
                union_op_r (dn(k := dn k \<union> A)) attrs X) = (out, M)"
    using step unfolding union_op_r.simps rinput.case by simp
  have out_eq: "out = [routput.Adv (if k = 1 then {(u, tp). (u, tp) \<in> A \<and> (perm_tuple (attrs 1) (attrs 2) u, tp) \<in> dn\<beta>}
                                     else {(u, tp). (u, tp) \<in> dn\<alpha> \<and> (perm_tuple (attrs 1) (attrs 2) u, tp) \<in> A})]"
    using step' unfolding dn1 dn2 by simp
  have M_eq: "M = union_op_r (dn(k := dn k \<union> A)) attrs X" using step' by simp
  have wf': "wf_unioni_r (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) ooov \<alpha> \<beta>
       (dn(k := dn k \<union> A)) attrs X"
    unfolding wf_unioni_r_def
  proof (intro conjI)
    show "(dn(k := dn k \<union> A)) (1::2) = (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>)"
      using dn1 by (cases "k = 1") (auto dest: not1_2_eq_2)
    show "(dn(k := dn k \<union> A)) (2::2) = (if k = 2 then dn\<beta> \<union> A else dn\<beta>)"
      using dn2 by (cases "k = 2") (auto dest: not1_2_eq_2)
    show "attrs (1::2) = fv_tra \<alpha>" "attrs (2::2) = fv_tra \<beta>" "FV_tra \<alpha> = FV_tra \<beta>"
      "length (attrs 1) = length (attrs 2)" "distinct (attrs 1)" "distinct (attrs 2)"
      "{(u, tp). u \<in> case_option {} id (X tp)} = ooov"
      using wf unfolding wf_unioni_r_def by auto
    show "\<forall>(u,_) \<in> ooov. length u = length (attrs 1)"
      using wf unfolding wf_unioni_r_def by (elim conjE) blast
  qed
  show ?thesis using M_eq wf' out_eq by (simp add: claims_of_append)
qed

section \<open>Batch accumulators\<close>

lemma UNION_insert_left[simp]: "UNION attrs (insert x A) B = insert x (UNION attrs A B)"
  by (auto simp: UNION_def)

lemma UNION_insert_right:
  "UNION attrs A (insert x B) = insert (map_prod (perm_tuple (attrs 2) (attrs 1)) id x) (UNION attrs A B)"
  by (auto simp: UNION_def)

text \<open>Named \<open>_both\<close> because the OOOMon session's \<open>UNION_empty\<close> is a DIFFERENT
  and stronger pair of equations over the same constant; see \<open>CROSS_SESSION_MANIFEST.md\<close>.
  The two sessions run deliberately different accumulator kits, insert-shaped here and
  union-shaped there, so the names must not collide if a shared base is ever extracted.\<close>

lemma UNION_empty_both[simp]: "UNION attrs {} {} = {}"
  by (simp add: UNION_def)

section \<open>The completion capstone: state evolution\<close>

lemma union_op_r_steps_state:
  "wf_unioni_r dn\<alpha> dn\<beta> ooov \<alpha> \<beta> dn attrs X \<Longrightarrow> rvalid_inputs dn attrs is \<Longrightarrow>
   steps (union_op_r dn attrs X) is = (out, M) \<Longrightarrow>
   \<exists>dn' X'. M = union_op_r dn' attrs X' \<and>
     wf_unioni_r (dn\<alpha> \<union> InA 1 is) (dn\<beta> \<union> InA 2 is)
       (ooov \<union> UNION attrs (InV 1 is) (InV 2 is)) \<alpha> \<beta> dn' attrs X'"
proof (induct "is" arbitrary: dn\<alpha> dn\<beta> ooov dn X out M)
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
      wf1: "wf_unioni_r dn\<alpha> dn\<beta> (insert ((if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v), i) ooov) \<alpha> \<beta> dn attrs X1"
      by auto
    from Cons.hyps[OF wf1 vit s2[unfolded M1]] obtain dn' X' where
      IH: "M2 = union_op_r dn' attrs X'"
      "wf_unioni_r (dn\<alpha> \<union> InA 1 xs) (dn\<beta> \<union> InA 2 xs)
         (insert ((if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v), i) ooov \<union> UNION attrs (InV 1 xs) (InV 2 xs))
         \<alpha> \<beta> dn' attrs X'" by auto
    have sets: "insert ((if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v), i) ooov \<union> UNION attrs (InV 1 xs) (InV 2 xs)
              = ooov \<union> UNION attrs (InV 1 (x # xs)) (InV 2 (x # xs))"
      "dn\<alpha> \<union> InA 1 xs = dn\<alpha> \<union> InA 1 (x # xs)" "dn\<beta> \<union> InA 2 xs = dn\<beta> \<union> InA 2 (x # xs)"
      unfolding Val by (auto simp: InV_Cons_Val UNION_insert_right map_prod_def dest: not1_2_eq_2)
    show ?thesis using IH unfolding MM sets by (intro exI[of _ dn'] exI[of _ X']) simp
  next
    case (Adv k A)
    have fresh: "A \<inter> dn k = {}" and vit: "rvalid_inputs (dn(k := dn k \<union> A)) attrs xs"
      using Cons.prems(2) unfolding Adv by auto
    from union_op_r_step_Adv[OF Cons.prems(1) fresh s1[unfolded Adv]] have
      M1: "M1 = union_op_r (dn(k := dn k \<union> A)) attrs X" and
      wf1: "wf_unioni_r (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) ooov \<alpha> \<beta>
              (dn(k := dn k \<union> A)) attrs X" by blast+
    from Cons.hyps[OF wf1 vit s2[unfolded M1]] obtain dn' X' where
      IH: "M2 = union_op_r dn' attrs X'"
      "wf_unioni_r ((if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) \<union> InA 1 xs) ((if k = 2 then dn\<beta> \<union> A else dn\<beta>) \<union> InA 2 xs)
         (ooov \<union> UNION attrs (InV 1 xs) (InV 2 xs)) \<alpha> \<beta> dn' attrs X'" by auto
    have sets: "(if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) \<union> InA 1 xs = dn\<alpha> \<union> InA 1 (x # xs)"
      "(if k = 2 then dn\<beta> \<union> A else dn\<beta>) \<union> InA 2 xs = dn\<beta> \<union> InA 2 (x # xs)"
      "ooov \<union> UNION attrs (InV 1 xs) (InV 2 xs) = ooov \<union> UNION attrs (InV 1 (x # xs)) (InV 2 (x # xs))"
      unfolding Adv by (auto simp: InA_Cons_Adv)
    show ?thesis using IH unfolding MM sets by (intro exI[of _ dn'] exI[of _ X']) simp
  next
    case (TS i t)
    have vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding TS by auto
    from union_op_r_step_TS[OF Cons.prems(1) s1[unfolded TS]] have
      M1: "M1 = union_op_r dn attrs X" and
      wf1: "wf_unioni_r dn\<alpha> dn\<beta> ooov \<alpha> \<beta> dn attrs X" by blast+
    from Cons.hyps[OF wf1 vit s2[unfolded M1]] obtain dn' X' where
      IH: "M2 = union_op_r dn' attrs X'"
      "wf_unioni_r (dn\<alpha> \<union> InA 1 xs) (dn\<beta> \<union> InA 2 xs) (ooov \<union> UNION attrs (InV 1 xs) (InV 2 xs)) \<alpha> \<beta> dn' attrs X'"
      by auto
    show ?thesis using IH unfolding MM TS by (intro exI[of _ dn'] exI[of _ X']) simp
  qed
qed

section \<open>The completion capstone: claim delta\<close>

lemma union_op_r_steps_claims:
  "wf_unioni_r dn\<alpha> dn\<beta> ooov \<alpha> \<beta> dn attrs X \<Longrightarrow> rvalid_inputs dn attrs is \<Longrightarrow>
   steps (union_op_r dn attrs X) is = (out, M) \<Longrightarrow>
   rvalid_claims (claims_of out) (SSU dn\<alpha> dn\<beta> attrs) (SSU (dn\<alpha> \<union> InA 1 is) (dn\<beta> \<union> InA 2 is) attrs)"
proof (induct "is" arbitrary: dn\<alpha> dn\<beta> ooov dn X out M)
  case Nil then have "out = []" by simp
  then show ?case by (simp add: rvalid_claims_empty)
next
  case (Cons x xs)
  obtain o1 M1 where s1: "step (union_op_r dn attrs X) x = (o1, M1)" by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 xs = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (union_op_r dn attrs X) (x # xs) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" using Cons.prems(3) decomp by simp
  have dn1: "dn 1 = dn\<alpha>" and dn2: "dn 2 = dn\<beta>" using Cons.prems(1) unfolding wf_unioni_r_def by simp_all
  show ?case
  proof (cases x)
    case (Val k i v)
    have len_v: "length v = length (attrs k)" and vit: "rvalid_inputs dn attrs xs"
      using Cons.prems(2) unfolding Val by auto
    from union_op_r_step_Val[OF Cons.prems(1) len_v s1[unfolded Val]] obtain X1 where
      M1: "M1 = union_op_r dn attrs X1" and
      wf1: "wf_unioni_r dn\<alpha> dn\<beta> (insert ((if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v), i) ooov) \<alpha> \<beta> dn attrs X1" and
      cl1: "claims_of o1 = {}" by auto
    from Cons.hyps[OF wf1 vit s2[unfolded M1]]
    have IH: "rvalid_claims (claims_of o2) (SSU dn\<alpha> dn\<beta> attrs) (SSU (dn\<alpha> \<union> InA 1 xs) (dn\<beta> \<union> InA 2 xs) attrs)" .
    have step_claim: "rvalid_claims (claims_of (o1 @ o2)) (SSU dn\<alpha> dn\<beta> attrs) (SSU (dn\<alpha> \<union> InA 1 xs) (dn\<beta> \<union> InA 2 xs) attrs)"
      unfolding claims_of_append cl1 using IH by simp
    show ?thesis unfolding OUT Val using step_claim by simp
  next
    case (Adv k A)
    have fresh: "A \<inter> dn k = {}" and vit: "rvalid_inputs (dn(k := dn k \<union> A)) attrs xs"
      using Cons.prems(2) unfolding Adv by auto
    from union_op_r_step_Adv[OF Cons.prems(1) fresh s1[unfolded Adv]] have
      M1: "M1 = union_op_r (dn(k := dn k \<union> A)) attrs X" and
      wf1: "wf_unioni_r (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) ooov \<alpha> \<beta> (dn(k := dn k \<union> A)) attrs X" and
      cl1: "claims_of o1 = (if k = 1 then {(u, tp). (u, tp) \<in> A \<and> (perm_tuple (attrs 1) (attrs 2) u, tp) \<in> dn\<beta>}
                            else {(u, tp). (u, tp) \<in> dn\<alpha> \<and> (perm_tuple (attrs 1) (attrs 2) u, tp) \<in> A})" by blast+
    have psc: "rvalid_claims (claims_of o1) (SSU dn\<alpha> dn\<beta> attrs)
                 (SSU (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) attrs)"
    proof (cases "k = 1")
      case True
      then have "A \<inter> dn\<alpha> = {}" using fresh dn1 by simp
      then show ?thesis using True cl1 unfolding rvalid_claims_def SSU_def by auto
    next
      case False
      then have k2: "k = 2" using not1_2_eq_2 by blast
      then have "A \<inter> dn\<beta> = {}" using fresh dn2 by simp
      then show ?thesis using False k2 cl1 unfolding rvalid_claims_def SSU_def by auto
    qed
    from Cons.hyps[OF wf1 vit s2[unfolded M1]]
    have IH: "rvalid_claims (claims_of o2)
                (SSU (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) attrs)
                (SSU ((if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) \<union> InA 1 xs) ((if k = 2 then dn\<beta> \<union> A else dn\<beta>) \<union> InA 2 xs) attrs)" .
    have trans: "rvalid_claims (claims_of o1 \<union> claims_of o2) (SSU dn\<alpha> dn\<beta> attrs)
                (SSU ((if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) \<union> InA 1 xs) ((if k = 2 then dn\<beta> \<union> A else dn\<beta>) \<union> InA 2 xs) attrs)"
      by (rule rvalid_claims_trans[OF psc IH])
    have sets: "(if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) \<union> InA 1 xs = dn\<alpha> \<union> InA 1 (x # xs)"
      "(if k = 2 then dn\<beta> \<union> A else dn\<beta>) \<union> InA 2 xs = dn\<beta> \<union> InA 2 (x # xs)"
      unfolding Adv by (auto simp: InA_Cons_Adv)
    show ?thesis unfolding OUT claims_of_append sets[symmetric] by (rule trans)
  next
    case (TS i t)
    have vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding TS by auto
    from union_op_r_step_TS[OF Cons.prems(1) s1[unfolded TS]] have
      M1: "M1 = union_op_r dn attrs X" and o1e: "o1 = []" by blast+
    from Cons.hyps[OF Cons.prems(1) vit s2[unfolded M1]]
    have IH: "rvalid_claims (claims_of o2) (SSU dn\<alpha> dn\<beta> attrs) (SSU (dn\<alpha> \<union> InA 1 xs) (dn\<beta> \<union> InA 2 xs) attrs)" .
    show ?thesis unfolding OUT TS o1e using IH by (simp add: claims_of_append)
  qed
qed

section \<open>The completion capstone: output validity\<close>

lemma union_op_r_steps_vo:
  "wf_unioni_r dn\<alpha> dn\<beta> ooov \<alpha> \<beta> dn attrs X \<Longrightarrow> rvalid_inputs dn attrs is \<Longrightarrow>
   steps (union_op_r dn attrs X) is = (out, M) \<Longrightarrow>
   rvalid_outputs (SSU dn\<alpha> dn\<beta> attrs) (length (attrs 1)) out"
proof (induct "is" arbitrary: dn\<alpha> dn\<beta> ooov dn X out M)
  case Nil then have "out = []" by simp
  then show ?case by simp
next
  case (Cons x xs)
  obtain o1 M1 where s1: "step (union_op_r dn attrs X) x = (o1, M1)" by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 xs = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (union_op_r dn attrs X) (x # xs) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" using Cons.prems(3) decomp by simp
  have dn1: "dn 1 = dn\<alpha>" and dn2: "dn 2 = dn\<beta>" and adistinct2: "distinct (attrs 2)"
    and alen: "length (attrs 1) = length (attrs 2)" and afv: "FV_tra \<alpha> = FV_tra \<beta>"
    and aa1: "attrs 1 = fv_tra \<alpha>" and aa2: "attrs 2 = fv_tra \<beta>"
    using Cons.prems(1) unfolding wf_unioni_r_def by simp_all
  have setattrs: "set (attrs 2) \<subseteq> set (attrs 1)" using afv aa1 aa2 by auto
  show ?case
  proof (cases x)
    case (Val k i v)
    have len_v: "length v = length (attrs k)" and notin: "(v, i) \<notin> dn k" and vit: "rvalid_inputs dn attrs xs"
      using Cons.prems(2) unfolding Val by auto
    define v' where "v' = (if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v)"
    have lenv': "length v' = length (attrs 1)"
      using len_v alen unfolding v'_def by (cases "k = 1") (auto dest: not1_2_eq_2)
    have ssu_fresh: "(v', i) \<notin> SSU dn\<alpha> dn\<beta> attrs"
    proof (cases "k = 1")
      case True
      then have "(v', i) \<notin> dn\<alpha>" using notin dn1 unfolding v'_def by simp
      then show ?thesis unfolding SSU_def by auto
    next
      case False
      then have k2: "k = 2" using not1_2_eq_2 by blast
      have "perm_tuple (attrs 1) (attrs 2) v' = v"
        unfolding v'_def using k2 adistinct2 setattrs len_v by (simp add: perm_tuple_cancel)
      then have "(perm_tuple (attrs 1) (attrs 2) v', i) \<notin> dn\<beta>" using notin dn2 k2 by simp
      then show ?thesis unfolding SSU_def by auto
    qed
    from union_op_r_step_Val[OF Cons.prems(1) len_v s1[unfolded Val], folded v'_def] obtain X1 where
      M1: "M1 = union_op_r dn attrs X1" and
      wf1: "wf_unioni_r dn\<alpha> dn\<beta> (insert (v', i) ooov) \<alpha> \<beta> dn attrs X1" and
      out1: "o1 = (if (v', i) \<in> ooov then [] else [routput.Val i v'])" and
      cl1: "claims_of o1 = {}" by auto
    have vo1: "rvalid_outputs (SSU dn\<alpha> dn\<beta> attrs) (length (attrs 1)) o1"
      using out1 ssu_fresh lenv' by (auto split: if_splits)
    from Cons.hyps[OF wf1 vit s2[unfolded M1]]
    have vo2: "rvalid_outputs (SSU dn\<alpha> dn\<beta> attrs) (length (attrs 1)) o2" .
    show ?thesis unfolding OUT rvalid_outputs_append_iff using vo1 vo2 cl1 by (simp add: rout_D_conv)
  next
    case (Adv k A)
    have fresh: "A \<inter> dn k = {}" and vit: "rvalid_inputs (dn(k := dn k \<union> A)) attrs xs"
      using Cons.prems(2) unfolding Adv by auto
    from union_op_r_step_Adv[OF Cons.prems(1) fresh s1[unfolded Adv]] have
      M1: "M1 = union_op_r (dn(k := dn k \<union> A)) attrs X" and
      wf1: "wf_unioni_r (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) ooov \<alpha> \<beta> (dn(k := dn k \<union> A)) attrs X" and
      cl1: "claims_of o1 = (if k = 1 then {(u, tp). (u, tp) \<in> A \<and> (perm_tuple (attrs 1) (attrs 2) u, tp) \<in> dn\<beta>}
                            else {(u, tp). (u, tp) \<in> dn\<alpha> \<and> (perm_tuple (attrs 1) (attrs 2) u, tp) \<in> A})" and
      out1: "o1 = [routput.Adv (if k = 1 then {(u, tp). (u, tp) \<in> A \<and> (perm_tuple (attrs 1) (attrs 2) u, tp) \<in> dn\<beta>}
                                 else {(u, tp). (u, tp) \<in> dn\<alpha> \<and> (perm_tuple (attrs 1) (attrs 2) u, tp) \<in> A})]" by blast+
    have advfresh: "claims_of o1 \<inter> SSU dn\<alpha> dn\<beta> attrs = {}"
      using fresh dn1 dn2 unfolding cl1 SSU_def by (cases "k = 1") (auto dest: not1_2_eq_2)
    have vo1: "rvalid_outputs (SSU dn\<alpha> dn\<beta> attrs) (length (attrs 1)) o1"
      using out1 advfresh unfolding cl1 by (simp split: if_splits)
    have psc: "rvalid_claims (claims_of o1) (SSU dn\<alpha> dn\<beta> attrs)
                 (SSU (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) attrs)"
    proof (cases "k = 1")
      case True
      then have "A \<inter> dn\<alpha> = {}" using fresh dn1 by simp
      then show ?thesis using True cl1 unfolding rvalid_claims_def SSU_def by auto
    next
      case False
      then have k2: "k = 2" using not1_2_eq_2 by blast
      then have "A \<inter> dn\<beta> = {}" using fresh dn2 by simp
      then show ?thesis using False k2 cl1 unfolding rvalid_claims_def SSU_def by auto
    qed
    from Cons.hyps[OF wf1 vit s2[unfolded M1]]
    have vo2: "rvalid_outputs (SSU (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) attrs) (length (attrs 1)) o2" .
    show ?thesis unfolding OUT rvalid_outputs_append_iff rout_D_rvalid_claims[OF psc] using vo1 vo2 by blast
  next
    case (TS i t)
    have vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding TS by auto
    from union_op_r_step_TS[OF Cons.prems(1) s1[unfolded TS]] have
      M1: "M1 = union_op_r dn attrs X" and o1e: "o1 = []" by blast+
    from Cons.hyps[OF Cons.prems(1) vit s2[unfolded M1]]
    have vo2: "rvalid_outputs (SSU dn\<alpha> dn\<beta> attrs) (length (attrs 1)) o2" .
    show ?thesis unfolding OUT TS o1e using vo2 by simp
  qed
qed

section \<open>The completion capstone: verdict delta\<close>

lemma union_op_r_steps_vd:
  "wf_unioni_r dn\<alpha> dn\<beta> ooov \<alpha> \<beta> dn attrs X \<Longrightarrow> rvalid_inputs dn attrs is \<Longrightarrow>
   steps (union_op_r dn attrs X) is = (out, M) \<Longrightarrow>
   {(w, j). routput.Val j w \<in> set out} = UNION attrs (InV 1 is) (InV 2 is) - ooov"
proof (induct "is" arbitrary: dn\<alpha> dn\<beta> ooov dn X out M)
  case Nil then have "out = []" by simp
  then show ?case by (simp add: UNION_def)
next
  case (Cons x xs)
  obtain o1 M1 where s1: "step (union_op_r dn attrs X) x = (o1, M1)" by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 xs = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (union_op_r dn attrs X) (x # xs) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" using Cons.prems(3) decomp by simp
  have setout: "{(w, j). routput.Val j w \<in> set out}
      = {(w, j). routput.Val j w \<in> set o1} \<union> {(w, j). routput.Val j w \<in> set o2}"
    unfolding OUT by auto
  show ?case
  proof (cases x)
    case (Val k i v)
    have len_v: "length v = length (attrs k)" and vit: "rvalid_inputs dn attrs xs"
      using Cons.prems(2) unfolding Val by auto
    define v' where "v' = (if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v)"
    from union_op_r_step_Val[OF Cons.prems(1) len_v s1[unfolded Val], folded v'_def] obtain X1 where
      M1: "M1 = union_op_r dn attrs X1" and
      wf1: "wf_unioni_r dn\<alpha> dn\<beta> (insert (v', i) ooov) \<alpha> \<beta> dn attrs X1" and
      out1: "o1 = (if (v', i) \<in> ooov then [] else [routput.Val i v'])" by auto
    have v1: "{(w, j). routput.Val j w \<in> set o1} = (if (v', i) \<in> ooov then {} else {(v', i)})"
      using out1 by (auto split: if_splits)
    from Cons.hyps[OF wf1 vit s2[unfolded M1]]
    have ih: "{(w, j). routput.Val j w \<in> set o2} = UNION attrs (InV 1 xs) (InV 2 xs) - insert (v', i) ooov" .
    have setUN: "UNION attrs (InV 1 (x # xs)) (InV 2 (x # xs)) = insert (v', i) (UNION attrs (InV 1 xs) (InV 2 xs))"
      unfolding Val v'_def by (cases "k = 1") (auto simp: InV_Cons_Val UNION_insert_right map_prod_def dest: not1_2_eq_2)
    show ?thesis unfolding setout v1 ih setUN by (auto split: if_splits)
  next
    case (Adv k A)
    have fresh: "A \<inter> dn k = {}" and vit: "rvalid_inputs (dn(k := dn k \<union> A)) attrs xs"
      using Cons.prems(2) unfolding Adv by auto
    from union_op_r_step_Adv[OF Cons.prems(1) fresh s1[unfolded Adv]] have
      M1: "M1 = union_op_r (dn(k := dn k \<union> A)) attrs X" and
      wf1: "wf_unioni_r (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) ooov \<alpha> \<beta> (dn(k := dn k \<union> A)) attrs X" and
      out1: "o1 = [routput.Adv (if k = 1 then {(u, tp). (u, tp) \<in> A \<and> (perm_tuple (attrs 1) (attrs 2) u, tp) \<in> dn\<beta>}
                                 else {(u, tp). (u, tp) \<in> dn\<alpha> \<and> (perm_tuple (attrs 1) (attrs 2) u, tp) \<in> A})]" by blast+
    have v1: "{(w, j). routput.Val j w \<in> set o1} = {}" unfolding out1 by simp
    from Cons.hyps[OF wf1 vit s2[unfolded M1]]
    have ih: "{(w, j). routput.Val j w \<in> set o2} = UNION attrs (InV 1 xs) (InV 2 xs) - ooov" .
    show ?thesis unfolding setout v1 Adv using ih by simp
  next
    case (TS i t)
    have vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding TS by auto
    from union_op_r_step_TS[OF Cons.prems(1) s1[unfolded TS]] have
      M1: "M1 = union_op_r dn attrs X" and o1e: "o1 = []" by blast+
    from Cons.hyps[OF Cons.prems(1) vit s2[unfolded M1]]
    have ih: "{(w, j). routput.Val j w \<in> set o2} = UNION attrs (InV 1 xs) (InV 2 xs) - ooov" .
    show ?thesis unfolding setout TS o1e using ih by simp
  qed
qed

section \<open>The completion capstone\<close>

lemma union_op_r_steps:
  assumes wf: "wf_unioni_r dn\<alpha> dn\<beta> ooov \<alpha> \<beta> dn attrs X"
  assumes vi: "rvalid_inputs dn attrs is"
  assumes step: "steps (union_op_r dn attrs X) is = (out, M)"
  shows "rvalid_outputs (SSU dn\<alpha> dn\<beta> attrs) (length (attrs 1)) out \<and>
    (\<exists>dn' X'. M = union_op_r dn' attrs X' \<and>
      wf_unioni_r (dn\<alpha> \<union> InA 1 is) (dn\<beta> \<union> InA 2 is) (ooov \<union> UNION attrs (InV 1 is) (InV 2 is)) \<alpha> \<beta> dn' attrs X') \<and>
    {(w, j). routput.Val j w \<in> set out} = UNION attrs (InV 1 is) (InV 2 is) - ooov \<and>
    rvalid_claims (claims_of out) (SSU dn\<alpha> dn\<beta> attrs) (SSU (dn\<alpha> \<union> InA 1 is) (dn\<beta> \<union> InA 2 is) attrs)"
  using union_op_r_steps_vo[OF wf vi step] union_op_r_steps_state[OF wf vi step]
        union_op_r_steps_vd[OF wf vi step] union_op_r_steps_claims[OF wf vi step]
  by blast

end
