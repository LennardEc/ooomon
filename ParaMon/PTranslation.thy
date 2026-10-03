theory PTranslation
  imports PMeta
begin

section \<open>From MFODL formulas to ptra (decision D42)\<close>

text \<open>OOOMon's @{text tra_of}, transcribed onto @{typ ptra}, with one addition: Since and Until
  whose left operand is MFODL's truth constant @{const Formula.TT} (that is,
  @{text "\<not> \<exists>x. x \<noteq> x"}) become @{const POnce} and @{const PEventually}.  Since
  @{const Formula.TT} is the negation of @{const Formula.FF}, it is recognised inside the
  negated-left-operand equation, keeping the patterns two levels deep (deeper patterns make the
  function package's completion explode).  The
  preservation theorems are stated on the growing fragment; each wave discharges its
  constructor's cases.\<close>

fun ptra_fragment :: "Formula.formula \<Rightarrow> bool" where
  "ptra_fragment (Formula.Pred r ts) = True"
| "ptra_fragment (Formula.Eq t1 t2) = (\<not> (Formula.is_Var t1 \<and> Formula.is_Var t2))"
| "ptra_fragment (Formula.Or \<phi> \<psi>) = (ptra_fragment \<phi> \<and> ptra_fragment \<psi>)"
| "ptra_fragment (Formula.And \<phi> (Formula.Eq t1 t2)) = ptra_fragment \<phi>"
| "ptra_fragment (Formula.And \<phi> (Formula.Neg (Formula.Eq t1 t2))) =
     (ptra_fragment \<phi> \<and> Formula.fv_trm t1 \<union> Formula.fv_trm t2 \<subseteq> Formula.fv \<phi>)"
| "ptra_fragment (Formula.And \<phi> (Formula.Neg \<psi>)) = (ptra_fragment \<phi> \<and> ptra_fragment \<psi>)"
| "ptra_fragment (Formula.And \<phi> \<psi>) = (ptra_fragment \<phi> \<and> ptra_fragment \<psi>)"
| "ptra_fragment (Formula.Exists \<phi>) = ptra_fragment \<phi>"
| "ptra_fragment (Formula.Prev I \<phi>) = ptra_fragment \<phi>"
| "ptra_fragment (Formula.Next I \<phi>) = ptra_fragment \<phi>"
| "ptra_fragment (Formula.Since (Formula.Neg \<phi>) I \<psi>) = ((\<phi> = Formula.FF \<or> ptra_fragment \<phi>) \<and> ptra_fragment \<psi>)"
| "ptra_fragment (Formula.Since \<phi> I \<psi>) = (ptra_fragment \<phi> \<and> ptra_fragment \<psi>)"
| "ptra_fragment (Formula.Until (Formula.Neg \<phi>) I \<psi>) = ((\<phi> = Formula.FF \<or> ptra_fragment \<phi>) \<and> ptra_fragment \<psi>)"
| "ptra_fragment (Formula.Until \<phi> I \<psi>) = (ptra_fragment \<phi> \<and> ptra_fragment \<psi>)"
| "ptra_fragment _ = False"

definition pextend_right :: "ptra \<Rightarrow> nat set \<Rightarrow> Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> ptra option" where
  "pextend_right a X t1 t2 = (case t2 of
     Formula.Var y \<Rightarrow> (if y \<notin> X \<and> Formula.fv_trm t1 \<subseteq> X then Some (PExtendEq a y t1) else None)
   | _ \<Rightarrow> None)"

definition peq_conj :: "ptra \<Rightarrow> nat set \<Rightarrow> Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> ptra option" where
  "peq_conj a X t1 t2 =
     (if Formula.fv_trm t1 \<union> Formula.fv_trm t2 \<subseteq> X then Some (PFilterEq a False t1 t2)
      else (case t1 of
              Formula.Var x \<Rightarrow> (if x \<notin> X \<and> Formula.fv_trm t2 \<subseteq> X then Some (PExtendEq a x t2)
                                 else pextend_right a X t1 t2)
            | _ \<Rightarrow> pextend_right a X t1 t2))"

fun ptra_of :: "Formula.formula \<Rightarrow> ptra option" where
  "ptra_of (Formula.Pred r ts) = Some (PPred r ts)"
| "ptra_of (Formula.Eq t1 t2) = Some (PEquality t1 t2)"
| "ptra_of (Formula.Or \<phi> \<psi>) =
     (case (ptra_of \<phi>, ptra_of \<psi>) of (Some a, Some b) \<Rightarrow> Some (PUnion a b) | _ \<Rightarrow> None)"
| "ptra_of (Formula.And \<phi> (Formula.Eq t1 t2)) =
     (case ptra_of \<phi> of Some a \<Rightarrow> peq_conj a (Formula.fv \<phi>) t1 t2 | None \<Rightarrow> None)"
| "ptra_of (Formula.And \<phi> (Formula.Neg (Formula.Eq t1 t2))) =
     map_option (\<lambda>a. PFilterEq a True t1 t2) (ptra_of \<phi>)"
| "ptra_of (Formula.And \<phi> (Formula.Neg \<psi>)) =
     (case (ptra_of \<phi>, ptra_of \<psi>) of (Some a, Some b) \<Rightarrow> Some (PAntiJoin a b) | _ \<Rightarrow> None)"
| "ptra_of (Formula.And \<phi> \<psi>) =
     (case (ptra_of \<phi>, ptra_of \<psi>) of (Some a, Some b) \<Rightarrow> Some (PJoin a b) | _ \<Rightarrow> None)"
| "ptra_of (Formula.Exists \<phi>) = map_option PExists (ptra_of \<phi>)"
| "ptra_of (Formula.Prev I \<phi>) = map_option (PPrev I) (ptra_of \<phi>)"
| "ptra_of (Formula.Next I \<phi>) = map_option (PNext I) (ptra_of \<phi>)"
| "ptra_of (Formula.Since (Formula.Neg \<phi>) I \<psi>) =
     (if \<phi> = Formula.FF then map_option (POnce I) (ptra_of \<psi>)
      else (case (ptra_of \<phi>, ptra_of \<psi>) of (Some a, Some b) \<Rightarrow> Some (PNegSince a I b) | _ \<Rightarrow> None))"
| "ptra_of (Formula.Since \<phi> I \<psi>) =
     (case (ptra_of \<phi>, ptra_of \<psi>) of (Some a, Some b) \<Rightarrow> Some (PSince a I b) | _ \<Rightarrow> None)"
| "ptra_of (Formula.Until (Formula.Neg \<phi>) I \<psi>) =
     (if \<phi> = Formula.FF then map_option (PEventually I) (ptra_of \<psi>)
      else (case (ptra_of \<phi>, ptra_of \<psi>) of (Some a, Some b) \<Rightarrow> Some (PNegUntil a I b) | _ \<Rightarrow> None))"
| "ptra_of (Formula.Until \<phi> I \<psi>) =
     (case (ptra_of \<phi>, ptra_of \<psi>) of (Some a, Some b) \<Rightarrow> Some (PUntil a I b) | _ \<Rightarrow> None)"
| "ptra_of _ = None"

lemma ptra_of_Once: "ptra_of (Formula.Since Formula.TT I \<psi>) = map_option (POnce I) (ptra_of \<psi>)"
  by (simp add: Formula.TT_def Formula.FF_def)

lemma ptra_of_Eventually: "ptra_of (Formula.Until Formula.TT I \<psi>) = map_option (PEventually I) (ptra_of \<psi>)"
  by (simp add: Formula.TT_def Formula.FF_def)

section \<open>Every safe formula of the fragment translates\<close>

text \<open>The existence half of OOOMon's @{text tra_of_wf}, with the truth-constant branches for
  @{const POnce} and @{const PEventually}.  It does not depend on the waves.\<close>

lemma peq_conj_Some:
  assumes "safe_assignment X (Formula.Eq t1 t2) \<or> safe_formula (Formula.Eq t1 t2) \<or>
           Formula.fv_trm t1 \<union> Formula.fv_trm t2 \<subseteq> X"
  shows "\<exists>\<phi>. peq_conj a X t1 t2 = Some \<phi>"
  using assms unfolding peq_conj_def pextend_right_def safe_assignment_def
  by (cases t1; cases t2) auto

lemma safe_Neg_ptra_fragment:
  assumes "safe_formula (Formula.Neg \<phi>)" "ptra_fragment \<phi>"
  shows "safe_formula \<phi>"
proof (cases \<phi>)
  case (Eq t1 t2)
  with assms show ?thesis by (cases t1; cases t2) auto
qed (use assms in auto)

theorem ptra_of_total: "safe_formula \<psi> \<Longrightarrow> ptra_fragment \<psi> \<Longrightarrow> \<exists>\<alpha>. ptra_of \<psi> = Some \<alpha>"
proof (induct \<psi> rule: ptra_of.induct)
  case (4 \<phi>' t1 t2)
  then obtain a where a: "ptra_of \<phi>' = Some a" by auto
  have "safe_assignment (Formula.fv \<phi>') (Formula.Eq t1 t2) \<or> safe_formula (Formula.Eq t1 t2) \<or>
        Formula.fv_trm t1 \<union> Formula.fv_trm t2 \<subseteq> Formula.fv \<phi>'"
    using 4(2) by auto
  from peq_conj_Some[OF this, of a] show ?case by (simp add: a)
next
  case (11 \<phi>' I \<psi>')
  show ?case
  proof (cases "\<phi>' = Formula.FF")
    case True thus ?thesis using 11 by auto
  next
    case False
    have s: "safe_formula \<phi>'" using 11(4,5) False by (auto dest: safe_Neg_ptra_fragment)
    thus ?thesis using 11 False by (auto split: option.splits)
  qed
next
  case (13 \<phi>' I \<psi>')
  show ?case
  proof (cases "\<phi>' = Formula.FF")
    case True thus ?thesis using 13 by auto
  next
    case False
    have s: "safe_formula \<phi>'" using 13(4,5) False by (auto dest: safe_Neg_ptra_fragment)
    thus ?thesis using 13 False by (auto split: option.splits)
  qed
qed (auto simp: safe_assignment_def split: option.splits)

section \<open>The predicate case (wave W1)\<close>

text \<open>Only an MFODL predicate translates to a predicate.\<close>

lemma ptra_of_PPred_inv: "ptra_of \<psi> = Some (PPred r ts) \<Longrightarrow> \<psi> = Formula.Pred r ts"
  by (induct \<psi> rule: ptra_of.induct)
    (auto split: option.splits if_splits Formula.trm.splits simp: peq_conj_def pextend_right_def)

lemma ptra_of_fv_PPred: "ptra_of \<psi> = Some (PPred r ts) \<Longrightarrow> FV_ptra (PPred r ts) = Formula.fv \<psi>"
  by (drule ptra_of_PPred_inv) (simp del: fv_ptra_simps)

lemma ptra_of_sat_PPred:
  "ptra_of \<psi> = Some (PPred r ts) \<Longrightarrow> psat \<sigma> v i (PPred r ts) \<longleftrightarrow> Formula.sat \<sigma> Map.empty v i \<psi>"
  by (drule ptra_of_PPred_inv) (simp add: psat_def)

text \<open>Safety of an MFODL predicate is exactly the Var/Const restriction of @{const wf_ptra}.\<close>

lemma ptra_of_wf_PPred:
  "ptra_of \<psi> = Some (PPred r ts) \<Longrightarrow> safe_formula \<psi> \<Longrightarrow> wf_ptra (PPred r ts)"
  by (drule ptra_of_PPred_inv) auto

section \<open>Preservation, on the growing fragment\<close>

text \<open>Each wave adds its constructor's case.  At W1 the fragment holds predicates only.\<close>

lemma pfrag_pdone_PPred: "pfrag pdone \<alpha> \<Longrightarrow> \<exists>r ts. \<alpha> = PPred r ts"
  by (cases \<alpha>) (simp_all add: pdone_def)

theorem ptra_of_fv:
  assumes "ptra_of \<psi> = Some \<alpha>" and "pfrag pdone \<alpha>"
  shows "FV_ptra \<alpha> = Formula.fv \<psi>"
proof -
  obtain r ts where a: "\<alpha> = PPred r ts" using pfrag_pdone_PPred[OF assms(2)] by blast
  show ?thesis unfolding a by (rule ptra_of_fv_PPred[OF assms(1)[unfolded a]])
qed

theorem ptra_of_sat:
  assumes "ptra_of \<psi> = Some \<alpha>" and "pfrag pdone \<alpha>"
  shows "psat \<sigma> v i \<alpha> \<longleftrightarrow> Formula.sat \<sigma> Map.empty v i \<psi>"
proof -
  obtain r ts where a: "\<alpha> = PPred r ts" using pfrag_pdone_PPred[OF assms(2)] by blast
  show ?thesis unfolding a by (rule ptra_of_sat_PPred[OF assms(1)[unfolded a]])
qed

theorem ptra_of_wf:
  assumes "ptra_of \<psi> = Some \<alpha>" and "pfrag pdone \<alpha>" and "safe_formula \<psi>" and "ptra_fragment \<psi>"
  shows "wf_ptra \<alpha>"
proof -
  obtain r ts where a: "\<alpha> = PPred r ts" using pfrag_pdone_PPred[OF assms(2)] by blast
  show ?thesis unfolding a by (rule ptra_of_wf_PPred[OF assms(1)[unfolded a] assms(3)])
qed

end
