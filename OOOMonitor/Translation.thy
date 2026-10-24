(*  From MFOTL policies to tra.

    The monitor is built from a tra term, and its correctness theorems are stated against
    mfotl_of_tra.  This theory closes the remaining gap at the front: tra_of translates the
    safe formulas of MFODL (safe_formula, VeriMon's monitorability check) that lie in
    tra_fragment into well-formed tra terms, preserving free variables and satisfaction.
    The converse holds too: every well-formed tra term embeds into a safe formula of the
    fragment, so the fragment is exactly the image of wf_tra under mfotl_of_tra, up to the
    orientation of equalities.

    Safe formulas outside the fragment have no tra counterpart: Let, Agg, MatchP/MatchF, Ands,
    Less/LessEq constraints, standalone (closed) negation, and the degenerate \<not>(x = x), both as
    a conjunct whose variable the other conjunct does not bind and as the negated left operand
    of Since/Until.
*)

theory Translation
  imports EndToEnd
begin

section \<open>Direction 1: every well-formed tra term is a safe MFODL formula\<close>

lemma wf_tra_safe_formula: "wf_tra \<phi> \<Longrightarrow> safe_formula (mfotl_of_tra \<phi>)"
  by (induct \<phi>) (auto simp: safe_assignment_def split: Formula.trm.splits)

section \<open>Direction 2: the tra fragment of the safe formulas\<close>

fun tra_fragment :: "Formula.formula \<Rightarrow> bool" where
  "tra_fragment (Formula.Pred r ts) = True"
| "tra_fragment (Formula.Eq t1 t2) = (\<not> (Formula.is_Var t1 \<and> Formula.is_Var t2))"
| "tra_fragment (Formula.Or \<phi> \<psi>) = (tra_fragment \<phi> \<and> tra_fragment \<psi>)"
| "tra_fragment (Formula.And \<phi> (Formula.Eq t1 t2)) = tra_fragment \<phi>"
| "tra_fragment (Formula.And \<phi> (Formula.Neg (Formula.Eq t1 t2))) =
     (tra_fragment \<phi> \<and> Formula.fv_trm t1 \<union> Formula.fv_trm t2 \<subseteq> Formula.fv \<phi>)"
| "tra_fragment (Formula.And \<phi> (Formula.Neg \<psi>)) = (tra_fragment \<phi> \<and> tra_fragment \<psi>)"
| "tra_fragment (Formula.And \<phi> \<psi>) = (tra_fragment \<phi> \<and> tra_fragment \<psi>)"
| "tra_fragment (Formula.Exists \<phi>) = tra_fragment \<phi>"
| "tra_fragment (Formula.Prev I \<phi>) = tra_fragment \<phi>"
| "tra_fragment (Formula.Next I \<phi>) = tra_fragment \<phi>"
| "tra_fragment (Formula.Since (Formula.Neg \<phi>) I \<psi>) = (tra_fragment \<phi> \<and> tra_fragment \<psi>)"
| "tra_fragment (Formula.Since \<phi> I \<psi>) = (tra_fragment \<phi> \<and> tra_fragment \<psi>)"
| "tra_fragment (Formula.Until (Formula.Neg \<phi>) I \<psi>) = (tra_fragment \<phi> \<and> tra_fragment \<psi>)"
| "tra_fragment (Formula.Until \<phi> I \<psi>) = (tra_fragment \<phi> \<and> tra_fragment \<psi>)"
| "tra_fragment _ = False"

definition extend_right :: "tra \<Rightarrow> nat set \<Rightarrow> Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> tra option" where
  "extend_right a X t1 t2 = (case t2 of
     Formula.Var y \<Rightarrow> (if y \<notin> X \<and> Formula.fv_trm t1 \<subseteq> X then Some (ExtendEq a y t1) else None)
   | _ \<Rightarrow> None)"

definition eq_conj :: "tra \<Rightarrow> nat set \<Rightarrow> Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> tra option" where
  "eq_conj a X t1 t2 =
     (if Formula.fv_trm t1 \<union> Formula.fv_trm t2 \<subseteq> X then Some (FilterEq a False t1 t2)
      else (case t1 of
              Formula.Var x \<Rightarrow> (if x \<notin> X \<and> Formula.fv_trm t2 \<subseteq> X then Some (ExtendEq a x t2)
                                 else extend_right a X t1 t2)
            | _ \<Rightarrow> extend_right a X t1 t2))"

fun tra_of :: "Formula.formula \<Rightarrow> tra option" where
  "tra_of (Formula.Pred r ts) = Some (Pred r ts)"
| "tra_of (Formula.Eq t1 t2) = Some (Equality t1 t2)"
| "tra_of (Formula.Or \<phi> \<psi>) =
     (case (tra_of \<phi>, tra_of \<psi>) of (Some a, Some b) \<Rightarrow> Some (tra.Union a b) | _ \<Rightarrow> None)"
| "tra_of (Formula.And \<phi> (Formula.Eq t1 t2)) =
     (case tra_of \<phi> of Some a \<Rightarrow> eq_conj a (Formula.fv \<phi>) t1 t2 | None \<Rightarrow> None)"
| "tra_of (Formula.And \<phi> (Formula.Neg (Formula.Eq t1 t2))) =
     map_option (\<lambda>a. FilterEq a True t1 t2) (tra_of \<phi>)"
| "tra_of (Formula.And \<phi> (Formula.Neg \<psi>)) =
     (case (tra_of \<phi>, tra_of \<psi>) of (Some a, Some b) \<Rightarrow> Some (AntiJoin a b) | _ \<Rightarrow> None)"
| "tra_of (Formula.And \<phi> \<psi>) =
     (case (tra_of \<phi>, tra_of \<psi>) of (Some a, Some b) \<Rightarrow> Some (Join a b) | _ \<Rightarrow> None)"
| "tra_of (Formula.Exists \<phi>) = map_option Exists (tra_of \<phi>)"
| "tra_of (Formula.Prev I \<phi>) = map_option (Prev I) (tra_of \<phi>)"
| "tra_of (Formula.Next I \<phi>) = map_option (Next I) (tra_of \<phi>)"
| "tra_of (Formula.Since (Formula.Neg \<phi>) I \<psi>) =
     (case (tra_of \<phi>, tra_of \<psi>) of (Some a, Some b) \<Rightarrow> Some (NegSince a I b) | _ \<Rightarrow> None)"
| "tra_of (Formula.Since \<phi> I \<psi>) =
     (case (tra_of \<phi>, tra_of \<psi>) of (Some a, Some b) \<Rightarrow> Some (Since a I b) | _ \<Rightarrow> None)"
| "tra_of (Formula.Until (Formula.Neg \<phi>) I \<psi>) =
     (case (tra_of \<phi>, tra_of \<psi>) of (Some a, Some b) \<Rightarrow> Some (NegUntil a I b) | _ \<Rightarrow> None)"
| "tra_of (Formula.Until \<phi> I \<psi>) =
     (case (tra_of \<phi>, tra_of \<psi>) of (Some a, Some b) \<Rightarrow> Some (Until a I b) | _ \<Rightarrow> None)"
| "tra_of _ = None"

lemma eq_conj_SomeE:
  assumes "eq_conj a X t1 t2 = Some \<phi>"
  obtains "\<phi> = FilterEq a False t1 t2" "Formula.fv_trm t1 \<subseteq> X" "Formula.fv_trm t2 \<subseteq> X"
  | x where "t1 = Formula.Var x" "\<phi> = ExtendEq a x t2" "x \<notin> X" "Formula.fv_trm t2 \<subseteq> X"
  | y where "t2 = Formula.Var y" "\<phi> = ExtendEq a y t1" "y \<notin> X" "Formula.fv_trm t1 \<subseteq> X"
  using assms unfolding eq_conj_def extend_right_def
  by (cases t1; cases t2) (auto split: if_splits)

section \<open>The translation preserves free variables and satisfaction\<close>

lemma tra_of_And_cases:
  assumes "tra_of (Formula.And \<phi> \<psi>) = Some \<chi>"
  obtains (eq) a t1 t2 where "tra_of \<phi> = Some a" "\<psi> = Formula.Eq t1 t2" "eq_conj a (Formula.fv \<phi>) t1 t2 = Some \<chi>"
  | (negeq) a t1 t2 where "tra_of \<phi> = Some a" "\<psi> = Formula.Neg (Formula.Eq t1 t2)" "\<chi> = FilterEq a True t1 t2"
  | (neg) a \<psi>' c where "tra_of \<phi> = Some a" "\<psi> = Formula.Neg \<psi>'" "tra_of \<psi>' = Some c" "\<chi> = AntiJoin a c"
  | (join) a c where "tra_of \<phi> = Some a" "tra_of \<psi> = Some c" "\<chi> = Join a c"
proof (cases \<psi>)
  case (Neg \<psi>')
  with assms that show ?thesis by (cases \<psi>') (auto split: option.splits)
qed (use assms that in \<open>auto split: option.splits\<close>)

lemma tra_of_Since_cases:
  assumes "tra_of (Formula.Since \<phi> I \<psi>) = Some \<chi>"
  obtains (neg) \<phi>' a c where "\<phi> = Formula.Neg \<phi>'" "tra_of \<phi>' = Some a" "tra_of \<psi> = Some c" "\<chi> = NegSince a I c"
  | (pos) a c where "tra_of \<phi> = Some a" "tra_of \<psi> = Some c" "\<chi> = Since a I c"
  using assms that by (cases \<phi>) (auto split: option.splits)

lemma tra_of_Until_cases:
  assumes "tra_of (Formula.Until \<phi> I \<psi>) = Some \<chi>"
  obtains (neg) \<phi>' a c where "\<phi> = Formula.Neg \<phi>'" "tra_of \<phi>' = Some a" "tra_of \<psi> = Some c" "\<chi> = NegUntil a I c"
  | (pos) a c where "tra_of \<phi> = Some a" "tra_of \<psi> = Some c" "\<chi> = Until a I c"
  using assms that by (cases \<phi>) (auto split: option.splits)

lemma tra_of_fvi [simp]:
  "tra_of \<psi> = Some \<chi> \<Longrightarrow> Formula.fvi b (mfotl_of_tra \<chi>) = Formula.fvi b \<psi>"
proof (induct "size \<psi>" arbitrary: \<psi> \<chi> b rule: less_induct)
  case less
  note IH = less(1)
  show ?case
  proof (cases \<psi>)
    case (And \<phi> \<psi>2)
    from less(2)[unfolded And] show ?thesis
    proof (cases rule: tra_of_And_cases)
      case (eq a t1 t2)
      have ih: "Formula.fvi b' (mfotl_of_tra a) = Formula.fvi b' \<phi>" for b'
        using IH[of \<phi> a b'] eq(1) And by simp
      from eq(3) show ?thesis
        by (rule eq_conj_SomeE) (auto simp: ih eq(2) And)
    next
      case (negeq a t1 t2)
      then show ?thesis using IH[of \<phi> a b] And by simp
    next
      case (neg a \<psi>' c)
      then show ?thesis using IH[of \<phi> a b] IH[of \<psi>' c b] And by simp
    next
      case (join a c)
      then show ?thesis using IH[of \<phi> a b] IH[of \<psi>2 c b] And by simp
    qed
  next
    case (Since \<phi> I \<psi>2)
    from less(2)[unfolded Since] show ?thesis
    proof (cases rule: tra_of_Since_cases)
      case (neg \<phi>' a c)
      then show ?thesis using IH[of \<phi>' a b] IH[of \<psi>2 c b] Since by simp
    next
      case (pos a c)
      then show ?thesis using IH[of \<phi> a b] IH[of \<psi>2 c b] Since by simp
    qed
  next
    case (Until \<phi> I \<psi>2)
    from less(2)[unfolded Until] show ?thesis
    proof (cases rule: tra_of_Until_cases)
      case (neg \<phi>' a c)
      then show ?thesis using IH[of \<phi>' a b] IH[of \<psi>2 c b] Until by simp
    next
      case (pos a c)
      then show ?thesis using IH[of \<phi> a b] IH[of \<psi>2 c b] Until by simp
    qed
  next
    case (Or \<phi> \<psi>2)
    with less(2) obtain a c where "tra_of \<phi> = Some a" "tra_of \<psi>2 = Some c" "\<chi> = tra.Union a c"
      by (auto split: option.splits)
    then show ?thesis using IH[of \<phi> a b] IH[of \<psi>2 c b] Or by simp
  next
    case (Exists \<phi>)
    with less(2) obtain a where "tra_of \<phi> = Some a" "\<chi> = tra.Exists a" by auto
    then show ?thesis using IH[of \<phi> a "Suc b"] Exists by simp
  next
    case (Prev I \<phi>)
    with less(2) obtain a where "tra_of \<phi> = Some a" "\<chi> = tra.Prev I a" by auto
    then show ?thesis using IH[of \<phi> a b] Prev by simp
  next
    case (Next I \<phi>)
    with less(2) obtain a where "tra_of \<phi> = Some a" "\<chi> = tra.Next I a" by auto
    then show ?thesis using IH[of \<phi> a b] Next by simp
  qed (use less(2) in auto)
qed

lemma tra_of_sat:
  "tra_of \<psi> = Some \<chi> \<Longrightarrow> Formula.sat \<sigma> V v i (mfotl_of_tra \<chi>) = Formula.sat \<sigma> V v i \<psi>"
proof (induct "size \<psi>" arbitrary: \<psi> \<chi> v i rule: less_induct)
  case less
  note IH = less(1)
  show ?case
  proof (cases \<psi>)
    case (And \<phi> \<psi>2)
    from less(2)[unfolded And] show ?thesis
    proof (cases rule: tra_of_And_cases)
      case (eq a t1 t2)
      have ih: "Formula.sat \<sigma> V v' i' (mfotl_of_tra a) = Formula.sat \<sigma> V v' i' \<phi>" for v' i'
        using IH[of \<phi> a v' i'] eq(1) And by simp
      from eq(3) show ?thesis
        by (rule eq_conj_SomeE) (auto simp: ih eq(2) And)
    next
      case (negeq a t1 t2)
      then show ?thesis using IH[of \<phi> a v i] And by simp
    next
      case (neg a \<psi>' c)
      then show ?thesis using IH[of \<phi> a v i] IH[of \<psi>' c v i] And by simp
    next
      case (join a c)
      then show ?thesis using IH[of \<phi> a v i] IH[of \<psi>2 c v i] And by simp
    qed
  next
    case (Since \<phi> I \<psi>2)
    from less(2)[unfolded Since] show ?thesis
    proof (cases rule: tra_of_Since_cases)
      case (neg \<phi>' a c)
      have ih1: "Formula.sat \<sigma> V v' i' (mfotl_of_tra a) = Formula.sat \<sigma> V v' i' \<phi>'" for v' i'
        using IH[of \<phi>' a v' i'] neg Since by simp
      have ih2: "Formula.sat \<sigma> V v' i' (mfotl_of_tra c) = Formula.sat \<sigma> V v' i' \<psi>2" for v' i'
        using IH[of \<psi>2 c v' i'] neg Since by simp
      show ?thesis using neg by (simp add: ih1 ih2 Since)
    next
      case (pos a c)
      have ih1: "Formula.sat \<sigma> V v' i' (mfotl_of_tra a) = Formula.sat \<sigma> V v' i' \<phi>" for v' i'
        using IH[of \<phi> a v' i'] pos Since by simp
      have ih2: "Formula.sat \<sigma> V v' i' (mfotl_of_tra c) = Formula.sat \<sigma> V v' i' \<psi>2" for v' i'
        using IH[of \<psi>2 c v' i'] pos Since by simp
      show ?thesis using pos by (simp add: ih1 ih2 Since)
    qed
  next
    case (Until \<phi> I \<psi>2)
    from less(2)[unfolded Until] show ?thesis
    proof (cases rule: tra_of_Until_cases)
      case (neg \<phi>' a c)
      have ih1: "Formula.sat \<sigma> V v' i' (mfotl_of_tra a) = Formula.sat \<sigma> V v' i' \<phi>'" for v' i'
        using IH[of \<phi>' a v' i'] neg Until by simp
      have ih2: "Formula.sat \<sigma> V v' i' (mfotl_of_tra c) = Formula.sat \<sigma> V v' i' \<psi>2" for v' i'
        using IH[of \<psi>2 c v' i'] neg Until by simp
      show ?thesis using neg by (simp add: ih1 ih2 Until)
    next
      case (pos a c)
      have ih1: "Formula.sat \<sigma> V v' i' (mfotl_of_tra a) = Formula.sat \<sigma> V v' i' \<phi>" for v' i'
        using IH[of \<phi> a v' i'] pos Until by simp
      have ih2: "Formula.sat \<sigma> V v' i' (mfotl_of_tra c) = Formula.sat \<sigma> V v' i' \<psi>2" for v' i'
        using IH[of \<psi>2 c v' i'] pos Until by simp
      show ?thesis using pos by (simp add: ih1 ih2 Until)
    qed
  next
    case (Or \<phi> \<psi>2)
    with less(2) obtain a c where "tra_of \<phi> = Some a" "tra_of \<psi>2 = Some c" "\<chi> = tra.Union a c"
      by (auto split: option.splits)
    then show ?thesis using IH[of \<phi> a v i] IH[of \<psi>2 c v i] Or by simp
  next
    case (Exists \<phi>)
    with less(2) obtain a where a: "tra_of \<phi> = Some a" "\<chi> = tra.Exists a" by auto
    have ih: "Formula.sat \<sigma> V v' i' (mfotl_of_tra a) = Formula.sat \<sigma> V v' i' \<phi>" for v' i'
      using IH[of \<phi> a v' i'] a Exists by simp
    show ?thesis using a by (simp add: ih Exists)
  next
    case (Prev I \<phi>)
    with less(2) obtain a where a: "tra_of \<phi> = Some a" "\<chi> = tra.Prev I a" by auto
    have ih: "Formula.sat \<sigma> V v' i' (mfotl_of_tra a) = Formula.sat \<sigma> V v' i' \<phi>" for v' i'
      using IH[of \<phi> a v' i'] a Prev by simp
    show ?thesis using a by (simp add: ih Prev split: nat.splits)
  next
    case (Next I \<phi>)
    with less(2) obtain a where a: "tra_of \<phi> = Some a" "\<chi> = tra.Next I a" by auto
    have ih: "Formula.sat \<sigma> V v' i' (mfotl_of_tra a) = Formula.sat \<sigma> V v' i' \<phi>" for v' i'
      using IH[of \<phi> a v' i'] a Next by simp
    show ?thesis using a by (simp add: ih Next)
  qed (use less(2) in auto)
qed

section \<open>Every safe formula of the fragment translates to a well-formed tra term\<close>

lemma eq_conj_wf:
  assumes "wf_tra a" "FV_tra a = X"
    and "safe_assignment X (Formula.Eq t1 t2) \<or> safe_formula (Formula.Eq t1 t2) \<or>
         Formula.fv_trm t1 \<union> Formula.fv_trm t2 \<subseteq> X"
  shows "\<exists>\<phi>. eq_conj a X t1 t2 = Some \<phi> \<and> wf_tra \<phi>"
  using assms unfolding eq_conj_def extend_right_def safe_assignment_def
  by (cases t1; cases t2) auto

lemma safe_Neg_fragment:
  assumes "safe_formula (Formula.Neg \<phi>)" "tra_fragment \<phi>"
  shows "safe_formula \<phi>"
proof (cases \<phi>)
  case (Eq t1 t2)
  with assms show ?thesis by (cases t1; cases t2) auto
qed (use assms in auto)

lemma tra_of_wf: "safe_formula \<psi> \<Longrightarrow> tra_fragment \<psi> \<Longrightarrow> \<exists>\<phi>. tra_of \<psi> = Some \<phi> \<and> wf_tra \<phi>"
proof (induct \<psi> rule: tra_of.induct)
  case (4 \<phi>' t1 t2)
  then obtain a where a: "tra_of \<phi>' = Some a" "wf_tra a" by auto
  have X: "FV_tra a = Formula.fv \<phi>'" using a(1) by simp
  have "safe_assignment (Formula.fv \<phi>') (Formula.Eq t1 t2) \<or> safe_formula (Formula.Eq t1 t2) \<or>
        Formula.fv_trm t1 \<union> Formula.fv_trm t2 \<subseteq> Formula.fv \<phi>'"
    using 4(2) by auto
  from eq_conj_wf[OF a(2) X this] show ?case by (simp add: a(1))
next
  case (11 \<phi>' I \<psi>')
  then show ?case by (auto dest: safe_Neg_fragment split: option.splits)
next
  case (13 \<phi>' I \<psi>')
  then show ?case by (auto dest: safe_Neg_fragment split: option.splits)
qed (auto simp: safe_assignment_def split: option.splits)

lemma wf_tra_fragment: "wf_tra \<phi> \<Longrightarrow> tra_fragment (mfotl_of_tra \<phi>)"
proof (induct \<phi>)
  case (Join \<alpha> \<beta>)
  then show ?case by (cases \<beta>) (auto split: if_splits)
next
  case (AntiJoin \<alpha> \<beta>)
  then show ?case by (cases \<beta>) (auto split: if_splits)
next
  case (FilterEq \<alpha> neg t1 t2)
  then show ?case by (cases neg) auto
next
  case (Since \<alpha> I \<beta>)
  then show ?case by (cases \<alpha>) (auto split: if_splits)
next
  case (Until \<alpha> I \<beta>)
  then show ?case by (cases \<alpha>) (auto split: if_splits)
next
  case (NegSince \<alpha> I \<beta>)
  then show ?case by auto
next
  case (NegUntil \<alpha> I \<beta>)
  then show ?case by auto
qed (auto simp: Formula.trm.is_Var_def Formula.trm.is_Const_def split: Formula.trm.splits)

section \<open>End to end: the verified monitor, stated on the MFOTL policy\<close>

theorem monitor_sound_mfotl:
  assumes safe: "safe_formula \<psi>" and frag: "tra_fragment \<psi>" and tr: "tra_of \<psi> = Some \<phi>"
    and leg: "extends_list evs rempty \<pi>" and run: "steps (build \<phi>) evs = (out, M')"
    and emb: "rembed \<pi> \<sigma>" and o: "oVal i t \<in> set out"
    and v: "\<forall>p < length (fv_tra \<phi>). v ! (fv_tra \<phi> ! p) = t ! p"
  shows "Formula.sat \<sigma> Map.empty v i \<psi>"
proof -
  from tra_of_wf[OF safe frag] tr have wf: "wf_tra \<phi>" by auto
  have "ooosat \<sigma> v i \<phi>" by (rule monitor_sound_wrt_trace_build[OF wf leg run emb o v])
  then show ?thesis using tra_of_sat[OF tr] by (simp add: ooosat_def)
qed

theorem monitor_complete_mfotl:
  assumes safe: "safe_formula \<psi>" and frag: "tra_fragment \<psi>" and tr: "tra_of \<psi> = Some \<phi>"
    and leg: "extends_list evs rempty \<pi>" and run: "steps (build \<phi>) evs = (out, M')"
    and emb: "rembed \<pi> \<sigma>" and cov: "i \<in> compl_set \<pi> \<phi>"
    and sat: "Formula.sat \<sigma> Map.empty v i \<psi>"
  shows "oVal i (map (\<lambda>x. v ! x) (fv_tra \<phi>)) \<in> set out"
proof -
  from tra_of_wf[OF safe frag] tr have wf: "wf_tra \<phi>" by auto
  have "ooosat \<sigma> v i \<phi>" using sat tra_of_sat[OF tr] by (simp add: ooosat_def)
  then show ?thesis by (rule monitor_complete_wrt_trace_build[OF wf leg run emb cov])
qed

end
