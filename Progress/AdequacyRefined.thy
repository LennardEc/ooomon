theory AdequacyRefined
  imports CorrectRefined
begin

section ‹Semantic adequacy of the rebuilt spatial layer›

text ‹The rebuilt monitor announces a settled set @{term SS} and a verdict set @{term VV} at
  every node, both threaded through @{const wf_rstate}.  This theory closes the loop to the
  declarative semantics @{const ooomon_rt}: the announced verdicts are exactly the per-key
  verdict set of @{const ooomon_rt} at the rebuild's own per-key settled family, and the
  announced settled set is exactly the tuple image of that family.

  The settledness the rebuild threads is per-key: @{const SSA} at an anti-join keeps a pair
  once BOTH inputs have settled at that very valuation, never asking for a full time-point.
  That is strictly below the set-valued watermark @{const Dwm}.›

subsection ‹The per-key settled family threaded by the rebuild›

text ‹@{term "RSS π α"} is the valuation-level reading of the tuple set @{term SS} the
  operators announce: a Pred is settled where its fact is settled in the trace, a conjunctive
  node where both children are, an anti-join likewise (absence needs the negated side
  settled), an existential at a witness-uniform pre-image, and the two timestamp leaves where
  the time-point is known.  Temporal nodes are left empty until their operators are rebuilt.›

primrec RSS ::
  "(Formula.name × event_data list) rtrace ⇒ tra ⇒ ((nat ⇀ event_data) × nat) set" where
  "RSS π (Pred r ts) = {(v, i). ((r, map (eval_trm v) ts), i) ∈ rsettled π}"
| "RSS π (ExtendEq α x t) = {(v, i). (v, i) ∈ RSS π α ∧ the (v x) = eval_trm v t}"
| "RSS π (FilterEq α n t1 t2) = RSS π α"
| "RSS π (Equality t1 t2) = {(v, i). rτ π i ≠ None}"
| "RSS π (Union α β) = RSS π α ∩ RSS π β"
| "RSS π (Join α β) = RSS π α ∩ RSS π β"
| "RSS π (AntiJoin α β) = RSS π α ∩ RSS π β"
| "RSS π (Exists α) = {(v, i). ∀z. (case_nat (Some z) v, i) ∈ RSS π α}"
| "RSS π (Since α I β) = {(v, i). (∀j ≤ i. rτ π j ≠ None) ∧
     (∀j ≤ i. (v, j) ∈ RSS π β ∧ (v, j) ∈ RSS π α)}"
| "RSS π (Until α I β) = {(v, i). ∃h≥i. (∀j ≤ h. rτ π j ≠ None) ∧
     (∀j ≤ h. (v, j) ∈ RSS π β ∧ (v, j) ∈ RSS π α) ∧
     enat (the (rτ π i)) + right I < enat (the (rτ π h))}"
| "RSS π (NegSince α I β) = {(v, i). (∀j ≤ i. rτ π j ≠ None) ∧
     (∀j ≤ i. (v, j) ∈ RSS π β ∧ (v, j) ∈ RSS π α)}"
| "RSS π (NegUntil α I β) = {(v, i). ∃h≥i. (∀j ≤ h. rτ π j ≠ None) ∧
     (∀j ≤ h. (v, j) ∈ RSS π β ∧ (v, j) ∈ RSS π α) ∧
     enat (the (rτ π i)) + right I < enat (the (rτ π h))}"
| "RSS π (Prev I β) = {(v, i). rτ π i ≠ None ∧
     (∀j. i = Suc j ⟶ rτ π j ≠ None ∧ (v, j) ∈ RSS π β)}"
| "RSS π (Next I β) = {(v, i). rτ π i ≠ None ∧ rτ π (Suc i) ≠ None ∧ (v, Suc i) ∈ RSS π β}"

subsection ‹Verdict set and settled set at the per-key family›

definition rverdicts ::
  "event_data settled ⇒ (Formula.name × event_data list) rtrace ⇒ tra ⇒ (event_data list × nat) set" where
  "rverdicts S π α = {(map (the o v) (fv_tra α), i) | v i. ooomon_rt S π v i α ∧ FV_tra α ⊆ dom v}"

definition rsettled_tuples ::
  "event_data settled ⇒ tra ⇒ (event_data list × nat) set" where
  "rsettled_tuples S α =     {(map (the o v) (fv_tra α), i) | v i. (v, i) ∈ S α ∧ FV_tra α ⊆ dom v}"

subsection ‹The family is free-variable saturated›

text ‹Membership in @{const RSS} at a node depends only on the valuation's free variables, so
  the semantics @{const ooomon_rt} at this family is a congruence for free-variable agreement,
  exactly as @{thm [source] ooomon_cong} is for the frozen semantics.›

definition fv_settled :: "event_data settled ⇒ bool" where
  "fv_settled S ⟷ (∀α v v' i. (∀x ∈ FV_tra α. v x = v' x) ⟶ (v, i) ∈ S α ⟶ (v', i) ∈ S α)"

lemma RSS_mono:
  "(∀x ∈ FV_tra α. v x = v' x) ⟹ (v, i) ∈ RSS π α ⟹ (v', i) ∈ RSS π α"
proof (induct α arbitrary: v v' i)
  case (Pred r ts)
  then show ?case by simp (metis eval_trm_cong map_eq_conv)
next
  case (ExtendEq α x t)
  have a: "∀y ∈ FV_tra α. v y = v' y" using ExtendEq.prems(1) by auto
  have vx: "v x = v' x" using ExtendEq.prems(1) by auto
  have et: "eval_trm v t = eval_trm v' t" using ExtendEq.prems(1) by (auto intro: eval_trm_cong)
  from ExtendEq.prems(2) have "(v, i) ∈ RSS π α" "the (v x) = eval_trm v t" by auto
  then show ?case using ExtendEq.hyps(1)[OF a] vx et by simp
next
  case (FilterEq α n t1 t2)
  have a: "∀y ∈ FV_tra α. v y = v' y" using FilterEq.prems(1) by auto
  from FilterEq.prems(2) have "(v, i) ∈ RSS π α" by simp
  then show ?case using FilterEq.hyps(1)[OF a] by simp
next
  case (Union α β)
  have a: "∀y ∈ FV_tra α. v y = v' y" and b: "∀y ∈ FV_tra β. v y = v' y" using Union.prems(1) by auto
  from Union.prems(2) have "(v, i) ∈ RSS π α" "(v, i) ∈ RSS π β" by auto
  then show ?case using Union.hyps(1)[OF a] Union.hyps(2)[OF b] by simp
next
  case (Join α β)
  have a: "∀y ∈ FV_tra α. v y = v' y" and b: "∀y ∈ FV_tra β. v y = v' y" using Join.prems(1) by auto
  from Join.prems(2) have "(v, i) ∈ RSS π α" "(v, i) ∈ RSS π β" by auto
  then show ?case using Join.hyps(1)[OF a] Join.hyps(2)[OF b] by simp
next
  case (AntiJoin α β)
  have a: "∀y ∈ FV_tra α. v y = v' y" and b: "∀y ∈ FV_tra β. v y = v' y" using AntiJoin.prems(1) by auto
  from AntiJoin.prems(2) have "(v, i) ∈ RSS π α" "(v, i) ∈ RSS π β" by auto
  then show ?case using AntiJoin.hyps(1)[OF a] AntiJoin.hyps(2)[OF b] by simp
next
  case (Exists α)
  have "(case_nat (Some z) v', i) ∈ RSS π α" for z
  proof -
    have ag: "∀y ∈ FV_tra α. case_nat (Some z) v y = case_nat (Some z) v' y"
      using Exists.prems(1) by (auto simp: Ball_def fvi_Suc split: nat.splits)
    from Exists.prems(2) have "(case_nat (Some z) v, i) ∈ RSS π α" by simp
    then show ?thesis using Exists.hyps(1)[OF ag] by simp
  qed
  then show ?case by simp
next
  case (Prev I β)
  have b: "∀y ∈ FV_tra β. v y = v' y" using Prev.prems(1) by auto
  show ?case using Prev.prems(2) Prev.hyps(1)[OF b] by auto
next
  case (Next I β)
  have b: "∀y ∈ FV_tra β. v y = v' y" using Next.prems(1) by auto
  show ?case using Next.prems(2) Next.hyps(1)[OF b] by auto
next
  case (Since α I β)
  have a: "∀y ∈ FV_tra α. v y = v' y" and b: "∀y ∈ FV_tra β. v y = v' y"
    using Since.prems(1) by auto
  show ?case using Since.prems(2) Since.hyps(1)[OF a] Since.hyps(2)[OF b] by auto
next
  case (Until α I β)
  have a: "∀y ∈ FV_tra α. v y = v' y" and b: "∀y ∈ FV_tra β. v y = v' y"
    using Until.prems(1) by auto
  show ?case using Until.prems(2) Until.hyps(1)[OF a] Until.hyps(2)[OF b] by auto
next
  case (NegSince α I β)
  have a: "∀y ∈ FV_tra α. v y = v' y" and b: "∀y ∈ FV_tra β. v y = v' y"
    using NegSince.prems(1) by auto
  show ?case using NegSince.prems(2) NegSince.hyps(1)[OF a] NegSince.hyps(2)[OF b] by auto
next
  case (NegUntil α I β)
  have a: "∀y ∈ FV_tra α. v y = v' y" and b: "∀y ∈ FV_tra β. v y = v' y"
    using NegUntil.prems(1) by auto
  show ?case using NegUntil.prems(2) NegUntil.hyps(1)[OF a] NegUntil.hyps(2)[OF b] by auto
qed simp_all

lemma RSS_cong:
  "(∀x ∈ FV_tra α. v x = v' x) ⟹ ((v, i) ∈ RSS π α) = ((v', i) ∈ RSS π α)"
  by (metis RSS_mono)

lemma RSS_fv_settled: "fv_settled (RSS π)"
  unfolding fv_settled_def using RSS_mono by blast

lemma ooomon_rt_cong:
  assumes "fv_settled S"
  shows "(∀x ∈ FV_tra α. v x = v' x) ⟹ ooomon_rt S π v i α = ooomon_rt S π v' i α"
proof (induct α arbitrary: v v' i)
  case (Pred r ts)
  then show ?case by simp (metis eval_trm_cong map_eq_conv)
next
  case (Equality t1 t2)
  then show ?case by (auto, (metis eval_trm_cong Un_iff)+)
next
  case (ExtendEq α x t)
  then show ?case by (auto, (metis eval_trm_cong Un_iff)+)
next
  case (FilterEq α n t1 t2)
  then show ?case by (auto, (metis eval_trm_cong Un_iff)+)
next
  case (AntiJoin α β)
  have a: "∀y ∈ FV_tra α. v y = v' y" and b: "∀y ∈ FV_tra β. v y = v' y" using AntiJoin.prems by auto
  have b': "∀y ∈ FV_tra β. v' y = v y" using b by auto
  have sβ: "((v, i) ∈ S β) = ((v', i) ∈ S β)"
    using assms b b' unfolding fv_settled_def by blast
  show ?case using AntiJoin.hyps(1)[OF a] AntiJoin.hyps(2)[OF b] sβ by simp
next
  case (NegSince α I β)
  have a: "∀y ∈ FV_tra α. v y = v' y" and b: "∀y ∈ FV_tra β. v y = v' y" using NegSince.prems by auto
  have a': "∀y ∈ FV_tra α. v' y = v y" using a by auto
  have sα: "((v, k) ∈ S α) = ((v', k) ∈ S α)" for k
    using assms a a' unfolding fv_settled_def by blast
  show ?case using NegSince.hyps(1)[OF a] NegSince.hyps(2)[OF b] sα by simp
next
  case (NegUntil α I β)
  have a: "∀y ∈ FV_tra α. v y = v' y" and b: "∀y ∈ FV_tra β. v y = v' y" using NegUntil.prems by auto
  have a': "∀y ∈ FV_tra α. v' y = v y" using a by auto
  have sα: "((v, k) ∈ S α) = ((v', k) ∈ S α)" for k
    using assms a a' unfolding fv_settled_def by blast
  show ?case using NegUntil.hyps(1)[OF a] NegUntil.hyps(2)[OF b] sα by simp
next
  case (Exists α)
  then show ?case
    by (auto simp: Ball_def fvi_Suc, smt (verit, best) nat.case_eq_if nat.collapse,
        smt (verit, best) nat.case_eq_if nat.collapse)
qed (auto 19 0 split: nat.splits)

subsection ‹The valuation-to-tuple bridge›

text ‹A tuple in the announced set comes from a valuation, and any valuation of the right free
  variables realises exactly one tuple.  Free-variable saturation makes the two readings agree,
  so tuple membership in @{const rsettled_tuples} and valuation membership in @{const RSS}
  coincide.›

lemma agree_of_map_the:
  assumes "map (the o v) xs = map (the o w) xs" "set xs ⊆ dom v" "set xs ⊆ dom w"
  shows "∀x ∈ set xs. v x = w x"
proof
  fix x assume x: "x ∈ set xs"
  then obtain n where "n < length xs" "xs ! n = x" by (auto simp: in_set_conv_nth)
  then have "the (v x) = the (w x)" using assms(1) by (metis nth_map comp_apply)
  moreover have "v x ≠ None" "w x ≠ None" using x assms(2,3) by auto
  ultimately show "v x = w x" by (metis domIff option.expand)
qed

lemma realize_tuple:
  assumes "length u = length (fv_tra α)"
  shows "∃v. map (the o v) (fv_tra α) = u ∧ FV_tra α ⊆ dom v"
proof (intro exI[of _ "[fv_tra α [↦] u]"] conjI)
  show "map (the o [fv_tra α [↦] u]) (fv_tra α) = u"
    using assms by (simp add: map_upds_map_same)
  show "FV_tra α ⊆ dom [fv_tra α [↦] u]" using assms by (simp del: length_fv_tra)
qed

lemma rsettled_tuples_RSS_iff:
  assumes "FV_tra α ⊆ dom v"
  shows "((map (the o v) (fv_tra α), i) ∈ rsettled_tuples (RSS π) α) = ((v, i) ∈ RSS π α)"
proof
  assume "(map (the o v) (fv_tra α), i) ∈ rsettled_tuples (RSS π) α"
  then obtain w where w: "map (the o v) (fv_tra α) = map (the o w) (fv_tra α)"
    "(w, i) ∈ RSS π α" "FV_tra α ⊆ dom w"
    unfolding rsettled_tuples_def by (auto simp del: set_fv_tra)
  have "∀x ∈ FV_tra α. w x = v x"
    using agree_of_map_the[OF w(1)[symmetric] w(3) assms] by blast
  then show "(v, i) ∈ RSS π α" using w(2) RSS_mono by blast
next
  assume "(v, i) ∈ RSS π α"
  then show "(map (the o v) (fv_tra α), i) ∈ rsettled_tuples (RSS π) α"
    using assms unfolding rsettled_tuples_def by blast
qed

lemma rverdicts_RSS_iff:
  assumes "FV_tra α ⊆ dom v"
  shows "((map (the o v) (fv_tra α), i) ∈ rverdicts (RSS π) π α) = ooomon_rt (RSS π) π v i α"
proof
  assume "(map (the o v) (fv_tra α), i) ∈ rverdicts (RSS π) π α"
  then obtain w where w: "map (the o v) (fv_tra α) = map (the o w) (fv_tra α)"
    "ooomon_rt (RSS π) π w i α" "FV_tra α ⊆ dom w"
    unfolding rverdicts_def by (auto simp del: set_fv_tra)
  have "∀x ∈ FV_tra α. w x = v x"
    using agree_of_map_the[OF w(1)[symmetric] w(3) assms] by blast
  then show "ooomon_rt (RSS π) π v i α"
    using w(2) ooomon_rt_cong[OF RSS_fv_settled] by (metis (mono_tags))
next
  assume "ooomon_rt (RSS π) π v i α"
  then show "(map (the o v) (fv_tra α), i) ∈ rverdicts (RSS π) π α"
    using assms unfolding rverdicts_def by blast
qed

text ‹The two readings coincide at every valuation of the free variables; the compositional
  adequacy induction over @{const wf_rstate} consumes them at each node.›

subsection ‹Per-operator compositionality of the verdict and settled sets›

lemma rverdicts_Pred: "rverdicts (RSS π) π (Pred p ts) = pred_verdicts p ts π"
  unfolding rverdicts_def pred_verdicts_def by simp

lemma rverdicts_Equality: "rverdicts (RSS π) π (Equality t1 t2) = equality_verdicts t1 t2 π"
  unfolding rverdicts_def equality_verdicts_def by simp

lemma rsettled_tuples_Equality:
  "rsettled_tuples (RSS π) (Equality t1 t2) = equality_settled t1 t2 π"
proof (intro set_eqI iffI)
  fix p :: "event_data list × nat"
  assume "p ∈ rsettled_tuples (RSS π) (Equality t1 t2)"
  then show "p ∈ equality_settled t1 t2 π"
    unfolding rsettled_tuples_def equality_settled_def by auto
next
  fix p :: "event_data list × nat"
  assume "p ∈ equality_settled t1 t2 π"
  then obtain u i where p: "p = (u, i)" and ts: "rτ π i ≠ None"
    and len: "length u = length (fv_tra (Equality t1 t2))"
    unfolding equality_settled_def by auto
  obtain v where "map (the o v) (fv_tra (Equality t1 t2)) = u"
    and "FV_tra (Equality t1 t2) ⊆ dom v" using realize_tuple[OF len] by blast
  then show "p ∈ rsettled_tuples (RSS π) (Equality t1 t2)"
    using ts p unfolding rsettled_tuples_def by auto
qed

lemma rsettled_tuples_FilterEq:
  assumes "Formula.fv_trm t1 ⊆ FV_tra α" "Formula.fv_trm t2 ⊆ FV_tra α"
  shows "rsettled_tuples (RSS π) (FilterEq α neg t1 t2) = rsettled_tuples (RSS π) α"
  unfolding rsettled_tuples_def
  using fv_tra_FilterEq[OF assms] FV_tra_FilterEq[OF assms] by simp

lemma rverdicts_FilterEq:
  assumes t1: "Formula.fv_trm t1 ⊆ FV_tra α" and t2: "Formula.fv_trm t2 ⊆ FV_tra α"
  shows "rverdicts (RSS π) π (FilterEq α neg t1 t2) = FILTER neg t1 t2 (fv_tra α) (rverdicts (RSS π) π α)"
proof (intro set_eqI iffI)
  fix x assume "x ∈ rverdicts (RSS π) π (FilterEq α neg t1 t2)"
  then obtain v i where x: "x = (map (the ∘ v) (fv_tra α), i)"
    and mon: "ooomon_rt (RSS π) π v i α"
    and pred: "(if neg then Not else id) (eval_trm v t1 = eval_trm v t2)"
    and dom: "FV_tra α ⊆ dom v"
    unfolding rverdicts_def using fv_tra_FilterEq[OF t1 t2] FV_tra_FilterEq[OF t1 t2] by auto
  have "(map (the ∘ v) (fv_tra α), i) ∈ rverdicts (RSS π) π α"
    unfolding rverdicts_def using mon dom by blast
  moreover have "(if neg then Not else id)
      (eval_trm (Map.empty(fv_tra α [↦] map (the ∘ v) (fv_tra α))) t1
       = eval_trm (Map.empty(fv_tra α [↦] map (the ∘ v) (fv_tra α))) t2)"
    using pred dom t1 t2 by (simp add: eval_trm_tuple)
  ultimately show "x ∈ FILTER neg t1 t2 (fv_tra α) (rverdicts (RSS π) π α)"
    unfolding FILTER_def cond_eq_def x by simp
next
  fix x assume "x ∈ FILTER neg t1 t2 (fv_tra α) (rverdicts (RSS π) π α)"
  then obtain u i where x: "x = (u, i)" and mem: "(u, i) ∈ rverdicts (RSS π) π α"
    and pred: "(if neg then Not else id)
       (eval_trm (Map.empty(fv_tra α [↦] u)) t1 = eval_trm (Map.empty(fv_tra α [↦] u)) t2)"
    unfolding FILTER_def cond_eq_def by auto
  from mem obtain v where u: "u = map (the ∘ v) (fv_tra α)" and mon: "ooomon_rt (RSS π) π v i α"
    and dom: "FV_tra α ⊆ dom v" unfolding rverdicts_def by auto
  have "(if neg then Not else id) (eval_trm v t1 = eval_trm v t2)"
    using pred dom t1 t2 unfolding u by (simp add: eval_trm_tuple)
  with mon dom show "x ∈ rverdicts (RSS π) π (FilterEq α neg t1 t2)"
    unfolding rverdicts_def x u using fv_tra_FilterEq[OF t1 t2] FV_tra_FilterEq[OF t1 t2] by auto
qed

lemma rverdicts_Join:
  assumes a1: "attrs (1::2) = fv_tra α" and a2: "attrs (2::2) = fv_tra β"
  shows "rverdicts (RSS π) π (Join α β) = JOIN attrs (rverdicts (RSS π) π α) (rverdicts (RSS π) π β)"
proof -
  have att: "attrs = (λk. if k = (1::2) then fv_tra α else fv_tra β)"
    by (rule ext) (metis a1 a2 not1_2_eq_2)
  show ?thesis unfolding att
  proof (rule set_eqI, rule iffI)
    fix p assume "p ∈ rverdicts (RSS π) π (Join α β)"
    then show "p ∈ JOIN (λk. if k = 1 then fv_tra α else fv_tra β) (rverdicts (RSS π) π α) (rverdicts (RSS π) π β)"
      unfolding rverdicts_def JOIN_def by (auto 0 3 simp: map_upds_map_conv)
  next
    fix p assume "p ∈ JOIN (λk. if k = 1 then fv_tra α else fv_tra β) (rverdicts (RSS π) π α) (rverdicts (RSS π) π β)"
    then obtain u i va wb where p: "p = (u, i)"
      and len: "length u = length (fv_tra (Join α β))"
      and va: "(va, i) ∈ rverdicts (RSS π) π α" and wb: "(wb, i) ∈ rverdicts (RSS π) π β"
      and Pa: "[fv_tra α [↦] va] = [fv_tra (Join α β) [↦] u] |` set (fv_tra α)"
      and Pb: "[fv_tra β [↦] wb] = [fv_tra (Join α β) [↦] u] |` set (fv_tra β)"
      unfolding JOIN_def by auto
    from va obtain va' where va_eq: "va = map (the ∘ va') (fv_tra α)"
      and mona': "ooomon_rt (RSS π) π va' i α" and doma': "FV_tra α ⊆ dom va'"
      unfolding rverdicts_def by auto
    from wb obtain wb' where wb_eq: "wb = map (the ∘ wb') (fv_tra β)"
      and monb': "ooomon_rt (RSS π) π wb' i β" and domb': "FV_tra β ⊆ dom wb'"
      unfolding rverdicts_def by auto
    let ?v = "[fv_tra (Join α β) [↦] u]"
    have u_eq: "map (the ∘ ?v) (fv_tra (Join α β)) = u" using len by (simp add: map_upds_map_same)
    have dom: "FV_tra (Join α β) ⊆ dom ?v" using len by auto
    have mona: "ooomon_rt (RSS π) π ?v i α"
      using mona' Pa va_eq doma'
      by (smt (verit, ccfv_SIG) comp_apply domD ooomon_rt_cong[OF RSS_fv_settled] option.sel
          restrict_in set_fv_tra subsetD map_upds_map_conv)
    have monb: "ooomon_rt (RSS π) π ?v i β"
      using monb' Pb wb_eq domb'
      by (smt (verit, ccfv_SIG) comp_apply domD ooomon_rt_cong[OF RSS_fv_settled] option.sel
          restrict_in set_fv_tra subsetD map_upds_map_conv)
    show "p ∈ rverdicts (RSS π) π (Join α β)"
      unfolding rverdicts_def p using u_eq mona monb dom
      by (metis (mono_tags, lifting) mem_Collect_eq ooomon_rt.simps(6))
  qed
qed

lemma rsettled_tuples_Join:
  assumes a1: "attrs (1::2) = fv_tra α" and a2: "attrs (2::2) = fv_tra β"
  shows "rsettled_tuples (RSS π) (Join α β) = JOIN attrs (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β)"
proof -
  have att: "attrs = (λk. if k = (1::2) then fv_tra α else fv_tra β)"
    by (rule ext) (metis a1 a2 not1_2_eq_2)
  show ?thesis unfolding att
  proof (rule set_eqI, rule iffI)
    fix p assume "p ∈ rsettled_tuples (RSS π) (Join α β)"
    then show "p ∈ JOIN (λk. if k = 1 then fv_tra α else fv_tra β) (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β)"
      unfolding rsettled_tuples_def JOIN_def by (auto 0 3 simp: map_upds_map_conv)
  next
    fix p assume "p ∈ JOIN (λk. if k = 1 then fv_tra α else fv_tra β) (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β)"
    then obtain u i va wb where p: "p = (u, i)"
      and len: "length u = length (fv_tra (Join α β))"
      and va: "(va, i) ∈ rsettled_tuples (RSS π) α" and wb: "(wb, i) ∈ rsettled_tuples (RSS π) β"
      and Pa: "[fv_tra α [↦] va] = [fv_tra (Join α β) [↦] u] |` set (fv_tra α)"
      and Pb: "[fv_tra β [↦] wb] = [fv_tra (Join α β) [↦] u] |` set (fv_tra β)"
      unfolding JOIN_def by auto
    from va obtain va' where va_eq: "va = map (the ∘ va') (fv_tra α)"
      and mona': "(va', i) ∈ RSS π α" and doma': "FV_tra α ⊆ dom va'"
      unfolding rsettled_tuples_def by auto
    from wb obtain wb' where wb_eq: "wb = map (the ∘ wb') (fv_tra β)"
      and monb': "(wb', i) ∈ RSS π β" and domb': "FV_tra β ⊆ dom wb'"
      unfolding rsettled_tuples_def by auto
    let ?v = "[fv_tra (Join α β) [↦] u]"
    have u_eq: "map (the ∘ ?v) (fv_tra (Join α β)) = u" using len by (simp add: map_upds_map_same)
    have dom: "FV_tra (Join α β) ⊆ dom ?v" using len by auto
    have mona: "(?v, i) ∈ RSS π α"
      using mona' Pa va_eq doma'
      by (smt (verit, ccfv_SIG) comp_apply domD RSS_cong option.sel
          restrict_in set_fv_tra subsetD map_upds_map_conv)
    have monb: "(?v, i) ∈ RSS π β"
      using monb' Pb wb_eq domb'
      by (smt (verit, ccfv_SIG) comp_apply domD RSS_cong option.sel
          restrict_in set_fv_tra subsetD map_upds_map_conv)
    show "p ∈ rsettled_tuples (RSS π) (Join α β)"
      unfolding rsettled_tuples_def p using u_eq mona monb dom
      by (metis (mono_tags, lifting) mem_Collect_eq RSS.simps(6) IntI)
  qed
qed

lemma rverdicts_AntiJoin:
  assumes fv: "FV_tra β ⊆ FV_tra α" and proj: "proj = perm_tuple (fv_tra α) (fv_tra β)"
  shows "rverdicts (RSS π) π (AntiJoin α β) =
    VVA (rverdicts (RSS π) π α) (rverdicts (RSS π) π β) (rsettled_tuples (RSS π) β) proj"
proof -
  have fva: "fv_tra (AntiJoin α β) = fv_tra α"
    using sane_union_absorb[OF fv distinct_fv_tra] by simp
  have fvsub: "set (fv_tra β) ⊆ set (fv_tra α)" using fv by simp
  show ?thesis
  proof (intro set_eqI iffI)
    fix p assume "p ∈ rverdicts (RSS π) π (AntiJoin α β)"
    then obtain v i where p: "p = (map (the ∘ v) (fv_tra α), i)"
      and monα: "ooomon_rt (RSS π) π v i α" and nmonβ: "¬ ooomon_rt (RSS π) π v i β"
      and sβ: "(v, i) ∈ RSS π β" and dom: "FV_tra α ⊆ dom v"
      unfolding rverdicts_def using fva by (auto simp del: set_fv_tra)
    have domβ: "FV_tra β ⊆ dom v" using dom fv by blast
    have projeq: "proj (map (the ∘ v) (fv_tra α)) = map (the ∘ v) (fv_tra β)"
      unfolding proj by (rule perm_tuple_restrict[OF fvsub])
    have mα: "(map (the ∘ v) (fv_tra α), i) ∈ rverdicts (RSS π) π α"
      using monα by (simp add: rverdicts_RSS_iff[OF dom])
    have mβ: "(map (the ∘ v) (fv_tra β), i) ∉ rverdicts (RSS π) π β"
      using nmonβ by (simp add: rverdicts_RSS_iff[OF domβ])
    have sβ': "(map (the ∘ v) (fv_tra β), i) ∈ rsettled_tuples (RSS π) β"
      using sβ by (simp add: rsettled_tuples_RSS_iff[OF domβ])
    show "p ∈ VVA (rverdicts (RSS π) π α) (rverdicts (RSS π) π β) (rsettled_tuples (RSS π) β) proj"
      unfolding VVA_def ANTIJOIN_alt p using mα mβ sβ' projeq by auto
  next
    fix p assume "p ∈ VVA (rverdicts (RSS π) π α) (rverdicts (RSS π) π β) (rsettled_tuples (RSS π) β) proj"
    then obtain t i where p: "p = (t, i)" and tα: "(t, i) ∈ rverdicts (RSS π) π α"
      and tβ: "(proj t, i) ∉ rverdicts (RSS π) π β"
      and tsβ: "(proj t, i) ∈ rsettled_tuples (RSS π) β"
      unfolding VVA_def ANTIJOIN_alt by auto
    from tα obtain v where tv: "t = map (the ∘ v) (fv_tra α)"
      and monα: "ooomon_rt (RSS π) π v i α" and dom: "FV_tra α ⊆ dom v"
      unfolding rverdicts_def by auto
    have domβ: "FV_tra β ⊆ dom v" using dom fv by blast
    have projeq: "proj t = map (the ∘ v) (fv_tra β)"
      unfolding proj tv by (rule perm_tuple_restrict[OF fvsub])
    have nmonβ: "¬ ooomon_rt (RSS π) π v i β"
      using tβ projeq by (simp add: rverdicts_RSS_iff[OF domβ])
    have sβ: "(v, i) ∈ RSS π β"
      using tsβ projeq by (simp add: rsettled_tuples_RSS_iff[OF domβ])
    show "p ∈ rverdicts (RSS π) π (AntiJoin α β)"
      unfolding rverdicts_def p tv using fva monα nmonβ sβ dom by (auto simp del: set_fv_tra)
  qed
qed

lemma rsettled_tuples_AntiJoin:
  assumes fv: "FV_tra β ⊆ FV_tra α" and proj: "proj = perm_tuple (fv_tra α) (fv_tra β)"
  shows "rsettled_tuples (RSS π) (AntiJoin α β) =
    SSA (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β) proj"
proof -
  have fva: "fv_tra (AntiJoin α β) = fv_tra α"
    using sane_union_absorb[OF fv distinct_fv_tra] by simp
  have fvsub: "set (fv_tra β) ⊆ set (fv_tra α)" using fv by simp
  show ?thesis
  proof (intro set_eqI iffI)
    fix p assume "p ∈ rsettled_tuples (RSS π) (AntiJoin α β)"
    then obtain v i where p: "p = (map (the ∘ v) (fv_tra α), i)"
      and sα: "(v, i) ∈ RSS π α" and sβ: "(v, i) ∈ RSS π β" and dom: "FV_tra α ⊆ dom v"
      unfolding rsettled_tuples_def using fva by (auto simp del: set_fv_tra)
    have domβ: "FV_tra β ⊆ dom v" using dom fv by blast
    have projeq: "proj (map (the ∘ v) (fv_tra α)) = map (the ∘ v) (fv_tra β)"
      unfolding proj by (rule perm_tuple_restrict[OF fvsub])
    have mα: "(map (the ∘ v) (fv_tra α), i) ∈ rsettled_tuples (RSS π) α"
      using sα by (simp add: rsettled_tuples_RSS_iff[OF dom])
    have mβ: "(map (the ∘ v) (fv_tra β), i) ∈ rsettled_tuples (RSS π) β"
      using sβ by (simp add: rsettled_tuples_RSS_iff[OF domβ])
    show "p ∈ SSA (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β) proj"
      unfolding SSA_def p using mα mβ projeq by auto
  next
    fix p assume "p ∈ SSA (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β) proj"
    then obtain t i where p: "p = (t, i)" and tα: "(t, i) ∈ rsettled_tuples (RSS π) α"
      and tsβ: "(proj t, i) ∈ rsettled_tuples (RSS π) β"
      unfolding SSA_def by auto
    from tα obtain v where tv: "t = map (the ∘ v) (fv_tra α)" and sα: "(v, i) ∈ RSS π α"
      and dom: "FV_tra α ⊆ dom v" unfolding rsettled_tuples_def by auto
    have domβ: "FV_tra β ⊆ dom v" using dom fv by blast
    have projeq: "proj t = map (the ∘ v) (fv_tra β)"
      unfolding proj tv by (rule perm_tuple_restrict[OF fvsub])
    have sβ: "(v, i) ∈ RSS π β"
      using tsβ projeq by (simp add: rsettled_tuples_RSS_iff[OF domβ])
    show "p ∈ rsettled_tuples (RSS π) (AntiJoin α β)"
      unfolding rsettled_tuples_def p tv using fva sα sβ dom by (auto simp del: set_fv_tra)
  qed
qed

lemma rverdicts_Union:
  assumes fveq: "FV_tra α = FV_tra β"
    and a1: "attrs (1::2) = fv_tra α" and a2: "attrs (2::2) = fv_tra β"
  shows "rverdicts (RSS π) π (Union α β) = UNION attrs (rverdicts (RSS π) π α) (rverdicts (RSS π) π β)"
proof -
  have att: "attrs = (λk. if k = (1::2) then fv_tra α else fv_tra β)"
    by (rule ext) (metis a1 a2 not1_2_eq_2)
  have fvU: "fv_tra (Union α β) = fv_tra α"
    using fveq by (simp add: sane_union_absorb)
  show ?thesis unfolding att rverdicts_def UNION_def fvU
    using fveq by (auto simp: map_prod_def split_beta image_iff perm_tuple_map) (metis fveq perm_tuple_map)
qed

lemma rsettled_tuples_Union:
  assumes fveq: "FV_tra α = FV_tra β"
    and a1: "attrs (1::2) = fv_tra α" and a2: "attrs (2::2) = fv_tra β"
  shows "rsettled_tuples (RSS π) (Union α β) =
    SSU (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β) attrs"
proof -
  have fvU: "fv_tra (Union α β) = fv_tra α"
    using fveq by (simp add: sane_union_absorb)
  have fvsub: "set (fv_tra β) ⊆ set (fv_tra α)" using fveq by simp
  have projeq: "⋀v. perm_tuple (attrs 1) (attrs 2) (map (the ∘ v) (fv_tra α)) = map (the ∘ v) (fv_tra β)"
    unfolding a1 a2 by (rule perm_tuple_restrict[OF fvsub])
  show ?thesis
  proof (intro set_eqI iffI)
    fix p assume "p ∈ rsettled_tuples (RSS π) (Union α β)"
    then obtain v i where p: "p = (map (the ∘ v) (fv_tra α), i)"
      and sα: "(v, i) ∈ RSS π α" and sβ: "(v, i) ∈ RSS π β" and dom: "FV_tra α ⊆ dom v"
      unfolding rsettled_tuples_def using fvU by (auto simp del: set_fv_tra)
    have domβ: "FV_tra β ⊆ dom v" using dom fveq by blast
    have mα: "(map (the ∘ v) (fv_tra α), i) ∈ rsettled_tuples (RSS π) α"
      using sα by (simp add: rsettled_tuples_RSS_iff[OF dom])
    have mβ: "(map (the ∘ v) (fv_tra β), i) ∈ rsettled_tuples (RSS π) β"
      using sβ by (simp add: rsettled_tuples_RSS_iff[OF domβ])
    show "p ∈ SSU (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β) attrs"
      unfolding SSU_def p using mα mβ projeq[of v] by auto
  next
    fix p assume "p ∈ SSU (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β) attrs"
    then obtain t i where p: "p = (t, i)" and tα: "(t, i) ∈ rsettled_tuples (RSS π) α"
      and tsβ: "(perm_tuple (attrs 1) (attrs 2) t, i) ∈ rsettled_tuples (RSS π) β"
      unfolding SSU_def by auto
    from tα obtain v where tv: "t = map (the ∘ v) (fv_tra α)" and sα: "(v, i) ∈ RSS π α"
      and dom: "FV_tra α ⊆ dom v" unfolding rsettled_tuples_def by auto
    have domβ: "FV_tra β ⊆ dom v" using dom fveq by blast
    have sβ: "(v, i) ∈ RSS π β"
      using tsβ projeq[of v] tv by (simp add: rsettled_tuples_RSS_iff[OF domβ])
    show "p ∈ rsettled_tuples (RSS π) (Union α β)"
      unfolding rsettled_tuples_def p tv using fvU sα sβ dom by (auto simp del: set_fv_tra)
  qed
qed

lemma rverdicts_ExtendEq:
  assumes fvt: "Formula.fv_trm t ⊆ FV_tra α"
  shows "rverdicts (RSS π) π (ExtendEq α x t)
       = EXTEND (fv_tra (ExtendEq α x t)) (fv_tra α) x t (rverdicts (RSS π) π α)"
proof -
  have OA: "set (fv_tra (ExtendEq α x t)) = insert x (FV_tra α)"
    by (rule fv_tra_ExtendEq_set[OF fvt])
  show ?thesis
  proof (intro set_eqI iffI)
    fix p assume "p ∈ rverdicts (RSS π) π (ExtendEq α x t)"
    then obtain v i where p: "p = (map (the ∘ v) (fv_tra (ExtendEq α x t)), i)"
      and mon: "ooomon_rt (RSS π) π v i α" and ext: "the (v x) = eval_trm v t"
      and dom: "insert x (FV_tra α) ⊆ dom v"
      unfolding rverdicts_def using OA by auto
    have subv: "FV_tra α ⊆ dom v" using dom by auto
    define w where "w = map (the ∘ v) (fv_tra α)"
    have wmem: "(w, i) ∈ rverdicts (RSS π) π α" unfolding rverdicts_def w_def using mon subv by auto
    have recon: "(Map.empty(fv_tra α [↦] w)) a = v a" if "a ∈ FV_tra α" for a
      unfolding w_def by (rule recon_valuation[OF subv that])
    have evalm: "eval_trm (Map.empty(fv_tra α [↦] w)) t = eval_trm v t"
      unfolding w_def by (rule eval_trm_tuple[OF fvt subv])
    have ok: "ext_ok (fv_tra α) x t w"
    proof (cases "x ∈ FV_tra α")
      case True
      have "(Map.empty(fv_tra α [↦] w)) x = v x" using recon True by simp
      also have "… = Some (the (v x))" using dom by (metis domIff insertI1 option.collapse subsetD)
      also have "… = Some (eval_trm (Map.empty(fv_tra α [↦] w)) t)" using ext evalm by simp
      finally show ?thesis unfolding ext_ok_def by simp
    next
      case False then show ?thesis unfolding ext_ok_def by simp
    qed
    have m'v: "((Map.empty(fv_tra α [↦] w))(x ↦ eval_trm (Map.empty(fv_tra α [↦] w)) t)) a = v a"
      if a: "a ∈ insert x (FV_tra α)" for a
    proof (cases "a = x")
      case True
      have "((Map.empty(fv_tra α [↦] w))(x ↦ eval_trm (Map.empty(fv_tra α [↦] w)) t)) x
          = Some (eval_trm (Map.empty(fv_tra α [↦] w)) t)" by simp
      also have "… = Some (the (v x))" using evalm ext by simp
      also have "… = v x" using dom by (metis domIff insertI1 option.collapse subsetD)
      finally show ?thesis using True by simp
    next
      case False with a have "a ∈ FV_tra α" by simp
      then show ?thesis using recon False by simp
    qed
    have tupF: "ext_tuple (fv_tra α) (fv_tra (ExtendEq α x t)) x t w = map (the ∘ v) (fv_tra (ExtendEq α x t))"
      unfolding ext_tuple_def
    proof (intro list.map_cong0)
      fix a assume "a ∈ set (fv_tra (ExtendEq α x t))"
      then have "a ∈ insert x (FV_tra α)" using fvt by auto
      then show "(the ∘ ((Map.empty(fv_tra α [↦] w))(x ↦ eval_trm (Map.empty(fv_tra α [↦] w)) t))) a = (the ∘ v) a"
        using m'v by (simp add: comp_def)
    qed
    have pe: "p = (ext_tuple (fv_tra α) (fv_tra (ExtendEq α x t)) x t w, i)" using p tupF by simp
    show "p ∈ EXTEND (fv_tra (ExtendEq α x t)) (fv_tra α) x t (rverdicts (RSS π) π α)"
      unfolding EXTEND_def using wmem ok pe by auto
  next
    fix p assume "p ∈ EXTEND (fv_tra (ExtendEq α x t)) (fv_tra α) x t (rverdicts (RSS π) π α)"
    then obtain w i where p: "p = (ext_tuple (fv_tra α) (fv_tra (ExtendEq α x t)) x t w, i)"
      and wmem: "(w, i) ∈ rverdicts (RSS π) π α" and ok: "ext_ok (fv_tra α) x t w"
      unfolding EXTEND_def by auto
    from wmem obtain v' where wv: "w = map (the ∘ v') (fv_tra α)" and mon: "ooomon_rt (RSS π) π v' i α"
      and dom': "FV_tra α ⊆ dom v'" unfolding rverdicts_def by auto
    have recon: "(Map.empty(fv_tra α [↦] w)) a = v' a" if "a ∈ FV_tra α" for a
      unfolding wv by (rule recon_valuation[OF dom' that])
    have lw: "length w = length (fv_tra α)" by (simp add: wv)
    have domm: "dom (Map.empty(fv_tra α [↦] w)) = FV_tra α" using lw by simp
    have evalm: "eval_trm ((Map.empty(fv_tra α [↦] w))(x ↦ eval_trm (Map.empty(fv_tra α [↦] w)) t)) t
               = eval_trm (Map.empty(fv_tra α [↦] w)) t"
    proof (rule eval_trm_cong, rule ballI)
      fix y assume "y ∈ fv_trm t"
      with fvt have "y ∈ FV_tra α" by auto
      then show "((Map.empty(fv_tra α [↦] w))(x ↦ eval_trm (Map.empty(fv_tra α [↦] w)) t)) y
               = (Map.empty(fv_tra α [↦] w)) y"
        using ok unfolding ext_ok_def by auto
    qed
    have monm: "ooomon_rt (RSS π) π ((Map.empty(fv_tra α [↦] w))(x ↦ eval_trm (Map.empty(fv_tra α [↦] w)) t)) i α"
    proof -
      have "ooomon_rt (RSS π) π ((Map.empty(fv_tra α [↦] w))(x ↦ eval_trm (Map.empty(fv_tra α [↦] w)) t)) i α
          = ooomon_rt (RSS π) π v' i α"
      proof (rule ooomon_rt_cong[OF RSS_fv_settled], rule ballI)
        fix a assume a: "a ∈ FV_tra α"
        show "((Map.empty(fv_tra α [↦] w))(x ↦ eval_trm (Map.empty(fv_tra α [↦] w)) t)) a = v' a"
        proof (cases "a = x")
          case True
          have "(Map.empty(fv_tra α [↦] w)) x = Some (eval_trm (Map.empty(fv_tra α [↦] w)) t)"
            using ok a True unfolding ext_ok_def by auto
          then show ?thesis using recon a True by simp
        next
          case False then show ?thesis using recon a by simp
        qed
      qed
      with mon show ?thesis by simp
    qed
    have extm: "the (((Map.empty(fv_tra α [↦] w))(x ↦ eval_trm (Map.empty(fv_tra α [↦] w)) t)) x)
              = eval_trm ((Map.empty(fv_tra α [↦] w))(x ↦ eval_trm (Map.empty(fv_tra α [↦] w)) t)) t"
      using evalm by simp
    have domm': "insert x (FV_tra α) ⊆ dom ((Map.empty(fv_tra α [↦] w))(x ↦ eval_trm (Map.empty(fv_tra α [↦] w)) t))"
      using domm by auto
    have tuple: "map (the ∘ ((Map.empty(fv_tra α [↦] w))(x ↦ eval_trm (Map.empty(fv_tra α [↦] w)) t))) (fv_tra (ExtendEq α x t))
               = ext_tuple (fv_tra α) (fv_tra (ExtendEq α x t)) x t w"
      by (simp add: ext_tuple_def)
    have "(ext_tuple (fv_tra α) (fv_tra (ExtendEq α x t)) x t w, i) ∈ rverdicts (RSS π) π (ExtendEq α x t)"
      unfolding rverdicts_def using monm extm domm' OA tuple
      by (metis (mono_tags, lifting) mem_Collect_eq ooomon_rt.simps(2))
    then show "p ∈ rverdicts (RSS π) π (ExtendEq α x t)" using p by simp
  qed
qed

lemma rsettled_tuples_ExtendEq:
  assumes fvt: "Formula.fv_trm t ⊆ FV_tra α"
  shows "rsettled_tuples (RSS π) (ExtendEq α x t)
       = EXTEND (fv_tra (ExtendEq α x t)) (fv_tra α) x t (rsettled_tuples (RSS π) α)"
proof -
  have OA: "set (fv_tra (ExtendEq α x t)) = insert x (FV_tra α)"
    by (rule fv_tra_ExtendEq_set[OF fvt])
  show ?thesis
  proof (intro set_eqI iffI)
    fix p assume "p ∈ rsettled_tuples (RSS π) (ExtendEq α x t)"
    then obtain v i where p: "p = (map (the ∘ v) (fv_tra (ExtendEq α x t)), i)"
      and mon: "(v, i) ∈ RSS π α" and ext: "the (v x) = eval_trm v t"
      and dom: "insert x (FV_tra α) ⊆ dom v"
      unfolding rsettled_tuples_def using OA by auto
    have subv: "FV_tra α ⊆ dom v" using dom by auto
    define w where "w = map (the ∘ v) (fv_tra α)"
    have wmem: "(w, i) ∈ rsettled_tuples (RSS π) α" unfolding rsettled_tuples_def w_def using mon subv by auto
    have recon: "(Map.empty(fv_tra α [↦] w)) a = v a" if "a ∈ FV_tra α" for a
      unfolding w_def by (rule recon_valuation[OF subv that])
    have evalm: "eval_trm (Map.empty(fv_tra α [↦] w)) t = eval_trm v t"
      unfolding w_def by (rule eval_trm_tuple[OF fvt subv])
    have ok: "ext_ok (fv_tra α) x t w"
    proof (cases "x ∈ FV_tra α")
      case True
      have "(Map.empty(fv_tra α [↦] w)) x = v x" using recon True by simp
      also have "… = Some (the (v x))" using dom by (metis domIff insertI1 option.collapse subsetD)
      also have "… = Some (eval_trm (Map.empty(fv_tra α [↦] w)) t)" using ext evalm by simp
      finally show ?thesis unfolding ext_ok_def by simp
    next
      case False then show ?thesis unfolding ext_ok_def by simp
    qed
    have m'v: "((Map.empty(fv_tra α [↦] w))(x ↦ eval_trm (Map.empty(fv_tra α [↦] w)) t)) a = v a"
      if a: "a ∈ insert x (FV_tra α)" for a
    proof (cases "a = x")
      case True
      have "((Map.empty(fv_tra α [↦] w))(x ↦ eval_trm (Map.empty(fv_tra α [↦] w)) t)) x
          = Some (eval_trm (Map.empty(fv_tra α [↦] w)) t)" by simp
      also have "… = Some (the (v x))" using evalm ext by simp
      also have "… = v x" using dom by (metis domIff insertI1 option.collapse subsetD)
      finally show ?thesis using True by simp
    next
      case False with a have "a ∈ FV_tra α" by simp
      then show ?thesis using recon False by simp
    qed
    have tupF: "ext_tuple (fv_tra α) (fv_tra (ExtendEq α x t)) x t w = map (the ∘ v) (fv_tra (ExtendEq α x t))"
      unfolding ext_tuple_def
    proof (intro list.map_cong0)
      fix a assume "a ∈ set (fv_tra (ExtendEq α x t))"
      then have "a ∈ insert x (FV_tra α)" using fvt by auto
      then show "(the ∘ ((Map.empty(fv_tra α [↦] w))(x ↦ eval_trm (Map.empty(fv_tra α [↦] w)) t))) a = (the ∘ v) a"
        using m'v by (simp add: comp_def)
    qed
    have pe: "p = (ext_tuple (fv_tra α) (fv_tra (ExtendEq α x t)) x t w, i)" using p tupF by simp
    show "p ∈ EXTEND (fv_tra (ExtendEq α x t)) (fv_tra α) x t (rsettled_tuples (RSS π) α)"
      unfolding EXTEND_def using wmem ok pe by auto
  next
    fix p assume "p ∈ EXTEND (fv_tra (ExtendEq α x t)) (fv_tra α) x t (rsettled_tuples (RSS π) α)"
    then obtain w i where p: "p = (ext_tuple (fv_tra α) (fv_tra (ExtendEq α x t)) x t w, i)"
      and wmem: "(w, i) ∈ rsettled_tuples (RSS π) α" and ok: "ext_ok (fv_tra α) x t w"
      unfolding EXTEND_def by auto
    from wmem obtain v' where wv: "w = map (the ∘ v') (fv_tra α)" and mon: "(v', i) ∈ RSS π α"
      and dom': "FV_tra α ⊆ dom v'" unfolding rsettled_tuples_def by auto
    have recon: "(Map.empty(fv_tra α [↦] w)) a = v' a" if "a ∈ FV_tra α" for a
      unfolding wv by (rule recon_valuation[OF dom' that])
    have lw: "length w = length (fv_tra α)" by (simp add: wv)
    have domm: "dom (Map.empty(fv_tra α [↦] w)) = FV_tra α" using lw by simp
    have evalm: "eval_trm ((Map.empty(fv_tra α [↦] w))(x ↦ eval_trm (Map.empty(fv_tra α [↦] w)) t)) t
               = eval_trm (Map.empty(fv_tra α [↦] w)) t"
    proof (rule eval_trm_cong, rule ballI)
      fix y assume "y ∈ fv_trm t"
      with fvt have "y ∈ FV_tra α" by auto
      then show "((Map.empty(fv_tra α [↦] w))(x ↦ eval_trm (Map.empty(fv_tra α [↦] w)) t)) y
               = (Map.empty(fv_tra α [↦] w)) y"
        using ok unfolding ext_ok_def by auto
    qed
    have monm: "((Map.empty(fv_tra α [↦] w))(x ↦ eval_trm (Map.empty(fv_tra α [↦] w)) t), i) ∈ RSS π α"
    proof -
      have "(((Map.empty(fv_tra α [↦] w))(x ↦ eval_trm (Map.empty(fv_tra α [↦] w)) t), i) ∈ RSS π α)
          = ((v', i) ∈ RSS π α)"
      proof (rule RSS_cong, rule ballI)
        fix a assume a: "a ∈ FV_tra α"
        show "((Map.empty(fv_tra α [↦] w))(x ↦ eval_trm (Map.empty(fv_tra α [↦] w)) t)) a = v' a"
        proof (cases "a = x")
          case True
          have "(Map.empty(fv_tra α [↦] w)) x = Some (eval_trm (Map.empty(fv_tra α [↦] w)) t)"
            using ok a True unfolding ext_ok_def by auto
          then show ?thesis using recon a True by simp
        next
          case False then show ?thesis using recon a by simp
        qed
      qed
      with mon show ?thesis by simp
    qed
    have extm: "the (((Map.empty(fv_tra α [↦] w))(x ↦ eval_trm (Map.empty(fv_tra α [↦] w)) t)) x)
              = eval_trm ((Map.empty(fv_tra α [↦] w))(x ↦ eval_trm (Map.empty(fv_tra α [↦] w)) t)) t"
      using evalm by simp
    have domm': "insert x (FV_tra α) ⊆ dom ((Map.empty(fv_tra α [↦] w))(x ↦ eval_trm (Map.empty(fv_tra α [↦] w)) t))"
      using domm by auto
    have tuple: "map (the ∘ ((Map.empty(fv_tra α [↦] w))(x ↦ eval_trm (Map.empty(fv_tra α [↦] w)) t))) (fv_tra (ExtendEq α x t))
               = ext_tuple (fv_tra α) (fv_tra (ExtendEq α x t)) x t w"
      by (simp add: ext_tuple_def)
    let ?M = "(Map.empty(fv_tra α [↦] w))(x ↦ eval_trm (Map.empty(fv_tra α [↦] w)) t)"
    have mM: "(?M, i) ∈ RSS π (ExtendEq α x t)" using monm extm by simp
    have domM: "FV_tra (ExtendEq α x t) ⊆ dom ?M" using domm' OA by (simp del: set_fv_tra)
    have tupM: "ext_tuple (fv_tra α) (fv_tra (ExtendEq α x t)) x t w = map (the ∘ ?M) (fv_tra (ExtendEq α x t))"
      using tuple by simp
    have "(ext_tuple (fv_tra α) (fv_tra (ExtendEq α x t)) x t w, i) ∈ rsettled_tuples (RSS π) (ExtendEq α x t)"
      unfolding rsettled_tuples_def using mM domM tupM by blast
    then show "p ∈ rsettled_tuples (RSS π) (ExtendEq α x t)" using p by simp
  qed
qed

lemma rverdicts_Exists:
  "rverdicts (RSS π) π (Exists α) = EXISTS (fv_tra α) (rverdicts (RSS π) π α)"
proof (rule set_eqI, rule iffI)
  fix p
  assume "p ∈ rverdicts (RSS π) π (Exists α)"
  then obtain v i where p: "p = (map (the ∘ v) (fv_tra (Exists α)), i)"
    and mon0: "ooomon_rt (RSS π) π v i (Exists α)"
    and dom: "FV_tra (Exists α) ⊆ dom v"
    unfolding rverdicts_def by auto
  from mon0 obtain z where mon: "ooomon_rt (RSS π) π (case_nat (Some z) v) i α" by auto
  let ?w = "case_nat (Some z) v"
  have dom_w: "FV_tra α ⊆ dom ?w"
    using dom by (auto simp: fvi_Suc subset_eq domIff split: nat.splits)
  have pre: "(map (the ∘ ?w) (fv_tra α), i) ∈ rverdicts (RSS π) π α"
    unfolding rverdicts_def using mon dom_w by blast
  have tuple: "perm_tuple (fv_tra α) (filter (λx. x ≠ 0) (fv_tra α)) (map (the ∘ ?w) (fv_tra α))
             = map (the ∘ v) (fv_tra (Exists α))"
    using exists_tuple[of α ?w] by (simp add: comp_def)
  show "p ∈ EXISTS (fv_tra α) (rverdicts (RSS π) π α)" unfolding EXISTS_def
  proof (rule image_eqI[OF _ pre])
    show "p = map_prod (perm_tuple (fv_tra α) (filter (λx. x ≠ 0) (fv_tra α))) id (map (the ∘ ?w) (fv_tra α), i)"
      using p tuple by auto
  qed
next
  fix p
  assume "p ∈ EXISTS (fv_tra α) (rverdicts (RSS π) π α)"
  then obtain q where q: "q ∈ rverdicts (RSS π) π α"
    and pq: "p = map_prod (perm_tuple (fv_tra α) (filter (λx. x ≠ 0) (fv_tra α))) id q"
    unfolding EXISTS_def by auto
  from q obtain v i where q_eq: "q = (map (the ∘ v) (fv_tra α), i)"
    and mon: "ooomon_rt (RSS π) π v i α" and dom: "FV_tra α ⊆ dom v"
    unfolding rverdicts_def by auto
  let ?v' = "λn. v (Suc n)"
  have tuple: "perm_tuple (fv_tra α) (filter (λx. x ≠ 0) (fv_tra α)) (map (the ∘ v) (fv_tra α))
             = map (the ∘ ?v') (fv_tra (Exists α))"
    using exists_tuple[of α v] by (simp add: comp_def)
  have p: "p = (map (the ∘ ?v') (fv_tra (Exists α)), i)"
    using pq q_eq by (metis q_eq pq tuple map_prod_simp id_def)
  have dom': "FV_tra (Exists α) ⊆ dom ?v'"
    using dom by (auto simp: fvi_Suc subset_eq domIff)
  have mon': "ooomon_rt (RSS π) π (case_nat (Some (the (v 0))) ?v') i α"
    using mon dom by (smt (verit) domIff nat.case_eq_if nat.collapse ooomon_rt_cong[OF RSS_fv_settled]
        option.collapse set_fv_tra subset_eq)
  have monE: "ooomon_rt (RSS π) π ?v' i (Exists α)"
    using mon' by auto
  show "p ∈ rverdicts (RSS π) π (Exists α)"
    unfolding rverdicts_def using monE dom' p by blast
qed

lemma rsettled_tuples_Pred:
  assumes vc: "∀t ∈ set ts. Formula.is_Const t ∨ Formula.is_Var t"
  shows "rsettled_tuples (RSS π) (Pred p ts) = pred_settled p ts π"
proof (intro set_eqI iffI)
  have vc': "∀t ∈ set ts. trm.is_Var t ∨ trm.is_Const t" using vc by blast
  have fvname: "FV_tra (Pred STR '''' ts) = FV_tra (Pred p ts)" by simp
  fix q assume "q ∈ rsettled_tuples (RSS π) (Pred p ts)"
  then obtain v i where q: "q = (map (the ∘ v) (fv_tra (Pred p ts)), i)"
    and mem: "((p, map (eval_trm v) ts), i) ∈ rsettled π"
    and dom: "FV_tra (Pred p ts) ⊆ dom v"
    unfolding rsettled_tuples_def by auto
  have "Monitor.match ts (map (eval_trm v) ts) ≠ None"
  proof
    assume n: "Monitor.match ts (map (eval_trm v) ts) = None"
    have "∀f. FV_tra (Pred STR '''' ts) ⊆ dom f ⟶ map (eval_trm f) ts ≠ map (eval_trm v) ts"
      using match_NoneD[OF n vc'] by simp
    then show False using dom fvname by auto
  qed
  then obtain f where mf: "Monitor.match ts (map (eval_trm v) ts) = Some f" by auto
  have sd: "dom f = FV_tra (Pred p ts)" "map (eval_trm f) ts = map (eval_trm v) ts"
    using match_SomeD[OF mf vc'] fvname by auto
  have tvar: "trm.Var x ∈ set ts" if "x ∈ FV_tra (Pred p ts)" for x
  proof -
    from that obtain t where "t ∈ set ts" "x ∈ fv_trm t" by (auto simp: fv_tra_def)
    with vc' show ?thesis by (cases t) auto
  qed
  have fvfeq: "map (the ∘ f) (fv_tra (Pred p ts)) = map (the ∘ v) (fv_tra (Pred p ts))"
  proof (intro map_cong refl)
    fix x assume "x ∈ set (fv_tra (Pred p ts))"
    then have xf: "x ∈ FV_tra (Pred p ts)" by simp
    have "trm.Var x ∈ set ts" by (rule tvar[OF xf])
    then have "eval_trm f (trm.Var x) = eval_trm v (trm.Var x)" using sd(2) by (metis map_eq_conv)
    then show "(the ∘ f) x = (the ∘ v) x" by (simp add: comp_def)
  qed
  show "q ∈ pred_settled p ts π"
    unfolding pred_settled_def q using mem mf fvfeq by auto
next
  have vc': "∀t ∈ set ts. trm.is_Var t ∨ trm.is_Const t" using vc by blast
  have fvname: "FV_tra (Pred STR '''' ts) = FV_tra (Pred p ts)" by simp
  fix q assume "q ∈ pred_settled p ts π"
  then obtain u i w f where q: "q = (u, i)" and mem: "((p, w), i) ∈ rsettled π"
    and mf: "Monitor.match ts w = Some f" and u: "u = map (the ∘ f) (fv_tra (Pred p ts))"
    unfolding pred_settled_def by auto
  have sd: "dom f = FV_tra (Pred p ts)" "map (eval_trm f) ts = w"
    using match_SomeD[OF mf vc'] fvname by auto
  have "((p, map (eval_trm f) ts), i) ∈ rsettled π" using mem sd(2) by simp
  moreover have "FV_tra (Pred p ts) ⊆ dom f" using sd(1) by simp
  ultimately show "q ∈ rsettled_tuples (RSS π) (Pred p ts)"
    unfolding rsettled_tuples_def q u by auto
qed

lemma rsettled_tuples_Exists:
  "rsettled_tuples (RSS π) (Exists α) = SSE (fv_tra α) (rsettled_tuples (RSS π) α)"
proof -
  have feq: "filter (λx. x ≠ 0) (fv_tra α) = filter (λx. 0 < x) (fv_tra α)"
    by (rule filter_cong) auto
  have FEeq: "fv_tra (Exists α) = map (λx. x - 1) (filter (λx. x ≠ 0) (fv_tra α))"
    unfolding feq by (rule fv_tra_Exists_shift)
  have lenFE: "length (fv_tra (Exists α)) = length (filter (λx. x ≠ 0) (fv_tra α))"
    by (simp add: FEeq)
  have etuple: "⋀ww. perm_tuple (fv_tra α) (filter (λx. x ≠ 0) (fv_tra α)) (map (the ∘ ww) (fv_tra α))
             = map (the ∘ (λn. ww (Suc n))) (fv_tra (Exists α))"
    unfolding feq by (rule exists_tuple)
  show ?thesis
  proof (intro set_eqI iffI)
    fix q assume "q ∈ rsettled_tuples (RSS π) (Exists α)"
    then obtain w i where q: "q = (map (the ∘ w) (fv_tra (Exists α)), i)"
      and mem: "(w, i) ∈ RSS π (Exists α)" and dom: "FV_tra (Exists α) ⊆ dom w"
      unfolding rsettled_tuples_def by auto
    have allz: "⋀z. (case_nat (Some z) w, i) ∈ RSS π α" using mem by simp
    have domw: "set (fv_tra (Exists α)) ⊆ dom w" using dom by simp
    have lenu: "length (map (the ∘ w) (fv_tra (Exists α))) = length (filter (λx. x ≠ 0) (fv_tra α))"
      by (simp add: lenFE del: length_fv_tra)
    have allvcond: "∀v'. length v' = length (fv_tra α) ∧
        perm_tuple (fv_tra α) (filter (λx. x ≠ 0) (fv_tra α)) v' = map (the ∘ w) (fv_tra (Exists α))
        ⟶ (v', i) ∈ rsettled_tuples (RSS π) α"
    proof (intro allI impI, elim conjE)
      fix v' assume lv': "length v' = length (fv_tra α)"
        and pv': "perm_tuple (fv_tra α) (filter (λx. x ≠ 0) (fv_tra α)) v' = map (the ∘ w) (fv_tra (Exists α))"
      define z0 where "z0 = v' ! index (fv_tra α) 0"
      have pweq: "map (λy. v' ! index (fv_tra α) y) (filter (λx. x ≠ 0) (fv_tra α))
                = map (λy. the (w (y - 1))) (filter (λx. x ≠ 0) (fv_tra α))"
      proof -
        have "perm_tuple (fv_tra α) (filter (λx. x ≠ 0) (fv_tra α)) v'
            = map (λy. v' ! index (fv_tra α) y) (filter (λx. x ≠ 0) (fv_tra α))"
          by (simp add: perm_tuple_def)
        moreover have "map (the ∘ w) (fv_tra (Exists α)) = map (λy. the (w (y - 1))) (filter (λx. x ≠ 0) (fv_tra α))"
          unfolding FEeq by (simp add: comp_def)
        ultimately show ?thesis using pv' by simp
      qed
      have pw: "∀y ∈ set (filter (λx. x ≠ 0) (fv_tra α)). v' ! index (fv_tra α) y = the (w (y - 1))"
        using pweq[unfolded map_eq_conv] by simp
      have mapW: "map (the ∘ case_nat (Some z0) w) (fv_tra α) = v'"
      proof (rule nth_equalityI)
        show "length (map (the ∘ case_nat (Some z0) w) (fv_tra α)) = length v'" using lv' by simp
        fix k assume k: "k < length (map (the ∘ case_nat (Some z0) w) (fv_tra α))"
        then have kFα: "k < length (fv_tra α)" by simp
        show "map (the ∘ case_nat (Some z0) w) (fv_tra α) ! k = v' ! k"
        proof (cases "fv_tra α ! k")
          case 0
          have idx0: "index (fv_tra α) 0 = k" using 0 kFα by (metis distinct_fv_tra index_nth_id)
          show ?thesis using kFα 0 by (simp add: z0_def idx0)
        next
          case (Suc n)
          have yin: "fv_tra α ! k ∈ set (filter (λx. x ≠ 0) (fv_tra α))"
            using nth_mem[OF kFα] Suc by simp
          have idxk: "index (fv_tra α) (fv_tra α ! k) = k" using kFα by (metis distinct_fv_tra index_nth_id)
          have nFE: "n ∈ set (fv_tra (Exists α))"
            unfolding FEeq set_map using yin Suc by (auto intro!: image_eqI[where x = "Suc n"])
          have wn: "w n ≠ None" using nFE domw by (auto simp: subset_eq domIff)
          have "map (the ∘ case_nat (Some z0) w) (fv_tra α) ! k = the (w n)"
            using kFα Suc by simp
          also have "… = v' ! index (fv_tra α) (fv_tra α ! k)" using pw yin Suc by simp
          also have "… = v' ! k" using idxk by simp
          finally show ?thesis .
        qed
      qed
      have domW: "FV_tra α ⊆ dom (case_nat (Some z0) w)"
      proof
        fix y assume y: "y ∈ FV_tra α"
        show "y ∈ dom (case_nat (Some z0) w)"
        proof (cases y)
          case 0 then show ?thesis by (simp add: domIff)
        next
          case (Suc m)
          have "y ∈ set (filter (λx. x ≠ 0) (fv_tra α))" using y Suc by simp
          then have "y - 1 ∈ set (fv_tra (Exists α))" unfolding FEeq by auto
          then have "m ∈ set (fv_tra (Exists α))" using Suc by simp
          then have "w m ≠ None" using domw by (auto simp: subset_eq domIff)
          then show ?thesis using Suc by (simp add: domIff)
        qed
      qed
      have "(case_nat (Some z0) w, i) ∈ RSS π α" by (rule allz)
      then show "(v', i) ∈ rsettled_tuples (RSS π) α"
        unfolding rsettled_tuples_def using mapW domW by blast
    qed
    show "q ∈ SSE (fv_tra α) (rsettled_tuples (RSS π) α)"
      unfolding SSE_def q using lenu allvcond by simp
  next
    fix q assume "q ∈ SSE (fv_tra α) (rsettled_tuples (RSS π) α)"
    then obtain u i where q: "q = (u, i)"
      and lenu: "length u = length (filter (λx. x ≠ 0) (fv_tra α))"
      and allv: "∀v'. length v' = length (fv_tra α) ∧
          perm_tuple (fv_tra α) (filter (λx. x ≠ 0) (fv_tra α)) v' = u ⟶ (v', i) ∈ rsettled_tuples (RSS π) α"
      unfolding SSE_def by auto
    define w where "w = Map.empty(fv_tra (Exists α) [↦] u)"
    have mapw: "map (the ∘ w) (fv_tra (Exists α)) = u"
      unfolding w_def using lenu lenFE by (simp add: map_upds_map_same)
    have domw: "FV_tra (Exists α) ⊆ dom w"
      unfolding w_def using lenu lenFE by (simp del: length_fv_tra)
    have allz: "⋀z. (case_nat (Some z) w, i) ∈ RSS π α"
    proof -
      fix z
      have lenv: "length (map (the ∘ case_nat (Some z) w) (fv_tra α)) = length (fv_tra α)" by simp
      have pv: "perm_tuple (fv_tra α) (filter (λx. x ≠ 0) (fv_tra α)) (map (the ∘ case_nat (Some z) w) (fv_tra α)) = u"
      proof -
        have "perm_tuple (fv_tra α) (filter (λx. x ≠ 0) (fv_tra α)) (map (the ∘ case_nat (Some z) w) (fv_tra α))
            = map (the ∘ (λn. case_nat (Some z) w (Suc n))) (fv_tra (Exists α))" by (rule etuple)
        also have "… = map (the ∘ w) (fv_tra (Exists α))" by (simp add: comp_def)
        also have "… = u" by (rule mapw)
        finally show ?thesis .
      qed
      have "(map (the ∘ case_nat (Some z) w) (fv_tra α), i) ∈ rsettled_tuples (RSS π) α"
        using allv lenv pv by blast
      then obtain w'' where w'': "map (the ∘ case_nat (Some z) w) (fv_tra α) = map (the ∘ w'') (fv_tra α)"
        and mw'': "(w'', i) ∈ RSS π α" and dw'': "FV_tra α ⊆ dom w''"
        unfolding rsettled_tuples_def by (auto simp del: set_fv_tra)
      have domWz: "FV_tra α ⊆ dom (case_nat (Some z) w)"
      proof
        fix y assume y: "y ∈ FV_tra α"
        show "y ∈ dom (case_nat (Some z) w)"
        proof (cases y)
          case 0 then show ?thesis by (simp add: domIff)
        next
          case (Suc m)
          have "y ∈ set (filter (λx. x ≠ 0) (fv_tra α))" using y Suc by simp
          then have "y - 1 ∈ set (fv_tra (Exists α))" unfolding FEeq by auto
          then have "m ∈ set (fv_tra (Exists α))" using Suc by simp
          then have "w m ≠ None" using domw by (auto simp: subset_eq domIff)
          then show ?thesis using Suc by (simp add: domIff)
        qed
      qed
      have "∀y ∈ FV_tra α. w'' y = case_nat (Some z) w y"
        using agree_of_map_the[OF w''[symmetric] dw'' domWz] by blast
      then show "(case_nat (Some z) w, i) ∈ RSS π α" using mw'' RSS_mono by blast
    qed
    have allzf: "(w, i) ∈ RSS π (Exists α)" using allz by simp
    show "q ∈ rsettled_tuples (RSS π) (Exists α)"
      unfolding rsettled_tuples_def q using mapw domw allzf by blast
  qed
qed

subsection ‹The capstone: the announced sets are the per-key semantic sets›

text ‹By induction over @{const wf_rstate}, at every node the announced verdict set @{term VV}
  equals the per-key @{const ooomon_rt}-verdict set and the announced settled set @{term SS}
  equals the per-key settled set.  Each case rewrites @{term VV}/@{term SS} through the
  operator's combinator and closes by the matching compositionality lemma and the children's
  induction hypotheses.›

subsection ‹Compositionality at the two temporal special operators›

lemma fv_tra_Prev[simp]: "fv_tra (Prev I β) = fv_tra β"
  by (simp add: fv_tra_def)

lemma fv_tra_Next[simp]: "fv_tra (Next I β) = fv_tra β"
  by (simp add: fv_tra_def)

lemma rverdicts_Prev:
  "rverdicts S π (Prev I β) = prev_emitted I (rτ π) (rverdicts S π β)"
proof (intro set_eqI iffI)
  fix p :: "event_data list × nat"
  assume "p ∈ rverdicts S π (Prev I β)"
  then obtain v i where p: "p = (map (the o v) (fv_tra (Prev I β)), i)"
    and sem: "ooomon_rt S π v i (Prev I β)" and dm: "FV_tra (Prev I β) ⊆ dom v"
    unfolding rverdicts_def by blast
  obtain j where ij: "i = Suc j" using sem by (cases i) auto
  have q: "prev_qual I (rτ π) (Suc j)" and cb: "ooomon_rt S π v j β"
    using sem unfolding ij ooomon_rt_Prev_qual by auto
  have "(map (the o v) (fv_tra β), j) ∈ rverdicts S π β"
    using cb dm unfolding rverdicts_def by auto
  then show "p ∈ prev_emitted I (rτ π) (rverdicts S π β)"
    unfolding prev_emitted_def using ij q p by auto
next
  fix p :: "event_data list × nat"
  assume "p ∈ prev_emitted I (rτ π) (rverdicts S π β)"
  then obtain w j where p: "p = (w, Suc j)" and wj: "(w, j) ∈ rverdicts S π β"
    and q: "prev_qual I (rτ π) (Suc j)" unfolding prev_emitted_def by blast
  from wj obtain v where w: "w = map (the o v) (fv_tra β)" and cb: "ooomon_rt S π v j β"
    and dm: "FV_tra β ⊆ dom v" unfolding rverdicts_def by blast
  have sem: "ooomon_rt S π v (Suc j) (Prev I β)" unfolding ooomon_rt_Prev_qual using q cb by simp
  show "p ∈ rverdicts S π (Prev I β)"
    unfolding rverdicts_def using p w sem dm by fastforce
qed

lemma rsettled_tuples_Prev:
  "rsettled_tuples (RSS π) (Prev I β)
   = prev_settled (rτ π) (card (FV_tra β)) (rsettled_tuples (RSS π) β)"
proof (intro set_eqI iffI)
  fix p :: "event_data list × nat"
  assume "p ∈ rsettled_tuples (RSS π) (Prev I β)"
  then obtain v i where p: "p = (map (the o v) (fv_tra (Prev I β)), i)"
    and mem: "(v, i) ∈ RSS π (Prev I β)" and dm: "FV_tra (Prev I β) ⊆ dom v"
    unfolding rsettled_tuples_def by blast
  have cardl: "card (FV_tra β) = length (fv_tra β)"
    by (metis distinct_card distinct_fv_tra)
  have kn: "rτ π i ≠ None" using mem by simp
  have ch: "rτ π j ≠ None ∧ (v, j) ∈ RSS π β" if "i = Suc j" for j using mem that by simp
  have tup: "(map (the o v) (fv_tra β), j) ∈ rsettled_tuples (RSS π) β" if "i = Suc j" for j
    using ch[OF that] dm unfolding rsettled_tuples_def by auto
  show "p ∈ prev_settled (rτ π) (card (FV_tra β)) (rsettled_tuples (RSS π) β)"
    unfolding prev_settled_def using p kn ch tup cardl by auto
next
  fix p :: "event_data list × nat"
  assume A: "p ∈ prev_settled (rτ π) (card (FV_tra β)) (rsettled_tuples (RSS π) β)"
  obtain w i where p: "p = (w, i)" by fastforce
  have len: "length w = card (FV_tra β)" and kn: "rτ π i ≠ None"
    and ch: "∀j. i = Suc j ⟶ rτ π j ≠ None ∧ (w, j) ∈ rsettled_tuples (RSS π) β"
    using A unfolding p prev_settled_def by auto
  show "p ∈ rsettled_tuples (RSS π) (Prev I β)"
  proof (cases i)
    case 0
    have lenl: "length w = length (fv_tra (Prev I β))"
      using len distinct_card[OF distinct_fv_tra, of β] by simp
    obtain v where wv: "map (the o v) (fv_tra (Prev I β)) = w" and dm: "FV_tra (Prev I β) ⊆ dom v"
      using realize_tuple[OF lenl] by blast
    have "(v, i) ∈ RSS π (Prev I β)" using kn 0 by simp
    then show ?thesis unfolding rsettled_tuples_def p using wv dm by force
  next
    case (Suc j)
    have knj: "rτ π j ≠ None" and tupj: "(w, j) ∈ rsettled_tuples (RSS π) β"
      using ch Suc by auto
    from tupj obtain v where wv: "w = map (the o v) (fv_tra β)"
      and memj: "(v, j) ∈ RSS π β" and dm: "FV_tra β ⊆ dom v"
      unfolding rsettled_tuples_def by blast
    have "(v, i) ∈ RSS π (Prev I β)" using kn knj memj Suc by simp
    then show ?thesis unfolding rsettled_tuples_def p using wv dm by auto
  qed
qed

lemma rverdicts_Next:
  "rverdicts S π (Next I β) = next_emitted I (rτ π) (rverdicts S π β)"
proof (intro set_eqI iffI)
  fix p :: "event_data list × nat"
  assume "p ∈ rverdicts S π (Next I β)"
  then obtain v i where p: "p = (map (the o v) (fv_tra (Next I β)), i)"
    and sem: "ooomon_rt S π v i (Next I β)" and dm: "FV_tra (Next I β) ⊆ dom v"
    unfolding rverdicts_def by blast
  have q: "next_qual I (rτ π) i" and cb: "ooomon_rt S π v (Suc i) β"
    using sem unfolding ooomon_rt_Next_qual by auto
  have "(map (the o v) (fv_tra β), Suc i) ∈ rverdicts S π β"
    using cb dm unfolding rverdicts_def by auto
  then show "p ∈ next_emitted I (rτ π) (rverdicts S π β)"
    unfolding next_emitted_def using p q by auto
next
  fix p :: "event_data list × nat"
  assume "p ∈ next_emitted I (rτ π) (rverdicts S π β)"
  then obtain w i where p: "p = (w, i)" and wj: "(w, Suc i) ∈ rverdicts S π β"
    and q: "next_qual I (rτ π) i" unfolding next_emitted_def by blast
  from wj obtain v where w: "w = map (the o v) (fv_tra β)" and cb: "ooomon_rt S π v (Suc i) β"
    and dm: "FV_tra β ⊆ dom v" unfolding rverdicts_def by blast
  have sem: "ooomon_rt S π v i (Next I β)" unfolding ooomon_rt_Next_qual using q cb by simp
  show "p ∈ rverdicts S π (Next I β)"
    unfolding rverdicts_def using p w sem dm by fastforce
qed

lemma rsettled_tuples_Next:
  "rsettled_tuples (RSS π) (Next I β)
   = next_settled (rτ π) (card (FV_tra β)) (rsettled_tuples (RSS π) β)"
proof (intro set_eqI iffI)
  fix p :: "event_data list × nat"
  assume "p ∈ rsettled_tuples (RSS π) (Next I β)"
  then obtain v i where p: "p = (map (the o v) (fv_tra (Next I β)), i)"
    and mem: "(v, i) ∈ RSS π (Next I β)" and dm: "FV_tra (Next I β) ⊆ dom v"
    unfolding rsettled_tuples_def by blast
  have cardl: "card (FV_tra β) = length (fv_tra β)"
    by (metis distinct_card distinct_fv_tra)
  have kn: "rτ π i ≠ None" and kns: "rτ π (Suc i) ≠ None" and memS: "(v, Suc i) ∈ RSS π β"
    using mem by simp_all
  have tup: "(map (the o v) (fv_tra β), Suc i) ∈ rsettled_tuples (RSS π) β"
    using memS dm unfolding rsettled_tuples_def by auto
  show "p ∈ next_settled (rτ π) (card (FV_tra β)) (rsettled_tuples (RSS π) β)"
    unfolding next_settled_def using p kn kns tup cardl by auto
next
  fix p :: "event_data list × nat"
  assume A: "p ∈ next_settled (rτ π) (card (FV_tra β)) (rsettled_tuples (RSS π) β)"
  obtain w i where p: "p = (w, i)" by fastforce
  have len: "length w = card (FV_tra β)" and kn: "rτ π i ≠ None" and kns: "rτ π (Suc i) ≠ None"
    and tupS: "(w, Suc i) ∈ rsettled_tuples (RSS π) β"
    using A unfolding p next_settled_def by auto
  from tupS obtain v where wv: "w = map (the o v) (fv_tra β)"
    and memS: "(v, Suc i) ∈ RSS π β" and dm: "FV_tra β ⊆ dom v"
    unfolding rsettled_tuples_def by blast
  have "(v, i) ∈ RSS π (Next I β)" using kn kns memS by simp
  then show "p ∈ rsettled_tuples (RSS π) (Next I β)"
    unfolding rsettled_tuples_def p using wv dm by force
qed

subsection ‹Compositionality at the Since node›

lemma rverdicts_Since:
  assumes fvs: "FV_tra α ⊆ FV_tra β" and fvS: "fv_settled S"
  shows "rverdicts S π (Since α I β)
   = apfst (perm_tuple (fv_tra β) (fv_tra (Since α I β))) `
       since_emitted (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π)
         (rverdicts S π α) (rverdicts S π β)"
proof (intro set_eqI iffI)
  fix p :: "event_data list × nat"
  assume "p ∈ rverdicts S π (Since α I β)"
  then obtain v i where p: "p = (map (the o v) (fv_tra (Since α I β)), i)"
    and sem: "ooomon_rt S π v i (Since α I β)" and dm: "FV_tra (Since α I β) ⊆ dom v"
    unfolding rverdicts_def by blast
  have dmβ: "FV_tra β ⊆ dom v" and dmα: "FV_tra α ⊆ dom v" using dm fvs by auto
  from sem obtain j where ji: "j ≤ i" and q: "since_qual I (rτ π) j i"
    and cb: "ooomon_rt S π v j β" and ch: "⋀k. k ∈ {j<..i} ⟹ ooomon_rt S π v k α"
    unfolding ooomon_rt_Since_qual by blast
  have pβ: "perm_tuple (fv_tra β) (fv_tra α) (map (the o v) (fv_tra β)) = map (the o v) (fv_tra α)"
    by (rule perm_tuple_restrict) (use fvs in simp)
  have pS: "perm_tuple (fv_tra β) (fv_tra (Since α I β)) (map (the o v) (fv_tra β))
          = map (the o v) (fv_tra (Since α I β))"
    by (rule perm_tuple_restrict) (use fvs in auto)
  have wit: "(map (the o v) (fv_tra β), j) ∈ rverdicts S π β"
    unfolding rverdicts_def using cb dmβ by blast
  have cha: "(perm_tuple (fv_tra β) (fv_tra α) (map (the o v) (fv_tra β)), k) ∈ rverdicts S π α"
    if k: "k ∈ {j<..i}" for k
    unfolding pβ rverdicts_def using ch[OF k] dmα by blast
  have mem: "(map (the o v) (fv_tra β), i)
      ∈ since_emitted (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π)
          (rverdicts S π α) (rverdicts S π β)"
    unfolding since_emitted_def using ji q wit cha by blast
  show "p ∈ apfst (perm_tuple (fv_tra β) (fv_tra (Since α I β))) `
       since_emitted (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π)
         (rverdicts S π α) (rverdicts S π β)"
    using mem unfolding p pS[symmetric] by force
next
  fix p :: "event_data list × nat"
  assume "p ∈ apfst (perm_tuple (fv_tra β) (fv_tra (Since α I β))) `
       since_emitted (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π)
         (rverdicts S π α) (rverdicts S π β)"
  then obtain w i where p: "p = (perm_tuple (fv_tra β) (fv_tra (Since α I β)) w, i)"
    and mem: "(w, i) ∈ since_emitted (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π)
        (rverdicts S π α) (rverdicts S π β)" by auto
  from mem obtain j where ji: "j ≤ i" and q: "since_qual I (rτ π) j i"
    and wit: "(w, j) ∈ rverdicts S π β"
    and ch: "⋀k. k ∈ {j<..i} ⟹ (perm_tuple (fv_tra β) (fv_tra α) w, k) ∈ rverdicts S π α"
    unfolding since_emitted_def by blast
  from wit obtain v where w: "w = map (the o v) (fv_tra β)"
    and cb: "ooomon_rt S π v j β" and dmβ: "FV_tra β ⊆ dom v"
    unfolding rverdicts_def by blast
  have dmα: "FV_tra α ⊆ dom v" using fvs dmβ by auto
  have pβ: "perm_tuple (fv_tra β) (fv_tra α) w = map (the o v) (fv_tra α)"
    unfolding w by (rule perm_tuple_restrict) (use fvs in simp)
  have cha: "ooomon_rt S π v k α" if k: "k ∈ {j<..i}" for k
  proof -
    from ch[OF k] obtain u where ueq: "map (the o u) (fv_tra α) = map (the o v) (fv_tra α)"
      and semu: "ooomon_rt S π u k α" and dmu: "FV_tra α ⊆ dom u"
      unfolding pβ rverdicts_def by force
    have ag: "∀x ∈ FV_tra α. u x = v x"
      using agree_of_map_the[OF ueq dmu dmα] by blast
    show ?thesis using ooomon_rt_cong[OF fvS ag] semu by blast
  qed
  have sem: "ooomon_rt S π v i (Since α I β)"
    unfolding ooomon_rt_Since_qual using ji q cb cha by blast
  have pS: "perm_tuple (fv_tra β) (fv_tra (Since α I β)) w
          = map (the o v) (fv_tra (Since α I β))"
    unfolding w by (rule perm_tuple_restrict) (use fvs in auto)
  have dmS: "FV_tra (Since α I β) ⊆ dom v" using dmβ fvs by auto
  show "p ∈ rverdicts S π (Since α I β)"
    unfolding rverdicts_def p pS using sem dmS by blast
qed

lemma rsettled_tuples_Since:
  assumes fvs: "FV_tra α ⊆ FV_tra β"
  shows "rsettled_tuples (RSS π) (Since α I β)
   = apfst (perm_tuple (fv_tra β) (fv_tra (Since α I β))) `
       since_settled (perm_tuple (fv_tra β) (fv_tra α)) (rτ π) (card (FV_tra β))
         (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β)"
proof (intro set_eqI iffI)
  fix p :: "event_data list × nat"
  assume "p ∈ rsettled_tuples (RSS π) (Since α I β)"
  then obtain v i where p: "p = (map (the o v) (fv_tra (Since α I β)), i)"
    and mem: "(v, i) ∈ RSS π (Since α I β)" and dm: "FV_tra (Since α I β) ⊆ dom v"
    unfolding rsettled_tuples_def by blast
  have dmβ: "FV_tra β ⊆ dom v" and dmα: "FV_tra α ⊆ dom v" using dm fvs by auto
  have kn: "⋀j. j ≤ i ⟹ rτ π j ≠ None"
    and chβ: "⋀j. j ≤ i ⟹ (v, j) ∈ RSS π β"
    and chα: "⋀j. j ≤ i ⟹ (v, j) ∈ RSS π α" using mem by auto
  have pβ: "perm_tuple (fv_tra β) (fv_tra α) (map (the o v) (fv_tra β)) = map (the o v) (fv_tra α)"
    by (rule perm_tuple_restrict) (use fvs in simp)
  have pS: "perm_tuple (fv_tra β) (fv_tra (Since α I β)) (map (the o v) (fv_tra β))
          = map (the o v) (fv_tra (Since α I β))"
    by (rule perm_tuple_restrict) (use fvs in auto)
  have lw: "length (map (the o v) (fv_tra β)) = card (FV_tra β)"
    by (metis distinct_card distinct_fv_tra length_map)
  have tβ: "(map (the o v) (fv_tra β), j) ∈ rsettled_tuples (RSS π) β" if "j ≤ i" for j
    unfolding rsettled_tuples_def using chβ[OF that] dmβ by blast
  have tα: "(perm_tuple (fv_tra β) (fv_tra α) (map (the o v) (fv_tra β)), j)
          ∈ rsettled_tuples (RSS π) α" if "j ≤ i" for j
    unfolding pβ rsettled_tuples_def using chα[OF that] dmα by blast
  have mem': "(map (the o v) (fv_tra β), i)
      ∈ since_settled (perm_tuple (fv_tra β) (fv_tra α)) (rτ π) (card (FV_tra β))
          (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β)"
    unfolding since_settled_def using lw kn tβ tα by auto
  show "p ∈ apfst (perm_tuple (fv_tra β) (fv_tra (Since α I β))) `
       since_settled (perm_tuple (fv_tra β) (fv_tra α)) (rτ π) (card (FV_tra β))
         (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β)"
    using mem' unfolding p pS[symmetric] by force
next
  fix p :: "event_data list × nat"
  assume "p ∈ apfst (perm_tuple (fv_tra β) (fv_tra (Since α I β))) `
       since_settled (perm_tuple (fv_tra β) (fv_tra α)) (rτ π) (card (FV_tra β))
         (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β)"
  then obtain w i where p: "p = (perm_tuple (fv_tra β) (fv_tra (Since α I β)) w, i)"
    and mem: "(w, i) ∈ since_settled (perm_tuple (fv_tra β) (fv_tra α)) (rτ π) (card (FV_tra β))
        (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β)" by auto
  have lw: "length w = card (FV_tra β)"
    and kn: "⋀j. j ≤ i ⟹ rτ π j ≠ None"
    and tβ: "⋀j. j ≤ i ⟹ (w, j) ∈ rsettled_tuples (RSS π) β"
    and tα: "⋀j. j ≤ i ⟹ (perm_tuple (fv_tra β) (fv_tra α) w, j) ∈ rsettled_tuples (RSS π) α"
    using mem unfolding since_settled_def by auto
  have lwl: "length w = length (fv_tra β)"
    using lw by (metis distinct_card distinct_fv_tra)
  obtain v where w: "map (the o v) (fv_tra β) = w" and dmβ: "FV_tra β ⊆ dom v"
    using realize_tuple[OF lwl] by blast
  have dmα: "FV_tra α ⊆ dom v" using fvs dmβ by auto
  have pβ: "perm_tuple (fv_tra β) (fv_tra α) w = map (the o v) (fv_tra α)"
    unfolding w[symmetric] by (rule perm_tuple_restrict) (use fvs in simp)
  have chβ: "(v, j) ∈ RSS π β" if j: "j ≤ i" for j
  proof -
    from tβ[OF j] obtain u where ueq: "map (the o u) (fv_tra β) = w"
      and memu: "(u, j) ∈ RSS π β" and dmu: "FV_tra β ⊆ dom u"
      unfolding rsettled_tuples_def by blast
    have ueq': "map (the o u) (fv_tra β) = map (the o v) (fv_tra β)" using ueq w by simp
    have ag: "∀x ∈ FV_tra β. u x = v x"
      using agree_of_map_the[OF ueq' dmu dmβ] by blast
    show ?thesis using RSS_mono[OF ag memu] by blast
  qed
  have chα: "(v, j) ∈ RSS π α" if j: "j ≤ i" for j
  proof -
    from tα[OF j] obtain u where ueq: "map (the o u) (fv_tra α)
        = perm_tuple (fv_tra β) (fv_tra α) w"
      and memu: "(u, j) ∈ RSS π α" and dmu: "FV_tra α ⊆ dom u"
      unfolding rsettled_tuples_def by force
    have ueq': "map (the o u) (fv_tra α) = map (the o v) (fv_tra α)" using ueq pβ by simp
    have ag: "∀x ∈ FV_tra α. u x = v x"
      using agree_of_map_the[OF ueq' dmu dmα] by blast
    show ?thesis using RSS_mono[OF ag memu] by blast
  qed
  have memS: "(v, i) ∈ RSS π (Since α I β)" using kn chβ chα by auto
  have pS: "perm_tuple (fv_tra β) (fv_tra (Since α I β)) w
          = map (the o v) (fv_tra (Since α I β))"
    unfolding w[symmetric] by (rule perm_tuple_restrict) (use fvs in auto)
  have dmS: "FV_tra (Since α I β) ⊆ dom v" using dmβ fvs by auto
  show "p ∈ rsettled_tuples (RSS π) (Since α I β)"
    unfolding rsettled_tuples_def p pS using memS dmS by blast
qed

subsection ‹Compositionality at the Until node›

lemma rverdicts_Until:
  assumes fvs: "FV_tra α ⊆ FV_tra β" and fvS: "fv_settled S"
  shows "rverdicts S π (Until α I β)
   = apfst (perm_tuple (fv_tra β) (fv_tra (Until α I β))) `
       until_emitted (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π)
         (rverdicts S π α) (rverdicts S π β)"
proof (intro set_eqI iffI)
  fix p :: "event_data list × nat"
  assume "p ∈ rverdicts S π (Until α I β)"
  then obtain v i where p: "p = (map (the o v) (fv_tra (Until α I β)), i)"
    and sem: "ooomon_rt S π v i (Until α I β)" and dm: "FV_tra (Until α I β) ⊆ dom v"
    unfolding rverdicts_def by blast
  have dmβ: "FV_tra β ⊆ dom v" and dmα: "FV_tra α ⊆ dom v" using dm fvs by auto
  from sem obtain j where ji: "i ≤ j" and q: "since_qual I (rτ π) i j"
    and cb: "ooomon_rt S π v j β" and ch: "⋀k. k ∈ {i..<j} ⟹ ooomon_rt S π v k α"
    unfolding ooomon_rt_Until_qual by blast
  have pβ: "perm_tuple (fv_tra β) (fv_tra α) (map (the o v) (fv_tra β)) = map (the o v) (fv_tra α)"
    by (rule perm_tuple_restrict) (use fvs in simp)
  have pS: "perm_tuple (fv_tra β) (fv_tra (Until α I β)) (map (the o v) (fv_tra β))
          = map (the o v) (fv_tra (Until α I β))"
    by (rule perm_tuple_restrict) (use fvs in auto)
  have wit: "(map (the o v) (fv_tra β), j) ∈ rverdicts S π β"
    unfolding rverdicts_def using cb dmβ by blast
  have cha: "(perm_tuple (fv_tra β) (fv_tra α) (map (the o v) (fv_tra β)), k) ∈ rverdicts S π α"
    if k: "k ∈ {i..<j}" for k
    unfolding pβ rverdicts_def using ch[OF k] dmα by blast
  have mem: "(map (the o v) (fv_tra β), i)
      ∈ until_emitted (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π)
          (rverdicts S π α) (rverdicts S π β)"
    unfolding until_emitted_def using ji q wit cha by blast
  show "p ∈ apfst (perm_tuple (fv_tra β) (fv_tra (Until α I β))) `
       until_emitted (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π)
         (rverdicts S π α) (rverdicts S π β)"
    using mem unfolding p pS[symmetric] by force
next
  fix p :: "event_data list × nat"
  assume "p ∈ apfst (perm_tuple (fv_tra β) (fv_tra (Until α I β))) `
       until_emitted (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π)
         (rverdicts S π α) (rverdicts S π β)"
  then obtain w i where p: "p = (perm_tuple (fv_tra β) (fv_tra (Until α I β)) w, i)"
    and mem: "(w, i) ∈ until_emitted (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π)
        (rverdicts S π α) (rverdicts S π β)" by auto
  from mem obtain j where ji: "i ≤ j" and q: "since_qual I (rτ π) i j"
    and wit: "(w, j) ∈ rverdicts S π β"
    and ch: "⋀k. k ∈ {i..<j} ⟹ (perm_tuple (fv_tra β) (fv_tra α) w, k) ∈ rverdicts S π α"
    unfolding until_emitted_def by blast
  from wit obtain v where w: "w = map (the o v) (fv_tra β)"
    and cb: "ooomon_rt S π v j β" and dmβ: "FV_tra β ⊆ dom v"
    unfolding rverdicts_def by blast
  have dmα: "FV_tra α ⊆ dom v" using fvs dmβ by auto
  have pβ: "perm_tuple (fv_tra β) (fv_tra α) w = map (the o v) (fv_tra α)"
    unfolding w by (rule perm_tuple_restrict) (use fvs in simp)
  have cha: "ooomon_rt S π v k α" if k: "k ∈ {i..<j}" for k
  proof -
    from ch[OF k] obtain u where ueq: "map (the o u) (fv_tra α) = map (the o v) (fv_tra α)"
      and semu: "ooomon_rt S π u k α" and dmu: "FV_tra α ⊆ dom u"
      unfolding pβ rverdicts_def by force
    have ag: "∀x ∈ FV_tra α. u x = v x"
      using agree_of_map_the[OF ueq dmu dmα] by blast
    show ?thesis using ooomon_rt_cong[OF fvS ag] semu by blast
  qed
  have sem: "ooomon_rt S π v i (Until α I β)"
    unfolding ooomon_rt_Until_qual using ji q cb cha by blast
  have pS: "perm_tuple (fv_tra β) (fv_tra (Until α I β)) w
          = map (the o v) (fv_tra (Until α I β))"
    unfolding w by (rule perm_tuple_restrict) (use fvs in auto)
  have dmS: "FV_tra (Until α I β) ⊆ dom v" using dmβ fvs by auto
  show "p ∈ rverdicts S π (Until α I β)"
    unfolding rverdicts_def p pS using sem dmS by blast
qed

lemma rsettled_tuples_Until:
  assumes fvs: "FV_tra α ⊆ FV_tra β"
  shows "rsettled_tuples (RSS π) (Until α I β)
   = apfst (perm_tuple (fv_tra β) (fv_tra (Until α I β))) `
       until_settled (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π) (card (FV_tra β))
         (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β)"
proof (intro set_eqI iffI)
  fix p :: "event_data list × nat"
  assume "p ∈ rsettled_tuples (RSS π) (Until α I β)"
  then obtain v i where p: "p = (map (the o v) (fv_tra (Until α I β)), i)"
    and mem: "(v, i) ∈ RSS π (Until α I β)" and dm: "FV_tra (Until α I β) ⊆ dom v"
    unfolding rsettled_tuples_def by blast
  have dmβ: "FV_tra β ⊆ dom v" and dmα: "FV_tra α ⊆ dom v" using dm fvs by auto
  from mem obtain h where hi: "i ≤ h" and kn: "∀j ≤ h. rτ π j ≠ None"
    and chb: "∀j ≤ h. (v, j) ∈ RSS π β ∧ (v, j) ∈ RSS π α"
    and ex: "enat (the (rτ π i)) + right I < enat (the (rτ π h))" by auto
  have pβ: "perm_tuple (fv_tra β) (fv_tra α) (map (the o v) (fv_tra β)) = map (the o v) (fv_tra α)"
    by (rule perm_tuple_restrict) (use fvs in simp)
  have pS: "perm_tuple (fv_tra β) (fv_tra (Until α I β)) (map (the o v) (fv_tra β))
          = map (the o v) (fv_tra (Until α I β))"
    by (rule perm_tuple_restrict) (use fvs in auto)
  have lw: "length (map (the o v) (fv_tra β)) = card (FV_tra β)"
    by (metis distinct_card distinct_fv_tra length_map)
  have tβ: "(map (the o v) (fv_tra β), j) ∈ rsettled_tuples (RSS π) β" if "j ≤ h" for j
    unfolding rsettled_tuples_def using chb that dmβ by blast
  have tα: "(perm_tuple (fv_tra β) (fv_tra α) (map (the o v) (fv_tra β)), j)
          ∈ rsettled_tuples (RSS π) α" if "j ≤ h" for j
    unfolding pβ rsettled_tuples_def using chb that dmα by blast
  have mem': "(map (the o v) (fv_tra β), i)
      ∈ until_settled (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π) (card (FV_tra β))
          (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β)"
    unfolding until_settled_def using lw hi kn tβ tα ex by auto
  show "p ∈ apfst (perm_tuple (fv_tra β) (fv_tra (Until α I β))) `
       until_settled (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π) (card (FV_tra β))
         (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β)"
    using mem' unfolding p pS[symmetric] by force
next
  fix p :: "event_data list × nat"
  assume "p ∈ apfst (perm_tuple (fv_tra β) (fv_tra (Until α I β))) `
       until_settled (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π) (card (FV_tra β))
         (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β)"
  then obtain w i where p: "p = (perm_tuple (fv_tra β) (fv_tra (Until α I β)) w, i)"
    and mem: "(w, i) ∈ until_settled (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π)
        (card (FV_tra β)) (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β)" by auto
  from mem obtain h where lw: "length w = card (FV_tra β)" and hi: "i ≤ h"
    and kn: "∀j ≤ h. rτ π j ≠ None"
    and tβ: "∀j ≤ h. (w, j) ∈ rsettled_tuples (RSS π) β
             ∧ (perm_tuple (fv_tra β) (fv_tra α) w, j) ∈ rsettled_tuples (RSS π) α"
    and ex: "enat (the (rτ π i)) + right I < enat (the (rτ π h))"
    unfolding until_settled_def by blast
  have lwl: "length w = length (fv_tra β)"
    using lw by (metis distinct_card distinct_fv_tra)
  obtain v where w: "map (the o v) (fv_tra β) = w" and dmβ: "FV_tra β ⊆ dom v"
    using realize_tuple[OF lwl] by blast
  have dmα: "FV_tra α ⊆ dom v" using fvs dmβ by auto
  have pβ: "perm_tuple (fv_tra β) (fv_tra α) w = map (the o v) (fv_tra α)"
    unfolding w[symmetric] by (rule perm_tuple_restrict) (use fvs in simp)
  have chβ: "(v, j) ∈ RSS π β" if j: "j ≤ h" for j
  proof -
    from tβ j obtain u where ueq: "map (the o u) (fv_tra β) = w"
      and memu: "(u, j) ∈ RSS π β" and dmu: "FV_tra β ⊆ dom u"
      unfolding rsettled_tuples_def by force
    have ueq': "map (the o u) (fv_tra β) = map (the o v) (fv_tra β)" using ueq w by simp
    have ag: "∀x ∈ FV_tra β. u x = v x"
      using agree_of_map_the[OF ueq' dmu dmβ] by blast
    show ?thesis using RSS_mono[OF ag memu] by blast
  qed
  have chα: "(v, j) ∈ RSS π α" if j: "j ≤ h" for j
  proof -
    from tβ j obtain u where ueq: "map (the o u) (fv_tra α)
        = perm_tuple (fv_tra β) (fv_tra α) w"
      and memu: "(u, j) ∈ RSS π α" and dmu: "FV_tra α ⊆ dom u"
      unfolding rsettled_tuples_def by force
    have ueq': "map (the o u) (fv_tra α) = map (the o v) (fv_tra α)" using ueq pβ by simp
    have ag: "∀x ∈ FV_tra α. u x = v x"
      using agree_of_map_the[OF ueq' dmu dmα] by blast
    show ?thesis using RSS_mono[OF ag memu] by blast
  qed
  have memS: "(v, i) ∈ RSS π (Until α I β)" using hi kn chβ chα ex by auto
  have pS: "perm_tuple (fv_tra β) (fv_tra (Until α I β)) w
          = map (the o v) (fv_tra (Until α I β))"
    unfolding w[symmetric] by (rule perm_tuple_restrict) (use fvs in auto)
  have dmS: "FV_tra (Until α I β) ⊆ dom v" using dmβ fvs by auto
  show "p ∈ rsettled_tuples (RSS π) (Until α I β)"
    unfolding rsettled_tuples_def p pS using memS dmS by blast
qed

subsection ‹Compositionality at the NegSince node›

lemma rverdicts_NegSince:
  assumes fvs: "FV_tra α ⊆ FV_tra β"
  shows "rverdicts (RSS π) π (NegSince α I β)
   = apfst (perm_tuple (fv_tra β) (fv_tra (NegSince α I β))) `
       negsince_emitted (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π)
         (rsettled_tuples (RSS π) α) (rverdicts (RSS π) π α) (rverdicts (RSS π) π β)"
proof (intro set_eqI iffI)
  fix p :: "event_data list × nat"
  assume "p ∈ rverdicts (RSS π) π (NegSince α I β)"
  then obtain v i where p: "p = (map (the o v) (fv_tra (NegSince α I β)), i)"
    and sem: "ooomon_rt (RSS π) π v i (NegSince α I β)"
    and dm: "FV_tra (NegSince α I β) ⊆ dom v"
    unfolding rverdicts_def by blast
  have dmβ: "FV_tra β ⊆ dom v" and dmα: "FV_tra α ⊆ dom v" using dm fvs by auto
  from sem obtain j where ji: "j ≤ i" and q: "since_qual I (rτ π) j i"
    and cb: "ooomon_rt (RSS π) π v j β"
    and ch: "⋀k. k ∈ {j<..i} ⟹ (v, k) ∈ RSS π α ∧ ¬ ooomon_rt (RSS π) π v k α"
    unfolding ooomon_rt_NegSince_qual by blast
  have pβ: "perm_tuple (fv_tra β) (fv_tra α) (map (the o v) (fv_tra β)) = map (the o v) (fv_tra α)"
    by (rule perm_tuple_restrict) (use fvs in simp)
  have pS: "perm_tuple (fv_tra β) (fv_tra (NegSince α I β)) (map (the o v) (fv_tra β))
          = map (the o v) (fv_tra (NegSince α I β))"
    by (rule perm_tuple_restrict) (use fvs in auto)
  have wit: "(map (the o v) (fv_tra β), j) ∈ rverdicts (RSS π) π β"
    unfolding rverdicts_def using cb dmβ by blast
  have chd: "(perm_tuple (fv_tra β) (fv_tra α) (map (the o v) (fv_tra β)), k)
               ∈ rsettled_tuples (RSS π) α
             ∧ (perm_tuple (fv_tra β) (fv_tra α) (map (the o v) (fv_tra β)), k)
               ∉ rverdicts (RSS π) π α"
    if k: "k ∈ {j<..i}" for k
    using ch[OF k] rsettled_tuples_RSS_iff[OF dmα, folded pβ]
      rverdicts_RSS_iff[OF dmα, folded pβ] by blast
  have mem: "(map (the o v) (fv_tra β), i)
      ∈ negsince_emitted (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π)
          (rsettled_tuples (RSS π) α) (rverdicts (RSS π) π α) (rverdicts (RSS π) π β)"
    unfolding negsince_emitted_def using ji q wit chd by blast
  show "p ∈ apfst (perm_tuple (fv_tra β) (fv_tra (NegSince α I β))) `
       negsince_emitted (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π)
         (rsettled_tuples (RSS π) α) (rverdicts (RSS π) π α) (rverdicts (RSS π) π β)"
    using mem unfolding p pS[symmetric] by force
next
  fix p :: "event_data list × nat"
  assume "p ∈ apfst (perm_tuple (fv_tra β) (fv_tra (NegSince α I β))) `
       negsince_emitted (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π)
         (rsettled_tuples (RSS π) α) (rverdicts (RSS π) π α) (rverdicts (RSS π) π β)"
  then obtain w i where p: "p = (perm_tuple (fv_tra β) (fv_tra (NegSince α I β)) w, i)"
    and mem: "(w, i) ∈ negsince_emitted (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π)
        (rsettled_tuples (RSS π) α) (rverdicts (RSS π) π α) (rverdicts (RSS π) π β)" by auto
  from mem obtain j where ji: "j ≤ i" and q: "since_qual I (rτ π) j i"
    and wit: "(w, j) ∈ rverdicts (RSS π) π β"
    and ch: "⋀k. k ∈ {j<..i} ⟹ (perm_tuple (fv_tra β) (fv_tra α) w, k) ∈ rsettled_tuples (RSS π) α
             ∧ (perm_tuple (fv_tra β) (fv_tra α) w, k) ∉ rverdicts (RSS π) π α"
    unfolding negsince_emitted_def by blast
  from wit obtain v where w: "w = map (the o v) (fv_tra β)"
    and cb: "ooomon_rt (RSS π) π v j β" and dmβ: "FV_tra β ⊆ dom v"
    unfolding rverdicts_def by blast
  have dmα: "FV_tra α ⊆ dom v" using fvs dmβ by auto
  have pβ: "perm_tuple (fv_tra β) (fv_tra α) w = map (the o v) (fv_tra α)"
    unfolding w by (rule perm_tuple_restrict) (use fvs in simp)
  have chd: "(v, k) ∈ RSS π α ∧ ¬ ooomon_rt (RSS π) π v k α" if k: "k ∈ {j<..i}" for k
    using ch[OF k] rsettled_tuples_RSS_iff[OF dmα, folded pβ]
      rverdicts_RSS_iff[OF dmα, folded pβ] by blast
  have sem: "ooomon_rt (RSS π) π v i (NegSince α I β)"
    unfolding ooomon_rt_NegSince_qual using ji q cb chd by blast
  have pS: "perm_tuple (fv_tra β) (fv_tra (NegSince α I β)) w
          = map (the o v) (fv_tra (NegSince α I β))"
    unfolding w by (rule perm_tuple_restrict) (use fvs in auto)
  have dmS: "FV_tra (NegSince α I β) ⊆ dom v" using dmβ fvs by auto
  show "p ∈ rverdicts (RSS π) π (NegSince α I β)"
    unfolding rverdicts_def p pS using sem dmS by blast
qed

lemma rsettled_tuples_NegSince:
  assumes fvs: "FV_tra α ⊆ FV_tra β"
  shows "rsettled_tuples (RSS π) (NegSince α I β)
   = apfst (perm_tuple (fv_tra β) (fv_tra (NegSince α I β))) `
       since_settled (perm_tuple (fv_tra β) (fv_tra α)) (rτ π) (card (FV_tra β))
         (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β)"
proof (intro set_eqI iffI)
  fix p :: "event_data list × nat"
  assume "p ∈ rsettled_tuples (RSS π) (NegSince α I β)"
  then obtain v i where p: "p = (map (the o v) (fv_tra (NegSince α I β)), i)"
    and mem: "(v, i) ∈ RSS π (NegSince α I β)" and dm: "FV_tra (NegSince α I β) ⊆ dom v"
    unfolding rsettled_tuples_def by blast
  have dmβ: "FV_tra β ⊆ dom v" and dmα: "FV_tra α ⊆ dom v" using dm fvs by auto
  have kn: "⋀j. j ≤ i ⟹ rτ π j ≠ None"
    and chβ: "⋀j. j ≤ i ⟹ (v, j) ∈ RSS π β"
    and chα: "⋀j. j ≤ i ⟹ (v, j) ∈ RSS π α" using mem by auto
  have pβ: "perm_tuple (fv_tra β) (fv_tra α) (map (the o v) (fv_tra β)) = map (the o v) (fv_tra α)"
    by (rule perm_tuple_restrict) (use fvs in simp)
  have pS: "perm_tuple (fv_tra β) (fv_tra (NegSince α I β)) (map (the o v) (fv_tra β))
          = map (the o v) (fv_tra (NegSince α I β))"
    by (rule perm_tuple_restrict) (use fvs in auto)
  have lw: "length (map (the o v) (fv_tra β)) = card (FV_tra β)"
    by (metis distinct_card distinct_fv_tra length_map)
  have tβ: "(map (the o v) (fv_tra β), j) ∈ rsettled_tuples (RSS π) β" if "j ≤ i" for j
    unfolding rsettled_tuples_def using chβ[OF that] dmβ by blast
  have tα: "(perm_tuple (fv_tra β) (fv_tra α) (map (the o v) (fv_tra β)), j)
          ∈ rsettled_tuples (RSS π) α" if "j ≤ i" for j
    unfolding pβ rsettled_tuples_def using chα[OF that] dmα by blast
  have mem': "(map (the o v) (fv_tra β), i)
      ∈ since_settled (perm_tuple (fv_tra β) (fv_tra α)) (rτ π) (card (FV_tra β))
          (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β)"
    unfolding since_settled_def using lw kn tβ tα by auto
  show "p ∈ apfst (perm_tuple (fv_tra β) (fv_tra (NegSince α I β))) `
       since_settled (perm_tuple (fv_tra β) (fv_tra α)) (rτ π) (card (FV_tra β))
         (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β)"
    using mem' unfolding p pS[symmetric] by force
next
  fix p :: "event_data list × nat"
  assume "p ∈ apfst (perm_tuple (fv_tra β) (fv_tra (NegSince α I β))) `
       since_settled (perm_tuple (fv_tra β) (fv_tra α)) (rτ π) (card (FV_tra β))
         (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β)"
  then obtain w i where p: "p = (perm_tuple (fv_tra β) (fv_tra (NegSince α I β)) w, i)"
    and mem: "(w, i) ∈ since_settled (perm_tuple (fv_tra β) (fv_tra α)) (rτ π) (card (FV_tra β))
        (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β)" by auto
  have lw: "length w = card (FV_tra β)"
    and kn: "⋀j. j ≤ i ⟹ rτ π j ≠ None"
    and tβ: "⋀j. j ≤ i ⟹ (w, j) ∈ rsettled_tuples (RSS π) β"
    and tα: "⋀j. j ≤ i ⟹ (perm_tuple (fv_tra β) (fv_tra α) w, j) ∈ rsettled_tuples (RSS π) α"
    using mem unfolding since_settled_def by auto
  have lwl: "length w = length (fv_tra β)"
    using lw by (metis distinct_card distinct_fv_tra)
  obtain v where w: "map (the o v) (fv_tra β) = w" and dmβ: "FV_tra β ⊆ dom v"
    using realize_tuple[OF lwl] by blast
  have dmα: "FV_tra α ⊆ dom v" using fvs dmβ by auto
  have pβ: "perm_tuple (fv_tra β) (fv_tra α) w = map (the o v) (fv_tra α)"
    unfolding w[symmetric] by (rule perm_tuple_restrict) (use fvs in simp)
  have chβ: "(v, j) ∈ RSS π β" if j: "j ≤ i" for j
  proof -
    from tβ[OF j] obtain u where ueq: "map (the o u) (fv_tra β) = w"
      and memu: "(u, j) ∈ RSS π β" and dmu: "FV_tra β ⊆ dom u"
      unfolding rsettled_tuples_def by blast
    have ueq': "map (the o u) (fv_tra β) = map (the o v) (fv_tra β)" using ueq w by simp
    have ag: "∀x ∈ FV_tra β. u x = v x"
      using agree_of_map_the[OF ueq' dmu dmβ] by blast
    show ?thesis using RSS_mono[OF ag memu] by blast
  qed
  have chα: "(v, j) ∈ RSS π α" if j: "j ≤ i" for j
  proof -
    from tα[OF j] obtain u where ueq: "map (the o u) (fv_tra α)
        = perm_tuple (fv_tra β) (fv_tra α) w"
      and memu: "(u, j) ∈ RSS π α" and dmu: "FV_tra α ⊆ dom u"
      unfolding rsettled_tuples_def by force
    have ueq': "map (the o u) (fv_tra α) = map (the o v) (fv_tra α)" using ueq pβ by simp
    have ag: "∀x ∈ FV_tra α. u x = v x"
      using agree_of_map_the[OF ueq' dmu dmα] by blast
    show ?thesis using RSS_mono[OF ag memu] by blast
  qed
  have memS: "(v, i) ∈ RSS π (NegSince α I β)" using kn chβ chα by auto
  have pS: "perm_tuple (fv_tra β) (fv_tra (NegSince α I β)) w
          = map (the o v) (fv_tra (NegSince α I β))"
    unfolding w[symmetric] by (rule perm_tuple_restrict) (use fvs in auto)
  have dmS: "FV_tra (NegSince α I β) ⊆ dom v" using dmβ fvs by auto
  show "p ∈ rsettled_tuples (RSS π) (NegSince α I β)"
    unfolding rsettled_tuples_def p pS using memS dmS by blast
qed

subsection ‹Compositionality at the NegUntil node›

lemma rverdicts_NegUntil:
  assumes fvs: "FV_tra α ⊆ FV_tra β"
  shows "rverdicts (RSS π) π (NegUntil α I β)
   = apfst (perm_tuple (fv_tra β) (fv_tra (NegUntil α I β))) `
       neguntil_emitted (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π)
         (rsettled_tuples (RSS π) α) (rverdicts (RSS π) π α) (rverdicts (RSS π) π β)"
proof (intro set_eqI iffI)
  fix p :: "event_data list × nat"
  assume "p ∈ rverdicts (RSS π) π (NegUntil α I β)"
  then obtain v i where p: "p = (map (the o v) (fv_tra (NegUntil α I β)), i)"
    and sem: "ooomon_rt (RSS π) π v i (NegUntil α I β)"
    and dm: "FV_tra (NegUntil α I β) ⊆ dom v"
    unfolding rverdicts_def by blast
  have dmβ: "FV_tra β ⊆ dom v" and dmα: "FV_tra α ⊆ dom v" using dm fvs by auto
  from sem obtain j where ji: "i ≤ j" and q: "since_qual I (rτ π) i j"
    and cb: "ooomon_rt (RSS π) π v j β"
    and ch: "⋀k. k ∈ {i..<j} ⟹ (v, k) ∈ RSS π α ∧ ¬ ooomon_rt (RSS π) π v k α"
    unfolding ooomon_rt_NegUntil_qual by blast
  have pβ: "perm_tuple (fv_tra β) (fv_tra α) (map (the o v) (fv_tra β)) = map (the o v) (fv_tra α)"
    by (rule perm_tuple_restrict) (use fvs in simp)
  have pS: "perm_tuple (fv_tra β) (fv_tra (NegUntil α I β)) (map (the o v) (fv_tra β))
          = map (the o v) (fv_tra (NegUntil α I β))"
    by (rule perm_tuple_restrict) (use fvs in auto)
  have wit: "(map (the o v) (fv_tra β), j) ∈ rverdicts (RSS π) π β"
    unfolding rverdicts_def using cb dmβ by blast
  have chd: "(perm_tuple (fv_tra β) (fv_tra α) (map (the o v) (fv_tra β)), k)
               ∈ rsettled_tuples (RSS π) α
             ∧ (perm_tuple (fv_tra β) (fv_tra α) (map (the o v) (fv_tra β)), k)
               ∉ rverdicts (RSS π) π α"
    if k: "k ∈ {i..<j}" for k
    using ch[OF k] rsettled_tuples_RSS_iff[OF dmα, folded pβ]
      rverdicts_RSS_iff[OF dmα, folded pβ] by blast
  have mem: "(map (the o v) (fv_tra β), i)
      ∈ neguntil_emitted (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π)
          (rsettled_tuples (RSS π) α) (rverdicts (RSS π) π α) (rverdicts (RSS π) π β)"
    unfolding neguntil_emitted_def using ji q wit chd by blast
  show "p ∈ apfst (perm_tuple (fv_tra β) (fv_tra (NegUntil α I β))) `
       neguntil_emitted (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π)
         (rsettled_tuples (RSS π) α) (rverdicts (RSS π) π α) (rverdicts (RSS π) π β)"
    using mem unfolding p pS[symmetric] by force
next
  fix p :: "event_data list × nat"
  assume "p ∈ apfst (perm_tuple (fv_tra β) (fv_tra (NegUntil α I β))) `
       neguntil_emitted (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π)
         (rsettled_tuples (RSS π) α) (rverdicts (RSS π) π α) (rverdicts (RSS π) π β)"
  then obtain w i where p: "p = (perm_tuple (fv_tra β) (fv_tra (NegUntil α I β)) w, i)"
    and mem: "(w, i) ∈ neguntil_emitted (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π)
        (rsettled_tuples (RSS π) α) (rverdicts (RSS π) π α) (rverdicts (RSS π) π β)" by auto
  from mem obtain j where ji: "i ≤ j" and q: "since_qual I (rτ π) i j"
    and wit: "(w, j) ∈ rverdicts (RSS π) π β"
    and ch: "⋀k. k ∈ {i..<j} ⟹ (perm_tuple (fv_tra β) (fv_tra α) w, k) ∈ rsettled_tuples (RSS π) α
             ∧ (perm_tuple (fv_tra β) (fv_tra α) w, k) ∉ rverdicts (RSS π) π α"
    unfolding neguntil_emitted_def by blast
  from wit obtain v where w: "w = map (the o v) (fv_tra β)"
    and cb: "ooomon_rt (RSS π) π v j β" and dmβ: "FV_tra β ⊆ dom v"
    unfolding rverdicts_def by blast
  have dmα: "FV_tra α ⊆ dom v" using fvs dmβ by auto
  have pβ: "perm_tuple (fv_tra β) (fv_tra α) w = map (the o v) (fv_tra α)"
    unfolding w by (rule perm_tuple_restrict) (use fvs in simp)
  have chd: "(v, k) ∈ RSS π α ∧ ¬ ooomon_rt (RSS π) π v k α" if k: "k ∈ {i..<j}" for k
    using ch[OF k] rsettled_tuples_RSS_iff[OF dmα, folded pβ]
      rverdicts_RSS_iff[OF dmα, folded pβ] by blast
  have sem: "ooomon_rt (RSS π) π v i (NegUntil α I β)"
    unfolding ooomon_rt_NegUntil_qual using ji q cb chd by blast
  have pS: "perm_tuple (fv_tra β) (fv_tra (NegUntil α I β)) w
          = map (the o v) (fv_tra (NegUntil α I β))"
    unfolding w by (rule perm_tuple_restrict) (use fvs in auto)
  have dmS: "FV_tra (NegUntil α I β) ⊆ dom v" using dmβ fvs by auto
  show "p ∈ rverdicts (RSS π) π (NegUntil α I β)"
    unfolding rverdicts_def p pS using sem dmS by blast
qed

lemma rsettled_tuples_NegUntil:
  assumes fvs: "FV_tra α ⊆ FV_tra β"
  shows "rsettled_tuples (RSS π) (NegUntil α I β)
   = apfst (perm_tuple (fv_tra β) (fv_tra (NegUntil α I β))) `
       until_settled (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π) (card (FV_tra β))
         (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β)"
proof (intro set_eqI iffI)
  fix p :: "event_data list × nat"
  assume "p ∈ rsettled_tuples (RSS π) (NegUntil α I β)"
  then obtain v i where p: "p = (map (the o v) (fv_tra (NegUntil α I β)), i)"
    and mem: "(v, i) ∈ RSS π (NegUntil α I β)" and dm: "FV_tra (NegUntil α I β) ⊆ dom v"
    unfolding rsettled_tuples_def by blast
  have dmβ: "FV_tra β ⊆ dom v" and dmα: "FV_tra α ⊆ dom v" using dm fvs by auto
  from mem obtain h where hi: "i ≤ h" and kn: "∀j ≤ h. rτ π j ≠ None"
    and chb: "∀j ≤ h. (v, j) ∈ RSS π β ∧ (v, j) ∈ RSS π α"
    and ex: "enat (the (rτ π i)) + right I < enat (the (rτ π h))" by auto
  have pβ: "perm_tuple (fv_tra β) (fv_tra α) (map (the o v) (fv_tra β)) = map (the o v) (fv_tra α)"
    by (rule perm_tuple_restrict) (use fvs in simp)
  have pS: "perm_tuple (fv_tra β) (fv_tra (NegUntil α I β)) (map (the o v) (fv_tra β))
          = map (the o v) (fv_tra (NegUntil α I β))"
    by (rule perm_tuple_restrict) (use fvs in auto)
  have lw: "length (map (the o v) (fv_tra β)) = card (FV_tra β)"
    by (metis distinct_card distinct_fv_tra length_map)
  have tβ: "(map (the o v) (fv_tra β), j) ∈ rsettled_tuples (RSS π) β" if "j ≤ h" for j
    unfolding rsettled_tuples_def using chb that dmβ by blast
  have tα: "(perm_tuple (fv_tra β) (fv_tra α) (map (the o v) (fv_tra β)), j)
          ∈ rsettled_tuples (RSS π) α" if "j ≤ h" for j
    unfolding pβ rsettled_tuples_def using chb that dmα by blast
  have mem': "(map (the o v) (fv_tra β), i)
      ∈ until_settled (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π) (card (FV_tra β))
          (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β)"
    unfolding until_settled_def using lw hi kn tβ tα ex by auto
  show "p ∈ apfst (perm_tuple (fv_tra β) (fv_tra (NegUntil α I β))) `
       until_settled (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π) (card (FV_tra β))
         (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β)"
    using mem' unfolding p pS[symmetric] by force
next
  fix p :: "event_data list × nat"
  assume "p ∈ apfst (perm_tuple (fv_tra β) (fv_tra (NegUntil α I β))) `
       until_settled (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π) (card (FV_tra β))
         (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β)"
  then obtain w i where p: "p = (perm_tuple (fv_tra β) (fv_tra (NegUntil α I β)) w, i)"
    and mem: "(w, i) ∈ until_settled (perm_tuple (fv_tra β) (fv_tra α)) I (rτ π)
        (card (FV_tra β)) (rsettled_tuples (RSS π) α) (rsettled_tuples (RSS π) β)" by auto
  from mem obtain h where lw: "length w = card (FV_tra β)" and hi: "i ≤ h"
    and kn: "∀j ≤ h. rτ π j ≠ None"
    and tβ: "∀j ≤ h. (w, j) ∈ rsettled_tuples (RSS π) β
             ∧ (perm_tuple (fv_tra β) (fv_tra α) w, j) ∈ rsettled_tuples (RSS π) α"
    and ex: "enat (the (rτ π i)) + right I < enat (the (rτ π h))"
    unfolding until_settled_def by blast
  have lwl: "length w = length (fv_tra β)"
    using lw by (metis distinct_card distinct_fv_tra)
  obtain v where w: "map (the o v) (fv_tra β) = w" and dmβ: "FV_tra β ⊆ dom v"
    using realize_tuple[OF lwl] by blast
  have dmα: "FV_tra α ⊆ dom v" using fvs dmβ by auto
  have pβ: "perm_tuple (fv_tra β) (fv_tra α) w = map (the o v) (fv_tra α)"
    unfolding w[symmetric] by (rule perm_tuple_restrict) (use fvs in simp)
  have chβ: "(v, j) ∈ RSS π β" if j: "j ≤ h" for j
  proof -
    from tβ j obtain u where ueq: "map (the o u) (fv_tra β) = w"
      and memu: "(u, j) ∈ RSS π β" and dmu: "FV_tra β ⊆ dom u"
      unfolding rsettled_tuples_def by force
    have ueq': "map (the o u) (fv_tra β) = map (the o v) (fv_tra β)" using ueq w by simp
    have ag: "∀x ∈ FV_tra β. u x = v x"
      using agree_of_map_the[OF ueq' dmu dmβ] by blast
    show ?thesis using RSS_mono[OF ag memu] by blast
  qed
  have chα: "(v, j) ∈ RSS π α" if j: "j ≤ h" for j
  proof -
    from tβ j obtain u where ueq: "map (the o u) (fv_tra α)
        = perm_tuple (fv_tra β) (fv_tra α) w"
      and memu: "(u, j) ∈ RSS π α" and dmu: "FV_tra α ⊆ dom u"
      unfolding rsettled_tuples_def by force
    have ueq': "map (the o u) (fv_tra α) = map (the o v) (fv_tra α)" using ueq pβ by simp
    have ag: "∀x ∈ FV_tra α. u x = v x"
      using agree_of_map_the[OF ueq' dmu dmα] by blast
    show ?thesis using RSS_mono[OF ag memu] by blast
  qed
  have memS: "(v, i) ∈ RSS π (NegUntil α I β)" using hi kn chβ chα ex by auto
  have pS: "perm_tuple (fv_tra β) (fv_tra (NegUntil α I β)) w
          = map (the o v) (fv_tra (NegUntil α I β))"
    unfolding w[symmetric] by (rule perm_tuple_restrict) (use fvs in auto)
  have dmS: "FV_tra (NegUntil α I β) ⊆ dom v" using dmβ fvs by auto
  show "p ∈ rsettled_tuples (RSS π) (NegUntil α I β)"
    unfolding rsettled_tuples_def p pS using memS dmS by blast
qed

theorem rstate_adequate:
  "wf_rstate π M φ SS VV ⟹ VV = rverdicts (RSS π) π φ ∧ SS = rsettled_tuples (RSS π) φ"
proof (induct rule: wf_rstate.induct)
  case wf_Pred
  then show ?case using rverdicts_Pred rsettled_tuples_Pred by simp
next
  case wf_AntiJoin
  then show ?case
    using rverdicts_AntiJoin rsettled_tuples_AntiJoin by (auto simp: wf_antijoini_r_def)
next
  case wf_Union
  then show ?case
    using rverdicts_Union rsettled_tuples_Union by (auto simp: wf_unioni_r_def)
next
  case wf_Join
  then show ?case
    using rverdicts_Join rsettled_tuples_Join by (auto simp: wf_joini_r_def SSJ_def)
next
  case wf_FilterEq
  then show ?case using rverdicts_FilterEq rsettled_tuples_FilterEq by auto
next
  case wf_ExtendEq
  then show ?case using rverdicts_ExtendEq rsettled_tuples_ExtendEq by auto
next
  case wf_Equality
  then show ?case using rverdicts_Equality rsettled_tuples_Equality by simp
next
  case wf_Exists
  then show ?case using rverdicts_Exists rsettled_tuples_Exists by (auto simp: wf_existsi_r_def)
next
  case wf_Prev
  then show ?case using rverdicts_Prev rsettled_tuples_Prev by simp
next
  case wf_Next
  then show ?case using rverdicts_Next rsettled_tuples_Next by simp
next
  case (wf_Since M M_α M_β outp proj I n obs dnα dnβ vα vβ π α ooovα β ooovβ)
  then show ?case
    using rverdicts_Since[OF wf_Since.hyps(11) RSS_fv_settled]
      rsettled_tuples_Since[OF wf_Since.hyps(11)]
    by simp
next
  case (wf_Until M M_α M_β outp proj I n obs dnα dnβ vα vβ π α ooovα β ooovβ)
  then show ?case
    using rverdicts_Until[OF wf_Until.hyps(11) RSS_fv_settled]
      rsettled_tuples_Until[OF wf_Until.hyps(11)]
    by simp
next
  case (wf_NegSince M M_α M_β outp proj I n obs dnα dnβ vα vβ π α ooovα β ooovβ)
  then show ?case
    using rverdicts_NegSince[OF wf_NegSince.hyps(11)]
      rsettled_tuples_NegSince[OF wf_NegSince.hyps(11)]
    by simp
next
  case (wf_NegUntil M M_α M_β outp proj I n obs dnα dnβ vα vβ π α ooovα β ooovβ)
  then show ?case
    using rverdicts_NegUntil[OF wf_NegUntil.hyps(11)]
      rsettled_tuples_NegUntil[OF wf_NegUntil.hyps(11)]
    by simp
qed

end
