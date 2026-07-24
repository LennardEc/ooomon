theory TemporalRefined
  imports BaseRefined ObsToolkit
begin

section ‹W-T0 — the timestamp substrate for the temporal operators›

text ‹The temporal operators are the first refined operators to ACT on a @{const rinput.TS}
  token rather than pass it through.  Each maintains a per-operator timestamp map
  @{term "tm :: tp ⇀ nat"}, kept equal to @{term "rτ π"} by the TS protocol (every TS pin
  reaches the inner operator through @{const rii}).  From @{term tm} it recomputes the trace's
  timestamp bounds: crucially, @{const rupper}'s ‹x < rlength› cut is redundant because
  @{term "rτ π x = None"} beyond the length, so both bounds depend only on @{const rτ} and are
  therefore reconstructible operator-side.›

subsection ‹Operator-side bounds and their agreement with the trace bounds›

definition tlower :: "(tp ⇀ nat) ⇒ tp ⇒ nat" where
  "tlower tm i = Max (insert 0 (Option.these (tm ` {x. x ≤ i})))"

definition tupper :: "(tp ⇀ nat) ⇒ tp ⇒ enat" where
  "tupper tm i = Min (insert ∞ (enat ` Option.these (tm ` {x. i ≤ x})))"

lemma rτ_none_beyond: "rlength π ≤ i ⟹ rτ π i = None"
  by transfer auto

lemma tlower_rt: "tlower (rτ π) i = rlower π i"
  by (simp add: tlower_def rlower_def)

lemma these_upper_restrict:
  "Option.these (rτ π ` {x. i ≤ x}) = Option.these (rτ π ` {x. i ≤ x ∧ x < rlength π})"
  by (smt (verit) Collect_cong Option.these_def image_iff mem_Collect_eq rτ_rlength)

lemma tupper_rt: "tupper (rτ π) i = rupper π i"
  by (simp add: tupper_def rupper_def these_upper_restrict)

subsection ‹Monotonicity of the known timestamps›

lemma rτ_Some_mono:
  assumes "rτ π i = Some τ1" and "rτ π j = Some τ2" and "i ≤ j"
  shows "τ1 ≤ τ2"
  using assms
proof (transfer fixing: i j, goal_cases)
  case (1 π τ1 τ2)
  obtain tps st where cd: "π = (tps, st)" by fastforce
  from 1(1) cd have S: "sorted (map (the ∘ snd) (filter (λx. snd x ≠ None) tps))" by simp
  from 1(2) cd have hi: "(if i < length tps then snd (tps ! i) else None) = Some τ1" by simp
  from 1(3) cd have hj: "(if j < length tps then snd (tps ! j) else None) = Some τ2" by simp
  from 1(4) have ij: "i ≤ j" .
  have il: "i < length tps" and it: "snd (tps ! i) = Some τ1" using hi by (auto split: if_splits)
  have jl: "j < length tps" and jt: "snd (tps ! j) = Some τ2" using hj by (auto split: if_splits)
  let ?P = "λx. snd x ≠ None"
  have Pi: "?P (tps ! i)" and Pj: "?P (tps ! j)" using it jt by auto
  have r_le: "reindex ?P tps i ≤ reindex ?P tps j" by (rule reindex_mono[OF jl Pi Pj ij])
  have r_len: "reindex ?P tps j < length (filter ?P tps)" by (simp add: jl jt reindex_le_length)
  have e1: "map (the ∘ snd) (filter ?P tps) ! reindex ?P tps i = τ1"
    by (simp add: filter_reindex il it reindex_le_length)
  have e2: "map (the ∘ snd) (filter ?P tps) ! reindex ?P tps j = τ2"
    by (simp add: filter_reindex jl jt reindex_le_length)
  from S r_le r_len e1 e2 show ?case by (metis length_map sorted_nth_mono)
qed

subsection ‹How the trace bounds move under a ‹TS› pin›

lemma extend_rt_TS_rτ_upd:
  assumes ext: "extend_rt (rpin.TS i t) π = Some π'"
  shows "rτ π' = (rτ π)(i ↦ t)"
  by (rule HOL.ext) (simp add: extend_rt_TS_facts(1)[OF ext])

lemma extend_rt_TS_rlower:
  assumes ext: "extend_rt (rpin.TS i t) π = Some π'"
  shows "rlower π' m = (if i ≤ m then max (rlower π m) t else rlower π m)"
proof -
  have tau: "⋀k. rτ π' k = (if k = i then Some t else rτ π k)"
    using extend_rt_TS_facts(1)[OF ext] .
  have tn: "rτ π i = None" using extend_rt_Some_valid[OF ext] by simp
  show ?thesis
  proof (cases "i ≤ m")
    case False
    then have "rτ π' ` {x. x ≤ m} = rτ π ` {x. x ≤ m}"
      by (intro image_cong refl) (auto simp: tau)
    then show ?thesis using False by (simp add: rlower_def)
  next
    case True
    have fin: "finite (Option.these (rτ π ` {x. x ≤ m}))"
      by (simp add: Option.these_def)
    have img: "Option.these (rτ π' ` {x. x ≤ m}) = insert t (Option.these (rτ π ` {x. x ≤ m}))"
    proof
      show "Option.these (rτ π' ` {x. x ≤ m}) ⊆ insert t (Option.these (rτ π ` {x. x ≤ m}))"
        by (auto simp: tau Option.these_def image_iff split: if_splits)
      show "insert t (Option.these (rτ π ` {x. x ≤ m})) ⊆ Option.these (rτ π' ` {x. x ≤ m})"
      proof
        fix u assume "u ∈ insert t (Option.these (rτ π ` {x. x ≤ m}))"
        then consider "u = t" | x where "x ≤ m" "rτ π x = Some u"
          by (auto simp: Option.these_def image_iff) (metis option.sel)
        then show "u ∈ Option.these (rτ π' ` {x. x ≤ m})"
        proof cases
          case 1
          then show ?thesis using True by (force simp: tau Option.these_def image_iff)
        next
          case (2 x)
          then have "x ≠ i" using tn by auto
          then have "rτ π' x = Some u" using 2 by (simp add: tau)
          then show ?thesis using 2 by (force simp: Option.these_def image_iff)
        qed
      qed
    qed
    have "rlower π' m = Max (insert t (insert 0 (Option.these (rτ π ` {x. x ≤ m}))))"
      by (simp add: rlower_def img insert_commute)
    also have "… = max t (Max (insert 0 (Option.these (rτ π ` {x. x ≤ m}))))"
      using fin by simp
    finally show ?thesis using True by (simp add: rlower_def max.commute)
  qed
qed

lemma extend_rt_TS_rupper:
  assumes ext: "extend_rt (rpin.TS i t) π = Some π'"
  shows "rupper π' m = (if m ≤ i then min (rupper π m) (enat t) else rupper π m)"
proof -
  have tau: "⋀k. rτ π' k = (if k = i then Some t else rτ π k)"
    using extend_rt_TS_facts(1)[OF ext] .
  have tn: "rτ π i = None" using extend_rt_Some_valid[OF ext] by simp
  have fin: "finite (Option.these (rτ π ` {x. m ≤ x}))"
    unfolding these_upper_restrict by (simp add: Option.these_def)
  show ?thesis
  proof (cases "m ≤ i")
    case False
    then have "rτ π' ` {x. m ≤ x} = rτ π ` {x. m ≤ x}"
      by (intro image_cong refl) (auto simp: tau)
    then show ?thesis using False
      by (simp add: rupper_def[folded tupper_rt[unfolded tupper_def]] tupper_def tupper_rt[symmetric])
  next
    case True
    have img: "Option.these (rτ π' ` {x. m ≤ x}) = insert t (Option.these (rτ π ` {x. m ≤ x}))"
    proof
      show "Option.these (rτ π' ` {x. m ≤ x}) ⊆ insert t (Option.these (rτ π ` {x. m ≤ x}))"
        by (auto simp: tau Option.these_def image_iff split: if_splits)
      show "insert t (Option.these (rτ π ` {x. m ≤ x})) ⊆ Option.these (rτ π' ` {x. m ≤ x})"
      proof
        fix u assume "u ∈ insert t (Option.these (rτ π ` {x. m ≤ x}))"
        then consider "u = t" | x where "m ≤ x" "rτ π x = Some u"
          by (auto simp: Option.these_def image_iff) (metis option.sel)
        then show "u ∈ Option.these (rτ π' ` {x. m ≤ x})"
        proof cases
          case 1
          then show ?thesis using True by (force simp: tau Option.these_def image_iff)
        next
          case (2 x)
          then have "x ≠ i" using tn by auto
          then have "rτ π' x = Some u" using 2 by (simp add: tau)
          then show ?thesis using 2 by (force simp: Option.these_def image_iff)
        qed
      qed
    qed
    have "tupper (rτ π') m = Min (insert (enat t) (insert ∞ (enat ` Option.these (rτ π ` {x. m ≤ x}))))"
      by (simp add: tupper_def img insert_commute image_insert)
    also have "… = min (enat t) (Min (insert ∞ (enat ` Option.these (rτ π ` {x. m ≤ x}))))"
      by (rule Min_insert) (use fin in auto)
    finally show ?thesis using True
      by (simp add: tupper_rt[symmetric] tupper_def min.commute)
  qed
qed

subsection ‹Compatibility of the two bounds›

lemma rlower_le_rupper: "enat (rlower π i) ≤ rupper π i"
proof -
  have finlo: "finite (insert 0 (Option.these (rτ π ` {x. x ≤ i})))"
    by (simp add: Option.these_def)
  have finup: "finite (insert ∞ (enat ` Option.these (rτ π ` {x. i ≤ x})))"
    unfolding these_upper_restrict by (simp add: Option.these_def)
  have main: "enat (rlower π i) ≤ b"
    if b: "b ∈ insert ∞ (enat ` Option.these (rτ π ` {x. i ≤ x}))" for b
  proof -
    from b consider "b = ∞" | u y where "b = enat u" "i ≤ y" "rτ π y = Some u"
      by (auto simp: Option.these_def image_iff) (metis option.sel)
    then show ?thesis
    proof cases
      case 1 then show ?thesis by simp
    next
      case (2 u y)
      have au: "a ≤ u" if a: "a ∈ insert 0 (Option.these (rτ π ` {x. x ≤ i}))" for a
      proof -
        from a consider "a = 0" | x where "x ≤ i" "rτ π x = Some a"
          by (auto simp: Option.these_def image_iff) (metis option.sel)
        then show ?thesis
        proof cases
          case 1 then show ?thesis by simp
        next
          case (2 x)
          then show ?thesis
            using rτ_Some_mono[OF 2(2) ‹rτ π y = Some u›] ‹x ≤ i› ‹i ≤ y› by simp
        qed
      qed
      have "rlower π i ≤ u"
        unfolding rlower_def using finlo au by (subst Max_le_iff) auto
      then show ?thesis using 2 by simp
    qed
  qed
  have "enat (rlower π i) ≤ Min (insert ∞ (enat ` Option.these (rτ π ` {x. i ≤ x})))"
    using finup main by (subst Min_ge_iff) auto
  then show ?thesis unfolding tupper_rt[symmetric] tupper_def .
qed

subsection ‹The conservative interval-window certainty test›

text ‹The declarative interval test is a universal quantification over all timestamps
  consistent with the current bounds — TRUE once the bounds are tight enough to force interval
  membership.  These are the operator-side readings; @{thm [source] tlower_rt}/@{thm [source]
  tupper_rt} make them agree with the semantics' @{const rlower}/@{const rupper} form.›

definition prev_qual :: "ℐ ⇒ (tp ⇀ nat) ⇒ tp ⇒ bool" where
  "prev_qual I tm i = (∀τ τ'. tlower tm i ≤ τ ⟶ enat τ ≤ tupper tm i ⟶
      tlower tm (i - 1) ≤ τ' ⟶ enat τ' ≤ tupper tm (i - 1) ⟶ mem (τ - τ') I)"

definition next_qual :: "ℐ ⇒ (tp ⇀ nat) ⇒ tp ⇒ bool" where
  "next_qual I tm i = (∀τ τ'. tlower tm i ≤ τ ⟶ enat τ ≤ tupper tm i ⟶
      tlower tm (Suc i) ≤ τ' ⟶ enat τ' ≤ tupper tm (Suc i) ⟶ mem (τ' - τ) I)"

lemma ooomon_rt_Prev_qual:
  "ooomon_rt S π v (Suc j) (Prev I β) = (prev_qual I (rτ π) (Suc j) ∧ ooomon_rt S π v j β)"
  by (simp add: prev_qual_def tlower_rt tupper_rt)

lemma ooomon_rt_Prev_zero: "ooomon_rt S π v 0 (Prev I β) = False"
  by simp

lemma ooomon_rt_Next_qual:
  "ooomon_rt S π v i (Next I β) = (next_qual I (rτ π) i ∧ ooomon_rt S π v (Suc i) β)"
  by (simp add: next_qual_def tlower_rt tupper_rt)

section ‹The observation sequence as the operator-side timestamp carrier›

text ‹The temporal operators do not carry the raw map @{term "rτ π"}: they carry an observation
  sequence.  A learned timestamp is its own witness — inserting @{term "Literal tp ts"} bounds
  every earlier point above by ‹ts› and every later point below by ‹ts› through the split
  interval entries, with no watermark anywhere — and the protocol's assumption that every
  timestamp eventually arrives is what closes the gaps.  The coupling below mirrors the frozen
  ‹obs_reflects_trace›: known timestamps are exactly the ‹Literal› covers, and the approximate
  ranges are exactly the trace bounds.›

definition robs_reflects :: "'a rtrace ⇒ obs_seq ⇒ bool" where
  "robs_reflects π obs ⟷
     (∀k t. rτ π k = Some t ⟶ find (inside_tp k) obs = Some (Literal k t)) ∧
     (∀k t. find (inside_tp k) obs = Some (Literal k t) ⟶ rτ π k = Some t) ∧
     (∀k. approximate_ts k obs = (rlower π k, rupper π k))"

lemma robs_reflects_cong:
  assumes refl: "robs_reflects π obs" and tau: "rτ π' = rτ π"
  shows "robs_reflects π' obs"
proof -
  have lo: "rlower π' = rlower π" by (rule HOL.ext) (metis tau tlower_rt)
  have up: "rupper π' = rupper π" by (rule HOL.ext) (metis tau tupper_rt)
  show ?thesis using refl unfolding robs_reflects_def tau lo up .
qed

lemma robs_reflects_Val:
  "robs_reflects π obs ⟹ extend_rt (rpin.Val p i v) π = Some π' ⟹ robs_reflects π' obs"
  using extend_rt_Val_facts(2) robs_reflects_cong by blast

lemma robs_reflects_Adv:
  "robs_reflects π obs ⟹ extend_rt (rpin.Adv A) π = Some π' ⟹ robs_reflects π' obs"
  using extend_rt_Adv_facts(2) robs_reflects_cong by blast

lemma robs_reflects_TS_conditions:
  assumes refl: "robs_reflects π obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS tp t) π = Some π'"
  shows "(∀u. obs ! (find_index_obs tp compare_tp obs) ≠ Literal tp u)
       ∧ fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) ≤ t
       ∧ enat t ≤ snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
proof -
  have B: "⋀k u. find (inside_tp k) obs = Some (Literal k u) ⟹ rτ π k = Some u"
    and C: "⋀k. approximate_ts k obs = (rlower π k, rupper π k)"
    using refl unfolding robs_reflects_def by blast+
  have vnone: "rτ π tp = None" and vlo: "rlower π tp ≤ t" and vhi: "enat t ≤ rupper π tp"
    using extend_rt_Some_valid[OF ext] by simp_all
  have idx: "obs ! (find_index_obs tp compare_tp obs) = obs_cover tp obs"
    by (rule find_index_obs_cover[OF wfobs])
  have cvm: "obs_cover tp obs ∈ set obs" and cvi: "inside_tp tp (obs_cover tp obs)"
    using obs_cover_mem_inside[OF wfobs] by auto
  have cvr: "to_ts_range (obs_cover tp obs) = (rlower π tp, rupper π tp)"
    using approximate_ts_cover[OF wfobs cvi cvm] C[of tp] by simp
  have notlit: "∀u. obs ! (find_index_obs tp compare_tp obs) ≠ Literal tp u"
  proof (intro allI notI)
    fix u assume "obs ! (find_index_obs tp compare_tp obs) = Literal tp u"
    hence "obs_cover tp obs = Literal tp u" using idx by simp
    hence "find (inside_tp tp) obs = Some (Literal tp u)" using wf_obs_seq_find[OF wfobs] by simp
    hence "rτ π tp = Some u" by (rule B)
    thus False using vnone by simp
  qed
  have tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) ≤ t"
    using idx cvr vlo by simp
  have tshi: "enat t ≤ snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    using idx cvr vhi by simp
  show ?thesis using notlit tslo tshi by blast
qed

lemma robs_reflects_TS:
  assumes refl: "robs_reflects π obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS tp t) π = Some π'"
  shows "robs_reflects π' (insert_into_obsseq tp t obs)"
proof -
  let ?cv = "obs_cover tp obs"
  let ?obs' = "insert_into_obsseq tp t obs"
  have A: "⋀k u. rτ π k = Some u ⟹ find (inside_tp k) obs = Some (Literal k u)"
    and B: "⋀k u. find (inside_tp k) obs = Some (Literal k u) ⟹ rτ π k = Some u"
    and C: "⋀k. approximate_ts k obs = (rlower π k, rupper π k)"
    using refl unfolding robs_reflects_def by blast+
  have vnone: "rτ π tp = None" and vlo: "rlower π tp ≤ t" and vhi: "enat t ≤ rupper π tp"
    using extend_rt_Some_valid[OF ext] by simp_all
  have nl: "⋀u. obs ! (find_index_obs tp compare_tp obs) ≠ Literal tp u"
    and lo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) ≤ t"
    and hi: "enat t ≤ snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    using robs_reflects_TS_conditions[OF refl wfobs ext] by blast+
  have idx: "obs ! (find_index_obs tp compare_tp obs) = ?cv" by (rule find_index_obs_cover[OF wfobs])
  have cvm: "?cv ∈ set obs" and cvi: "inside_tp tp ?cv" using obs_cover_mem_inside[OF wfobs] by auto
  have cvr: "to_ts_range ?cv = (rlower π tp, rupper π tp)"
    using approximate_ts_cover[OF wfobs cvi cvm] C[of tp] by simp
  have tau: "⋀m. rτ π' m = (if m = tp then Some t else rτ π m)"
    using extend_rt_TS_facts(1)[OF ext] .
  have wlo: "⋀m. rlower π' m = (if tp ≤ m then max (rlower π m) t else rlower π m)"
    using extend_rt_TS_rlower[OF ext] .
  have wup: "⋀m. rupper π' m = (if m ≤ tp then min (rupper π m) (enat t) else rupper π m)"
    using extend_rt_TS_rupper[OF ext] .
  have A': "⋀k u. rτ π' k = Some u ⟹ find (inside_tp k) ?obs' = Some (Literal k u)"
  proof -
    fix k u assume ku: "rτ π' k = Some u"
    show "find (inside_tp k) ?obs' = Some (Literal k u)"
    proof (cases "k = tp")
      case True
      have "u = t" using ku tau True by simp
      thus ?thesis using insert_cover_at[OF wfobs nl lo hi] True by simp
    next
      case False
      have old: "rτ π k = Some u" using ku tau False by simp
      have fk: "find (inside_tp k) obs = Some (Literal k u)" by (rule A[OF old])
      have memk: "Literal k u ∈ set obs" using fk by (metis find_Some_iff nth_mem)
      have nik: "¬ inside_tp k ?cv"
      proof
        assume "inside_tp k ?cv"
        hence "Literal k u = ?cv" by (intro cover_entry_unique[OF wfobs memk cvm]) simp_all
        hence "inside_tp tp (Literal k u)" using cvi by simp
        thus False using False by simp
      qed
      show ?thesis using insert_cover_preserve[OF wfobs nl lo hi nik] fk by simp
    qed
  qed
  have B': "⋀k u. find (inside_tp k) ?obs' = Some (Literal k u) ⟹ rτ π' k = Some u"
  proof -
    fix k u assume F: "find (inside_tp k) ?obs' = Some (Literal k u)"
    show "rτ π' k = Some u"
    proof (cases "k = tp")
      case True
      have "Some (Literal tp t) = Some (Literal k u)"
        using insert_cover_at[OF wfobs nl lo hi] F True by simp
      thus ?thesis using tau True by simp
    next
      case False
      show ?thesis
      proof (cases "inside_tp k ?cv")
        case ik: True
        show ?thesis
        proof (cases "k < tp")
          case True
          have "find (inside_tp k) ?obs' = Some (Interval (obs_start ?cv) (fst (to_ts_range ?cv)) (tp - 1) t)"
            by (rule insert_cover_inside_lt[OF wfobs nl lo hi ik True])
          thus ?thesis using F by simp
        next
          case fls: False
          have kgt: "tp < k" using fls False by simp
          have "∀u'. find (inside_tp k) ?obs' ≠ Some (Literal k u')"
            using insert_cover_inside_gt[OF wfobs nl lo hi ik kgt] by blast
          thus ?thesis using F by blast
        qed
      next
        case nik: False
        have "find (inside_tp k) obs = Some (Literal k u)"
          using insert_cover_preserve[OF wfobs nl lo hi nik] F by simp
        hence "rτ π k = Some u" by (rule B)
        thus ?thesis using tau False by simp
      qed
    qed
  qed
  have C': "⋀k. approximate_ts k ?obs' = (rlower π' k, rupper π' k)"
  proof -
    fix k
    show "approximate_ts k ?obs' = (rlower π' k, rupper π' k)"
    proof (cases "k = tp")
      case True
      have "find (inside_tp tp) ?obs' = Some (Literal tp t)" by (rule insert_cover_at[OF wfobs nl lo hi])
      hence l: "approximate_ts tp ?obs' = (t, enat t)"
        by (simp add: approximate_ts_def del: inside_tp.simps)
      have rlo: "rlower π' tp = t" using wlo[of tp] vlo by (simp add: max_absorb2)
      have rup: "rupper π' tp = enat t" using wup[of tp] vhi by (simp add: min_absorb2)
      show ?thesis using l rlo rup True by simp
    next
      case kne: False
      show ?thesis
      proof (cases "inside_tp k ?cv")
        case ik: True
        have samewin: "rlower π k = rlower π tp ∧ rupper π k = rupper π tp"
          using approximate_ts_cover[OF wfobs ik cvm] C[of k] cvr by simp
        show ?thesis
        proof (cases "k < tp")
          case True
          have "find (inside_tp k) ?obs' = Some (Interval (obs_start ?cv) (fst (to_ts_range ?cv)) (tp - 1) t)"
            by (rule insert_cover_inside_lt[OF wfobs nl lo hi ik True])
          hence l: "approximate_ts k ?obs' = (fst (to_ts_range ?cv), enat t)"
            by (simp add: approximate_ts_def del: inside_tp.simps)
          have lo'': "rlower π' k = rlower π k" using wlo True by simp
          have kle: "k ≤ tp" using True by simp
          have up'': "rupper π' k = enat t"
            using wup[of k] kle samewin vhi by (simp add: min_absorb2)
          show ?thesis using l lo'' up'' samewin cvr by simp
        next
          case fls: False
          have kgt: "tp < k" using fls kne by simp
          have l: "approximate_ts k ?obs' = (t, snd (to_ts_range ?cv))"
            using insert_cover_inside_gt[OF wfobs nl lo hi ik kgt] by blast
          have kge: "tp ≤ k" using kgt by simp
          have lo'': "rlower π' k = t"
            using wlo[of k] kge samewin vlo by (simp add: max_absorb2)
          have up'': "rupper π' k = rupper π k" using wup kgt by simp
          show ?thesis using l lo'' up'' samewin cvr by simp
        qed
      next
        case nik: False
        have same: "approximate_ts k ?obs' = approximate_ts k obs"
          using insert_cover_preserve[OF wfobs nl lo hi nik]
          by (simp add: approximate_ts_def del: inside_tp.simps)
        let ?ck = "obs_cover k obs"
        have ckm: "?ck ∈ set obs" and cki: "inside_tp k ?ck" using obs_cover_mem_inside[OF wfobs] by auto
        have ckr: "to_ts_range ?ck = (rlower π k, rupper π k)"
          using approximate_ts_cover[OF wfobs cki ckm] C[of k] by simp
        have nitp: "¬ inside_tp tp ?ck"
        proof
          assume "inside_tp tp ?ck"
          hence "?ck = ?cv" by (intro cover_entry_unique[OF wfobs ckm cvm _ cvi])
          thus False using nik cki by simp
        qed
        from nik consider (before) "k < obs_start ?cv" | (after) "¬ is_Inf ?cv ∧ obs_end ?cv < k"
          by (cases "obs_cover tp obs") (auto simp: nat_neq_iff)
        thus "approximate_ts k ?obs' = (rlower π' k, rupper π' k)"
        proof cases
          case before
          have klt: "k < tp" using before cvi by (cases "obs_cover tp obs") auto
          have ord: "snd (to_ts_range ?ck) ≤ enat (fst (to_ts_range ?cv))"
            by (rule cover_order[OF wfobs klt nitp])
          have uple: "rupper π k ≤ enat t" using ord ckr cvr vlo
            by simp (metis enat_ord_simps(1) order_trans)
          have kle2: "k ≤ tp" using klt by simp
          have up'': "rupper π' k = rupper π k"
            using wup[of k] kle2 uple by (simp add: min_absorb1)
          have lo'': "rlower π' k = rlower π k" using wlo klt by simp
          show ?thesis using same C[of k] lo'' up'' by simp
        next
          case after
          have kgt: "tp < k" using after cvi by (cases "obs_cover tp obs") auto
          have ord: "snd (to_ts_range ?cv) ≤ enat (fst (to_ts_range ?ck))"
            by (rule cover_order[OF wfobs kgt nik])
          have tge: "t ≤ rlower π k" using ord ckr cvr vhi
            by simp (metis enat_ord_simps(1) order_trans)
          have kge2: "tp ≤ k" using kgt by simp
          have lo'': "rlower π' k = rlower π k"
            using wlo[of k] kge2 tge by (simp add: max_absorb1)
          have up'': "rupper π' k = rupper π k" using wup kgt by simp
          show ?thesis using same C[of k] lo'' up'' by simp
        qed
      qed
    qed
  qed
  show ?thesis unfolding robs_reflects_def using A' B' C' by blast
qed

subsection ‹The executable certainty test agrees with the semantic window›

lemma tp_qualifies_window_rt:
  assumes refl: "robs_reflects π obs"
  shows "tp_qualifies I obs j i ⟷
         (∀τ τ'. rlower π i ≤ τ ⟶ enat τ ≤ rupper π i ⟶
                 rlower π j ≤ τ' ⟶ enat τ' ≤ rupper π j ⟶ mem (τ - τ') I)"
proof -
  have ats: "⋀k. approximate_ts k obs = (rlower π k, rupper π k)"
    using refl unfolding robs_reflects_def by blast
  have q_alt: "tp_qualifies I obs j i ⟷
     (left I = 0 ∨ rupper π j + enat (left I) ≤ enat (rlower π i))
     ∧ rupper π i ≤ enat (rlower π j) + right I"
    unfolding tp_qualifies_def ats by simp
  have nei: "enat (rlower π i) ≤ rupper π i" by (rule rlower_le_rupper)
  have nej: "enat (rlower π j) ≤ rupper π j" by (rule rlower_le_rupper)
  show ?thesis
  proof
    assume q: "tp_qualifies I obs j i"
    show "∀τ τ'. rlower π i ≤ τ ⟶ enat τ ≤ rupper π i ⟶
                 rlower π j ≤ τ' ⟶ enat τ' ≤ rupper π j ⟶ mem (τ - τ') I"
    proof (intro allI impI)
      fix τ τ' assume ti: "rlower π i ≤ τ" and tiu: "enat τ ≤ rupper π i"
        and tj: "rlower π j ≤ τ'" and tju: "enat τ' ≤ rupper π j"
      have R: "enat (τ - τ') ≤ right I"
      proof -
        have "enat τ ≤ enat (rlower π j) + right I" using tiu q q_alt by auto
        hence "enat (τ - rlower π j) ≤ right I" by (cases "right I") auto
        moreover have "τ - τ' ≤ τ - rlower π j" using tj by (simp add: diff_le_mono2)
        ultimately show ?thesis by (meson enat_ord_simps(1) order_trans)
      qed
      have L: "left I ≤ τ - τ'"
      proof (cases "left I = 0")
        case True thus ?thesis by simp
      next
        case False
        hence "rupper π j + enat (left I) ≤ enat (rlower π i)" using q q_alt by auto
        then obtain u where uj: "rupper π j = enat u" and ul: "u + left I ≤ rlower π i"
          by (cases "rupper π j") auto
        have "τ' ≤ u" using tju uj by simp
        thus ?thesis using ul ti by simp
      qed
      show "mem (τ - τ') I" using L R by simp
    qed
  next
    assume W: "∀τ τ'. rlower π i ≤ τ ⟶ enat τ ≤ rupper π i ⟶
                 rlower π j ≤ τ' ⟶ enat τ' ≤ rupper π j ⟶ mem (τ - τ') I"
    have R: "rupper π i ≤ enat (rlower π j) + right I"
    proof (rule ccontr)
      assume nr: "¬ rupper π i ≤ enat (rlower π j) + right I"
      then obtain r where rI: "right I = enat r" by (cases "right I") auto
      have "∃τ. rlower π i ≤ τ ∧ enat τ ≤ rupper π i ∧ rlower π j + r < τ"
      proof (cases "rupper π i")
        case (enat u)
        have "rlower π j + r < u" using nr rI enat by simp
        moreover have "rlower π i ≤ u" using nei enat by simp
        ultimately show ?thesis using enat by (intro exI[of _ u]) simp
      next
        case infinity
        show ?thesis
          by (intro exI[of _ "max (rlower π i) (rlower π j + r + 1)"]) (simp add: infinity)
      qed
      then obtain τ where t1: "rlower π i ≤ τ" and t2: "enat τ ≤ rupper π i"
        and t3: "rlower π j + r < τ" by blast
      have "mem (τ - rlower π j) I" using W[rule_format, OF t1 t2 order_refl nej] .
      hence "τ - rlower π j ≤ r" using rI by simp
      thus False using t3 by simp
    qed
    have L: "left I = 0 ∨ rupper π j + enat (left I) ≤ enat (rlower π i)"
    proof (cases "left I = 0")
      case True thus ?thesis by simp
    next
      case False
      have "rupper π j + enat (left I) ≤ enat (rlower π i)"
      proof (cases "rupper π j")
        case infinity
        let ?t = "max (rlower π j) (rlower π i)"
        have "mem (rlower π i - ?t) I"
          using W[rule_format, OF order_refl nei, of ?t] by (simp add: infinity)
        hence "left I ≤ rlower π i - ?t" by simp
        hence "left I = 0" by simp
        thus ?thesis using False by simp
      next
        case (enat u)
        have lju: "rlower π j ≤ u" using nej enat by simp
        have "mem (rlower π i - u) I"
          using W[rule_format, OF order_refl nei lju] enat by simp
        hence "left I ≤ rlower π i - u" by simp
        hence "u + left I ≤ rlower π i" using False by simp
        thus ?thesis using enat by simp
      qed
      thus ?thesis by simp
    qed
    show "tp_qualifies I obs j i" using L R q_alt by simp
  qed
qed

lemma special_certain_rt_Past:
  assumes refl: "robs_reflects π obs"
  shows "special_certain Temporal.Past I obs j = prev_qual I (rτ π) (Suc j)"
  unfolding special_certain_def prev_qual_def
  using tp_qualifies_window_rt[OF refl, of I j "j + 1"]
  by (simp add: tlower_rt tupper_rt)

lemma special_certain_rt_Future:
  assumes refl: "robs_reflects π obs"
  shows "special_certain Temporal.Future I obs (Suc i) = next_qual I (rτ π) i"
  unfolding special_certain_def next_qual_def
  using tp_qualifies_window_rt[OF refl, of I i "Suc i"]
  by (simp add: tlower_rt tupper_rt) blast

subsection ‹Shared operator-side utilities›

lemma val_set_append:
  "{(w, j). routput.Val j w ∈ set (a @ b)}
     = {(w, j). routput.Val j w ∈ set a} ∪ {(w, j). routput.Val j w ∈ set b}"
  by auto

definition obs_known :: "obs_seq ⇒ tp ⇒ bool" where
  "obs_known obs i ⟷ (∃t. find (inside_tp i) obs = Some (Literal i t))"

lemma obs_known_rt:
  assumes refl: "robs_reflects π obs"
  shows "obs_known obs i ⟷ rτ π i ≠ None"
proof
  assume "obs_known obs i"
  then obtain t where "find (inside_tp i) obs = Some (Literal i t)"
    unfolding obs_known_def by blast
  then have "rτ π i = Some t" using refl unfolding robs_reflects_def by blast
  then show "rτ π i ≠ None" by simp
next
  assume "rτ π i ≠ None"
  then obtain t where "rτ π i = Some t" by blast
  then have "find (inside_tp i) obs = Some (Literal i t)"
    using refl unfolding robs_reflects_def by blast
  then show "obs_known obs i" unfolding obs_known_def by blast
qed

lemma obs_known_exact:
  assumes "obs_known obs k"
  shows "snd (approximate_ts k obs) = enat (fst (approximate_ts k obs))"
proof -
  from assms obtain t where "find (inside_tp k) obs = Some (Literal k t)"
    unfolding obs_known_def by blast
  then show ?thesis by (simp add: approximate_ts_def del: inside_tp.simps)
qed

lemma extend_rt_TS_rτ_le:
  assumes ext: "extend_rt (rpin.TS i t) π = Some π'"
  shows "rτ π ⊆⇩m rτ π'"
proof -
  have tn: "rτ π i = None" using extend_rt_Some_valid[OF ext] by simp
  show ?thesis
    unfolding extend_rt_TS_rτ_upd[OF ext] map_le_def using tn by (auto simp: dom_def)
qed

lemma tp_qualifies_TS_mono:
  assumes refl: "robs_reflects π obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS i t) π = Some π'"
      and q: "tp_qualifies I obs j k"
  shows "tp_qualifies I (insert_into_obsseq i t obs) j k"
proof -
  have nl: "⋀u. obs ! (find_index_obs i compare_tp obs) ≠ Literal i u"
    and lo: "fst (to_ts_range (obs ! (find_index_obs i compare_tp obs))) ≤ t"
    and hi: "enat t ≤ snd (to_ts_range (obs ! (find_index_obs i compare_tp obs)))"
    using robs_reflects_TS_conditions[OF refl wfobs ext] by blast+
  show ?thesis by (rule approximation_obs_mono[OF wfobs nl lo hi q])
qed

lemma tp_qualifies_TS_det:
  assumes refl: "robs_reflects π obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS i t) π = Some π'"
      and kj: "obs_known obs j" and kk: "obs_known obs k"
  shows "tp_qualifies I (insert_into_obsseq i t obs) j k = tp_qualifies I obs j k"
proof -
  have nl: "⋀u. obs ! (find_index_obs i compare_tp obs) ≠ Literal i u"
    and lo: "fst (to_ts_range (obs ! (find_index_obs i compare_tp obs))) ≤ t"
    and hi: "enat t ≤ snd (to_ts_range (obs ! (find_index_obs i compare_tp obs)))"
    using robs_reflects_TS_conditions[OF refl wfobs ext] by blast+
  have e1: "approximate_ts j (insert_into_obsseq i t obs) = approximate_ts j obs"
    by (rule approximate_ts_insert_exact[OF wfobs nl lo hi obs_known_exact[OF kj]])
  have e2: "approximate_ts k (insert_into_obsseq i t obs) = approximate_ts k obs"
    by (rule approximate_ts_insert_exact[OF wfobs nl lo hi obs_known_exact[OF kk]])
  show ?thesis unfolding tp_qualifies_def using e1 e2 by simp
qed

end
