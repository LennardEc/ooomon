theory EndToEndRefined
  imports AdequacyRefined RefinedTruth
begin

section ‹End-to-end soundness and completeness of the refined monitor against ‹ooosat››

text ‹This theory closes the loop for the refined per-valuation monitor.  The adequacy
  layer (@{thm [source] rstate_adequate}) equates the monitor's announced verdict and settled
  sets with the semantic sets @{term "rverdicts (RSS π) π"} / @{term "rsettled_tuples (RSS π)"}.
  The refined truth bridge (@{thm [source] ooomon_rt_sound}, @{thm [source] ooomon_rt_complete})
  relates @{term ooomon_rt} at any coherent family to MFODL truth @{term ooosat} on a real
  trace.  The one missing connective is that the monitor's achieved family @{term "RSS π"} is
  coherent; once that is established the two halves compose into a soundness and completeness
  statement of the compiled network against @{term ooosat}.›

subsection ‹Two purely trace-side timestamp facts›

text ‹At a known time-point the upper bound cannot exceed the timestamp, and the lower bound at
  a later point is at least any earlier known timestamp.  Both are read off the finite
  minimum/maximum over the known timestamps and need no complete trace.›

lemma rupper_le_rτ:
  assumes t: "rτ π i = Some u"
  shows "rupper π i ≤ enat u"
proof -
  have len: "i < rlength π" using rτ_rlength[of π i] t by simp
  have "{x. i ≤ x ∧ x < rlength π} = {i ..< rlength π}" by auto
  hence fin: "finite (insert ∞ (enat ` (Option.these (rτ π ` {x. x ≥ i ∧ x < rlength π}))))"
    by (simp add: Option.these_def)
  have mem: "enat u ∈ insert ∞ (enat ` (Option.these (rτ π ` {x. x ≥ i ∧ x < rlength π})))"
    using t len by (force simp: Option.these_def)
  show ?thesis unfolding rupper_def using fin mem by (rule Min_le)
qed

lemma rτ_le_rlower:
  assumes t: "rτ π h = Some u" and hj: "h ≤ j"
  shows "u ≤ rlower π j"
proof -
  have fin: "finite (insert 0 (Option.these (rτ π ` {x. x ≤ j})))"
    by (simp add: Option.these_def)
  have mem: "u ∈ insert 0 (Option.these (rτ π ` {x. x ≤ j}))"
    using t hj by (force simp: Option.these_def)
  show ?thesis unfolding rlower_def using fin mem by (rule Max_ge)
qed

subsection ‹The reachability horizon bounds the future window›

text ‹If a known horizon @{term h} carries a timestamp strictly beyond everything @{term i}
  can reach through the interval, then no reachable point lies past @{term h}.  This is the
  reachability bound of the progress development, here stated for an arbitrary refined trace and
  driven only by the two facts above.›

lemma rreach_RSS_bound:
  assumes jr: "j ∈ rreach π I i"
      and hi: "i ≤ h"
      and kn: "∀k ≤ h. rτ π k ≠ None"
      and ex: "enat (the (rτ π i)) + right I < enat (the (rτ π h))"
  shows "j ≤ h"
proof (rule ccontr)
  assume "¬ j ≤ h"
  then have hj: "h ≤ j" by simp
  have "rτ π i ≠ None" using kn hi by simp
  then obtain ti where ti: "rτ π i = Some ti" by blast
  have "rτ π h ≠ None" using kn by simp
  then obtain th where th: "rτ π h = Some th" by blast
  have rj: "enat (rlower π j) ≤ rupper π i + right I"
    using jr unfolding rreach_def by simp
  have p1: "rupper π i ≤ enat ti" by (rule rupper_le_rτ[OF ti])
  have p2: "th ≤ rlower π j" by (rule rτ_le_rlower[OF th hj])
  have "enat th ≤ enat (rlower π j)" using p2 by simp
  also have "… ≤ rupper π i + right I" using rj by simp
  also have "… ≤ enat ti + right I" by (rule add_right_mono[OF p1])
  finally have le: "enat th ≤ enat ti + right I" .
  have "enat ti + right I < enat th" using ex ti th by simp
  with le show False by simp
qed

subsection ‹The achieved family is coherent›

text ‹The reachability window at a horizon-settled point sits below the horizon, so the strong
  everything-below-the-horizon settledness of @{const RSS} at a future operator restricts to the
  reachability-bounded settledness that coherence asks for.›

lemma RSS_Until_coherent:
  "RSS π (Until α I β) ⊆
     {(v, i). rτ π i ≠ None ∧
              (∀j ∈ rreach π I i. rτ π j ≠ None ∧ (v, j) ∈ RSS π β ∧
                 (∀k ∈ {i ..< j}. (v, k) ∈ RSS π α))}"
proof (rule subsetI)
  fix x assume "x ∈ RSS π (Until α I β)"
  then obtain v i where x: "x = (v, i)" and mem: "(v, i) ∈ RSS π (Until α I β)"
    by (cases x) auto
  from mem obtain h where hi: "i ≤ h" and kn: "∀j ≤ h. rτ π j ≠ None"
    and ch: "∀j ≤ h. (v, j) ∈ RSS π β ∧ (v, j) ∈ RSS π α"
    and ex: "enat (the (rτ π i)) + right I < enat (the (rτ π h))" by auto
  have tsi: "rτ π i ≠ None" using kn hi by auto
  have body: "rτ π j ≠ None ∧ (v, j) ∈ RSS π β ∧ (∀k ∈ {i ..< j}. (v, k) ∈ RSS π α)"
    if jr: "j ∈ rreach π I i" for j
  proof -
    have jh: "j ≤ h" by (rule rreach_RSS_bound[OF jr hi kn ex])
    have "rτ π j ≠ None" using kn jh by auto
    moreover have "(v, j) ∈ RSS π β" using ch jh by auto
    moreover have "∀k ∈ {i ..< j}. (v, k) ∈ RSS π α"
    proof
      fix k assume "k ∈ {i ..< j}"
      then have "k ≤ h" using jh by auto
      thus "(v, k) ∈ RSS π α" using ch by auto
    qed
    ultimately show ?thesis by blast
  qed
  show "x ∈ {(v, i). rτ π i ≠ None ∧
              (∀j ∈ rreach π I i. rτ π j ≠ None ∧ (v, j) ∈ RSS π β ∧
                 (∀k ∈ {i ..< j}. (v, k) ∈ RSS π α))}"
    unfolding x using tsi body by auto
qed

lemma RSS_NegUntil_coherent:
  "RSS π (NegUntil α I β) ⊆
     {(v, i). rτ π i ≠ None ∧
              (∀j ∈ rreach π I i. rτ π j ≠ None ∧ (v, j) ∈ RSS π β ∧
                 (∀k ∈ {i ..< j}. (v, k) ∈ RSS π α))}"
proof (rule subsetI)
  fix x assume "x ∈ RSS π (NegUntil α I β)"
  then obtain v i where x: "x = (v, i)" and mem: "(v, i) ∈ RSS π (NegUntil α I β)"
    by (cases x) auto
  from mem obtain h where hi: "i ≤ h" and kn: "∀j ≤ h. rτ π j ≠ None"
    and ch: "∀j ≤ h. (v, j) ∈ RSS π β ∧ (v, j) ∈ RSS π α"
    and ex: "enat (the (rτ π i)) + right I < enat (the (rτ π h))" by auto
  have tsi: "rτ π i ≠ None" using kn hi by auto
  have body: "rτ π j ≠ None ∧ (v, j) ∈ RSS π β ∧ (∀k ∈ {i ..< j}. (v, k) ∈ RSS π α)"
    if jr: "j ∈ rreach π I i" for j
  proof -
    have jh: "j ≤ h" by (rule rreach_RSS_bound[OF jr hi kn ex])
    have "rτ π j ≠ None" using kn jh by auto
    moreover have "(v, j) ∈ RSS π β" using ch jh by auto
    moreover have "∀k ∈ {i ..< j}. (v, k) ∈ RSS π α"
    proof
      fix k assume "k ∈ {i ..< j}"
      then have "k ≤ h" using jh by auto
      thus "(v, k) ∈ RSS π α" using ch by auto
    qed
    ultimately show ?thesis by blast
  qed
  show "x ∈ {(v, i). rτ π i ≠ None ∧
              (∀j ∈ rreach π I i. rτ π j ≠ None ∧ (v, j) ∈ RSS π β ∧
                 (∀k ∈ {i ..< j}. (v, k) ∈ RSS π α))}"
    unfolding x using tsi body by auto
qed

theorem coherent_rt_RSS: "coherent_rt π (RSS π)"
  unfolding coherent_rt_def
  using RSS_Until_coherent RSS_NegUntil_coherent
  by (auto simp: rreach_past_def)

subsection ‹The empty trace settles and verdicts nothing›

lemma rlength_rempty [simp]: "rlength rempty = 0" by transfer auto
lemma rτ_rempty [simp]: "rτ rempty i = None" by transfer auto
lemma rΓ_rempty [simp]: "rΓ rempty i = {}" by transfer auto
lemma rsettled_rempty [simp]: "rsettled rempty = {}" by transfer auto

lemma rlower_rempty [simp]: "rlower rempty k = 0"
proof -
  have "Option.these (rτ rempty ` {x. x ≤ k}) = {}" by (auto simp: Option.these_def)
  thus ?thesis unfolding rlower_def by simp
qed

lemma rupper_rempty [simp]: "rupper rempty k = ∞"
  unfolding rupper_def by (simp add: Option.these_def)

lemma RSS_rempty [simp]: "RSS rempty α = {}"
  by (induct α) auto

lemma ooomon_rt_rempty: "¬ ooomon_rt (RSS rempty) rempty v i α"
  by (induct α arbitrary: v i) (auto split: nat.splits)

lemma rverdicts_rempty [simp]: "rverdicts (RSS rempty) rempty α = {}"
  unfolding rverdicts_def using ooomon_rt_rempty by auto

lemma rsettled_tuples_rempty [simp]: "rsettled_tuples (RSS rempty) α = {}"
  unfolding rsettled_tuples_def by simp

subsection ‹The compiled network, run from the empty trace, computes exactly the verdict set›

text ‹Combining the run correctness of the operator network with semantic adequacy: after
  consuming a token list that drives the empty trace to @{term π}, the multiset of value
  outputs produced across the whole run is exactly the semantic verdict set
  @{term "rverdicts (RSS π) π φ"} of the formula at @{term π}, and the surviving network is a
  well-formed state announcing the verdict and settled sets at @{term π}.›

theorem monitor_correct_r:
  assumes wf:  "wf_rstate rempty M φ SS VV"
      and leg: "extend_rts xs rempty = Some π"
      and run: "steps M xs = (out, M')"
  shows "{(v, i). routput.Val i v ∈ set out} = rverdicts (RSS π) π φ ∧
         wf_rstate π M' φ (rsettled_tuples (RSS π) φ) (rverdicts (RSS π) π φ)"
proof -
  obtain SS' VV' where
    wf': "wf_rstate π M' φ SS' VV'" and
    vd: "{(v, i). routput.Val i v ∈ set out} = VV' - VV"
    using steps_correct_r[OF wf leg run] by blast
  have V0: "VV = {}"
    using conjunct1[OF rstate_adequate[OF wf]] by simp
  have adq': "VV' = rverdicts (RSS π) π φ ∧ SS' = rsettled_tuples (RSS π) φ"
    by (rule rstate_adequate[OF wf'])
  have "{(v, i). routput.Val i v ∈ set out} = rverdicts (RSS π) π φ"
    using vd V0 adq' by simp
  moreover have "wf_rstate π M' φ (rsettled_tuples (RSS π) φ) (rverdicts (RSS π) π φ)"
    using wf' adq' by simp
  ultimately show ?thesis by blast
qed

subsection ‹Soundness and completeness against ‹ooosat››

text ‹The end-to-end statements.  Soundness holds unconditionally: every value the network emits
  is true of every complete trace @{term σ} the input embeds into.  Completeness holds under the
  per-key progress condition @{term "(m, i) ∈ RSS π φ"}, the refinement of the prefix
  watermark @{term "i < wm π φ"}: once THIS valuation at THIS time-point is settled, a true
  verdict is reported.  The scatter relation @{term "∀p < length (fv_tra φ). v ! (fv_tra φ ! p) = t ! p"}
  relates an output tuple (values listed in @{term "fv_tra φ"} order) to a de Bruijn environment.›

theorem monitor_sound_wrt_trace_r:
  assumes wf:  "wf_rstate rempty M φ SS VV"
      and leg: "extend_rts xs rempty = Some π"
      and run: "steps M xs = (out, M')"
      and emb: "rembed π σ"
      and o:   "routput.Val i t ∈ set out"
      and v:   "∀p < length (fv_tra φ). v ! (fv_tra φ ! p) = t ! p"
  shows "ooosat σ v i φ"
proof -
  have "(t, i) ∈ rverdicts (RSS π) π φ"
    using monitor_correct_r[OF wf leg run] o by blast
  then obtain m where tm: "t = map (the o m) (fv_tra φ)"
    and mon: "ooomon_rt (RSS π) π m i φ" and dm: "FV_tra φ ⊆ dom m"
    unfolding rverdicts_def by blast
  have ag: "env_agree (FV_tra φ) m v"
    unfolding env_agree_def
  proof
    fix x assume "x ∈ FV_tra φ"
    then obtain p where p: "p < length (fv_tra φ)" and px: "fv_tra φ ! p = x"
      by (metis in_set_conv_nth)
    have "v ! x = t ! p" using v p px by auto
    also have "… = the (m x)" using tm p px by simp
    finally show "v ! x = the (m x)" .
  qed
  show ?thesis using ooomon_rt_sound[OF mon emb coherent_rt_RSS ag] .
qed

theorem monitor_complete_wrt_trace_r:
  assumes wf:  "wf_rstate rempty M φ SS VV"
      and leg: "extend_rts xs rempty = Some π"
      and run: "steps M xs = (out, M')"
      and emb: "rembed π σ"
      and cov: "(λx. Some (v ! x), i) ∈ RSS π φ"
      and sat: "ooosat σ v i φ"
  shows "routput.Val i (map (λx. v ! x) (fv_tra φ)) ∈ set out"
proof -
  let ?m = "λx. Some (v ! x)"
  have ag: "env_agree (FV_tra φ) ?m v" by (simp add: env_agree_def)
  have dm: "FV_tra φ ⊆ dom ?m" by auto
  have mon: "ooomon_rt (RSS π) π ?m i φ"
    using ooomon_rt_complete[OF sat cov emb coherent_rt_RSS ag] .
  have "(map (the o ?m) (fv_tra φ), i) ∈ rverdicts (RSS π) π φ"
    unfolding rverdicts_def using mon dm by blast
  hence "(map (λx. v ! x) (fv_tra φ), i) ∈ rverdicts (RSS π) π φ" by (simp add: comp_def)
  thus ?thesis using monitor_correct_r[OF wf leg run] by blast
qed

section ‹The compiled network as a concrete function of the formula›

text ‹A recursive compiler @{term build_r} from a formula to its initial operator network, the
  refined analogue of the frozen build.  Each leaf becomes its atomic operator; each
  compound composes the children under @{const comp_op_r} with the corresponding node operator,
  initialised with empty state (empty buffers/verdict lists, the trivial observation sequence
  @{term "[InfInterval 0 0]"}, empty settled/verdict sets).›

fun build_r :: "tra ⇒ event_data rpoperator" where
  "build_r (Pred p ts) = pred_op_r p ts"
| "build_r (Equality t1 t2) = equality_op_r t1 t2"
| "build_r (Exists α) = comp_op_r (λk::1. build_r α) (exists_op_r (fv_tra α) {} Map.empty)"
| "build_r (FilterEq α neg t1 t2) =
     comp_op_r (λk::1. build_r α) (filtereq_op_r (fv_tra α) neg t1 t2)"
| "build_r (ExtendEq α x t) =
     comp_op_r (λk::1. build_r α) (extendeq_op_r (fv_tra α) (fv_tra (ExtendEq α x t)) x t)"
| "build_r (Union α β) =
     comp_op_r (λk. if k = 1 then build_r α else build_r β)
       (union_op_r (λ_. {}) (λk. if k = 1 then fv_tra α else fv_tra β) Map.empty)"
| "build_r (Join α β) =
     comp_op_r (λk. if k = 1 then build_r α else build_r β)
       (join_op_r (λ_. {}) (λk. if k = 1 then fv_tra α else fv_tra β) (λ_. Map.empty))"
| "build_r (AntiJoin α β) =
     comp_op_r (λk. if k = 1 then build_r α else build_r β)
       (antijoin_op_r (λ_. {}) (perm_tuple (fv_tra α) (fv_tra β)) (λ_. Map.empty))"
| "build_r (Prev I β) =
     comp_op_r (λk::1. build_r β) (prev_op_r I (card (FV_tra β)) [InfInterval 0 0] {} [])"
| "build_r (Next I β) =
     comp_op_r (λk::1. build_r β) (next_op_r I (card (FV_tra β)) [InfInterval 0 0] {} [])"
| "build_r (Since α I β) =
     comp_op_r (λk. if k = 1 then build_r α else build_r β)
       (relayout_op (perm_tuple (fv_tra β) (fv_tra (Since α I β)))
         (since_op_r (perm_tuple (fv_tra β) (fv_tra α)) I (card (FV_tra β))
            [InfInterval 0 0] {} {} [] []))"
| "build_r (Until α I β) =
     comp_op_r (λk. if k = 1 then build_r α else build_r β)
       (relayout_op (perm_tuple (fv_tra β) (fv_tra (Until α I β)))
         (until_op_r (perm_tuple (fv_tra β) (fv_tra α)) I (card (FV_tra β))
            [InfInterval 0 0] {} {} [] []))"
| "build_r (NegSince α I β) =
     comp_op_r (λk. if k = 1 then build_r α else build_r β)
       (relayout_op (perm_tuple (fv_tra β) (fv_tra (NegSince α I β)))
         (negsince_op_r (perm_tuple (fv_tra β) (fv_tra α)) I (card (FV_tra β))
            [InfInterval 0 0] {} {} [] []))"
| "build_r (NegUntil α I β) =
     comp_op_r (λk. if k = 1 then build_r α else build_r β)
       (relayout_op (perm_tuple (fv_tra β) (fv_tra (NegUntil α I β)))
         (neguntil_op_r (perm_tuple (fv_tra β) (fv_tra α)) I (card (FV_tra β))
            [InfInterval 0 0] {} {} [] []))"

text ‹At the empty trace every well-formed child announces empty settled and verdict sets, which
  is exactly the empty state the node operators are initialised with.›

lemma build_r_child_empty:
  assumes "wf_rstate rempty M χ SSχ VVχ"
  shows "wf_rstate rempty M χ {} {}"
  using assms rstate_adequate[OF assms] by simp

lemma wf_obs_seq_InfInterval [simp]: "wf_obs_seq [InfInterval 0 0]"
  unfolding wf_obs_seq_def by auto

lemma approximate_ts_InfInterval [simp]: "approximate_ts k [InfInterval 0 0] = (0, ∞)"
  by (simp add: approximate_ts_def)

lemma robs_reflects_rempty_init: "robs_reflects rempty [InfInterval 0 0]"
  unfolding robs_reflects_def by auto

lemma EXISTS_empty [simp]: "ExistsRefined.EXISTS attrs {} = {}"
  by (simp add: ExistsRefined.EXISTS_def)

text ‹Bind the @{const wf_rstate} constructor rules to short names @{text wf_Pred} etc. for the
  build proof below.›

lemmas wf_Pred = wf_rstate.wf_Pred
  and wf_ExtendEq = wf_rstate.wf_ExtendEq
  and wf_FilterEq = wf_rstate.wf_FilterEq
  and wf_Equality = wf_rstate.wf_Equality
  and wf_Union = wf_rstate.wf_Union
  and wf_Join = wf_rstate.wf_Join
  and wf_AntiJoin = wf_rstate.wf_AntiJoin
  and wf_Exists = wf_rstate.wf_Exists
  and wf_Next = wf_rstate.wf_Next
  and wf_Prev = wf_rstate.wf_Prev
  and wf_Since = wf_rstate.wf_Since
  and wf_Until = wf_rstate.wf_Until
  and wf_NegSince = wf_rstate.wf_NegSince
  and wf_NegUntil = wf_rstate.wf_NegUntil

text ‹The compiled network is a well-formed refined state at the empty trace, for every
  well-formed formula.  The refined analogue of the prefix development's state-build lemma.  Each
  case applies the corresponding @{const wf_rstate} constructor; the children's announced sets are
  reduced to @{term "{}"} by @{thm build_r_child_empty}, and each operator's well-formedness
  predicate collapses at the empty state to @{thm wf_obs_seq_InfInterval}, empty-set facts, and
  the formula-structural side conditions carried by @{const wf_tra}.›

lemma wf_rstate_build_r:
  "wf_tra φ ⟹ ∃SS VV. wf_rstate rempty (build_r φ) φ SS VV"
proof (induct φ rule: wf_tra.induct)
  case (1 p ts)
  then have tv: "∀t ∈ set ts. Formula.is_Const t ∨ Formula.is_Var t" by simp
  have mEq: "build_r (Pred p ts) = pred_op_r p ts" by simp
  show ?case using wf_Pred[OF mEq tv] by blast
next
  case (2 α x t)
  then have IHα: "∃SS VV. wf_rstate rempty (build_r α) α SS VV"
    and fvt: "Formula.fv_trm t ⊆ FV_tra α" by auto
  from IHα obtain SSα VVα where wfα: "wf_rstate rempty (build_r α) α SSα VVα" by blast
  have mEq: "build_r (ExtendEq α x t) =
      comp_op_r (λk::1. build_r α) (extendeq_op_r (fv_tra α) (fv_tra (ExtendEq α x t)) x t)" by simp
  show ?case
    using wf_ExtendEq[OF mEq build_r_child_empty[OF wfα] refl refl fvt] by blast
next
  case (3 α neg t1 t2)
  then have IHα: "∃SS VV. wf_rstate rempty (build_r α) α SS VV"
    and fvt1: "Formula.fv_trm t1 ⊆ FV_tra α" and fvt2: "Formula.fv_trm t2 ⊆ FV_tra α" by auto
  from IHα obtain SSα VVα where wfα: "wf_rstate rempty (build_r α) α SSα VVα" by blast
  have mEq: "build_r (FilterEq α neg t1 t2) =
      comp_op_r (λk::1. build_r α) (filtereq_op_r (fv_tra α) neg t1 t2)" by simp
  show ?case
    using wf_FilterEq[OF mEq build_r_child_empty[OF wfα] refl fvt1 fvt2] by blast
next
  case (4 t1 t2)
  then have wfe: "wf_tra (Equality t1 t2)" by simp
  have mEq: "build_r (Equality t1 t2) = equality_op_r t1 t2" by simp
  show ?case using wf_Equality[OF mEq wfe] by blast
next
  case (5 α β)
  then have IHα: "∃SS VV. wf_rstate rempty (build_r α) α SS VV"
    and IHβ: "∃SS VV. wf_rstate rempty (build_r β) β SS VV"
    and fveq: "FV_tra α = FV_tra β" by auto
  from IHα obtain SSα VVα where wfα: "wf_rstate rempty (build_r α) α SSα VVα" by blast
  from IHβ obtain SSβ VVβ where wfβ: "wf_rstate rempty (build_r β) β SSβ VVβ" by blast
  have leneq: "length (fv_tra α) = length (fv_tra β)"
    using fveq by (metis distinct_card distinct_fv_tra)
  have mEq: "build_r (Union α β) = comp_op_r (λk. if k = 1 then build_r α else build_r β)
      (union_op_r (λ_. {}) (λk. if k = 1 then fv_tra α else fv_tra β) Map.empty)" by simp
  have side: "wf_unioni_r {} {} (UnionRefined.UNION (λk. if k = 1 then fv_tra α else fv_tra β) {} {}) α β
      (λ_. {}) (λk. if k = 1 then fv_tra α else fv_tra β) Map.empty"
    using fveq leneq by (auto simp: wf_unioni_r_def)
  show ?case
    using wf_Union[OF mEq build_r_child_empty[OF wfα] build_r_child_empty[OF wfβ] side] by auto
next
  case (6 α β)
  then have IHα: "∃SS VV. wf_rstate rempty (build_r α) α SS VV"
    and IHβ: "∃SS VV. wf_rstate rempty (build_r β) β SS VV" by auto
  from IHα obtain SSα VVα where wfα: "wf_rstate rempty (build_r α) α SSα VVα" by blast
  from IHβ obtain SSβ VVβ where wfβ: "wf_rstate rempty (build_r β) β SSβ VVβ" by blast
  have mEq: "build_r (Join α β) = comp_op_r (λk. if k = 1 then build_r α else build_r β)
      (join_op_r (λ_. {}) (λk. if k = 1 then fv_tra α else fv_tra β) (λ_. Map.empty))" by simp
  have side: "wf_joini_r {} {} {} {} α β
      (λ_. {}) (λk. if k = 1 then fv_tra α else fv_tra β) (λ_. Map.empty)"
    by (auto simp: wf_joini_r_def)
  show ?case
    using wf_Join[OF mEq build_r_child_empty[OF wfα] build_r_child_empty[OF wfβ] side] by blast
next
  case (7 α β)
  then have IHα: "∃SS VV. wf_rstate rempty (build_r α) α SS VV"
    and IHβ: "∃SS VV. wf_rstate rempty (build_r β) β SS VV"
    and sub: "FV_tra β ⊆ FV_tra α" by auto
  from IHα obtain SSα VVα where wfα: "wf_rstate rempty (build_r α) α SSα VVα" by blast
  from IHβ obtain SSβ VVβ where wfβ: "wf_rstate rempty (build_r β) β SSβ VVβ" by blast
  have mEq: "build_r (AntiJoin α β) = comp_op_r (λk. if k = 1 then build_r α else build_r β)
      (antijoin_op_r (λ_. {}) (perm_tuple (fv_tra α) (fv_tra β)) (λ_. Map.empty))" by simp
  have side: "wf_antijoini_r {} {} {} {} α β
      (λ_. {}) (perm_tuple (fv_tra α) (fv_tra β)) (λk. if k = 1 then fv_tra α else fv_tra β)
      (λ_. Map.empty)"
    using sub by (auto simp: wf_antijoini_r_def)
  show ?case
    using wf_AntiJoin[OF mEq build_r_child_empty[OF wfα] build_r_child_empty[OF wfβ] side] by blast
next
  case (8 α)
  then have IHα: "∃SS VV. wf_rstate rempty (build_r α) α SS VV" by auto
  from IHα obtain SSα VVα where wfα: "wf_rstate rempty (build_r α) α SSα VVα" by blast
  have mEq: "build_r (Exists α) = comp_op_r (λk::1. build_r α) (exists_op_r (fv_tra α) {} Map.empty)"
    by simp
  have side: "wf_existsi_r α {} (fv_tra α) Map.empty"
    by (auto simp: wf_existsi_r_def)
  show ?case
    using wf_Exists[OF mEq build_r_child_empty[OF wfα] side] by blast
next
  case (9 I β)
  then have IHβ: "∃SS VV. wf_rstate rempty (build_r β) β SS VV" by auto
  from IHβ obtain SSβ VVβ where wfβ: "wf_rstate rempty (build_r β) β SSβ VVβ" by blast
  have mEq: "build_r (Next I β) =
      comp_op_r (λk::1. build_r β) (next_op_r I (card (FV_tra β)) [InfInterval 0 0] {} [])" by simp
  have side: "wf_nexti_r I [InfInterval 0 0] {} {} (card (FV_tra β)) []"
    by (auto simp: wf_nexti_r_def)
  show ?case
    using wf_Next[OF mEq build_r_child_empty[OF wfβ] side robs_reflects_rempty_init refl] by blast
next
  case (10 I β)
  then have IHβ: "∃SS VV. wf_rstate rempty (build_r β) β SS VV" by auto
  from IHβ obtain SSβ VVβ where wfβ: "wf_rstate rempty (build_r β) β SSβ VVβ" by blast
  have mEq: "build_r (Prev I β) =
      comp_op_r (λk::1. build_r β) (prev_op_r I (card (FV_tra β)) [InfInterval 0 0] {} [])" by simp
  have side: "wf_previ_r I [InfInterval 0 0] {} {} (card (FV_tra β)) []"
    by (auto simp: wf_previ_r_def)
  show ?case
    using wf_Prev[OF mEq build_r_child_empty[OF wfβ] side robs_reflects_rempty_init refl] by blast
next
  case (11 α I β)
  then have IHα: "∃SS VV. wf_rstate rempty (build_r α) α SS VV"
    and IHβ: "∃SS VV. wf_rstate rempty (build_r β) β SS VV"
    and sub: "FV_tra α ⊆ FV_tra β" by auto
  from IHα obtain SSα VVα where wfα: "wf_rstate rempty (build_r α) α SSα VVα" by blast
  from IHβ obtain SSβ VVβ where wfβ: "wf_rstate rempty (build_r β) β SSβ VVβ" by blast
  have mEq: "build_r (Since α I β) = comp_op_r (λk. if k = 1 then build_r α else build_r β)
      (relayout_op (perm_tuple (fv_tra β) (fv_tra (Since α I β)))
        (since_op_r (perm_tuple (fv_tra β) (fv_tra α)) I (card (FV_tra β))
           [InfInterval 0 0] {} {} [] []))" by simp
  have side: "wf_sincei_r I [InfInterval 0 0] {} {} (card (FV_tra β)) [] []"
    by (auto simp: wf_sincei_r_def)
  show ?case
    using wf_Since[OF mEq build_r_child_empty[OF wfα] build_r_child_empty[OF wfβ] side
        robs_reflects_rempty_init refl refl refl sub] by blast
next
  case (12 α I β)
  then have IHα: "∃SS VV. wf_rstate rempty (build_r α) α SS VV"
    and IHβ: "∃SS VV. wf_rstate rempty (build_r β) β SS VV"
    and sub: "FV_tra α ⊆ FV_tra β" by auto
  from IHα obtain SSα VVα where wfα: "wf_rstate rempty (build_r α) α SSα VVα" by blast
  from IHβ obtain SSβ VVβ where wfβ: "wf_rstate rempty (build_r β) β SSβ VVβ" by blast
  have mEq: "build_r (Until α I β) = comp_op_r (λk. if k = 1 then build_r α else build_r β)
      (relayout_op (perm_tuple (fv_tra β) (fv_tra (Until α I β)))
        (until_op_r (perm_tuple (fv_tra β) (fv_tra α)) I (card (FV_tra β))
           [InfInterval 0 0] {} {} [] []))" by simp
  have side: "wf_untili_r I [InfInterval 0 0] {} {} (card (FV_tra β)) [] []"
    by (auto simp: wf_untili_r_def)
  show ?case
    using wf_Until[OF mEq build_r_child_empty[OF wfα] build_r_child_empty[OF wfβ] side
        robs_reflects_rempty_init refl refl refl sub] by blast
next
  case (13 α I β)
  then have IHα: "∃SS VV. wf_rstate rempty (build_r α) α SS VV"
    and IHβ: "∃SS VV. wf_rstate rempty (build_r β) β SS VV"
    and sub: "FV_tra α ⊆ FV_tra β" by auto
  from IHα obtain SSα VVα where wfα: "wf_rstate rempty (build_r α) α SSα VVα" by blast
  from IHβ obtain SSβ VVβ where wfβ: "wf_rstate rempty (build_r β) β SSβ VVβ" by blast
  have mEq: "build_r (NegSince α I β) = comp_op_r (λk. if k = 1 then build_r α else build_r β)
      (relayout_op (perm_tuple (fv_tra β) (fv_tra (NegSince α I β)))
        (negsince_op_r (perm_tuple (fv_tra β) (fv_tra α)) I (card (FV_tra β))
           [InfInterval 0 0] {} {} [] []))" by simp
  have side: "wf_negi_r I [InfInterval 0 0] {} {} (card (FV_tra β)) [] []"
    by (auto simp: wf_negi_r_def)
  show ?case
    using wf_NegSince[OF mEq build_r_child_empty[OF wfα] build_r_child_empty[OF wfβ] side
        robs_reflects_rempty_init refl refl refl sub] by blast
next
  case (14 α I β)
  then have IHα: "∃SS VV. wf_rstate rempty (build_r α) α SS VV"
    and IHβ: "∃SS VV. wf_rstate rempty (build_r β) β SS VV"
    and sub: "FV_tra α ⊆ FV_tra β" by auto
  from IHα obtain SSα VVα where wfα: "wf_rstate rempty (build_r α) α SSα VVα" by blast
  from IHβ obtain SSβ VVβ where wfβ: "wf_rstate rempty (build_r β) β SSβ VVβ" by blast
  have mEq: "build_r (NegUntil α I β) = comp_op_r (λk. if k = 1 then build_r α else build_r β)
      (relayout_op (perm_tuple (fv_tra β) (fv_tra (NegUntil α I β)))
        (neguntil_op_r (perm_tuple (fv_tra β) (fv_tra α)) I (card (FV_tra β))
           [InfInterval 0 0] {} {} [] []))" by simp
  have side: "wf_negi_r I [InfInterval 0 0] {} {} (card (FV_tra β)) [] []"
    by (auto simp: wf_negi_r_def)
  show ?case
    using wf_NegUntil[OF mEq build_r_child_empty[OF wfα] build_r_child_empty[OF wfβ] side
        robs_reflects_rempty_init refl refl refl sub] by blast
qed

subsection ‹End-to-end correctness of the compiled network›

text ‹The closed statements, with no hypothesis about the monitor beyond the formula being
  well-formed.  Running @{term "build_r φ"} on a token list that drives the empty trace to
  @{term π} emits exactly the semantic verdict set at @{term π}; every emitted value is true of
  every complete trace the input embeds into (soundness); and every true verdict whose per-key
  progress condition holds is emitted (completeness).›

corollary monitor_correct_build_r:
  assumes wf:  "wf_tra φ"
      and leg: "extend_rts xs rempty = Some π"
      and run: "steps (build_r φ) xs = (out, M')"
  shows "{(v, i). routput.Val i v ∈ set out} = rverdicts (RSS π) π φ"
proof -
  obtain SS VV where wfst: "wf_rstate rempty (build_r φ) φ SS VV"
    using wf_rstate_build_r[OF wf] by blast
  show ?thesis using monitor_correct_r[OF wfst leg run] by simp
qed

corollary monitor_sound_wrt_trace_build_r:
  assumes wf:  "wf_tra φ"
      and leg: "extend_rts xs rempty = Some π"
      and run: "steps (build_r φ) xs = (out, M')"
      and emb: "rembed π σ"
      and o:   "routput.Val i t ∈ set out"
      and v:   "∀p < length (fv_tra φ). v ! (fv_tra φ ! p) = t ! p"
  shows "ooosat σ v i φ"
proof -
  obtain SS VV where wfst: "wf_rstate rempty (build_r φ) φ SS VV"
    using wf_rstate_build_r[OF wf] by blast
  show ?thesis by (rule monitor_sound_wrt_trace_r[OF wfst leg run emb o v])
qed

corollary monitor_complete_wrt_trace_build_r:
  assumes wf:  "wf_tra φ"
      and leg: "extend_rts xs rempty = Some π"
      and run: "steps (build_r φ) xs = (out, M')"
      and emb: "rembed π σ"
      and cov: "(λx. Some (v ! x), i) ∈ RSS π φ"
      and sat: "ooosat σ v i φ"
  shows "routput.Val i (map (λx. v ! x) (fv_tra φ)) ∈ set out"
proof -
  obtain SS VV where wfst: "wf_rstate rempty (build_r φ) φ SS VV"
    using wf_rstate_build_r[OF wf] by blast
  show ?thesis by (rule monitor_complete_wrt_trace_r[OF wfst leg run emb cov sat])
qed

end
