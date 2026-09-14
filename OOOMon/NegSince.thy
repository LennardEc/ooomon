(*  NegSince on the range wire: the FIXED-SET CITATION layer and the batch theorem.

    Split out of NegTemporal.thy, which had grown past 4800 lines and was re-checking the
    900-line _extend chain on every increment.  The seam is exact: everything here depends only on
    the bridge (absent_eq_absent_below_synth), the helper definitions and the PREFIX theories --
    nothing here uses the _extend chain, which is what makes the cut clean.

    The organising idea is one equation, RNEGSINCE_eq_NEGSINCE_rsynth: a gapped completed set IS
    the watermark-gated operator over a widened alpha channel.  So a prefix lemma whose absence set
    does not MOVE is instantiated and cited; one whose absence set moves has to be proved with
    absent and absent_mono_D, and the bridge is provably useless there
    (synth_hole_filled_not_subset / synth_gap_opened_not_superset).
*)

theory NegSince
  imports NegTemporal
begin

section \<open>Specification of the batch theorem (not yet proved)\<close>

text \<open>\<^bold>\<open>What \<open>neg_since_op_steps\<close> must say, written down BEFORE attempting it.\<close>
  The prefix ancestor is \<open>neg_since_op_steps_gc\<close>  (prefix development), ~477 lines) and the
  closest range model is \<open>since_op_steps\<close> (Since.thy), which is the same shape over
  \<open>valid_inputs\<close>.  This block exists so that an interrupted attempt resumes from a
  specification rather than from a guess.

  \<^bold>\<open>Hypotheses.\<close>
  \<^item> \<^bold>\<open>The threaded invariant is a PAIR\<close>:
    \<open>rwf_negi_gc Temporal.Past m dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats\<close>
    with \<open>m = min (hull_of (dn 1)) (hull_of (dn 2)) - 1\<close>, AND
    \<open>sats_maximal proj (absent (set_of (dn 1)) ooov\<alpha>) sats\<close>.  Both halves must be
    carried, exactly as the prefix carries them  (prefix development).
    \<^bold>\<open>Do not drop the maximality half.\<close>  It is tempting to, because
    \<open>sats_maximal_rneg_compute_results\<close> and \<open>rneg_comp_res_extend_seqmax\<close> ESTABLISH
    maximality rather than preserving it, so they carry no \<open>seqmax\<close>/\<open>pseqmax\<close>
    premises.  That is a real simplification, but it is a simplification of THOSE lemmas' interfaces
    only: \<open>neg_since_op_step_Val_max\<close>, \<open>_step_TS_max\<close> and \<open>_step_Cmp_max\<close>
    each take \<open>sats_maximal\<close> as a premise -- the Val branch needs it for
    \<open>insert_neg_beta_seqmax_gc\<close>, the other two to derive
    \<open>seqmax\<close>/\<open>pseqmax\<close> -- so an induction written without it has step lemmas it
    cannot apply, and the failure only shows up deep into the proof.
  \<^item> \<open>valid_inputs dn attrs is\<close> -- note this THREADS \<open>dn\<close> through its
    \<^const>\<open>Cmp\<close> clause exactly as the operator does, which is what lets the alpha-claim
    branch be handled at the running set rather than the initial one.
  \<^item> \<open>valid_ts obs is\<close> (reused from Since).
  \<^item> \<open>steps (neg_since_op dn proj I obs attrs back_index sats) is = (out, M)\<close>.
  \<^item> \<open>pinned_ins dn obs is\<close> (reused from Since) -- ADDED with the completion channel,
    and derived at the unique call site by \<open>pinned_ins_no_TS\<close>, never assumed.

  \<^bold>\<open>Conclusions, one per plane.\<close>
  \<^item> STATE: \<open>M = neg_since_op (final_dn dn is) proj I (obs_after obs is) attrs bi' sats'\<close>
    for some \<open>bi'\<close>, \<open>sats'\<close>, with \<open>rwf_negi_gc\<close> re-established at the FINAL
    completed set and the final observation sequence.
  \<^item> VERDICTS: \<open>{(v, i). oVal i v \<in> set out}\<close> equals the image under
    \<open>perm_tuple\<close> of
    \<open>RNEGSINCE I obs' attrs D' (ooov\<alpha> \<union> new\<alpha>) (ooov\<beta> \<union> new\<beta>)
       - RNEGSINCE I obs attrs D ooov\<alpha> ooov\<beta>\<close>
    where \<open>D = set_of (dn 1)\<close> and \<open>D' = set_of (final_dn dn is 1)\<close>.
    🔑 \<^bold>\<open>Note the delta moves in THREE arguments, not two.\<close>  For
    \<^const>\<open>Since\<close> only the two verdict sets grow; here the ABSENCE set moves as well,
    because an alpha claim widens \<open>D\<close>.  That is the whole content of the theorem and the
    reason it cannot be a transcription of \<open>since_op_steps\<close>.
  \<^item> OUTPUT CONTRACT (this REPLACED an emission-shape conjunct when the completion channel
    landed): \<open>announced out \<union> since_set dn obs I = since_set (final_dn dn is) obs' I\<close>
    and \<open>valid_outputs (since_set dn obs I) n out\<close>.  The old conjunct said every token is a
    \<^const>\<open>oVal\<close>, which is false once two branches append an \<^const>\<open>oCmp\<close>.
  \<^item> MONOTONICITY: the old \<open>RNEGSINCE\<close> set is contained in the new one.  This needs
    \<open>absent_mono_D\<close> for the absence argument and is NOT automatic, unlike the
    \<^const>\<open>Since\<close> case where both arguments only grow.

  \<^bold>\<open>Per-event contributions the induction consumes\<close> (each is a separate lemma, all
  still to be ported): beta arrival -> \<open>insert_neg_beta_out_gc\<close> (:4850); timestamp ->
  \<open>neg_compute_results_out_gc\<close> (:3016); alpha claim ->
  \<open>neg_compute_results_out_adv_gc\<close> (:3191); alpha arrival -> contributes NOTHING to the
  absence set (\<open>absent_stable_fresh\<close>) and only a pending entry.

  \<^bold>\<open>Then\<close> \<open>neg_since_op_step_ok\<close> follows by rewriting the verdict conclusion
  with \<open>oooverdicts_NegSince_SINCE_absent\<close> and \<open>RNEGSINCE_eq_SINCE\<close>; the completion
  and legality conjuncts come from the output contract above through
  \<open>since_set_compl_set_NegSince\<close> and \<open>announced_fresh\<close>.\<close>


section \<open>Fixed-set citation: a gapped set IS a prefix over a widened channel\<close>

text \<open>\<^bold>\<open>The bridge that lets a FIXED-absence-set prefix lemma be CITED rather than
  transcribed.\<close>  Composing \<open>RNEGSINCE_eq_SINCE\<close>,
  \<open>absent_eq_absent_below_synth\<close> and \<open>NEGSINCE_eq_RNEGSINCE\<close>: the set-gated
  operator at a gapped completed set is the WATERMARK-gated operator at
  \<open>Suc (tps_top t)\<close> over the widened alpha set \<open>synth t A\<close>.

  \<^bold>\<open>This is the triage rule of the whole port, in one equation.\<close>  Ask of each prefix
  lemma: does its absence set MOVE?
  \<^item> FIXED (same \<open>wm\<^sub>\<alpha>\<close> and same alpha set on both sides of its difference) --
    instantiate it here and CITE it. Nothing is re-proved.
  \<^item> MOVING (an alpha claim widens the set) -- this equation is useless, because
    \<open>synth\<close> is non-monotone in \<open>t\<close> in BOTH directions
    (\<open>synth_hole_filled_not_subset\<close>, \<open>synth_gap_opened_not_superset\<close>): filling an
    interior hole DELETES a synthesised pair, raising the top OPENS holes.  Use
    \<^const>\<open>absent\<close> with \<open>absent_mono_D\<close> instead, which IS monotone.

  This is why the alarming \<open>absent_below\<close> occurrence count in the prefix theories was a
  false alarm: nearly every occurrence sits at an alpha set that is a free variable, so the lemma is
  instantiable rather than in need of reproof.\<close>

lemma RNEGSINCE_eq_NEGSINCE_rsynth:
  "RNEGSINCE I obs attrs (set_of t) A B = NEGSINCE I obs attrs (Suc (tps_top t)) (synth t A) B"
proof -
  have abs: "absent {..< Suc (tps_top t)} (synth t A) = absent (set_of t) A"
    unfolding absent_below_eq_absent[symmetric]
    by (rule absent_eq_absent_below_synth[symmetric])
  have "NEGSINCE I obs attrs (Suc (tps_top t)) (synth t A) B
      = SINCE I obs attrs (absent {..< Suc (tps_top t)} (synth t A)) B"
    unfolding NEGSINCE_eq_RNEGSINCE RNEGSINCE_eq_SINCE ..
  also have "\<dots> = SINCE I obs attrs (absent (set_of t) A) B" unfolding abs ..
  finally have "NEGSINCE I obs attrs (Suc (tps_top t)) (synth t A) B
              = SINCE I obs attrs (absent (set_of t) A) B" .
  thus ?thesis unfolding RNEGSINCE_eq_SINCE by simp
qed

text \<open>Corollary in the shape an output-delta lemma needs: a DIFFERENCE of two set-gated sets at
  the SAME completed set is a difference of watermark-gated sets, so the prefix delta lemma applies
  verbatim once instantiated.\<close>

lemma RNEGSINCE_delta_eq_NEGSINCE_delta:
  "RNEGSINCE I obs attrs (set_of t) A B' - RNEGSINCE I obs attrs (set_of t) A B
   = NEGSINCE I obs attrs (Suc (tps_top t)) (synth t A) B'
     - NEGSINCE I obs attrs (Suc (tps_top t)) (synth t A) B"
  unfolding RNEGSINCE_eq_NEGSINCE_rsynth ..

section \<open>Output deltas: the beta arrival, by citation\<close>

text \<open>\<^bold>\<open>The triage verdict on the beta output delta: CITATION works, and at the per-key
  level.\<close>  \<open>insert_neg_beta_out_gc\<close>  (prefix development) does indeed have the SAME
  \<open>wm\<^sub>\<alpha>\<close> and the SAME alpha set on both sides of its difference, so the absence set is
  fixed and the bridge applies.  But the citation cannot be organised at the level of the MAPPING, and
  it is worth recording exactly why, because the obvious reduction is false.

  \<^bold>\<open>The mapping-level reduction is FALSE.\<close>  One might hope
  \<open>insert_neg_beta a b tp I obs t mapping
     = insert_neg_beta Temporal.Past a b tp I obs (Suc (tps_top t)) (WIDEN t mapping)\<close>
  for a \<open>WIDEN\<close> appending \<^const>\<open>tps_holes\<close> to each stored \<open>pseq\<close>.  It fails in the
  \<open>None\<close> branch, and not marginally: the prefix helper hard-codes the EMPTY break list there
  (\<open>get_anti_sequence mode [] tp \<alpha>f\<close>), while a widened mapping that is undefined at
  \<open>a\<close> stays undefined, so the holes never reach it.  Take
  \<open>set_of t = {0, 2}\<close> (so \<open>tps_top t = 2\<close>, \<open>tps_holes t = [1]\<close>),
  \<open>mapping a = None\<close>, \<open>tp = 0\<close>:

  \<^item> \<^const>\<open>rget_anti_sequence\<close> gives \<open>get_anti_sequence Past [1] 0 2 = 0\<close> -- the run
    stops below the hole, correctly;
  \<^item> the prefix helper gives \<open>get_anti_sequence Past [] 0 2 = 2\<close> -- the run crosses
    time-point 1, which is NOT settled.

  So the prefix helper is not merely differently-shaped at a gapped set, it is UNSOUND there, which is
  the concrete justification for forking it. (A \<open>WIDEN\<close> made TOTAL, sending \<open>None\<close> to
  \<open>Some (Map.empty, tps_holes t)\<close>, does repair the equation -- but then it no longer has the
  domain the invariant ties to the back-index, so it buys nothing.)

  \<^bold>\<open>Where the citation does live.\<close>  One level down.  The prefix delta lemma reduces, in
  each of its three cases, to \<open>insert_neg_beta_in_sats_out_gc\<close> applied at that key's own
  \<open>pseq\<close> -- and THERE the absence set is a free variable, so the bridge instantiates it.  The
  break list has to be swapped for the live part of the widened one, which is the same
  \<open>set_above_cong\<close> move the fixed-set round used four times; the extra ingredient is that
  above the anchor everything is live (\<open>live_tp_upward\<close> from \<open>m \<le> i\<close>), so the
  live-restriction is invisible where the anti-run reads it.\<close>

lemma rinsert_neg_beta_in_sats_out_gc:
  assumes wfobs:   "wf_obs_seq obs"
      and wf:      "wf_Sats_live m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and invlive: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> live_tp m I obs k}"
      and dist:    "distinct pseq"
      and exFr:    "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
      and imle:    "m \<le> i"
  shows "set (snd (insert_neg_beta_in_sats sats Temporal.Past i I obs (rget_anti_sequence pseq ta i)))
       = {mm. (v, mm, i) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) (insert (v, i) ooov\<beta>)
              \<and> tp_qualifies I obs i mm
              \<and> \<not> (\<exists>j. (v, mm, j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) ooov\<beta>
                          \<and> tp_qualifies I obs j mm)}"
proof -
  define B where "B = synth ta ooov\<alpha>"
  have abs: "absent (set_of ta) ooov\<alpha> = absent_below (Suc (tps_top ta)) B"
    unfolding B_def by (rule absent_eq_absent_below_synth)
  have ilive: "live_tp m I obs i" using imle by (simp add: live_tp_def)
  define pl where "pl = filter (\<lambda>k. live_tp m I obs k) (remdups (anti_gaps pseq ta))"
  have distpl: "distinct pl" unfolding pl_def by simp
  have setpl: "set pl = {k. (proj v, k) \<in> B \<and> live_tp m I obs k}"
  proof -
    have "set pl = {k \<in> set (anti_gaps pseq ta). live_tp m I obs k}"
      unfolding pl_def by simp
    also have "\<dots> = {k. (proj v, k) \<in> B \<and> live_tp m I obs k}"
      unfolding set_anti_gaps_holes invlive B_def by auto
    finally show ?thesis .
  qed
  have upl: "\<And>g. i < g \<Longrightarrow> live_tp m I obs g"
    using live_tp_upward[OF wfobs _ ilive] by (meson less_imp_le)
  have above: "{g \<in> set pl. i < g} = {g \<in> set (anti_gaps pseq ta). i < g}"
    unfolding pl_def using upl by auto
  have send: "rget_anti_sequence pseq ta i
            = get_anti_sequence Temporal.Past pl i (Suc (tps_top ta) - 1)"
    unfolding rget_anti_sequence_prefix_form
    by (rule get_anti_sequence_Past_set_above_cong[OF above[symmetric]])
  show ?thesis
    unfolding abs send
    by (rule insert_neg_beta_in_sats_out_gc[OF wfobs wf[unfolded abs] setpl distpl exFr imle])
qed

text \<open>The mapping-level wrapper, the port of \<open>insert_neg_beta_out_gc\<close>  (prefix development).
  Three cases, exactly its three, each closing on the per-key lemma above; the right-hand side is
  converted from the set-gated difference to the watermark-gated one by
  \<open>RNEGSINCE_delta_eq_NEGSINCE_delta\<close>, after which the prefix's own
  \<open>negbeta_delta_eq\<close> applies at the widened channel.  The prefix's closing
  \<open>simp add: S1\<close> disappears: there is no watermark map to reconcile.\<close>

lemma insert_neg_beta_out_gc:
  assumes wf:   "rwf_negi_gc Temporal.Past m dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs
                   back_index sats_seqs"
      and nc:   "\<not> covered (dn (2 :: 2)) i"
      and mle:  "m \<le> hull_of (dn (2 :: 2))"
      and exFr: "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
  shows "set (map (\<lambda>j. oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v))
                  (snd (insert_neg_beta (proj v) v i I obs (dn (1 :: 2)) sats_seqs)))
       = (\<lambda>(w, j). oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) `
           (RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> (insert (v, i) ooov\<beta>)
            - RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)"
proof -
  let ?A = "absent (set_of (dn (1 :: 2))) ooov\<alpha>"
  have hi: "hull_of (dn (2 :: 2)) \<le> i" by (rule not_covered_ge_hull[OF nc])
  have imle: "m \<le> i" using mle hi by simp
  have abs: "?A = absent_below (Suc (tps_top (dn (1 :: 2)))) (synth (dn (1 :: 2)) ooov\<alpha>)"
    by (rule absent_eq_absent_below_synth)
  from wf[unfolded rwf_negi_gc_def]
  have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" and S5: "attrs (1 :: 2) = fv_tra \<alpha>"
   and S6: "attrs (2 :: 2) = fv_tra \<beta>" and Sobs: "wf_obs_seq obs" by blast+
  have pe: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
  from wf[unfolded rwf_negi_gc_def] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_live m proj I obs ?A ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index
              \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}"
    by meson
  from wf[unfolded rwf_negi_gc_def] have LIVEB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> live_tp m I obs j \<longrightarrow>
       (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)" by auto
  define D where "D = {j. (v, j, i) \<in> SEQ proj ?A (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs i j
                          \<and> \<not> (\<exists>q. (v, j, q) \<in> SEQ proj ?A ooov\<beta> \<and> tp_qualifies I obs q j)}"
  note hk = PKin[rule_format, of "proj v" v]
  have outset: "set (snd (insert_neg_beta (proj v) v i I obs (dn (1 :: 2)) sats_seqs)) = D"
  proof (cases "sats_seqs (proj v)")
    case None
    from hk None have emptylive: "{k. (proj v, k) \<in> ooov\<alpha> \<and> live_tp m I obs k} = {}"
      by (auto split: option.splits)
    have invlive0: "set ([] :: nat list) = {k. (proj v, k) \<in> ooov\<alpha> \<and> live_tp m I obs k}"
      using emptylive by simp
    have d0: "distinct ([] :: nat list)" by simp
    have nolb: "\<not> (\<exists>j. (v, j) \<in> ooov\<beta> \<and> live_tp m I obs j)"
    proof (rule notI)
      assume "\<exists>j. (v, j) \<in> ooov\<beta> \<and> live_tp m I obs j"
      then obtain j where "(v, j) \<in> ooov\<beta>" "live_tp m I obs j" by blast
      with LIVEB obtain inner pseq sats where "sats_seqs (proj v) = Some (inner, pseq)" by blast
      thus False using None by simp
    qed
    have wfe: "wf_Sats_live m proj I obs ?A ooov\<beta> v (Sats [] [])"
      by (simp add: nolb wf_Sats_live_empty_no_liveb)
    have out_eq: "snd (insert_neg_beta (proj v) v i I obs (dn (1 :: 2)) sats_seqs)
        = snd (insert_neg_beta_in_sats (Sats [] []) Temporal.Past i I obs
                 (rget_anti_sequence [] (dn (1 :: 2)) i))"
      using None by (simp add: insert_neg_beta_def Let_def split: prod.split)
    show ?thesis unfolding out_eq D_def
      by (rule rinsert_neg_beta_in_sats_out_gc[OF Sobs wfe invlive0 d0 exFr imle])
  next
    case (Some p)
    obtain inner_map pseq where p: "p = (inner_map, pseq)" by (cases p)
    from hk Some p have dpseq: "distinct pseq"
      and ic: "case inner_map v of Some sats \<Rightarrow> v \<in> fst ` ooov\<beta> \<and> proj v = proj v \<and> wf_Sats_live m proj I obs ?A ooov\<beta> v sats | None \<Rightarrow> True"
      and invlive: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> live_tp m I obs k}"
      by (auto split: option.splits)
    show ?thesis
    proof (cases "inner_map v")
      case None
      have nolb: "\<not> (\<exists>j. (v, j) \<in> ooov\<beta> \<and> live_tp m I obs j)"
      proof (rule notI)
        assume "\<exists>j. (v, j) \<in> ooov\<beta> \<and> live_tp m I obs j"
        then obtain j where "(v, j) \<in> ooov\<beta>" "live_tp m I obs j" by blast
        with LIVEB obtain inner' pseq' sats' where "sats_seqs (proj v) = Some (inner', pseq') \<and> inner' v = Some sats'" by blast
        thus False using Some p None by auto
      qed
      have wfe: "wf_Sats_live m proj I obs ?A ooov\<beta> v (Sats [] [])"
        using nolb wf_Sats_live_empty_no_liveb by blast
      have out_eq: "snd (insert_neg_beta (proj v) v i I obs (dn (1 :: 2)) sats_seqs)
          = snd (insert_neg_beta_in_sats (Sats [] []) Temporal.Past i I obs
                   (rget_anti_sequence pseq (dn (1 :: 2)) i))"
        using Some p None by (simp add: insert_neg_beta_def Let_def split: prod.split)
      show ?thesis unfolding out_eq D_def
        by (rule rinsert_neg_beta_in_sats_out_gc[OF Sobs wfe invlive dpseq exFr imle])
    next
      case (Some sats0)
      have wfsats: "wf_Sats_live m proj I obs ?A ooov\<beta> v sats0" using ic Some by simp
      have out_eq: "snd (insert_neg_beta (proj v) v i I obs (dn (1 :: 2)) sats_seqs)
          = snd (insert_neg_beta_in_sats sats0 Temporal.Past i I obs
                   (rget_anti_sequence pseq (dn (1 :: 2)) i))"
        using \<open>sats_seqs (proj v) = Some p\<close> p Some by (simp add: insert_neg_beta_def Let_def split: prod.split)
      show ?thesis unfolding out_eq D_def
        by (rule rinsert_neg_beta_in_sats_out_gc[OF Sobs wfsats invlive dpseq exFr imle])
    qed
  qed
  have delta: "RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> (insert (v, i) ooov\<beta>)
             - RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>
             = (\<lambda>j. (v, j)) ` D"
    unfolding RNEGSINCE_delta_eq_NEGSINCE_delta D_def abs
    by (rule negbeta_delta_eq[OF pe])
  show ?thesis using outset delta by (auto simp: image_image)
qed

section \<open>Output deltas: the timestamp branch, per-key\<close>

text \<open>The live-restriction of a widened break list is invisible ABOVE any live anchor, because
  liveness is upward-closed.  Isolated here because both output-delta bridges need it and the
  \<^const>\<open>rneg_comp_res\<close> one needs it once per stored entry.\<close>

lemma pl_above_eq:
  assumes wfobs: "wf_obs_seq obs" and lives: "live_tp m I obs s"
  shows "{g \<in> set (filter (\<lambda>k. live_tp m I obs k) (remdups gaps)). s < g} = {g \<in> set gaps. s < g}"
proof -
  have "\<And>g. s < g \<Longrightarrow> live_tp m I obs g"
    using live_tp_upward[OF wfobs _ lives] by (meson less_imp_le)
  thus ?thesis by auto
qed

text \<open>The per-key timestamp output delta, by citation.  \<open>neg_compute_results_out_gc\<close>
   (prefix development) has the SAME alpha set on both sides of its difference -- only
  \<open>obs\<close> moves -- so the absence argument is fixed and the bridge applies, exactly as the
  coordinator's triage predicted.  Two prefix lemmas are cited at the widened channel and nothing is
  re-proved: \<open>neg_comp_res_live_eq_update\<close> (the recomputation is a no-op at maximality) and
  \<open>update_time_out_gc\<close> (what a timestamp insert emits).\<close>

lemma rneg_comp_res_out_gc:
  assumes wf:      "wf_Sats_live m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and amax:    "active_seq_maximal proj (absent (set_of ta) ooov\<alpha>) v sats"
      and pmax:    "parked_seq_maximal proj (absent (set_of ta) ooov\<alpha>) v sats"
      and invlive: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> live_tp m I obs k}"
      and obs':    "obs' = insert_into_obsseq tp tsv obs"
      and wfobs:   "wf_obs_seq obs"
      and notlit:  "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
      and tslo:    "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> tsv"
      and tshi:    "enat tsv \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and exJ:     "\<And>j. j < m \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      and exFr:    "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
  shows "set (snd (rneg_comp_res sats obs' I pseq ta))
       = {mm. \<exists>j. (v, mm, j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) ooov\<beta>
                  \<and> tp_qualifies I obs' j mm}
       - {mm. \<exists>j. (v, mm, j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) ooov\<beta>
                  \<and> tp_qualifies I obs j mm}"
proof -
  define B where "B = synth ta ooov\<alpha>"
  have abs: "absent (set_of ta) ooov\<alpha> = absent_below (Suc (tps_top ta)) B"
    unfolding B_def by (rule absent_eq_absent_below_synth)
  define pl where "pl = filter (\<lambda>k. live_tp m I obs k) (remdups (anti_gaps pseq ta))"
  have setpl: "set pl = {k. (proj v, k) \<in> B \<and> live_tp m I obs k}"
  proof -
    have "set pl = {k \<in> set (anti_gaps pseq ta). live_tp m I obs k}" unfolding pl_def by simp
    also have "\<dots> = {k. (proj v, k) \<in> B \<and> live_tp m I obs k}"
      unfolding set_anti_gaps_holes invlive B_def by auto
    finally show ?thesis .
  qed
  have aalive: "\<forall>s\<in>set (active sats). live_tp m I obs (highest_tp s)"
    using wf by (simp add: wf_Sats_live_def)
  have palive: "\<forall>s\<in>set (parked sats). live_tp m I obs (beta_tp s)"
    using wf by (simp add: wf_Sats_live_def)
  have tpirr: "neg_comp_res Temporal.Past 0 sats obs' I (anti_gaps pseq ta) (Suc (tps_top ta) - 1)
             = neg_comp_res Temporal.Past tp sats obs' I (anti_gaps pseq ta) (Suc (tps_top ta) - 1)"
    by (rule neg_comp_res_tp_irrelevant)
  have eq: "rneg_comp_res sats obs' I pseq ta
          = neg_comp_res Temporal.Past tp sats obs' I pl (Suc (tps_top ta) - 1)"
    unfolding rneg_comp_res_def tpirr
  proof (rule neg_comp_res_pseq_cong)
    show "\<forall>s\<in>set (active sats). {g \<in> set (anti_gaps pseq ta). highest_tp s < g}
                              = {g \<in> set pl. highest_tp s < g}"
    proof
      fix s assume s: "s \<in> set (active sats)"
      have lv: "live_tp m I obs (highest_tp s)" using aalive s by blast
      show "{g \<in> set (anti_gaps pseq ta). highest_tp s < g} = {g \<in> set pl. highest_tp s < g}"
        unfolding pl_def by (rule pl_above_eq[OF wfobs lv, symmetric])
    qed
    show "\<forall>sv\<in>set (parked sats). {g \<in> set (anti_gaps pseq ta). beta_tp sv < g}
                               = {g \<in> set pl. beta_tp sv < g}"
    proof
      fix sv assume s: "sv \<in> set (parked sats)"
      have lv: "live_tp m I obs (beta_tp sv)" using palive s by blast
      show "{g \<in> set (anti_gaps pseq ta). beta_tp sv < g} = {g \<in> set pl. beta_tp sv < g}"
        unfolding pl_def by (rule pl_above_eq[OF wfobs lv, symmetric])
    qed
  qed
  have nc: "neg_comp_res Temporal.Past tp sats obs' I pl (Suc (tps_top ta) - 1)
          = update_sats_time Temporal.Past sats obs' I"
    by (rule neg_comp_res_live_eq_update[OF wf[unfolded abs] amax[unfolded abs] pmax[unfolded abs]
              setpl aalive palive wfobs])
  define pseq' where "pseq' = absent_list proj v ooov\<alpha> ta"
  have inv': "set pseq' = {k. (proj v, k) \<in> absent (set_of ta) ooov\<alpha>}"
    unfolding pseq'_def by (rule set_absent_list)
  have dist': "distinct pseq'" unfolding pseq'_def by (rule distinct_absent_list)
  show ?thesis
    unfolding eq nc abs
    by (rule update_time_out_gc[OF wf[unfolded abs] obs' wfobs notlit tslo tshi
              amax[unfolded abs] pmax[unfolded abs] inv'[unfolded abs] dist' exJ exFr])
qed

section \<open>Output deltas: the timestamp branch, mapping level\<close>

text \<open>\<^bold>\<open>The third \<open>smt\<close> site, discharged.\<close>  The prefix step this replaces
  (\<open>neg_compute_results_out_gc\<close>'s \<open>outp_eq\<close>,the prefix development closes with
  \<open>smt (verit, ccfv_threshold)\<close> over six facts, and all it is doing is observing that the
  \<open>None \<Rightarrow> undefined\<close> branch of the definition never fires, because every key in the
  back-index has a stored entry.  That is \<open>map_cong\<close> plus the \<open>nn\<close> hypothesis, so it
  is stated here as its own lemma: exactly one step can fail, and if it does the failure is a term
  mismatch rather than a search timeout.  Note the shape -- \<open>arg_cong\<close> under
  \<^const>\<open>concat\<close>, then \<open>map_cong\<close>, then the case analysis -- never requires the
  fifteen-line intermediate term to be written out.\<close>

lemma rneg_compute_results_snd_cong:
  assumes nn: "\<And>\<alpha>k. \<alpha>k \<in> set (back_index_all_\<alpha> back_index)
                     \<Longrightarrow> \<exists>inner pseq. mapping \<alpha>k = Some (inner, pseq)"
  shows "snd (rneg_compute_results obs' I ta back_index mapping)
       = concat (map (\<lambda>\<alpha>k. case mapping \<alpha>k of None \<Rightarrow> []
                   | Some (inner, pseq) \<Rightarrow>
                       zip (back_index_all_\<beta> \<alpha>k back_index)
                           (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                                            | Some sats \<Rightarrow> rneg_comp_res sats obs' I pseq ta))
                                (back_index_all_\<beta> \<alpha>k back_index)))
             (back_index_all_\<alpha> back_index))"
  unfolding rneg_compute_results_def Let_def prod.sel map_map
  by (rule arg_cong[where f = concat], rule map_cong[OF refl])
     (auto dest!: nn simp: comp_def)

text \<open>And the delta itself.  The absence set is FIXED here -- only \<open>obs\<close> moves -- so the
  right-hand side converts by the bridge and the per-key work is
  \<open>rneg_comp_res_out_gc\<close>.\<close>

lemma rneg_compute_results_out_gc:
  assumes wf:      "rwf_negi_gc Temporal.Past m dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs
                      back_index sats_seqs"
      and obs':    "obs' = insert_into_obsseq tp tsv obs"
      and notlit:  "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
      and tslo:    "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> tsv"
      and tshi:    "enat tsv \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and seqmax:  "\<forall>\<alpha>_key inner pseq \<beta>_key sats.
                      sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                      active_seq_maximal proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) \<beta>_key sats"
      and pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats.
                      sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                      parked_seq_maximal proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) \<beta>_key sats"
      and exJ:     "\<And>j. j < m \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      and exFr:    "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
  shows "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. oVal mm w) is)
                (snd (rneg_compute_results obs' I (dn (1 :: 2)) back_index sats_seqs)))
       = (\<lambda>(w, mm). oVal mm w) `
           (RNEGSINCE I obs' attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>
            - RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)"
proof -
  let ?A = "absent (set_of (dn (1 :: 2))) ooov\<alpha>"
  let ?t = "dn (1 :: 2)"
  from wf[unfolded rwf_negi_gc_def]
  have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" and Sobs: "wf_obs_seq obs"
   and S5: "attrs (1 :: 2) = fv_tra \<alpha>" and S6: "attrs (2 :: 2) = fv_tra \<beta>"
   and BI4: "distinct (back_index_all_\<alpha> back_index)" by auto
  from wf[unfolded rwf_negi_gc_def] have SATS: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_live m proj I obs ?A ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index
              \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}" by meson
  from wf[unfolded rwf_negi_gc_def] have LIVEB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> live_tp m I obs j
       \<longrightarrow> (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    by auto
  have pj: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
  have ns: "\<And>w mm obs0. ((w, mm) \<in> RNEGSINCE I obs0 attrs (set_of ?t) ooov\<alpha> ooov\<beta>)
        = (\<exists>j. (w, mm, j) \<in> SEQ proj ?A ooov\<beta> \<and> tp_qualifies I obs0 j mm)"
    by (auto simp: RNEGSINCE_def SEQ_def pj)
  define D where "D = (\<lambda>w. {mm. \<exists>j. (w, mm, j) \<in> SEQ proj ?A ooov\<beta> \<and> tp_qualifies I obs' j mm}
                          - {mm. \<exists>j. (w, mm, j) \<in> SEQ proj ?A ooov\<beta> \<and> tp_qualifies I obs j mm})"
  have Dchar: "\<And>w mm. (mm \<in> D w)
        = ((w, mm) \<in> RNEGSINCE I obs' attrs (set_of ?t) ooov\<alpha> ooov\<beta>
                     - RNEGSINCE I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>)"
    unfolding D_def using ns by auto
  have covb: "\<And>w mm. (w, mm) \<in> RNEGSINCE I obs' attrs (set_of ?t) ooov\<alpha> ooov\<beta>
                                 - RNEGSINCE I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>
                     \<Longrightarrow> w \<in> fst ` ooov\<beta>"
  proof -
    fix w mm assume "(w, mm) \<in> RNEGSINCE I obs' attrs (set_of ?t) ooov\<alpha> ooov\<beta>
                                - RNEGSINCE I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>"
    hence "(w, mm) \<in> RNEGSINCE I obs' attrs (set_of ?t) ooov\<alpha> ooov\<beta>" by auto
    then obtain j where "(w, mm, j) \<in> SEQ proj ?A ooov\<beta>" using ns by blast
    thus "w \<in> fst ` ooov\<beta>" by (force simp: SEQ_def image_iff)
  qed
  have RHS_eq: "(\<lambda>(w, mm). oVal mm w) `
        (RNEGSINCE I obs' attrs (set_of ?t) ooov\<alpha> ooov\<beta>
         - RNEGSINCE I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>)
      = (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. oVal mm w) ` (D w))"
  proof (rule set_eqI, rule iffI)
    fix x assume "x \<in> (\<lambda>(w, mm). oVal mm w) `
        (RNEGSINCE I obs' attrs (set_of ?t) ooov\<alpha> ooov\<beta>
         - RNEGSINCE I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>)"
    then obtain w mm where xwm: "x = oVal mm w"
      and d: "(w, mm) \<in> RNEGSINCE I obs' attrs (set_of ?t) ooov\<alpha> ooov\<beta>
                        - RNEGSINCE I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>" by auto
    have "w \<in> fst ` ooov\<beta>" using d covb by blast
    moreover have "mm \<in> D w" using d by (simp add: Dchar)
    ultimately show "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. oVal mm w) ` (D w))" using xwm by auto
  next
    fix x assume "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. oVal mm w) ` (D w))"
    then obtain w mm where mD: "mm \<in> D w" and xwm: "x = oVal mm w" by blast
    hence "(w, mm) \<in> RNEGSINCE I obs' attrs (set_of ?t) ooov\<alpha> ooov\<beta>
                     - RNEGSINCE I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>" by (simp add: Dchar)
    thus "x \<in> (\<lambda>(w, mm). oVal mm w) `
        (RNEGSINCE I obs' attrs (set_of ?t) ooov\<alpha> ooov\<beta>
         - RNEGSINCE I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>)" using xwm by auto
  qed
  have nn: "\<And>\<alpha>k. \<alpha>k \<in> set (back_index_all_\<alpha> back_index)
                  \<Longrightarrow> \<exists>inner pseq. sats_seqs \<alpha>k = Some (inner, pseq)"
  proof -
    fix \<alpha>k assume "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
    hence "\<alpha>k \<in> fst ` set back_index" by (simp add: set_back_index_all_\<alpha>)
    hence "sats_seqs \<alpha>k \<noteq> None" using SATS[rule_format, of \<alpha>k undefined]
      by (cases "sats_seqs \<alpha>k") auto
    thus "\<exists>inner pseq. sats_seqs \<alpha>k = Some (inner, pseq)" by auto
  qed
  have outp_eq: "snd (rneg_compute_results obs' I ?t back_index sats_seqs)
      = concat (map (\<lambda>\<alpha>k. case sats_seqs \<alpha>k of None \<Rightarrow> []
                  | Some (inner, pseq) \<Rightarrow>
                      zip (back_index_all_\<beta> \<alpha>k back_index)
                          (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                                           | Some sats \<Rightarrow> rneg_comp_res sats obs' I pseq ?t))
                               (back_index_all_\<beta> \<alpha>k back_index)))
            (back_index_all_\<alpha> back_index))"
    by (rule rneg_compute_results_snd_cong[OF nn])
  have perw: "\<And>\<alpha>k \<beta>k inner pseq sats. sats_seqs \<alpha>k = Some (inner, pseq) \<Longrightarrow> inner \<beta>k = Some sats
        \<Longrightarrow> set (snd (rneg_comp_res sats obs' I pseq ?t)) = D \<beta>k"
  proof -
    fix \<alpha>k \<beta>k inner pseq sats assume sq: "sats_seqs \<alpha>k = Some (inner, pseq)" and bs: "inner \<beta>k = Some sats"
    have vkey: "distinct pseq \<and> (case inner \<beta>k of
        Some sats \<Rightarrow> \<beta>k \<in> fst ` ooov\<beta> \<and> \<alpha>k = proj \<beta>k \<and> wf_Sats_live m proj I obs ?A ooov\<beta> \<beta>k sats
      | None \<Rightarrow> True) \<and> \<alpha>k \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>k back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>k, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})"
      using SATS[rule_format, of \<alpha>k \<beta>k] sq by simp
    have wfs: "wf_Sats_live m proj I obs ?A ooov\<beta> \<beta>k sats" using vkey bs by (auto split: option.splits)
    have p\<beta>: "\<alpha>k = proj \<beta>k" using vkey bs by (auto split: option.splits)
    have iv: "set pseq = {k. (proj \<beta>k, k) \<in> ooov\<alpha> \<and> live_tp m I obs k}" using vkey p\<beta> by auto
    have sm: "active_seq_maximal proj ?A \<beta>k sats" by (rule seqmax[rule_format, OF sq bs])
    have pm: "parked_seq_maximal proj ?A \<beta>k sats" by (rule pseqmax[rule_format, OF sq bs])
    show "set (snd (rneg_comp_res sats obs' I pseq ?t)) = D \<beta>k"
      unfolding D_def
      by (rule rneg_comp_res_out_gc[OF wfs sm pm iv obs' Sobs notlit tslo tshi exJ exFr])
  qed
  have lhs_eq: "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. oVal mm w) is)
                       (snd (rneg_compute_results obs' I ?t back_index sats_seqs)))
      = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                          | Some sats \<Rightarrow> rneg_comp_res sats obs' I pseq ?t))
            | None \<Rightarrow> {}))"
  proof -
    have "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. oVal mm w) is)
                 (snd (rneg_compute_results obs' I ?t back_index sats_seqs)))
        = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index).
             set (List.maps (\<lambda>(w, is). map (\<lambda>mm. oVal mm w) is)
                   (case sats_seqs \<alpha>k of None \<Rightarrow> []
                    | Some (inner, pseq) \<Rightarrow> zip (back_index_all_\<beta> \<alpha>k back_index)
                        (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                                         | Some sats \<Rightarrow> rneg_comp_res sats obs' I pseq ?t))
                             (back_index_all_\<beta> \<alpha>k back_index)))))"
      unfolding outp_eq maps_concat by (simp add: image_image)
    also have "\<dots> = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                          | Some sats \<Rightarrow> rneg_comp_res sats obs' I pseq ?t))
            | None \<Rightarrow> {}))"
    proof (rule SUP_cong[OF refl])
      fix \<alpha>k assume "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
      show "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. oVal mm w) is)
                  (case sats_seqs \<alpha>k of None \<Rightarrow> []
                   | Some (inner, pseq) \<Rightarrow> zip (back_index_all_\<beta> \<alpha>k back_index)
                       (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                                        | Some sats \<Rightarrow> rneg_comp_res sats obs' I pseq ?t))
                            (back_index_all_\<beta> \<alpha>k back_index))))
          = (\<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
               (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                    set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                              | Some sats \<Rightarrow> rneg_comp_res sats obs' I pseq ?t))
                | None \<Rightarrow> {}))"
      proof (cases "sats_seqs \<alpha>k")
        case None thus ?thesis by simp
      next
        case (Some ip)
        obtain inner pseq where ip: "ip = (inner, pseq)" by fastforce
        have "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. oVal mm w) is)
                    (zip (back_index_all_\<beta> \<alpha>k back_index)
                      (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                                       | Some sats \<Rightarrow> rneg_comp_res sats obs' I pseq ?t))
                           (back_index_all_\<beta> \<alpha>k back_index))))
            = (\<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (\<lambda>mm. oVal mm \<beta>k) `
                 set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                           | Some sats \<Rightarrow> rneg_comp_res sats obs' I pseq ?t)))"
          by (rule set_maps_zip_map[where g = \<open>\<lambda>w mm. oVal mm w\<close>
                and h = \<open>\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                                    | Some sats \<Rightarrow> rneg_comp_res sats obs' I pseq ?t)\<close>])
        thus ?thesis unfolding Some ip by simp
      qed
    qed
    finally show ?thesis .
  qed
  have lhsD: "(\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                          | Some sats \<Rightarrow> rneg_comp_res sats obs' I pseq ?t))
            | None \<Rightarrow> {}))
      = (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. oVal mm w) ` (D w))"
  proof (rule set_eqI, rule iffI)
    fix x assume "x \<in> (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                          | Some sats \<Rightarrow> rneg_comp_res sats obs' I pseq ?t))
            | None \<Rightarrow> {}))"
    then obtain \<alpha>k \<beta>k where ak: "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
      and bk: "\<beta>k \<in> set (back_index_all_\<beta> \<alpha>k back_index)"
      and xin: "x \<in> (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                          | Some sats \<Rightarrow> rneg_comp_res sats obs' I pseq ?t))
            | None \<Rightarrow> {})" by blast
    then obtain inner pseq where sq: "sats_seqs \<alpha>k = Some (inner, pseq)"
      by (cases "sats_seqs \<alpha>k") auto
    show "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. oVal mm w) ` (D w))"
    proof (cases "inner \<beta>k")
      case None thus ?thesis using xin sq by simp
    next
      case (Some sats)
      have "\<beta>k \<in> fst ` ooov\<beta>" using SATS[rule_format, of \<alpha>k \<beta>k] sq Some
        by (auto split: option.splits)
      moreover have "x \<in> (\<lambda>mm. oVal mm \<beta>k) ` (D \<beta>k)" using xin sq Some perw[OF sq Some] by simp
      ultimately show ?thesis by auto
    qed
  next
    fix x assume "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. oVal mm w) ` (D w))"
    then obtain w m0 where w: "w \<in> fst ` ooov\<beta>" and m0D: "m0 \<in> D w" and xwm: "x = oVal m0 w"
      by blast
    have m0new: "\<exists>j. (w, m0, j) \<in> SEQ proj ?A ooov\<beta> \<and> tp_qualifies I obs' j m0"
      and m0notold: "\<not> (\<exists>j. (w, m0, j) \<in> SEQ proj ?A ooov\<beta> \<and> tp_qualifies I obs j m0)"
      using m0D unfolding D_def by auto
    have m0ge: "m \<le> m0"
    proof (rule ccontr)
      assume "\<not> m \<le> m0" hence m0lt: "m0 < m" by simp
      have "(\<exists>j. (w, m0, j) \<in> SEQ proj ?A ooov\<beta> \<and> tp_qualifies I obs' j m0)
          = (\<exists>j. (w, m0, j) \<in> SEQ proj ?A ooov\<beta> \<and> tp_qualifies I obs j m0)"
        by (rule negsince_full_below_fr_eq[OF Sobs notlit tslo tshi exJ obs' m0lt])
      thus False using m0new m0notold by blast
    qed
    from m0new obtain j where jseq: "(w, m0, j) \<in> SEQ proj ?A ooov\<beta>"
      and jqual': "tp_qualifies I obs' j m0" by blast
    have jlive: "live_tp m I obs j"
      by (rule recent_qual_anchor_live[OF Sobs notlit tslo tshi exJ exFr obs' jqual' m0ge])
    have "(w, j) \<in> ooov\<beta>" using jseq by (simp add: SEQ_def)
    hence "(w, j) \<in> ooov\<beta> \<and> live_tp m I obs j" using jlive by simp
    then obtain inner pseq sats where sq: "sats_seqs (proj w) = Some (inner, pseq)"
      and bs: "inner w = Some sats" using LIVEB by blast
    have wbk: "w \<in> set (back_index_all_\<beta> (proj w) back_index)"
    proof -
      have "set (back_index_all_\<beta> (proj w) back_index) = dom inner"
        using SATS[rule_format, of "proj w" w] sq by simp
      thus ?thesis using bs by (auto simp: dom_def)
    qed
    have akbi: "proj w \<in> set (back_index_all_\<alpha> back_index)"
    proof -
      have "proj w \<in> fst ` set back_index" using SATS[rule_format, of "proj w" w] sq by simp
      thus ?thesis by (simp add: set_back_index_all_\<alpha>)
    qed
    have xup: "x \<in> (\<lambda>mm. oVal mm w) ` set (snd (rneg_comp_res sats obs' I pseq ?t))"
      using m0D perw[OF sq bs] xwm by simp
    have xcase: "x \<in> (case sats_seqs (proj w) of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm w) `
          set (snd (case inner w of None \<Rightarrow> (Sats [] [], [])
                    | Some sats \<Rightarrow> rneg_comp_res sats obs' I pseq ?t)) | None \<Rightarrow> {})"
      using xup sq bs by simp
    show "x \<in> (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                          | Some sats \<Rightarrow> rneg_comp_res sats obs' I pseq ?t))
            | None \<Rightarrow> {}))"
      using akbi wbk xcase by blast
  qed
  show ?thesis unfolding lhs_eq lhsD by (rule RHS_eq[symmetric])
qed

section \<open>The alpha-claim output delta: the lower bound\<close>

text \<open>\<^bold>\<open>Corrected scoping.\<close>  \<open>neg_compute_results_out_adv_gc\<close> is not a
  self-contained ~197-line transcription: it rests on \<open>update_time_out_adv_gc\<close>
   (prefix development), ~150 lines), which in turn rests on
  \<open>update_sats_time_snd_lb_extend\<close> (:2609, ~110 lines), and NEITHER was ported.  All three have
  a MOVING absence set, so none is a citation.  Every lemma BELOW them is already in place, though --
  the three \<open>_extend\<close> lemmas they consume are exactly the ones ported earlier -- so this is a
  three-lemma chain with no further dependencies, not an open-ended one.  This is the bottom of it.

  \<^bold>\<open>And the range form is again the cleaner one.\<close>  The prefix uses \<open>mle\<close> in exactly
  one place: to downgrade a \<^const>\<open>SEQ\<close> triple from the new absence set to the old one, by
  observing that every window point lies below \<open>wm\<^sub>\<alpha>\<close>.  Here the same step is
  \<open>covered_hull\<close> -- below the collection floor every point is already SETTLED on the old set,
  so the downgrade is membership rather than arithmetic.\<close>

lemma update_sats_time_snd_lb_extend:
  assumes wfobs:   "wf_obs_seq obs"
      and wf:      "wf_Sats_live m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and inv:     "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub:     "set_of ta \<subseteq> set_of ta'"
      and mle:     "m \<le> hull_of ta"
      and inv_i':  "set pseq_i' = {k. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>}"
      and dist_i': "distinct pseq_i'"
      and mm:      "mm \<in> set (snd (update_sats_time Temporal.Past
                     (Sats (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))
                           (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats))) obs I))"
  shows "m \<le> mm"
proof (rule ccontr)
  assume "\<not> m \<le> mm" hence mmlt: "mm < m" by simp
  have mmset: "\<And>k. k \<le> mm \<Longrightarrow> k \<in> set_of ta"
  proof -
    fix k assume "k \<le> mm"
    hence "k < hull_of ta" using mmlt mle by simp
    hence "covered ta k" by (rule covered_hull)
    thus "k \<in> set_of ta" unfolding covered_def .
  qed
  obtain prk unp out where sp: "split_on_opt_time_passive Temporal.Past
      (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)) [] [] [] obs I = (prk, unp, out)"
    by (cases "split_on_opt_time_passive Temporal.Past
        (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)) [] [] [] obs I") auto
  obtain kept upd out' where sa: "split_on_opt_time_active Temporal.Past
      (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I = (kept, upd, out')"
    by (cases "split_on_opt_time_active Temporal.Past
        (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I") auto
  obtain nact out'' where au: "apply_updates_list Temporal.Past kept (unp @ upd) [] = (nact, out'')"
    by (cases "apply_updates_list Temporal.Past kept (unp @ upd) []") auto
  have snd_eq: "snd (update_sats_time Temporal.Past
        (Sats (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))
              (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats))) obs I)
      = filter (\<lambda>m. m \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1])
          (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)))))
          (List.remdups (out @ out' @ out''))"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have nact_eq: "active (fst (update_sats_time Temporal.Past
        (Sats (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))
              (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats))) obs I)) = nact"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have go1: "\<And>x. lowest_out (ranti_pseq_fn_sat x pseq ta') = lowest_out x"
    and go2: "\<And>x. highest_out (ranti_pseq_fn_sat x pseq ta') = highest_out x"
    using ranti_pseq_fn_sat_geom by blast+
  have RAaout: "(\<Union>s\<in>set (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)).
                   {lowest_out s..highest_out s})
              = (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
    using go1 go2 by auto
  have mm_notold: "mm \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
  proof -
    have "mm \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1])
            (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))))"
      using mm unfolding snd_eq by auto
    hence "mm \<notin> (\<Union>s\<in>set (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)).
             {lowest_out s..highest_out s})" by fastforce
    thus ?thesis using RAaout by blast
  qed
  have mm_new: "mm \<in> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
    using mm update_sats_time_out_sound[of Temporal.Past
        "Sats (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))
              (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats))" obs I] nact_eq by blast
  have kc1: "\<forall>s\<in>set kept. wf_Sat Temporal.Past proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v s"
   and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
   and kc4: "\<not> overlap kept Temporal.Past"
   and kc6: "\<forall>s\<in>set kept. sat_endpoints_ok I obs s"
    using update_time_sats_kept_wf_extend[OF wfobs wf inv sub] sa by auto
  have uwf: "\<forall>s\<in>set (unp @ upd). wf_Sat Temporal.Past proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v s
             \<and> sat_endpoints_ok I obs s"
    using update_time_sats_updates_wf_extend[OF wfobs wf inv sub inv_i' dist_i'] sp sa by simp
  have aul_sub: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s})
      \<subseteq> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})
        \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
    using apply_updates_list_reach_subset[OF wfobs kc1 kc2 kc4 kc6 uwf] au by simp
  have kept_sub: "set kept \<subseteq> set (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))"
    using split_active_old_subset[of Temporal.Past
        "map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)" "[]" "[]" "[]" obs I] sa by simp
  have ku_reg: "\<forall>s\<in>set upd. \<exists>a0\<in>set (active sats). lowest_tp s = lowest_tp a0 \<and> highest_tp s = highest_tp a0"
  proof
    fix s assume "s \<in> set upd"
    hence "s \<in> set (fst (snd (split_on_opt_time_active Temporal.Past
             (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I)))"
      using sa by simp
    hence "s \<in> (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                     \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                 then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                     (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                 else e) ` set (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))"
      using split_active_set[of "map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)"
              "[]" "[]" "[]" obs I] by auto
    then obtain e where ein: "e \<in> set (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))"
      and seqe: "s = (if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                       \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                   then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                       (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                   else e)" by blast
    from ein obtain e0 where e0: "e0 \<in> set (active sats)" and ee: "e = ranti_pseq_fn_sat e0 pseq ta'" by auto
    have se: "lowest_tp s = lowest_tp e \<and> highest_tp s = highest_tp e"
      using seqe by (auto simp: update_sat_geom split: if_splits)
    have ee0: "lowest_tp e = lowest_tp e0 \<and> highest_tp e = highest_tp e0"
      using ee by (simp add: ranti_pseq_fn_sat_geom)
    show "\<exists>a0\<in>set (active sats). lowest_tp s = lowest_tp a0 \<and> highest_tp s = highest_tp a0"
      using e0 se ee0 by auto
  qed
  have unp_pts: "\<forall>s\<in>set unp. lowest_tp s = highest_tp s"
    using split_passive_new_points[of "[]"
        "map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)" "[]" "[]" obs I] sp by simp
  from mm_new aul_sub have "mm \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})
      \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})" by blast
  hence "mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
  proof
    assume "mm \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})"
    then obtain s where s: "s \<in> set kept" and mms: "mm \<in> {lowest_out s..highest_out s}" by blast
    have "s \<in> set (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))" using s kept_sub by blast
    thus ?thesis unfolding RAaout[symmetric] using mms by auto
  next
    assume "mm \<in> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
    then obtain s where s: "s \<in> set (unp @ upd)" and mms: "mm \<in> {lowest_out s..highest_out s}" by blast
    have wfs': "wf_Sat Temporal.Past proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v s"
      using s uwf by simp
    have regs: "{lowest_out s..highest_out s}
        = {q. \<exists>j. (v, q, j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>
                  \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j q}"
      using wfs' by (simp add: wf_Sat_def)
    from mms regs obtain j where jseq: "(v, mm, j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>"
      and jlo: "lowest_tp s \<le> j" and jhi: "j \<le> highest_tp s" and jqual: "tp_qualifies I obs j mm"
      by auto
    have jmm: "j \<le> mm" using jseq by (simp add: SEQ_def)
    have jbeta: "(v, j) \<in> ooov\<beta>" using jseq by (simp add: SEQ_def)
    have jseq': "(v, mm, j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) ooov\<beta>"
    proof -
      have "\<forall>k \<in> {j + 1 ..< mm + 1}. (proj v, k) \<in> absent (set_of ta) ooov\<alpha>"
      proof
        fix k assume k: "k \<in> {j + 1 ..< mm + 1}"
        hence kmm: "k \<le> mm" by simp
        have "(proj v, k) \<in> absent (set_of ta') ooov\<alpha>" using jseq k by (simp add: SEQ_def)
        hence nv: "(proj v, k) \<notin> ooov\<alpha>" by simp
        have "k \<in> set_of ta" by (rule mmset[OF kmm])
        thus "(proj v, k) \<in> absent (set_of ta) ooov\<alpha>" using nv by simp
      qed
      thus ?thesis using jmm jbeta by (simp add: SEQ_def)
    qed
    from s have "s \<in> set unp \<union> set upd" by auto
    thus ?thesis
    proof
      assume "s \<in> set upd"
      with ku_reg obtain a0 where a0: "a0 \<in> set (active sats)"
        and alo: "lowest_tp s = lowest_tp a0" and ahi: "highest_tp s = highest_tp a0" by blast
      have wfa0: "wf_Sat Temporal.Past proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v a0"
        using a0 wf by (simp add: wf_Sats_live_def)
      have rega0: "{lowest_out a0..highest_out a0}
          = {q. \<exists>j. (v, q, j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) ooov\<beta>
                    \<and> lowest_tp a0 \<le> j \<and> j \<le> highest_tp a0 \<and> tp_qualifies I obs j q}"
        using wfa0 by (simp add: wf_Sat_def)
      have "mm \<in> {lowest_out a0..highest_out a0}"
        using jseq' jlo jhi jqual rega0 alo ahi by auto
      thus ?thesis using a0 by blast
    next
      assume sU: "s \<in> set unp"
      hence pt: "lowest_tp s = highest_tp s" using unp_pts by simp
      have jeq: "j = lowest_tp s" using jlo jhi pt by simp
      have "\<exists>p\<in>set (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)). lowest_tp s = beta_tp p"
        using sU split_passive_unparked_beta[of
            "map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)" "[]" "[]" "[]" obs I] sp
        by auto
      then obtain p where p: "p \<in> set (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats))"
        and pb: "lowest_tp s = beta_tp p" by blast
      from p obtain p0 where p0: "p0 \<in> set (parked sats)" and pe: "p = ranti_pseq_fn_seq p0 pseq ta'"
        by auto
      have pb0: "beta_tp p = beta_tp p0" using pe by (simp add: ranti_pseq_fn_seq_geom)
      have plive: "live_tp m I obs (beta_tp p0)" using p0 wf by (simp add: wf_Sats_live_def)
      have pbeta: "(v, beta_tp p0) \<in> ooov\<beta>" using p0 wf by (simp add: wf_Sats_live_def)
      have jlive': "(v, j) \<in> live_verdicts m I obs ooov\<beta>"
        using plive pbeta jeq pb pb0 by (simp add: live_verdicts_def)
      have jseqlive: "(v, mm, j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) (live_verdicts m I obs ooov\<beta>)"
        using jseq' jlive' by (auto simp: SEQ_def live_verdicts_def)
      show ?thesis using seq_imp_active_out_gc[OF wf jseqlive jqual] by simp
    qed
  qed
  with mm_notold show False by blast
qed

text \<open>The middle lemma of the chain: what a widening claim EMITS, per key.  The port of
  \<open>update_time_out_adv_gc\<close>  (prefix development).  Both uses of the frontier hypothesis
  become \<open>covered_hull\<close>: below the collection floor every point is settled on the OLD set, so
  the two absence sets literally agree there and the \<^const>\<open>SEQ\<close> downgrade is membership.\<close>

lemma update_time_out_adv_gc:
  assumes wfobs:   "wf_obs_seq obs"
      and wf:      "wf_Sats_live m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and inv:     "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub:     "set_of ta \<subseteq> set_of ta'"
      and mle:     "m \<le> hull_of ta"
      and inv_i':  "set pseq_i' = {k. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>}"
      and dist_i': "distinct pseq_i'"
      and exFr:    "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
  shows "set (snd (update_sats_time Temporal.Past
             (Sats (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))
                   (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats))) obs I))
       = {mm. \<exists>j. (v, mm, j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm}
       - {mm. \<exists>j. (v, mm, j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm}"
proof -
  let ?pre = "Sats (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))
                   (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats))"
  have wf'_i: "wf_Sats_live m proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v
                 (fst (update_sats_time Temporal.Past ?pre obs I))"
    by (rule wf_Sats_update_sats_time_live_extend[OF wfobs wf inv sub inv_i' dist_i'])
  have go1: "\<And>x. lowest_out (ranti_pseq_fn_sat x pseq ta') = lowest_out x"
    and go2: "\<And>x. highest_out (ranti_pseq_fn_sat x pseq ta') = highest_out x"
    using ranti_pseq_fn_sat_geom by blast+
  obtain prk unp out where sp: "split_on_opt_time_passive Temporal.Past
      (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)) [] [] [] obs I = (prk, unp, out)"
    by (cases "split_on_opt_time_passive Temporal.Past
        (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)) [] [] [] obs I") auto
  obtain kept upd out' where sa: "split_on_opt_time_active Temporal.Past
      (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I = (kept, upd, out')"
    by (cases "split_on_opt_time_active Temporal.Past
        (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I") auto
  obtain nact out'' where au: "apply_updates_list Temporal.Past kept (unp @ upd) [] = (nact, out'')"
    by (cases "apply_updates_list Temporal.Past kept (unp @ upd) []") auto
  have snd_eq: "snd (update_sats_time Temporal.Past ?pre obs I)
      = filter (\<lambda>m. m \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1])
          (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)))))
          (List.remdups (out @ out' @ out''))"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have nact_eq: "active (fst (update_sats_time Temporal.Past ?pre obs I)) = nact"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have RAaout: "(\<Union>s\<in>set (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)).
                   {lowest_out s..highest_out s})
              = (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
    by (auto simp: go1 go2)
  have kc1: "\<forall>s\<in>set kept. wf_Sat Temporal.Past proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v s"
   and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
   and kc4: "\<not> overlap kept Temporal.Past"
   and kc6: "\<forall>s\<in>set kept. sat_endpoints_ok I obs s"
    using update_time_sats_kept_wf_extend[OF wfobs wf inv sub] sa by auto
  have uwf: "\<forall>s\<in>set (unp @ upd). wf_Sat Temporal.Past proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v s
             \<and> sat_endpoints_ok I obs s"
    using update_time_sats_updates_wf_extend[OF wfobs wf inv sub inv_i' dist_i'] sp sa by simp
  have unp_out: "(\<Union>s\<in>set unp. {lowest_out s..highest_out s}) = set out"
  proof -
    have "set (snd (snd (split_on_opt_time_passive Temporal.Past
            (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)) [] [] [] obs I)))
        = (\<Union>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past
            (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)) [] [] [] obs I))).
             {lowest_out s..highest_out s})"
      by (rule split_passive_out_unparked_gen) simp
    thus ?thesis using sp by simp
  qed
  have act_bounds: "\<forall>s\<in>set (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)).
       lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
  proof
    fix s assume "s \<in> set (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))"
    then obtain s0 where s0: "s0 \<in> set (active sats)" and es: "s = ranti_pseq_fn_sat s0 pseq ta'" by auto
    have wfs0: "wf_Sat Temporal.Past proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s0"
      using s0 wf by (simp add: wf_Sats_live_def)
    have b0: "lowest_tp s0 \<le> lowest_out s0 \<and> lowest_out s0 \<le> highest_out s0 \<and> highest_out s0 \<le> seq s0"
      using wfs0 by (auto simp: wf_Sat_Past_unfold)
    have seqge: "seq s0 \<le> seq s" unfolding es by (simp add: ranti_pseq_fn_sat_eq)
    have ls: "lowest_tp s = lowest_tp s0" "lowest_out s = lowest_out s0" "highest_out s = highest_out s0"
      unfolding es by (simp_all add: ranti_pseq_fn_sat_geom)
    show "lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
      unfolding ls using b0 seqge by (intro conjI; linarith)
  qed
  have upd_sub: "(\<Union>s\<in>set upd. {lowest_out s..highest_out s})
      \<subseteq> (\<Union>s\<in>set (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)).
             {lowest_out s..highest_out s}) \<union> set out'"
  proof -
    have "(\<Union>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past
            (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I))).
             {lowest_out s..highest_out s})
        \<subseteq> (\<Union>s\<in>set ([] :: Sat list). {lowest_out s..highest_out s})
          \<union> (\<Union>s\<in>set (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)).
                 {lowest_out s..highest_out s})
          \<union> set (snd (snd (split_on_opt_time_active Temporal.Past
                 (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I)))"
      by (rule split_active_upd_reach[OF act_bounds])
    thus ?thesis using sa by simp
  qed
  have aul_sub: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s})
      \<subseteq> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})
        \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
    using apply_updates_list_reach_subset[OF wfobs kc1 kc2 kc4 kc6 uwf] au by simp
  have kept_sub: "set kept \<subseteq> set (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))"
    using split_active_old_subset[of Temporal.Past
        "map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)" "[]" "[]" "[]" obs I] sa by simp
  have claimA: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s})
      \<subseteq> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}) \<union> set (out @ out' @ out'')"
  proof -
    have kS: "(\<Union>s\<in>set kept. {lowest_out s..highest_out s})
        \<subseteq> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      using kept_sub RAaout by auto
    have uS: "(\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})
        \<subseteq> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}) \<union> set (out @ out' @ out'')"
      using unp_out upd_sub RAaout by auto
    show ?thesis using aul_sub kS uS by blast
  qed
  show ?thesis
  proof (rule equalityI)
    show "set (snd (update_sats_time Temporal.Past ?pre obs I))
        \<subseteq> {mm. \<exists>j. (v, mm, j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm}
        - {mm. \<exists>j. (v, mm, j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm}"
    proof
      fix mm assume mm: "mm \<in> set (snd (update_sats_time Temporal.Past ?pre obs I))"
      have mge: "m \<le> mm"
        by (rule update_sats_time_snd_lb_extend[OF wfobs wf inv sub mle inv_i' dist_i' mm])
      have "mm \<in> (\<Union>s\<in>set (active (fst (update_sats_time Temporal.Past ?pre obs I))).
                    {lowest_out s..highest_out s})"
        using mm update_sats_time_out_sound[of Temporal.Past ?pre obs I] by blast
      then obtain s where s: "s \<in> set (active (fst (update_sats_time Temporal.Past ?pre obs I)))"
        and mms: "mm \<in> {lowest_out s..highest_out s}" by blast
      have mm_newfull: "\<exists>j. (v, mm, j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>
                             \<and> tp_qualifies I obs j mm"
        using active_out_imp_seq_gc[OF wf'_i s] mms by auto
      have mm_notoldregion: "mm \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      proof -
        have "mm \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1])
                (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))))"
          using mm unfolding snd_eq by auto
        hence "mm \<notin> (\<Union>s\<in>set (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)).
                 {lowest_out s..highest_out s})" by fastforce
        thus ?thesis using RAaout by blast
      qed
      have mm_notoldfull: "\<not> (\<exists>j. (v, mm, j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) ooov\<beta>
                                  \<and> tp_qualifies I obs j mm)"
      proof
        assume "\<exists>j. (v, mm, j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) ooov\<beta>
                     \<and> tp_qualifies I obs j mm"
        then obtain j where jseq: "(v, mm, j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) ooov\<beta>"
          and jqual: "tp_qualifies I obs j mm" by blast
        have jlive: "live_tp m I obs j" by (rule qual_anchor_live[OF wfobs exFr jqual mge])
        have "(v, j) \<in> ooov\<beta>" using jseq by (simp add: SEQ_def)
        hence jlv: "(v, j) \<in> live_verdicts m I obs ooov\<beta>" using jlive by (simp add: live_verdicts_def)
        have jseqlive: "(v, mm, j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>)
                          (live_verdicts m I obs ooov\<beta>)"
          using jseq jlv by (auto simp: SEQ_def live_verdicts_def)
        have "mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
          using seq_imp_active_out_gc[OF wf jseqlive jqual] by auto
        with mm_notoldregion show False by blast
      qed
      show "mm \<in> {mm. \<exists>j. (v, mm, j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>
                            \<and> tp_qualifies I obs j mm}
                 - {mm. \<exists>j. (v, mm, j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) ooov\<beta>
                            \<and> tp_qualifies I obs j mm}"
        using mm_newfull mm_notoldfull by blast
    qed
  next
    show "{mm. \<exists>j. (v, mm, j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm}
        - {mm. \<exists>j. (v, mm, j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm}
        \<subseteq> set (snd (update_sats_time Temporal.Past ?pre obs I))"
    proof
      fix mm assume "mm \<in> {mm. \<exists>j. (v, mm, j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>
                                     \<and> tp_qualifies I obs j mm}
                     - {mm. \<exists>j. (v, mm, j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) ooov\<beta>
                                     \<and> tp_qualifies I obs j mm}"
      hence mmnew: "\<exists>j. (v, mm, j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>
                          \<and> tp_qualifies I obs j mm"
        and mmnotold: "\<not> (\<exists>j. (v, mm, j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) ooov\<beta>
                                \<and> tp_qualifies I obs j mm)" by auto
      have mge: "m \<le> mm"
      proof (rule ccontr)
        assume "\<not> m \<le> mm" hence mmlt: "mm < m" by simp
        text \<open>\<^bold>\<open>Do NOT hand this to a search tactic as a simp rule.\<close>  The prefix closes the
          corresponding step with \<open>force simp: SEQ_def keq\<close>, where \<open>keq\<close> equates two
          \<open>absent_below\<close> memberships.  The range analogue equates two \<^const>\<open>absent\<close>
          memberships, and \<open>absent_iff\<close> is a \<open>[simp]\<close> rule that decomposes both sides --
          so the conditional rewrite's left-hand side is destroyed before it can fire and
          \<open>force\<close> searches forever (one \<open>poly\<close> pegged at 100% for 7 minutes).  Only the
          downward direction is needed, so it is spelled out instead, in the same shape that already
          worked in \<open>update_sats_time_snd_lb_extend\<close>.\<close>
        have mmset: "\<And>k. k \<le> mm \<Longrightarrow> k \<in> set_of ta"
        proof -
          fix k assume "k \<le> mm"
          hence "k < hull_of ta" using mmlt mle by simp
          hence "covered ta k" by (rule covered_hull)
          thus "k \<in> set_of ta" unfolding covered_def .
        qed
        have seq_dn: "\<And>j. (v, mm, j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>
                          \<Longrightarrow> (v, mm, j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) ooov\<beta>"
        proof -
          fix j assume js: "(v, mm, j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>"
          have jm: "j \<le> mm" and jb: "(v, j) \<in> ooov\<beta>" using js by (simp_all add: SEQ_def)
          have "\<forall>k \<in> {j + 1 ..< mm + 1}. (proj v, k) \<in> absent (set_of ta) ooov\<alpha>"
          proof
            fix k assume kin: "k \<in> {j + 1 ..< mm + 1}"
            hence kmm: "k \<le> mm" by simp
            have "(proj v, k) \<in> absent (set_of ta') ooov\<alpha>" using js kin by (simp add: SEQ_def)
            hence nv: "(proj v, k) \<notin> ooov\<alpha>" by simp
            have "k \<in> set_of ta" by (rule mmset[OF kmm])
            thus "(proj v, k) \<in> absent (set_of ta) ooov\<alpha>" using nv by simp
          qed
          thus "(v, mm, j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) ooov\<beta>"
            using jm jb by (simp add: SEQ_def)
        qed
        have "\<exists>j. (v, mm, j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) ooov\<beta>
                   \<and> tp_qualifies I obs j mm" using mmnew seq_dn by blast
        thus False using mmnotold by blast
      qed
      from mmnew obtain j where jseq: "(v, mm, j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>"
        and jqual: "tp_qualifies I obs j mm" by blast
      have jlive: "live_tp m I obs j" by (rule qual_anchor_live[OF wfobs exFr jqual mge])
      have "(v, j) \<in> ooov\<beta>" using jseq by (simp add: SEQ_def)
      hence jlv: "(v, j) \<in> live_verdicts m I obs ooov\<beta>" using jlive by (simp add: live_verdicts_def)
      have jseqlive: "(v, mm, j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>)
                        (live_verdicts m I obs ooov\<beta>)"
        using jseq jlv by (auto simp: SEQ_def live_verdicts_def)
      have mm_newregion: "mm \<in> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
        using seq_imp_active_out_gc[OF wf'_i jseqlive jqual] nact_eq by auto
      have mm_notoldregion: "mm \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      proof
        assume "mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
        then obtain s where s: "s \<in> set (active sats)" and mms: "mm \<in> {lowest_out s..highest_out s}"
          by blast
        have "\<exists>j. (v, mm, j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm"
          using active_out_imp_seq_gc[OF wf s] mms by auto
        with mmnotold show False by blast
      qed
      have "mm \<in> set (out @ out' @ out'')" using mm_newregion claimA mm_notoldregion by blast
      moreover have "mm \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1])
              (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))))"
        using mm_notoldregion RAaout by fastforce
      ultimately show "mm \<in> set (snd (update_sats_time Temporal.Past ?pre obs I))"
        using snd_eq by auto
    qed
  qed
qed

text \<open>The top of the chain: what a widening alpha claim EMITS, at the mapping level.  The port of
  \<open>neg_compute_results_out_adv_gc\<close>  (prefix development).  This is the delta the novel
  alpha-\<^const>\<open>Cmp\<close> branch of \<^const>\<open>neg_since_op\<close> produces, so it is the one
  output lemma the batch induction needs for the branch that has no counterpart in any other range
  operator.

  \<open>outp_eq\<close> is free: \<open>rneg_compute_results_snd_cong\<close> is stated over a free observation
  sequence and a free completed set, so the SAME lemma that discharged the timestamp branch's
  \<open>smt\<close> discharges this one by instantiation.  The \<open>m0ge\<close> step is written out rather
  than handed to \<open>force\<close>, for the reason recorded at
  \<open>update_time_out_adv_gc\<close>.\<close>

lemma rneg_compute_results_out_adv_gc:
  assumes wf:      "rwf_negi_gc Temporal.Past m dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs
                      back_index sats_seqs"
      and sub:     "set_of (dn (1 :: 2)) \<subseteq> set_of (dn' (1 :: 2))"
      and mle:     "m \<le> hull_of (dn (1 :: 2))"
      and seqmax:  "\<forall>\<alpha>_key inner pseq \<beta>_key sats.
                      sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                      active_seq_maximal proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) \<beta>_key sats"
      and pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats.
                      sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                      parked_seq_maximal proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) \<beta>_key sats"
      and exFr:    "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
  shows "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. oVal mm w) is)
                (snd (rneg_compute_results obs I (dn' (1 :: 2)) back_index sats_seqs)))
       = (\<lambda>(w, mm). oVal mm w) `
           (RNEGSINCE I obs attrs (set_of (dn' (1 :: 2))) ooov\<alpha> ooov\<beta>
            - RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)"
proof -
  let ?A  = "absent (set_of (dn (1 :: 2))) ooov\<alpha>"
  let ?A' = "absent (set_of (dn' (1 :: 2))) ooov\<alpha>"
  let ?t  = "dn' (1 :: 2)"
  from wf[unfolded rwf_negi_gc_def]
  have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" and Sobs: "wf_obs_seq obs"
   and S5: "attrs (1 :: 2) = fv_tra \<alpha>" and S6: "attrs (2 :: 2) = fv_tra \<beta>"
   and BI4: "distinct (back_index_all_\<alpha> back_index)" by auto
  from wf[unfolded rwf_negi_gc_def] have SATS: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_live m proj I obs ?A ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index
              \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}" by meson
  from wf[unfolded rwf_negi_gc_def] have LIVEB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> live_tp m I obs j
       \<longrightarrow> (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    by auto
  have pj: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
  have ns: "\<And>w mm D0. ((w, mm) \<in> RNEGSINCE I obs attrs D0 ooov\<alpha> ooov\<beta>)
        = (\<exists>j. (w, mm, j) \<in> SEQ proj (absent D0 ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm)"
    by (auto simp: RNEGSINCE_def SEQ_def pj)
  define D where "D = (\<lambda>w. {mm. \<exists>j. (w, mm, j) \<in> SEQ proj ?A' ooov\<beta> \<and> tp_qualifies I obs j mm}
                          - {mm. \<exists>j. (w, mm, j) \<in> SEQ proj ?A ooov\<beta> \<and> tp_qualifies I obs j mm})"
  have Dchar: "\<And>w mm. (mm \<in> D w)
        = ((w, mm) \<in> RNEGSINCE I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>
                     - RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)"
    unfolding D_def using ns by auto
  have covb: "\<And>w mm. (w, mm) \<in> RNEGSINCE I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>
                                 - RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>
                     \<Longrightarrow> w \<in> fst ` ooov\<beta>"
  proof -
    fix w mm assume "(w, mm) \<in> RNEGSINCE I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>
                                - RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>"
    hence "(w, mm) \<in> RNEGSINCE I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>" by auto
    then obtain j where "(w, mm, j) \<in> SEQ proj ?A' ooov\<beta>" using ns by blast
    thus "w \<in> fst ` ooov\<beta>" by (force simp: SEQ_def image_iff)
  qed
  have RHS_eq: "(\<lambda>(w, mm). oVal mm w) `
        (RNEGSINCE I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>
         - RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)
      = (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. oVal mm w) ` (D w))"
  proof (rule set_eqI, rule iffI)
    fix x assume "x \<in> (\<lambda>(w, mm). oVal mm w) `
        (RNEGSINCE I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>
         - RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)"
    then obtain w mm where xwm: "x = oVal mm w"
      and d: "(w, mm) \<in> RNEGSINCE I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>
                        - RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>" by auto
    have "w \<in> fst ` ooov\<beta>" using d covb by blast
    moreover have "mm \<in> D w" using d by (simp add: Dchar)
    ultimately show "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. oVal mm w) ` (D w))" using xwm by auto
  next
    fix x assume "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. oVal mm w) ` (D w))"
    then obtain w mm where mD: "mm \<in> D w" and xwm: "x = oVal mm w" by blast
    hence "(w, mm) \<in> RNEGSINCE I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>
                     - RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>"
      by (simp add: Dchar)
    thus "x \<in> (\<lambda>(w, mm). oVal mm w) `
        (RNEGSINCE I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>
         - RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)" using xwm by auto
  qed
  have nn: "\<And>\<alpha>k. \<alpha>k \<in> set (back_index_all_\<alpha> back_index)
                  \<Longrightarrow> \<exists>inner pseq. sats_seqs \<alpha>k = Some (inner, pseq)"
  proof -
    fix \<alpha>k assume "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
    hence "\<alpha>k \<in> fst ` set back_index" by (simp add: set_back_index_all_\<alpha>)
    hence "sats_seqs \<alpha>k \<noteq> None" using SATS[rule_format, of \<alpha>k undefined]
      by (cases "sats_seqs \<alpha>k") auto
    thus "\<exists>inner pseq. sats_seqs \<alpha>k = Some (inner, pseq)" by auto
  qed
  have outp_eq: "snd (rneg_compute_results obs I ?t back_index sats_seqs)
      = concat (map (\<lambda>\<alpha>k. case sats_seqs \<alpha>k of None \<Rightarrow> []
                  | Some (inner, pseq) \<Rightarrow>
                      zip (back_index_all_\<beta> \<alpha>k back_index)
                          (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                                           | Some sats \<Rightarrow> rneg_comp_res sats obs I pseq ?t))
                               (back_index_all_\<beta> \<alpha>k back_index)))
            (back_index_all_\<alpha> back_index))"
    by (rule rneg_compute_results_snd_cong[OF nn])
  have perw: "\<And>\<alpha>k \<beta>k inner pseq sats. sats_seqs \<alpha>k = Some (inner, pseq) \<Longrightarrow> inner \<beta>k = Some sats
        \<Longrightarrow> set (snd (rneg_comp_res sats obs I pseq ?t)) = D \<beta>k"
  proof -
    fix \<alpha>k \<beta>k inner pseq sats
    assume sq: "sats_seqs \<alpha>k = Some (inner, pseq)" and bs: "inner \<beta>k = Some sats"
    have vkey: "distinct pseq \<and> (case inner \<beta>k of
        Some sats \<Rightarrow> \<beta>k \<in> fst ` ooov\<beta> \<and> \<alpha>k = proj \<beta>k \<and> wf_Sats_live m proj I obs ?A ooov\<beta> \<beta>k sats
      | None \<Rightarrow> True) \<and> \<alpha>k \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>k back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>k, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})"
      using SATS[rule_format, of \<alpha>k \<beta>k] sq by simp
    have wfs: "wf_Sats_live m proj I obs ?A ooov\<beta> \<beta>k sats" using vkey bs by (auto split: option.splits)
    have p\<beta>: "\<alpha>k = proj \<beta>k" using vkey bs by (auto split: option.splits)
    have iv: "set pseq = {k. (proj \<beta>k, k) \<in> ooov\<alpha> \<and> live_tp m I obs k}" using vkey p\<beta> by auto
    have aalive: "\<forall>s\<in>set (active sats). live_tp m I obs (highest_tp s)"
      using wfs by (simp add: wf_Sats_live_def)
    have palive: "\<forall>s\<in>set (parked sats). live_tp m I obs (beta_tp s)"
      using wfs by (simp add: wf_Sats_live_def)
    define pseq_full where "pseq_full = sorted_list_of_set {k. (proj \<beta>k, k) \<in> ooov\<alpha>}"
    have fin: "finite {k. (proj \<beta>k, k) \<in> ooov\<alpha>}"
    proof (rule finite_subset[of _ "set pseq \<union> {0..<m}"])
      show "{k. (proj \<beta>k, k) \<in> ooov\<alpha>} \<subseteq> set pseq \<union> {0..<m}"
        using iv by (simp add: live_tp_def) fastforce
    qed simp
    have setf: "set pseq_full = {k. (proj \<beta>k, k) \<in> ooov\<alpha>}"
      unfolding pseq_full_def using fin by simp
    have eq: "rneg_comp_res sats obs I pseq ?t = rneg_comp_res sats obs I pseq_full ?t"
    proof (rule rneg_comp_res_gaps_cong)
      show "\<forall>s\<in>set (active sats). {g \<in> set (anti_gaps pseq ?t). highest_tp s < g}
                                = {g \<in> set (anti_gaps pseq_full ?t). highest_tp s < g}"
      proof
        fix s assume s: "s \<in> set (active sats)"
        have lv: "live_tp m I obs (highest_tp s)" using aalive s by blast
        show "{g \<in> set (anti_gaps pseq ?t). highest_tp s < g}
            = {g \<in> set (anti_gaps pseq_full ?t). highest_tp s < g}"
          by (rule anti_gaps_live_full_above_eq
                     [where a = "proj \<beta>k" and A = ooov\<alpha> and m = m and I = I, OF Sobs lv iv setf])
      qed
      show "\<forall>sv\<in>set (parked sats). {g \<in> set (anti_gaps pseq ?t). beta_tp sv < g}
                                 = {g \<in> set (anti_gaps pseq_full ?t). beta_tp sv < g}"
      proof
        fix sv assume s: "sv \<in> set (parked sats)"
        have lv: "live_tp m I obs (beta_tp sv)" using palive s by blast
        show "{g \<in> set (anti_gaps pseq ?t). beta_tp sv < g}
            = {g \<in> set (anti_gaps pseq_full ?t). beta_tp sv < g}"
          by (rule anti_gaps_live_full_above_eq
                     [where a = "proj \<beta>k" and A = ooov\<alpha> and m = m and I = I, OF Sobs lv iv setf])
      qed
    qed
    have nc: "rneg_comp_res sats obs I pseq_full ?t
            = update_sats_time Temporal.Past
                (Sats (map (\<lambda>s. ranti_pseq_fn_sat s pseq_full ?t) (active sats))
                      (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq_full ?t) (parked sats))) obs I"
      by (rule rneg_comp_res_eq)
    define pi' where "pi' = absent_list proj \<beta>k ooov\<alpha> ?t"
    have inv_i': "set pi' = {k. (proj \<beta>k, k) \<in> absent (set_of ?t) ooov\<alpha>}"
      unfolding pi'_def by (rule set_absent_list)
    have dist_i': "distinct pi'" unfolding pi'_def by (rule distinct_absent_list)
    have "set (snd (update_sats_time Temporal.Past
            (Sats (map (\<lambda>s. ranti_pseq_fn_sat s pseq_full ?t) (active sats))
                  (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq_full ?t) (parked sats))) obs I)) = D \<beta>k"
      unfolding D_def
      by (rule update_time_out_adv_gc[OF Sobs wfs setf sub mle inv_i' dist_i' exFr])
    thus "set (snd (rneg_comp_res sats obs I pseq ?t)) = D \<beta>k" using eq nc by simp
  qed
  have lhs_eq: "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. oVal mm w) is)
                       (snd (rneg_compute_results obs I ?t back_index sats_seqs)))
      = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                          | Some sats \<Rightarrow> rneg_comp_res sats obs I pseq ?t))
            | None \<Rightarrow> {}))"
  proof -
    have "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. oVal mm w) is)
                 (snd (rneg_compute_results obs I ?t back_index sats_seqs)))
        = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index).
             set (List.maps (\<lambda>(w, is). map (\<lambda>mm. oVal mm w) is)
                   (case sats_seqs \<alpha>k of None \<Rightarrow> []
                    | Some (inner, pseq) \<Rightarrow> zip (back_index_all_\<beta> \<alpha>k back_index)
                        (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                                         | Some sats \<Rightarrow> rneg_comp_res sats obs I pseq ?t))
                             (back_index_all_\<beta> \<alpha>k back_index)))))"
      unfolding outp_eq maps_concat by (simp add: image_image)
    also have "\<dots> = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                          | Some sats \<Rightarrow> rneg_comp_res sats obs I pseq ?t))
            | None \<Rightarrow> {}))"
    proof (rule SUP_cong[OF refl])
      fix \<alpha>k assume "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
      show "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. oVal mm w) is)
                  (case sats_seqs \<alpha>k of None \<Rightarrow> []
                   | Some (inner, pseq) \<Rightarrow> zip (back_index_all_\<beta> \<alpha>k back_index)
                       (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                                        | Some sats \<Rightarrow> rneg_comp_res sats obs I pseq ?t))
                            (back_index_all_\<beta> \<alpha>k back_index))))
          = (\<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
               (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                    set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                              | Some sats \<Rightarrow> rneg_comp_res sats obs I pseq ?t))
                | None \<Rightarrow> {}))"
      proof (cases "sats_seqs \<alpha>k")
        case None thus ?thesis by simp
      next
        case (Some ip)
        obtain inner pseq where ip: "ip = (inner, pseq)" by fastforce
        have "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. oVal mm w) is)
                    (zip (back_index_all_\<beta> \<alpha>k back_index)
                      (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                                       | Some sats \<Rightarrow> rneg_comp_res sats obs I pseq ?t))
                           (back_index_all_\<beta> \<alpha>k back_index))))
            = (\<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (\<lambda>mm. oVal mm \<beta>k) `
                 set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                           | Some sats \<Rightarrow> rneg_comp_res sats obs I pseq ?t)))"
          by (rule set_maps_zip_map[where g = \<open>\<lambda>w mm. oVal mm w\<close>
                and h = \<open>\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                                    | Some sats \<Rightarrow> rneg_comp_res sats obs I pseq ?t)\<close>])
        thus ?thesis unfolding Some ip by simp
      qed
    qed
    finally show ?thesis .
  qed
  have lhsD: "(\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                          | Some sats \<Rightarrow> rneg_comp_res sats obs I pseq ?t))
            | None \<Rightarrow> {}))
      = (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. oVal mm w) ` (D w))"
  proof (rule set_eqI, rule iffI)
    fix x assume "x \<in> (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                          | Some sats \<Rightarrow> rneg_comp_res sats obs I pseq ?t))
            | None \<Rightarrow> {}))"
    then obtain \<alpha>k \<beta>k where ak: "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
      and bk: "\<beta>k \<in> set (back_index_all_\<beta> \<alpha>k back_index)"
      and xin: "x \<in> (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                          | Some sats \<Rightarrow> rneg_comp_res sats obs I pseq ?t))
            | None \<Rightarrow> {})" by blast
    then obtain inner pseq where sq: "sats_seqs \<alpha>k = Some (inner, pseq)"
      by (cases "sats_seqs \<alpha>k") auto
    show "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. oVal mm w) ` (D w))"
    proof (cases "inner \<beta>k")
      case None thus ?thesis using xin sq by simp
    next
      case (Some sats)
      have "\<beta>k \<in> fst ` ooov\<beta>" using SATS[rule_format, of \<alpha>k \<beta>k] sq Some
        by (auto split: option.splits)
      moreover have "x \<in> (\<lambda>mm. oVal mm \<beta>k) ` (D \<beta>k)" using xin sq Some perw[OF sq Some] by simp
      ultimately show ?thesis by auto
    qed
  next
    fix x assume "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. oVal mm w) ` (D w))"
    then obtain w m0 where w: "w \<in> fst ` ooov\<beta>" and m0D: "m0 \<in> D w" and xwm: "x = oVal m0 w"
      by blast
    have m0new: "\<exists>j. (w, m0, j) \<in> SEQ proj ?A' ooov\<beta> \<and> tp_qualifies I obs j m0"
      and m0notold: "\<not> (\<exists>j. (w, m0, j) \<in> SEQ proj ?A ooov\<beta> \<and> tp_qualifies I obs j m0)"
      using m0D unfolding D_def by auto
    have m0ge: "m \<le> m0"
    proof (rule ccontr)
      assume "\<not> m \<le> m0" hence m0lt: "m0 < m" by simp
      have m0set: "\<And>k. k \<le> m0 \<Longrightarrow> k \<in> set_of (dn (1 :: 2))"
      proof -
        fix k assume "k \<le> m0"
        hence "k < hull_of (dn (1 :: 2))" using m0lt mle by simp
        hence "covered (dn (1 :: 2)) k" by (rule covered_hull)
        thus "k \<in> set_of (dn (1 :: 2))" unfolding covered_def .
      qed
      have seq_dn: "\<And>j. (w, m0, j) \<in> SEQ proj ?A' ooov\<beta>
                        \<Longrightarrow> (w, m0, j) \<in> SEQ proj ?A ooov\<beta>"
      proof -
        fix j assume js: "(w, m0, j) \<in> SEQ proj ?A' ooov\<beta>"
        have jm: "j \<le> m0" and jb: "(w, j) \<in> ooov\<beta>" using js by (simp_all add: SEQ_def)
        have "\<forall>k \<in> {j + 1 ..< m0 + 1}. (proj w, k) \<in> ?A"
        proof
          fix k assume kin: "k \<in> {j + 1 ..< m0 + 1}"
          hence kmm: "k \<le> m0" by simp
          have "(proj w, k) \<in> ?A'" using js kin by (simp add: SEQ_def)
          hence nv: "(proj w, k) \<notin> ooov\<alpha>" by simp
          have "k \<in> set_of (dn (1 :: 2))" by (rule m0set[OF kmm])
          thus "(proj w, k) \<in> ?A" using nv by simp
        qed
        thus "(w, m0, j) \<in> SEQ proj ?A ooov\<beta>" using jm jb by (simp add: SEQ_def)
      qed
      have "\<exists>j. (w, m0, j) \<in> SEQ proj ?A ooov\<beta> \<and> tp_qualifies I obs j m0"
        using m0new seq_dn by blast
      thus False using m0notold by blast
    qed
    from m0new obtain j where jseq: "(w, m0, j) \<in> SEQ proj ?A' ooov\<beta>"
      and jqual: "tp_qualifies I obs j m0" by blast
    have jlive: "live_tp m I obs j" by (rule qual_anchor_live[OF Sobs exFr jqual m0ge])
    have "(w, j) \<in> ooov\<beta>" using jseq by (simp add: SEQ_def)
    hence "(w, j) \<in> ooov\<beta> \<and> live_tp m I obs j" using jlive by simp
    then obtain inner pseq sats where sq: "sats_seqs (proj w) = Some (inner, pseq)"
      and bs: "inner w = Some sats" using LIVEB by blast
    have wbk: "w \<in> set (back_index_all_\<beta> (proj w) back_index)"
    proof -
      have "set (back_index_all_\<beta> (proj w) back_index) = dom inner"
        using SATS[rule_format, of "proj w" w] sq by simp
      thus ?thesis using bs by (auto simp: dom_def)
    qed
    have akbi: "proj w \<in> set (back_index_all_\<alpha> back_index)"
    proof -
      have "proj w \<in> fst ` set back_index" using SATS[rule_format, of "proj w" w] sq by simp
      thus ?thesis by (simp add: set_back_index_all_\<alpha>)
    qed
    have xup: "x \<in> (\<lambda>mm. oVal mm w) ` set (snd (rneg_comp_res sats obs I pseq ?t))"
      using m0D perw[OF sq bs] xwm by simp
    have xcase: "x \<in> (case sats_seqs (proj w) of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm w) `
          set (snd (case inner w of None \<Rightarrow> (Sats [] [], [])
                    | Some sats \<Rightarrow> rneg_comp_res sats obs I pseq ?t)) | None \<Rightarrow> {})"
      using xup sq bs by simp
    show "x \<in> (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                          | Some sats \<Rightarrow> rneg_comp_res sats obs I pseq ?t))
            | None \<Rightarrow> {}))"
      using akbi wbk xcase by blast
  qed
  show ?thesis unfolding lhs_eq lhsD by (rule RHS_eq[symmetric])
qed

section \<open>The maximality lift: one lemma covers both branches\<close>

text \<open>\<^bold>\<open>Two prefix lemmas collapse into one, and both of their maximality premises
  vanish.\<close>  The prefix has \<open>negsats_maximal_neg_compute_results_gc\<close>  (prefix development)
  for the timestamp branch and \<open>negsats_maximal_neg_compute_results_adv_gc\<close> (:3617) for the
  claim branch, each ~100 lines, each carrying \<open>seqmax\<close>/\<open>pseqmax\<close> premises about the OLD
  state.  Here:

  \<^item> the two become ONE lemma, because \<open>rneg_comp_res_seqmax_claim\<close> is parametric in the
    widened set and the timestamp branch is its \<open>dn' := dn\<close> instance;
  \<^item> the \<open>seqmax\<close>/\<open>pseqmax\<close> premises are GONE, because the recomputation establishes
    maximality outright rather than preserving it -- \<open>rneg_comp_res_extend_seqmax\<close> needs only
    the invariant and the inclusion.

  What remains is the per-key \<open>pseq\<close> swap (the stored list is garbage-collected, the citation
  wants the full one) and \<^const>\<open>sats_maximal\<close> bookkeeping.\<close>

lemma sats_maximal_rneg_compute_results:
  assumes wf:  "rwf_negi_gc Temporal.Past m dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs
                  back_index sats_seqs"
      and sub: "set_of (dn (1 :: 2)) \<subseteq> set_of (dn' (1 :: 2))"
  shows "sats_maximal proj (absent (set_of (dn' (1 :: 2))) ooov\<alpha>)
           (fst (rneg_compute_results obs' I (dn' (1 :: 2)) back_index sats_seqs))"
proof -
  let ?A = "absent (set_of (dn (1 :: 2))) ooov\<alpha>"
  let ?t = "dn' (1 :: 2)"
  let ?ss' = "fst (rneg_compute_results obs' I ?t back_index sats_seqs)"
  from wf[unfolded rwf_negi_gc_def] have Sobs: "wf_obs_seq obs" by blast
  from wf[unfolded rwf_negi_gc_def] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_live m proj I obs ?A ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index
              \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}" by meson
  have key: "\<And>\<alpha>_key inner pseq \<beta>_key sats. ?ss' \<alpha>_key = Some (inner, pseq)
        \<Longrightarrow> inner \<beta>_key = Some sats
        \<Longrightarrow> active_seq_maximal proj (absent (set_of ?t) ooov\<alpha>) \<beta>_key sats
            \<and> parked_seq_maximal proj (absent (set_of ?t) ooov\<alpha>) \<beta>_key sats"
  proof -
    fix \<alpha>_key inner pseq \<beta>_key sats
    assume look': "?ss' \<alpha>_key = Some (inner, pseq)" and inn': "inner \<beta>_key = Some sats"
    have a_some: "sats_seqs \<alpha>_key \<noteq> None"
    proof
      assume "sats_seqs \<alpha>_key = None"
      hence "\<alpha>_key \<notin> fst ` set back_index" using PKin[rule_format, of \<alpha>_key \<beta>_key] by simp
      hence "?ss' \<alpha>_key = None" by (simp add: rneg_compute_results_dom)
      thus False using look' by simp
    qed
    then obtain old_inner opseq where sq: "sats_seqs \<alpha>_key = Some (old_inner, opseq)" by auto
    have vkey: "distinct opseq \<and> (case old_inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_live m proj I obs ?A ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom old_inner
        \<and> (set opseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})"
      using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by simp
    have m\<alpha>: "\<alpha>_key \<in> fst ` set back_index" using vkey by simp
    define inn where "inn = map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
            (map (\<lambda>\<beta>. fst (case old_inner \<beta> of None \<Rightarrow> (Sats [] [], [])
                            | Some sats \<Rightarrow> rneg_comp_res sats obs' I opseq ?t))
                 (back_index_all_\<beta> \<alpha>_key back_index)))"
    have look: "?ss' \<alpha>_key = Some (inn, opseq)"
      unfolding inn_def
      by (rule rneg_compute_results_lookup[where sats_seqs = sats_seqs and \<alpha>_key = \<alpha>_key
                 and obs' = obs' and I = I and t = ?t, OF sq m\<alpha>])
    have inneq: "inner = inn" using look look' by simp
    have b_in: "\<beta>_key \<in> set (back_index_all_\<beta> \<alpha>_key back_index)"
    proof -
      have "inn \<beta>_key = Some sats" using inn' inneq by simp
      thus ?thesis unfolding inn_def by (metis map_of_SomeD set_zip_leftD)
    qed
    have inn_b: "inn \<beta>_key = Some (fst (case old_inner \<beta>_key of None \<Rightarrow> (Sats [] [], [])
                    | Some sats \<Rightarrow> rneg_comp_res sats obs' I opseq ?t))"
      unfolding inn_def using b_in by (simp add: map_of_zip_map)
    have sats_eq: "sats = fst (case old_inner \<beta>_key of None \<Rightarrow> (Sats [] [], [])
                    | Some sats \<Rightarrow> rneg_comp_res sats obs' I opseq ?t)"
      using inn' inneq inn_b by simp
    show "active_seq_maximal proj (absent (set_of ?t) ooov\<alpha>) \<beta>_key sats
        \<and> parked_seq_maximal proj (absent (set_of ?t) ooov\<alpha>) \<beta>_key sats"
    proof (cases "old_inner \<beta>_key")
      case None
      thus ?thesis using sats_eq by (simp add: active_seq_maximal_def parked_seq_maximal_def)
    next
      case (Some os)
      have p\<beta>: "\<alpha>_key = proj \<beta>_key" using vkey Some by (auto split: option.splits)
      have wfos: "wf_Sats_live m proj I obs ?A ooov\<beta> \<beta>_key os"
        using vkey Some by (auto split: option.splits)
      have aal: "\<forall>s\<in>set (active os). live_tp m I obs (highest_tp s)"
        using wfos by (simp add: wf_Sats_live_def)
      have pal: "\<forall>s\<in>set (parked os). live_tp m I obs (beta_tp s)"
        using wfos by (simp add: wf_Sats_live_def)
      have ivlive: "set opseq = {k. (proj \<beta>_key, k) \<in> ooov\<alpha> \<and> live_tp m I obs k}"
        using vkey p\<beta> by auto
      define pseq_full where "pseq_full = sorted_list_of_set {k. (proj \<beta>_key, k) \<in> ooov\<alpha>}"
      have fin: "finite {k. (proj \<beta>_key, k) \<in> ooov\<alpha>}"
      proof (rule finite_subset[of _ "set opseq \<union> {0..<m}"])
        show "{k. (proj \<beta>_key, k) \<in> ooov\<alpha>} \<subseteq> set opseq \<union> {0..<m}"
          using ivlive by (simp add: live_tp_def) fastforce
      qed simp
      have setf: "set pseq_full = {k. (proj \<beta>_key, k) \<in> ooov\<alpha>}"
        unfolding pseq_full_def using fin by simp
      have eq: "rneg_comp_res os obs' I opseq ?t = rneg_comp_res os obs' I pseq_full ?t"
      proof (rule rneg_comp_res_gaps_cong)
        show "\<forall>s\<in>set (active os). {g \<in> set (anti_gaps opseq ?t). highest_tp s < g}
                                = {g \<in> set (anti_gaps pseq_full ?t). highest_tp s < g}"
        proof
          fix s assume s: "s \<in> set (active os)"
          have lv: "live_tp m I obs (highest_tp s)" using aal s by blast
          show "{g \<in> set (anti_gaps opseq ?t). highest_tp s < g}
              = {g \<in> set (anti_gaps pseq_full ?t). highest_tp s < g}"
            by (rule anti_gaps_live_full_above_eq
                       [where a = "proj \<beta>_key" and A = ooov\<alpha> and m = m and I = I,
                        OF Sobs lv ivlive setf])
        qed
        show "\<forall>sv\<in>set (parked os). {g \<in> set (anti_gaps opseq ?t). beta_tp sv < g}
                                 = {g \<in> set (anti_gaps pseq_full ?t). beta_tp sv < g}"
        proof
          fix sv assume s: "sv \<in> set (parked os)"
          have lv: "live_tp m I obs (beta_tp sv)" using pal s by blast
          show "{g \<in> set (anti_gaps opseq ?t). beta_tp sv < g}
              = {g \<in> set (anti_gaps pseq_full ?t). beta_tp sv < g}"
            by (rule anti_gaps_live_full_above_eq
                       [where a = "proj \<beta>_key" and A = ooov\<alpha> and m = m and I = I,
                        OF Sobs lv ivlive setf])
        qed
      qed
      have se: "sats = fst (rneg_comp_res os obs' I pseq_full ?t)"
        using sats_eq Some eq by simp
      show ?thesis unfolding se
        by (rule rneg_comp_res_seqmax_claim[OF wfos setf sub])
    qed
  qed
  show ?thesis using key by (auto simp: sats_maximal_def)
qed

text \<open>The timestamp branch is the \<open>dn' := dn\<close> instance: the completed set stands still, so the
  inclusion is reflexivity.\<close>

lemma sats_maximal_rneg_compute_results_same:
  assumes wf: "rwf_negi_gc Temporal.Past m dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs
                 back_index sats_seqs"
  shows "sats_maximal proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>)
           (fst (rneg_compute_results obs' I (dn (1 :: 2)) back_index sats_seqs))"
  by (rule sats_maximal_rneg_compute_results[where dn' = dn, OF wf subset_refl])

section \<open>The Val branch: an alpha verdict changes nothing, and the beta maximality bridge\<close>

text \<open>\<^bold>\<open>An alpha verdict at an UNDECIDED point leaves the verdict set alone.\<close>  The prefix
  has two lemmas here: \<open>NEGSINCE_insert_\<alpha>_subset\<close> (containment, unconditional) and
  \<open>NEGSINCE_insert_\<alpha>_frontier\<close> (equality, but only for a point at or above the watermark).
  The range needs only the equality, and its side condition is the WEAKER one -- the arriving point
  must merely be undecided, not above a floor -- which is exactly what
  \<^const>\<open>valid_inputs\<close> already guarantees.  This is \<open>absent_stable_fresh\<close> pushed
  through the structural reduction, so it costs three lines.\<close>

lemma RNEGSINCE_alpha_fresh_eq:
  assumes nc: "i \<notin> D"
  shows "RNEGSINCE I obs attrs D (insert (a, i) A) B = RNEGSINCE I obs attrs D A B"
proof -
  have "absent D (insert (a, i) A) = absent D A"
  proof (rule absent_stable_fresh[symmetric])
    show "A \<subseteq> insert (a, i) A" by blast
    show "\<And>b k. (b, k) \<in> insert (a, i) A - A \<Longrightarrow> k \<notin> D" using nc by blast
  qed
  thus ?thesis unfolding RNEGSINCE_eq_SINCE by simp
qed

lemma RNEGSINCE_alpha_fresh_delta:
  assumes nc: "i \<notin> D"
  shows "RNEGSINCE I obs attrs D (insert (a, i) A) B - RNEGSINCE I obs attrs D A B = {}"
  unfolding RNEGSINCE_alpha_fresh_eq[OF nc] by simp

text \<open>The beta-arrival maximality bridge, per key.  \<open>insert_neg_beta_in_sats_seqmax_gc\<close>
   (prefix development) has the SAME absence set on both sides, so it is a citation at the widened
  channel -- the same route, and the same live-restricted break list, as
  \<open>rinsert_neg_beta_in_sats_out_gc\<close>.\<close>

lemma rinsert_neg_beta_in_sats_seqmax_gc:
  assumes invlive: "set pseq = {j. (proj v, j) \<in> ooov\<alpha> \<and> live_tp m I obs j}"
      and amax:    "\<forall>s\<in>set (active sats). (proj v, seq s + 1) \<notin> absent (set_of ta) ooov\<alpha>"
      and pmax:    "\<forall>s\<in>set (parked sats). beta_tp s \<le> sequence s
                      \<and> (proj v, sequence s + 1) \<notin> absent (set_of ta) ooov\<alpha>"
      and wfobs:   "wf_obs_seq obs"
      and livei:   "live_tp m I obs i"
  shows "(\<forall>s\<in>set (active (fst (insert_neg_beta_in_sats sats Temporal.Past i I obs
             (rget_anti_sequence pseq ta i)))). (proj v, seq s + 1) \<notin> absent (set_of ta) ooov\<alpha>)
       \<and> (\<forall>s\<in>set (parked (fst (insert_neg_beta_in_sats sats Temporal.Past i I obs
             (rget_anti_sequence pseq ta i)))). beta_tp s \<le> sequence s
                \<and> (proj v, sequence s + 1) \<notin> absent (set_of ta) ooov\<alpha>)"
proof -
  define B where "B = synth ta ooov\<alpha>"
  have abs: "absent (set_of ta) ooov\<alpha> = absent_below (Suc (tps_top ta)) B"
    unfolding B_def by (rule absent_eq_absent_below_synth)
  define pl where "pl = filter (\<lambda>k. live_tp m I obs k) (remdups (anti_gaps pseq ta))"
  have setpl: "set pl = {j. (proj v, j) \<in> B \<and> live_tp m I obs j}"
  proof -
    have "set pl = {k \<in> set (anti_gaps pseq ta). live_tp m I obs k}" unfolding pl_def by simp
    also have "\<dots> = {j. (proj v, j) \<in> B \<and> live_tp m I obs j}"
      unfolding set_anti_gaps_holes invlive B_def by auto
    finally show ?thesis .
  qed
  have above: "{g \<in> set pl. i < g} = {g \<in> set (anti_gaps pseq ta). i < g}"
    unfolding pl_def by (rule pl_above_eq[OF wfobs livei])
  have send: "rget_anti_sequence pseq ta i
            = get_anti_sequence Temporal.Past pl i (Suc (tps_top ta) - 1)"
    unfolding rget_anti_sequence_prefix_form
    by (rule get_anti_sequence_Past_set_above_cong[OF above[symmetric]])
  show ?thesis
    unfolding abs send
    by (rule insert_neg_beta_in_sats_seqmax_gc
               [where proj = proj and v = v and ooov\<alpha> = B and wm_\<alpha> = "Suc (tps_top ta)"
                  and m = m and I = I and obs = obs and sats = sats and i = i and pseq = pl,
                OF setpl amax[unfolded abs] pmax[unfolded abs] wfobs livei])
qed

text \<open>The mapping wrapper.  Pure bookkeeping over the per-key bridge; the absence set never moves,
  so there is no redirect to spend.  \<open>where\<close> is supplied up front on the two citations, per the
  standing rule -- the premise carries \<open>proj v\<close> under a set comprehension, which is exactly the
  shape that has produced four higher-order \<open>OF\<close> failures.\<close>

lemma insert_neg_beta_seqmax_gc:
  assumes wf:  "rwf_negi_gc Temporal.Past m dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs
                  back_index sats_seqs"
      and sm:  "sats_maximal proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) sats_seqs"
      and nc:  "\<not> covered (dn (2 :: 2)) i"
      and mle: "m \<le> hull_of (dn (2 :: 2))"
  shows "sats_maximal proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>)
           (fst (insert_neg_beta (proj v) v i I obs (dn (1 :: 2)) sats_seqs))"
proof -
  let ?A = "absent (set_of (dn (1 :: 2))) ooov\<alpha>"
  let ?t = "dn (1 :: 2)"
  have hi: "hull_of (dn (2 :: 2)) \<le> i" by (rule not_covered_ge_hull[OF nc])
  have livei: "live_tp m I obs i" using mle hi by (simp add: live_tp_def)
  from wf[unfolded rwf_negi_gc_def] have Sobs: "wf_obs_seq obs" by blast
  from wf[unfolded rwf_negi_gc_def] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_live m proj I obs ?A ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index
              \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}" by meson
  show ?thesis
  proof (cases "sats_seqs (proj v)")
    case None
    obtain s' outp where ibs: "insert_neg_beta_in_sats (Sats [] []) Temporal.Past i I obs
        (rget_anti_sequence [] ?t i) = (s', outp)" by fastforce
    have res: "fst (insert_neg_beta (proj v) v i I obs ?t sats_seqs)
             = sats_seqs(proj v \<mapsto> (Map.empty(v \<mapsto> s'), []))"
      using None ibs by (simp add: insert_neg_beta_def Let_def case_prod_beta)
    have pinv: "set ([] :: nat list) = {j. (proj v, j) \<in> ooov\<alpha> \<and> live_tp m I obs j}"
      using None PKin[rule_format, of "proj v" v] by simp
    have base: "(\<forall>s\<in>set (active (fst (insert_neg_beta_in_sats (Sats [] []) Temporal.Past i I obs
                    (rget_anti_sequence [] ?t i)))). (proj v, seq s + 1) \<notin> ?A)
              \<and> (\<forall>s\<in>set (parked (fst (insert_neg_beta_in_sats (Sats [] []) Temporal.Past i I obs
                    (rget_anti_sequence [] ?t i)))). beta_tp s \<le> sequence s
                       \<and> (proj v, sequence s + 1) \<notin> ?A)"
      by (rule rinsert_neg_beta_in_sats_seqmax_gc
                 [where proj = proj and v = v and ooov\<alpha> = ooov\<alpha> and m = m and I = I
                    and obs = obs and ta = ?t and sats = "Sats [] []" and i = i and pseq = "[]",
                  OF pinv _ _ Sobs livei]; simp)
    hence s'max: "(\<forall>s\<in>set (active s'). (proj v, seq s + 1) \<notin> ?A)
                \<and> (\<forall>s\<in>set (parked s'). beta_tp s \<le> sequence s
                     \<and> (proj v, sequence s + 1) \<notin> ?A)" using ibs by simp
    show ?thesis unfolding res sats_maximal_def
    proof (intro allI impI)
      fix \<alpha>k inn pq \<beta>k sts
      assume a: "(sats_seqs(proj v \<mapsto> (Map.empty(v \<mapsto> s'), []))) \<alpha>k = Some (inn, pq)"
        and b: "inn \<beta>k = Some sts"
      show "active_seq_maximal proj ?A \<beta>k sts \<and> parked_seq_maximal proj ?A \<beta>k sts"
      proof (cases "\<alpha>k = proj v")
        case True
        hence "inn = Map.empty(v \<mapsto> s')" using a by simp
        hence "\<beta>k = v \<and> sts = s'" using b by (auto split: if_splits)
        thus ?thesis using s'max by (auto simp: active_seq_maximal_def parked_seq_maximal_def)
      next
        case False
        hence "sats_seqs \<alpha>k = Some (inn, pq)" using a by simp
        thus ?thesis using sm b by (auto simp: sats_maximal_def)
      qed
    qed
  next
    case (Some ip)
    obtain inner0 pseq0 where ip: "ip = (inner0, pseq0)" by (cases ip)
    have spv: "sats_seqs (proj v) = Some (inner0, pseq0)" using Some ip by simp
    define s0 where "s0 = (case inner0 v of None \<Rightarrow> Sats [] [] | Some s \<Rightarrow> s)"
    obtain s' outp where ibs: "insert_neg_beta_in_sats s0 Temporal.Past i I obs
        (rget_anti_sequence pseq0 ?t i) = (s', outp)" by fastforce
    have res: "fst (insert_neg_beta (proj v) v i I obs ?t sats_seqs)
             = sats_seqs(proj v \<mapsto> (inner0(v \<mapsto> s'), pseq0))"
      using spv ibs by (simp add: insert_neg_beta_def Let_def case_prod_beta s0_def)
    have invlive: "set pseq0 = {j. (proj v, j) \<in> ooov\<alpha> \<and> live_tp m I obs j}"
      using PKin[rule_format, of "proj v" v] spv by simp
    have inmax: "active_seq_maximal proj ?A v s0 \<and> parked_seq_maximal proj ?A v s0"
    proof (cases "inner0 v")
      case None thus ?thesis by (simp add: s0_def active_seq_maximal_def parked_seq_maximal_def)
    next
      case (Some s) thus ?thesis using sm spv by (auto simp: s0_def sats_maximal_def)
    qed
    have amax: "\<forall>s\<in>set (active s0). (proj v, seq s + 1) \<notin> ?A"
      using inmax by (simp add: active_seq_maximal_def)
    have pmax: "\<forall>s\<in>set (parked s0). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ?A"
      using inmax by (simp add: parked_seq_maximal_def)
    have base: "(\<forall>s\<in>set (active (fst (insert_neg_beta_in_sats s0 Temporal.Past i I obs
                    (rget_anti_sequence pseq0 ?t i)))). (proj v, seq s + 1) \<notin> ?A)
              \<and> (\<forall>s\<in>set (parked (fst (insert_neg_beta_in_sats s0 Temporal.Past i I obs
                    (rget_anti_sequence pseq0 ?t i)))). beta_tp s \<le> sequence s
                       \<and> (proj v, sequence s + 1) \<notin> ?A)"
      by (rule rinsert_neg_beta_in_sats_seqmax_gc
                 [where proj = proj and v = v and ooov\<alpha> = ooov\<alpha> and m = m and I = I
                    and obs = obs and ta = ?t and sats = s0 and i = i and pseq = pseq0,
                  OF invlive amax pmax Sobs livei])
    hence s'max: "(\<forall>s\<in>set (active s'). (proj v, seq s + 1) \<notin> ?A)
                \<and> (\<forall>s\<in>set (parked s'). beta_tp s \<le> sequence s
                     \<and> (proj v, sequence s + 1) \<notin> ?A)" using ibs by simp
    show ?thesis unfolding res sats_maximal_def
    proof (intro allI impI)
      fix \<alpha>k inn pq \<beta>k sts
      assume a: "(sats_seqs(proj v \<mapsto> (inner0(v \<mapsto> s'), pseq0))) \<alpha>k = Some (inn, pq)"
        and b: "inn \<beta>k = Some sts"
      show "active_seq_maximal proj ?A \<beta>k sts \<and> parked_seq_maximal proj ?A \<beta>k sts"
      proof (cases "\<alpha>k = proj v")
        case True
        hence ieq: "inn = inner0(v \<mapsto> s')" using a by simp
        show ?thesis
        proof (cases "\<beta>k = v")
          case True
          thus ?thesis using ieq b s'max
            by (auto simp: active_seq_maximal_def parked_seq_maximal_def)
        next
          case False
          hence "inner0 \<beta>k = Some sts" using ieq b by simp
          thus ?thesis using sm spv by (auto simp: sats_maximal_def)
        qed
      next
        case False
        hence "sats_seqs \<alpha>k = Some (inn, pq)" using a by simp
        thus ?thesis using sm b by (auto simp: sats_maximal_def)
      qed
    qed
  qed
qed


section \<open>The Val step lemma\<close>

text \<open>The port of \<open>neg_since_op_step_Val_max_gc\<close>  (prefix development).  The alpha branch
  emits nothing and its verdict delta is EMPTY -- \<open>RNEGSINCE_alpha_fresh_delta\<close>, from the wire's
  own freshness guarantee.  The beta branch emits, and its three obligations are the three lemmas
  above it.  \<open>insert_neg_alpha_seqmax\<close> is cited unchanged: its absence set is a wholly free
  variable, so it instantiates at \<^const>\<open>absent\<close> with no bridge at all.\<close>

lemma neg_since_op_step_Val_max:
  assumes wf:   "rwf_negi_gc Temporal.Past m dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs
                   back_index sats_seqs"
      and sm:   "sats_maximal proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) sats_seqs"
      and nc:   "\<not> covered (dn k) i"
      and mlea: "m \<le> hull_of (dn (1 :: 2))"
      and mleb: "m \<le> hull_of (dn (2 :: 2))"
      and exFr: "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
      and st:   "step (neg_since_op dn proj I obs attrs back_index sats_seqs) (Val k i v) = (out, M)"
  shows "\<exists>bi' ss'. M = neg_since_op dn proj I obs attrs bi' ss' \<and>
     rwf_negi_gc Temporal.Past m dn (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
       (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> proj I obs attrs bi' ss' \<and>
     sats_maximal proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) ss' \<and>
     set out = (\<lambda>(w, j). oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) `
       (if k = 1
        then RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) (insert (v, i) ooov\<alpha>) ooov\<beta>
             - RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>
        else RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> (insert (v, i) ooov\<beta>)
             - RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)"
proof (cases "k = 1")
  case True
  have nc1: "\<not> covered (dn (1 :: 2)) i" using nc True by simp
  have Meq: "M = neg_since_op dn proj I obs attrs (back_index_add_\<alpha> v back_index)
                   (insert_neg_alpha v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)"
    and outeq: "out = []" using st True by (simp_all add: neg_since_op_Val_\<alpha> Let_def)
  have wf': "rwf_negi_gc Temporal.Past m dn (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> proj I obs attrs
               (back_index_add_\<alpha> v back_index)
               (insert_neg_alpha v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)"
    by (rule rwf_negi_gc_rinsert_neg_alpha[OF wf nc1 mlea])
  have max': "sats_maximal proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>)
                (insert_neg_alpha v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)"
    by (rule insert_neg_alpha_seqmax[OF sm])
  have inotin: "i \<notin> set_of (dn (1 :: 2))" using nc1 unfolding covered_def by simp
  have del: "RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) (insert (v, i) ooov\<alpha>) ooov\<beta>
           - RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta> = {}"
    by (rule RNEGSINCE_alpha_fresh_delta[OF inotin])
  show ?thesis using Meq wf' max' outeq del True
    by (auto intro!: exI[where x = "back_index_add_\<alpha> v back_index"]
                     exI[where x = "insert_neg_alpha v i obs I (back_index_add_\<alpha> v back_index) sats_seqs"])
next
  case False
  have nc2: "\<not> covered (dn (2 :: 2)) i" using nc False by (auto dest!: not1_2_eq_2)
  obtain ss' outp where ib: "insert_neg_beta (proj v) v i I obs (dn (1 :: 2)) sats_seqs = (ss', outp)"
    by (cases "insert_neg_beta (proj v) v i I obs (dn (1 :: 2)) sats_seqs") auto
  have Meq: "M = neg_since_op dn proj I obs attrs (back_index_add_\<beta> (proj v) v back_index) ss'"
    and outeq: "out = map (\<lambda>j. oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) outp"
    using st False ib by (simp_all add: neg_since_op_Val_\<beta> Let_def case_prod_beta)
  have e: "ss' = fst (insert_neg_beta (proj v) v i I obs (dn (1 :: 2)) sats_seqs)" using ib by simp
  have op: "outp = snd (insert_neg_beta (proj v) v i I obs (dn (1 :: 2)) sats_seqs)" using ib by simp
  have wf': "rwf_negi_gc Temporal.Past m dn ooov\<alpha> (insert (v, i) ooov\<beta>) \<alpha> \<beta> proj I obs attrs
               (back_index_add_\<beta> (proj v) v back_index) ss'"
    unfolding e by (rule rwf_negi_gc_rinsert_neg_beta[OF wf nc2 mleb])
  have max': "sats_maximal proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) ss'"
    unfolding e by (rule insert_neg_beta_seqmax_gc[OF wf sm nc2 mleb])
  have outeq': "set out = (\<lambda>(w, j). oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) `
        (RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> (insert (v, i) ooov\<beta>)
         - RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)"
    unfolding outeq op by (rule insert_neg_beta_out_gc[OF wf nc2 mleb exFr])
  show ?thesis using Meq wf' max' outeq' False
    by (auto intro!: exI[where x = "back_index_add_\<beta> (proj v) v back_index"] exI[where x = ss']
             simp: case_prod_beta cong: image_cong)
qed

section \<open>The triage rule, and the traced state of the claim branch\<close>

text \<open>\<^bold>\<open>Class (0), and it comes BEFORE the absence-set analysis: ask who cites the
  lemma.\<close>  Every class below asks the same question -- how does the absence set appear in this
  lemma -- and that question is worth asking only once it is settled that the lemma is REACHED.  The
  cheapest outcome is that it is not.  \<open>neg_reanti_idem_live_opseq_fut\<close>
   (prefix development) is the worked example: it looks like a class-(2) obligation, its absence
  set is the watermark-gated \<open>absent_below wm_\<alpha> ooov\<alpha>\<close> in three separate premises, and
  budgeting for it would have been the natural thing to do.  It has exactly three citation sites, all
  inside \<open>wf_negi_gc_neg_compute_results_fut\<close>, \<open>negsats_maximal_neg_compute_results_gc_fut\<close>
  and \<open>neg_compute_results_out_gc_fut\<close> -- three lemmas this port cites WHOLESALE.  Its Past
  twin \<open>neg_reanti_idem_live\<close>  (prefix development) stands in the same relation to the
  three Past lemmas cited here, and was never touched in the entire \<^const>\<open>NegSince\<close> port.

  So the rule is: trace the citation graph before analysing the statement.  A lemma reached only from
  inside a lemma you cite costs nothing, in either mode, and no amount of absence-set analysis will
  tell you that -- only \<open>who cites this\<close> will.\<close>

text \<open>\<^bold>\<open>The triage rule of this port, in three classes, cheapest first.\<close>  Ask of each prefix
  lemma what its absence set does.

  \<^enum> \<^bold>\<open>POLYMORPHIC\<close> -- the absence set is a wholly free variable of the lemma, appearing
    nowhere but as an opaque argument.  Then it instantiates at \<^const>\<open>absent\<close> directly:
    no bridge, no port, ZERO work.  Examples: \<open>insert_neg_alpha_seqmax\<close>
     (prefix development), \<open>clean_up_temporal_preserves_sats_maximal\<close> (:5306),
    \<open>clean_up_sats_preserves_wf_Sats_live\<close>  (prefix development), and the whole
    \<open>wf_Sats\<close>/\<open>update_sats_time\<close>/\<open>qual_band\<close> layer.  \<^bold>\<open>Check for this
    class FIRST\<close>; it is easy to mistake a polymorphic lemma for a fixed-set one and pay for a
    bridge that was not needed.
  \<^enum> \<^bold>\<open>FIXED\<close> -- the absence set is the same on both sides of the lemma's difference, but
    the lemma is stated at \<open>absent_below wm\<^sub>\<alpha> ooov\<alpha>\<close> specifically.  Then
    \<open>RNEGSINCE_eq_NEGSINCE_rsynth\<close> and \<open>absent_eq_absent_below_synth\<close> instantiate it at
    the widened channel, at the cost of a ~45-line per-key bridge (the break list has to be swapped
    for the live part of the widened one).  Examples: \<open>insert_neg_beta_in_sats_out_gc\<close>,
    \<open>insert_neg_beta_in_sats_seqmax_gc\<close>, \<open>neg_comp_res_live_eq_update\<close>,
    \<open>update_time_out_gc\<close>.
  \<^enum> \<^bold>\<open>MOVING\<close> -- an alpha claim widens the set, so the two absent sets differ.  The bridge
    is useless and provably so (\<open>synth_hole_filled_not_subset\<close>,
    \<open>synth_gap_opened_not_superset\<close>); prove it with \<^const>\<open>absent\<close> and
    \<open>absent_mono_D\<close>.  Examples: the whole \<open>_extend\<close> chain,
    \<open>update_sats_time_snd_lb_extend\<close>, \<open>update_time_out_adv_gc\<close>,
    \<open>neg_compute_results_out_adv_gc\<close>.

  \<^bold>\<open>A fourth class exists and is the expensive surprise:\<close> a lemma whose absence set is
  fixed but which is stated over the PREFIX INVARIANT \<open>wf_negi_gc\<close> rather than over
  \<open>wf_Sats_live\<close>.  The bridge cannot reach it, because \<open>rwf_negi_gc_prefix_eq\<close> holds only
  at a completed set that IS a prefix, and the invariant pins \<open>set pseq\<close> to the REAL alpha
  verdicts while the widened channel has more.  Such a lemma is a transcription even though nothing in
  it consumes the absence set -- pure carrying, but line for line.

  \<^bold>\<open>The claim branch, traced.\<close>  \<open>neg_since_op_step_Adv_max_gc\<close>
   (prefix development) consumes five things.  Four are in place:
  \<open>rneg_compute_results_out_adv_gc\<close>, \<open>rwf_negi_gc_rneg_compute_results_adv\<close>,
  \<open>sats_maximal_rneg_compute_results\<close>, and -- class (1), free --
  \<open>clean_up_temporal_preserves_sats_maximal\<close>, whose \<open>ooov\<alpha>\<close> is a free variable and so
  applies at \<^const>\<open>absent\<close> unchanged.

  The fifth is \<open>clean_up_temporal_preserves_wf_negi_gc\<close>  (prefix development), ~250
  lines) and it is the fourth class above: its absence set never moves and is never consumed, but it
  is stated over \<open>wf_negi_gc\<close>, so it needs a range twin
  \<open>clean_up_temporal_preserves_rwf_negi_gc\<close> written out in full.  That is the one
  outstanding prerequisite of the claim branch, and it has NO further dependencies of its own that are
  not already class (1) (\<open>clean_up_temporal_back_index_dom\<close>,
  \<open>clean_up_sats_preserves_wf_Sats_live\<close>, \<open>clean_up_inner_mapping_preserves_live\<close>,
  \<open>map_fstfst_clean_eq_filter\<close> are all polymorphic or absence-set-free).  So the claim branch
  is: one 250-line pure transcription, then \<open>neg_since_op_step_Cmp_max\<close> -- whose conclusion
  is strictly SIMPLER than its ancestor's, since the range operator emits no
  \<^const>\<open>oCmp\<close> and so carries neither the deleted prefix track's \<open>Adv\<close> token nor the floor-moved
  guard.\<close>

section \<open>GC preservation: the class-(4) transcription\<close>

text \<open>\<^bold>\<open>The class-(4) case, worked.\<close>  \<open>clean_up_temporal_preserves_wf_negi_gc\<close>
   (prefix development), ~229 lines) has a FIXED absence set that is never consumed -- every
  \<open>clean_up_*\<close> lemma it calls is class (1), polymorphic in the absence set -- and yet it cannot be
  cited, because it is stated over the INVARIANT.  \<open>rwf_negi_gc_prefix_eq\<close> holds only at a
  completed set that is a prefix, so nothing stated over \<open>wf_negi_gc\<close> is reachable at a gapped
  set whatever its absence set does.  This is the other half of why Stage 1 had to re-parameterise the
  invariant rather than instantiate it: the hull-floor route was incomplete, AND the invariant is
  unbridgeable at a gap.

  So this is a pure transcription with ZERO redirects: the absence set is renamed, the two \<open>f\<close>
  conjuncts are dropped, and nothing else changes.

  \<^bold>\<open>Fifth \<open>smt\<close> site, and it is a different shape from the other four.\<close>  The prefix
  discharges the None/None emptiness step (:505) with
  \<open>simp (smt (verit, best) empty_Collect_eq option.simps(4))\<close> -- option-case elimination out of
  the unfolded invariant, not a \<open>concat (map ...)\<close> skeleton.  It yields to the routine remedy
  instead: extract the sats clause as a named fact FIRST and split on the option, which is what every
  other port in this development already does.\<close>

lemma clean_up_temporal_preserves_rwf_negi_gc:
  assumes wf: "rwf_negi_gc Temporal.Past m dn ooov_\<alpha> ooov_\<beta> \<alpha> \<beta> proj I obs attrs
                 back_index sats_seqs"
      and cu: "(back_index', sats_seqs') = clean_up_temporal Temporal.Past m' I obs back_index sats_seqs"
      and le: "m \<le> m'"
  shows "rwf_negi_gc Temporal.Past m' dn ooov_\<alpha> ooov_\<beta> \<alpha> \<beta> proj I obs attrs
           back_index' sats_seqs'"
proof -
  let ?A = "absent (set_of (dn (1 :: 2))) ooov_\<alpha>"
  note wfd = wf[unfolded rwf_negi_gc_def]
  have wfobs: "wf_obs_seq obs" using wfd by blast
  have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_live m proj I obs ?A ooov_\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index
              \<and> {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m I obs i} = {}"
    using wfd by meson
  have cu': "clean_up_temporal Temporal.Past m' I obs back_index sats_seqs = (back_index', sats_seqs')"
    using cu by simp
  have bdom: "fst ` set back_index' = dom sats_seqs'" by (rule clean_up_temporal_back_index_dom[OF cu'])
  have dba: "distinct (back_index_all_\<alpha> back_index')"
  proof -
    let ?per\<alpha> = "\<lambda>\<alpha>. case sats_seqs \<alpha> of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow>
        (let psC = clean_up_pseq m' I obs ps;
             (bsC, inC) = clean_up_inner_mapping Temporal.Past m' I obs (back_index_all_\<beta> \<alpha> back_index) inn
         in if bsC = [] \<and> psC = [] then None else Some ((\<alpha>, bsC), (inC, psC)))"
    have bi: "back_index' = map fst (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index))))"
      using cu' by (simp add: clean_up_temporal_def Let_def)
    have cond: "\<And>\<alpha>. \<alpha> \<in> set (back_index_all_\<alpha> back_index) \<Longrightarrow> ?per\<alpha> \<alpha> \<noteq> None
                     \<Longrightarrow> fst (fst (the (?per\<alpha> \<alpha>))) = \<alpha>"
      by (auto split: option.splits prod.splits if_splits simp: Let_def)
    have "back_index_all_\<alpha> back_index'
        = map (\<lambda>e. fst (fst e)) (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index))))"
      unfolding bi by (simp add: back_index_all_\<alpha>_def o_def case_prod_beta)
    also have "\<dots> = filter (\<lambda>\<alpha>. ?per\<alpha> \<alpha> \<noteq> None) (back_index_all_\<alpha> back_index)"
      by (rule map_fstfst_clean_eq_filter[OF cond])
    finally have eq: "back_index_all_\<alpha> back_index'
        = filter (\<lambda>\<alpha>. ?per\<alpha> \<alpha> \<noteq> None) (back_index_all_\<alpha> back_index)" .
    have "distinct (back_index_all_\<alpha> back_index)" using wfd by blast
    thus ?thesis unfolding eq by simp
  qed
  show ?thesis unfolding rwf_negi_gc_def
  proof (intro conjI)
    show "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" using wfd by blast
    show "wf_obs_seq obs" by (rule wfobs)
    show "attrs (1 :: 2) = fv_tra \<alpha>" using wfd by blast
    show "attrs (2 :: 2) = fv_tra \<beta>" using wfd by blast
    show "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" using wfd by blast
    show "length (attrs 1) \<le> length (attrs 2)" using wfd by blast
    show "distinct (attrs 1)" using wfd by blast
    show "distinct (attrs 2)" using wfd by blast
    show "\<forall>(a, bs)\<in>set back_index'. \<forall>b\<in>set bs. a = proj b"
    proof safe
      fix a bs b assume abm: "(a, bs) \<in> set back_index'" and bm: "b \<in> set bs"
      from clean_up_temporal_back_index_lookup[OF cu' abm] obtain inner pseq inner' where
        ci: "(bs, inner') = clean_up_inner_mapping Temporal.Past m' I obs (back_index_all_\<beta> a back_index) inner"
        by blast
      from clean_up_inner_mapping_betas_subset[OF ci[symmetric]] bm
      have "b \<in> set (back_index_all_\<beta> a back_index)" by auto
      from back_index_all_\<beta>_mem[OF this] obtain vals where abi: "(a, vals) \<in> set back_index"
        and bvals: "b \<in> set vals" by blast
      have "\<forall>(x, vs)\<in>set back_index. \<forall>v\<in>set vs. x = proj v" using wfd by blast
      with abi bvals show "a = proj b" by fastforce
    qed
    show "distinct (back_index_all_\<alpha> back_index')" by (rule dba)
    show "\<forall>\<alpha>_key \<beta>_key. case sats_seqs' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
              (if Temporal.Past = Temporal.Past
               then wf_Sats_live m' proj I obs ?A ooov_\<beta> \<beta>_key sats
               else wf_Sats_fut_live m' proj I obs ?A ooov_\<beta> \<beta>_key sats)
          | None \<Rightarrow> True)
          \<and> \<alpha>_key \<in> fst ` set back_index' \<and> set (back_index_all_\<beta> \<alpha>_key back_index') = dom inner
          \<and> (set pseq = (if Temporal.Past = Temporal.Past
                           then {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m' I obs i}
                           else {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m' \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m'))}))
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index'
                \<and> (if Temporal.Past = Temporal.Past
                     then {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m' I obs i}
                     else {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m' \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m'))}) = {}"
    proof (intro allI)
      fix \<alpha>_key \<beta>_key
      show "case sats_seqs' \<alpha>_key of
          Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
              Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                (if Temporal.Past = Temporal.Past
                 then wf_Sats_live m' proj I obs ?A ooov_\<beta> \<beta>_key sats
                 else wf_Sats_fut_live m' proj I obs ?A ooov_\<beta> \<beta>_key sats)
            | None \<Rightarrow> True)
            \<and> \<alpha>_key \<in> fst ` set back_index' \<and> set (back_index_all_\<beta> \<alpha>_key back_index') = dom inner
            \<and> (set pseq = (if Temporal.Past = Temporal.Past
                             then {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m' I obs i}
                             else {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m' \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m'))}))
        | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index'
                  \<and> (if Temporal.Past = Temporal.Past
                       then {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m' I obs i}
                       else {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m' \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m'))}) = {}"
      proof (cases "sats_seqs' \<alpha>_key")
        case None
        note lk = None
        hence "\<alpha>_key \<notin> dom sats_seqs'" by (simp add: domIff)
        hence \<alpha>nbi: "\<alpha>_key \<notin> fst ` set back_index'" using bdom by simp
        have empty: "{i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m' I obs i} = {}"
        proof (cases "sats_seqs \<alpha>_key")
          case None
          have "{i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m I obs i} = {}"
            using PKin[rule_format, of \<alpha>_key \<beta>_key] None by (auto split: option.splits)
          thus ?thesis using live_tp_antimono[OF wfobs le] by blast
        next
          case (Some ip)
          obtain inner pseq where ipe: "ip = (inner, pseq)" by (cases ip)
          with Some have mp: "sats_seqs \<alpha>_key = Some (inner, pseq)" by simp
          have inbi: "\<alpha>_key \<in> fst ` set back_index"
            using PKin[rule_format, of \<alpha>_key \<beta>_key] mp by simp
          hence in\<alpha>s: "\<alpha>_key \<in> set (back_index_all_\<alpha> back_index)"
            by (simp add: set_back_index_all_\<alpha>)
          have setp: "set pseq = {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m I obs i}"
            using PKin[rule_format, of \<alpha>_key \<beta>_key] mp by simp
          have "clean_up_pseq m' I obs pseq = []"
            by (rule clean_up_temporal_dropped_pseq_empty[OF cu' lk in\<alpha>s mp])
          moreover have "set (clean_up_pseq m' I obs pseq)
                       = {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m' I obs i}"
            by (rule clean_up_pseq_preserves_live[OF wfobs le setp])
          ultimately show ?thesis by simp
        qed
        from lk \<alpha>nbi empty show ?thesis by simp
      next
        case (Some ip)
        obtain inner' pseq' where ipe: "ip = (inner', pseq')" by (cases ip)
        with Some have lk: "sats_seqs' \<alpha>_key = Some (inner', pseq')" by simp
        from clean_up_temporal_mapping_lookup[OF cu' lk] obtain inner pseq \<beta>s' where
          mp: "sats_seqs \<alpha>_key = Some (inner, pseq)"
          and psq: "pseq' = clean_up_pseq m' I obs pseq"
          and ci: "(\<beta>s', inner') = clean_up_inner_mapping Temporal.Past m' I obs (back_index_all_\<beta> \<alpha>_key back_index) inner"
          by blast
        have pre\<alpha>\<beta>: "distinct pseq \<and> (case inner \<beta>_key of
                Some s \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                  wf_Sats_live m proj I obs ?A ooov_\<beta> \<beta>_key s
              | None \<Rightarrow> True)
              \<and> \<alpha>_key \<in> fst ` set back_index \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
              \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m I obs i})"
          using PKin[rule_format, of \<alpha>_key \<beta>_key] mp by simp
        have wfall: "\<And>a inn ps b s. sats_seqs a = Some (inn, ps) \<Longrightarrow> inn b = Some s
              \<Longrightarrow> wf_Sats_live m proj I obs ?A ooov_\<beta> b s"
          using PKin by (fastforce split: option.splits)
        have dp: "distinct pseq" using pre\<alpha>\<beta> by simp
        have dpseq': "distinct pseq'" using psq dp by (simp add: clean_up_pseq_distinct)
        have inbi: "\<alpha>_key \<in> fst ` set back_index'" using lk bdom by (auto simp: domIff)
        have pseqrel: "set pseq' = {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m' I obs i}"
        proof -
          have sp: "set pseq = {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m I obs i}" using pre\<alpha>\<beta> by simp
          have "set (clean_up_pseq m' I obs pseq) = {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m' I obs i}"
            by (rule clean_up_pseq_preserves_live[OF wfobs le sp])
          thus ?thesis using psq by simp
        qed
        have innercase: "case inner' \<beta>_key of
              Some s \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                wf_Sats_live m' proj I obs ?A ooov_\<beta> \<beta>_key s
            | None \<Rightarrow> True"
        proof (cases "inner' \<beta>_key")
          case None thus ?thesis by simp
        next
          case (Some s)
          from clean_up_inner_mapping_dom[OF ci[symmetric] Some] obtain so where iso: "inner \<beta>_key = Some so"
            by blast
          have memb: "\<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key"
            using pre\<alpha>\<beta> iso by (simp split: option.splits)
          have "wf_Sats_live m' proj I obs ?A ooov_\<beta> \<beta>_key s"
            by (rule clean_up_temporal_preserves_wf_Sats_live[OF cu' wfall le wfobs lk Some])
          with memb Some show ?thesis by simp
        qed
        have g1: "set (back_index_all_\<beta> \<alpha>_key back_index') = dom inner'"
        proof -
          from inbi obtain bs0 where mem0: "(\<alpha>_key, bs0) \<in> set back_index'" by (auto simp: image_iff)
          from clean_up_temporal_back_index_lookup[OF cu' mem0] obtain inner0 pseq0 inner'0 where
            mp0: "sats_seqs \<alpha>_key = Some (inner0, pseq0)"
            and ci0: "(bs0, inner'0) = clean_up_inner_mapping Temporal.Past m' I obs (back_index_all_\<beta> \<alpha>_key back_index) inner0"
            by blast
          from mp0 mp have ie0: "inner0 = inner" by simp
          from ci0 have ci0': "(bs0, inner'0) = clean_up_inner_mapping Temporal.Past m' I obs (back_index_all_\<beta> \<alpha>_key back_index) inner"
            using ie0 by simp
          have bbs: "bs0 = \<beta>s'" using ci0' ci by (metis Pair_inject)
          have "back_index_all_\<beta> \<alpha>_key back_index' = bs0"
            by (rule back_index_all_\<beta>_distinct_eq[OF mem0 dba])
          hence "back_index_all_\<beta> \<alpha>_key back_index' = \<beta>s'" using bbs by simp
          moreover have "dom inner' = set \<beta>s'" by (rule clean_up_inner_mapping_dom_eq[OF ci[symmetric]])
          ultimately show ?thesis by simp
        qed
        show ?thesis using lk dpseq' innercase inbi pseqrel g1 by (simp split: option.splits)
      qed
    qed
    show "\<forall>b j. (b, j) \<in> ooov_\<beta>
        \<and> (if Temporal.Past = Temporal.Future then m' \<le> j else live_tp m' I obs j) \<longrightarrow>
        (\<exists>inner pseq sats. sats_seqs' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    proof (intro allI impI, elim conjE)
      fix b j assume bj: "(b, j) \<in> ooov_\<beta>"
        and aj_new0: "(if Temporal.Past = Temporal.Future then m' \<le> j else live_tp m' I obs j)"
      have aj_new: "live_tp m' I obs j" using aj_new0 by simp
      have aj_old: "live_tp m I obs j" using live_tp_antimono[OF wfobs le aj_new] .
      from wfd have OLDdt: "\<forall>b j. (b, j) \<in> ooov_\<beta> \<and> live_tp m I obs j \<longrightarrow>
          (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)" by auto
      from OLDdt bj aj_old obtain inner_b pseq_b sats_b where
        sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b" by blast
      have wfsb: "wf_Sats_live m proj I obs ?A ooov_\<beta> b sats_b"
        using PKin[rule_format, of "proj b" b] sqb innb by (fastforce split: option.splits)
      have dompk: "set (back_index_all_\<beta> (proj b) back_index) = dom inner_b"
        using PKin[rule_format, of "proj b" b] sqb by simp
      have projbi: "proj b \<in> fst ` set back_index"
        using PKin[rule_format, of "proj b" b] sqb by simp
      have seqjj: "(b, j, j) \<in> SEQ proj ?A (live_verdicts m I obs ooov_\<beta>)"
        using bj aj_old by (auto simp: SEQ_def live_verdicts_def)
      have cov: "(\<exists>s\<in>set (active sats_b). j \<in> {lowest_tp s..highest_tp s})
               \<or> (\<exists>s\<in>set (parked sats_b). beta_tp s = j)"
      proof -
        have c8: "\<forall>i j'. (b, i, j') \<in> SEQ proj ?A (live_verdicts m I obs ooov_\<beta>) \<longrightarrow>
              (if \<exists>i'. (b, i', j') \<in> SEQ proj ?A (live_verdicts m I obs ooov_\<beta>) \<and> tp_qualifies I obs j' i'
               then \<exists>s\<in>set (active sats_b). j' \<in> {lowest_tp s..highest_tp s}
               else \<exists>s\<in>set (parked sats_b). beta_tp s = j')"
          using wfsb[unfolded wf_Sats_live_def] by blast
        have "if \<exists>i'. (b, i', j) \<in> SEQ proj ?A (live_verdicts m I obs ooov_\<beta>) \<and> tp_qualifies I obs j i'
              then \<exists>s\<in>set (active sats_b). j \<in> {lowest_tp s..highest_tp s}
              else \<exists>s\<in>set (parked sats_b). beta_tp s = j"
          using c8 seqjj by blast
        thus ?thesis by (auto split: if_splits)
      qed
      have alive_sat: "(\<exists>s\<in>set (active sats_b). alive_act m' I obs s)
                     \<or> (\<exists>s\<in>set (parked sats_b). alive_park m' I obs s)"
        using cov
      proof
        assume "\<exists>s\<in>set (active sats_b). j \<in> {lowest_tp s..highest_tp s}"
        then obtain s where s: "s \<in> set (active sats_b)" and js: "j \<le> highest_tp s" by auto
        have "live_tp m' I obs (highest_tp s)" using live_tp_upward[OF wfobs js aj_new] .
        thus ?thesis using s by (auto simp: alive_act_def live_tp_eq_alive_tp)
      next
        assume "\<exists>s\<in>set (parked sats_b). beta_tp s = j"
        then obtain s where s: "s \<in> set (parked sats_b)" and bs: "beta_tp s = j" by auto
        have "live_tp m' I obs (beta_tp s)" using bs aj_new by simp
        thus ?thesis using s by (auto simp: alive_park_def live_tp_eq_alive_tp)
      qed
      from clean_up_sats_alive_survives[OF alive_sat] obtain sats_b' where
        cs: "clean_up_sats Temporal.Past m' I obs b sats_b = Some (b, sats_b')" by blast
      have bin: "b \<in> set (back_index_all_\<beta> (proj b) back_index)" using innb dompk by auto
      obtain \<beta>s' inner'_im where ci: "clean_up_inner_mapping Temporal.Past m' I obs (back_index_all_\<beta> (proj b) back_index) inner_b = (\<beta>s', inner'_im)"
        by fastforce
      from clean_up_inner_mapping_survivor[OF ci bin innb cs]
      have b\<beta>s': "b \<in> set \<beta>s'" and innim: "inner'_im b \<noteq> None" by auto
      have ain\<alpha>: "proj b \<in> set (back_index_all_\<alpha> back_index)"
        using projbi by (simp add: set_back_index_all_\<alpha>)
      have bsne: "\<beta>s' \<noteq> []" using b\<beta>s' by auto
      have "proj b \<in> fst ` set back_index'"
        by (rule clean_up_temporal_key_survives[OF cu[symmetric] ain\<alpha> sqb ci bsne])
      hence "proj b \<in> dom sats_seqs'"
        using clean_up_temporal_back_index_dom[OF cu[symmetric]] by simp
      then obtain inner'' pseq'' where ss': "sats_seqs' (proj b) = Some (inner'', pseq'')" by auto
      from clean_up_temporal_mapping_lookup[OF cu[symmetric] ss'] obtain inner2 pseq2 \<beta>s2 where
        mp2: "sats_seqs (proj b) = Some (inner2, pseq2)"
        and ci2: "(\<beta>s2, inner'') = clean_up_inner_mapping Temporal.Past m' I obs (back_index_all_\<beta> (proj b) back_index) inner2"
        by blast
      have "inner2 = inner_b" using mp2 sqb by simp
      with ci2 ci have "inner'' = inner'_im" by (metis Pair_inject)
      hence "inner'' b \<noteq> None" using innim by simp
      then obtain sats'' where "inner'' b = Some sats''" by auto
      thus "\<exists>inner pseq sats. sats_seqs' (proj b) = Some (inner, pseq) \<and> inner b = Some sats"
        using ss' by blast
    qed
  qed
qed

section \<open>The claim step: the branch that emits\<close>

text \<open>\<^bold>\<open>The second \<open>smt\<close> remedy, recorded beside the first.\<close>  Two distinct causes have
  now been seen, and neither tracks genuine difficulty -- both track a place where the prefix author
  happened not to name an intermediate:

  \<^item> a \<open>concat (map ...)\<close> skeleton with a branch-never-fires side condition: PEEL the
    skeleton with \<open>arg_cong[where f = concat]\<close> then \<open>map_cong[OF refl]\<close>, rather than
    matching under it (three sites);
  \<^item> option-case elimination out of the unfolded invariant: NAME the sats clause as its own fact
    BEFORE the case analysis, then \<open>auto split: option.splits\<close> (two sites).

  \<^bold>\<open>And the claim step itself.\<close>  The frontier bookkeeping is the delicate part, so it is
  pinned explicitly: the invariant arrives at \<open>min (hull_of (dn 1)) (hull_of (dn 2)) - 1\<close> and
  leaves at the same expression over \<open>dn'\<close>, the collector runs at the OUTGOING frontier, and
  \<open>dn' 2 = dn 2\<close> because only channel 1 is updated.  Monotonicity of the frontier is then
  \<open>hull_of_mono\<close> on channel 1 and reflexivity on channel 2.

  The conclusion is the ancestor's shape again, and for the ancestor's reason:
  \<open>neg_since_op_step_Adv_max_gc\<close> carried \<open>out = outp' @ (if ... then [Adv ...] else [])\<close>
  and a \<open>listout\<close>/\<open>setoutp'\<close>/\<open>allval\<close> triple to manage the appended claim
  token, and with the completion channel this branch appends a claim too.  What is gone relative to
  the ancestor is only the GUARD -- \<^const>\<open>range_claim\<close> degenerates to the empty list by
  itself when the delta is empty, so no case split reaches the statement.\<close>

lemma neg_since_op_step_Cmp_max:
  assumes wf:   "rwf_negi_gc Temporal.Past (min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2))) - 1)
                   dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and sm:   "sats_maximal proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) sats_seqs"
      and dn'd: "dn' = dn(1 := tps_insert_range lo hi (dn (1 :: 2)))"
      and exFr: "0 < min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2))) - 1 \<Longrightarrow>
                 snd (approximate_ts (min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2))) - 1) obs)
                 = enat (fst (approximate_ts (min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2))) - 1) obs))"
      and st:   "step (neg_since_op dn proj I obs attrs back_index sats_seqs) (Cmp 1 lo hi) = (out, M)"
  shows "\<exists>bi' ss' vals. M = neg_since_op dn' proj I obs attrs bi' ss' \<and>
     rwf_negi_gc Temporal.Past (min (hull_of (dn' (1 :: 2))) (hull_of (dn' (2 :: 2))) - 1)
       dn' ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs bi' ss' \<and>
     sats_maximal proj (absent (set_of (dn' (1 :: 2))) ooov\<alpha>) ss' \<and>
     out = vals @ range_claim (newly_since dn obs dn' obs I) \<and>
     set vals = (\<lambda>(w, j). oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) `
       (RNEGSINCE I obs attrs (set_of (dn' (1 :: 2))) ooov\<alpha> ooov\<beta>
        - RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>) \<and>
     (\<forall>x \<in> set vals. \<exists>j w. x = oVal j w)"
proof -
  let ?m  = "min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2))) - 1"
  let ?m' = "min (hull_of (dn' (1 :: 2))) (hull_of (dn' (2 :: 2))) - 1"
  have d2: "dn' (2 :: 2) = dn (2 :: 2)" unfolding dn'd by simp
  have sub: "set_of (dn (1 :: 2)) \<subseteq> set_of (dn' (1 :: 2))" unfolding dn'd by simp
  have h1: "hull_of (dn (1 :: 2)) \<le> hull_of (dn' (1 :: 2))" by (rule hull_of_mono[OF sub])
  have leC: "?m \<le> ?m'"
  proof -
    have "min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2)))
        \<le> min (hull_of (dn' (1 :: 2))) (hull_of (dn' (2 :: 2)))"
      unfolding d2 by (rule min.mono[OF h1 order_refl])
    thus ?thesis by (rule diff_le_mono)
  qed
  have mle: "?m \<le> hull_of (dn (1 :: 2))"
    using min.cobounded1[of "hull_of (dn (1 :: 2))" "hull_of (dn (2 :: 2))"] by linarith
  have seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats.
      sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
      active_seq_maximal proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) \<beta>_key sats"
    using sm by (auto simp: sats_maximal_def)
  have pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats.
      sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
      parked_seq_maximal proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) \<beta>_key sats"
    using sm by (auto simp: sats_maximal_def)
  obtain ss0 outp where it1: "rneg_compute_results obs I (dn' (1 :: 2)) back_index sats_seqs = (ss0, outp)"
    by (cases "rneg_compute_results obs I (dn' (1 :: 2)) back_index sats_seqs") auto
  obtain bi'' ss'' where it2: "clean_up_temporal Temporal.Past ?m' I obs back_index ss0 = (bi'', ss'')"
    by (cases "clean_up_temporal Temporal.Past ?m' I obs back_index ss0") auto
  have stval: "step (neg_since_op dn proj I obs attrs back_index sats_seqs) (Cmp 1 lo hi)
      = (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
             (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) outp
           @ range_claim (newly_since dn obs dn' obs I),
         neg_since_op dn' proj I obs attrs bi'' ss'')"
    text \<open>Normalise in ONE direction.  \<open>dn'd[symmetric]\<close> folds
      \<open>dn(1 := _)\<close> back to \<open>dn'\<close> while \<open>fun_upd_same\<close> unfolds
      \<open>dn' 1\<close> to the update, so the goal and the \<open>using\<close> facts reach different normal
      forms and never meet.  Rewriting FORWARD sends both to the raw update.\<close>
    using it1 it2
    by (simp add: neg_since_op_Cmp Let_def case_prod_beta dn'd)
  have Meq: "M = neg_since_op dn' proj I obs attrs bi'' ss''" using st stval by simp
  have outeq: "out = List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
                 (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) outp
                 @ range_claim (newly_since dn obs dn' obs I)"
    using st stval by simp
  have ss0e: "ss0 = fst (rneg_compute_results obs I (dn' (1 :: 2)) back_index sats_seqs)" using it1 by simp
  have op: "outp = snd (rneg_compute_results obs I (dn' (1 :: 2)) back_index sats_seqs)" using it1 by simp
  have wfE: "rwf_negi_gc Temporal.Past ?m dn' ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index ss0"
    unfolding ss0e
    by (rule rwf_negi_gc_rneg_compute_results_adv[where dn' = dn', OF wf seqmax pseqmax sub])
  have wfC: "rwf_negi_gc Temporal.Past ?m' dn' ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs bi'' ss''"
    by (rule clean_up_temporal_preserves_rwf_negi_gc[OF wfE it2[symmetric] leC])
  have sm0: "sats_maximal proj (absent (set_of (dn' (1 :: 2))) ooov\<alpha>) ss0"
    unfolding ss0e by (rule sats_maximal_rneg_compute_results[where dn' = dn', OF wf sub])
  have sm'': "sats_maximal proj (absent (set_of (dn' (1 :: 2))) ooov\<alpha>) ss''"
    by (rule clean_up_temporal_preserves_sats_maximal[OF it2 sm0])
  have base: "(\<lambda>(w, j). oVal j w) ` {(w, j). \<exists>is. (w, is) \<in> set outp \<and> j \<in> set is}
            = (\<lambda>(w, j). oVal j w) `
              (RNEGSINCE I obs attrs (set_of (dn' (1 :: 2))) ooov\<alpha> ooov\<beta>
               - RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)"
    using rneg_compute_results_out_adv_gc[where dn' = dn', OF wf sub mle seqmax pseqmax exFr]
    unfolding op[symmetric] maps_oVal_set[of "\<lambda>x. x"] .
  have PD: "{(w, j). \<exists>is. (w, is) \<in> set outp \<and> j \<in> set is}
          = (RNEGSINCE I obs attrs (set_of (dn' (1 :: 2))) ooov\<alpha> ooov\<beta>
             - RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)"
    using base by (simp add: oVal_image_eq_iff)
  let ?vals = "List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
                 (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) outp"
  have setout: "set ?vals = (\<lambda>(w, j). oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) `
        (RNEGSINCE I obs attrs (set_of (dn' (1 :: 2))) ooov\<alpha> ooov\<beta>
         - RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)"
    unfolding maps_oVal_set PD ..
  have allval: "\<forall>x \<in> set ?vals. \<exists>j w. x = oVal j w"
    by (auto simp: maps_oVal_set)
  show ?thesis using Meq wfC sm'' outeq setout allval by blast
qed

section \<open>The timestamp step\<close>

text \<open>\<^bold>\<open>Factored out, where the prefix inlines it.\<close>  There is no
  \<open>neg_since_op_step_TS_max_gc\<close> in the prefix development -- the timestamp case is handled
  inside the 477-line induction.  Pulling it out here is deliberate preparation: it makes all THREE
  event kinds (\<^const>\<open>Val\<close>, \<^const>\<open>TS\<close>, \<^const>\<open>Cmp\<close>) citations in the
  induction rather than two citations and one long inline argument, which is the difference between a
  proof that can be debugged case by case and one that cannot.

  The absence set does not move here -- only \<open>obs\<close> does -- so every ingredient is already in
  place and nothing is proved that was not proved before.\<close>

lemma neg_since_op_step_TS_max:
  assumes wf:    "rwf_negi_gc Temporal.Past (min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2))) - 1)
                    dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and sm:    "sats_maximal proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) sats_seqs"
      and obs'd: "obs' = insert_into_obsseq tp tsv obs"
      and notlit: "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
      and tslo:  "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> tsv"
      and tshi:  "enat tsv \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and exJ:   "\<And>j. j < min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2))) - 1
                     \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      and exFr:  "0 < min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2))) - 1 \<Longrightarrow>
                  snd (approximate_ts (min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2))) - 1) obs)
                  = enat (fst (approximate_ts (min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2))) - 1) obs))"
      and st:    "step (neg_since_op dn proj I obs attrs back_index sats_seqs) (TS tp tsv) = (out, M)"
  shows "\<exists>bi' ss' vals. M = neg_since_op dn proj I obs' attrs bi' ss' \<and>
     rwf_negi_gc Temporal.Past (min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2))) - 1)
       dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs' attrs bi' ss' \<and>
     sats_maximal proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) ss' \<and>
     out = vals @ range_claim (newly_since dn obs dn obs' I) \<and>
     set vals = (\<lambda>(w, j). oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) `
       (RNEGSINCE I obs' attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>
        - RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>) \<and>
     (\<forall>x \<in> set vals. \<exists>j w. x = oVal j w)"
proof -
  have seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats.
      sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
      active_seq_maximal proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) \<beta>_key sats"
    using sm by (auto simp: sats_maximal_def)
  have pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats.
      sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
      parked_seq_maximal proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) \<beta>_key sats"
    using sm by (auto simp: sats_maximal_def)
  obtain ss0 outp where it1: "rneg_compute_results obs' I (dn (1 :: 2)) back_index sats_seqs = (ss0, outp)"
    by (cases "rneg_compute_results obs' I (dn (1 :: 2)) back_index sats_seqs") auto
  have stval: "step (neg_since_op dn proj I obs attrs back_index sats_seqs) (TS tp tsv)
      = (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
             (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) outp
           @ range_claim (newly_since dn obs dn obs' I),
         neg_since_op dn proj I obs' attrs back_index ss0)"
    using it1 by (simp add: neg_since_op_TS Let_def case_prod_beta obs'd)
  have Meq: "M = neg_since_op dn proj I obs' attrs back_index ss0" using st stval by simp
  have outeq: "out = List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
                 (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) outp
                 @ range_claim (newly_since dn obs dn obs' I)"
    using st stval by simp
  have ss0e: "ss0 = fst (rneg_compute_results obs' I (dn (1 :: 2)) back_index sats_seqs)" using it1 by simp
  have op: "outp = snd (rneg_compute_results obs' I (dn (1 :: 2)) back_index sats_seqs)" using it1 by simp
  have wf': "rwf_negi_gc Temporal.Past (min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2))) - 1)
               dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs' attrs back_index ss0"
    unfolding ss0e
    by (rule rwf_negi_gc_rneg_compute_results[OF wf obs'd notlit tslo tshi seqmax pseqmax exJ exFr])
  have max': "sats_maximal proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) ss0"
    unfolding ss0e by (rule sats_maximal_rneg_compute_results_same[OF wf])
  have base: "(\<lambda>(w, j). oVal j w) ` {(w, j). \<exists>is. (w, is) \<in> set outp \<and> j \<in> set is}
            = (\<lambda>(w, j). oVal j w) `
              (RNEGSINCE I obs' attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>
               - RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)"
    using rneg_compute_results_out_gc[OF wf obs'd notlit tslo tshi seqmax pseqmax exJ exFr]
    unfolding op[symmetric] maps_oVal_set[of "\<lambda>x. x"] .
  have PD: "{(w, j). \<exists>is. (w, is) \<in> set outp \<and> j \<in> set is}
          = (RNEGSINCE I obs' attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>
             - RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)"
    using base by (simp add: oVal_image_eq_iff)
  let ?vals = "List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
                 (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) outp"
  have setout: "set ?vals = (\<lambda>(w, j). oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) `
        (RNEGSINCE I obs' attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>
         - RNEGSINCE I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)"
    unfolding maps_oVal_set PD ..
  have allval: "\<forall>x \<in> set ?vals. \<exists>j w. x = oVal j w"
    by (auto simp: maps_oVal_set)
  show ?thesis using Meq wf' max' outeq setout allval by blast
qed

section \<open>The beta claim: the fourth citation\<close>

text \<open>The invariant reads the completed-set carrier in ONE place -- the absence slot -- so two
  carriers that agree on channel 1 are interchangeable in it.  Proved by rewriting, never by search:
  the body carries nested \<open>case\<close> expressions and \<open>simp\<close> descends into them.\<close>

text \<open>\<^bold>\<open>Trap six, in its final form.\<close>  Two congruence lemmas stood here,
  \<open>rwf_negi_gc_dn_cong\<close> and (below) \<open>RNEGSINCE_beta_claim_eq\<close>, each written to be
  cited at exactly one site by \<open>OF\<close>.  Both were rejected there with "multiple unifiers":
  their premise is an equation on \<open>?dn 1\<close>, a higher-order pattern, so \<open>OF\<close>
  cannot pin the carrier.  Rewriting with the set equation is not a fallback for these shapes, it is
  the only route -- so a congruence lemma over an APPLIED function variable never pays for itself and
  should not be written.  Both are deleted; the two sites use \<open>unfolding\<close>.\<close>

lemma neg_since_op_step_Cmp_beta:
  assumes wf:   "rwf_negi_gc Temporal.Past (min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2))) - 1)
                   dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and sm:   "sats_maximal proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) sats_seqs"
      and dn'd: "dn' = dn(2 := tps_insert_range lo hi (dn (2 :: 2)))"
      and st:   "step (neg_since_op dn proj I obs attrs back_index sats_seqs) (Cmp 2 lo hi) = (out, M)"
  shows "\<exists>bi' ss'. M = neg_since_op dn' proj I obs attrs bi' ss' \<and>
     rwf_negi_gc Temporal.Past (min (hull_of (dn' (1 :: 2))) (hull_of (dn' (2 :: 2))) - 1)
       dn' ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs bi' ss' \<and>
     sats_maximal proj (absent (set_of (dn' (1 :: 2))) ooov\<alpha>) ss' \<and>
     out = range_claim (newly_since dn obs dn' obs I)"
proof -
  let ?m  = "min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2))) - 1"
  let ?m' = "min (hull_of (dn' (1 :: 2))) (hull_of (dn' (2 :: 2))) - 1"
  have d1: "dn' (1 :: 2) = dn (1 :: 2)" unfolding dn'd by simp
  have d1s: "set_of (dn' (1 :: 2)) = set_of (dn (1 :: 2))" unfolding d1 ..
  have sub2: "set_of (dn (2 :: 2)) \<subseteq> set_of (dn' (2 :: 2))" unfolding dn'd by simp
  have h2: "hull_of (dn (2 :: 2)) \<le> hull_of (dn' (2 :: 2))" by (rule hull_of_mono[OF sub2])
  have leC: "?m \<le> ?m'"
  proof -
    have "min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2)))
        \<le> min (hull_of (dn' (1 :: 2))) (hull_of (dn' (2 :: 2)))"
      unfolding d1 by (rule min.mono[OF order_refl h2])
    thus ?thesis by (rule diff_le_mono)
  qed
  obtain bi'' ss'' where it2: "clean_up_temporal Temporal.Past ?m' I obs back_index sats_seqs = (bi'', ss'')"
    by (cases "clean_up_temporal Temporal.Past ?m' I obs back_index sats_seqs") auto
  have stval: "step (neg_since_op dn proj I obs attrs back_index sats_seqs) (Cmp 2 lo hi)
      = (range_claim (newly_since dn obs dn' obs I),
         neg_since_op dn' proj I obs attrs bi'' ss'')"
    using it2 by (simp add: neg_since_op_Cmp Let_def case_prod_beta dn'd)
  have Meq: "M = neg_since_op dn' proj I obs attrs bi'' ss''" using st stval by simp
  have outeq: "out = range_claim (newly_since dn obs dn' obs I)" using st stval by simp
  have wfd': "rwf_negi_gc Temporal.Past ?m dn' ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
    text \<open>Direct rewriting rather than the congruence lemma: \<open>?dn1 1\<close> is a
      higher-order pattern and \<open>OF\<close> cannot pin it.  Unfolding the definition and then
      \<open>d1\<close> makes the two bodies literally identical.\<close>
    unfolding rwf_negi_gc_def d1 using wf[unfolded rwf_negi_gc_def] .
  have wfC: "rwf_negi_gc Temporal.Past ?m' dn' ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs bi'' ss''"
    by (rule clean_up_temporal_preserves_rwf_negi_gc[OF wfd' it2[symmetric] leC])
  have sm': "sats_maximal proj (absent (set_of (dn' (1 :: 2))) ooov\<alpha>) ss''"
    unfolding d1 by (rule clean_up_temporal_preserves_sats_maximal[OF it2 sm])
  show ?thesis using Meq wfC sm' outeq by blast
qed

text \<open>And the delta a beta claim contributes: no VERDICT, because it does not touch channel 1,
  but it is no longer silent.  A beta claim grows \<open>dn 2 = compl_set \<pi> \<beta>\<close>, which is
  the witness half of the window obligation, so it can complete time-points and must announce them.
  This is the one branch whose output changed from \<open>[]\<close> to a pure claim.\<close>

(*  NegSince on the range wire: the BATCH THEOREM and the step obligation.

    Split out of NegSince.thy at the batch-induction boundary, for the same reason as the
    first split: a long sequential proof is one unit on the critical path, and isolating it lets it
    pipeline against the other range theories.  The seam is clean -- nothing below the induction
    depends on it, and the induction depends on the whole output-delta and step-max layer below.

    THE SPECIFICATION THIS THEORY DISCHARGES is written out in the "Specification of the batch
    theorem" section at the top of NegSince.thy.  Read it first.  The three points that make
    this theorem NOT a transcription of since_op_steps (Since):

      1. The verdict delta moves in THREE arguments, not two.  For Since only the two verdict sets
         grow; here the ABSENCE set moves as well, because an alpha claim widens it.  So the
         monotonicity conclusion needs absent_mono_D and is not automatic.
      2. Maximality of the OLD state is NOT a hypothesis.  rneg_comp_res_extend_seqmax establishes
         maximality rather than preserving it, so the induction does not thread it.
      3. There IS an announced-set conjunct to carry (it was not there in the first iteration): the
         operator emits an oCmp on its TS branch and on BOTH Cmp subcases, so the two cheap step_ok
         conjuncts are proved inside the induction, exactly as since_op_steps proves them.

    Per-event contributions the induction consumes, all now in place:
      alpha verdict  -> neg_since_op_step_Val_max  (delta EMPTY, RNEGSINCE_alpha_fresh_delta)
      beta verdict   -> neg_since_op_step_Val_max  (delta via insert_neg_beta_out_gc)
      timestamp      -> rwf_negi_gc_rneg_compute_results + rneg_compute_results_out_gc
      alpha claim    -> neg_since_op_step_Cmp_max
*)

section \<open>The batch theorem and the step obligations\<close>

section \<open>A tiny arithmetic helper\<close>

text \<open>The floor threaded through this operator is \<open>min (hull_of (dn 1)) (hull_of (dn 2)) - 1\<close>,
  one below the joint prefix floor, and every garbage-collection premise asks about it in the same
  two shapes: \<open>j < floor\<close> and \<open>0 < floor\<close>.  Both reduce to a point strictly below
  the joint floor, where the literal coverage hypothesis applies, so the whole arithmetic content of
  the induction is this one step on natural subtraction.\<close>

lemma diff_one_less_self: "0 < (n :: nat) - 1 \<Longrightarrow> n - 1 < n"
  by (cases n) auto


section \<open>The completion channel: the one freshness lemma the positive track did not need\<close>

text \<open>\<^bold>\<open>The derived view is \<^const>\<open>since_ok\<close> itself, unchanged.\<close>  The
  \<^const>\<open>NegSince\<close> clause of \<^const>\<open>compl_set\<close> is character-identical to the
  \<^const>\<open>Since\<close> clause, because per-candidate decidedness is a statement about the
  CHILDREN and does not depend on the polarity with which the window conjunct enters the semantics.
  So the operator-side transcription is identical too, and this operator announces through
  \<^const>\<open>since_ok\<close>, \<^const>\<open>since_set\<close>, \<^const>\<open>newly_since\<close> and
  \<^const>\<open>range_claim\<close> (Since.thy) verbatim.  Defining a \<open>neg_since_ok\<close> twin
  would duplicate a dozen lemmas to say the same thing.  Nothing is stored: the view is computed from
  \<open>dn\<close> and \<open>obs\<close>, both of which this operator already carries, so
  \<open>wf_NegSince\<close> (below) and \<open>rwf_negi_gc\<close> need no new conjunct.

  \<^bold>\<open>Three of the four freshness obligations are Since's, cited at a shifted alpha
  argument.\<close>  \<open>since_ok_frozen_beta\<close> and \<open>since_ok_frozen_TS\<close>
  (Since.thy) are stated at an ARBITRARY alpha argument \<open>A\<close>, so
  \<open>RNEGSINCE_eq_SINCE\<close> instantiates them at
  \<open>A := absent (set_of (dn 1)) ooov\<alpha>\<close> and they apply as they stand; the alpha-verdict
  branch owes nothing, because its verdict delta is EMPTY
  (\<open>RNEGSINCE_alpha_fresh_eq\<close>).

  \<^bold>\<open>The fourth has no ancestor, and this is the one place the negation costs a lemma.\<close>
  The positive operator emits no verdict on a \<^const>\<open>Cmp\<close>, so it never has to freeze a
  completed time-point against a CLAIM; this one does, because an alpha claim widens the absence set
  and releases negated verdicts.  \<open>since_ok_frozen_alpha\<close> (Since.thy) is the wrong shape
  for it: that one freezes against the insertion of ONE tuple at an uncovered time-point, whereas
  here the alpha argument moves from \<open>absent D ooov\<alpha>\<close> to
  \<open>absent D' ooov\<alpha>\<close> with \<open>D \<subseteq> D'\<close>, an unbounded change.

  What replaces the freshness of the arriving tuple is AGREEMENT on the covered part: at a completed
  time-point every live window point is \<^const>\<open>covered\<close> on channel 1, and the two absence
  sets agree there whatever the claim did above.  Note the hypothesis is one-directional and does not
  even mention \<open>D \<subseteq> D'\<close> -- the widening enters only through the instance.  It also
  SUBSUMES \<open>since_ok_frozen_alpha\<close> (take \<open>A2 = insert (v, i) A\<close> at an
  uncovered \<open>i\<close>), which is recorded rather than acted on: the specialised lemma has a live
  consumer in \<open>since_op_steps\<close> and re-deriving it there buys nothing.\<close>

lemma since_ok_frozen_alpha_agree:
  assumes wfobs: "wf_obs_seq obs"
      and ok:    "since_ok dn obs I m"
      and down:  "\<And>u l. covered (dn 1) l \<Longrightarrow> (u, l) \<in> A2 \<Longrightarrow> (u, l) \<in> A"
      and new:   "(w, m) \<in> SINCE I obs attrs A2 B"
      and nold:  "(w, m) \<notin> SINCE I obs attrs A B"
  shows False
proof -
  from new obtain j where ji: "j \<le> m" and jb: "(w, j) \<in> B"
    and win: "\<forall>l \<in> {j + 1 ..< m + 1}. (perm_tuple (attrs 2) (attrs 1) w, l) \<in> A2"
    and q: "tp_qualifies I obs j m" unfolding SINCE_def by auto
  have nf: "\<not> tp_fails I obs j m" by (rule tp_qualifies_not_fails[OF wfobs q])
  have covw: "\<forall>l \<in> {j <.. m}. covered (dn 1) l" using ok ji nf unfolding since_ok_def by blast
  have winA: "\<forall>l \<in> {j + 1 ..< m + 1}. (perm_tuple (attrs 2) (attrs 1) w, l) \<in> A"
  proof (intro ballI)
    fix l assume l: "l \<in> {j + 1 ..< m + 1}"
    have l': "l \<in> {j <.. m}" using l by auto
    have c: "covered (dn 1) l" using covw l' by blast
    have m2: "(perm_tuple (attrs 2) (attrs 1) w, l) \<in> A2" using win l by blast
    show "(perm_tuple (attrs 2) (attrs 1) w, l) \<in> A" by (rule down[OF c m2])
  qed
  have "(w, m) \<in> SINCE I obs attrs A B" unfolding SINCE_def using ji jb winA q by blast
  thus False using nold by simp
qed


section \<open>The batch theorem\<close>

text \<open>The four cases below are \<open>since_op_steps\<close>'s  (Since.thy) skeleton with the
  four step lemmas substituted.  Three differences are worth naming, because they are the reason this
  is not a transcription.

  \<^item> \<^bold>\<open>Three arguments move, not two.\<close>  On the positive track a batch moves the two
    verdict sets and the observation sequence.  Here the COMPLETED SET moves as well, and it moves in
    the argument the verdict set is computed FROM, so the telescoping union has to be assembled from
    three different monotonicity facts (\<open>RNEGSINCE_mono_D\<close> for a claim,
    \<open>RNEGSINCE_mono_B\<close> for a beta verdict, and an EQUALITY for an alpha verdict).

  \<^item> \<^bold>\<open>An alpha verdict contributes nothing, and that is a theorem, not a branch.\<close>
    \<open>valid_inputs\<close> says the arriving point is undecided, so it lies outside the completed set
    and the absence set does not see it: \<open>RNEGSINCE_alpha_fresh_eq\<close>.  This is why the alpha
    channel's step is silent even though the operator is negated.

  \<^item> \<^bold>\<open>A claim splits on the channel.\<close>  The positive operator treats the two channels
    alike; here a claim on the ALPHA channel widens the absence set and EMITS, while a claim on the
    beta channel only collects.  Case 4 therefore has two subcases with two different step lemmas,
    which is the case a single claim lemma would have left open.

  The threaded invariant is a PAIR: the well-formedness \<open>rwf_negi_gc\<close> and the maximality
  \<open>sats_maximal\<close>, since all three step lemmas consume the maximality of the state they start
  from.  Dropping either half breaks the chain at the first event.

  \<^item> \<^bold>\<open>The emission-SHAPE conjunct is gone and the OUTPUT CONTRACT is in its place.\<close>
    It used to stand in for both cheap \<open>step_ok\<close> conjuncts, and it is false now that two
    branches append an \<^const>\<open>oCmp\<close>.  What replaces it is what
    \<open>since_op_steps\<close> (Since.thy) carries: the ANNOUNCED set of the batch is exactly the
    delta of \<^const>\<open>since_set\<close> across it, and the batch is a legal token stream against
    the completed set it starts from.  The verdict conjuncts are untouched, because a claim carries
    no \<^const>\<open>oVal\<close> (\<open>no_oVal_range_claim\<close>).

  \<^item> \<^bold>\<open>The one new hypothesis is \<^const>\<open>pinned_ins\<close>\<close>, taken for the
    same reason and discharged the same way as on the positive track: a completed time-point is
    dated, which neither \<^const>\<open>valid_inputs\<close> nor \<open>valid_ts\<close> says, and
    without it a timestamp could release a verdict INSIDE the set already announced.  It is derived
    at the unique call site by \<open>pinned_ins_no_TS\<close>, never assumed.

  \<^item> \<^bold>\<open>Both \<^const>\<open>Cmp\<close> subcases now owe the contract, and the alpha one is
    the tight case.\<close>  A single alpha claim can settle a window point (releasing the negated
    verdict at \<open>i\<close>) and complete \<open>i\<close> in the SAME step, so the verdicts must
    precede the claim; the beta subcase, formerly trivially silent, now emits a claim with an empty
    verdict block.\<close>

lemma neg_since_op_steps:
  "rwf_negi_gc Temporal.Past (min (hull_of (dn 1)) (hull_of (dn 2)) - 1) dn
      ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs
   \<and> sats_maximal proj (absent (set_of (dn 1)) ooov\<alpha>) sats_seqs \<Longrightarrow>
   valid_inputs dn attrs is \<Longrightarrow>
   valid_ts obs is \<Longrightarrow>
   steps (neg_since_op dn proj I obs attrs back_index sats_seqs) is = (out, M) \<Longrightarrow>
   (\<forall>p < min (hull_of (dn 1)) (hull_of (dn 2)). \<exists>t. find (inside_tp p) obs = Some (Literal p t)) \<Longrightarrow>
   pinned_ins dn obs is \<Longrightarrow>
   (\<forall>p \<in> set_of (dn 1) \<union> set_of (dn 2). \<exists>t. find (inside_tp p) obs = Some (Literal p t)) \<Longrightarrow>
   announced out \<union> since_set dn obs I
     = since_set (final_dn dn is) (obs_after obs is) I \<and>
   valid_outputs (since_set dn obs I) (length (sane_union (attrs 1) (attrs 2))) out \<and>
   (\<exists>back_index' sats_seqs'.
      M = neg_since_op (final_dn dn is) proj I (obs_after obs is) attrs back_index' sats_seqs' \<and>
      rwf_negi_gc Temporal.Past
        (min (hull_of (final_dn dn is 1)) (hull_of (final_dn dn is 2)) - 1) (final_dn dn is)
        (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
        \<alpha> \<beta> proj I (obs_after obs is) attrs back_index' sats_seqs' \<and>
      sats_maximal proj
        (absent (set_of (final_dn dn is 1)) (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}))
        sats_seqs' \<and>
      {(w, m). oVal m w \<in> set out}
        = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
          (RNEGSINCE I (obs_after obs is) attrs (set_of (final_dn dn is 1))
             (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
           - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>) \<and>
      RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
        \<subseteq> RNEGSINCE I (obs_after obs is) attrs (set_of (final_dn dn is 1))
             (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is}))"
proof (induct dn attrs "is" arbitrary: out M ooov\<alpha> ooov\<beta> obs back_index sats_seqs
       rule: valid_inputs.induct)
  case (1 dn attrs)
  from "1.prems"(4) have o: "out = []" "M = neg_since_op dn proj I obs attrs back_index sats_seqs"
    by auto
  show ?case using o "1.prems"(1)
    by (auto intro!: exI[where x=back_index] exI[where x=sats_seqs])
next
  case (2 dn attrs k i v "is")
  have wf2: "rwf_negi_gc Temporal.Past (min (hull_of (dn 1)) (hull_of (dn 2)) - 1) dn
      ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs" using "2.prems"(1) by simp
  have sm2: "sats_maximal proj (absent (set_of (dn 1)) ooov\<alpha>) sats_seqs" using "2.prems"(1) by simp
  from wf2[unfolded rwf_negi_gc_def] have wfobs2: "wf_obs_seq obs" by blast
  from "2.prems"(2) have nc: "\<not> covered (dn k) i" and vis: "valid_inputs dn attrs is" by auto
  have ncset: "i \<notin> set_of (dn k)" using nc unfolding covered_def .
  from "2.prems"(3) have vts: "valid_ts obs is" by simp
  have mlea: "min (hull_of (dn 1)) (hull_of (dn 2)) - 1 \<le> hull_of (dn 1)"
    by (rule order_trans[OF diff_le_self min.cobounded1])
  have mleb: "min (hull_of (dn 1)) (hull_of (dn 2)) - 1 \<le> hull_of (dn 2)"
    by (rule order_trans[OF diff_le_self min.cobounded2])
  have exany: "\<And>j. j < min (hull_of (dn 1)) (hull_of (dn 2)) \<Longrightarrow>
      snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
    by (rule Until.compl_imp_exact[OF "2.prems"(5)])
  have exFr: "0 < min (hull_of (dn 1)) (hull_of (dn 2)) - 1 \<Longrightarrow>
      snd (approximate_ts (min (hull_of (dn 1)) (hull_of (dn 2)) - 1) obs)
      = enat (fst (approximate_ts (min (hull_of (dn 1)) (hull_of (dn 2)) - 1) obs))"
    using exany diff_one_less_self by blast
  obtain out_v M_v where sv: "step (neg_since_op dn proj I obs attrs back_index sats_seqs) (Val k i v)
      = (out_v, M_v)" by fastforce
  from neg_since_op_step_Val_max[OF wf2 sm2 nc mlea mleb exFr sv]
  obtain bi' ss' where Mv: "M_v = neg_since_op dn proj I obs attrs bi' ss'"
    and wf': "rwf_negi_gc Temporal.Past (min (hull_of (dn 1)) (hull_of (dn 2)) - 1) dn
        (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
        (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)
        \<alpha> \<beta> proj I obs attrs bi' ss'"
    and max': "sats_maximal proj (absent (set_of (dn 1)) ooov\<alpha>) ss'"
    and outv: "set out_v = (\<lambda>(w, j). oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) `
        (if k = 1
         then RNEGSINCE I obs attrs (set_of (dn 1)) (insert (v, i) ooov\<alpha>) ooov\<beta>
              - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
         else RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> (insert (v, i) ooov\<beta>)
              - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
    by blast
  text \<open>The absence set the maximality invariant is stated over does not move on an alpha verdict,
    because the arriving point is undecided.  This is the whole reason the induction can carry
    maximality across a Val event without a monotonicity argument.\<close>
  have rabs_eq: "absent (set_of (dn 1)) (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
               = absent (set_of (dn 1)) ooov\<alpha>"
  proof (cases "k = 1")
    case True
    have n1: "i \<notin> set_of (dn 1)" using ncset True by simp
    show ?thesis using True n1 unfolding absent_def by auto
  next
    case False
    show ?thesis using False by simp
  qed
  have max'': "sats_maximal proj
      (absent (set_of (dn 1)) (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)) ss'"
    unfolding rabs_eq by (rule max')
  obtain o_r M_r where sr: "steps (neg_since_op dn proj I obs attrs bi' ss') is = (o_r, M_r)"
    by fastforce
  have outM: "out = out_v @ o_r" "M = M_r"
    using "2.prems"(4) sv Mv sr unfolding steps_Cons by (auto simp: split_beta)
  have pinh: "pinned_dn dn obs" and pint: "pinned_ins dn obs is" using "2.prems"(6) by simp_all
  note IH = 2(1)[OF conjI[OF wf' max''] vis vts sr "2.prems"(5) pint]
  from IH have ann_r: "announced o_r \<union> since_set dn obs I
      = since_set (final_dn dn is) (obs_after obs is) I" by blast
  from IH have leg_r: "valid_outputs (since_set dn obs I)
      (length (sane_union (attrs 1) (attrs 2))) o_r" by blast
  from IH obtain bi'' ss'' where Mr_eq: "M_r = neg_since_op (final_dn dn is) proj I
        (obs_after obs is) attrs bi'' ss''"
    and wf_i: "rwf_negi_gc Temporal.Past
        (min (hull_of (final_dn dn is 1)) (hull_of (final_dn dn is 2)) - 1) (final_dn dn is)
        ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
        ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
        \<alpha> \<beta> proj I (obs_after obs is) attrs bi'' ss''"
    and sm_i: "sats_maximal proj (absent (set_of (final_dn dn is 1))
        ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})) ss''"
    and val_i: "{(w, m). oVal m w \<in> set o_r}
        = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
          (RNEGSINCE I (obs_after obs is) attrs (set_of (final_dn dn is 1))
             ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
             ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
           - RNEGSINCE I obs attrs (set_of (dn 1))
               (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
               (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>))"
    and mono_i: "RNEGSINCE I obs attrs (set_of (dn 1))
             (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
             (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)
        \<subseteq> RNEGSINCE I (obs_after obs is) attrs (set_of (final_dn dn is 1))
             ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
             ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})"
    by blast
  have union\<alpha>: "ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (Val k i v # is)}
              = (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is}"
    by (cases "k = 1") auto
  have union\<beta>: "ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set (Val k i v # is)}
              = (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is}"
    by (cases "k = 1") (auto dest!: not1_2_eq_2)
  text \<open>The one place the two channels differ in this case: a beta verdict GROWS the verdict set
    monotonically, an alpha verdict leaves it EQUAL.  Both give the containment the telescope needs,
    but by different lemmas.\<close>
  have BsubA: "RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
             \<subseteq> RNEGSINCE I obs attrs (set_of (dn 1))
                  (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                  (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)"
  proof (cases "k = 1")
    case True
    have n1: "i \<notin> set_of (dn 1)" using ncset True by simp
    have "RNEGSINCE I obs attrs (set_of (dn 1)) (insert (v, i) ooov\<alpha>) ooov\<beta>
        = RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>"
      by (rule RNEGSINCE_alpha_fresh_eq[OF n1])
    thus ?thesis using True by simp
  next
    case False
    have sb: "ooov\<beta> \<subseteq> insert (v, i) ooov\<beta>" by blast
    have "RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
        \<subseteq> RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> (insert (v, i) ooov\<beta>)"
      by (rule RNEGSINCE_mono_B[OF sb])
    thus ?thesis using False by simp
  qed
  have deltaeq: "(if k = 1
                  then RNEGSINCE I obs attrs (set_of (dn 1)) (insert (v, i) ooov\<alpha>) ooov\<beta>
                       - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
                  else RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> (insert (v, i) ooov\<beta>)
                       - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)
                = RNEGSINCE I obs attrs (set_of (dn 1))
                    (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                    (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)
                  - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>"
    by (cases "k = 1") auto
  have valout_v: "{(w, m). oVal m w \<in> set out_v}
      = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
        (RNEGSINCE I obs attrs (set_of (dn 1))
           (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
           (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)
         - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
    unfolding outv deltaeq by (fastforce simp: image_iff split: prod.splits)
  have allv_v: "\<forall>x \<in> set out_v. \<exists>j w.
      x = oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)"
    using outv by (auto simp: image_iff split: prod.splits)
  have telescope: "{(w, m). oVal m w \<in> set out}
      = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
        (RNEGSINCE I (obs_after obs is) attrs (set_of (final_dn dn is 1))
           ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
           ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
         - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
  proof -
    have un: "(RNEGSINCE I obs attrs (set_of (dn 1))
                 (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                 (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)
               - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)
            \<union> (RNEGSINCE I (obs_after obs is) attrs (set_of (final_dn dn is 1))
                 ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
                 ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
               - RNEGSINCE I obs attrs (set_of (dn 1))
                   (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                   (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>))
            = RNEGSINCE I (obs_after obs is) attrs (set_of (final_dn dn is 1))
                 ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
                 ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
              - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>"
      using BsubA mono_i by blast
    have "{(w, m). oVal m w \<in> set out}
        = {(w, m). oVal m w \<in> set out_v} \<union> {(w, m). oVal m w \<in> set o_r}"
      unfolding outM(1) by auto
    also have "\<dots> = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
        ((RNEGSINCE I obs attrs (set_of (dn 1))
            (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
            (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)
          - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)
         \<union> (RNEGSINCE I (obs_after obs is) attrs (set_of (final_dn dn is 1))
              ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
              ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
            - RNEGSINCE I obs attrs (set_of (dn 1))
                (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)))"
      by (simp only: valout_v val_i image_Un)
    finally show ?thesis unfolding un .
  qed
  text \<open>Inherited verbatim from \<open>since_op_steps\<close>  (Since.thy): the channel test
    \<open>if k = 1 then \<dots> else \<dots>\<close> sits in several argument positions of
    \<open>RNEGSINCE\<close> and \<open>rwf_negi_gc\<close> here, and the simplifier splits every one of them,
    duplicating the whole term each time.  The cure is to remove the search: reduce the goal ONCE
    with the two union equations, then hand over facts that already match, by \<open>rule\<close>.\<close>
  have dnfin: "final_dn dn (Val k i v # is) = final_dn dn is" by simp
  have obsaf: "obs_after obs (Val k i v # is) = obs_after obs is" by simp
  text \<open>\<^bold>\<open>The fact branch announces nothing and freezes nothing out.\<close>  Neither
    \<open>dn\<close> nor \<open>obs\<close> moves, so \<^const>\<open>since_set\<close> is unchanged and the
    whole completion obligation is the tail's.  What the branch owes is FRESHNESS, and the alpha
    channel owes even less than that: its verdict delta is EMPTY, so there is no token to be fresh.
    On the beta channel the argument is Since's, cited through
    \<open>RNEGSINCE_eq_SINCE\<close> at the absence set -- a new cell must use the arriving tuple at
    its WITNESS, and that position is \<^const>\<open>covered\<close> on channel 2 at a completed
    time-point while a legal \<^const>\<open>Val\<close> lands only where the channel is uncovered.\<close>
  have annv: "announced out_v = {}" by (rule announced_oVal_shape[OF allv_v])
  have freshv: "j \<notin> since_set dn obs I" if oj: "oVal j u \<in> set out_v" for j u
  proof
    assume "j \<in> since_set dn obs I"
    hence ok: "since_ok dn obs I j" unfolding since_set_def by simp
    from oj outv obtain w where
      wD: "(w, j) \<in> (if k = 1
              then RNEGSINCE I obs attrs (set_of (dn 1)) (insert (v, i) ooov\<alpha>) ooov\<beta>
                   - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
              else RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> (insert (v, i) ooov\<beta>)
                   - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
      by (auto simp: image_iff split: prod.splits)
    show False
    proof (cases "k = 1")
      case True
      have n1: "i \<notin> set_of (dn 1)" using ncset True by simp
      have eqa: "RNEGSINCE I obs attrs (set_of (dn 1)) (insert (v, i) ooov\<alpha>) ooov\<beta>
               = RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>"
        by (rule RNEGSINCE_alpha_fresh_eq[OF n1])
      show ?thesis using wD True unfolding eqa by simp
    next
      case False
      hence k2: "k = 2" by (rule not1_2_eq_2)
      have nc2: "\<not> covered (dn 2) i" using nc k2 by simp
      have n1: "(w, j) \<in> SINCE I obs attrs (absent (set_of (dn 1)) ooov\<alpha>)
                             (insert (v, i) ooov\<beta>)"
        using wD False by (simp add: RNEGSINCE_eq_SINCE)
      have n2: "(w, j) \<notin> SINCE I obs attrs (absent (set_of (dn 1)) ooov\<alpha>) ooov\<beta>"
        using wD False by (simp add: RNEGSINCE_eq_SINCE)
      show ?thesis by (rule since_ok_frozen_beta[OF ok wfobs2 nc2 n1 n2])
    qed
  qed
  have lenv: "length u = length (sane_union (attrs 1) (attrs 2))"
    if oj: "oVal j u \<in> set out_v" for j u
  proof -
    obtain j' w where "oVal j u = oVal j' (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)"
      using allv_v oj by blast
    thus ?thesis by simp
  qed
  have novs: "oCmp lo' hi' \<notin> set out_v" for lo' hi' using allv_v by force
  have valsc: "\<And>j u. oVal j u \<in> set out_v \<Longrightarrow>
      j \<notin> since_set dn obs I \<and> length u = length (sane_union (attrs 1) (attrs 2))"
    using freshv lenv by blast
  show ?case
    unfolding union\<alpha> union\<beta> dnfin obsaf
  proof (intro conjI)
    have annout: "announced out = announced o_r" unfolding outM(1) using annv by simp
    show "announced out \<union> since_set dn obs I = since_set (final_dn dn is) (obs_after obs is) I"
      unfolding annout by (rule ann_r)
    show "valid_outputs (since_set dn obs I) (length (sane_union (attrs 1) (attrs 2))) out"
      unfolding outM(1) by (rule valid_outputs_Val_block[OF leg_r valsc novs])
    show "\<exists>back_index' sats_seqs'.
       M = neg_since_op (final_dn dn is) proj I (obs_after obs is) attrs back_index' sats_seqs' \<and>
       rwf_negi_gc Temporal.Past
         (min (hull_of (final_dn dn is 1)) (hull_of (final_dn dn is 2)) - 1) (final_dn dn is)
         ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
         ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
         \<alpha> \<beta> proj I (obs_after obs is) attrs back_index' sats_seqs' \<and>
       sats_maximal proj (absent (set_of (final_dn dn is 1))
         ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is}))
         sats_seqs' \<and>
       {(w, m). oVal m w \<in> set out}
         = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
           (RNEGSINCE I (obs_after obs is) attrs (set_of (final_dn dn is 1))
              ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
              ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
            - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>) \<and>
       RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
         \<subseteq> RNEGSINCE I (obs_after obs is) attrs (set_of (final_dn dn is 1))
              ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
              ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})"
    proof (intro exI[where x=bi''] exI[where x=ss''] conjI)
      show "M = neg_since_op (final_dn dn is) proj I (obs_after obs is) attrs bi'' ss''"
        unfolding outM(2) by (rule Mr_eq)
      show "rwf_negi_gc Temporal.Past
         (min (hull_of (final_dn dn is 1)) (hull_of (final_dn dn is 2)) - 1) (final_dn dn is)
         ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
         ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
         \<alpha> \<beta> proj I (obs_after obs is) attrs bi'' ss''"
        by (rule wf_i)
      show "sats_maximal proj (absent (set_of (final_dn dn is 1))
         ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})) ss''"
        by (rule sm_i)
      show "{(w, m). oVal m w \<in> set out}
         = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
           (RNEGSINCE I (obs_after obs is) attrs (set_of (final_dn dn is 1))
              ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
              ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
            - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
        by (rule telescope)
      show "RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
         \<subseteq> RNEGSINCE I (obs_after obs is) attrs (set_of (final_dn dn is 1))
              ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
              ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})"
        by (rule subset_trans[OF BsubA mono_i])
    qed
  qed
next
  case (3 dn attrs tp t "is")
  define obs' where "obs' = insert_into_obsseq tp t obs"
  have wf3: "rwf_negi_gc Temporal.Past (min (hull_of (dn 1)) (hull_of (dn 2)) - 1) dn
      ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs" using "3.prems"(1) by simp
  have sm3: "sats_maximal proj (absent (set_of (dn 1)) ooov\<alpha>) sats_seqs" using "3.prems"(1) by simp
  from wf3[unfolded rwf_negi_gc_def] have wfobs: "wf_obs_seq obs" by blast
  from "3.prems"(2) have vis: "valid_inputs dn attrs is" by simp
  from "3.prems"(3) have notlit: "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
    and tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> t"
    and tshi: "enat t \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    and vts': "valid_ts obs' is" by (simp_all add: obs'_def)
  have tpc: "min (hull_of (dn 1)) (hull_of (dn 2)) \<le> tp"
  proof (rule ccontr)
    assume "\<not> min (hull_of (dn 1)) (hull_of (dn 2)) \<le> tp"
    hence "tp < hull_of (dn 1)" by simp
    hence "covered (dn 1) tp" by (rule covered_hull)
    hence "tp \<in> set_of (dn 1) \<union> set_of (dn 2)" unfolding covered_def by blast
    then obtain u where fu: "find (inside_tp tp) obs = Some (Literal tp u)"
      using "3.prems"(7) by blast
    have "obs ! (find_index_obs tp compare_tp obs) = Literal tp u"
      using fu wf_obs_seq_find[OF wfobs, of tp] find_index_obs_cover[OF wfobs, of tp] by simp
    thus False using notlit by blast
  qed

  have exany: "\<And>j. j < min (hull_of (dn 1)) (hull_of (dn 2)) \<Longrightarrow>
      snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
    by (rule Until.compl_imp_exact[OF "3.prems"(5)])
  have exJ: "\<And>j. j < min (hull_of (dn 1)) (hull_of (dn 2)) - 1 \<Longrightarrow>
      snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
  proof -
    fix j assume "j < min (hull_of (dn 1)) (hull_of (dn 2)) - 1"
    hence "j < min (hull_of (dn 1)) (hull_of (dn 2))" by (rule order_less_le_trans[OF _ diff_le_self])
    thus "snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))" by (rule exany)
  qed
  have exFr: "0 < min (hull_of (dn 1)) (hull_of (dn 2)) - 1 \<Longrightarrow>
      snd (approximate_ts (min (hull_of (dn 1)) (hull_of (dn 2)) - 1) obs)
      = enat (fst (approximate_ts (min (hull_of (dn 1)) (hull_of (dn 2)) - 1) obs))"
    using exany diff_one_less_self by blast
  obtain out_t M_t where sv: "step (neg_since_op dn proj I obs attrs back_index sats_seqs) (TS tp t)
      = (out_t, M_t)" by fastforce
  from neg_since_op_step_TS_max[OF wf3 sm3 obs'_def notlit tslo tshi exJ exFr sv]
  obtain bi_t ss_t vals_t where Mt: "M_t = neg_since_op dn proj I obs' attrs bi_t ss_t"
    and wf': "rwf_negi_gc Temporal.Past (min (hull_of (dn 1)) (hull_of (dn 2)) - 1) dn
        ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs' attrs bi_t ss_t"
    and sm_t: "sats_maximal proj (absent (set_of (dn 1)) ooov\<alpha>) ss_t"
    and outdec: "out_t = vals_t @ range_claim (newly_since dn obs dn obs' I)"
    and outt: "set vals_t = (\<lambda>(w, j). oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) `
        (RNEGSINCE I obs' attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
         - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
    by blast
  text \<open>Unlike \<open>since_op_step_TS\<close>, the negated TS step does not hand back the literal
    coverage at the new observation sequence, so it is derived here.  A timestamp may only land at or
    above the joint floor, and a point strictly below the floor already carries a literal, so
    \<open>insert_preserves_lit_cover\<close> applies; its \<open>tp \<noteq> 0\<close> side condition is free,
    since \<open>tp = 0\<close> forces the floor to 0 and the claim becomes vacuous.\<close>
  have complTS: "\<forall>p < min (hull_of (dn 1)) (hull_of (dn 2)).
      \<exists>u. find (inside_tp p) obs' = Some (Literal p u)"
  proof (cases "tp = 0")
    case True
    have "min (hull_of (dn 1)) (hull_of (dn 2)) = 0" using tpc True by simp
    thus ?thesis by simp
  next
    case False
    show ?thesis
    proof (intro allI impI)
      fix p assume pm: "p < min (hull_of (dn 1)) (hull_of (dn 2))"
      then obtain u where lit: "find (inside_tp p) obs = Some (Literal p u)"
        using "3.prems"(5) by blast
      have "find (inside_tp p) obs' = Some (Literal p u)"
        unfolding obs'_def by (rule insert_preserves_lit_cover[OF wfobs notlit tslo tshi False lit])
      thus "\<exists>u. find (inside_tp p) obs' = Some (Literal p u)" by blast
    qed
  qed
  obtain o_r M_r where sr: "steps (neg_since_op dn proj I obs' attrs bi_t ss_t) is = (o_r, M_r)"
    by fastforce
  have outM: "out = out_t @ o_r" "M = M_r"
    using "3.prems"(4) sv Mt sr unfolding steps_Cons by (auto simp: split_beta)
  have pinh: "pinned_dn dn obs" and pint: "pinned_ins dn obs' is"
    using "3.prems"(6) by (simp_all add: obs'_def)
  text \<open>A literal already standing at a decided time-point survives the insertion, whatever
    time-point the new stamp lands on, so the set-form coverage carries over verbatim.\<close>
  have complS': "\<forall>p \<in> set_of (dn 1) \<union> set_of (dn 2). \<exists>u. find (inside_tp p) obs' = Some (Literal p u)"
  proof
    fix p assume "p \<in> set_of (dn 1) \<union> set_of (dn 2)"
    then obtain u where lp: "find (inside_tp p) obs = Some (Literal p u)"
      using "3.prems"(7) by blast
    have "find (inside_tp p) obs' = Some (Literal p u)"
      unfolding obs'_def by (rule insert_preserves_lit_cover_gen[OF wfobs notlit tslo tshi lp])
    thus "\<exists>u. find (inside_tp p) obs' = Some (Literal p u)" by blast
  qed
  note IH = 3(1)[OF conjI[OF wf' sm_t] vis vts' sr complTS pint complS']
  from IH have ann_r: "announced o_r \<union> since_set dn obs' I
      = since_set (final_dn dn is) (obs_after obs' is) I" by blast
  from IH have leg_r: "valid_outputs (since_set dn obs' I)
      (length (sane_union (attrs 1) (attrs 2))) o_r" by blast
  from IH obtain bi'' ss'' where Mr_eq: "M_r = neg_since_op (final_dn dn is) proj I
        (obs_after obs' is) attrs bi'' ss''"
    and wf_i: "rwf_negi_gc Temporal.Past
        (min (hull_of (final_dn dn is 1)) (hull_of (final_dn dn is 2)) - 1) (final_dn dn is)
        (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
        \<alpha> \<beta> proj I (obs_after obs' is) attrs bi'' ss''"
    and sm_i: "sats_maximal proj (absent (set_of (final_dn dn is 1))
        (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})) ss''"
    and val_i: "{(w, m). oVal m w \<in> set o_r}
        = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
          (RNEGSINCE I (obs_after obs' is) attrs (set_of (final_dn dn is 1))
             (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
           - RNEGSINCE I obs' attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
    and mono_i: "RNEGSINCE I obs' attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
        \<subseteq> RNEGSINCE I (obs_after obs' is) attrs (set_of (final_dn dn is 1))
             (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})"
    by blast
  text \<open>Observation monotonicity of the negated verdict set is the positive one at the absence
    set, because \<open>RNEGSINCE_eq_SINCE\<close> makes the absence set an ordinary alpha channel and the
    absence set does not depend on \<open>obs\<close>.\<close>
  have BsubA: "RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
             \<subseteq> RNEGSINCE I obs' attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>"
    unfolding RNEGSINCE_eq_SINCE obs'_def by (rule SINCE_obs_mono[OF wfobs notlit tslo tshi])
  have valset: "{(w, m). Val 1 m w \<in> set (TS tp t # is)} = {(w, m). Val 1 m w \<in> set is}"
               "{(w, m). Val 2 m w \<in> set (TS tp t # is)} = {(w, m). Val 2 m w \<in> set is}" by auto
  have dnfin: "final_dn dn (TS tp t # is) = final_dn dn is" by simp
  have obsafter: "obs_after obs (TS tp t # is) = obs_after obs' is" by (simp add: obs'_def)
  have oval_t: "{(w, m). oVal m w \<in> set out_t} = {(w, m). oVal m w \<in> set vals_t}"
    unfolding outdec using no_oVal_range_claim by auto
  have valout_t: "{(w, m). oVal m w \<in> set out_t}
      = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
        (RNEGSINCE I obs' attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
         - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
    unfolding oval_t outt by (fastforce simp: image_iff split: prod.splits)
  have allv_t: "\<forall>x \<in> set vals_t. \<exists>j w.
      x = oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)"
    using outt by (auto simp: image_iff split: prod.splits)
  have telescope: "{(w, m). oVal m w \<in> set out}
      = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
        (RNEGSINCE I (obs_after obs' is) attrs (set_of (final_dn dn is 1))
           (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
         - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
  proof -
    have un: "(RNEGSINCE I obs' attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
               - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)
            \<union> (RNEGSINCE I (obs_after obs' is) attrs (set_of (final_dn dn is 1))
                 (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                 (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
               - RNEGSINCE I obs' attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)
            = RNEGSINCE I (obs_after obs' is) attrs (set_of (final_dn dn is 1))
                 (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                 (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
              - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>"
      using BsubA mono_i by blast
    have "{(w, m). oVal m w \<in> set out}
        = {(w, m). oVal m w \<in> set out_t} \<union> {(w, m). oVal m w \<in> set o_r}"
      unfolding outM(1) by auto
    also have "\<dots> = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
        ((RNEGSINCE I obs' attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
          - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)
         \<union> (RNEGSINCE I (obs_after obs' is) attrs (set_of (final_dn dn is 1))
              (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
              (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
            - RNEGSINCE I obs' attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>))"
      by (simp only: valout_t val_i image_Un)
    finally show ?thesis unfolding un .
  qed
  text \<open>\<^bold>\<open>A timestamp is a COMPLETION event here too.\<close>  It narrows every admissible
    box, so \<^const>\<open>tp_fails\<close> can only become more true, live candidates are retired and
    the completed set grows.  The verdicts it releases go out FIRST and the claim last, and the
    freshness of those verdicts against the OLD completed set is the pinnedness argument, cited from
    the positive track at the absence set: at an already completed time-point both the point and each
    of its live candidates are dated, so the window test was decided before the timestamp arrived and
    the cell was already there.\<close>
  have narrow: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                   \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
    unfolding obs'_def by (rule approximate_ts_insert_narrow[OF wfobs notlit tslo tshi])
  have wfobs': "wf_obs_seq obs'"
    unfolding obs'_def by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have monoS: "since_set dn obs I \<subseteq> since_set dn obs' I" by (rule since_set_mono_obs[OF narrow])
  have annt: "announced out_t = newly_since dn obs dn obs' I"
    unfolding outdec announced_append announced_oVal_shape[OF allv_t]
      announced_range_claim[OF newly_since_finite] by simp
  have step1: "announced out_t \<union> since_set dn obs I = since_set dn obs' I"
    unfolding annt by (rule newly_since_union[OF monoS])
  have fresht: "j \<notin> since_set dn obs I" if oj: "oVal j u \<in> set vals_t" for j u
  proof
    assume "j \<in> since_set dn obs I"
    hence ok: "since_ok dn obs I j" unfolding since_set_def by simp
    from oj outt obtain w where
      wD: "(w, j) \<in> RNEGSINCE I obs' attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
                    - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>"
      by (auto simp: image_iff split: prod.splits)
    have n1: "(w, j) \<in> SINCE I obs' attrs (absent (set_of (dn 1)) ooov\<alpha>) ooov\<beta>"
      using wD by (simp add: RNEGSINCE_eq_SINCE)
    have n2: "(w, j) \<notin> SINCE I obs attrs (absent (set_of (dn 1)) ooov\<alpha>) ooov\<beta>"
      using wD by (simp add: RNEGSINCE_eq_SINCE)
    show False by (rule since_ok_frozen_TS[OF wfobs' narrow pinh ok n1 n2])
  qed
  have lent: "length u = length (sane_union (attrs 1) (attrs 2))"
    if oj: "oVal j u \<in> set vals_t" for j u
  proof -
    obtain j' w where "oVal j u = oVal j' (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)"
      using allv_t oj by blast
    thus ?thesis by simp
  qed
  have novt: "oCmp lo' hi' \<notin> set vals_t" for lo' hi' using allv_t by force
  have valsct: "\<And>j u. oVal j u \<in> set vals_t \<Longrightarrow>
      j \<notin> since_set dn obs I \<and> length u = length (sane_union (attrs 1) (attrs 2))"
    using fresht lent by blast
  show ?case
    unfolding valset dnfin obsafter
  proof (intro conjI)
    show "announced out \<union> since_set dn obs I = since_set (final_dn dn is) (obs_after obs' is) I"
    proof -
      have "announced out \<union> since_set dn obs I
          = announced o_r \<union> (announced out_t \<union> since_set dn obs I)"
        unfolding outM(1) by auto
      also have "\<dots> = announced o_r \<union> since_set dn obs' I" unfolding step1 ..
      also have "\<dots> = since_set (final_dn dn is) (obs_after obs' is) I" by (rule ann_r)
      finally show ?thesis .
    qed
    show "valid_outputs (since_set dn obs I) (length (sane_union (attrs 1) (attrs 2))) out"
    proof -
      have eqU: "since_set dn obs I \<union> newly_since dn obs dn obs' I = since_set dn obs' I"
        using newly_since_union[OF monoS] by blast
      have r1: "valid_outputs (since_set dn obs I \<union> newly_since dn obs dn obs' I)
                  (length (sane_union (attrs 1) (attrs 2))) o_r"
        unfolding eqU by (rule leg_r)
      have r2: "valid_outputs (since_set dn obs I) (length (sane_union (attrs 1) (attrs 2)))
                  (range_claim (newly_since dn obs dn obs' I) @ o_r)"
        by (rule range_claim_legal[OF newly_since_finite newly_since_fresh r1])
      have "valid_outputs (since_set dn obs I) (length (sane_union (attrs 1) (attrs 2)))
              (vals_t @ (range_claim (newly_since dn obs dn obs' I) @ o_r))"
        by (rule valid_outputs_Val_block[OF r2 valsct novt])
      thus ?thesis unfolding outM(1) outdec by simp
    qed
    show "\<exists>back_index' sats_seqs'.
       M = neg_since_op (final_dn dn is) proj I (obs_after obs' is) attrs back_index' sats_seqs' \<and>
       rwf_negi_gc Temporal.Past
         (min (hull_of (final_dn dn is 1)) (hull_of (final_dn dn is 2)) - 1) (final_dn dn is)
         (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
         \<alpha> \<beta> proj I (obs_after obs' is) attrs back_index' sats_seqs' \<and>
       sats_maximal proj (absent (set_of (final_dn dn is 1))
         (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})) sats_seqs' \<and>
       {(w, m). oVal m w \<in> set out}
         = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
           (RNEGSINCE I (obs_after obs' is) attrs (set_of (final_dn dn is 1))
              (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
            - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>) \<and>
       RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
         \<subseteq> RNEGSINCE I (obs_after obs' is) attrs (set_of (final_dn dn is 1))
              (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})"
    proof (intro exI[where x=bi''] exI[where x=ss''] conjI)
      show "M = neg_since_op (final_dn dn is) proj I (obs_after obs' is) attrs bi'' ss''"
        unfolding outM(2) by (rule Mr_eq)
      show "rwf_negi_gc Temporal.Past
         (min (hull_of (final_dn dn is 1)) (hull_of (final_dn dn is 2)) - 1) (final_dn dn is)
         (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
         \<alpha> \<beta> proj I (obs_after obs' is) attrs bi'' ss''"
        by (rule wf_i)
      show "sats_maximal proj (absent (set_of (final_dn dn is 1))
         (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})) ss''"
        by (rule sm_i)
      show "{(w, m). oVal m w \<in> set out}
         = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
           (RNEGSINCE I (obs_after obs' is) attrs (set_of (final_dn dn is 1))
              (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
            - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
        by (rule telescope)
      show "RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
         \<subseteq> RNEGSINCE I (obs_after obs' is) attrs (set_of (final_dn dn is 1))
              (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})"
        by (rule subset_trans[OF BsubA mono_i])
    qed
  qed
next
  case (4 dn attrs k lo hi "is")
  let ?dn2 = "dn(k := tps_insert_range lo hi (dn k))"
  have wf4: "rwf_negi_gc Temporal.Past (min (hull_of (dn 1)) (hull_of (dn 2)) - 1) dn
      ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs" using "4.prems"(1) by simp
  have sm4: "sats_maximal proj (absent (set_of (dn 1)) ooov\<alpha>) sats_seqs" using "4.prems"(1) by simp
  from wf4[unfolded rwf_negi_gc_def] have wfobs4: "wf_obs_seq obs" by blast
  from "4.prems"(2) have vis: "valid_inputs ?dn2 attrs is" by simp
  from "4.prems"(3) have rnglit: "\<forall>p \<in> {lo ..< hi}.
      \<exists>u. find (inside_tp p) obs = Some (Literal p u)" and vts': "valid_ts obs is" by simp_all
  have exany: "\<And>j. j < min (hull_of (dn 1)) (hull_of (dn 2)) \<Longrightarrow>
      snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
    by (rule Until.compl_imp_exact[OF "4.prems"(5)])
  have exFr: "0 < min (hull_of (dn 1)) (hull_of (dn 2)) - 1 \<Longrightarrow>
      snd (approximate_ts (min (hull_of (dn 1)) (hull_of (dn 2)) - 1) obs)
      = enat (fst (approximate_ts (min (hull_of (dn 1)) (hull_of (dn 2)) - 1) obs))"
    using exany diff_one_less_self by blast
  text \<open>Verbatim from \<open>since_op_steps\<close>: the floor after the claim is at or below the floor
    of the channel the claim touched, so the literal coverage demanded by \<open>valid_ts\<close> covers
    it.  This is the hypothesis the recursive call needs.\<close>
  have le: "min (hull_of (?dn2 1)) (hull_of (?dn2 2)) \<le> hull_of (tps_insert_range lo hi (dn k))"
  proof (cases "k = 1")
    case True
    have b1: "min (hull_of (?dn2 1)) (hull_of (?dn2 2)) \<le> hull_of (?dn2 1)" by (rule min.cobounded1)
    have e1: "hull_of (?dn2 1) = hull_of (tps_insert_range lo hi (dn k))" using True by simp
    show ?thesis using b1 e1 by simp
  next
    case False
    hence k2: "k = 2" by (rule not1_2_eq_2)
    have b2: "min (hull_of (?dn2 1)) (hull_of (?dn2 2)) \<le> hull_of (?dn2 2)" by (rule min.cobounded2)
    have e2: "hull_of (?dn2 2) = hull_of (tps_insert_range lo hi (dn k))" using k2 by simp
    show ?thesis using b2 e2 by simp
  qed
  have complC: "\<forall>p < min (hull_of (?dn2 1)) (hull_of (?dn2 2)).
      \<exists>u. find (inside_tp p) obs = Some (Literal p u)"
  proof (intro allI impI)
    fix p assume pm: "p < min (hull_of (?dn2 1)) (hull_of (?dn2 2))"
    have "p < hull_of (tps_insert_range lo hi (dn k))" using pm le by linarith
    thus "\<exists>u. find (inside_tp p) obs = Some (Literal p u)" using hulllit by blast
  qed
  have dnfin: "final_dn dn (Cmp k lo hi # is) = final_dn ?dn2 is" by simp
  have valset: "{(w, m). Val 1 m w \<in> set (Cmp k lo hi # is)} = {(w, m). Val 1 m w \<in> set is}"
               "{(w, m). Val 2 m w \<in> set (Cmp k lo hi # is)} = {(w, m). Val 2 m w \<in> set is}" by auto
  have obsafter: "obs_after obs (Cmp k lo hi # is) = obs_after obs is" by simp
  have pinh: "pinned_dn dn obs" and pint: "pinned_ins ?dn2 obs is" using "4.prems"(6) by simp_all
  text \<open>The claim grows one channel's completed set and leaves the other alone, so the completed
    set of the whole operator only grows.  Both subcases need it, and it is the SAME fact in both:
    \<^const>\<open>since_ok\<close> is monotone in each channel separately, and the claim's channel is
    the only one that moves.\<close>
  have monoS: "since_set dn obs I \<subseteq> since_set ?dn2 obs I"
    by (rule since_set_mono_dn[OF set_of_fun_upd_mono set_of_fun_upd_mono])
  have eqU: "since_set dn obs I \<union> newly_since dn obs ?dn2 obs I = since_set ?dn2 obs I"
    using newly_since_union[OF monoS] by blast
  obtain out_c M_c where sc: "step (neg_since_op dn proj I obs attrs back_index sats_seqs)
      (Cmp k lo hi) = (out_c, M_c)" by fastforce
  text \<open>\<^bold>\<open>The channel split.\<close>  A claim on the ALPHA channel widens the absence set and is
    the operator's only emitting completion; a claim on the beta channel only collects.  The two
    subcases use two different step lemmas, and only the first has a non-empty delta to telescope.\<close>
  show ?case
  proof (cases "k = 1")
    case True
    have dn'eq: "?dn2 = dn(1 := tps_insert_range lo hi (dn 1))" using True by simp
    have sc1: "step (neg_since_op dn proj I obs attrs back_index sats_seqs) (Cmp 1 lo hi)
             = (out_c, M_c)" using sc True by simp
    from neg_since_op_step_Cmp_max[OF wf4 sm4 dn'eq exFr sc1]
    obtain bi_c ss_c vals_c where Mc: "M_c = neg_since_op ?dn2 proj I obs attrs bi_c ss_c"
      and wfc: "rwf_negi_gc Temporal.Past (min (hull_of (?dn2 1)) (hull_of (?dn2 2)) - 1) ?dn2
          ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs bi_c ss_c"
      and smc: "sats_maximal proj (absent (set_of (?dn2 1)) ooov\<alpha>) ss_c"
      and outdec: "out_c = vals_c @ range_claim (newly_since dn obs ?dn2 obs I)"
      and outc: "set vals_c
          = (\<lambda>(w, j). oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) `
            (RNEGSINCE I obs attrs (set_of (?dn2 1)) ooov\<alpha> ooov\<beta>
             - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
      by blast
    obtain o_r M_r where sr: "steps (neg_since_op ?dn2 proj I obs attrs bi_c ss_c) is = (o_r, M_r)"
      by fastforce
    have outM: "out = out_c @ o_r" "M = M_r"
      using "4.prems"(4) sc Mc sr unfolding steps_Cons by (auto simp: split_beta)
    note IH = 4(1)[OF conjI[OF wfc smc] vis vts' sr complC pint complS']
    from IH have ann_r: "announced o_r \<union> since_set ?dn2 obs I
        = since_set (final_dn ?dn2 is) (obs_after obs is) I" by blast
    from IH have leg_r: "valid_outputs (since_set ?dn2 obs I)
        (length (sane_union (attrs 1) (attrs 2))) o_r" by blast
    from IH obtain bi'' ss'' where Mr_eq: "M_r = neg_since_op (final_dn ?dn2 is) proj I
          (obs_after obs is) attrs bi'' ss''"
      and wf_i: "rwf_negi_gc Temporal.Past
          (min (hull_of (final_dn ?dn2 is 1)) (hull_of (final_dn ?dn2 is 2)) - 1)
          (final_dn ?dn2 is)
          (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
          \<alpha> \<beta> proj I (obs_after obs is) attrs bi'' ss''"
      and sm_i: "sats_maximal proj (absent (set_of (final_dn ?dn2 is 1))
          (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})) ss''"
      and val_i: "{(w, m). oVal m w \<in> set o_r}
          = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
            (RNEGSINCE I (obs_after obs is) attrs (set_of (final_dn ?dn2 is 1))
               (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
               (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
             - RNEGSINCE I obs attrs (set_of (?dn2 1)) ooov\<alpha> ooov\<beta>)"
      and mono_i: "RNEGSINCE I obs attrs (set_of (?dn2 1)) ooov\<alpha> ooov\<beta>
          \<subseteq> RNEGSINCE I (obs_after obs is) attrs (set_of (final_dn ?dn2 is 1))
               (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
               (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})"
      by blast
    have sub: "set_of (dn 1) \<subseteq> set_of (?dn2 1)" unfolding dn'eq by simp
    have BsubA: "RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
               \<subseteq> RNEGSINCE I obs attrs (set_of (?dn2 1)) ooov\<alpha> ooov\<beta>"
      by (rule RNEGSINCE_mono_D[OF sub])
    have oval_c: "{(w, m). oVal m w \<in> set out_c} = {(w, m). oVal m w \<in> set vals_c}"
      unfolding outdec using no_oVal_range_claim by auto
    have valout_c: "{(w, m). oVal m w \<in> set out_c}
        = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
          (RNEGSINCE I obs attrs (set_of (?dn2 1)) ooov\<alpha> ooov\<beta>
           - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
      unfolding oval_c outc by (fastforce simp: image_iff split: prod.splits)
    have allv_c: "\<forall>x \<in> set vals_c. \<exists>j w.
        x = oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)"
      using outc by (auto simp: image_iff split: prod.splits)
    have telescope: "{(w, m). oVal m w \<in> set out}
        = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
          (RNEGSINCE I (obs_after obs is) attrs (set_of (final_dn ?dn2 is 1))
             (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
             (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
           - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
    proof -
      have un: "(RNEGSINCE I obs attrs (set_of (?dn2 1)) ooov\<alpha> ooov\<beta>
                 - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)
              \<union> (RNEGSINCE I (obs_after obs is) attrs (set_of (final_dn ?dn2 is 1))
                   (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                   (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
                 - RNEGSINCE I obs attrs (set_of (?dn2 1)) ooov\<alpha> ooov\<beta>)
              = RNEGSINCE I (obs_after obs is) attrs (set_of (final_dn ?dn2 is 1))
                   (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                   (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
                - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>"
        using BsubA mono_i by blast
      have "{(w, m). oVal m w \<in> set out}
          = {(w, m). oVal m w \<in> set out_c} \<union> {(w, m). oVal m w \<in> set o_r}"
        unfolding outM(1) by auto
      also have "\<dots> = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
          ((RNEGSINCE I obs attrs (set_of (?dn2 1)) ooov\<alpha> ooov\<beta>
            - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)
           \<union> (RNEGSINCE I (obs_after obs is) attrs (set_of (final_dn ?dn2 is 1))
                (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
              - RNEGSINCE I obs attrs (set_of (?dn2 1)) ooov\<alpha> ooov\<beta>))"
        by (simp only: valout_c val_i image_Un)
      finally show ?thesis unfolding un .
    qed
    text \<open>\<^bold>\<open>The tight case of the whole slice.\<close>  ONE alpha claim can settle a window
      point -- making the negated verdict at \<open>i\<close> derivable for the first time -- and, in the
      same step, discharge the last window obligation of \<open>i\<close> itself.  So a verdict and the
      claim that covers it are emitted TOGETHER, and \<^const>\<open>valid_outputs\<close> reads the
      verdict against the PRE-claim set.  The freshness obligation is therefore not vacuous, and it is
      the one with no positive ancestor: the alpha argument moves from
      \<open>absent (set_of (dn 1)) ooov\<alpha>\<close> to \<open>absent (set_of (?dn2 1)) ooov\<alpha>\<close>,
      and the two agree on every \<^const>\<open>covered\<close> point, which is exactly where an already
      completed time-point's live window lies.\<close>
    have down: "(u, l) \<in> absent (set_of (dn 1)) ooov\<alpha>"
      if c: "covered (dn 1) l" and m2: "(u, l) \<in> absent (set_of (?dn2 1)) ooov\<alpha>" for u l
    proof -
      have lin: "l \<in> set_of (dn 1)" using c unfolding covered_def .
      have nA: "(u, l) \<notin> ooov\<alpha>" using m2 by simp
      show ?thesis using lin nA by simp
    qed
    have freshc: "j \<notin> since_set dn obs I" if oj: "oVal j u \<in> set vals_c" for j u
    proof
      assume "j \<in> since_set dn obs I"
      hence ok: "since_ok dn obs I j" unfolding since_set_def by simp
      from oj outc obtain w where
        wD: "(w, j) \<in> RNEGSINCE I obs attrs (set_of (?dn2 1)) ooov\<alpha> ooov\<beta>
                      - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>"
        by (auto simp: image_iff split: prod.splits)
      have n1: "(w, j) \<in> SINCE I obs attrs (absent (set_of (?dn2 1)) ooov\<alpha>) ooov\<beta>"
        using wD by (simp add: RNEGSINCE_eq_SINCE)
      have n2: "(w, j) \<notin> SINCE I obs attrs (absent (set_of (dn 1)) ooov\<alpha>) ooov\<beta>"
        using wD by (simp add: RNEGSINCE_eq_SINCE)
      show False by (rule since_ok_frozen_alpha_agree[OF wfobs4 ok down n1 n2])
    qed
    have lenc: "length u = length (sane_union (attrs 1) (attrs 2))"
      if oj: "oVal j u \<in> set vals_c" for j u
    proof -
      obtain j' w where "oVal j u = oVal j' (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)"
        using allv_c oj by blast
      thus ?thesis by simp
    qed
    have novc: "oCmp lo' hi' \<notin> set vals_c" for lo' hi' using allv_c by force
    have valscc: "\<And>j u. oVal j u \<in> set vals_c \<Longrightarrow>
        j \<notin> since_set dn obs I \<and> length u = length (sane_union (attrs 1) (attrs 2))"
      using freshc lenc by blast
    have annc: "announced out_c = newly_since dn obs ?dn2 obs I"
      unfolding outdec announced_append announced_oVal_shape[OF allv_c]
        announced_range_claim[OF newly_since_finite] by simp
    have step1: "announced out_c \<union> since_set dn obs I = since_set ?dn2 obs I"
      unfolding annc by (rule newly_since_union[OF monoS])
    show ?thesis
      unfolding valset dnfin obsafter
    proof (intro conjI)
      show "announced out \<union> since_set dn obs I
          = since_set (final_dn ?dn2 is) (obs_after obs is) I"
      proof -
        have "announced out \<union> since_set dn obs I
            = announced o_r \<union> (announced out_c \<union> since_set dn obs I)"
          unfolding outM(1) by auto
        also have "\<dots> = announced o_r \<union> since_set ?dn2 obs I" unfolding step1 ..
        also have "\<dots> = since_set (final_dn ?dn2 is) (obs_after obs is) I" by (rule ann_r)
        finally show ?thesis .
      qed
      show "valid_outputs (since_set dn obs I) (length (sane_union (attrs 1) (attrs 2))) out"
      proof -
        have r1: "valid_outputs (since_set dn obs I \<union> newly_since dn obs ?dn2 obs I)
                    (length (sane_union (attrs 1) (attrs 2))) o_r"
          unfolding eqU by (rule leg_r)
        have r2: "valid_outputs (since_set dn obs I) (length (sane_union (attrs 1) (attrs 2)))
                    (range_claim (newly_since dn obs ?dn2 obs I) @ o_r)"
          by (rule range_claim_legal[OF newly_since_finite newly_since_fresh r1])
        have "valid_outputs (since_set dn obs I) (length (sane_union (attrs 1) (attrs 2)))
                (vals_c @ (range_claim (newly_since dn obs ?dn2 obs I) @ o_r))"
          by (rule valid_outputs_Val_block[OF r2 valscc novc])
        thus ?thesis unfolding outM(1) outdec by simp
      qed
      show "\<exists>back_index' sats_seqs'.
         M = neg_since_op (final_dn ?dn2 is) proj I (obs_after obs is) attrs back_index' sats_seqs' \<and>
         rwf_negi_gc Temporal.Past
           (min (hull_of (final_dn ?dn2 is 1)) (hull_of (final_dn ?dn2 is 2)) - 1)
           (final_dn ?dn2 is)
           (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
           \<alpha> \<beta> proj I (obs_after obs is) attrs back_index' sats_seqs' \<and>
         sats_maximal proj (absent (set_of (final_dn ?dn2 is 1))
           (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})) sats_seqs' \<and>
         {(w, m). oVal m w \<in> set out}
           = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
             (RNEGSINCE I (obs_after obs is) attrs (set_of (final_dn ?dn2 is 1))
                (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
              - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>) \<and>
         RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
           \<subseteq> RNEGSINCE I (obs_after obs is) attrs (set_of (final_dn ?dn2 is 1))
                (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})"
      proof (intro exI[where x=bi''] exI[where x=ss''] conjI)
        show "M = neg_since_op (final_dn ?dn2 is) proj I (obs_after obs is) attrs bi'' ss''"
          unfolding outM(2) by (rule Mr_eq)
        show "rwf_negi_gc Temporal.Past
           (min (hull_of (final_dn ?dn2 is 1)) (hull_of (final_dn ?dn2 is 2)) - 1)
           (final_dn ?dn2 is)
           (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
           \<alpha> \<beta> proj I (obs_after obs is) attrs bi'' ss''"
          by (rule wf_i)
        show "sats_maximal proj (absent (set_of (final_dn ?dn2 is 1))
           (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})) ss''"
          by (rule sm_i)
        show "{(w, m). oVal m w \<in> set out}
           = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
             (RNEGSINCE I (obs_after obs is) attrs (set_of (final_dn ?dn2 is 1))
                (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
              - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
          by (rule telescope)
        show "RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
           \<subseteq> RNEGSINCE I (obs_after obs is) attrs (set_of (final_dn ?dn2 is 1))
                (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})"
          by (rule subset_trans[OF BsubA mono_i])
      qed
    qed
  next
    case False
    hence k2: "k = 2" by (rule not1_2_eq_2)
    have dn'eq: "?dn2 = dn(2 := tps_insert_range lo hi (dn 2))" using k2 by simp
    have sc2: "step (neg_since_op dn proj I obs attrs back_index sats_seqs) (Cmp 2 lo hi)
             = (out_c, M_c)" using sc k2 by simp
    from neg_since_op_step_Cmp_beta[OF wf4 sm4 dn'eq sc2]
    obtain bi_c ss_c where Mc: "M_c = neg_since_op ?dn2 proj I obs attrs bi_c ss_c"
      and wfc: "rwf_negi_gc Temporal.Past (min (hull_of (?dn2 1)) (hull_of (?dn2 2)) - 1) ?dn2
          ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs bi_c ss_c"
      and smc: "sats_maximal proj (absent (set_of (?dn2 1)) ooov\<alpha>) ss_c"
      and outc: "out_c = range_claim (newly_since dn obs ?dn2 obs I)" by blast
    obtain o_r M_r where sr: "steps (neg_since_op ?dn2 proj I obs attrs bi_c ss_c) is = (o_r, M_r)"
      by fastforce
    have outM: "out = out_c @ o_r" "M = M_r"
      using "4.prems"(4) sc Mc sr unfolding steps_Cons by (auto simp: split_beta)
    note IH = 4(1)[OF conjI[OF wfc smc] vis vts' sr complC pint complS']
    from IH have ann_r: "announced o_r \<union> since_set ?dn2 obs I
        = since_set (final_dn ?dn2 is) (obs_after obs is) I" by blast
    from IH have leg_r: "valid_outputs (since_set ?dn2 obs I)
        (length (sane_union (attrs 1) (attrs 2))) o_r" by blast
    text \<open>A beta claim moves no absence set, so the verdict set is literally the same one and the
      recursive call's verdict conclusion IS the goal.  This is where the fourth citation earns its
      keep: the subtrahend of the delta must read \<open>set_of (dn 1)\<close> and the recursion produces
      \<open>set_of (?dn2 1)\<close>, and those are the same set.  \<^bold>\<open>What is no longer
      nothing is the output contract\<close>: this branch used to emit \<open>[]\<close>, and it now emits
      a pure claim, because a beta claim grows the WITNESS channel and can complete time-points on its
      own.  With an empty verdict block the obligation is strictly easier than the alpha subcase, but
      it is no longer trivial.\<close>
    have same: "set_of (?dn2 1) = set_of (dn 1)" unfolding dn'eq by simp
    have eqB: "RNEGSINCE I obs attrs (set_of (?dn2 1)) ooov\<alpha> ooov\<beta>
             = RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>"
      text \<open>Trap six again, on the lemma written for exactly this site: \<open>?dn' 1\<close> is a
        higher-order pattern, so \<open>OF\<close> reports multiple unifiers.  Rewriting with the set
        equation makes both sides identical and needs no instantiation at all.\<close>
      unfolding same ..
    have ovaleq: "{(w, m). oVal m w \<in> set out} = {(w, m). oVal m w \<in> set o_r}"
      unfolding outM(1) outc using no_oVal_range_claim by auto
    have annc: "announced out_c = newly_since dn obs ?dn2 obs I"
      unfolding outc by (rule announced_range_claim[OF newly_since_finite])
    have step1: "announced out_c \<union> since_set dn obs I = since_set ?dn2 obs I"
      unfolding annc by (rule newly_since_union[OF monoS])
    show ?thesis
      unfolding valset dnfin obsafter
    proof (intro conjI)
      show "announced out \<union> since_set dn obs I
          = since_set (final_dn ?dn2 is) (obs_after obs is) I"
      proof -
        have "announced out \<union> since_set dn obs I
            = announced o_r \<union> (announced out_c \<union> since_set dn obs I)"
          unfolding outM(1) by auto
        also have "\<dots> = announced o_r \<union> since_set ?dn2 obs I" unfolding step1 ..
        also have "\<dots> = since_set (final_dn ?dn2 is) (obs_after obs is) I" by (rule ann_r)
        finally show ?thesis .
      qed
      show "valid_outputs (since_set dn obs I) (length (sane_union (attrs 1) (attrs 2))) out"
      proof -
        have r1: "valid_outputs (since_set dn obs I \<union> newly_since dn obs ?dn2 obs I)
                    (length (sane_union (attrs 1) (attrs 2))) o_r"
          unfolding eqU by (rule leg_r)
        show ?thesis unfolding outM(1) outc
          by (rule range_claim_legal[OF newly_since_finite newly_since_fresh r1])
      qed
      show "\<exists>back_index' sats_seqs'.
         M = neg_since_op (final_dn ?dn2 is) proj I (obs_after obs is) attrs back_index' sats_seqs' \<and>
         rwf_negi_gc Temporal.Past
           (min (hull_of (final_dn ?dn2 is 1)) (hull_of (final_dn ?dn2 is 2)) - 1)
           (final_dn ?dn2 is)
           (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
           \<alpha> \<beta> proj I (obs_after obs is) attrs back_index' sats_seqs' \<and>
         sats_maximal proj (absent (set_of (final_dn ?dn2 is 1))
           (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})) sats_seqs' \<and>
         {(w, m). oVal m w \<in> set out}
           = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
             (RNEGSINCE I (obs_after obs is) attrs (set_of (final_dn ?dn2 is 1))
                (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
              - RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>) \<and>
         RNEGSINCE I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
           \<subseteq> RNEGSINCE I (obs_after obs is) attrs (set_of (final_dn ?dn2 is 1))
                (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})"
        using IH unfolding ovaleq outM(2) eqB by blast
    qed
  qed
qed

section \<open>The constructor invariant\<close>

text \<open>The twin of \<open>wf_since\<close>  (Since.thy): the operator's own invariant at the
  trace's verdict sets, plus the two channel couplings, the observation coupling, and the maximality
  conjunct.  Two things differ from the positive case and both come from the same source, that this
  operator READS its completed set rather than merely collecting it.

  \<^item> The maximality conjunct is stated over \<open>absent (set_of (dn 1)) (oooverdicts \<pi> \<alpha>)\<close>,
    not over \<open>oooverdicts \<pi> \<alpha>\<close>.  The sequences a negated operator stores are runs of
    ABSENCE, so the set they must be maximal against is the absence set.

  \<^item> The alpha coupling \<open>set_of (dn 1) = compl_set \<pi> \<alpha>\<close> is load-bearing twice:
    once for the garbage collector, exactly as in the positive case, and once for the SPECIFICATION,
    because \<open>oooverdicts \<pi> (NegSince \<alpha> I \<beta>)\<close> is phrased on
    \<open>absent (compl_set \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>)\<close>.  In the positive operator the
    completed sets never reach the verdict function at all.\<close>

definition wf_NegSince ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> tra \<Rightarrow> tra \<Rightarrow> (2 \<Rightarrow> tpset) \<Rightarrow>
   (event_data list \<Rightarrow> event_data list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow>
   (event_data list \<times> event_data list list) list \<Rightarrow> event_data \<alpha>_\<beta>_mapping \<Rightarrow> bool" where
  "wf_NegSince \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats \<longleftrightarrow>
     rwf_negi_gc Temporal.Past (min (hull_of (dn 1)) (hull_of (dn 2)) - 1) dn
       (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta> proj I obs attrs back_index sats \<and>
     set_of (dn 1) = compl_set \<pi> \<alpha> \<and>
     set_of (dn 2) = compl_set \<pi> \<beta> \<and>
     obs_reflects \<pi> obs \<and>
     wf_obs_seq obs \<and>
     sats_maximal proj (absent (set_of (dn 1)) (oooverdicts \<pi> \<alpha>)) sats"

lemma wf_NegSinceD_core:
  "wf_NegSince \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats \<Longrightarrow>
   rwf_negi_gc Temporal.Past (min (hull_of (dn 1)) (hull_of (dn 2)) - 1) dn
     (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta> proj I obs attrs back_index sats"
  unfolding wf_NegSince_def by simp

lemma wf_NegSinceD_dn:
  "wf_NegSince \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats \<Longrightarrow>
     set_of (dn 1) = compl_set \<pi> \<alpha> \<and> set_of (dn 2) = compl_set \<pi> \<beta>"
  unfolding wf_NegSince_def by simp

lemma wf_NegSinceD_obs:
  "wf_NegSince \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats \<Longrightarrow>
     obs_reflects \<pi> obs \<and> wf_obs_seq obs"
  unfolding wf_NegSince_def by simp

lemma wf_NegSinceD_sats:
  "wf_NegSince \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats \<Longrightarrow>
     sats_maximal proj (absent (set_of (dn 1)) (oooverdicts \<pi> \<alpha>)) sats"
  text \<open>\<open>blast\<close>, not \<open>simp\<close>: the invariant contains the equation
    \<open>set_of (dn 1) = compl_set \<pi> \<alpha>\<close>, and the simplifier uses it on the
    CONCLUSION, turning this destructor into a statement about \<open>compl_set\<close> that no longer
    matches the conjunct.  The batch theorem wants the \<open>set_of\<close> form, so the projection
    must not be normalised on the way out.\<close>
  unfolding wf_NegSince_def by blast

text \<open>The literal coverage below the joint floor is DERIVED from the invariant, exactly as in
  \<open>wf_since_compl\<close>  (Since.thy), and by exactly the same two-enforcement-points
  route: a point below the floor is covered on the alpha channel, hence lies in that child's
  completed set, hence in \<open>dset\<close>, hence carries a timestamp, which
  \<open>obs_reflects\<close> turns into the \<open>Literal\<close> the collector asks for.  Nothing about
  the negation changes this argument, which is the clearest sign the carrier is doing the work.\<close>

lemma wf_NegSince_compl:
  assumes wf: "wf_NegSince \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats"
  shows "\<forall>p < min (hull_of (dn 1)) (hull_of (dn 2)). \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
proof (intro allI impI)
  fix p assume pm: "p < min (hull_of (dn 1)) (hull_of (dn 2))"
  have "p < hull_of (dn 1)" using pm by simp
  hence cov: "covered (dn 1) p" by (rule covered_hull)
  have pin: "p \<in> set_of (dn 1)" using cov unfolding covered_def .
  have d1: "set_of (dn 1) = compl_set \<pi> \<alpha>" using wf_NegSinceD_dn[OF wf] by blast
  have "p \<in> compl_set \<pi> \<alpha>" using pin unfolding d1 .
  hence "p \<in> dset \<pi>" using compl_set_subset_dset by blast
  then obtain t where t: "r\<tau> \<pi> p = Some t" using dset_complete_has_ts by auto
  have "find (inside_tp p) obs = Some (Literal p t)"
    using t wf_NegSinceD_obs[OF wf] unfolding obs_reflects_def by blast
  thus "\<exists>t. find (inside_tp p) obs = Some (Literal p t)" by blast
qed

text \<open>\<^bold>\<open>The set-form coverage, discharged the same way and without the floor.\<close>\<close>

lemma wf_NegSince_complS:
  assumes wf: "wf_NegSince \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats"
  shows "\<forall>p \<in> set_of (dn 1) \<union> set_of (dn 2). \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
proof
  fix p assume pm: "p \<in> set_of (dn 1) \<union> set_of (dn 2)"
  have d: "set_of (dn 1) = compl_set \<pi> \<alpha> \<and> set_of (dn 2) = compl_set \<pi> \<beta>"
    using wf_NegSinceD_dn[OF wf] by blast
  have "p \<in> compl_set \<pi> \<alpha> \<or> p \<in> compl_set \<pi> \<beta>" using pm d by blast
  hence "p \<in> dset \<pi>" using compl_set_subset_dset by blast
  then obtain t where t: "r\<tau> \<pi> p = Some t" using dset_complete_has_ts by auto
  have "find (inside_tp p) obs = Some (Literal p t)"
    using t wf_NegSinceD_obs[OF wf] unfolding obs_reflects_def by blast
  thus "\<exists>t. find (inside_tp p) obs = Some (Literal p t)" by blast
qed

text \<open>\<^bold>\<open>And the pinnedness hypothesis of the batch theorem, derived the same way.\<close>
  The copy of \<open>wf_since_pinned\<close>  (Since.thy), with the destructors renamed: a decided
  time-point lies in a child's completed set, hence in \<^const>\<open>dset\<close>, hence is dated.
  Nothing about the negation enters, which is again the sign that the completion channel is a
  property of the CARRIER and not of the operator's polarity.\<close>

lemma wf_NegSince_pinned:
  assumes wf: "wf_NegSince \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats"
  shows "pinned_dn dn obs"
proof (rule pinned_dn_dset)
  show "obs_reflects \<pi> obs" using wf_NegSinceD_obs[OF wf] by blast
  fix k :: 2
  show "set_of (dn k) \<subseteq> dset \<pi>"
  proof (cases "k = 1")
    case True
    have "set_of (dn 1) = compl_set \<pi> \<alpha>" using wf_NegSinceD_dn[OF wf] by blast
    thus ?thesis unfolding True using compl_set_subset_dset by blast
  next
    case False
    hence k2: "k = 2" by (rule not1_2_eq_2)
    have "set_of (dn 2) = compl_set \<pi> \<beta>" using wf_NegSinceD_dn[OF wf] by blast
    thus ?thesis unfolding k2 using compl_set_subset_dset by blast
  qed
qed

text \<open>\<^bold>\<open>The bridge, and it is the positive one with the constructor renamed.\<close>  The
  \<^const>\<open>NegSince\<close> clause of \<^const>\<open>compl_set\<close> is character-identical to the
  \<^const>\<open>Since\<close> clause, so \<open>since_ok_compl_set\<close>'s proof text transfers
  unchanged: \<open>tp_fails_window\<close> is an IFF, not a conservative test, and the two channel
  couplings turn \<^const>\<open>covered\<close> into membership in the children's completed sets.  The
  IFF is what makes the completion conjunct of \<open>step_ok\<close> -- an EQUALITY -- provable at all;
  a merely sound failure test would make the announced set a strict subset.\<close>

lemma since_set_compl_set_NegSince:
  assumes refl: "obs_reflects \<pi> obs"
      and d1: "set_of (dn 1) = compl_set \<pi> \<alpha>"
      and d2: "set_of (dn 2) = compl_set \<pi> \<beta>"
  shows "since_set dn obs I = compl_set \<pi> (NegSince \<alpha> I \<beta>)"
  unfolding since_set_def since_ok_def covered_def tp_fails_window[OF refl] d1 d2 by auto


section \<open>The \<open>step_ok\<close> obligation\<close>

text \<open>\<^bold>\<open>One hypothesis more than the positive operator needs, and it is not bookkeeping.\<close>
  \<open>since_op_step_ok\<close> takes two merge hypotheses, one per VERDICT channel.  This operator needs
  a third, \<open>mergeC\<close>, on the alpha channel's COMPLETIONS: the claims in the batch must bring the
  stored completed set up to \<open>compl_set \<pi>' \<alpha>\<close>.  The reason is structural rather than
  technical.  \<open>oooverdicts \<pi>' (NegSince \<alpha> I \<beta>)\<close> is phrased on
  \<open>absent (compl_set \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>)\<close>, so the completed set appears in
  the SPECIFICATION; a positive operator's specification never mentions it, and its completed sets are
  therefore free to lag behind the trace without affecting the verdict conjunct.  Here they may not.
  This is the interface the composition step has to discharge from the child's announced completions,
  and it is the one place where a negated operator asks the wire for more than a positive one.

  \<^bold>\<open>The other two conjuncts are no longer free.\<close>  They used to be discharged once and
  for all from claim-freeness at \<open>compl_set = {}\<close>; with the window-quantified clause the
  completion conjunct is an EQUALITY against a non-empty specification delta, so it is proved here
  exactly as \<open>since_op_step_ok\<close>  (Since.thy) proves it: the batch delivers the UNION
  equation, legality delivers the disjointness that turns a union into a difference, and the two ends
  are read through \<open>since_set_compl_set_NegSince\<close> -- at \<open>\<pi>\<close> from the
  invariant's channel couplings, at \<open>\<pi>'\<close> from \<open>mergeC\<close>/\<open>chann2\<close>.

  \<^bold>\<open>Two further hypotheses, both honest additions.\<close>  \<open>chann2\<close> is the beta
  twin of \<open>mergeC\<close>: the completion channel reads BOTH children's completed sets, whereas the
  verdict channel of a negated operator reads only the alpha one, so \<open>mergeC\<close> alone no
  longer suffices.  \<^const>\<open>pinned_ins\<close> is the datedness of the decided time-points,
  discussed at the batch theorem.  Both are established at the single call site, the former as the
  \<open>fin2\<close> that already rebuilds the invariant at \<open>\<pi>'\<close>, the latter by
  \<open>pinned_ins_no_TS\<close> from the facts \<open>valid_ts_no_TS\<close> consumes.\<close>

theorem neg_since_op_step_ok:
  assumes wf:      "wf_NegSince \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats"
      and steps:   "steps (neg_since_op dn proj I obs attrs back_index sats) is = (out, M)"
      and legal:   "valid_inputs dn attrs is"
      and legalts: "valid_ts obs is"
      and merge1:  "{(v, i). Val (1 :: 2) i v \<in> set is} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>"
      and merge2:  "{(v, i). Val (2 :: 2) i v \<in> set is} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
      and mono1:   "oooverdicts \<pi> \<alpha> \<subseteq> oooverdicts \<pi>' \<alpha>"
      and mono2:   "oooverdicts \<pi> \<beta> \<subseteq> oooverdicts \<pi>' \<beta>"
      and pin:     "pinned_ins dn obs is"
      and mergeC:  "set_of (final_dn dn is 1) = compl_set \<pi>' \<alpha>"
      and chann2:  "set_of (final_dn dn is 2) = compl_set \<pi>' \<beta>"
      and refl':   "obs_reflects \<pi>' (obs_after obs is)"
  shows "step_ok \<pi> \<pi>' out (NegSince \<alpha> I \<beta>)"
proof -
  note core = wf_NegSinceD_core[OF wf]
  note sm = wf_NegSinceD_sats[OF wf]
  from core[unfolded rwf_negi_gc_def] have a1: "attrs (1 :: 2) = fv_tra \<alpha>"
    and a2: "attrs (2 :: 2) = fv_tra \<beta>" and fvS: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
    and d2: "distinct (attrs (2 :: 2))" by blast+
  have refl: "obs_reflects \<pi> obs" using wf_NegSinceD_obs[OF wf] by blast
  have d1: "set_of (dn 1) = compl_set \<pi> \<alpha>" and dn2: "set_of (dn 2) = compl_set \<pi> \<beta>"
    using wf_NegSinceD_dn[OF wf] by blast+
  let ?P = "\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)"
  let ?obs' = "obs_after obs is"
  note batch = neg_since_op_steps[OF conjI[OF core sm] legal legalts steps
                 wf_NegSince_compl[OF wf] pin wf_NegSince_complS[OF wf]]
  have unio: "announced out \<union> since_set dn obs I
            = since_set (final_dn dn is) ?obs' I" using batch by blast
  have legb: "valid_outputs (since_set dn obs I)
                (length (sane_union (attrs 1) (attrs 2))) out" using batch by blast
  from batch obtain bi' ss' where
        vd: "{(v, i). oVal i v \<in> set out}
           = ?P ` (RNEGSINCE I ?obs' attrs (set_of (final_dn dn is 1))
                     (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val 1 i v \<in> set is})
                     (oooverdicts \<pi> \<beta> \<union> {(v, i). Val 2 i v \<in> set is})
                  - RNEGSINCE I obs attrs (set_of (dn 1)) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>))"
    and sub: "RNEGSINCE I obs attrs (set_of (dn 1)) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)
            \<subseteq> RNEGSINCE I ?obs' attrs (set_of (final_dn dn is 1))
                 (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val 1 i v \<in> set is})
                 (oooverdicts \<pi> \<beta> \<union> {(v, i). Val 2 i v \<in> set is})"
    by blast
  text \<open>The three couplings that turn operator-level arguments into specification sets: two verdict
    channels as in the positive case, and the alpha completions.\<close>
  have A: "oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1 :: 2) i v \<in> set is} = oooverdicts \<pi>' \<alpha>"
    unfolding merge1 using mono1 by blast
  have B: "oooverdicts \<pi> \<beta> \<union> {(v, i). Val (2 :: 2) i v \<in> set is} = oooverdicts \<pi>' \<beta>"
    unfolding merge2 using mono2 by blast
  have vd': "{(v, i). oVal i v \<in> set out}
           = ?P ` (SINCE I ?obs' attrs (absent (compl_set \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>))
                     (oooverdicts \<pi>' \<beta>)
                  - SINCE I obs attrs (absent (compl_set \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>))
                      (oooverdicts \<pi> \<beta>))"
    using vd unfolding A B mergeC d1 RNEGSINCE_eq_SINCE .
  have sub': "SINCE I obs attrs (absent (compl_set \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>)) (oooverdicts \<pi> \<beta>)
            \<subseteq> SINCE I ?obs' attrs (absent (compl_set \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>))
                 (oooverdicts \<pi>' \<beta>)"
    using sub unfolding A B mergeC d1 RNEGSINCE_eq_SINCE .
  have setsu: "set (sane_union (attrs 1) (attrs 2)) = set (attrs 2)"
    using fvS a1 a2 by auto
  have subattr: "set (attrs 2) \<subseteq> set (sane_union (attrs 1) (attrs 2))" using setsu by simp
  have lenS: "length w = length (attrs 2)"
    if mem: "(w, m) \<in> SINCE I ?obs' attrs (absent (compl_set \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>))
                        (oooverdicts \<pi>' \<beta>)" for w m
  proof -
    obtain j where j: "(w, j) \<in> oooverdicts \<pi>' \<beta>" using SINCE_fst_in_B[OF mem] by blast
    have "length w = length (fv_tra \<beta>)" by (rule oooverdicts_length[OF j])
    thus ?thesis unfolding a2 .
  qed
  have injP: "inj_on ?P (SINCE I ?obs' attrs (absent (compl_set \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>))
                           (oooverdicts \<pi>' \<beta>))"
    by (rule inj_on_perm_pair[OF d2 subattr lenS])
  have imdiff: "?P ` (SINCE I ?obs' attrs (absent (compl_set \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>))
                        (oooverdicts \<pi>' \<beta>)
                     - SINCE I obs attrs (absent (compl_set \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>))
                         (oooverdicts \<pi> \<beta>))
              = ?P ` SINCE I ?obs' attrs (absent (compl_set \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>))
                       (oooverdicts \<pi>' \<beta>)
              - ?P ` SINCE I obs attrs (absent (compl_set \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>))
                       (oooverdicts \<pi> \<beta>)"
    by (rule inj_on_image_set_diff[OF injP _ sub']) blast
  have spec: "oooverdicts \<pi>' (NegSince \<alpha> I \<beta>)
            = ?P ` SINCE I ?obs' attrs (absent (compl_set \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>))
                     (oooverdicts \<pi>' \<beta>)"
    by (rule oooverdicts_NegSince_SINCE_absent[OF refl' fvS a1 a2])
  have spec0: "oooverdicts \<pi> (NegSince \<alpha> I \<beta>)
             = ?P ` SINCE I obs attrs (absent (compl_set \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>))
                      (oooverdicts \<pi> \<beta>)"
    by (rule oooverdicts_NegSince_SINCE_absent[OF refl fvS a1 a2])
  have fvNegSince: "fv_tra (NegSince \<alpha> I \<beta>) = sane_union (attrs 1) (attrs 2)"
    unfolding a1 a2 by (simp add: fv_tra_def)
  text \<open>\<^bold>\<open>The completion half, now with content.\<close>  Both ends of the step are read
    through the same bridge, and legality has to be in hand FIRST: the batch delivers a union, and it
    is the disjointness of the announced set from the old completed set that turns that union into
    the difference \<open>step_ok\<close> asks for.\<close>
  have S0: "since_set dn obs I = compl_set \<pi> (NegSince \<alpha> I \<beta>)"
    by (rule since_set_compl_set_NegSince[OF refl d1 dn2])
  have S1: "since_set (final_dn dn is) ?obs' I = compl_set \<pi>' (NegSince \<alpha> I \<beta>)"
    by (rule since_set_compl_set_NegSince[OF refl' mergeC chann2])
  have legal': "valid_outputs (compl_set \<pi> (NegSince \<alpha> I \<beta>))
                  (length (fv_tra (NegSince \<alpha> I \<beta>))) out"
    using legb unfolding S0 fvNegSince .
  have disj: "announced out \<inter> compl_set \<pi> (NegSince \<alpha> I \<beta>) = {}"
    using announced_fresh[OF legal'] .
  show ?thesis unfolding step_ok_def
  proof (intro conjI)
    show "{(v, i). oVal i v \<in> set out}
        = oooverdicts \<pi>' (NegSince \<alpha> I \<beta>) - oooverdicts \<pi> (NegSince \<alpha> I \<beta>)"
      unfolding vd' imdiff spec spec0 ..
    show "announced out = compl_set \<pi>' (NegSince \<alpha> I \<beta>) - compl_set \<pi> (NegSince \<alpha> I \<beta>)"
      using unio disj unfolding S0 S1 by blast
    show "valid_outputs (compl_set \<pi> (NegSince \<alpha> I \<beta>))
            (length (fv_tra (NegSince \<alpha> I \<beta>))) out"
      by (rule legal')
  qed
qed

end
