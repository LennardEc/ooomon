theory PrevNextRefined
  imports TemporalRefined
begin

section ‹W-T1 — the Prev operator (Next follows by analogy)›

text ‹Prev is the first refined operator to act on a @{const rinput.TS} token: it buffers child
  verdicts whose interval window is not yet decided, and releases them when an arriving timestamp
  tightens the bounds enough.  The operator-side timestamp carrier is the OBSERVATION SEQUENCE:
  a learned timestamp is its own witness, splitting its covering interval entry, and the
  executable certainty test @{const special_certain} agrees with the semantic window
  (@{thm [source] special_certain_rt_Past}) under the coupling @{const robs_reflects}.
  Settledness is child-driven: a point @{term i} decides once its timestamp is known and, when
  @{term "i = Suc j"}, once @{term j}'s timestamp is known and @{term "(v, j)"} is settled in the
  child.  The state is @{term "(I, obs, dnβ, pend)"}: the interval, the observation sequence, the
  child's settled pair set, and the pending-not-yet-certain child verdicts.  The @{term tm}-based
  sets below are the SEMANTIC readings (over @{term "rτ π"}); their ‹_o› twins are what the
  operator computes, equal under the coupling.›

subsection ‹The announced settled and verdict sets›

text ‹The settled set carries the node arity explicitly: at point ‹0› the Prev verdict is
  decided (false) for EVERY tuple of the node's arity as soon as the timestamp is known — a
  point-complete claim in the style of the Equality leaf — and only the arity conjunct keeps
  the set within the @{term wf_rstate} arity discipline there.›

definition prev_settled :: "(tp ⇀ nat) ⇒ nat ⇒ ('a list × nat) set ⇒ ('a list × nat) set" where
  "prev_settled tm n dnβ = {(v, i). length v = n ∧ tm i ≠ None ∧
     (∀j. i = Suc j ⟶ tm j ≠ None ∧ (v, j) ∈ dnβ)}"

definition prev_emitted :: "ℐ ⇒ (tp ⇀ nat) ⇒ ('a list × nat) set ⇒ ('a list × nat) set" where
  "prev_emitted I tm ooovβ = {(v, Suc j) | v j. (v, j) ∈ ooovβ ∧ prev_qual I tm (Suc j)}"

lemma prev_settled_mono_tm: "tm ⊆⇩m tm' ⟹ prev_settled tm n dnβ ⊆ prev_settled tm' n dnβ"
  by (auto simp: prev_settled_def map_le_def dom_def)

lemma prev_settled_mono_dn: "dnβ ⊆ dnβ' ⟹ prev_settled tm n dnβ ⊆ prev_settled tm n dnβ'"
  by (auto simp: prev_settled_def)

lemma prev_settled_arity: "(v, i) ∈ prev_settled tm n dnβ ⟹ length v = n"
  by (auto simp: prev_settled_def)

lemma prev_emitted_mono: "A ⊆ B ⟹ prev_emitted I tm A ⊆ prev_emitted I tm B"
  by (auto simp: prev_emitted_def)

lemma prev_emitted_split:
  assumes sub: "B ⊆ A"
  shows "prev_emitted I tm' A - prev_emitted I tm B
       = (prev_emitted I tm' B - prev_emitted I tm B) ∪ prev_emitted I tm' (A - B)"
proof -
  have dis: "prev_emitted I tm' (A - B) ∩ prev_emitted I tm B = {}"
    by (auto simp: prev_emitted_def)
  have un: "prev_emitted I tm' A = prev_emitted I tm' B ∪ prev_emitted I tm' (A - B)"
    using sub by (auto simp: prev_emitted_def)
  show ?thesis unfolding un using dis by blast
qed

lemma prev_emitted_Un: "prev_emitted I tm (A ∪ B) = prev_emitted I tm A ∪ prev_emitted I tm B"
  by (auto simp: prev_emitted_def)

lemma prev_emitted_insert:
  "prev_emitted I tm (insert (v, i) A)
     = (if prev_qual I tm (Suc i) then {(v, Suc i)} else {}) ∪ prev_emitted I tm A"
  by (auto simp: prev_emitted_def)

subsection ‹The operator-side twins over the observation sequence›

definition prev_settled_o :: "obs_seq ⇒ nat ⇒ ('a list × nat) set ⇒ ('a list × nat) set" where
  "prev_settled_o obs n dnβ =
     {(v, i). length v = n ∧ obs_known obs i ∧ (∀j. i = Suc j ⟶ obs_known obs j ∧ (v, j) ∈ dnβ)}"

definition prev_emitted_o :: "ℐ ⇒ obs_seq ⇒ ('a list × nat) set ⇒ ('a list × nat) set" where
  "prev_emitted_o I obs ooovβ =
     {(v, Suc j) | v j. (v, j) ∈ ooovβ ∧ special_certain Temporal.Past I obs j}"

lemma prev_settled_o_mono_dn: "dnβ ⊆ dnβ' ⟹ prev_settled_o obs n dnβ ⊆ prev_settled_o obs n dnβ'"
  by (auto simp: prev_settled_o_def)

lemma prev_emitted_o_Un:
  "prev_emitted_o I obs (A ∪ B) = prev_emitted_o I obs A ∪ prev_emitted_o I obs B"
  by (auto simp: prev_emitted_o_def)

lemma prev_emitted_o_insert:
  "prev_emitted_o I obs (insert (v, i) A)
     = (if special_certain Temporal.Past I obs i then {(v, Suc i)} else {}) ∪ prev_emitted_o I obs A"
  by (auto simp: prev_emitted_o_def)

subsection ‹The coupling: operator-side twins equal the semantic sets›

lemma prev_settled_o_rt:
  "robs_reflects π obs ⟹ prev_settled_o obs n dnβ = prev_settled (rτ π) n dnβ"
  unfolding prev_settled_o_def prev_settled_def by (simp add: obs_known_rt)

lemma prev_emitted_o_rt:
  "robs_reflects π obs ⟹ prev_emitted_o I obs ooovβ = prev_emitted I (rτ π) ooovβ"
  unfolding prev_emitted_o_def prev_emitted_def by (simp add: special_certain_rt_Past)

subsection ‹The operator›

primcorec prev_op_r ::
  "ℐ ⇒ nat ⇒ obs_seq ⇒ ('a list × nat) set ⇒ ('a list × nat) list ⇒ 'a runary_operator" where
  "prev_op_r I n obs dnβ pend = Op (λy. case y of
     rinput.Val k j v ⇒
       (if special_certain Temporal.Past I obs j
        then ([routput.Val (Suc j) v], prev_op_r I n obs dnβ pend)
        else ([], prev_op_r I n obs dnβ (pend @ [(v, j)])))
   | rinput.Adv k A ⇒
       ([routput.Adv (prev_settled_o obs n (dnβ ∪ A) - prev_settled_o obs n dnβ)],
        prev_op_r I n obs (dnβ ∪ A) pend)
   | rinput.TS i t ⇒
       (let obs' = insert_into_obsseq i t obs;
            fp = List.partition (λ(v, j). special_certain Temporal.Past I obs' j) pend
        in (map (λ(v, j). routput.Val (Suc j) v) (fst fp)
              @ [routput.Adv (prev_settled_o obs' n dnβ - prev_settled_o obs n dnβ)],
            prev_op_r I n obs' dnβ (snd fp))))"

subsection ‹Well-formedness invariant›

text ‹@{term pend} holds exactly the child verdicts whose interval window is not yet decided;
  the decided ones were already emitted.  The length conjuncts carry the node arity for
  @{const rvalid_outputs}.›

definition wf_previ_r ::
  "ℐ ⇒ obs_seq ⇒ ('a list × nat) set ⇒ ('a list × nat) set ⇒ nat ⇒ ('a list × nat) list ⇒ bool" where
  "wf_previ_r I obs dnβ ooovβ n pend ⟷
     wf_obs_seq obs ∧
     set pend = {(v, j). (v, j) ∈ ooovβ ∧ ¬ special_certain Temporal.Past I obs j} ∧
     (∀(v, _) ∈ ooovβ. length v = n)"

subsection ‹Single-token step lemmas›

lemma prev_op_r_step_Val:
  assumes "step (prev_op_r I n obs dnβ pend) (rinput.Val k j v) = (out, M)"
  shows "out = (if special_certain Temporal.Past I obs j then [routput.Val (Suc j) v] else []) ∧
    M = prev_op_r I n obs dnβ (if special_certain Temporal.Past I obs j then pend else pend @ [(v, j)]) ∧
    claims_of out = {}"
proof -
  have "out = (if special_certain Temporal.Past I obs j then [routput.Val (Suc j) v] else []) ∧
        M = prev_op_r I n obs dnβ (if special_certain Temporal.Past I obs j then pend else pend @ [(v, j)])"
    using assms unfolding prev_op_r.simps rinput.case by (auto split: if_splits)
  then show ?thesis by (auto split: if_splits)
qed

lemma prev_op_r_step_Adv:
  assumes "step (prev_op_r I n obs dnβ pend) (rinput.Adv k A) = (out, M)"
  shows "M = prev_op_r I n obs (dnβ ∪ A) pend ∧
    out = [routput.Adv (prev_settled_o obs n (dnβ ∪ A) - prev_settled_o obs n dnβ)] ∧
    claims_of out = prev_settled_o obs n (dnβ ∪ A) - prev_settled_o obs n dnβ"
proof -
  have "out = [routput.Adv (prev_settled_o obs n (dnβ ∪ A) - prev_settled_o obs n dnβ)] ∧
        M = prev_op_r I n obs (dnβ ∪ A) pend"
    using assms unfolding prev_op_r.simps rinput.case by auto
  then show ?thesis by simp
qed

lemma prev_op_r_step_TS:
  assumes "step (prev_op_r I n obs dnβ pend) (rinput.TS i t) = (out, M)"
  shows "M = prev_op_r I n (insert_into_obsseq i t obs) dnβ
           (filter (Not ∘ (λ(v, j). special_certain Temporal.Past I (insert_into_obsseq i t obs) j)) pend) ∧
    out = map (λ(v, j). routput.Val (Suc j) v)
            (filter (λ(v, j). special_certain Temporal.Past I (insert_into_obsseq i t obs) j) pend)
          @ [routput.Adv (prev_settled_o (insert_into_obsseq i t obs) n dnβ - prev_settled_o obs n dnβ)] ∧
    claims_of out = prev_settled_o (insert_into_obsseq i t obs) n dnβ - prev_settled_o obs n dnβ"
proof -
  have peq: "out = map (λ(v, j). routput.Val (Suc j) v)
              (filter (λ(v, j). special_certain Temporal.Past I (insert_into_obsseq i t obs) j) pend)
              @ [routput.Adv (prev_settled_o (insert_into_obsseq i t obs) n dnβ - prev_settled_o obs n dnβ)] ∧
        M = prev_op_r I n (insert_into_obsseq i t obs) dnβ
              (filter (Not ∘ (λ(v, j). special_certain Temporal.Past I (insert_into_obsseq i t obs) j)) pend)"
    using assms unfolding prev_op_r.simps rinput.case Let_def
    by (simp add: partition_filter1 partition_filter2)
  have "claims_of out = prev_settled_o (insert_into_obsseq i t obs) n dnβ - prev_settled_o obs n dnβ"
    unfolding conjunct1[OF peq] claims_of_append
    by (subst claims_of_all_Val_list) auto
  with peq show ?thesis by simp
qed

subsection ‹The batch capstone over the child's tagged outputs›

text ‹Processing the child's step output @{term "map (roi 0) oβ"} (no TS tokens, so @{term tm}
  is constant): the settled deltas telescope, and the emitted verdicts are exactly the Prev
  verdicts of the child's new verdicts @{term "{Val∈oβ}"} — a set-level identity that needs no
  freshness or distinctness, which enter only later at the wiring.›

lemma prev_op_r_steps_VA:
  "wf_previ_r I obs dnβ ooovβ n pend ⟹ rvalid_outputs dnβ n oβ ⟹
   steps (prev_op_r I n obs dnβ pend) (map (roi (0::1)) oβ) = (out, M) ⟹
   (∃pend'. M = prev_op_r I n obs (dnβ ∪ claims_of oβ) pend' ∧
      wf_previ_r I obs (dnβ ∪ claims_of oβ) (ooovβ ∪ {(v, i). routput.Val i v ∈ set oβ}) n pend') ∧
   rvalid_outputs (prev_settled_o obs n dnβ) n out ∧
   {(v, i). routput.Val i v ∈ set out} = prev_emitted_o I obs {(v, i). routput.Val i v ∈ set oβ} ∧
   claims_of out = prev_settled_o obs n (dnβ ∪ claims_of oβ) - prev_settled_o obs n dnβ"
proof (induct oβ arbitrary: dnβ ooovβ out M pend)
  case Nil
  then have "out = []" "M = prev_op_r I n obs dnβ pend" by simp_all
  then show ?case using Nil.prems(1) by (auto simp: prev_emitted_o_def)
next
  case (Cons z os)
  obtain o1 M1 where s1: "step (prev_op_r I n obs dnβ pend) (roi (0::1) z) = (o1, M1)" by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 (map (roi (0::1)) os) = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (prev_op_r I n obs dnβ pend) (map (roi (0::1)) (z # os)) = (o1 @ o2, M2)"
    by (simp only: list.map steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" and MM: "M = M2" using Cons.prems(3) decomp by simp_all
  show ?case
  proof (cases z)
    case (Val i v)
    have hv: "(v, i) ∉ dnβ" and lv: "length v = n" and vo': "rvalid_outputs dnβ n os"
      using Cons.prems(2) unfolding Val by auto
    have s1v: "step (prev_op_r I n obs dnβ pend) (rinput.Val 0 i v) = (o1, M1)"
      using s1 unfolding Val roi.simps .
    from prev_op_r_step_Val[OF s1v] have
      o1eq: "o1 = (if special_certain Temporal.Past I obs i then [routput.Val (Suc i) v] else [])" and
      M1eq: "M1 = prev_op_r I n obs dnβ (if special_certain Temporal.Past I obs i then pend else pend @ [(v, i)])" and
      cl1: "claims_of o1 = {}" by auto
    have wf1: "wf_previ_r I obs dnβ (insert (v, i) ooovβ) n
                 (if special_certain Temporal.Past I obs i then pend else pend @ [(v, i)])"
      using Cons.prems(1) lv unfolding wf_previ_r_def
      by (cases "special_certain Temporal.Past I obs i") auto
    from Cons.hyps[OF wf1 vo' s2[unfolded M1eq]] obtain pend2 where
      IHstate: "M2 = prev_op_r I n obs (dnβ ∪ claims_of os) pend2"
        "wf_previ_r I obs (dnβ ∪ claims_of os)
           (insert (v, i) ooovβ ∪ {(w, j). routput.Val j w ∈ set os}) n pend2" and
      IHvo: "rvalid_outputs (prev_settled_o obs n dnβ) n o2" and
      IHvd: "{(w, j). routput.Val j w ∈ set o2} = prev_emitted_o I obs {(w, j). routput.Val j w ∈ set os}" and
      IHcl: "claims_of o2 = prev_settled_o obs n (dnβ ∪ claims_of os) - prev_settled_o obs n dnβ" by blast
    have notin: "(v, Suc i) ∉ prev_settled_o obs n dnβ" using hv by (auto simp: prev_settled_o_def)
    show ?thesis
    proof (intro conjI)
      have setq: "insert (v, i) ooovβ ∪ {(w, j). routput.Val j w ∈ set os}
                = ooovβ ∪ {(w, j). routput.Val j w ∈ set (z # os)}" unfolding Val by auto
      show "∃pend'. M = prev_op_r I n obs (dnβ ∪ claims_of (z # os)) pend' ∧
          wf_previ_r I obs (dnβ ∪ claims_of (z # os))
            (ooovβ ∪ {(w, j). routput.Val j w ∈ set (z # os)}) n pend'"
        using IHstate MM setq unfolding Val by auto
      have vo_o1: "rvalid_outputs (prev_settled_o obs n dnβ) n o1"
        unfolding o1eq using notin lv by auto
      have rd: "rout_D (prev_settled_o obs n dnβ) o1 = prev_settled_o obs n dnβ"
        unfolding o1eq by (simp split: if_splits)
      show "rvalid_outputs (prev_settled_o obs n dnβ) n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      have o1set: "{(w, j). routput.Val j w ∈ set o1}
                 = (if special_certain Temporal.Past I obs i then {(v, Suc i)} else {})"
        unfolding o1eq by (auto split: if_splits)
      have vset: "{(w, j). routput.Val j w ∈ set (z # os)}
                = insert (v, i) {(w, j). routput.Val j w ∈ set os}"
        unfolding Val by auto
      show "{(w, j). routput.Val j w ∈ set out} = prev_emitted_o I obs {(w, j). routput.Val j w ∈ set (z # os)}"
        unfolding OUT val_set_append o1set vset prev_emitted_o_insert IHvd by simp
      show "claims_of out = prev_settled_o obs n (dnβ ∪ claims_of (z # os)) - prev_settled_o obs n dnβ"
        unfolding OUT Val claims_of_append cl1 IHcl by simp
    qed
  next
    case (Adv A)
    have fr: "A ∩ dnβ = {}" and vo': "rvalid_outputs (dnβ ∪ A) n os"
      using Cons.prems(2) unfolding Adv by auto
    have s1a: "step (prev_op_r I n obs dnβ pend) (rinput.Adv 0 A) = (o1, M1)"
      using s1 unfolding Adv roi.simps .
    from prev_op_r_step_Adv[OF s1a] have
      M1eq: "M1 = prev_op_r I n obs (dnβ ∪ A) pend" and
      o1eq: "o1 = [routput.Adv (prev_settled_o obs n (dnβ ∪ A) - prev_settled_o obs n dnβ)]" and
      cl1: "claims_of o1 = prev_settled_o obs n (dnβ ∪ A) - prev_settled_o obs n dnβ" by auto
    have wf1: "wf_previ_r I obs (dnβ ∪ A) ooovβ n pend"
      using Cons.prems(1) fr unfolding wf_previ_r_def by auto
    from Cons.hyps[OF wf1 vo' s2[unfolded M1eq]] obtain pend2 where
      IHstate: "M2 = prev_op_r I n obs ((dnβ ∪ A) ∪ claims_of os) pend2"
        "wf_previ_r I obs ((dnβ ∪ A) ∪ claims_of os) (ooovβ ∪ {(w, j). routput.Val j w ∈ set os}) n pend2" and
      IHvo: "rvalid_outputs (prev_settled_o obs n (dnβ ∪ A)) n o2" and
      IHvd: "{(w, j). routput.Val j w ∈ set o2} = prev_emitted_o I obs {(w, j). routput.Val j w ∈ set os}" and
      IHcl: "claims_of o2 = prev_settled_o obs n ((dnβ ∪ A) ∪ claims_of os) - prev_settled_o obs n (dnβ ∪ A)" by blast
    have sub1: "prev_settled_o obs n dnβ ⊆ prev_settled_o obs n (dnβ ∪ A)" by (rule prev_settled_o_mono_dn) auto
    have sub2: "prev_settled_o obs n (dnβ ∪ A) ⊆ prev_settled_o obs n ((dnβ ∪ A) ∪ claims_of os)"
      by (rule prev_settled_o_mono_dn) auto
    show ?thesis
    proof (intro conjI)
      show "∃pend'. M = prev_op_r I n obs (dnβ ∪ claims_of (z # os)) pend' ∧
          wf_previ_r I obs (dnβ ∪ claims_of (z # os))
            (ooovβ ∪ {(w, j). routput.Val j w ∈ set (z # os)}) n pend'"
        using IHstate MM unfolding Adv by (auto simp: claims_of_append Un_assoc)
      have rd: "rout_D (prev_settled_o obs n dnβ) o1 = prev_settled_o obs n (dnβ ∪ A)"
        unfolding o1eq using sub1 by (auto simp: rout_D_conv)
      have vo_o1: "rvalid_outputs (prev_settled_o obs n dnβ) n o1"
        unfolding o1eq by auto
      show "rvalid_outputs (prev_settled_o obs n dnβ) n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      show "{(w, j). routput.Val j w ∈ set out} = prev_emitted_o I obs {(w, j). routput.Val j w ∈ set (z # os)}"
        unfolding OUT Adv using IHvd o1eq by auto
      have "claims_of out = (prev_settled_o obs n (dnβ ∪ A) - prev_settled_o obs n dnβ)
              ∪ (prev_settled_o obs n ((dnβ ∪ A) ∪ claims_of os) - prev_settled_o obs n (dnβ ∪ A))"
        unfolding OUT claims_of_append cl1 IHcl by simp
      also have "… = prev_settled_o obs n ((dnβ ∪ A) ∪ claims_of os) - prev_settled_o obs n dnβ"
        using sub1 sub2 by blast
      finally show "claims_of out = prev_settled_o obs n (dnβ ∪ claims_of (z # os)) - prev_settled_o obs n dnβ"
        unfolding Adv by (simp add: claims_of_append Un_assoc)
    qed
  qed
qed

subsection ‹The TS transition under the coupling›

text ‹A ‹TS i t› pin reaches the operator through @{const rii}.  Under the coupling the insert
  preconditions hold (@{thm [source] robs_reflects_TS_conditions}), certainty only grows, it is
  frozen at points whose timestamps are already known (pinned ranges), and hence a flushed
  pending verdict is fresh: had its two window points both been known, it would have been
  certain (or impossible) already.›

lemma special_certain_TS_mono:
  assumes refl: "robs_reflects π obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS i t) π = Some π'"
      and c: "special_certain mode I obs j"
  shows "special_certain mode I (insert_into_obsseq i t obs) j"
proof -
  have nl: "⋀u. obs ! (find_index_obs i compare_tp obs) ≠ Literal i u"
    and lo: "fst (to_ts_range (obs ! (find_index_obs i compare_tp obs))) ≤ t"
    and hi: "enat t ≤ snd (to_ts_range (obs ! (find_index_obs i compare_tp obs)))"
    using robs_reflects_TS_conditions[OF refl wfobs ext] by blast+
  show ?thesis by (rule special_certain_obs_mono[OF wfobs nl lo hi c])
qed

lemma special_certain_TS_det_Past:
  assumes refl: "robs_reflects π obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS i t) π = Some π'"
      and kj: "obs_known obs j" and ksj: "obs_known obs (Suc j)"
  shows "special_certain Temporal.Past I (insert_into_obsseq i t obs) j
       = special_certain Temporal.Past I obs j"
proof -
  have nl: "⋀u. obs ! (find_index_obs i compare_tp obs) ≠ Literal i u"
    and lo: "fst (to_ts_range (obs ! (find_index_obs i compare_tp obs))) ≤ t"
    and hi: "enat t ≤ snd (to_ts_range (obs ! (find_index_obs i compare_tp obs)))"
    using robs_reflects_TS_conditions[OF refl wfobs ext] by blast+
  have e1: "approximate_ts j (insert_into_obsseq i t obs) = approximate_ts j obs"
    by (rule approximate_ts_insert_exact[OF wfobs nl lo hi obs_known_exact[OF kj]])
  have e2: "approximate_ts (j + 1) (insert_into_obsseq i t obs) = approximate_ts (j + 1) obs"
    by (rule approximate_ts_insert_exact[OF wfobs nl lo hi obs_known_exact[OF ksj[unfolded Suc_eq_plus1]]])
  show ?thesis
    unfolding special_certain_def tp_qualifies_def using e1 e2 by simp
qed

lemma prev_flush_fresh:
  assumes refl: "robs_reflects π obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS i t) π = Some π'"
      and nc: "¬ special_certain Temporal.Past I obs j"
      and c': "special_certain Temporal.Past I (insert_into_obsseq i t obs) j"
  shows "(v, Suc j) ∉ prev_settled_o obs n dnβ"
proof
  assume "(v, Suc j) ∈ prev_settled_o obs n dnβ"
  then have kj: "obs_known obs j" and ksj: "obs_known obs (Suc j)"
    unfolding prev_settled_o_def by auto
  have "special_certain Temporal.Past I (insert_into_obsseq i t obs) j
      = special_certain Temporal.Past I obs j"
    by (rule special_certain_TS_det_Past[OF refl wfobs ext kj ksj])
  then show False using nc c' by simp
qed

lemma wf_previ_r_TS:
  assumes wf: "wf_previ_r I obs dnβ ooovβ n pend"
      and refl: "robs_reflects π obs"
      and ext: "extend_rt (rpin.TS i t) π = Some π'"
  shows "wf_previ_r I (insert_into_obsseq i t obs) dnβ ooovβ n
           (filter (Not ∘ (λ(v, j). special_certain Temporal.Past I (insert_into_obsseq i t obs) j)) pend)"
proof -
  have wfobs: "wf_obs_seq obs" and pnd: "set pend = {(v, j). (v, j) ∈ ooovβ ∧ ¬ special_certain Temporal.Past I obs j}"
    and ln: "∀(v, _) ∈ ooovβ. length v = n"
    using wf unfolding wf_previ_r_def by auto
  have nl: "⋀u. obs ! (find_index_obs i compare_tp obs) ≠ Literal i u"
    and lo: "fst (to_ts_range (obs ! (find_index_obs i compare_tp obs))) ≤ t"
    and hi: "enat t ≤ snd (to_ts_range (obs ! (find_index_obs i compare_tp obs)))"
    using robs_reflects_TS_conditions[OF refl wfobs ext] by blast+
  have wfobs': "wf_obs_seq (insert_into_obsseq i t obs)"
    by (rule wf_obs_seq_insert_into_obsseq[OF wfobs nl lo hi])
  have mono: "⋀j. special_certain Temporal.Past I obs j ⟹
                  special_certain Temporal.Past I (insert_into_obsseq i t obs) j"
    using special_certain_TS_mono[OF refl wfobs ext] by blast
  have "set (filter (Not ∘ (λ(v, j). special_certain Temporal.Past I (insert_into_obsseq i t obs) j)) pend)
      = {(v, j). (v, j) ∈ ooovβ ∧ ¬ special_certain Temporal.Past I (insert_into_obsseq i t obs) j}"
    unfolding set_filter pnd using mono by auto
  then show ?thesis using wfobs' ln unfolding wf_previ_r_def by simp
qed

lemma prev_flush_emitted_delta:
  assumes wf: "wf_previ_r I obs dnβ ooovβ n pend"
      and refl: "robs_reflects π obs" and ext: "extend_rt (rpin.TS i t) π = Some π'"
  shows "{(w, j). routput.Val j w ∈ set (map (λ(v, j). routput.Val (Suc j) v)
           (filter (λ(v, j). special_certain Temporal.Past I (insert_into_obsseq i t obs) j) pend))}
       = prev_emitted_o I (insert_into_obsseq i t obs) ooovβ - prev_emitted_o I obs ooovβ"
proof -
  have wfobs: "wf_obs_seq obs"
    and pnd: "set pend = {(v, j). (v, j) ∈ ooovβ ∧ ¬ special_certain Temporal.Past I obs j}"
    using wf unfolding wf_previ_r_def by auto
  have mono: "⋀j. special_certain Temporal.Past I obs j ⟹
                  special_certain Temporal.Past I (insert_into_obsseq i t obs) j"
    using special_certain_TS_mono[OF refl wfobs ext] by blast
  have lhs: "{(w, j). routput.Val j w ∈ set (map (λ(v, j). routput.Val (Suc j) v)
           (filter (λ(v, j). special_certain Temporal.Past I (insert_into_obsseq i t obs) j) pend))}
      = {(v, Suc j) | v j. (v, j) ∈ set pend ∧ special_certain Temporal.Past I (insert_into_obsseq i t obs) j}"
    by (auto simp: image_iff)
  show ?thesis
    unfolding lhs pnd prev_emitted_o_def using mono by auto
qed

subsection ‹The composite: a ‹TS› pin followed by the child batch›

lemma prev_op_r_steps_TS_batch:
  assumes wf: "wf_previ_r I obs dnβ ooovβ n pend"
      and refl: "robs_reflects π obs"
      and ext: "extend_rt (rpin.TS i t) π = Some π'"
      and vo: "rvalid_outputs dnβ n oβ"
      and st: "steps (prev_op_r I n obs dnβ pend) (rinput.TS i t # map (roi (0::1)) oβ) = (out, M)"
  shows "(∃pend'. M = prev_op_r I n (insert_into_obsseq i t obs) (dnβ ∪ claims_of oβ) pend' ∧
      wf_previ_r I (insert_into_obsseq i t obs) (dnβ ∪ claims_of oβ)
        (ooovβ ∪ {(v, k). routput.Val k v ∈ set oβ}) n pend') ∧
   rvalid_outputs (prev_settled_o obs n dnβ) n out ∧
   {(v, k). routput.Val k v ∈ set out}
     = (prev_emitted_o I (insert_into_obsseq i t obs) ooovβ - prev_emitted_o I obs ooovβ)
       ∪ prev_emitted_o I (insert_into_obsseq i t obs) {(v, k). routput.Val k v ∈ set oβ} ∧
   claims_of out = prev_settled_o (insert_into_obsseq i t obs) n (dnβ ∪ claims_of oβ)
                 - prev_settled_o obs n dnβ"
proof -
  let ?obs' = "insert_into_obsseq i t obs"
  let ?c' = "λ(v, j). special_certain Temporal.Past I ?obs' j"
  obtain o1 M1 where s1: "step (prev_op_r I n obs dnβ pend) (rinput.TS i t) = (o1, M1)"
    by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 (map (roi (0::1)) oβ) = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (prev_op_r I n obs dnβ pend) (rinput.TS i t # map (roi (0::1)) oβ) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" and MM: "M = M2" using st decomp by simp_all
  from prev_op_r_step_TS[OF s1] have
    M1eq: "M1 = prev_op_r I n ?obs' dnβ (filter (Not ∘ ?c') pend)" and
    o1eq: "o1 = map (λ(v, j). routput.Val (Suc j) v) (filter ?c' pend)
             @ [routput.Adv (prev_settled_o ?obs' n dnβ - prev_settled_o obs n dnβ)]" and
    cl1: "claims_of o1 = prev_settled_o ?obs' n dnβ - prev_settled_o obs n dnβ" by auto
  have wfobs: "wf_obs_seq obs"
    and pnd: "set pend = {(v, j). (v, j) ∈ ooovβ ∧ ¬ special_certain Temporal.Past I obs j}"
    and ln: "∀(v, _) ∈ ooovβ. length v = n"
    using wf unfolding wf_previ_r_def by auto
  have wf1: "wf_previ_r I ?obs' dnβ ooovβ n (filter (Not ∘ ?c') pend)"
    by (rule wf_previ_r_TS[OF wf refl ext])
  from prev_op_r_steps_VA[OF wf1 vo s2[unfolded M1eq]] obtain pend2 where
    Bstate: "M2 = prev_op_r I n ?obs' (dnβ ∪ claims_of oβ) pend2"
      "wf_previ_r I ?obs' (dnβ ∪ claims_of oβ) (ooovβ ∪ {(v, k). routput.Val k v ∈ set oβ}) n pend2" and
    Bvo: "rvalid_outputs (prev_settled_o ?obs' n dnβ) n o2" and
    Bvd: "{(v, k). routput.Val k v ∈ set o2} = prev_emitted_o I ?obs' {(v, k). routput.Val k v ∈ set oβ}" and
    Bcl: "claims_of o2 = prev_settled_o ?obs' n (dnβ ∪ claims_of oβ) - prev_settled_o ?obs' n dnβ"
    by blast
  have refl': "robs_reflects π' ?obs'" by (rule robs_reflects_TS[OF refl wfobs ext])
  have smono: "prev_settled_o obs n dnβ ⊆ prev_settled_o ?obs' n dnβ"
    unfolding prev_settled_o_rt[OF refl] prev_settled_o_rt[OF refl']
    by (rule prev_settled_mono_tm[OF extend_rt_TS_rτ_le[OF ext]])
  show ?thesis
  proof (intro conjI)
    show "∃pend'. M = prev_op_r I n ?obs' (dnβ ∪ claims_of oβ) pend' ∧
        wf_previ_r I ?obs' (dnβ ∪ claims_of oβ) (ooovβ ∪ {(v, k). routput.Val k v ∈ set oβ}) n pend'"
      using Bstate MM by auto
    have voflush: "rvalid_outputs (prev_settled_o obs n dnβ) n
        (map (λ(v, j). routput.Val (Suc j) v) (filter ?c' pend))"
    proof (rule rvalid_outputs_all_Val_gen)
      show "∀z ∈ set (map (λ(v, j). routput.Val (Suc j) v) (filter ?c' pend)).
              ∃k w. z = routput.Val k w ∧ (w, k) ∉ prev_settled_o obs n dnβ ∧ length w = n"
      proof
        fix z assume "z ∈ set (map (λ(v, j). routput.Val (Suc j) v) (filter ?c' pend))"
        then obtain v j where zvj: "z = routput.Val (Suc j) v" and mem: "(v, j) ∈ set pend"
          and c': "special_certain Temporal.Past I ?obs' j" by auto
        have nc: "¬ special_certain Temporal.Past I obs j" and inv: "(v, j) ∈ ooovβ"
          using mem unfolding pnd by auto
        have fresh: "(v, Suc j) ∉ prev_settled_o obs n dnβ"
          by (rule prev_flush_fresh[OF refl wfobs ext nc c'])
        have lw: "length v = n" using inv ln by auto
        show "∃k w. z = routput.Val k w ∧ (w, k) ∉ prev_settled_o obs n dnβ ∧ length w = n"
          using zvj fresh lw by blast
      qed
    qed
    have rdflush: "rout_D (prev_settled_o obs n dnβ)
        (map (λ(v, j). routput.Val (Suc j) v) (filter ?c' pend)) = prev_settled_o obs n dnβ"
      unfolding rout_D_conv by (subst claims_of_all_Val_list) auto
    have voA: "rvalid_outputs (prev_settled_o obs n dnβ) n
        [routput.Adv (prev_settled_o ?obs' n dnβ - prev_settled_o obs n dnβ)]"
      by auto
    have vo_o1: "rvalid_outputs (prev_settled_o obs n dnβ) n o1"
      unfolding o1eq rvalid_outputs_append_iff rdflush using voflush voA by simp
    have rd1: "rout_D (prev_settled_o obs n dnβ) o1 = prev_settled_o ?obs' n dnβ"
      unfolding rout_D_conv cl1 using smono by auto
    show "rvalid_outputs (prev_settled_o obs n dnβ) n out"
      unfolding OUT rvalid_outputs_append_iff rd1 using vo_o1 Bvo by simp
    have o1vals: "{(v, k). routput.Val k v ∈ set o1}
        = {(v, k). routput.Val k v ∈ set (map (λ(v, j). routput.Val (Suc j) v) (filter ?c' pend))}"
      unfolding o1eq by auto
    show "{(v, k). routput.Val k v ∈ set out}
        = (prev_emitted_o I ?obs' ooovβ - prev_emitted_o I obs ooovβ)
          ∪ prev_emitted_o I ?obs' {(v, k). routput.Val k v ∈ set oβ}"
      unfolding OUT val_set_append o1vals Bvd
      unfolding prev_flush_emitted_delta[OF wf refl ext] ..
    have "claims_of out = (prev_settled_o ?obs' n dnβ - prev_settled_o obs n dnβ)
            ∪ (prev_settled_o ?obs' n (dnβ ∪ claims_of oβ) - prev_settled_o ?obs' n dnβ)"
      unfolding OUT claims_of_append cl1 Bcl by simp
    also have "… = prev_settled_o ?obs' n (dnβ ∪ claims_of oβ) - prev_settled_o obs n dnβ"
      using smono prev_settled_o_mono_dn[of dnβ "dnβ ∪ claims_of oβ" ?obs' n] by blast
    finally show "claims_of out = prev_settled_o ?obs' n (dnβ ∪ claims_of oβ) - prev_settled_o obs n dnβ" .
  qed
qed

section ‹The Next operator — the Future dual›

text ‹A child verdict at @{term "Suc i"} supports the Next verdict at @{term i}; a child verdict
  at ‹0› has no target and is dropped.  Point @{term i} settles once both its own and its
  successor's timestamps are known and @{term "(v, Suc i)"} is settled in the child — no point-‹0›
  special case, since the successor always exists.  The arity conjunct is kept for uniformity.›

definition next_settled :: "(tp ⇀ nat) ⇒ nat ⇒ ('a list × nat) set ⇒ ('a list × nat) set" where
  "next_settled tm n dnβ = {(v, i). length v = n ∧ tm i ≠ None ∧ tm (Suc i) ≠ None ∧
     (v, Suc i) ∈ dnβ}"

definition next_emitted :: "ℐ ⇒ (tp ⇀ nat) ⇒ ('a list × nat) set ⇒ ('a list × nat) set" where
  "next_emitted I tm ooovβ = {(v, i) | v i. (v, Suc i) ∈ ooovβ ∧ next_qual I tm i}"

lemma next_settled_mono_tm: "tm ⊆⇩m tm' ⟹ next_settled tm n dnβ ⊆ next_settled tm' n dnβ"
  by (auto simp: next_settled_def map_le_def dom_def)

lemma next_settled_mono_dn: "dnβ ⊆ dnβ' ⟹ next_settled tm n dnβ ⊆ next_settled tm n dnβ'"
  by (auto simp: next_settled_def)

lemma next_settled_arity: "(v, i) ∈ next_settled tm n dnβ ⟹ length v = n"
  by (auto simp: next_settled_def)

lemma next_emitted_mono: "A ⊆ B ⟹ next_emitted I tm A ⊆ next_emitted I tm B"
  by (auto simp: next_emitted_def)

lemma next_emitted_split:
  assumes sub: "B ⊆ A"
  shows "next_emitted I tm' A - next_emitted I tm B
       = (next_emitted I tm' B - next_emitted I tm B) ∪ next_emitted I tm' (A - B)"
proof -
  have dis: "next_emitted I tm' (A - B) ∩ next_emitted I tm B = {}"
    by (auto simp: next_emitted_def)
  have un: "next_emitted I tm' A = next_emitted I tm' B ∪ next_emitted I tm' (A - B)"
    using sub by (auto simp: next_emitted_def)
  show ?thesis unfolding un using dis by blast
qed

subsection ‹Operator-side twins and coupling›

definition next_settled_o :: "obs_seq ⇒ nat ⇒ ('a list × nat) set ⇒ ('a list × nat) set" where
  "next_settled_o obs n dnβ = {(v, i). length v = n ∧ obs_known obs i ∧ obs_known obs (Suc i) ∧
     (v, Suc i) ∈ dnβ}"

definition next_emitted_o :: "ℐ ⇒ obs_seq ⇒ ('a list × nat) set ⇒ ('a list × nat) set" where
  "next_emitted_o I obs ooovβ =
     {(v, i) | v i. (v, Suc i) ∈ ooovβ ∧ special_certain Temporal.Future I obs (Suc i)}"

lemma next_settled_o_mono_dn: "dnβ ⊆ dnβ' ⟹ next_settled_o obs n dnβ ⊆ next_settled_o obs n dnβ'"
  by (auto simp: next_settled_o_def)

lemma next_emitted_o_insert:
  "next_emitted_o I obs (insert (v, j) A)
     = (if j ≠ 0 ∧ special_certain Temporal.Future I obs j then {(v, j - 1)} else {})
       ∪ next_emitted_o I obs A"
  by (cases j) (auto simp: next_emitted_o_def)

lemma next_settled_o_rt:
  "robs_reflects π obs ⟹ next_settled_o obs n dnβ = next_settled (rτ π) n dnβ"
  unfolding next_settled_o_def next_settled_def by (simp add: obs_known_rt)

lemma next_emitted_o_rt:
  "robs_reflects π obs ⟹ next_emitted_o I obs ooovβ = next_emitted I (rτ π) ooovβ"
  unfolding next_emitted_o_def next_emitted_def
  by (simp add: special_certain_rt_Future)

subsection ‹The operator, its invariant, and the step lemmas›

primcorec next_op_r ::
  "ℐ ⇒ nat ⇒ obs_seq ⇒ ('a list × nat) set ⇒ ('a list × nat) list ⇒ 'a runary_operator" where
  "next_op_r I n obs dnβ pend = Op (λy. case y of
     rinput.Val k j v ⇒
       (if j = 0 then ([], next_op_r I n obs dnβ pend)
        else if special_certain Temporal.Future I obs j
        then ([routput.Val (j - 1) v], next_op_r I n obs dnβ pend)
        else ([], next_op_r I n obs dnβ (pend @ [(v, j)])))
   | rinput.Adv k A ⇒
       ([routput.Adv (next_settled_o obs n (dnβ ∪ A) - next_settled_o obs n dnβ)],
        next_op_r I n obs (dnβ ∪ A) pend)
   | rinput.TS i t ⇒
       (let obs' = insert_into_obsseq i t obs;
            fp = List.partition (λ(v, j). special_certain Temporal.Future I obs' j) pend
        in (map (λ(v, j). routput.Val (j - 1) v) (fst fp)
              @ [routput.Adv (next_settled_o obs' n dnβ - next_settled_o obs n dnβ)],
            next_op_r I n obs' dnβ (snd fp))))"

definition wf_nexti_r ::
  "ℐ ⇒ obs_seq ⇒ ('a list × nat) set ⇒ ('a list × nat) set ⇒ nat ⇒ ('a list × nat) list ⇒ bool" where
  "wf_nexti_r I obs dnβ ooovβ n pend ⟷
     wf_obs_seq obs ∧
     set pend = {(v, j). (v, j) ∈ ooovβ ∧ j ≠ 0 ∧ ¬ special_certain Temporal.Future I obs j} ∧
     (∀(v, _) ∈ ooovβ. length v = n)"

lemma next_op_r_step_Val:
  assumes "step (next_op_r I n obs dnβ pend) (rinput.Val k j v) = (out, M)"
  shows "out = (if j ≠ 0 ∧ special_certain Temporal.Future I obs j
                then [routput.Val (j - 1) v] else []) ∧
    M = next_op_r I n obs dnβ
          (if j = 0 ∨ special_certain Temporal.Future I obs j then pend else pend @ [(v, j)]) ∧
    claims_of out = {}"
proof -
  have "out = (if j ≠ 0 ∧ special_certain Temporal.Future I obs j
               then [routput.Val (j - 1) v] else []) ∧
        M = next_op_r I n obs dnβ
              (if j = 0 ∨ special_certain Temporal.Future I obs j then pend else pend @ [(v, j)])"
    using assms unfolding next_op_r.simps rinput.case by (auto split: if_splits)
  then show ?thesis by (auto split: if_splits)
qed

lemma next_op_r_step_Adv:
  assumes "step (next_op_r I n obs dnβ pend) (rinput.Adv k A) = (out, M)"
  shows "M = next_op_r I n obs (dnβ ∪ A) pend ∧
    out = [routput.Adv (next_settled_o obs n (dnβ ∪ A) - next_settled_o obs n dnβ)] ∧
    claims_of out = next_settled_o obs n (dnβ ∪ A) - next_settled_o obs n dnβ"
proof -
  have "out = [routput.Adv (next_settled_o obs n (dnβ ∪ A) - next_settled_o obs n dnβ)] ∧
        M = next_op_r I n obs (dnβ ∪ A) pend"
    using assms unfolding next_op_r.simps rinput.case by auto
  then show ?thesis by simp
qed

lemma next_op_r_step_TS:
  assumes "step (next_op_r I n obs dnβ pend) (rinput.TS i t) = (out, M)"
  shows "M = next_op_r I n (insert_into_obsseq i t obs) dnβ
           (filter (Not ∘ (λ(v, j). special_certain Temporal.Future I (insert_into_obsseq i t obs) j)) pend) ∧
    out = map (λ(v, j). routput.Val (j - 1) v)
            (filter (λ(v, j). special_certain Temporal.Future I (insert_into_obsseq i t obs) j) pend)
          @ [routput.Adv (next_settled_o (insert_into_obsseq i t obs) n dnβ - next_settled_o obs n dnβ)] ∧
    claims_of out = next_settled_o (insert_into_obsseq i t obs) n dnβ - next_settled_o obs n dnβ"
proof -
  have peq: "out = map (λ(v, j). routput.Val (j - 1) v)
              (filter (λ(v, j). special_certain Temporal.Future I (insert_into_obsseq i t obs) j) pend)
              @ [routput.Adv (next_settled_o (insert_into_obsseq i t obs) n dnβ - next_settled_o obs n dnβ)] ∧
        M = next_op_r I n (insert_into_obsseq i t obs) dnβ
              (filter (Not ∘ (λ(v, j). special_certain Temporal.Future I (insert_into_obsseq i t obs) j)) pend)"
    using assms unfolding next_op_r.simps rinput.case Let_def
    by (simp add: partition_filter1 partition_filter2)
  have "claims_of out = next_settled_o (insert_into_obsseq i t obs) n dnβ - next_settled_o obs n dnβ"
    unfolding conjunct1[OF peq] claims_of_append
    by (subst claims_of_all_Val_list) auto
  with peq show ?thesis by simp
qed

subsection ‹The batch capstone›

lemma next_op_r_steps_VA:
  "wf_nexti_r I obs dnβ ooovβ n pend ⟹ rvalid_outputs dnβ n oβ ⟹
   steps (next_op_r I n obs dnβ pend) (map (roi (0::1)) oβ) = (out, M) ⟹
   (∃pend'. M = next_op_r I n obs (dnβ ∪ claims_of oβ) pend' ∧
      wf_nexti_r I obs (dnβ ∪ claims_of oβ) (ooovβ ∪ {(v, i). routput.Val i v ∈ set oβ}) n pend') ∧
   rvalid_outputs (next_settled_o obs n dnβ) n out ∧
   {(v, i). routput.Val i v ∈ set out} = next_emitted_o I obs {(v, i). routput.Val i v ∈ set oβ} ∧
   claims_of out = next_settled_o obs n (dnβ ∪ claims_of oβ) - next_settled_o obs n dnβ"
proof (induct oβ arbitrary: dnβ ooovβ out M pend)
  case Nil
  then have "out = []" "M = next_op_r I n obs dnβ pend" by simp_all
  then show ?case using Nil.prems(1) by (auto simp: next_emitted_o_def)
next
  case (Cons z os)
  obtain o1 M1 where s1: "step (next_op_r I n obs dnβ pend) (roi (0::1) z) = (o1, M1)" by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 (map (roi (0::1)) os) = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (next_op_r I n obs dnβ pend) (map (roi (0::1)) (z # os)) = (o1 @ o2, M2)"
    by (simp only: list.map steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" and MM: "M = M2" using Cons.prems(3) decomp by simp_all
  show ?case
  proof (cases z)
    case (Val j v)
    have hv: "(v, j) ∉ dnβ" and lv: "length v = n" and vo': "rvalid_outputs dnβ n os"
      using Cons.prems(2) unfolding Val by auto
    have s1v: "step (next_op_r I n obs dnβ pend) (rinput.Val 0 j v) = (o1, M1)"
      using s1 unfolding Val roi.simps .
    from next_op_r_step_Val[OF s1v] have
      o1eq: "o1 = (if j ≠ 0 ∧ special_certain Temporal.Future I obs j
                   then [routput.Val (j - 1) v] else [])" and
      M1eq: "M1 = next_op_r I n obs dnβ
               (if j = 0 ∨ special_certain Temporal.Future I obs j then pend else pend @ [(v, j)])" and
      cl1: "claims_of o1 = {}" by auto
    have wf1: "wf_nexti_r I obs dnβ (insert (v, j) ooovβ) n
                 (if j = 0 ∨ special_certain Temporal.Future I obs j then pend else pend @ [(v, j)])"
      using Cons.prems(1) lv unfolding wf_nexti_r_def by (auto split: if_splits)
    from Cons.hyps[OF wf1 vo' s2[unfolded M1eq]] obtain pend2 where
      IHstate: "M2 = next_op_r I n obs (dnβ ∪ claims_of os) pend2"
        "wf_nexti_r I obs (dnβ ∪ claims_of os)
           (insert (v, j) ooovβ ∪ {(w, k). routput.Val k w ∈ set os}) n pend2" and
      IHvo: "rvalid_outputs (next_settled_o obs n dnβ) n o2" and
      IHvd: "{(w, k). routput.Val k w ∈ set o2} = next_emitted_o I obs {(w, k). routput.Val k w ∈ set os}" and
      IHcl: "claims_of o2 = next_settled_o obs n (dnβ ∪ claims_of os) - next_settled_o obs n dnβ" by blast
    have notin: "j ≠ 0 ⟹ (v, j - 1) ∉ next_settled_o obs n dnβ"
      using hv by (cases j) (auto simp: next_settled_o_def)
    show ?thesis
    proof (intro conjI)
      have setq: "insert (v, j) ooovβ ∪ {(w, k). routput.Val k w ∈ set os}
                = ooovβ ∪ {(w, k). routput.Val k w ∈ set (z # os)}" unfolding Val by auto
      show "∃pend'. M = next_op_r I n obs (dnβ ∪ claims_of (z # os)) pend' ∧
          wf_nexti_r I obs (dnβ ∪ claims_of (z # os))
            (ooovβ ∪ {(w, k). routput.Val k w ∈ set (z # os)}) n pend'"
        using IHstate MM setq unfolding Val by auto
      have vo_o1: "rvalid_outputs (next_settled_o obs n dnβ) n o1"
        unfolding o1eq using notin lv by (auto split: if_splits)
      have rd: "rout_D (next_settled_o obs n dnβ) o1 = next_settled_o obs n dnβ"
        unfolding o1eq by (simp split: if_splits)
      show "rvalid_outputs (next_settled_o obs n dnβ) n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      have o1set: "{(w, k). routput.Val k w ∈ set o1}
                 = (if j ≠ 0 ∧ special_certain Temporal.Future I obs j then {(v, j - 1)} else {})"
        unfolding o1eq by (auto split: if_splits)
      have vset: "{(w, k). routput.Val k w ∈ set (z # os)}
                = insert (v, j) {(w, k). routput.Val k w ∈ set os}"
        unfolding Val by auto
      show "{(w, k). routput.Val k w ∈ set out} = next_emitted_o I obs {(w, k). routput.Val k w ∈ set (z # os)}"
        unfolding OUT val_set_append o1set vset next_emitted_o_insert IHvd by simp
      show "claims_of out = next_settled_o obs n (dnβ ∪ claims_of (z # os)) - next_settled_o obs n dnβ"
        unfolding OUT Val claims_of_append cl1 IHcl by simp
    qed
  next
    case (Adv A)
    have fr: "A ∩ dnβ = {}" and vo': "rvalid_outputs (dnβ ∪ A) n os"
      using Cons.prems(2) unfolding Adv by auto
    have s1a: "step (next_op_r I n obs dnβ pend) (rinput.Adv 0 A) = (o1, M1)"
      using s1 unfolding Adv roi.simps .
    from next_op_r_step_Adv[OF s1a] have
      M1eq: "M1 = next_op_r I n obs (dnβ ∪ A) pend" and
      o1eq: "o1 = [routput.Adv (next_settled_o obs n (dnβ ∪ A) - next_settled_o obs n dnβ)]" and
      cl1: "claims_of o1 = next_settled_o obs n (dnβ ∪ A) - next_settled_o obs n dnβ" by auto
    have wf1: "wf_nexti_r I obs (dnβ ∪ A) ooovβ n pend"
      using Cons.prems(1) fr unfolding wf_nexti_r_def by auto
    from Cons.hyps[OF wf1 vo' s2[unfolded M1eq]] obtain pend2 where
      IHstate: "M2 = next_op_r I n obs ((dnβ ∪ A) ∪ claims_of os) pend2"
        "wf_nexti_r I obs ((dnβ ∪ A) ∪ claims_of os) (ooovβ ∪ {(w, k). routput.Val k w ∈ set os}) n pend2" and
      IHvo: "rvalid_outputs (next_settled_o obs n (dnβ ∪ A)) n o2" and
      IHvd: "{(w, k). routput.Val k w ∈ set o2} = next_emitted_o I obs {(w, k). routput.Val k w ∈ set os}" and
      IHcl: "claims_of o2 = next_settled_o obs n ((dnβ ∪ A) ∪ claims_of os) - next_settled_o obs n (dnβ ∪ A)" by blast
    have sub1: "next_settled_o obs n dnβ ⊆ next_settled_o obs n (dnβ ∪ A)" by (rule next_settled_o_mono_dn) auto
    have sub2: "next_settled_o obs n (dnβ ∪ A) ⊆ next_settled_o obs n ((dnβ ∪ A) ∪ claims_of os)"
      by (rule next_settled_o_mono_dn) auto
    show ?thesis
    proof (intro conjI)
      show "∃pend'. M = next_op_r I n obs (dnβ ∪ claims_of (z # os)) pend' ∧
          wf_nexti_r I obs (dnβ ∪ claims_of (z # os))
            (ooovβ ∪ {(w, k). routput.Val k w ∈ set (z # os)}) n pend'"
        using IHstate MM unfolding Adv by (auto simp: claims_of_append Un_assoc)
      have rd: "rout_D (next_settled_o obs n dnβ) o1 = next_settled_o obs n (dnβ ∪ A)"
        unfolding o1eq using sub1 by (auto simp: rout_D_conv)
      have vo_o1: "rvalid_outputs (next_settled_o obs n dnβ) n o1"
        unfolding o1eq by auto
      show "rvalid_outputs (next_settled_o obs n dnβ) n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      show "{(w, k). routput.Val k w ∈ set out} = next_emitted_o I obs {(w, k). routput.Val k w ∈ set (z # os)}"
        unfolding OUT Adv using IHvd o1eq by auto
      have "claims_of out = (next_settled_o obs n (dnβ ∪ A) - next_settled_o obs n dnβ)
              ∪ (next_settled_o obs n ((dnβ ∪ A) ∪ claims_of os) - next_settled_o obs n (dnβ ∪ A))"
        unfolding OUT claims_of_append cl1 IHcl by simp
      also have "… = next_settled_o obs n ((dnβ ∪ A) ∪ claims_of os) - next_settled_o obs n dnβ"
        using sub1 sub2 by blast
      finally show "claims_of out = next_settled_o obs n (dnβ ∪ claims_of (z # os)) - next_settled_o obs n dnβ"
        unfolding Adv by (simp add: claims_of_append Un_assoc)
    qed
  qed
qed

subsection ‹The TS transition and the composite›

lemma special_certain_TS_det_Future:
  assumes refl: "robs_reflects π obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS i t) π = Some π'"
      and kj: "obs_known obs (j - 1)" and kj': "obs_known obs j"
  shows "special_certain Temporal.Future I (insert_into_obsseq i t obs) j
       = special_certain Temporal.Future I obs j"
proof -
  have nl: "⋀u. obs ! (find_index_obs i compare_tp obs) ≠ Literal i u"
    and lo: "fst (to_ts_range (obs ! (find_index_obs i compare_tp obs))) ≤ t"
    and hi: "enat t ≤ snd (to_ts_range (obs ! (find_index_obs i compare_tp obs)))"
    using robs_reflects_TS_conditions[OF refl wfobs ext] by blast+
  have e1: "approximate_ts (j - 1) (insert_into_obsseq i t obs) = approximate_ts (j - 1) obs"
    by (rule approximate_ts_insert_exact[OF wfobs nl lo hi obs_known_exact[OF kj]])
  have e2: "approximate_ts j (insert_into_obsseq i t obs) = approximate_ts j obs"
    by (rule approximate_ts_insert_exact[OF wfobs nl lo hi obs_known_exact[OF kj']])
  show ?thesis
    unfolding special_certain_def tp_qualifies_def using e1 e2 by simp
qed

lemma next_flush_fresh:
  assumes refl: "robs_reflects π obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS i t) π = Some π'"
      and jnz: "j ≠ 0"
      and nc: "¬ special_certain Temporal.Future I obs j"
      and c': "special_certain Temporal.Future I (insert_into_obsseq i t obs) j"
  shows "(v, j - 1) ∉ next_settled_o obs n dnβ"
proof
  assume "(v, j - 1) ∈ next_settled_o obs n dnβ"
  then have kj: "obs_known obs (j - 1)" and kj': "obs_known obs (Suc (j - 1))"
    unfolding next_settled_o_def by auto
  have kj'': "obs_known obs j" using kj' jnz by simp
  have "special_certain Temporal.Future I (insert_into_obsseq i t obs) j
      = special_certain Temporal.Future I obs j"
    by (rule special_certain_TS_det_Future[OF refl wfobs ext kj kj''])
  then show False using nc c' by simp
qed

lemma wf_nexti_r_TS:
  assumes wf: "wf_nexti_r I obs dnβ ooovβ n pend"
      and refl: "robs_reflects π obs"
      and ext: "extend_rt (rpin.TS i t) π = Some π'"
  shows "wf_nexti_r I (insert_into_obsseq i t obs) dnβ ooovβ n
           (filter (Not ∘ (λ(v, j). special_certain Temporal.Future I (insert_into_obsseq i t obs) j)) pend)"
proof -
  have wfobs: "wf_obs_seq obs"
    and pnd: "set pend = {(v, j). (v, j) ∈ ooovβ ∧ j ≠ 0 ∧ ¬ special_certain Temporal.Future I obs j}"
    and ln: "∀(v, _) ∈ ooovβ. length v = n"
    using wf unfolding wf_nexti_r_def by auto
  have nl: "⋀u. obs ! (find_index_obs i compare_tp obs) ≠ Literal i u"
    and lo: "fst (to_ts_range (obs ! (find_index_obs i compare_tp obs))) ≤ t"
    and hi: "enat t ≤ snd (to_ts_range (obs ! (find_index_obs i compare_tp obs)))"
    using robs_reflects_TS_conditions[OF refl wfobs ext] by blast+
  have wfobs': "wf_obs_seq (insert_into_obsseq i t obs)"
    by (rule wf_obs_seq_insert_into_obsseq[OF wfobs nl lo hi])
  have mono: "⋀j. special_certain Temporal.Future I obs j ⟹
                  special_certain Temporal.Future I (insert_into_obsseq i t obs) j"
    using special_certain_TS_mono[OF refl wfobs ext] by blast
  have "set (filter (Not ∘ (λ(v, j). special_certain Temporal.Future I (insert_into_obsseq i t obs) j)) pend)
      = {(v, j). (v, j) ∈ ooovβ ∧ j ≠ 0 ∧ ¬ special_certain Temporal.Future I (insert_into_obsseq i t obs) j}"
    unfolding set_filter pnd using mono by auto
  then show ?thesis using wfobs' ln unfolding wf_nexti_r_def by simp
qed

lemma next_flush_emitted_delta:
  assumes wf: "wf_nexti_r I obs dnβ ooovβ n pend"
      and refl: "robs_reflects π obs" and ext: "extend_rt (rpin.TS i t) π = Some π'"
  shows "{(w, k). routput.Val k w ∈ set (map (λ(v, j). routput.Val (j - 1) v)
           (filter (λ(v, j). special_certain Temporal.Future I (insert_into_obsseq i t obs) j) pend))}
       = next_emitted_o I (insert_into_obsseq i t obs) ooovβ - next_emitted_o I obs ooovβ"
proof -
  have wfobs: "wf_obs_seq obs"
    and pnd: "set pend = {(v, j). (v, j) ∈ ooovβ ∧ j ≠ 0 ∧ ¬ special_certain Temporal.Future I obs j}"
    using wf unfolding wf_nexti_r_def by auto
  have lhs: "{(w, k). routput.Val k w ∈ set (map (λ(v, j). routput.Val (j - 1) v)
           (filter (λ(v, j). special_certain Temporal.Future I (insert_into_obsseq i t obs) j) pend))}
      = {(v, j - 1) | v j. (v, j) ∈ set pend ∧ special_certain Temporal.Future I (insert_into_obsseq i t obs) j}"
    by (auto simp: image_iff)
  show ?thesis
    unfolding lhs pnd next_emitted_o_def
  proof (intro equalityI subsetI)
    fix y assume "y ∈ {(v, j - 1) | v j. (v, j) ∈ {(v, j). (v, j) ∈ ooovβ ∧ j ≠ 0 ∧
        ¬ special_certain Temporal.Future I obs j} ∧
        special_certain Temporal.Future I (insert_into_obsseq i t obs) j}"
    then obtain v j where y: "y = (v, j - 1)" and mem: "(v, j) ∈ ooovβ" and jnz: "j ≠ 0"
      and nc: "¬ special_certain Temporal.Future I obs j"
      and c': "special_certain Temporal.Future I (insert_into_obsseq i t obs) j" by blast
    have sj: "Suc (j - 1) = j" using jnz by simp
    show "y ∈ {(v, i') | v i'. (v, Suc i') ∈ ooovβ ∧
            special_certain Temporal.Future I (insert_into_obsseq i t obs) (Suc i')}
          - {(v, i') | v i'. (v, Suc i') ∈ ooovβ ∧ special_certain Temporal.Future I obs (Suc i')}"
      using y mem nc c' sj by auto
  next
    fix y assume "y ∈ {(v, i') | v i'. (v, Suc i') ∈ ooovβ ∧
            special_certain Temporal.Future I (insert_into_obsseq i t obs) (Suc i')}
          - {(v, i') | v i'. (v, Suc i') ∈ ooovβ ∧ special_certain Temporal.Future I obs (Suc i')}"
    then obtain v i' where y: "y = (v, i')" and mem: "(v, Suc i') ∈ ooovβ"
      and c': "special_certain Temporal.Future I (insert_into_obsseq i t obs) (Suc i')"
      and nc: "¬ special_certain Temporal.Future I obs (Suc i')" by blast
    show "y ∈ {(v, j - 1) | v j. (v, j) ∈ {(v, j). (v, j) ∈ ooovβ ∧ j ≠ 0 ∧
        ¬ special_certain Temporal.Future I obs j} ∧
        special_certain Temporal.Future I (insert_into_obsseq i t obs) j}"
      using y mem c' nc by (intro CollectI exI[of _ v] exI[of _ "Suc i'"]) auto
  qed
qed

lemma next_op_r_steps_TS_batch:
  assumes wf: "wf_nexti_r I obs dnβ ooovβ n pend"
      and refl: "robs_reflects π obs"
      and ext: "extend_rt (rpin.TS i t) π = Some π'"
      and vo: "rvalid_outputs dnβ n oβ"
      and st: "steps (next_op_r I n obs dnβ pend) (rinput.TS i t # map (roi (0::1)) oβ) = (out, M)"
  shows "(∃pend'. M = next_op_r I n (insert_into_obsseq i t obs) (dnβ ∪ claims_of oβ) pend' ∧
      wf_nexti_r I (insert_into_obsseq i t obs) (dnβ ∪ claims_of oβ)
        (ooovβ ∪ {(v, k). routput.Val k v ∈ set oβ}) n pend') ∧
   rvalid_outputs (next_settled_o obs n dnβ) n out ∧
   {(v, k). routput.Val k v ∈ set out}
     = (next_emitted_o I (insert_into_obsseq i t obs) ooovβ - next_emitted_o I obs ooovβ)
       ∪ next_emitted_o I (insert_into_obsseq i t obs) {(v, k). routput.Val k v ∈ set oβ} ∧
   claims_of out = next_settled_o (insert_into_obsseq i t obs) n (dnβ ∪ claims_of oβ)
                 - next_settled_o obs n dnβ"
proof -
  let ?obs' = "insert_into_obsseq i t obs"
  let ?c' = "λ(v, j). special_certain Temporal.Future I ?obs' j"
  obtain o1 M1 where s1: "step (next_op_r I n obs dnβ pend) (rinput.TS i t) = (o1, M1)"
    by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 (map (roi (0::1)) oβ) = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (next_op_r I n obs dnβ pend) (rinput.TS i t # map (roi (0::1)) oβ) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" and MM: "M = M2" using st decomp by simp_all
  from next_op_r_step_TS[OF s1] have
    M1eq: "M1 = next_op_r I n ?obs' dnβ (filter (Not ∘ ?c') pend)" and
    o1eq: "o1 = map (λ(v, j). routput.Val (j - 1) v) (filter ?c' pend)
             @ [routput.Adv (next_settled_o ?obs' n dnβ - next_settled_o obs n dnβ)]" and
    cl1: "claims_of o1 = next_settled_o ?obs' n dnβ - next_settled_o obs n dnβ" by auto
  have wfobs: "wf_obs_seq obs"
    and pnd: "set pend = {(v, j). (v, j) ∈ ooovβ ∧ j ≠ 0 ∧ ¬ special_certain Temporal.Future I obs j}"
    and ln: "∀(v, _) ∈ ooovβ. length v = n"
    using wf unfolding wf_nexti_r_def by auto
  have wf1: "wf_nexti_r I ?obs' dnβ ooovβ n (filter (Not ∘ ?c') pend)"
    by (rule wf_nexti_r_TS[OF wf refl ext])
  from next_op_r_steps_VA[OF wf1 vo s2[unfolded M1eq]] obtain pend2 where
    Bstate: "M2 = next_op_r I n ?obs' (dnβ ∪ claims_of oβ) pend2"
      "wf_nexti_r I ?obs' (dnβ ∪ claims_of oβ) (ooovβ ∪ {(v, k). routput.Val k v ∈ set oβ}) n pend2" and
    Bvo: "rvalid_outputs (next_settled_o ?obs' n dnβ) n o2" and
    Bvd: "{(v, k). routput.Val k v ∈ set o2} = next_emitted_o I ?obs' {(v, k). routput.Val k v ∈ set oβ}" and
    Bcl: "claims_of o2 = next_settled_o ?obs' n (dnβ ∪ claims_of oβ) - next_settled_o ?obs' n dnβ"
    by blast
  have refl': "robs_reflects π' ?obs'" by (rule robs_reflects_TS[OF refl wfobs ext])
  have smono: "next_settled_o obs n dnβ ⊆ next_settled_o ?obs' n dnβ"
    unfolding next_settled_o_rt[OF refl] next_settled_o_rt[OF refl']
    by (rule next_settled_mono_tm[OF extend_rt_TS_rτ_le[OF ext]])
  show ?thesis
  proof (intro conjI)
    show "∃pend'. M = next_op_r I n ?obs' (dnβ ∪ claims_of oβ) pend' ∧
        wf_nexti_r I ?obs' (dnβ ∪ claims_of oβ) (ooovβ ∪ {(v, k). routput.Val k v ∈ set oβ}) n pend'"
      using Bstate MM by auto
    have voflush: "rvalid_outputs (next_settled_o obs n dnβ) n
        (map (λ(v, j). routput.Val (j - 1) v) (filter ?c' pend))"
    proof (rule rvalid_outputs_all_Val_gen)
      show "∀z ∈ set (map (λ(v, j). routput.Val (j - 1) v) (filter ?c' pend)).
              ∃k w. z = routput.Val k w ∧ (w, k) ∉ next_settled_o obs n dnβ ∧ length w = n"
      proof
        fix z assume "z ∈ set (map (λ(v, j). routput.Val (j - 1) v) (filter ?c' pend))"
        then obtain v j where zvj: "z = routput.Val (j - 1) v" and mem: "(v, j) ∈ set pend"
          and c': "special_certain Temporal.Future I ?obs' j" by auto
        have nc: "¬ special_certain Temporal.Future I obs j" and inv: "(v, j) ∈ ooovβ"
          and jnz: "j ≠ 0" using mem unfolding pnd by auto
        have fresh: "(v, j - 1) ∉ next_settled_o obs n dnβ"
          by (rule next_flush_fresh[OF refl wfobs ext jnz nc c'])
        have lw: "length v = n" using inv ln by auto
        show "∃k w. z = routput.Val k w ∧ (w, k) ∉ next_settled_o obs n dnβ ∧ length w = n"
          using zvj fresh lw by blast
      qed
    qed
    have rdflush: "rout_D (next_settled_o obs n dnβ)
        (map (λ(v, j). routput.Val (j - 1) v) (filter ?c' pend)) = next_settled_o obs n dnβ"
      unfolding rout_D_conv by (subst claims_of_all_Val_list) auto
    have voA: "rvalid_outputs (next_settled_o obs n dnβ) n
        [routput.Adv (next_settled_o ?obs' n dnβ - next_settled_o obs n dnβ)]"
      by auto
    have vo_o1: "rvalid_outputs (next_settled_o obs n dnβ) n o1"
      unfolding o1eq rvalid_outputs_append_iff rdflush using voflush voA by simp
    have rd1: "rout_D (next_settled_o obs n dnβ) o1 = next_settled_o ?obs' n dnβ"
      unfolding rout_D_conv cl1 using smono by auto
    show "rvalid_outputs (next_settled_o obs n dnβ) n out"
      unfolding OUT rvalid_outputs_append_iff rd1 using vo_o1 Bvo by simp
    have o1vals: "{(v, k). routput.Val k v ∈ set o1}
        = {(v, k). routput.Val k v ∈ set (map (λ(v, j). routput.Val (j - 1) v) (filter ?c' pend))}"
      unfolding o1eq by auto
    show "{(v, k). routput.Val k v ∈ set out}
        = (next_emitted_o I ?obs' ooovβ - next_emitted_o I obs ooovβ)
          ∪ next_emitted_o I ?obs' {(v, k). routput.Val k v ∈ set oβ}"
      unfolding OUT val_set_append o1vals Bvd
      unfolding next_flush_emitted_delta[OF wf refl ext] ..
    have "claims_of out = (next_settled_o ?obs' n dnβ - next_settled_o obs n dnβ)
            ∪ (next_settled_o ?obs' n (dnβ ∪ claims_of oβ) - next_settled_o ?obs' n dnβ)"
      unfolding OUT claims_of_append cl1 Bcl by simp
    also have "… = next_settled_o ?obs' n (dnβ ∪ claims_of oβ) - next_settled_o obs n dnβ"
      using smono next_settled_o_mono_dn[of dnβ "dnβ ∪ claims_of oβ" ?obs' n] by blast
    finally show "claims_of out = next_settled_o ?obs' n (dnβ ∪ claims_of oβ) - next_settled_o obs n dnβ" .
  qed
qed

end
