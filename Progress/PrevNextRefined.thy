theory PrevNextRefined
  imports TemporalRefined
begin

section \<open>W-T1 — the Prev operator (Next follows by analogy)\<close>

text \<open>Prev is the first refined operator to act on a @{const rinput.TS} token: it buffers child
  verdicts whose interval window is not yet decided, and releases them when an arriving timestamp
  tightens the bounds enough.  The operator-side timestamp carrier is the OBSERVATION SEQUENCE:
  a learned timestamp is its own witness, splitting its covering interval entry, and the
  executable certainty test @{const special_certain} agrees with the semantic window
  (@{thm [source] special_certain_rt_Past}) under the coupling @{const robs_reflects}.
  Settledness is child-driven: a point @{term i} decides once its timestamp is known and, when
  @{term "i = Suc j"}, once @{term j}'s timestamp is known and @{term "(v, j)"} is settled in the
  child.  The state is @{term "(I, obs, dn\<beta>, pend)"}: the interval, the observation sequence, the
  child's settled pair set, and the pending-not-yet-certain child verdicts.  The @{term tm}-based
  sets below are the SEMANTIC readings (over @{term "r\<tau> \<pi>"}); their \<open>_o\<close> twins are what the
  operator computes, equal under the coupling.\<close>

subsection \<open>The announced settled and verdict sets\<close>

text \<open>The settled set carries the node arity explicitly: at point \<open>0\<close> the Prev verdict is
  decided (false) for EVERY tuple of the node's arity as soon as the timestamp is known — a
  point-complete claim in the style of the Equality leaf — and only the arity conjunct keeps
  the set within the @{term wf_rstate} arity discipline there.\<close>

definition prev_settled :: "(tp \<rightharpoonup> nat) \<Rightarrow> nat \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "prev_settled tm n dn\<beta> = {(v, i). length v = n \<and> tm i \<noteq> None \<and>
     (\<forall>j. i = Suc j \<longrightarrow> tm j \<noteq> None \<and> (v, j) \<in> dn\<beta>)}"

definition prev_emitted :: "\<I> \<Rightarrow> (tp \<rightharpoonup> nat) \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "prev_emitted I tm ooov\<beta> = {(v, Suc j) | v j. (v, j) \<in> ooov\<beta> \<and> prev_qual I tm (Suc j)}"

lemma prev_settled_mono_tm: "tm \<subseteq>\<^sub>m tm' \<Longrightarrow> prev_settled tm n dn\<beta> \<subseteq> prev_settled tm' n dn\<beta>"
  by (auto simp: prev_settled_def map_le_def dom_def)

lemma prev_settled_mono_dn: "dn\<beta> \<subseteq> dn\<beta>' \<Longrightarrow> prev_settled tm n dn\<beta> \<subseteq> prev_settled tm n dn\<beta>'"
  by (auto simp: prev_settled_def)

lemma prev_settled_arity: "(v, i) \<in> prev_settled tm n dn\<beta> \<Longrightarrow> length v = n"
  by (auto simp: prev_settled_def)

lemma prev_emitted_mono: "A \<subseteq> B \<Longrightarrow> prev_emitted I tm A \<subseteq> prev_emitted I tm B"
  by (auto simp: prev_emitted_def)

lemma prev_emitted_split:
  assumes sub: "B \<subseteq> A"
  shows "prev_emitted I tm' A - prev_emitted I tm B
       = (prev_emitted I tm' B - prev_emitted I tm B) \<union> prev_emitted I tm' (A - B)"
proof -
  have dis: "prev_emitted I tm' (A - B) \<inter> prev_emitted I tm B = {}"
    by (auto simp: prev_emitted_def)
  have un: "prev_emitted I tm' A = prev_emitted I tm' B \<union> prev_emitted I tm' (A - B)"
    using sub by (auto simp: prev_emitted_def)
  show ?thesis unfolding un using dis by blast
qed

lemma prev_emitted_Un: "prev_emitted I tm (A \<union> B) = prev_emitted I tm A \<union> prev_emitted I tm B"
  by (auto simp: prev_emitted_def)

lemma prev_emitted_insert:
  "prev_emitted I tm (insert (v, i) A)
     = (if prev_qual I tm (Suc i) then {(v, Suc i)} else {}) \<union> prev_emitted I tm A"
  by (auto simp: prev_emitted_def)

subsection \<open>The operator-side twins over the observation sequence\<close>

definition prev_settled_o :: "obs_seq \<Rightarrow> nat \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "prev_settled_o obs n dn\<beta> =
     {(v, i). length v = n \<and> obs_known obs i \<and> (\<forall>j. i = Suc j \<longrightarrow> obs_known obs j \<and> (v, j) \<in> dn\<beta>)}"

definition prev_emitted_o :: "\<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "prev_emitted_o I obs ooov\<beta> =
     {(v, Suc j) | v j. (v, j) \<in> ooov\<beta> \<and> special_certain Temporal.Past I obs j}"

lemma prev_settled_o_mono_dn: "dn\<beta> \<subseteq> dn\<beta>' \<Longrightarrow> prev_settled_o obs n dn\<beta> \<subseteq> prev_settled_o obs n dn\<beta>'"
  by (auto simp: prev_settled_o_def)

lemma prev_emitted_o_Un:
  "prev_emitted_o I obs (A \<union> B) = prev_emitted_o I obs A \<union> prev_emitted_o I obs B"
  by (auto simp: prev_emitted_o_def)

lemma prev_emitted_o_insert:
  "prev_emitted_o I obs (insert (v, i) A)
     = (if special_certain Temporal.Past I obs i then {(v, Suc i)} else {}) \<union> prev_emitted_o I obs A"
  by (auto simp: prev_emitted_o_def)

subsection \<open>The coupling: operator-side twins equal the semantic sets\<close>

lemma prev_settled_o_rt:
  "robs_reflects \<pi> obs \<Longrightarrow> prev_settled_o obs n dn\<beta> = prev_settled (r\<tau> \<pi>) n dn\<beta>"
  unfolding prev_settled_o_def prev_settled_def by (simp add: obs_known_rt)

lemma prev_emitted_o_rt:
  "robs_reflects \<pi> obs \<Longrightarrow> prev_emitted_o I obs ooov\<beta> = prev_emitted I (r\<tau> \<pi>) ooov\<beta>"
  unfolding prev_emitted_o_def prev_emitted_def by (simp add: special_certain_rt_Past)

subsection \<open>The operator\<close>

primcorec prev_op_r ::
  "\<I> \<Rightarrow> nat \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) list \<Rightarrow> 'a runary_operator" where
  "prev_op_r I n obs dn\<beta> pend = Op (\<lambda>y. case y of
     rinput.Val k j v \<Rightarrow>
       (if special_certain Temporal.Past I obs j
        then ([routput.Val (Suc j) v], prev_op_r I n obs dn\<beta> pend)
        else ([], prev_op_r I n obs dn\<beta> (pend @ [(v, j)])))
   | rinput.Adv k A \<Rightarrow>
       ([routput.Adv (prev_settled_o obs n (dn\<beta> \<union> A) - prev_settled_o obs n dn\<beta>)],
        prev_op_r I n obs (dn\<beta> \<union> A) pend)
   | rinput.TS i t \<Rightarrow>
       (let obs' = insert_into_obsseq i t obs;
            fp = List.partition (\<lambda>(v, j). special_certain Temporal.Past I obs' j) pend
        in (map (\<lambda>(v, j). routput.Val (Suc j) v) (fst fp)
              @ [routput.Adv (prev_settled_o obs' n dn\<beta> - prev_settled_o obs n dn\<beta>)],
            prev_op_r I n obs' dn\<beta> (snd fp))))"

subsection \<open>Well-formedness invariant\<close>

text \<open>@{term pend} holds exactly the child verdicts whose interval window is not yet decided;
  the decided ones were already emitted.  The length conjuncts carry the node arity for
  @{const rvalid_outputs}.\<close>

definition wf_previ_r ::
  "\<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> nat \<Rightarrow> ('a list \<times> nat) list \<Rightarrow> bool" where
  "wf_previ_r I obs dn\<beta> ooov\<beta> n pend \<longleftrightarrow>
     wf_obs_seq obs \<and>
     set pend = {(v, j). (v, j) \<in> ooov\<beta> \<and> \<not> special_certain Temporal.Past I obs j} \<and>
     (\<forall>(v, _) \<in> ooov\<beta>. length v = n)"

subsection \<open>Single-token step lemmas\<close>

lemma prev_op_r_step_Val:
  assumes "step (prev_op_r I n obs dn\<beta> pend) (rinput.Val k j v) = (out, M)"
  shows "out = (if special_certain Temporal.Past I obs j then [routput.Val (Suc j) v] else []) \<and>
    M = prev_op_r I n obs dn\<beta> (if special_certain Temporal.Past I obs j then pend else pend @ [(v, j)]) \<and>
    claims_of out = {}"
proof -
  have "out = (if special_certain Temporal.Past I obs j then [routput.Val (Suc j) v] else []) \<and>
        M = prev_op_r I n obs dn\<beta> (if special_certain Temporal.Past I obs j then pend else pend @ [(v, j)])"
    using assms unfolding prev_op_r.simps rinput.case by (auto split: if_splits)
  then show ?thesis by (auto split: if_splits)
qed

lemma prev_op_r_step_Adv:
  assumes "step (prev_op_r I n obs dn\<beta> pend) (rinput.Adv k A) = (out, M)"
  shows "M = prev_op_r I n obs (dn\<beta> \<union> A) pend \<and>
    out = [routput.Adv (prev_settled_o obs n (dn\<beta> \<union> A) - prev_settled_o obs n dn\<beta>)] \<and>
    claims_of out = prev_settled_o obs n (dn\<beta> \<union> A) - prev_settled_o obs n dn\<beta>"
proof -
  have "out = [routput.Adv (prev_settled_o obs n (dn\<beta> \<union> A) - prev_settled_o obs n dn\<beta>)] \<and>
        M = prev_op_r I n obs (dn\<beta> \<union> A) pend"
    using assms unfolding prev_op_r.simps rinput.case by auto
  then show ?thesis by simp
qed

lemma prev_op_r_step_TS:
  assumes "step (prev_op_r I n obs dn\<beta> pend) (rinput.TS i t) = (out, M)"
  shows "M = prev_op_r I n (insert_into_obsseq i t obs) dn\<beta>
           (filter (Not \<circ> (\<lambda>(v, j). special_certain Temporal.Past I (insert_into_obsseq i t obs) j)) pend) \<and>
    out = map (\<lambda>(v, j). routput.Val (Suc j) v)
            (filter (\<lambda>(v, j). special_certain Temporal.Past I (insert_into_obsseq i t obs) j) pend)
          @ [routput.Adv (prev_settled_o (insert_into_obsseq i t obs) n dn\<beta> - prev_settled_o obs n dn\<beta>)] \<and>
    claims_of out = prev_settled_o (insert_into_obsseq i t obs) n dn\<beta> - prev_settled_o obs n dn\<beta>"
proof -
  have peq: "out = map (\<lambda>(v, j). routput.Val (Suc j) v)
              (filter (\<lambda>(v, j). special_certain Temporal.Past I (insert_into_obsseq i t obs) j) pend)
              @ [routput.Adv (prev_settled_o (insert_into_obsseq i t obs) n dn\<beta> - prev_settled_o obs n dn\<beta>)] \<and>
        M = prev_op_r I n (insert_into_obsseq i t obs) dn\<beta>
              (filter (Not \<circ> (\<lambda>(v, j). special_certain Temporal.Past I (insert_into_obsseq i t obs) j)) pend)"
    using assms unfolding prev_op_r.simps rinput.case Let_def
    by (simp add: partition_filter1 partition_filter2)
  have "claims_of out = prev_settled_o (insert_into_obsseq i t obs) n dn\<beta> - prev_settled_o obs n dn\<beta>"
    unfolding conjunct1[OF peq] claims_of_append
    by (subst claims_of_all_Val_list) auto
  with peq show ?thesis by simp
qed

subsection \<open>The batch capstone over the child's tagged outputs\<close>

text \<open>Processing the child's step output @{term "map (roi 0) o\<beta>"} (no TS tokens, so @{term tm}
  is constant): the settled deltas telescope, and the emitted verdicts are exactly the Prev
  verdicts of the child's new verdicts @{term "{Val\<in>o\<beta>}"} — a set-level identity that needs no
  freshness or distinctness, which enter only later at the wiring.\<close>

lemma prev_op_r_steps_VA:
  "wf_previ_r I obs dn\<beta> ooov\<beta> n pend \<Longrightarrow> rvalid_outputs dn\<beta> n o\<beta> \<Longrightarrow>
   steps (prev_op_r I n obs dn\<beta> pend) (map (roi (0::1)) o\<beta>) = (out, M) \<Longrightarrow>
   (\<exists>pend'. M = prev_op_r I n obs (dn\<beta> \<union> claims_of o\<beta>) pend' \<and>
      wf_previ_r I obs (dn\<beta> \<union> claims_of o\<beta>) (ooov\<beta> \<union> {(v, i). routput.Val i v \<in> set o\<beta>}) n pend') \<and>
   rvalid_outputs (prev_settled_o obs n dn\<beta>) n out \<and>
   {(v, i). routput.Val i v \<in> set out} = prev_emitted_o I obs {(v, i). routput.Val i v \<in> set o\<beta>} \<and>
   claims_of out = prev_settled_o obs n (dn\<beta> \<union> claims_of o\<beta>) - prev_settled_o obs n dn\<beta>"
proof (induct o\<beta> arbitrary: dn\<beta> ooov\<beta> out M pend)
  case Nil
  then have "out = []" "M = prev_op_r I n obs dn\<beta> pend" by simp_all
  then show ?case using Nil.prems(1) by (auto simp: prev_emitted_o_def)
next
  case (Cons z os)
  obtain o1 M1 where s1: "step (prev_op_r I n obs dn\<beta> pend) (roi (0::1) z) = (o1, M1)" by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 (map (roi (0::1)) os) = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (prev_op_r I n obs dn\<beta> pend) (map (roi (0::1)) (z # os)) = (o1 @ o2, M2)"
    by (simp only: list.map steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" and MM: "M = M2" using Cons.prems(3) decomp by simp_all
  show ?case
  proof (cases z)
    case (Val i v)
    have hv: "(v, i) \<notin> dn\<beta>" and lv: "length v = n" and vo': "rvalid_outputs dn\<beta> n os"
      using Cons.prems(2) unfolding Val by auto
    have s1v: "step (prev_op_r I n obs dn\<beta> pend) (rinput.Val 0 i v) = (o1, M1)"
      using s1 unfolding Val roi.simps .
    from prev_op_r_step_Val[OF s1v] have
      o1eq: "o1 = (if special_certain Temporal.Past I obs i then [routput.Val (Suc i) v] else [])" and
      M1eq: "M1 = prev_op_r I n obs dn\<beta> (if special_certain Temporal.Past I obs i then pend else pend @ [(v, i)])" and
      cl1: "claims_of o1 = {}" by auto
    have wf1: "wf_previ_r I obs dn\<beta> (insert (v, i) ooov\<beta>) n
                 (if special_certain Temporal.Past I obs i then pend else pend @ [(v, i)])"
      using Cons.prems(1) lv unfolding wf_previ_r_def
      by (cases "special_certain Temporal.Past I obs i") auto
    from Cons.hyps[OF wf1 vo' s2[unfolded M1eq]] obtain pend2 where
      IHstate: "M2 = prev_op_r I n obs (dn\<beta> \<union> claims_of os) pend2"
        "wf_previ_r I obs (dn\<beta> \<union> claims_of os)
           (insert (v, i) ooov\<beta> \<union> {(w, j). routput.Val j w \<in> set os}) n pend2" and
      IHvo: "rvalid_outputs (prev_settled_o obs n dn\<beta>) n o2" and
      IHvd: "{(w, j). routput.Val j w \<in> set o2} = prev_emitted_o I obs {(w, j). routput.Val j w \<in> set os}" and
      IHcl: "claims_of o2 = prev_settled_o obs n (dn\<beta> \<union> claims_of os) - prev_settled_o obs n dn\<beta>" by blast
    have notin: "(v, Suc i) \<notin> prev_settled_o obs n dn\<beta>" using hv by (auto simp: prev_settled_o_def)
    show ?thesis
    proof (intro conjI)
      have setq: "insert (v, i) ooov\<beta> \<union> {(w, j). routput.Val j w \<in> set os}
                = ooov\<beta> \<union> {(w, j). routput.Val j w \<in> set (z # os)}" unfolding Val by auto
      show "\<exists>pend'. M = prev_op_r I n obs (dn\<beta> \<union> claims_of (z # os)) pend' \<and>
          wf_previ_r I obs (dn\<beta> \<union> claims_of (z # os))
            (ooov\<beta> \<union> {(w, j). routput.Val j w \<in> set (z # os)}) n pend'"
        using IHstate MM setq unfolding Val by auto
      have vo_o1: "rvalid_outputs (prev_settled_o obs n dn\<beta>) n o1"
        unfolding o1eq using notin lv by auto
      have rd: "rout_D (prev_settled_o obs n dn\<beta>) o1 = prev_settled_o obs n dn\<beta>"
        unfolding o1eq by (simp split: if_splits)
      show "rvalid_outputs (prev_settled_o obs n dn\<beta>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      have o1set: "{(w, j). routput.Val j w \<in> set o1}
                 = (if special_certain Temporal.Past I obs i then {(v, Suc i)} else {})"
        unfolding o1eq by (auto split: if_splits)
      have vset: "{(w, j). routput.Val j w \<in> set (z # os)}
                = insert (v, i) {(w, j). routput.Val j w \<in> set os}"
        unfolding Val by auto
      show "{(w, j). routput.Val j w \<in> set out} = prev_emitted_o I obs {(w, j). routput.Val j w \<in> set (z # os)}"
        unfolding OUT val_set_append o1set vset prev_emitted_o_insert IHvd by simp
      show "claims_of out = prev_settled_o obs n (dn\<beta> \<union> claims_of (z # os)) - prev_settled_o obs n dn\<beta>"
        unfolding OUT Val claims_of_append cl1 IHcl by simp
    qed
  next
    case (Adv A)
    have fr: "A \<inter> dn\<beta> = {}" and vo': "rvalid_outputs (dn\<beta> \<union> A) n os"
      using Cons.prems(2) unfolding Adv by auto
    have s1a: "step (prev_op_r I n obs dn\<beta> pend) (rinput.Adv 0 A) = (o1, M1)"
      using s1 unfolding Adv roi.simps .
    from prev_op_r_step_Adv[OF s1a] have
      M1eq: "M1 = prev_op_r I n obs (dn\<beta> \<union> A) pend" and
      o1eq: "o1 = [routput.Adv (prev_settled_o obs n (dn\<beta> \<union> A) - prev_settled_o obs n dn\<beta>)]" and
      cl1: "claims_of o1 = prev_settled_o obs n (dn\<beta> \<union> A) - prev_settled_o obs n dn\<beta>" by auto
    have wf1: "wf_previ_r I obs (dn\<beta> \<union> A) ooov\<beta> n pend"
      using Cons.prems(1) fr unfolding wf_previ_r_def by auto
    from Cons.hyps[OF wf1 vo' s2[unfolded M1eq]] obtain pend2 where
      IHstate: "M2 = prev_op_r I n obs ((dn\<beta> \<union> A) \<union> claims_of os) pend2"
        "wf_previ_r I obs ((dn\<beta> \<union> A) \<union> claims_of os) (ooov\<beta> \<union> {(w, j). routput.Val j w \<in> set os}) n pend2" and
      IHvo: "rvalid_outputs (prev_settled_o obs n (dn\<beta> \<union> A)) n o2" and
      IHvd: "{(w, j). routput.Val j w \<in> set o2} = prev_emitted_o I obs {(w, j). routput.Val j w \<in> set os}" and
      IHcl: "claims_of o2 = prev_settled_o obs n ((dn\<beta> \<union> A) \<union> claims_of os) - prev_settled_o obs n (dn\<beta> \<union> A)" by blast
    have sub1: "prev_settled_o obs n dn\<beta> \<subseteq> prev_settled_o obs n (dn\<beta> \<union> A)" by (rule prev_settled_o_mono_dn) auto
    have sub2: "prev_settled_o obs n (dn\<beta> \<union> A) \<subseteq> prev_settled_o obs n ((dn\<beta> \<union> A) \<union> claims_of os)"
      by (rule prev_settled_o_mono_dn) auto
    show ?thesis
    proof (intro conjI)
      show "\<exists>pend'. M = prev_op_r I n obs (dn\<beta> \<union> claims_of (z # os)) pend' \<and>
          wf_previ_r I obs (dn\<beta> \<union> claims_of (z # os))
            (ooov\<beta> \<union> {(w, j). routput.Val j w \<in> set (z # os)}) n pend'"
        using IHstate MM unfolding Adv by (auto simp: claims_of_append Un_assoc)
      have rd: "rout_D (prev_settled_o obs n dn\<beta>) o1 = prev_settled_o obs n (dn\<beta> \<union> A)"
        unfolding o1eq using sub1 by (auto simp: rout_D_conv)
      have vo_o1: "rvalid_outputs (prev_settled_o obs n dn\<beta>) n o1"
        unfolding o1eq by auto
      show "rvalid_outputs (prev_settled_o obs n dn\<beta>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      show "{(w, j). routput.Val j w \<in> set out} = prev_emitted_o I obs {(w, j). routput.Val j w \<in> set (z # os)}"
        unfolding OUT Adv using IHvd o1eq by auto
      have "claims_of out = (prev_settled_o obs n (dn\<beta> \<union> A) - prev_settled_o obs n dn\<beta>)
              \<union> (prev_settled_o obs n ((dn\<beta> \<union> A) \<union> claims_of os) - prev_settled_o obs n (dn\<beta> \<union> A))"
        unfolding OUT claims_of_append cl1 IHcl by simp
      also have "\<dots> = prev_settled_o obs n ((dn\<beta> \<union> A) \<union> claims_of os) - prev_settled_o obs n dn\<beta>"
        using sub1 sub2 by blast
      finally show "claims_of out = prev_settled_o obs n (dn\<beta> \<union> claims_of (z # os)) - prev_settled_o obs n dn\<beta>"
        unfolding Adv by (simp add: claims_of_append Un_assoc)
    qed
  qed
qed

subsection \<open>The TS transition under the coupling\<close>

text \<open>A \<open>TS i t\<close> pin reaches the operator through @{const rii}.  Under the coupling the insert
  preconditions hold (@{thm [source] robs_reflects_TS_conditions}), certainty only grows, it is
  frozen at points whose timestamps are already known (pinned ranges), and hence a flushed
  pending verdict is fresh: had its two window points both been known, it would have been
  certain (or impossible) already.\<close>

lemma special_certain_TS_mono:
  assumes refl: "robs_reflects \<pi> obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'"
      and c: "special_certain mode I obs j"
  shows "special_certain mode I (insert_into_obsseq i t obs) j"
proof -
  have nl: "\<And>u. obs ! (find_index_obs i compare_tp obs) \<noteq> Literal i u"
    and lo: "fst (to_ts_range (obs ! (find_index_obs i compare_tp obs))) \<le> t"
    and hi: "enat t \<le> snd (to_ts_range (obs ! (find_index_obs i compare_tp obs)))"
    using robs_reflects_TS_conditions[OF refl wfobs ext] by blast+
  show ?thesis by (rule special_certain_obs_mono[OF wfobs nl lo hi c])
qed

lemma special_certain_TS_det_Past:
  assumes refl: "robs_reflects \<pi> obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'"
      and kj: "obs_known obs j" and ksj: "obs_known obs (Suc j)"
  shows "special_certain Temporal.Past I (insert_into_obsseq i t obs) j
       = special_certain Temporal.Past I obs j"
proof -
  have nl: "\<And>u. obs ! (find_index_obs i compare_tp obs) \<noteq> Literal i u"
    and lo: "fst (to_ts_range (obs ! (find_index_obs i compare_tp obs))) \<le> t"
    and hi: "enat t \<le> snd (to_ts_range (obs ! (find_index_obs i compare_tp obs)))"
    using robs_reflects_TS_conditions[OF refl wfobs ext] by blast+
  have e1: "approximate_ts j (insert_into_obsseq i t obs) = approximate_ts j obs"
    by (rule approximate_ts_insert_exact[OF wfobs nl lo hi obs_known_exact[OF kj]])
  have e2: "approximate_ts (j + 1) (insert_into_obsseq i t obs) = approximate_ts (j + 1) obs"
    by (rule approximate_ts_insert_exact[OF wfobs nl lo hi obs_known_exact[OF ksj[unfolded Suc_eq_plus1]]])
  show ?thesis
    unfolding special_certain_def tp_qualifies_def using e1 e2 by simp
qed

lemma prev_flush_fresh:
  assumes refl: "robs_reflects \<pi> obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'"
      and nc: "\<not> special_certain Temporal.Past I obs j"
      and c': "special_certain Temporal.Past I (insert_into_obsseq i t obs) j"
  shows "(v, Suc j) \<notin> prev_settled_o obs n dn\<beta>"
proof
  assume "(v, Suc j) \<in> prev_settled_o obs n dn\<beta>"
  then have kj: "obs_known obs j" and ksj: "obs_known obs (Suc j)"
    unfolding prev_settled_o_def by auto
  have "special_certain Temporal.Past I (insert_into_obsseq i t obs) j
      = special_certain Temporal.Past I obs j"
    by (rule special_certain_TS_det_Past[OF refl wfobs ext kj ksj])
  then show False using nc c' by simp
qed

lemma wf_previ_r_TS:
  assumes wf: "wf_previ_r I obs dn\<beta> ooov\<beta> n pend"
      and refl: "robs_reflects \<pi> obs"
      and ext: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'"
  shows "wf_previ_r I (insert_into_obsseq i t obs) dn\<beta> ooov\<beta> n
           (filter (Not \<circ> (\<lambda>(v, j). special_certain Temporal.Past I (insert_into_obsseq i t obs) j)) pend)"
proof -
  have wfobs: "wf_obs_seq obs" and pnd: "set pend = {(v, j). (v, j) \<in> ooov\<beta> \<and> \<not> special_certain Temporal.Past I obs j}"
    and ln: "\<forall>(v, _) \<in> ooov\<beta>. length v = n"
    using wf unfolding wf_previ_r_def by auto
  have nl: "\<And>u. obs ! (find_index_obs i compare_tp obs) \<noteq> Literal i u"
    and lo: "fst (to_ts_range (obs ! (find_index_obs i compare_tp obs))) \<le> t"
    and hi: "enat t \<le> snd (to_ts_range (obs ! (find_index_obs i compare_tp obs)))"
    using robs_reflects_TS_conditions[OF refl wfobs ext] by blast+
  have wfobs': "wf_obs_seq (insert_into_obsseq i t obs)"
    by (rule wf_obs_seq_insert_into_obsseq[OF wfobs nl lo hi])
  have mono: "\<And>j. special_certain Temporal.Past I obs j \<Longrightarrow>
                  special_certain Temporal.Past I (insert_into_obsseq i t obs) j"
    using special_certain_TS_mono[OF refl wfobs ext] by blast
  have "set (filter (Not \<circ> (\<lambda>(v, j). special_certain Temporal.Past I (insert_into_obsseq i t obs) j)) pend)
      = {(v, j). (v, j) \<in> ooov\<beta> \<and> \<not> special_certain Temporal.Past I (insert_into_obsseq i t obs) j}"
    unfolding set_filter pnd using mono by auto
  then show ?thesis using wfobs' ln unfolding wf_previ_r_def by simp
qed

lemma prev_flush_emitted_delta:
  assumes wf: "wf_previ_r I obs dn\<beta> ooov\<beta> n pend"
      and refl: "robs_reflects \<pi> obs" and ext: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'"
  shows "{(w, j). routput.Val j w \<in> set (map (\<lambda>(v, j). routput.Val (Suc j) v)
           (filter (\<lambda>(v, j). special_certain Temporal.Past I (insert_into_obsseq i t obs) j) pend))}
       = prev_emitted_o I (insert_into_obsseq i t obs) ooov\<beta> - prev_emitted_o I obs ooov\<beta>"
proof -
  have wfobs: "wf_obs_seq obs"
    and pnd: "set pend = {(v, j). (v, j) \<in> ooov\<beta> \<and> \<not> special_certain Temporal.Past I obs j}"
    using wf unfolding wf_previ_r_def by auto
  have mono: "\<And>j. special_certain Temporal.Past I obs j \<Longrightarrow>
                  special_certain Temporal.Past I (insert_into_obsseq i t obs) j"
    using special_certain_TS_mono[OF refl wfobs ext] by blast
  have lhs: "{(w, j). routput.Val j w \<in> set (map (\<lambda>(v, j). routput.Val (Suc j) v)
           (filter (\<lambda>(v, j). special_certain Temporal.Past I (insert_into_obsseq i t obs) j) pend))}
      = {(v, Suc j) | v j. (v, j) \<in> set pend \<and> special_certain Temporal.Past I (insert_into_obsseq i t obs) j}"
    by (auto simp: image_iff)
  show ?thesis
    unfolding lhs pnd prev_emitted_o_def using mono by auto
qed

subsection \<open>The composite: a \<open>TS\<close> pin followed by the child batch\<close>

lemma prev_op_r_steps_TS_batch:
  assumes wf: "wf_previ_r I obs dn\<beta> ooov\<beta> n pend"
      and refl: "robs_reflects \<pi> obs"
      and ext: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'"
      and vo: "rvalid_outputs dn\<beta> n o\<beta>"
      and st: "steps (prev_op_r I n obs dn\<beta> pend) (rinput.TS i t # map (roi (0::1)) o\<beta>) = (out, M)"
  shows "(\<exists>pend'. M = prev_op_r I n (insert_into_obsseq i t obs) (dn\<beta> \<union> claims_of o\<beta>) pend' \<and>
      wf_previ_r I (insert_into_obsseq i t obs) (dn\<beta> \<union> claims_of o\<beta>)
        (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>}) n pend') \<and>
   rvalid_outputs (prev_settled_o obs n dn\<beta>) n out \<and>
   {(v, k). routput.Val k v \<in> set out}
     = (prev_emitted_o I (insert_into_obsseq i t obs) ooov\<beta> - prev_emitted_o I obs ooov\<beta>)
       \<union> prev_emitted_o I (insert_into_obsseq i t obs) {(v, k). routput.Val k v \<in> set o\<beta>} \<and>
   claims_of out = prev_settled_o (insert_into_obsseq i t obs) n (dn\<beta> \<union> claims_of o\<beta>)
                 - prev_settled_o obs n dn\<beta>"
proof -
  let ?obs' = "insert_into_obsseq i t obs"
  let ?c' = "\<lambda>(v, j). special_certain Temporal.Past I ?obs' j"
  obtain o1 M1 where s1: "step (prev_op_r I n obs dn\<beta> pend) (rinput.TS i t) = (o1, M1)"
    by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 (map (roi (0::1)) o\<beta>) = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (prev_op_r I n obs dn\<beta> pend) (rinput.TS i t # map (roi (0::1)) o\<beta>) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" and MM: "M = M2" using st decomp by simp_all
  from prev_op_r_step_TS[OF s1] have
    M1eq: "M1 = prev_op_r I n ?obs' dn\<beta> (filter (Not \<circ> ?c') pend)" and
    o1eq: "o1 = map (\<lambda>(v, j). routput.Val (Suc j) v) (filter ?c' pend)
             @ [routput.Adv (prev_settled_o ?obs' n dn\<beta> - prev_settled_o obs n dn\<beta>)]" and
    cl1: "claims_of o1 = prev_settled_o ?obs' n dn\<beta> - prev_settled_o obs n dn\<beta>" by auto
  have wfobs: "wf_obs_seq obs"
    and pnd: "set pend = {(v, j). (v, j) \<in> ooov\<beta> \<and> \<not> special_certain Temporal.Past I obs j}"
    and ln: "\<forall>(v, _) \<in> ooov\<beta>. length v = n"
    using wf unfolding wf_previ_r_def by auto
  have wf1: "wf_previ_r I ?obs' dn\<beta> ooov\<beta> n (filter (Not \<circ> ?c') pend)"
    by (rule wf_previ_r_TS[OF wf refl ext])
  from prev_op_r_steps_VA[OF wf1 vo s2[unfolded M1eq]] obtain pend2 where
    Bstate: "M2 = prev_op_r I n ?obs' (dn\<beta> \<union> claims_of o\<beta>) pend2"
      "wf_previ_r I ?obs' (dn\<beta> \<union> claims_of o\<beta>) (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>}) n pend2" and
    Bvo: "rvalid_outputs (prev_settled_o ?obs' n dn\<beta>) n o2" and
    Bvd: "{(v, k). routput.Val k v \<in> set o2} = prev_emitted_o I ?obs' {(v, k). routput.Val k v \<in> set o\<beta>}" and
    Bcl: "claims_of o2 = prev_settled_o ?obs' n (dn\<beta> \<union> claims_of o\<beta>) - prev_settled_o ?obs' n dn\<beta>"
    by blast
  have refl': "robs_reflects \<pi>' ?obs'" by (rule robs_reflects_TS[OF refl wfobs ext])
  have smono: "prev_settled_o obs n dn\<beta> \<subseteq> prev_settled_o ?obs' n dn\<beta>"
    unfolding prev_settled_o_rt[OF refl] prev_settled_o_rt[OF refl']
    by (rule prev_settled_mono_tm[OF extend_rt_TS_r\<tau>_le[OF ext]])
  show ?thesis
  proof (intro conjI)
    show "\<exists>pend'. M = prev_op_r I n ?obs' (dn\<beta> \<union> claims_of o\<beta>) pend' \<and>
        wf_previ_r I ?obs' (dn\<beta> \<union> claims_of o\<beta>) (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>}) n pend'"
      using Bstate MM by auto
    have voflush: "rvalid_outputs (prev_settled_o obs n dn\<beta>) n
        (map (\<lambda>(v, j). routput.Val (Suc j) v) (filter ?c' pend))"
    proof (rule rvalid_outputs_all_Val_gen)
      show "\<forall>z \<in> set (map (\<lambda>(v, j). routput.Val (Suc j) v) (filter ?c' pend)).
              \<exists>k w. z = routput.Val k w \<and> (w, k) \<notin> prev_settled_o obs n dn\<beta> \<and> length w = n"
      proof
        fix z assume "z \<in> set (map (\<lambda>(v, j). routput.Val (Suc j) v) (filter ?c' pend))"
        then obtain v j where zvj: "z = routput.Val (Suc j) v" and mem: "(v, j) \<in> set pend"
          and c': "special_certain Temporal.Past I ?obs' j" by auto
        have nc: "\<not> special_certain Temporal.Past I obs j" and inv: "(v, j) \<in> ooov\<beta>"
          using mem unfolding pnd by auto
        have fresh: "(v, Suc j) \<notin> prev_settled_o obs n dn\<beta>"
          by (rule prev_flush_fresh[OF refl wfobs ext nc c'])
        have lw: "length v = n" using inv ln by auto
        show "\<exists>k w. z = routput.Val k w \<and> (w, k) \<notin> prev_settled_o obs n dn\<beta> \<and> length w = n"
          using zvj fresh lw by blast
      qed
    qed
    have rdflush: "rout_D (prev_settled_o obs n dn\<beta>)
        (map (\<lambda>(v, j). routput.Val (Suc j) v) (filter ?c' pend)) = prev_settled_o obs n dn\<beta>"
      unfolding rout_D_conv by (subst claims_of_all_Val_list) auto
    have voA: "rvalid_outputs (prev_settled_o obs n dn\<beta>) n
        [routput.Adv (prev_settled_o ?obs' n dn\<beta> - prev_settled_o obs n dn\<beta>)]"
      by auto
    have vo_o1: "rvalid_outputs (prev_settled_o obs n dn\<beta>) n o1"
      unfolding o1eq rvalid_outputs_append_iff rdflush using voflush voA by simp
    have rd1: "rout_D (prev_settled_o obs n dn\<beta>) o1 = prev_settled_o ?obs' n dn\<beta>"
      unfolding rout_D_conv cl1 using smono by auto
    show "rvalid_outputs (prev_settled_o obs n dn\<beta>) n out"
      unfolding OUT rvalid_outputs_append_iff rd1 using vo_o1 Bvo by simp
    have o1vals: "{(v, k). routput.Val k v \<in> set o1}
        = {(v, k). routput.Val k v \<in> set (map (\<lambda>(v, j). routput.Val (Suc j) v) (filter ?c' pend))}"
      unfolding o1eq by auto
    show "{(v, k). routput.Val k v \<in> set out}
        = (prev_emitted_o I ?obs' ooov\<beta> - prev_emitted_o I obs ooov\<beta>)
          \<union> prev_emitted_o I ?obs' {(v, k). routput.Val k v \<in> set o\<beta>}"
      unfolding OUT val_set_append o1vals Bvd
      unfolding prev_flush_emitted_delta[OF wf refl ext] ..
    have "claims_of out = (prev_settled_o ?obs' n dn\<beta> - prev_settled_o obs n dn\<beta>)
            \<union> (prev_settled_o ?obs' n (dn\<beta> \<union> claims_of o\<beta>) - prev_settled_o ?obs' n dn\<beta>)"
      unfolding OUT claims_of_append cl1 Bcl by simp
    also have "\<dots> = prev_settled_o ?obs' n (dn\<beta> \<union> claims_of o\<beta>) - prev_settled_o obs n dn\<beta>"
      using smono prev_settled_o_mono_dn[of dn\<beta> "dn\<beta> \<union> claims_of o\<beta>" ?obs' n] by blast
    finally show "claims_of out = prev_settled_o ?obs' n (dn\<beta> \<union> claims_of o\<beta>) - prev_settled_o obs n dn\<beta>" .
  qed
qed

section \<open>The Next operator — the Future dual\<close>

text \<open>A child verdict at @{term "Suc i"} supports the Next verdict at @{term i}; a child verdict
  at \<open>0\<close> has no target and is dropped.  Point @{term i} settles once both its own and its
  successor's timestamps are known and @{term "(v, Suc i)"} is settled in the child — no point-\<open>0\<close>
  special case, since the successor always exists.  The arity conjunct is kept for uniformity.\<close>

definition next_settled :: "(tp \<rightharpoonup> nat) \<Rightarrow> nat \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "next_settled tm n dn\<beta> = {(v, i). length v = n \<and> tm i \<noteq> None \<and> tm (Suc i) \<noteq> None \<and>
     (v, Suc i) \<in> dn\<beta>}"

definition next_emitted :: "\<I> \<Rightarrow> (tp \<rightharpoonup> nat) \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "next_emitted I tm ooov\<beta> = {(v, i) | v i. (v, Suc i) \<in> ooov\<beta> \<and> next_qual I tm i}"

lemma next_settled_mono_tm: "tm \<subseteq>\<^sub>m tm' \<Longrightarrow> next_settled tm n dn\<beta> \<subseteq> next_settled tm' n dn\<beta>"
  by (auto simp: next_settled_def map_le_def dom_def)

lemma next_settled_mono_dn: "dn\<beta> \<subseteq> dn\<beta>' \<Longrightarrow> next_settled tm n dn\<beta> \<subseteq> next_settled tm n dn\<beta>'"
  by (auto simp: next_settled_def)

lemma next_settled_arity: "(v, i) \<in> next_settled tm n dn\<beta> \<Longrightarrow> length v = n"
  by (auto simp: next_settled_def)

lemma next_emitted_mono: "A \<subseteq> B \<Longrightarrow> next_emitted I tm A \<subseteq> next_emitted I tm B"
  by (auto simp: next_emitted_def)

lemma next_emitted_split:
  assumes sub: "B \<subseteq> A"
  shows "next_emitted I tm' A - next_emitted I tm B
       = (next_emitted I tm' B - next_emitted I tm B) \<union> next_emitted I tm' (A - B)"
proof -
  have dis: "next_emitted I tm' (A - B) \<inter> next_emitted I tm B = {}"
    by (auto simp: next_emitted_def)
  have un: "next_emitted I tm' A = next_emitted I tm' B \<union> next_emitted I tm' (A - B)"
    using sub by (auto simp: next_emitted_def)
  show ?thesis unfolding un using dis by blast
qed

subsection \<open>Operator-side twins and coupling\<close>

definition next_settled_o :: "obs_seq \<Rightarrow> nat \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "next_settled_o obs n dn\<beta> = {(v, i). length v = n \<and> obs_known obs i \<and> obs_known obs (Suc i) \<and>
     (v, Suc i) \<in> dn\<beta>}"

definition next_emitted_o :: "\<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "next_emitted_o I obs ooov\<beta> =
     {(v, i) | v i. (v, Suc i) \<in> ooov\<beta> \<and> special_certain Temporal.Future I obs (Suc i)}"

lemma next_settled_o_mono_dn: "dn\<beta> \<subseteq> dn\<beta>' \<Longrightarrow> next_settled_o obs n dn\<beta> \<subseteq> next_settled_o obs n dn\<beta>'"
  by (auto simp: next_settled_o_def)

lemma next_emitted_o_insert:
  "next_emitted_o I obs (insert (v, j) A)
     = (if j \<noteq> 0 \<and> special_certain Temporal.Future I obs j then {(v, j - 1)} else {})
       \<union> next_emitted_o I obs A"
  by (cases j) (auto simp: next_emitted_o_def)

lemma next_settled_o_rt:
  "robs_reflects \<pi> obs \<Longrightarrow> next_settled_o obs n dn\<beta> = next_settled (r\<tau> \<pi>) n dn\<beta>"
  unfolding next_settled_o_def next_settled_def by (simp add: obs_known_rt)

lemma next_emitted_o_rt:
  "robs_reflects \<pi> obs \<Longrightarrow> next_emitted_o I obs ooov\<beta> = next_emitted I (r\<tau> \<pi>) ooov\<beta>"
  unfolding next_emitted_o_def next_emitted_def
  by (simp add: special_certain_rt_Future)

subsection \<open>The operator, its invariant, and the step lemmas\<close>

primcorec next_op_r ::
  "\<I> \<Rightarrow> nat \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) list \<Rightarrow> 'a runary_operator" where
  "next_op_r I n obs dn\<beta> pend = Op (\<lambda>y. case y of
     rinput.Val k j v \<Rightarrow>
       (if j = 0 then ([], next_op_r I n obs dn\<beta> pend)
        else if special_certain Temporal.Future I obs j
        then ([routput.Val (j - 1) v], next_op_r I n obs dn\<beta> pend)
        else ([], next_op_r I n obs dn\<beta> (pend @ [(v, j)])))
   | rinput.Adv k A \<Rightarrow>
       ([routput.Adv (next_settled_o obs n (dn\<beta> \<union> A) - next_settled_o obs n dn\<beta>)],
        next_op_r I n obs (dn\<beta> \<union> A) pend)
   | rinput.TS i t \<Rightarrow>
       (let obs' = insert_into_obsseq i t obs;
            fp = List.partition (\<lambda>(v, j). special_certain Temporal.Future I obs' j) pend
        in (map (\<lambda>(v, j). routput.Val (j - 1) v) (fst fp)
              @ [routput.Adv (next_settled_o obs' n dn\<beta> - next_settled_o obs n dn\<beta>)],
            next_op_r I n obs' dn\<beta> (snd fp))))"

definition wf_nexti_r ::
  "\<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> nat \<Rightarrow> ('a list \<times> nat) list \<Rightarrow> bool" where
  "wf_nexti_r I obs dn\<beta> ooov\<beta> n pend \<longleftrightarrow>
     wf_obs_seq obs \<and>
     set pend = {(v, j). (v, j) \<in> ooov\<beta> \<and> j \<noteq> 0 \<and> \<not> special_certain Temporal.Future I obs j} \<and>
     (\<forall>(v, _) \<in> ooov\<beta>. length v = n)"

lemma next_op_r_step_Val:
  assumes "step (next_op_r I n obs dn\<beta> pend) (rinput.Val k j v) = (out, M)"
  shows "out = (if j \<noteq> 0 \<and> special_certain Temporal.Future I obs j
                then [routput.Val (j - 1) v] else []) \<and>
    M = next_op_r I n obs dn\<beta>
          (if j = 0 \<or> special_certain Temporal.Future I obs j then pend else pend @ [(v, j)]) \<and>
    claims_of out = {}"
proof -
  have "out = (if j \<noteq> 0 \<and> special_certain Temporal.Future I obs j
               then [routput.Val (j - 1) v] else []) \<and>
        M = next_op_r I n obs dn\<beta>
              (if j = 0 \<or> special_certain Temporal.Future I obs j then pend else pend @ [(v, j)])"
    using assms unfolding next_op_r.simps rinput.case by (auto split: if_splits)
  then show ?thesis by (auto split: if_splits)
qed

lemma next_op_r_step_Adv:
  assumes "step (next_op_r I n obs dn\<beta> pend) (rinput.Adv k A) = (out, M)"
  shows "M = next_op_r I n obs (dn\<beta> \<union> A) pend \<and>
    out = [routput.Adv (next_settled_o obs n (dn\<beta> \<union> A) - next_settled_o obs n dn\<beta>)] \<and>
    claims_of out = next_settled_o obs n (dn\<beta> \<union> A) - next_settled_o obs n dn\<beta>"
proof -
  have "out = [routput.Adv (next_settled_o obs n (dn\<beta> \<union> A) - next_settled_o obs n dn\<beta>)] \<and>
        M = next_op_r I n obs (dn\<beta> \<union> A) pend"
    using assms unfolding next_op_r.simps rinput.case by auto
  then show ?thesis by simp
qed

lemma next_op_r_step_TS:
  assumes "step (next_op_r I n obs dn\<beta> pend) (rinput.TS i t) = (out, M)"
  shows "M = next_op_r I n (insert_into_obsseq i t obs) dn\<beta>
           (filter (Not \<circ> (\<lambda>(v, j). special_certain Temporal.Future I (insert_into_obsseq i t obs) j)) pend) \<and>
    out = map (\<lambda>(v, j). routput.Val (j - 1) v)
            (filter (\<lambda>(v, j). special_certain Temporal.Future I (insert_into_obsseq i t obs) j) pend)
          @ [routput.Adv (next_settled_o (insert_into_obsseq i t obs) n dn\<beta> - next_settled_o obs n dn\<beta>)] \<and>
    claims_of out = next_settled_o (insert_into_obsseq i t obs) n dn\<beta> - next_settled_o obs n dn\<beta>"
proof -
  have peq: "out = map (\<lambda>(v, j). routput.Val (j - 1) v)
              (filter (\<lambda>(v, j). special_certain Temporal.Future I (insert_into_obsseq i t obs) j) pend)
              @ [routput.Adv (next_settled_o (insert_into_obsseq i t obs) n dn\<beta> - next_settled_o obs n dn\<beta>)] \<and>
        M = next_op_r I n (insert_into_obsseq i t obs) dn\<beta>
              (filter (Not \<circ> (\<lambda>(v, j). special_certain Temporal.Future I (insert_into_obsseq i t obs) j)) pend)"
    using assms unfolding next_op_r.simps rinput.case Let_def
    by (simp add: partition_filter1 partition_filter2)
  have "claims_of out = next_settled_o (insert_into_obsseq i t obs) n dn\<beta> - next_settled_o obs n dn\<beta>"
    unfolding conjunct1[OF peq] claims_of_append
    by (subst claims_of_all_Val_list) auto
  with peq show ?thesis by simp
qed

subsection \<open>The batch capstone\<close>

lemma next_op_r_steps_VA:
  "wf_nexti_r I obs dn\<beta> ooov\<beta> n pend \<Longrightarrow> rvalid_outputs dn\<beta> n o\<beta> \<Longrightarrow>
   steps (next_op_r I n obs dn\<beta> pend) (map (roi (0::1)) o\<beta>) = (out, M) \<Longrightarrow>
   (\<exists>pend'. M = next_op_r I n obs (dn\<beta> \<union> claims_of o\<beta>) pend' \<and>
      wf_nexti_r I obs (dn\<beta> \<union> claims_of o\<beta>) (ooov\<beta> \<union> {(v, i). routput.Val i v \<in> set o\<beta>}) n pend') \<and>
   rvalid_outputs (next_settled_o obs n dn\<beta>) n out \<and>
   {(v, i). routput.Val i v \<in> set out} = next_emitted_o I obs {(v, i). routput.Val i v \<in> set o\<beta>} \<and>
   claims_of out = next_settled_o obs n (dn\<beta> \<union> claims_of o\<beta>) - next_settled_o obs n dn\<beta>"
proof (induct o\<beta> arbitrary: dn\<beta> ooov\<beta> out M pend)
  case Nil
  then have "out = []" "M = next_op_r I n obs dn\<beta> pend" by simp_all
  then show ?case using Nil.prems(1) by (auto simp: next_emitted_o_def)
next
  case (Cons z os)
  obtain o1 M1 where s1: "step (next_op_r I n obs dn\<beta> pend) (roi (0::1) z) = (o1, M1)" by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 (map (roi (0::1)) os) = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (next_op_r I n obs dn\<beta> pend) (map (roi (0::1)) (z # os)) = (o1 @ o2, M2)"
    by (simp only: list.map steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" and MM: "M = M2" using Cons.prems(3) decomp by simp_all
  show ?case
  proof (cases z)
    case (Val j v)
    have hv: "(v, j) \<notin> dn\<beta>" and lv: "length v = n" and vo': "rvalid_outputs dn\<beta> n os"
      using Cons.prems(2) unfolding Val by auto
    have s1v: "step (next_op_r I n obs dn\<beta> pend) (rinput.Val 0 j v) = (o1, M1)"
      using s1 unfolding Val roi.simps .
    from next_op_r_step_Val[OF s1v] have
      o1eq: "o1 = (if j \<noteq> 0 \<and> special_certain Temporal.Future I obs j
                   then [routput.Val (j - 1) v] else [])" and
      M1eq: "M1 = next_op_r I n obs dn\<beta>
               (if j = 0 \<or> special_certain Temporal.Future I obs j then pend else pend @ [(v, j)])" and
      cl1: "claims_of o1 = {}" by auto
    have wf1: "wf_nexti_r I obs dn\<beta> (insert (v, j) ooov\<beta>) n
                 (if j = 0 \<or> special_certain Temporal.Future I obs j then pend else pend @ [(v, j)])"
      using Cons.prems(1) lv unfolding wf_nexti_r_def by (auto split: if_splits)
    from Cons.hyps[OF wf1 vo' s2[unfolded M1eq]] obtain pend2 where
      IHstate: "M2 = next_op_r I n obs (dn\<beta> \<union> claims_of os) pend2"
        "wf_nexti_r I obs (dn\<beta> \<union> claims_of os)
           (insert (v, j) ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os}) n pend2" and
      IHvo: "rvalid_outputs (next_settled_o obs n dn\<beta>) n o2" and
      IHvd: "{(w, k). routput.Val k w \<in> set o2} = next_emitted_o I obs {(w, k). routput.Val k w \<in> set os}" and
      IHcl: "claims_of o2 = next_settled_o obs n (dn\<beta> \<union> claims_of os) - next_settled_o obs n dn\<beta>" by blast
    have notin: "j \<noteq> 0 \<Longrightarrow> (v, j - 1) \<notin> next_settled_o obs n dn\<beta>"
      using hv by (cases j) (auto simp: next_settled_o_def)
    show ?thesis
    proof (intro conjI)
      have setq: "insert (v, j) ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os}
                = ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)}" unfolding Val by auto
      show "\<exists>pend'. M = next_op_r I n obs (dn\<beta> \<union> claims_of (z # os)) pend' \<and>
          wf_nexti_r I obs (dn\<beta> \<union> claims_of (z # os))
            (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) n pend'"
        using IHstate MM setq unfolding Val by auto
      have vo_o1: "rvalid_outputs (next_settled_o obs n dn\<beta>) n o1"
        unfolding o1eq using notin lv by (auto split: if_splits)
      have rd: "rout_D (next_settled_o obs n dn\<beta>) o1 = next_settled_o obs n dn\<beta>"
        unfolding o1eq by (simp split: if_splits)
      show "rvalid_outputs (next_settled_o obs n dn\<beta>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      have o1set: "{(w, k). routput.Val k w \<in> set o1}
                 = (if j \<noteq> 0 \<and> special_certain Temporal.Future I obs j then {(v, j - 1)} else {})"
        unfolding o1eq by (auto split: if_splits)
      have vset: "{(w, k). routput.Val k w \<in> set (z # os)}
                = insert (v, j) {(w, k). routput.Val k w \<in> set os}"
        unfolding Val by auto
      show "{(w, k). routput.Val k w \<in> set out} = next_emitted_o I obs {(w, k). routput.Val k w \<in> set (z # os)}"
        unfolding OUT val_set_append o1set vset next_emitted_o_insert IHvd by simp
      show "claims_of out = next_settled_o obs n (dn\<beta> \<union> claims_of (z # os)) - next_settled_o obs n dn\<beta>"
        unfolding OUT Val claims_of_append cl1 IHcl by simp
    qed
  next
    case (Adv A)
    have fr: "A \<inter> dn\<beta> = {}" and vo': "rvalid_outputs (dn\<beta> \<union> A) n os"
      using Cons.prems(2) unfolding Adv by auto
    have s1a: "step (next_op_r I n obs dn\<beta> pend) (rinput.Adv 0 A) = (o1, M1)"
      using s1 unfolding Adv roi.simps .
    from next_op_r_step_Adv[OF s1a] have
      M1eq: "M1 = next_op_r I n obs (dn\<beta> \<union> A) pend" and
      o1eq: "o1 = [routput.Adv (next_settled_o obs n (dn\<beta> \<union> A) - next_settled_o obs n dn\<beta>)]" and
      cl1: "claims_of o1 = next_settled_o obs n (dn\<beta> \<union> A) - next_settled_o obs n dn\<beta>" by auto
    have wf1: "wf_nexti_r I obs (dn\<beta> \<union> A) ooov\<beta> n pend"
      using Cons.prems(1) fr unfolding wf_nexti_r_def by auto
    from Cons.hyps[OF wf1 vo' s2[unfolded M1eq]] obtain pend2 where
      IHstate: "M2 = next_op_r I n obs ((dn\<beta> \<union> A) \<union> claims_of os) pend2"
        "wf_nexti_r I obs ((dn\<beta> \<union> A) \<union> claims_of os) (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os}) n pend2" and
      IHvo: "rvalid_outputs (next_settled_o obs n (dn\<beta> \<union> A)) n o2" and
      IHvd: "{(w, k). routput.Val k w \<in> set o2} = next_emitted_o I obs {(w, k). routput.Val k w \<in> set os}" and
      IHcl: "claims_of o2 = next_settled_o obs n ((dn\<beta> \<union> A) \<union> claims_of os) - next_settled_o obs n (dn\<beta> \<union> A)" by blast
    have sub1: "next_settled_o obs n dn\<beta> \<subseteq> next_settled_o obs n (dn\<beta> \<union> A)" by (rule next_settled_o_mono_dn) auto
    have sub2: "next_settled_o obs n (dn\<beta> \<union> A) \<subseteq> next_settled_o obs n ((dn\<beta> \<union> A) \<union> claims_of os)"
      by (rule next_settled_o_mono_dn) auto
    show ?thesis
    proof (intro conjI)
      show "\<exists>pend'. M = next_op_r I n obs (dn\<beta> \<union> claims_of (z # os)) pend' \<and>
          wf_nexti_r I obs (dn\<beta> \<union> claims_of (z # os))
            (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) n pend'"
        using IHstate MM unfolding Adv by (auto simp: claims_of_append Un_assoc)
      have rd: "rout_D (next_settled_o obs n dn\<beta>) o1 = next_settled_o obs n (dn\<beta> \<union> A)"
        unfolding o1eq using sub1 by (auto simp: rout_D_conv)
      have vo_o1: "rvalid_outputs (next_settled_o obs n dn\<beta>) n o1"
        unfolding o1eq by auto
      show "rvalid_outputs (next_settled_o obs n dn\<beta>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      show "{(w, k). routput.Val k w \<in> set out} = next_emitted_o I obs {(w, k). routput.Val k w \<in> set (z # os)}"
        unfolding OUT Adv using IHvd o1eq by auto
      have "claims_of out = (next_settled_o obs n (dn\<beta> \<union> A) - next_settled_o obs n dn\<beta>)
              \<union> (next_settled_o obs n ((dn\<beta> \<union> A) \<union> claims_of os) - next_settled_o obs n (dn\<beta> \<union> A))"
        unfolding OUT claims_of_append cl1 IHcl by simp
      also have "\<dots> = next_settled_o obs n ((dn\<beta> \<union> A) \<union> claims_of os) - next_settled_o obs n dn\<beta>"
        using sub1 sub2 by blast
      finally show "claims_of out = next_settled_o obs n (dn\<beta> \<union> claims_of (z # os)) - next_settled_o obs n dn\<beta>"
        unfolding Adv by (simp add: claims_of_append Un_assoc)
    qed
  qed
qed

subsection \<open>The TS transition and the composite\<close>

lemma special_certain_TS_det_Future:
  assumes refl: "robs_reflects \<pi> obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'"
      and kj: "obs_known obs (j - 1)" and kj': "obs_known obs j"
  shows "special_certain Temporal.Future I (insert_into_obsseq i t obs) j
       = special_certain Temporal.Future I obs j"
proof -
  have nl: "\<And>u. obs ! (find_index_obs i compare_tp obs) \<noteq> Literal i u"
    and lo: "fst (to_ts_range (obs ! (find_index_obs i compare_tp obs))) \<le> t"
    and hi: "enat t \<le> snd (to_ts_range (obs ! (find_index_obs i compare_tp obs)))"
    using robs_reflects_TS_conditions[OF refl wfobs ext] by blast+
  have e1: "approximate_ts (j - 1) (insert_into_obsseq i t obs) = approximate_ts (j - 1) obs"
    by (rule approximate_ts_insert_exact[OF wfobs nl lo hi obs_known_exact[OF kj]])
  have e2: "approximate_ts j (insert_into_obsseq i t obs) = approximate_ts j obs"
    by (rule approximate_ts_insert_exact[OF wfobs nl lo hi obs_known_exact[OF kj']])
  show ?thesis
    unfolding special_certain_def tp_qualifies_def using e1 e2 by simp
qed

lemma next_flush_fresh:
  assumes refl: "robs_reflects \<pi> obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'"
      and jnz: "j \<noteq> 0"
      and nc: "\<not> special_certain Temporal.Future I obs j"
      and c': "special_certain Temporal.Future I (insert_into_obsseq i t obs) j"
  shows "(v, j - 1) \<notin> next_settled_o obs n dn\<beta>"
proof
  assume "(v, j - 1) \<in> next_settled_o obs n dn\<beta>"
  then have kj: "obs_known obs (j - 1)" and kj': "obs_known obs (Suc (j - 1))"
    unfolding next_settled_o_def by auto
  have kj'': "obs_known obs j" using kj' jnz by simp
  have "special_certain Temporal.Future I (insert_into_obsseq i t obs) j
      = special_certain Temporal.Future I obs j"
    by (rule special_certain_TS_det_Future[OF refl wfobs ext kj kj''])
  then show False using nc c' by simp
qed

lemma wf_nexti_r_TS:
  assumes wf: "wf_nexti_r I obs dn\<beta> ooov\<beta> n pend"
      and refl: "robs_reflects \<pi> obs"
      and ext: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'"
  shows "wf_nexti_r I (insert_into_obsseq i t obs) dn\<beta> ooov\<beta> n
           (filter (Not \<circ> (\<lambda>(v, j). special_certain Temporal.Future I (insert_into_obsseq i t obs) j)) pend)"
proof -
  have wfobs: "wf_obs_seq obs"
    and pnd: "set pend = {(v, j). (v, j) \<in> ooov\<beta> \<and> j \<noteq> 0 \<and> \<not> special_certain Temporal.Future I obs j}"
    and ln: "\<forall>(v, _) \<in> ooov\<beta>. length v = n"
    using wf unfolding wf_nexti_r_def by auto
  have nl: "\<And>u. obs ! (find_index_obs i compare_tp obs) \<noteq> Literal i u"
    and lo: "fst (to_ts_range (obs ! (find_index_obs i compare_tp obs))) \<le> t"
    and hi: "enat t \<le> snd (to_ts_range (obs ! (find_index_obs i compare_tp obs)))"
    using robs_reflects_TS_conditions[OF refl wfobs ext] by blast+
  have wfobs': "wf_obs_seq (insert_into_obsseq i t obs)"
    by (rule wf_obs_seq_insert_into_obsseq[OF wfobs nl lo hi])
  have mono: "\<And>j. special_certain Temporal.Future I obs j \<Longrightarrow>
                  special_certain Temporal.Future I (insert_into_obsseq i t obs) j"
    using special_certain_TS_mono[OF refl wfobs ext] by blast
  have "set (filter (Not \<circ> (\<lambda>(v, j). special_certain Temporal.Future I (insert_into_obsseq i t obs) j)) pend)
      = {(v, j). (v, j) \<in> ooov\<beta> \<and> j \<noteq> 0 \<and> \<not> special_certain Temporal.Future I (insert_into_obsseq i t obs) j}"
    unfolding set_filter pnd using mono by auto
  then show ?thesis using wfobs' ln unfolding wf_nexti_r_def by simp
qed

lemma next_flush_emitted_delta:
  assumes wf: "wf_nexti_r I obs dn\<beta> ooov\<beta> n pend"
      and refl: "robs_reflects \<pi> obs" and ext: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'"
  shows "{(w, k). routput.Val k w \<in> set (map (\<lambda>(v, j). routput.Val (j - 1) v)
           (filter (\<lambda>(v, j). special_certain Temporal.Future I (insert_into_obsseq i t obs) j) pend))}
       = next_emitted_o I (insert_into_obsseq i t obs) ooov\<beta> - next_emitted_o I obs ooov\<beta>"
proof -
  have wfobs: "wf_obs_seq obs"
    and pnd: "set pend = {(v, j). (v, j) \<in> ooov\<beta> \<and> j \<noteq> 0 \<and> \<not> special_certain Temporal.Future I obs j}"
    using wf unfolding wf_nexti_r_def by auto
  have lhs: "{(w, k). routput.Val k w \<in> set (map (\<lambda>(v, j). routput.Val (j - 1) v)
           (filter (\<lambda>(v, j). special_certain Temporal.Future I (insert_into_obsseq i t obs) j) pend))}
      = {(v, j - 1) | v j. (v, j) \<in> set pend \<and> special_certain Temporal.Future I (insert_into_obsseq i t obs) j}"
    by (auto simp: image_iff)
  show ?thesis
    unfolding lhs pnd next_emitted_o_def
  proof (intro equalityI subsetI)
    fix y assume "y \<in> {(v, j - 1) | v j. (v, j) \<in> {(v, j). (v, j) \<in> ooov\<beta> \<and> j \<noteq> 0 \<and>
        \<not> special_certain Temporal.Future I obs j} \<and>
        special_certain Temporal.Future I (insert_into_obsseq i t obs) j}"
    then obtain v j where y: "y = (v, j - 1)" and mem: "(v, j) \<in> ooov\<beta>" and jnz: "j \<noteq> 0"
      and nc: "\<not> special_certain Temporal.Future I obs j"
      and c': "special_certain Temporal.Future I (insert_into_obsseq i t obs) j" by blast
    have sj: "Suc (j - 1) = j" using jnz by simp
    show "y \<in> {(v, i') | v i'. (v, Suc i') \<in> ooov\<beta> \<and>
            special_certain Temporal.Future I (insert_into_obsseq i t obs) (Suc i')}
          - {(v, i') | v i'. (v, Suc i') \<in> ooov\<beta> \<and> special_certain Temporal.Future I obs (Suc i')}"
      using y mem nc c' sj by auto
  next
    fix y assume "y \<in> {(v, i') | v i'. (v, Suc i') \<in> ooov\<beta> \<and>
            special_certain Temporal.Future I (insert_into_obsseq i t obs) (Suc i')}
          - {(v, i') | v i'. (v, Suc i') \<in> ooov\<beta> \<and> special_certain Temporal.Future I obs (Suc i')}"
    then obtain v i' where y: "y = (v, i')" and mem: "(v, Suc i') \<in> ooov\<beta>"
      and c': "special_certain Temporal.Future I (insert_into_obsseq i t obs) (Suc i')"
      and nc: "\<not> special_certain Temporal.Future I obs (Suc i')" by blast
    show "y \<in> {(v, j - 1) | v j. (v, j) \<in> {(v, j). (v, j) \<in> ooov\<beta> \<and> j \<noteq> 0 \<and>
        \<not> special_certain Temporal.Future I obs j} \<and>
        special_certain Temporal.Future I (insert_into_obsseq i t obs) j}"
      using y mem c' nc by (intro CollectI exI[of _ v] exI[of _ "Suc i'"]) auto
  qed
qed

lemma next_op_r_steps_TS_batch:
  assumes wf: "wf_nexti_r I obs dn\<beta> ooov\<beta> n pend"
      and refl: "robs_reflects \<pi> obs"
      and ext: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'"
      and vo: "rvalid_outputs dn\<beta> n o\<beta>"
      and st: "steps (next_op_r I n obs dn\<beta> pend) (rinput.TS i t # map (roi (0::1)) o\<beta>) = (out, M)"
  shows "(\<exists>pend'. M = next_op_r I n (insert_into_obsseq i t obs) (dn\<beta> \<union> claims_of o\<beta>) pend' \<and>
      wf_nexti_r I (insert_into_obsseq i t obs) (dn\<beta> \<union> claims_of o\<beta>)
        (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>}) n pend') \<and>
   rvalid_outputs (next_settled_o obs n dn\<beta>) n out \<and>
   {(v, k). routput.Val k v \<in> set out}
     = (next_emitted_o I (insert_into_obsseq i t obs) ooov\<beta> - next_emitted_o I obs ooov\<beta>)
       \<union> next_emitted_o I (insert_into_obsseq i t obs) {(v, k). routput.Val k v \<in> set o\<beta>} \<and>
   claims_of out = next_settled_o (insert_into_obsseq i t obs) n (dn\<beta> \<union> claims_of o\<beta>)
                 - next_settled_o obs n dn\<beta>"
proof -
  let ?obs' = "insert_into_obsseq i t obs"
  let ?c' = "\<lambda>(v, j). special_certain Temporal.Future I ?obs' j"
  obtain o1 M1 where s1: "step (next_op_r I n obs dn\<beta> pend) (rinput.TS i t) = (o1, M1)"
    by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 (map (roi (0::1)) o\<beta>) = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (next_op_r I n obs dn\<beta> pend) (rinput.TS i t # map (roi (0::1)) o\<beta>) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" and MM: "M = M2" using st decomp by simp_all
  from next_op_r_step_TS[OF s1] have
    M1eq: "M1 = next_op_r I n ?obs' dn\<beta> (filter (Not \<circ> ?c') pend)" and
    o1eq: "o1 = map (\<lambda>(v, j). routput.Val (j - 1) v) (filter ?c' pend)
             @ [routput.Adv (next_settled_o ?obs' n dn\<beta> - next_settled_o obs n dn\<beta>)]" and
    cl1: "claims_of o1 = next_settled_o ?obs' n dn\<beta> - next_settled_o obs n dn\<beta>" by auto
  have wfobs: "wf_obs_seq obs"
    and pnd: "set pend = {(v, j). (v, j) \<in> ooov\<beta> \<and> j \<noteq> 0 \<and> \<not> special_certain Temporal.Future I obs j}"
    and ln: "\<forall>(v, _) \<in> ooov\<beta>. length v = n"
    using wf unfolding wf_nexti_r_def by auto
  have wf1: "wf_nexti_r I ?obs' dn\<beta> ooov\<beta> n (filter (Not \<circ> ?c') pend)"
    by (rule wf_nexti_r_TS[OF wf refl ext])
  from next_op_r_steps_VA[OF wf1 vo s2[unfolded M1eq]] obtain pend2 where
    Bstate: "M2 = next_op_r I n ?obs' (dn\<beta> \<union> claims_of o\<beta>) pend2"
      "wf_nexti_r I ?obs' (dn\<beta> \<union> claims_of o\<beta>) (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>}) n pend2" and
    Bvo: "rvalid_outputs (next_settled_o ?obs' n dn\<beta>) n o2" and
    Bvd: "{(v, k). routput.Val k v \<in> set o2} = next_emitted_o I ?obs' {(v, k). routput.Val k v \<in> set o\<beta>}" and
    Bcl: "claims_of o2 = next_settled_o ?obs' n (dn\<beta> \<union> claims_of o\<beta>) - next_settled_o ?obs' n dn\<beta>"
    by blast
  have refl': "robs_reflects \<pi>' ?obs'" by (rule robs_reflects_TS[OF refl wfobs ext])
  have smono: "next_settled_o obs n dn\<beta> \<subseteq> next_settled_o ?obs' n dn\<beta>"
    unfolding next_settled_o_rt[OF refl] next_settled_o_rt[OF refl']
    by (rule next_settled_mono_tm[OF extend_rt_TS_r\<tau>_le[OF ext]])
  show ?thesis
  proof (intro conjI)
    show "\<exists>pend'. M = next_op_r I n ?obs' (dn\<beta> \<union> claims_of o\<beta>) pend' \<and>
        wf_nexti_r I ?obs' (dn\<beta> \<union> claims_of o\<beta>) (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>}) n pend'"
      using Bstate MM by auto
    have voflush: "rvalid_outputs (next_settled_o obs n dn\<beta>) n
        (map (\<lambda>(v, j). routput.Val (j - 1) v) (filter ?c' pend))"
    proof (rule rvalid_outputs_all_Val_gen)
      show "\<forall>z \<in> set (map (\<lambda>(v, j). routput.Val (j - 1) v) (filter ?c' pend)).
              \<exists>k w. z = routput.Val k w \<and> (w, k) \<notin> next_settled_o obs n dn\<beta> \<and> length w = n"
      proof
        fix z assume "z \<in> set (map (\<lambda>(v, j). routput.Val (j - 1) v) (filter ?c' pend))"
        then obtain v j where zvj: "z = routput.Val (j - 1) v" and mem: "(v, j) \<in> set pend"
          and c': "special_certain Temporal.Future I ?obs' j" by auto
        have nc: "\<not> special_certain Temporal.Future I obs j" and inv: "(v, j) \<in> ooov\<beta>"
          and jnz: "j \<noteq> 0" using mem unfolding pnd by auto
        have fresh: "(v, j - 1) \<notin> next_settled_o obs n dn\<beta>"
          by (rule next_flush_fresh[OF refl wfobs ext jnz nc c'])
        have lw: "length v = n" using inv ln by auto
        show "\<exists>k w. z = routput.Val k w \<and> (w, k) \<notin> next_settled_o obs n dn\<beta> \<and> length w = n"
          using zvj fresh lw by blast
      qed
    qed
    have rdflush: "rout_D (next_settled_o obs n dn\<beta>)
        (map (\<lambda>(v, j). routput.Val (j - 1) v) (filter ?c' pend)) = next_settled_o obs n dn\<beta>"
      unfolding rout_D_conv by (subst claims_of_all_Val_list) auto
    have voA: "rvalid_outputs (next_settled_o obs n dn\<beta>) n
        [routput.Adv (next_settled_o ?obs' n dn\<beta> - next_settled_o obs n dn\<beta>)]"
      by auto
    have vo_o1: "rvalid_outputs (next_settled_o obs n dn\<beta>) n o1"
      unfolding o1eq rvalid_outputs_append_iff rdflush using voflush voA by simp
    have rd1: "rout_D (next_settled_o obs n dn\<beta>) o1 = next_settled_o ?obs' n dn\<beta>"
      unfolding rout_D_conv cl1 using smono by auto
    show "rvalid_outputs (next_settled_o obs n dn\<beta>) n out"
      unfolding OUT rvalid_outputs_append_iff rd1 using vo_o1 Bvo by simp
    have o1vals: "{(v, k). routput.Val k v \<in> set o1}
        = {(v, k). routput.Val k v \<in> set (map (\<lambda>(v, j). routput.Val (j - 1) v) (filter ?c' pend))}"
      unfolding o1eq by auto
    show "{(v, k). routput.Val k v \<in> set out}
        = (next_emitted_o I ?obs' ooov\<beta> - next_emitted_o I obs ooov\<beta>)
          \<union> next_emitted_o I ?obs' {(v, k). routput.Val k v \<in> set o\<beta>}"
      unfolding OUT val_set_append o1vals Bvd
      unfolding next_flush_emitted_delta[OF wf refl ext] ..
    have "claims_of out = (next_settled_o ?obs' n dn\<beta> - next_settled_o obs n dn\<beta>)
            \<union> (next_settled_o ?obs' n (dn\<beta> \<union> claims_of o\<beta>) - next_settled_o ?obs' n dn\<beta>)"
      unfolding OUT claims_of_append cl1 Bcl by simp
    also have "\<dots> = next_settled_o ?obs' n (dn\<beta> \<union> claims_of o\<beta>) - next_settled_o obs n dn\<beta>"
      using smono next_settled_o_mono_dn[of dn\<beta> "dn\<beta> \<union> claims_of o\<beta>" ?obs' n] by blast
    finally show "claims_of out = next_settled_o ?obs' n (dn\<beta> \<union> claims_of o\<beta>) - next_settled_o obs n dn\<beta>" .
  qed
qed

end
