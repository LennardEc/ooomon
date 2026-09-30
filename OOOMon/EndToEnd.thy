(*  The monitor network as a concrete function of the formula, and its invariant at start-up.

    step_correct is conditional on wf_state, so on its own it says nothing about any PARTICULAR
    monitor.  This file supplies the missing half: a build function, and a proof that what it
    builds satisfies the invariant at the empty trace.  Only then does the step theorem apply to
    something one can actually run.

    Range analogue of wf_rstate_build_r in Progress/EndToEndRefined.thy.
*)

theory EndToEnd
  imports Correct
begin

section \<open>Everything is empty at the empty trace\<close>

text \<open>At \<^const>\<open>rempty\<close> nothing is known: no fact, no timestamp, no completed time-point.  So
  every completed set is empty and every verdict set is empty, and each operator's invariant
  reduces to "the buffers are empty" -- which is how the build function initialises them.\<close>

lemma compl_set_rempty [simp]: "compl_set rempty \<alpha> = {}"
  by (induct \<alpha>) auto

text \<open>The index has to be generalised as well as the environment: \<^const>\<open>Prev\<close> recurses at
  \<open>i - 1\<close> and \<^const>\<open>Next\<close> at \<open>Suc i\<close>.\<close>

lemma ooomon_rempty [simp]: "\<not> ooomon rempty m i \<alpha>"
  by (induct \<alpha> arbitrary: m i) (auto split: nat.splits)

lemma oooverdicts_rempty [simp]: "oooverdicts rempty \<alpha> = {}"
  unfolding oooverdicts_def by simp

lemma emitted_empty [simp]: "emitted Map.empty = {}"
  unfolding emitted_def by simp

lemma buf_set_empty [simp]: "buf_set (\<lambda>_. Map.empty) k = {}"
  unfolding buf_set_def buf_at_def by simp

section \<open>The build function\<close>

text \<open>One clause per covered constructor, each matching the corresponding
  \<^const>\<open>wf_state\<close> constructor exactly: the same operator, the same attribute lists, and
  empty completed sets and buffers.  \<^const>\<open>Since\<close> carries three empty stores rather than
  one -- the completed sets, the back-index and the satisfaction mapping -- plus the same start-up
  observation sequence \<^const>\<open>Prev\<close> and \<^const>\<open>Next\<close> use, and its projection is the
  one \<open>wf_temporal_gc Temporal.Past\<close> pins, from \<open>\<beta>\<close>-tuples down to \<open>\<alpha>\<close>-keys.
  \<^const>\<open>Until\<close> is initialised identically -- the two operators differ in their mode
  argument and their collector, not in what they start with.  The two remaining constructors are
  given the stateless \<^const>\<open>pred_op\<close> on an impossible predicate as a placeholder; nothing
  is claimed about them and \<open>wf_state\<close> has no constructor to claim it with.\<close>

fun build :: "tra \<Rightarrow> event_data poperator" where
  "build (Pred p ts) = pred_op p ts"
| "build (Equality t1 t2) = equality_op t1 t2 0"
| "build (FilterEq \<alpha> neg t1 t2) =
     comp_op (\<lambda>_ :: 1. build \<alpha>) (filtereq_op (fv_tra \<alpha>) neg t1 t2)"
| "build (ExtendEq \<alpha> x t) =
     comp_op (\<lambda>_ :: 1. build \<alpha>) (extendeq_op (fv_tra \<alpha>) (fv_tra (ExtendEq \<alpha> x t)) x t)"
| "build (Exists \<alpha>) =
     comp_op (\<lambda>_ :: 1. build \<alpha>) (exists_op (fv_tra \<alpha>) tps_empty Map.empty)"
| "build (tra.Union \<alpha> \<beta>) =
     comp_op (\<lambda>k. if k = (1 :: 2) then build \<alpha> else build \<beta>)
       (union_op (\<lambda>_. tps_empty) (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>) Map.empty)"
| "build (Join \<alpha> \<beta>) =
     comp_op (\<lambda>k. if k = (1 :: 2) then build \<alpha> else build \<beta>)
       (join_op (\<lambda>_. tps_empty) (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>)
          (\<lambda>_. Map.empty))"
| "build (AntiJoin \<alpha> \<beta>) =
     comp_op (\<lambda>k. if k = (1 :: 2) then build \<alpha> else build \<beta>)
       (antijoin_op (\<lambda>_. tps_empty) (perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>))
          (\<lambda>_. Map.empty))"
| "build (Prev I \<beta>) =
     comp_op (\<lambda>_ :: 1. build \<beta>)
       (special_op True I tps_empty [InfInterval 0 0] [])"
| "build (Next I \<beta>) =
     comp_op (\<lambda>_ :: 1. build \<beta>)
       (special_op False I tps_empty [InfInterval 0 0] [])"
| "build (Since \<alpha> I \<beta>) =
     comp_op (\<lambda>k. if k = (1 :: 2) then build \<alpha> else build \<beta>)
       (since_op (\<lambda>_. tps_empty) (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I
          [InfInterval 0 0] (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>)
          [] Map.empty)"
| "build (Until \<alpha> I \<beta>) =
     comp_op (\<lambda>k. if k = (1 :: 2) then build \<alpha> else build \<beta>)
       (until_op (\<lambda>_. tps_empty) (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I
          [InfInterval 0 0] (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>)
          [] Map.empty)"
| "build (NegSince \<alpha> I \<beta>) =
     comp_op (\<lambda>k. if k = (1 :: 2) then build \<alpha> else build \<beta>)
       (neg_since_op (\<lambda>_. tps_empty) (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I
          [InfInterval 0 0] (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>)
          [] Map.empty)"
| "build (NegUntil \<alpha> I \<beta>) =
     comp_op (\<lambda>k. if k = (1 :: 2) then build \<alpha> else build \<beta>)
       (neg_until_op (\<lambda>_. tps_empty) (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I
          [InfInterval 0 0] (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>)
          [] Map.empty)"

text \<open>The two start-up facts about the initial observation sequence, which nothing needed
  before: \<^const>\<open>special_op\<close> is the first operator to carry one.  A single unbounded
  interval starting at time-point 0 says exactly "nothing is known", which is what
  \<^const>\<open>rempty\<close> records: every bound is trivial and no \<^const>\<open>Literal\<close> is
  present, so both \<^const>\<open>Literal\<close> clauses of \<^const>\<open>obs_reflects\<close> are
  vacuous.\<close>

lemma wf_obs_seq_start: "wf_obs_seq [InfInterval 0 0]"
  unfolding wf_obs_seq_def by simp

text \<open>Extract the shared step rather than leaving \<open>simp\<close> to rediscover it inside each
  bound: no time-point carries a timestamp, so every collection the bounds are taken over is
  empty, and both bounds fall back on the trivial element they are seeded with.\<close>

text \<open>Stated on the CONSTANT function rather than on \<open>r\<tau> rempty\<close>: \<open>simp\<close>
  rewrites the latter to the former on its way in, so a rule phrased the other way never matches.\<close>

lemma these_const_None [simp]: "Option.these ((\<lambda>_. None) ` S) = {}"
  unfolding Option.these_def by (auto simp: image_iff)

lemma lower_rempty [simp]: "lower rempty k = 0"
  unfolding lower_def by simp

lemma upper_rempty [simp]: "upper rempty k = \<infinity>"
  unfolding upper_def by simp

lemma obs_reflects_start: "obs_reflects rempty [InfInterval 0 0]"
  unfolding obs_reflects_def approximate_ts_def by simp

section \<open>The temporal invariant at the empty state\<close>

text \<open>\<^const>\<open>Since\<close> is the first constructor whose bundled invariant is not a one-line
  set equation, so its start-up case is extracted.  Everything the big conjunct of
  \<open>wf_temporal_gc Temporal.Past\<close> demands of the stored sequences is vacuous when nothing is stored: the
  back-index is empty, the satisfaction mapping is \<^const>\<open>Map.empty\<close>, so only the
  \<open>None\<close> branch is ever taken, and both verdict sets are empty so the sets it must equal are
  empty too.  What is NOT vacuous is the pair of shape conditions, and they come from
  \<open>wf_tra\<close>: the free variables of \<open>\<alpha>\<close> are among those of \<open>\<beta>\<close>,
  hence its attribute list is no longer -- a \<^const>\<open>Since\<close> verdict is stored at
  \<open>\<beta>\<close> arity and read back at \<open>\<alpha>\<close> arity.\<close>

lemma wf_temporal_gc_empty:
  assumes at1: "attrs (1 :: 2) = fv_tra \<alpha>" and at2: "attrs (2 :: 2) = fv_tra \<beta>"
  shows "wf_temporal_gc mode m {} {} \<alpha> \<beta> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I
           [InfInterval 0 0] attrs [] Map.empty"
proof (cases mode)
  case Future
  show ?thesis
    unfolding Future wf_temporal_gc_Future_unfold
    using at1 at2
    by (simp add: distinct_fv_tra back_index_all_\<alpha>_def)
next
  case Past
  show ?thesis
    unfolding Past wf_temporal_gc_Past_unfold
    using at1 at2
    by (simp add: distinct_fv_tra back_index_all_\<alpha>_def)
qed

text \<open>And the bundled invariant itself.  The two channel couplings are the empty-set equations,
  the observation-sequence pair is the start-up fact above, and the maximality conjunct is vacuous
  for the same reason the big \<^const>\<open>wf_temporal_gc\<close> conjunct is: nothing is stored.\<close>

lemma wf_since_start:
  assumes fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
  shows "wf_since rempty \<alpha> \<beta> (\<lambda>_. tps_empty) (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I
           [InfInterval 0 0] (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty"
proof -
  have core: "wf_temporal_gc Temporal.Past (min (hull_of tps_empty) (hull_of tps_empty) - 1)
                {} {} \<alpha> \<beta>
                (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I
                [InfInterval 0 0]
                (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty"
    by (rule wf_temporal_gc_empty) simp_all
  show ?thesis
    unfolding wf_since_def wf_temporal_shape_def
    using core fv obs_reflects_start wf_obs_seq_start by (simp add: sats_maximal_def)
qed

text \<open>The negated twins of \<open>wf_temporal_gc_empty\<close> and \<open>wf_since_start\<close>, for both
  modes at once.  Everything the big conjunct demands of the stored sequences is vacuous when
  nothing is stored, and the maximality conjunct is vacuous for the same reason.  The mode branch of
  \<^const>\<open>rwf_negi_gc\<close> chooses a different description of the stored break list, but both
  descriptions are a comprehension over an EMPTY verdict set and so are both empty; the one
  conjunct that reads the frontier, the coverage of live beta verdicts, is vacuous for the same
  reason, so the derived frontier costs nothing at start-up either.  The completed sets start EMPTY, which is
  \<open>compl_set rempty\<close> on both channels, so the two couplings that make this operator read
  its carrier are the empty-set equations at start-up and cost nothing.\<close>

lemma rwf_negi_gc_empty:
  assumes at1: "attrs (1 :: 2) = fv_tra \<alpha>" and at2: "attrs (2 :: 2) = fv_tra \<beta>"
  shows "rwf_negi_gc mode m dn {} {} \<alpha> \<beta>
           (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I [InfInterval 0 0] attrs [] Map.empty"
proof (cases mode)
  case Future
  show ?thesis
    unfolding Future rwf_negi_gc_unfold
    using at1 at2
    by (simp add: distinct_fv_tra back_index_all_\<alpha>_def)
next
  case Past
  show ?thesis
    unfolding Past rwf_negi_gc_unfold
    using at1 at2
    by (simp add: distinct_fv_tra back_index_all_\<alpha>_def)
qed

lemma wf_NegSince_start:
  assumes fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
  shows "wf_NegSince rempty \<alpha> \<beta> (\<lambda>_. tps_empty) (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I
           [InfInterval 0 0] (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty"
proof -
  have core: "rwf_negi_gc Temporal.Past
                (min (hull_of tps_empty) (hull_of tps_empty) - 1) (\<lambda>_ :: 2. tps_empty) {} {}
                \<alpha> \<beta> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I [InfInterval 0 0]
                (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty"
    by (rule rwf_negi_gc_empty) simp_all
  show ?thesis
    unfolding wf_NegSince_def wf_temporal_shape_def
    using core fv obs_reflects_start wf_obs_seq_start by (simp add: sats_maximal_def)
qed

lemma wf_NegUntil_start:
  assumes fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
  shows "wf_NegUntil rempty \<alpha> \<beta> (\<lambda>_. tps_empty) (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I
           [InfInterval 0 0] (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty"
proof -
  have core: "rwf_negi_gc Temporal.Future
                (wm_until_op I [InfInterval 0 0]
                   (min (hull_of tps_empty) (hull_of tps_empty)) - 1) (\<lambda>_ :: 2. tps_empty) {} {}
                \<alpha> \<beta> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I [InfInterval 0 0]
                (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty"
    by (rule rwf_negi_gc_empty) simp_all
  show ?thesis
    unfolding wf_NegUntil_def wf_temporal_shape_def
    using core fv obs_reflects_start wf_obs_seq_start by (simp add: sats_maximal_fut_def)
qed

text \<open>\<^const>\<open>Until\<close>'s start-up case is the same argument on the Future invariant, and it is
  no harder despite the frontier being derived: \<^const>\<open>wf_temporal_gc\<close> is parametric in the
  frontier and nothing it demands of the stored sequences mentions it once nothing is stored.  The
  one conjunct \<^const>\<open>wf_since\<close> does not have is trivial here: no verdict has arrived, so
  the \<open>\<alpha>\<close>-set is empty and hence finite.\<close>

lemma wf_until_start:
  assumes fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
  shows "wf_until rempty \<alpha> \<beta> (\<lambda>_. tps_empty) (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I
           [InfInterval 0 0] (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty"
proof -
  have core: "wf_temporal_gc Temporal.Future (wm_until_op I [InfInterval 0 0]
                  (min (hull_of tps_empty) (hull_of tps_empty)) - 1)
                {} {} \<alpha> \<beta>
                (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I
                [InfInterval 0 0]
                (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty"
    by (rule wf_temporal_gc_empty) simp_all
  show ?thesis
    unfolding wf_until_def wf_temporal_shape_def
    using core fv obs_reflects_start wf_obs_seq_start by (simp add: sats_maximal_fut_def)
qed

section \<open>The fragment the range layer covers\<close>

text \<open>The fragment covered, STRUCTURALLY: a formula is in it when it and every subformula is.
  Historically the predicate carried \<open>False\<close> clauses for the operators that had no
  \<^const>\<open>wf_state\<close> constructor yet; the window-completion campaign gave every
  constructor one, so today every clause is \<open>True\<close> or a conjunction of recursive
  calls, and the predicate is provably vacuous (\<open>fragment_True\<close> below).  It is
  deliberately retained: the function is defined by exhaustive pattern matching over the
  formula datatype, so a future 15th constructor raises a pattern-completeness warning
  HERE, at exactly the place where its coverage by the build theorem must be decided.\<close>

fun fragment :: "tra \<Rightarrow> bool" where
  "fragment (Pred _ _) = True"
| "fragment (Equality _ _) = True"
| "fragment (FilterEq \<alpha> _ _ _) = fragment \<alpha>"
| "fragment (ExtendEq \<alpha> _ _) = fragment \<alpha>"
| "fragment (Exists \<alpha>) = fragment \<alpha>"
| "fragment (tra.Union \<alpha> \<beta>) = (fragment \<alpha> \<and> fragment \<beta>)"
| "fragment (Join \<alpha> \<beta>) = (fragment \<alpha> \<and> fragment \<beta>)"
| "fragment (AntiJoin \<alpha> \<beta>) = (fragment \<alpha> \<and> fragment \<beta>)"
| "fragment (Prev _ \<beta>) = fragment \<beta>"
| "fragment (Next _ \<beta>) = fragment \<beta>"
| "fragment (Since \<alpha> _ \<beta>) = (fragment \<alpha> \<and> fragment \<beta>)"
| "fragment (Until \<alpha> _ \<beta>) = (fragment \<alpha> \<and> fragment \<beta>)"
| "fragment (NegSince \<alpha> _ \<beta>) = (fragment \<alpha> \<and> fragment \<beta>)"
| "fragment (NegUntil \<alpha> _ \<beta>) = (fragment \<alpha> \<and> fragment \<beta>)"

text \<open>The vacuity, made a theorem.  Because \<^const>\<open>fragment\<close> holds of every formula,
  the build theorem and the three capstones below carry no structural hypothesis at all.\<close>

lemma fragment_True: "fragment \<phi>"
  by (induct \<phi>) auto

section \<open>What is built satisfies the invariant\<close>

text \<open>Induction over the formula.  Each case picks the matching \<^const>\<open>wf_state\<close> constructor
  and discharges its bundled invariant, which at \<^const>\<open>rempty\<close> is entirely a matter of the
  simp lemmas above: the completed sets are empty on both sides, and so are the buffers.  The
  \<open>wf_tra\<close> hypothesis supplies exactly the side conditions the constructors carry --
  the term restrictions at the leaves, the free-variable agreement at Union, and the containment
  at AntiJoin.\<close>

theorem wf_state_build:
  "wf_tra \<phi> \<Longrightarrow> wf_state rempty (build \<phi>) \<phi>"
proof (induct \<phi>)
  case (Pred p ts)
  thus ?case by (auto intro!: wf_state.rwf_Pred)
next
  case (Equality t1 t2)
  thus ?case by (auto intro!: wf_state.rwf_Equality)
next
  case (FilterEq \<alpha> neg t1 t2)
  thus ?case by (auto intro!: wf_state.rwf_FilterEq)
next
  case (ExtendEq \<alpha> x t)
  thus ?case by (auto intro!: wf_state.rwf_ExtendEq)
next
  case (Exists \<alpha>)
  hence "wf_state rempty (build \<alpha>) \<alpha>" by simp
  moreover have "wf_exists rempty \<alpha> (fv_tra \<alpha>) tps_empty Map.empty"
    unfolding wf_exists_def by simp
  ultimately show ?case by (auto intro!: wf_state.rwf_Exists)
next
  case (Union \<alpha> \<beta>)
  hence a: "wf_state rempty (build \<alpha>) \<alpha>" and b: "wf_state rempty (build \<beta>) \<beta>" by simp_all
  have "wf_union rempty \<alpha> \<beta> (\<lambda>_. tps_empty)
          (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>) Map.empty"
    unfolding wf_union_def using Union.prems by (simp add: distinct_card[OF distinct_fv_tra])
  with a b show ?case by (auto intro!: wf_state.rwf_Union)
next
  case (Join \<alpha> \<beta>)
  hence a: "wf_state rempty (build \<alpha>) \<alpha>" and b: "wf_state rempty (build \<beta>) \<beta>" by simp_all
  have "wf_join rempty \<alpha> \<beta> (\<lambda>_. tps_empty)
          (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>) (\<lambda>_. Map.empty)"
    unfolding wf_join_def by simp
  with a b show ?case by (auto intro!: wf_state.rwf_Join)
next
  case (AntiJoin \<alpha> \<beta>)
  hence a: "wf_state rempty (build \<alpha>) \<alpha>" and b: "wf_state rempty (build \<beta>) \<beta>" by simp_all
  have "wf_antijoin rempty \<alpha> \<beta> (\<lambda>_. tps_empty) (perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>))
          (\<lambda>_. Map.empty)"
    unfolding wf_antijoin_def using AntiJoin.prems by (simp add: ANTIJOIN_def)
  with a b show ?case by (auto intro!: wf_state.rwf_AntiJoin)
next
  case (Prev I \<beta>)
  hence "wf_state rempty (build \<beta>) \<beta>" by simp
  moreover have "wf_special rempty True I \<beta> tps_empty [InfInterval 0 0] []"
    unfolding wf_special_def using obs_reflects_start wf_obs_seq_start by simp
  ultimately show ?case by (auto intro!: wf_state.rwf_Prev)
next
  case (Next I \<beta>)
  hence "wf_state rempty (build \<beta>) \<beta>" by simp
  moreover have "wf_special rempty False I \<beta> tps_empty [InfInterval 0 0] []"
    unfolding wf_special_def using obs_reflects_start wf_obs_seq_start by simp
  ultimately show ?case by (auto intro!: wf_state.rwf_Next)
next
  case (Since \<alpha> I \<beta>)
  hence a: "wf_state rempty (build \<alpha>) \<alpha>" and b: "wf_state rempty (build \<beta>) \<beta>"
    and fvsub: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" by simp_all
  have w: "wf_since rempty \<alpha> \<beta> (\<lambda>_. tps_empty) (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I
             [InfInterval 0 0] (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty"
    by (rule wf_since_start[OF fvsub])
  from a b w show ?case by (auto intro!: wf_state.rwf_Since)
next
  case (Until \<alpha> I \<beta>)
  hence a: "wf_state rempty (build \<alpha>) \<alpha>" and b: "wf_state rempty (build \<beta>) \<beta>"
    and fvsub: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" by simp_all
  have w: "wf_until rempty \<alpha> \<beta> (\<lambda>_. tps_empty) (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I
             [InfInterval 0 0] (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty"
    by (rule wf_until_start[OF fvsub])
  from a b w show ?case by (auto intro!: wf_state.rwf_Until)
next
  case (NegSince \<alpha> I \<beta>)
  hence a: "wf_state rempty (build \<alpha>) \<alpha>" and b: "wf_state rempty (build \<beta>) \<beta>"
    and fvsub: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" by simp_all
  have w: "wf_NegSince rempty \<alpha> \<beta> (\<lambda>_. tps_empty) (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I
             [InfInterval 0 0] (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty"
    by (rule wf_NegSince_start[OF fvsub])
  from a b w show ?case by (auto intro!: wf_state.rwf_NegSince)
next
  case (NegUntil \<alpha> I \<beta>)
  hence a: "wf_state rempty (build \<alpha>) \<alpha>" and b: "wf_state rempty (build \<beta>) \<beta>"
    and fvsub: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" by simp_all
  have w: "wf_NegUntil rempty \<alpha> \<beta> (\<lambda>_. tps_empty) (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I
             [InfInterval 0 0] (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty"
    by (rule wf_NegUntil_start[OF fvsub])
  from a b w show ?case by (auto intro!: wf_state.rwf_NegUntil)
qed

(*  The range development, end to end: from a formula to a claim about satisfaction.

    Three layers meet here and none of them mentions the others' internals:
      step_correct (Correct.thy)   what a run of the network emits, in terms of verdicts
      Spec.thy                     what verdicts mean, in terms of the semantics
      wf_state_build (above)       that the network one actually builds satisfies the invariant

    Range analogue of the monitor_*_build_r corollaries in Progress/EndToEndRefined.thy.
*)

section \<open>The end-to-end theorem: from a formula to a correct run\<close>

section \<open>What a run emits\<close>

text \<open>The batch theorem with the verdict half projected out.  Starting from \<^const>\<open>rempty\<close> the
  subtracted set is empty, so the emitted tuples are exactly the verdict set of the trace the run
  has observed.\<close>

theorem monitor_correct_range:
  assumes wf: "wf_state \<pi> M \<phi>"
      and leg: "extends_list evs \<pi> \<pi>'"
      and run: "steps M evs = (out, M')"
  shows "{(v, i). oVal i v \<in> set out} = oooverdicts \<pi>' \<phi> - oooverdicts \<pi> \<phi>"
  using steps_correct[OF wf leg run] unfolding step_ok_def by blast

corollary monitor_correct_range_rempty:
  assumes wf: "wf_state rempty M \<phi>"
      and leg: "extends_list evs rempty \<pi>"
      and run: "steps M evs = (out, M')"
  shows "{(v, i). oVal i v \<in> set out} = oooverdicts \<pi> \<phi>"
  using monitor_correct_range[OF wf leg run] by simp

text \<open>The three facts a running monitor is usually asked for, stated where they belong: between
  an ARBITRARY pair of observations rather than from the empty one.  Each is a consequence of
  @{thm [source] monitor_correct_range}, whose right-hand side names only the two observations
  and the formula, so none of them needs an induction of its own.  The \<^const>\<open>rempty\<close> forms at
  the end of this file are their specialisations.\<close>

text \<open>(1) Output is append-only.  No invariant appears, because none is needed: this is a fact
  about \<^const>\<open>steps\<close> and holds of ANY operator, correct or not.  It is the plumbing half of
  "no verdict is retracted" and carries none of the meaning.\<close>

corollary steps_output_append_only:
  assumes run:  "steps M xs = (out, M1)"
      and run': "steps M (xs @ ys) = (out', M2)"
  shows "\<exists>w. out' = out @ w"
proof -
  obtain w M3 where s: "steps M1 ys = (w, M3)" by (cases "steps M1 ys") auto
  have "steps M (xs @ ys) = (out @ w, M3)"
    using run s by (simp add: steps_append)
  thus ?thesis using run' by auto
qed

text \<open>(2) Verdicts accumulate, in resumable form.  An operator state carries no record of what
  it has already emitted, so "everything emitted so far" is not expressible from a mid-run state;
  it has to be carried as a hypothesis.  Doing so is what generalises the statement away from
  \<^const>\<open>rempty\<close>, which is simply the case where nothing has been emitted and
  @{thm [source] oooverdicts_rempty} discharges the hypothesis.  The content is the specification's
  own monotonicity: the batch emits the difference, and the difference closes the gap exactly.\<close>

corollary monitor_verdicts_accumulate:
  assumes wf:  "wf_state \<pi> M \<phi>"
      and acc: "{(v, i). oVal i v \<in> set as} = oooverdicts \<pi> \<phi>"
      and ext: "extends_list evs \<pi> \<pi>'"
      and run: "steps M evs = (out, M')"
  shows "{(v, i). oVal i v \<in> set (as @ out)} = oooverdicts \<pi>' \<phi>"
proof -
  have d: "{(v, i). oVal i v \<in> set out} = oooverdicts \<pi>' \<phi> - oooverdicts \<pi> \<phi>"
    by (rule monitor_correct_range[OF wf ext run])
  have m: "oooverdicts \<pi> \<phi> \<subseteq> oooverdicts \<pi>' \<phi>"
    by (rule oooverdicts_mono_list[OF ext])
  have "{(v, i). oVal i v \<in> set (as @ out)}
        = {(v, i). oVal i v \<in> set as} \<union> {(v, i). oVal i v \<in> set out}"
    by auto
  also have "... = oooverdicts \<pi> \<phi> \<union> (oooverdicts \<pi>' \<phi> - oooverdicts \<pi> \<phi>)"
    unfolding acc d ..
  also have "... = oooverdicts \<pi>' \<phi>" using m by blast
  finally show ?thesis .
qed

text \<open>(2') The same fact without the history.  A verdict emitted by a batch is a verdict of every
  later observation, however the run continues.  This is the semantic content of "no verdict is
  ever retracted" stated from a mid-run state, where the cumulative output is not available; the
  later batch's output does not even appear.  The \<^const>\<open>rempty\<close> form at the end of this file
  compares two cumulative outputs instead, which it can because from the empty observation the
  cumulative output is pinned exactly.\<close>

corollary monitor_verdicts_stable_range:
  assumes wf:  "wf_state \<pi> M \<phi>"
      and leg: "extends_list xs \<pi> \<pi>'"
      and ext: "extends_list ys \<pi>' \<pi>''"
      and run: "steps M xs = (out, M')"
  shows "{(v, i). oVal i v \<in> set out} \<subseteq> oooverdicts \<pi>'' \<phi>"
proof -
  have "{(v, i). oVal i v \<in> set out} = oooverdicts \<pi>' \<phi> - oooverdicts \<pi> \<phi>"
    by (rule monitor_correct_range[OF wf leg run])
  also have "\<dots> \<subseteq> oooverdicts \<pi>' \<phi>" by blast
  also have "\<dots> \<subseteq> oooverdicts \<pi>'' \<phi>" by (rule oooverdicts_mono_list[OF ext])
  finally show ?thesis .
qed

text \<open>(3) Consecutive batches partition the new verdicts.  This is the statement a chain
  \<open>\<pi> \<rightarrow> \<pi>' \<rightarrow> \<pi>''\<close> actually needs, and it is stronger than a stability inclusion: nothing is
  emitted twice across the two batches, and together they emit precisely what the composite step
  owes.  Because the obligations telescope, no three-point statement has to be proved separately;
  it falls out of the two-point one applied twice.\<close>

corollary monitor_batches_partition:
  assumes wf: "wf_state \<pi> M \<phi>"
      and e1: "extends_list xs \<pi> \<pi>'"
      and e2: "extends_list ys \<pi>' \<pi>''"
      and r1: "steps M xs = (out, M')"
      and r2: "steps M' ys = (out', M'')"
  shows "{(v, i). oVal i v \<in> set out} \<inter> {(v, i). oVal i v \<in> set out'} = {}"
    and "{(v, i). oVal i v \<in> set out} \<union> {(v, i). oVal i v \<in> set out'}
           = oooverdicts \<pi>'' \<phi> - oooverdicts \<pi> \<phi>"
proof -
  have wf': "wf_state \<pi>' M' \<phi>" using steps_correct[OF wf e1 r1] by blast
  have d1: "{(v, i). oVal i v \<in> set out} = oooverdicts \<pi>' \<phi> - oooverdicts \<pi> \<phi>"
    by (rule monitor_correct_range[OF wf e1 r1])
  have d2: "{(v, i). oVal i v \<in> set out'} = oooverdicts \<pi>'' \<phi> - oooverdicts \<pi>' \<phi>"
    by (rule monitor_correct_range[OF wf' e2 r2])
  have m1: "oooverdicts \<pi> \<phi> \<subseteq> oooverdicts \<pi>' \<phi>"
    by (rule oooverdicts_mono_list[OF e1])
  have m2: "oooverdicts \<pi>' \<phi> \<subseteq> oooverdicts \<pi>'' \<phi>"
    by (rule oooverdicts_mono_list[OF e2])
  show "{(v, i). oVal i v \<in> set out} \<inter> {(v, i). oVal i v \<in> set out'} = {}"
    unfolding d1 d2 by blast
  show "{(v, i). oVal i v \<in> set out} \<union> {(v, i). oVal i v \<in> set out'}
          = oooverdicts \<pi>'' \<phi> - oooverdicts \<pi> \<phi>"
    unfolding d1 d2 using m1 m2 by blast
qed

text \<open>(4) The route is immaterial.  Two states that are both well formed at the same observation
  emit the same verdicts on reaching the same later observation, however their inputs were ordered
  or interleaved, and even if the two states are not the same state.  The hypothesis is that both
  runs reach \<open>\<pi>'\<close>, not that one input is a permutation of the other: a progress claim requires the
  time-stamps it covers to be recorded already, so permuting a legal sequence can make it
  illegal.\<close>

corollary monitor_route_insensitive:
  assumes wfM: "wf_state \<pi> M \<phi>" and wfN: "wf_state \<pi> N \<phi>"
      and e1: "extends_list xs \<pi> \<pi>'" and e2: "extends_list ys \<pi> \<pi>'"
      and r1: "steps M xs = (out, M')" and r2: "steps N ys = (out', N')"
  shows "{(v, i). oVal i v \<in> set out} = {(v, i). oVal i v \<in> set out'}"
  using monitor_correct_range[OF wfM e1 r1] monitor_correct_range[OF wfN e2 r2] by simp

text \<open>(5) A run of any number of batches.  The two-batch statement telescopes, and a consumer of the
  stream sees many batches, so the run form is stated once.  A run cut into batches is described
  by two functions, one collecting the outputs batch by batch, one threading the observation from
  each batch to the next.  The corollary is the partition over the whole run: the batches emit
  pairwise disjoint verdict sets, and together they emit exactly the composite delta.  Pairwise
  is stated on positions rather than on the set of emitted sets, so that two batches emitting the
  same non-empty set would be a violation and not an identification.\<close>

fun steps_batches ::
  "('a pinput, 'a output) op \<Rightarrow> 'a pinput list list
     \<Rightarrow> 'a output list list \<times> ('a pinput, 'a output) op" where
  "steps_batches M [] = ([], M)"
| "steps_batches M (b # bs) = (case steps M b of (out, M') \<Rightarrow>
     (case steps_batches M' bs of (outs, M'') \<Rightarrow> (out # outs, M'')))"

fun extends_batches ::
  "'a pinput list list \<Rightarrow> (Formula.name \<times> 'a list) rtrace
     \<Rightarrow> (Formula.name \<times> 'a list) rtrace \<Rightarrow> bool" where
  "extends_batches [] \<pi> \<pi>' = (\<pi> = \<pi>')"
| "extends_batches (b # bs) \<pi> \<pi>'' =
     (\<exists>\<pi>'. extends_list b \<pi> \<pi>' \<and> extends_batches bs \<pi>' \<pi>'')"

lemma oooverdicts_mono_batches:
  "extends_batches bs \<pi> \<pi>' \<Longrightarrow> oooverdicts \<pi> \<phi> \<subseteq> oooverdicts \<pi>' \<phi>"
proof (induct bs arbitrary: \<pi>)
  case Nil thus ?case by simp
next
  case (Cons b bs)
  from Cons.prems obtain \<pi>\<^sub>1
    where e: "extends_list b \<pi> \<pi>\<^sub>1" and es: "extends_batches bs \<pi>\<^sub>1 \<pi>'" by auto
  show ?case using oooverdicts_mono_list[OF e] Cons.hyps[OF es] by blast
qed

lemma monitor_run_partition_aux:
  "wf_state \<pi> M \<phi> \<Longrightarrow> extends_batches bs \<pi> \<pi>' \<Longrightarrow> steps_batches M bs = (outs, M') \<Longrightarrow>
   length outs = length bs \<and> wf_state \<pi>' M' \<phi> \<and>
   (\<forall>j k. j < k \<longrightarrow> k < length outs \<longrightarrow>
      {(v, i). oVal i v \<in> set (outs ! j)} \<inter> {(v, i). oVal i v \<in> set (outs ! k)} = {}) \<and>
   (\<Union>out \<in> set outs. {(v, i). oVal i v \<in> set out}) = oooverdicts \<pi>' \<phi> - oooverdicts \<pi> \<phi>"
proof (induct bs arbitrary: \<pi> M outs M')
  case Nil
  hence "\<pi>' = \<pi>" and "outs = []" and "M' = M" by simp_all
  thus ?case using Nil.prems(1) by simp
next
  case (Cons b bs)
  from Cons.prems(2) obtain \<pi>\<^sub>1
    where e: "extends_list b \<pi> \<pi>\<^sub>1" and es: "extends_batches bs \<pi>\<^sub>1 \<pi>'" by auto
  obtain out\<^sub>1 M\<^sub>1 where s1: "steps M b = (out\<^sub>1, M\<^sub>1)" by fastforce
  obtain outs' M\<^sub>2 where s2: "steps_batches M\<^sub>1 bs = (outs', M\<^sub>2)" by fastforce
  from Cons.prems(3) s1 s2 have o: "outs = out\<^sub>1 # outs'" and m: "M' = M\<^sub>2" by simp_all
  have wf1: "wf_state \<pi>\<^sub>1 M\<^sub>1 \<phi>" using steps_correct[OF Cons.prems(1) e s1] by blast
  have d1: "{(v, i). oVal i v \<in> set out\<^sub>1} = oooverdicts \<pi>\<^sub>1 \<phi> - oooverdicts \<pi> \<phi>"
    by (rule monitor_correct_range[OF Cons.prems(1) e s1])
  from Cons.hyps[OF wf1 es s2]
  have len: "length outs' = length bs" and wf2: "wf_state \<pi>' M\<^sub>2 \<phi>"
    and pw: "\<forall>j k. j < k \<longrightarrow> k < length outs' \<longrightarrow>
       {(v, i). oVal i v \<in> set (outs' ! j)} \<inter> {(v, i). oVal i v \<in> set (outs' ! k)} = {}"
    and un: "(\<Union>out \<in> set outs'. {(v, i). oVal i v \<in> set out})
               = oooverdicts \<pi>' \<phi> - oooverdicts \<pi>\<^sub>1 \<phi>"
    by blast+
  have m1: "oooverdicts \<pi> \<phi> \<subseteq> oooverdicts \<pi>\<^sub>1 \<phi>" by (rule oooverdicts_mono_list[OF e])
  have m2: "oooverdicts \<pi>\<^sub>1 \<phi> \<subseteq> oooverdicts \<pi>' \<phi>" by (rule oooverdicts_mono_batches[OF es])
  have tail_sub: "{(v, i). oVal i v \<in> set (outs' ! k)} \<subseteq> oooverdicts \<pi>' \<phi> - oooverdicts \<pi>\<^sub>1 \<phi>"
    if k: "k < length outs'" for k
  proof -
    have "outs' ! k \<in> set outs'" using k by (rule nth_mem)
    hence "{(v, i). oVal i v \<in> set (outs' ! k)}
             \<subseteq> (\<Union>out \<in> set outs'. {(v, i). oVal i v \<in> set out})" by blast
    thus ?thesis unfolding un .
  qed
  show ?case
  proof (intro conjI)
    show "length outs = length (b # bs)" unfolding o using len by simp
    show "wf_state \<pi>' M' \<phi>" unfolding m by (rule wf2)
    show "\<forall>j k. j < k \<longrightarrow> k < length outs \<longrightarrow>
        {(v, i). oVal i v \<in> set (outs ! j)} \<inter> {(v, i). oVal i v \<in> set (outs ! k)} = {}"
    proof (intro allI impI)
      fix j k assume jk: "j < k" and kl: "k < length outs"
      obtain k' where k': "k = Suc k'" using jk by (cases k) auto
      show "{(v, i). oVal i v \<in> set (outs ! j)} \<inter> {(v, i). oVal i v \<in> set (outs ! k)} = {}"
      proof (cases j)
        case 0
        have "{(v, i). oVal i v \<in> set (outs' ! k')} \<subseteq> oooverdicts \<pi>' \<phi> - oooverdicts \<pi>\<^sub>1 \<phi>"
          using tail_sub kl unfolding o k' by simp
        thus ?thesis unfolding o 0 k' using d1 by auto
      next
        case (Suc j')
        have "j' < k'" and "k' < length outs'" using jk kl unfolding Suc k' o by simp_all
        thus ?thesis unfolding o Suc k' using pw by simp
      qed
    qed
    have "(\<Union>out \<in> set outs. {(v, i). oVal i v \<in> set out})
            = {(v, i). oVal i v \<in> set out\<^sub>1} \<union> (\<Union>out \<in> set outs'. {(v, i). oVal i v \<in> set out})"
      unfolding o by simp
    also have "\<dots> = (oooverdicts \<pi>\<^sub>1 \<phi> - oooverdicts \<pi> \<phi>) \<union> (oooverdicts \<pi>' \<phi> - oooverdicts \<pi>\<^sub>1 \<phi>)"
      unfolding d1 un ..
    also have "\<dots> = oooverdicts \<pi>' \<phi> - oooverdicts \<pi> \<phi>" using m1 m2 by blast
    finally show "(\<Union>out \<in> set outs. {(v, i). oVal i v \<in> set out})
                    = oooverdicts \<pi>' \<phi> - oooverdicts \<pi> \<phi>" .
  qed
qed

corollary monitor_run_partition:
  assumes wf: "wf_state \<pi> M \<phi>"
      and leg: "extends_batches bs \<pi> \<pi>'"
      and run: "steps_batches M bs = (outs, M')"
  shows "length outs = length bs"
    and "j < k \<Longrightarrow> k < length outs \<Longrightarrow>
           {(v, i). oVal i v \<in> set (outs ! j)} \<inter> {(v, i). oVal i v \<in> set (outs ! k)} = {}"
    and "(\<Union>out \<in> set outs. {(v, i). oVal i v \<in> set out}) = oooverdicts \<pi>' \<phi> - oooverdicts \<pi> \<phi>"
  using monitor_run_partition_aux[OF wf leg run] by blast+

text \<open>From the empty observation the subtracted set vanishes, so over the whole run the verdicts of
  the observed trace are emitted exactly once each, in the batch during which they became due.\<close>

corollary monitor_run_partition_build:
  assumes wf: "wf_tra \<phi>"
      and leg: "extends_batches bs rempty \<pi>"
      and run: "steps_batches (build \<phi>) bs = (outs, M')"
  shows "(\<Union>out \<in> set outs. {(v, i). oVal i v \<in> set out}) = oooverdicts \<pi> \<phi>"
    and "j < k \<Longrightarrow> k < length outs \<Longrightarrow>
           {(v, i). oVal i v \<in> set (outs ! j)} \<inter> {(v, i). oVal i v \<in> set (outs ! k)} = {}"
  using monitor_run_partition[OF wf_state_build[OF wf] leg run] by auto

section \<open>Sound and complete against satisfaction\<close>

text \<open>The two statements the development exists to make.  Soundness is unconditional: anything the
  monitor reports is true of any trace the observation embeds in.  Completeness is conditional on
  the time-point being COMPLETE for the formula, which is the honest statement -- an out-of-order
  monitor cannot report what it has not yet been told, and \<^const>\<open>compl_set\<close> is exactly the
  record of what it has been told.\<close>

text \<open>First from any coupled state.  Soundness needs no history: a verdict a batch emits is a
  verdict of the observation the batch reaches, and therefore holds on every trace that
  observation embeds into.  Completeness does need the history, because the verdict owed at a
  settled time-point may have been emitted before the batch began, and a state carries no record
  of that.  The honest mid-run statement is therefore a disjunction, already a verdict of the
  observation the batch started from, or emitted by the batch.  From the empty observation the
  first disjunct vanishes, which gives the forms that follow.\<close>

theorem monitor_sound_wrt_trace_from:
  assumes wf:  "wf_state \<pi> M \<phi>"
      and leg: "extends_list xs \<pi> \<pi>'"
      and run: "steps M xs = (out, M')"
      and emb: "rembed \<pi>' \<sigma>"
      and o:   "oVal i t \<in> set out"
      and v:   "\<forall>p < length (fv_tra \<phi>). v ! (fv_tra \<phi> ! p) = t ! p"
  shows "ooosat \<sigma> v i \<phi>"
proof -
  have "(t, i) \<in> oooverdicts \<pi>' \<phi>"
    using monitor_correct_range[OF wf leg run] o by blast
  thus ?thesis by (rule oooverdicts_sound[OF emb _ v])
qed

theorem monitor_complete_wrt_trace_from:
  assumes wf:  "wf_state \<pi> M \<phi>"
      and leg: "extends_list xs \<pi> \<pi>'"
      and run: "steps M xs = (out, M')"
      and emb: "rembed \<pi>' \<sigma>"
      and cov: "i \<in> compl_set \<pi>' \<phi>"
      and sat: "ooosat \<sigma> v i \<phi>"
  shows "(map (\<lambda>x. v ! x) (fv_tra \<phi>), i) \<in> oooverdicts \<pi> \<phi> \<or>
         oVal i (map (\<lambda>x. v ! x) (fv_tra \<phi>)) \<in> set out"
proof -
  have "(map (\<lambda>x. v ! x) (fv_tra \<phi>), i) \<in> oooverdicts \<pi>' \<phi>"
    by (rule oooverdicts_complete[OF emb cov sat])
  thus ?thesis using monitor_correct_range[OF wf leg run] by blast
qed

theorem monitor_sound_wrt_trace_range:
  assumes wf: "wf_state rempty M \<phi>"
      and leg: "extends_list evs rempty \<pi>"
      and run: "steps M evs = (out, M')"
      and emb: "rembed \<pi> \<sigma>"
      and o: "oVal i t \<in> set out"
      and v: "\<forall>p < length (fv_tra \<phi>). v ! (fv_tra \<phi> ! p) = t ! p"
  shows "ooosat \<sigma> v i \<phi>"
  by (rule monitor_sound_wrt_trace_from[OF wf leg run emb o v])

theorem monitor_complete_wrt_trace_range:
  assumes wf: "wf_state rempty M \<phi>"
      and leg: "extends_list evs rempty \<pi>"
      and run: "steps M evs = (out, M')"
      and emb: "rembed \<pi> \<sigma>"
      and cov: "i \<in> compl_set \<pi> \<phi>"
      and sat: "ooosat \<sigma> v i \<phi>"
  shows "oVal i (map (\<lambda>x. v ! x) (fv_tra \<phi>)) \<in> set out"
  using monitor_complete_wrt_trace_from[OF wf leg run emb cov sat] by simp

section \<open>For the network the build function produces\<close>

text \<open>The same three statements with the invariant discharged, so the only hypotheses left are
  about the formula and the input: it is well formed, and the token sequence is a legal
  observation.  No structural hypothesis remains: the range track is total, so the fragment
  predicate is vacuous and appears in no statement.  This is the form in which the development
  can be read as a claim about a monitor one can run.\<close>

corollary monitor_correct_build:
  assumes wf: "wf_tra \<phi>"
      and leg: "extends_list evs rempty \<pi>"
      and run: "steps (build \<phi>) evs = (out, M')"
  shows "{(v, i). oVal i v \<in> set out} = oooverdicts \<pi> \<phi>"
  by (rule monitor_correct_range_rempty[OF wf_state_build[OF wf] leg run])

corollary monitor_sound_wrt_trace_build:
  assumes wf: "wf_tra \<phi>"
      and leg: "extends_list evs rempty \<pi>"
      and run: "steps (build \<phi>) evs = (out, M')"
      and emb: "rembed \<pi> \<sigma>"
      and o: "oVal i t \<in> set out"
      and v: "\<forall>p < length (fv_tra \<phi>). v ! (fv_tra \<phi> ! p) = t ! p"
  shows "ooosat \<sigma> v i \<phi>"
  by (rule monitor_sound_wrt_trace_range[OF wf_state_build[OF wf] leg run emb o v])

corollary monitor_complete_wrt_trace_build:
  assumes wf: "wf_tra \<phi>"
      and leg: "extends_list evs rempty \<pi>"
      and run: "steps (build \<phi>) evs = (out, M')"
      and emb: "rembed \<pi> \<sigma>"
      and cov: "i \<in> compl_set \<pi> \<phi>"
      and sat: "ooosat \<sigma> v i \<phi>"
  shows "oVal i (map (\<lambda>x. v ! x) (fv_tra \<phi>)) \<in> set out"
  by (rule monitor_complete_wrt_trace_range[OF wf_state_build[OF wf] leg run emb cov sat])


section \<open>Streaming consequences of the capstone\<close>

text \<open>A helper the development does not have: legality composes along concatenation.
  Needed because \<^const>\<open>extends_list\<close> is a RELATION, not the option-returning function the
  earlier design used, so the trace reached by a longer run cannot simply be computed from the
  shorter one; it has to be threaded.\<close>

lemma extends_list_append:
  "extends_list xs \<pi> \<pi>' \<Longrightarrow> extends_list ys \<pi>' \<pi>'' \<Longrightarrow>
   extends_list (xs @ ys) \<pi> \<pi>''"
proof (induct xs arbitrary: \<pi>)
  case Nil thus ?case by simp
next
  case (Cons ev xs)
  from Cons.prems(1) obtain \<pi>\<^sub>1 where
    e: "extends ev \<pi> \<pi>\<^sub>1" and r: "extends_list xs \<pi>\<^sub>1 \<pi>'" by auto
  from Cons.hyps[OF r Cons.prems(2)] e show ?case by auto
qed

text \<open>(1) The output is append-only.  Note what this does NOT say: it is a property of
  \<^const>\<open>steps\<close> alone and holds of ANY operator, correct or not.  It is the plumbing
  half of "no verdict is retracted"; the semantic half is \<open>monitor_verdicts_stable\<close> below,
  and that is the one that carries the meaning.\<close>

corollary monitor_never_retracts:
  assumes run:  "steps (build \<phi>) xs = (out, M)"
      and run': "steps (build \<phi>) (xs @ ys) = (out', M')"
  shows "\<exists>w. out' = out @ w"
proof -
  obtain w M'' where s: "steps M ys = (w, M'')" by (cases "steps M ys") auto
  have "steps (build \<phi>) (xs @ ys) = (out @ w, M'')"
    using run s by (simp add: steps_append)
  thus ?thesis using run' by auto
qed

text \<open>(2) The statement the phrase "no verdict is ever retracted" actually needs: a verdict
  emitted on a shorter run is still a verdict of the longer run's trace.  This does NOT follow
  from append-only output; it needs the verdict set to grow under trace extension
  (\<^const>\<open>oooverdicts\<close> monotonicity) together with the capstone pinning the emitted set
  exactly.  Together: at every point the output is exactly what the prefix determines, and what
  the prefix determines only ever grows.\<close>

corollary monitor_verdicts_stable:
  assumes wf:   "wf_tra \<phi>"
      and leg:  "extends_list xs rempty \<pi>"
      and ext:  "extends_list ys \<pi> \<pi>'"
      and run:  "steps (build \<phi>) xs = (out, M)"
      and run': "steps (build \<phi>) (xs @ ys) = (out', M')"
  shows "{(v, i). oVal i v \<in> set out} \<subseteq> {(v, i). oVal i v \<in> set out'}"
proof -
  have leg': "extends_list (xs @ ys) rempty \<pi>'"
    by (rule extends_list_append[OF leg ext])
  have a: "{(v, i). oVal i v \<in> set out} = oooverdicts \<pi> \<phi>"
    by (rule monitor_correct_build[OF wf leg run])
  have b: "{(v, i). oVal i v \<in> set out'} = oooverdicts \<pi>' \<phi>"
    by (rule monitor_correct_build[OF wf leg' run'])
  have "oooverdicts \<pi> \<phi> \<subseteq> oooverdicts \<pi>' \<phi>"
    by (rule oooverdicts_mono_list[OF ext])
  thus ?thesis unfolding a b .
qed

text \<open>(3) Arrival order is immaterial.  Two legal inputs that reach the SAME trace emit the same
  verdicts, however they were ordered or interleaved.  Immediate from the capstone, which pins the
  emitted set to an expression naming only the trace and the formula.  Note the hypothesis is not
  that \<open>xs\<close> and \<open>ys\<close> are permutations of one another, which is both stronger than
  needed and not sufficient (a permutation of a legal sequence need not be legal), but only that
  they reach the same trace.\<close>

corollary monitor_order_insensitive:
  assumes wf:   "wf_tra \<phi>"
      and leg:  "extends_list xs rempty \<pi>"
      and leg': "extends_list ys rempty \<pi>"
      and run:  "steps (build \<phi>) xs = (out, M)"
      and run': "steps (build \<phi>) ys = (out', M')"
  shows "{(v, i). oVal i v \<in> set out} = {(v, i). oVal i v \<in> set out'}"
  using monitor_correct_build[OF wf leg run] monitor_correct_build[OF wf leg' run'] by simp

end
