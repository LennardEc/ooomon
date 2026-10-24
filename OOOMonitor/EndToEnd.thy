(*  build constructs the monitor network of a formula, and wf_state_build shows that the network
    satisfies wf_state at the empty trace, which discharges the hypothesis of step_correct.  The
    end-to-end statements about a run follow.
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

text \<open>Each clause builds the operator of the matching \<^const>\<open>wf_state\<close> constructor, with empty
  completed sets and buffers; the binary temporal operators project \<open>\<beta>\<close>-tuples to
  \<open>\<alpha>\<close>-keys, as their invariants pin.\<close>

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

text \<open>\<open>[InfInterval 0 0]\<close> says that nothing is known, as \<^const>\<open>rempty\<close> does: every bound is
  trivial and no \<^const>\<open>Literal\<close> is present, so both \<^const>\<open>Literal\<close> clauses of
  \<^const>\<open>obs_reflects\<close> are vacuous.\<close>

lemma wf_obs_seq_start: "wf_obs_seq [InfInterval 0 0]"
  unfolding wf_obs_seq_def by simp

text \<open>No time-point of \<^const>\<open>rempty\<close> carries a timestamp, so both bounds fall back on the
  element they are seeded with.\<close>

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

text \<open>When nothing is stored, every demand of \<^const>\<open>wf_temporal_gc\<close> on the stored sequences is
  vacuous: the back-index is empty and the satisfaction mapping is \<^const>\<open>Map.empty\<close>, so only
  the \<open>None\<close> branch is taken.\<close>

lemma wf_temporal_gc_empty:
  assumes at1: "attrs (1 :: 2) = fv_tra \<alpha>" and at2: "attrs (2 :: 2) = fv_tra \<beta>"
  shows "wf_temporal_gc mode LB LA {} {} \<alpha> \<beta> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I
           [InfInterval 0 0] attrs [] Map.empty"
  unfolding wf_temporal_gc_def using at1 at2 by (simp add: back_index_all_\<alpha>_def)

lemma wf_since_start:
  assumes fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
  shows "wf_since rempty \<alpha> \<beta> (\<lambda>_. tps_empty) (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I
           [InfInterval 0 0] (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty"
  unfolding wf_since_def wf_temporal_shape_def
  using fv obs_reflects_start wf_obs_seq_start
  by (simp add: wf_temporal_gc_empty since_cover_def sats_cover_def)

lemma wf_neg_gc_empty:
  assumes at1: "attrs (1 :: 2) = fv_tra \<alpha>" and at2: "attrs (2 :: 2) = fv_tra \<beta>"
  shows "wf_neg_gc mode LB LP D {} {} \<alpha> \<beta> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I
           [InfInterval 0 0] attrs [] Map.empty"
  unfolding wf_neg_gc_def using at1 at2 by (simp add: back_index_all_\<alpha>_def)

lemma wf_NegSince_start:
  assumes fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
  shows "wf_NegSince rempty \<alpha> \<beta> (\<lambda>_. tps_empty) (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I
           [InfInterval 0 0] (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty"
  unfolding wf_NegSince_def wf_temporal_shape_def
  using fv obs_reflects_start wf_obs_seq_start
  by (simp add: wf_neg_gc_empty since_cover_def sats_cover_def)

lemma wf_NegUntil_start:
  assumes fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
  shows "wf_NegUntil rempty \<alpha> \<beta> (\<lambda>_. tps_empty) (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I
           [InfInterval 0 0] (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty"
  unfolding wf_NegUntil_def wf_temporal_shape_def
  using fv obs_reflects_start wf_obs_seq_start
  by (simp add: wf_neg_gc_empty until_cover_def sats_cover_fut_def)

lemma wf_until_start:
  assumes fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
  shows "wf_until rempty \<alpha> \<beta> (\<lambda>_. tps_empty) (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I
           [InfInterval 0 0] (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty"
  unfolding wf_until_def wf_temporal_shape_def
  using fv obs_reflects_start wf_obs_seq_start
  by (simp add: wf_temporal_gc_empty until_cover_def sats_cover_fut_def)

section \<open>The fragment predicate\<close>

text \<open>Every clause is \<open>True\<close> or a conjunction of recursive calls, so the predicate holds of every
  formula (\<open>fragment_True\<close>).  It is kept because its exhaustive pattern match makes a new
  formula constructor raise a pattern-completeness warning here, where its coverage by
  \<open>wf_state_build\<close> must be decided.\<close>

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

lemma fragment_True: "fragment \<phi>"
  by (induct \<phi>) auto

section \<open>What is built satisfies the invariant\<close>

text \<open>The \<open>wf_tra\<close> hypothesis supplies the side conditions of the constructors: the term
  restrictions at the leaves, the free-variable agreement at Union, and the free-variable
  containments at AntiJoin and the binary temporal constructors.\<close>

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

(*  From a formula to a claim about satisfaction, combining

      step_correct (Correct.thy)   what a run of the network emits, in terms of verdicts
      Spec.thy                     what verdicts mean, in terms of the semantics
      wf_state_build (above)       that the built network satisfies the invariant
*)

section \<open>What a run emits\<close>

text \<open>The verdict half of \<open>steps_correct\<close>.  From \<^const>\<open>rempty\<close> the subtracted set is empty, so
  the emitted tuples are exactly the verdicts of the observed trace.\<close>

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

text \<open>Corollaries between an arbitrary pair of observations rather than from \<^const>\<open>rempty\<close>; the
  \<^const>\<open>rempty\<close> forms at the end of this file specialise them.\<close>

text \<open>(1) Output is append-only, for any operator.\<close>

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

text \<open>(2) Verdicts accumulate.  An operator state does not record what it has emitted, so the
  earlier output \<open>as\<close> is a hypothesis; from \<^const>\<open>rempty\<close> it is discharged by
  @{thm [source] oooverdicts_rempty}.\<close>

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

text \<open>(2') A verdict emitted by a batch is a verdict of every later observation, however the run
  continues.\<close>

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

text \<open>(3) Consecutive batches partition the new verdicts: nothing is emitted twice, and together
  they emit the composite delta.\<close>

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

text \<open>(5) The partition over a run cut into batches.  Disjointness is stated on positions rather
  than on the set of emitted sets, so two batches emitting the same non-empty set violate it.\<close>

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

text \<open>Soundness is unconditional: everything the monitor reports holds on every trace the
  observation embeds in.  Completeness holds at time-points in \<^const>\<open>compl_set\<close>, the record of
  what the monitor has been told.\<close>

text \<open>From any well-formed state completeness is a disjunction: the verdict owed at a completed
  time-point may have been emitted before the batch, and a state does not record that.  From
  \<^const>\<open>rempty\<close> the first disjunct vanishes.\<close>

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

text \<open>Correctness, soundness and completeness for \<^const>\<open>build\<close>: \<open>wf_state_build\<close> replaces
  the invariant hypothesis by \<open>wf_tra\<close>.\<close>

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


section \<open>Streaming consequences of \<open>monitor_correct_build\<close>\<close>

text \<open>Legality composes along concatenation.  As \<^const>\<open>extends_list\<close> is a relation, the trace a
  longer run reaches has to be threaded through rather than computed.\<close>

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

text \<open>(1) The output is append-only, a property of \<^const>\<open>steps\<close> alone; that verdicts persist is
  \<open>monitor_verdicts_stable\<close>.\<close>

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

text \<open>(2) A verdict emitted on a shorter run is emitted on every legal extension of it.\<close>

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

text \<open>(3) Two legal inputs that reach the same trace emit the same verdicts.  Being permutations
  of each other would not suffice, as a permutation of a legal sequence need not be legal.\<close>

corollary monitor_order_insensitive:
  assumes wf:   "wf_tra \<phi>"
      and leg:  "extends_list xs rempty \<pi>"
      and leg': "extends_list ys rempty \<pi>"
      and run:  "steps (build \<phi>) xs = (out, M)"
      and run': "steps (build \<phi>) ys = (out', M')"
  shows "{(v, i). oVal i v \<in> set out} = {(v, i). oVal i v \<in> set out'}"
  using monitor_correct_build[OF wf leg run] monitor_correct_build[OF wf leg' run'] by simp

end
