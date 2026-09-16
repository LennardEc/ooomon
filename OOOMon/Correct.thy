(*  The TOP of the range-token development: what a whole monitor owes.

    This is the statement the operator files should be read against, and writing it is what makes
    the per-operator obligations legible.  Three layers, in this order:

      comp_op    how a parent operator is wired to its children  (the wire)
      wf_state   which monitor states are legitimate for a formula  (the invariant)
      step_correct  one step of a well-formed monitor discharges step_ok  (the obligation)

    The middle layer is the one the per-operator files needed and did not have: each constructor
    of wf_state bundles the side conditions and the state invariant that operator's own
    correctness theorem consumes, so a caller supplies ONE hypothesis instead of a dozen.
*)

theory Correct
  imports Pred Equality FilterEq ExtendEq Exists
          Union Join AntiJoin PrevNext Since Until
          NegSince NegUntil
begin

section \<open>The wire: composing a parent operator with its children\<close>

text \<open>Exactly the prefix development's \<open>comp_op\<close> shape, on the range tokens: a parent input is offered to the
  children, each child's output batch is relayed into the parent operator tagged with that child's
  channel, and timestamps are passed to the parent directly since no child produces them.\<close>

fun ii :: "'a pinput \<Rightarrow> ('k, 'a) input list" where
  "ii (pTS i t) = [TS i t]"
| "ii _ = []"

primcorec comp_op :: "('k :: enum \<Rightarrow> 'a poperator) \<Rightarrow> ('k, 'a) operator \<Rightarrow> 'a poperator" where
  "comp_op ops op = Op (\<lambda>ev. let (vsi, opi) = steps op (ii ev);
     (vs, ops', op') = fold (\<lambda>k (vs, ops, op).
       let (vsk, opk) = step (ops k) ev;
           (vs', op') = steps op (map (oi k) vsk)
       in (vs @ vs', ops(k := opk), op')) Enum.enum (vsi, ops, opi)
     in (vs, comp_op ops' op'))"

section \<open>Which monitor states are legitimate for a formula\<close>

text \<open>One constructor per non-temporal formula shape.  Each says: the state is the wire applied to
  well-formed children and this operator, the operator's PARAMETERS agree with the formula (the
  attribute lists), and the operator's STATE satisfies that operator's invariant against the
  current trace.  Reading the constructors against the per-operator theorems shows the design
  requirement directly: a constructor carries exactly what that theorem assumes.\<close>

inductive wf_state ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data poperator \<Rightarrow> tra \<Rightarrow> bool" where
  rwf_Pred:
    "M = pred_op p ts \<Longrightarrow>
     (\<forall>t \<in> set ts. Formula.is_Var t \<or> Formula.is_Const t) \<Longrightarrow>
     wf_state \<pi> M (Pred p ts)"
| rwf_Equality:
    "M = equality_op t1 t2 n \<Longrightarrow> (\<forall>j. known \<pi> j = (j < n)) \<Longrightarrow> wf_tra (Equality t1 t2) \<Longrightarrow>
     wf_state \<pi> M (Equality t1 t2)"
| rwf_FilterEq:
    "M = comp_op (\<lambda>_ :: 1. M\<^sub>\<alpha>) (filtereq_op attrs neg t1 t2) \<Longrightarrow>
     wf_state \<pi> M\<^sub>\<alpha> \<alpha> \<Longrightarrow> attrs = fv_tra \<alpha> \<Longrightarrow>
     Formula.fv_trm t1 \<subseteq> FV_tra \<alpha> \<Longrightarrow> Formula.fv_trm t2 \<subseteq> FV_tra \<alpha> \<Longrightarrow>
     wf_state \<pi> M (FilterEq \<alpha> neg t1 t2)"
| rwf_ExtendEq:
    "M = comp_op (\<lambda>_ :: 1. M\<^sub>\<alpha>) (extendeq_op attrs out_attrs x t) \<Longrightarrow>
     wf_state \<pi> M\<^sub>\<alpha> \<alpha> \<Longrightarrow> attrs = fv_tra \<alpha> \<Longrightarrow>
     out_attrs = fv_tra (ExtendEq \<alpha> x t) \<Longrightarrow> Formula.fv_trm t \<subseteq> FV_tra \<alpha> \<Longrightarrow>
     wf_state \<pi> M (ExtendEq \<alpha> x t)"
| rwf_Exists:
    "M = comp_op (\<lambda>_ :: 1. M\<^sub>\<alpha>) (exists_op attrs dnc bufs) \<Longrightarrow>
     wf_state \<pi> M\<^sub>\<alpha> \<alpha> \<Longrightarrow>
     wf_exists \<pi> \<alpha> attrs dnc bufs \<Longrightarrow>
     wf_state \<pi> M (Exists \<alpha>)"
| rwf_Union:
    "M = comp_op (\<lambda>k. if k = (1 :: 2) then M\<^sub>\<alpha> else M\<^sub>\<beta>) (union_op dn attrs X) \<Longrightarrow>
     wf_state \<pi> M\<^sub>\<alpha> \<alpha> \<Longrightarrow> wf_state \<pi> M\<^sub>\<beta> \<beta> \<Longrightarrow>
     wf_union \<pi> \<alpha> \<beta> dn attrs X \<Longrightarrow>
     wf_state \<pi> M (tra.Union \<alpha> \<beta>)"
| rwf_Join:
    "M = comp_op (\<lambda>k. if k = (1 :: 2) then M\<^sub>\<alpha> else M\<^sub>\<beta>) (join_op dn attrs bufs) \<Longrightarrow>
     wf_state \<pi> M\<^sub>\<alpha> \<alpha> \<Longrightarrow> wf_state \<pi> M\<^sub>\<beta> \<beta> \<Longrightarrow>
     wf_join \<pi> \<alpha> \<beta> dn attrs bufs \<Longrightarrow>
     wf_state \<pi> M (Join \<alpha> \<beta>)"
| rwf_AntiJoin:
    "M = comp_op (\<lambda>k. if k = (1 :: 2) then M\<^sub>\<alpha> else M\<^sub>\<beta>) (antijoin_op dn proj bufs) \<Longrightarrow>
     wf_state \<pi> M\<^sub>\<alpha> \<alpha> \<Longrightarrow> wf_state \<pi> M\<^sub>\<beta> \<beta> \<Longrightarrow>
     wf_antijoin \<pi> \<alpha> \<beta> dn proj bufs \<Longrightarrow>
     wf_state \<pi> M (AntiJoin \<alpha> \<beta>)"
| rwf_Prev:
    "M = comp_op (\<lambda>_ :: 1. M\<^sub>\<beta>) (special_op True I dnc obs pend) \<Longrightarrow>
     wf_state \<pi> M\<^sub>\<beta> \<beta> \<Longrightarrow>
     wf_special \<pi> True I \<beta> dnc obs pend \<Longrightarrow>
     wf_state \<pi> M (Prev I \<beta>)"
| rwf_Next:
    "M = comp_op (\<lambda>_ :: 1. M\<^sub>\<beta>) (special_op False I dnc obs pend) \<Longrightarrow>
     wf_state \<pi> M\<^sub>\<beta> \<beta> \<Longrightarrow>
     wf_special \<pi> False I \<beta> dnc obs pend \<Longrightarrow>
     wf_state \<pi> M (Next I \<beta>)"
| rwf_Since:
    "M = comp_op (\<lambda>k. if k = (1 :: 2) then M\<^sub>\<alpha> else M\<^sub>\<beta>)
           (since_op dn proj I obs attrs back_index sats) \<Longrightarrow>
     wf_state \<pi> M\<^sub>\<alpha> \<alpha> \<Longrightarrow> wf_state \<pi> M\<^sub>\<beta> \<beta> \<Longrightarrow>
     wf_since \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats \<Longrightarrow>
     wf_state \<pi> M (Since \<alpha> I \<beta>)"
| rwf_Until:
    "M = comp_op (\<lambda>k. if k = (1 :: 2) then M\<^sub>\<alpha> else M\<^sub>\<beta>)
           (until_op dn proj I obs attrs back_index sats) \<Longrightarrow>
     wf_state \<pi> M\<^sub>\<alpha> \<alpha> \<Longrightarrow> wf_state \<pi> M\<^sub>\<beta> \<beta> \<Longrightarrow>
     wf_until \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats \<Longrightarrow>
     wf_state \<pi> M (Until \<alpha> I \<beta>)"
| rwf_NegSince:
    "M = comp_op (\<lambda>k. if k = (1 :: 2) then M\<^sub>\<alpha> else M\<^sub>\<beta>)
           (neg_since_op dn proj I obs attrs back_index sats) \<Longrightarrow>
     wf_state \<pi> M\<^sub>\<alpha> \<alpha> \<Longrightarrow> wf_state \<pi> M\<^sub>\<beta> \<beta> \<Longrightarrow>
     wf_NegSince \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats \<Longrightarrow>
     wf_state \<pi> M (NegSince \<alpha> I \<beta>)"
| rwf_NegUntil:
    "M = comp_op (\<lambda>k. if k = (1 :: 2) then M\<^sub>\<alpha> else M\<^sub>\<beta>)
           (neg_until_op dn proj I obs attrs back_index sats) \<Longrightarrow>
     wf_state \<pi> M\<^sub>\<alpha> \<alpha> \<Longrightarrow> wf_state \<pi> M\<^sub>\<beta> \<beta> \<Longrightarrow>
     wf_NegUntil \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats \<Longrightarrow>
     wf_state \<pi> M (NegUntil \<alpha> I \<beta>)"

text \<open>The two temporal constructors are the same relay shape as \<open>rwf_Exists\<close>, and the mode
  flag is the ONLY difference between them: \<^const>\<open>special_op\<close> and
  \<^const>\<open>wf_special\<close> are both parametric in it.  What is not the same is the wire, and that
  is the reason these two could not simply be added alongside the spatial eight: every spatial
  operator absorbs the broadcast timestamp with \<open>([], same)\<close>, while
  \<open>steps_ii_special\<close> below shows \<^const>\<open>special_op\<close> RELEASES pending verdicts on
  it.  So the parent's emission is \<open>o\<^sub>1 @ o'\<close> rather than \<open>o'\<close>, and the step
  argument has to dispatch on the event kind.\<close>

section \<open>Unfolding the wire: one parent step in terms of its children\<close>

text \<open>Every composite case of the step theorem needs this: the parent's output for one input is the
  parent operator run over the children's outputs.  For a UNARY parent there is one channel, so the
  shape is a single relay.  Note the \<^const>\<open>ii\<close> term does not vanish in general: a timestamp is
  offered to the parent operator directly, and only operators that emit nothing on
  \<^const>\<open>TS\<close> may drop it.  The prefix development's \<open>step_comp_op_1\<close> is stated per
  operator and silently relies on that; keeping it here makes the lemma usable for any parent.\<close>

lemma step_rcomp_op_1:
  "step (comp_op (\<lambda>_ :: 1. N) op) ev =
   (let (vsi, opi) = steps op (ii ev);
        (vsk, Nk)  = step N ev;
        (vs', op') = steps opi (map (oi 0) vsk)
    in (vsi @ vs', comp_op (\<lambda>_. Nk) op'))"
  by (cases ev) (simp_all add: fun_upd_1 enum_1 steps_Cons Let_def split_beta)

text \<open>For a BINARY parent the order matters and is not the obvious one: \<open>Enum.enum\<close> on the
  two-element index type is \<open>[2, 1]\<close>, so the fold offers the input to channel 2 first and the
  parent sees channel 2's batch before channel 1's.  Any operator whose two channels are not
  symmetric (AntiJoin above all) is affected by this, so it is stated explicitly rather than left
  implicit in a fold.\<close>

text \<open>The missing analogue of \<open>fun_upd_1\<close>: Base has one for the singleton index type but
  none for the two-element one, and the binary fold needs it.  After the fold has updated both
  channels the state function is a double update of the original, which is the plain two-branch
  function only by extensionality over the index type.\<close>

lemma fun_upd_2:
  "((\<lambda>k. if k = (1 :: 2) then a else b)(2 := b'))(1 := a')
   = (\<lambda>k. if k = (1 :: 2) then a' else b')"
proof (rule ext)
  fix k :: 2
  show "(((\<lambda>k. if k = (1 :: 2) then a else b)(2 := b'))(1 := a')) k
        = (if k = 1 then a' else b')"
    using exhaust_2'[of k] by auto
qed

lemma fun_upd_2_read:
  "((\<lambda>k. if k = (1 :: 2) then a else b)(2 := b')) 1 = a"
  by simp

lemma step_comp_op_2:
  "step (comp_op (\<lambda>k. if k = (1 :: 2) then N\<^sub>1 else N\<^sub>2) op) ev =
   (let (vsi, opi)   = steps op (ii ev);
        (vs\<^sub>2, N\<^sub>2')   = step N\<^sub>2 ev;
        (vs\<^sub>2', op\<^sub>2)  = steps opi (map (oi 2) vs\<^sub>2);
        (vs\<^sub>1, N\<^sub>1')   = step N\<^sub>1 ev;
        (vs\<^sub>1', op\<^sub>1)  = steps op\<^sub>2 (map (oi 1) vs\<^sub>1)
    in (vsi @ vs\<^sub>2' @ vs\<^sub>1',
        comp_op (\<lambda>k. if k = 1 then N\<^sub>1' else N\<^sub>2') op\<^sub>1))"
  by (cases ev) (simp_all add: enum_2' steps_Cons Let_def split_beta fun_upd_2 fun_upd_2_read)

section \<open>Wire transparency: a timestamp reaches the parent and is absorbed\<close>

text \<open>Every non-temporal operator emits nothing for a timestamp, so the parent's
  \<open>ii\<close> contribution is empty and its state is unchanged.  One lemma per operator, because
  each is a separate \<open>primcorec\<close>; all six are one \<open>cases\<close> each.\<close>

lemma steps_ii_filtereq: "steps (filtereq_op attrs neg t1 t2) (ii ev)
                         = ([], filtereq_op attrs neg t1 t2)"
  by (cases ev) (simp_all add: steps_Cons)

lemma steps_ii_extendeq: "steps (extendeq_op attrs out_attrs x t) (ii ev)
                         = ([], extendeq_op attrs out_attrs x t)"
  by (cases ev) (simp_all add: steps_Cons)

lemma steps_ii_exists: "steps (exists_op attrs dnc bufs) (ii ev)
                       = ([], exists_op attrs dnc bufs)"
  by (cases ev) (simp_all add: steps_Cons)

lemma steps_ii_union: "steps (union_op dn attrs X) (ii ev) = ([], union_op dn attrs X)"
  by (cases ev) (simp_all add: steps_Cons)

lemma steps_ii_join: "steps (join_op dn attrs bufs) (ii ev) = ([], join_op dn attrs bufs)"
  by (cases ev) (simp_all add: steps_Cons)

text \<open>\<^bold>\<open>The asymmetric relay.\<close>  Every spatial operator ignores the broadcast
  entirely -- \<open>ii ev\<close> is either empty or a timestamp it has no use for, so the step is
  \<open>([], same)\<close>.  \<^const>\<open>special_op\<close> is the exception and this is the whole
  reason Prev/Next need separate treatment at the wire: a timestamp is precisely the event it acts
  on, releasing pending verdicts whose interval test has just become decidable.\<close>

lemma steps_ii_special:
  "steps (special_op past I dnc obs pend) (ii ev)
   = (case ev of
        pTS i t \<Rightarrow>
          (map (\<lambda>(v, tp). oVal (tgt past tp) v)
             (filter (\<lambda>(v, tp). qualifies past I (insert_into_obsseq i t obs) tp) pend),
           special_op past I dnc (insert_into_obsseq i t obs)
             (filter (\<lambda>x. \<not> qualifies past I (insert_into_obsseq i t obs) (snd x)) pend))
      | _ \<Rightarrow> ([], special_op past I dnc obs pend))"
  by (cases ev) (simp_all add: steps_Cons special_op_TS o_def case_prod_beta)

lemma steps_ii_antijoin: "steps (antijoin_op dn proj bufs) (ii ev)
                         = ([], antijoin_op dn proj bufs)"
  by (cases ev) (simp_all add: steps_Cons)

text \<open>\<^bold>\<open>And the second asymmetric relay.\<close>  \<^const>\<open>since_op\<close> is in the same
  position as \<^const>\<open>special_op\<close> and for the same reason, so it is stated the same way
  rather than alongside the spatial five: a timestamp is exactly the event it acts on
  (\<open>insert_time\<close>), releasing the window tests that have just become decidable.  The
  parent's emission is therefore \<open>o\<^sub>1 @ o'\<close> and not \<open>o'\<close>, and the state it
  carries forward is the one with the NEW observation sequence.  Since the window clause of
  \<^const>\<open>compl_set\<close> went from empty to the honest quantified set, that first block is
  itself \<open>oooverdicts @ claim\<close>: the same timestamp that releases a verdict can also retire
  the last live candidate at a time-point and so COMPLETE it.\<close>

lemma steps_ii_since:
  "steps (since_op dn proj I obs attrs back_index sats) (ii ev)
   = (case ev of
        pTS i t \<Rightarrow>
          (let obs' = insert_into_obsseq i t obs;
               (sats', out) = insert_time Temporal.Past i obs' I back_index sats
           in (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
                   (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) out
                 @ range_claim (newly_since dn obs dn obs' I),
               since_op dn proj I obs' attrs back_index sats'))
      | _ \<Rightarrow> ([], since_op dn proj I obs attrs back_index sats))"
  by (cases ev) (simp_all add: steps_Cons since_op_TS Let_def case_prod_beta)

text \<open>\<^const>\<open>until_op\<close> is in exactly the same position, and the mode argument is the only
  difference: a timestamp is what makes a Future window test decidable just as it does a Past one,
  so the broadcast is not absorbed here either.  The claim tail is there for the same reason as in
  the Past relay: a timestamp narrows the admissible boxes and so can RETIRE the last live candidate
  at a time-point, completing it.  What differs is only which candidates it retires, a suffix
  \<open>j \<ge> i\<close> rather than a prefix.\<close>

lemma steps_ii_until:
  "steps (until_op dn proj I obs attrs back_index sats) (ii ev)
   = (case ev of
        pTS i t \<Rightarrow>
          (let obs' = insert_into_obsseq i t obs;
               (sats', out) = insert_time Temporal.Future i obs' I back_index sats
           in (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
                   (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) out
                 @ range_claim (newly_until dn obs dn obs' I),
               until_op dn proj I obs' attrs back_index sats'))
      | _ \<Rightarrow> ([], until_op dn proj I obs attrs back_index sats))"
  by (cases ev) (simp_all add: steps_Cons until_op_TS Let_def case_prod_beta)

text \<open>\<^const>\<open>neg_since_op\<close> sits in the same position, and for a sharper reason than
  either positive operator: a timestamp is what settles a window test, and a NEGATED window test is
  settled by the same timestamp.  The broadcast is therefore not absorbed here either.  Note the
  call is \<open>rneg_compute_results\<close> at the ALPHA channel's completed set: the operator reads
  its carrier even on a broadcast, which no positive operator does.  The claim tail is there for
  the reason it is there on the positive relay, and the ORDER is what is new: the verdict block
  must precede the claim, because on this operator the very timestamp that retires a candidate can
  both release a negated verdict at \<open>i\<close> and COMPLETE \<open>i\<close>, and
  \<^const>\<open>valid_outputs\<close> reads the verdict against the pre-claim completed set.\<close>

lemma steps_ii_negsince:
  "steps (neg_since_op dn proj I obs attrs back_index sats) (ii ev)
   = (case ev of
        pTS i t \<Rightarrow>
          (let obs' = insert_into_obsseq i t obs;
               (sats', out) = rneg_compute_results obs' I (dn 1) back_index sats
           in (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
                   (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) out
                 @ range_claim (newly_since dn obs dn obs' I),
               neg_since_op dn proj I obs' attrs back_index sats'))
      | _ \<Rightarrow> ([], neg_since_op dn proj I obs attrs back_index sats))"
  by (cases ev) (simp_all add: steps_Cons neg_since_op_TS Let_def case_prod_beta)

text \<open>And \<^const>\<open>neg_until_op\<close>, which is the same relay with one extra dependency: the
  recomputation runs at the operator's OWN frontier
  \<open>wm_until_op I obs (min (hull_of (dn 1)) (hull_of (dn 2))) - 1\<close>, so the broadcast reads
  both completed sets as well as the observation sequence.  That is why the frontier's stability
  across a timestamp insert has to be proved rather than observed.  The claim tail and its position
  after the verdict block are as on the Past relay, and for the same reason; only the direction of
  the retired candidates differs, a suffix \<open>j \<ge> i\<close> rather than a prefix.\<close>

lemma steps_ii_neguntil:
  "steps (neg_until_op dn proj I obs attrs back_index sats) (ii ev)
   = (case ev of
        pTS i t \<Rightarrow>
          (let obs' = insert_into_obsseq i t obs;
               (sats', out) = rneg_compute_results_fut
                 (wm_until_op I obs (min (hull_of (dn 1)) (hull_of (dn 2))) - 1)
                 obs' I (dn 1) back_index sats
           in (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
                   (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) out
                 @ range_claim (newly_until dn obs dn obs' I),
               neg_until_op dn proj I obs' attrs back_index sats'))
      | _ \<Rightarrow> ([], neg_until_op dn proj I obs attrs back_index sats))"
  by (cases ev) (simp_all add: steps_Cons neg_until_op_TS Let_def case_prod_beta)

section \<open>What the broadcast segment contributes to the batch\<close>

text \<open>\<^const>\<open>Since\<close> is the first BINARY operator whose \<^const>\<open>ii\<close> segment does
  not vanish, so the four facts a binary case used to get for free from
  \<open>steps_ii_<op>\<close> have to be stated separately: the broadcast carries no verdict and no
  claim, it is legal on any completed sets, and it moves none of them.  All four are one
  \<open>cases\<close>, and together they let the composite batch \<open>ii ev @ relay\<close> be read
  exactly like the pure relay the spatial operators see.\<close>

lemma ii_no_Val: "Val k i v \<notin> set (ii ev)"
  by (cases ev) auto

lemma ii_no_Cmp: "Cmp k lo hi \<notin> set (ii ev)"
  by (cases ev) auto

lemma valid_inputs_ii: "valid_inputs dn attrs (ii ev)"
  by (cases ev) simp_all

lemma final_dn_ii: "final_dn dn (ii ev) = dn"
  by (cases ev) simp_all

text \<open>The relayed segment, dually: \<^const>\<open>oi\<close> writes a verdict or a claim and never a
  timestamp, and a claim it writes covers exactly what the child announced.  The second is the
  \<^const>\<open>Cmp\<close> counterpart of \<open>Val_in_map_roi\<close>, which the range track had only in
  the verdict direction.\<close>

text \<open>Stated on the SINGLE relayed token rather than on the batch: \<open>auto\<close> pushes a
  bounded quantifier through \<open>set (map f xs)\<close> before any batch-shaped rule can fire, so a
  rule phrased on the batch never matches the goal it is meant to close.\<close>

lemma not_is_TS_oi: "\<not> is_TS (oi k y)"
  by (cases y) auto

lemma Cmp_in_map_roi_announced:
  assumes "Cmp k lo hi \<in> set (map (oi k') os)"
  shows "{lo ..< hi} \<subseteq> announced os"
proof -
  from assms obtain y where y: "y \<in> set os" and r: "oi k' y = Cmp k lo hi" by auto
  obtain lo' hi' where yc: "y = oCmp lo' hi'" using r by (cases y) auto
  have "oCmp lo hi \<in> set os" using y r unfolding yc by auto
  thus ?thesis by (rule announced_oCmp_sub)
qed

text \<open>The leaves are stateless: whatever the input, the operator that comes back is the same one.
  This is what makes their preservation obligation trivial.\<close>

lemma pred_op_state: "snd (step (pred_op p ts) ev) = pred_op p ts"
  by (cases ev) simp_all

lemma equality_op_state:
  "snd (step (equality_op t1 t2 n) ev) =
   equality_op t1 t2 (case ev of pCmp lo hi \<Rightarrow> n | pVal q i v \<Rightarrow> max n (Suc i)
                                | pTS i t \<Rightarrow> max n (Suc i))"
  by (cases ev) simp_all

(*  The step theorem of the range development, and the batch theorem derived from it.

    ONE induction over wf_state covers all eight non-temporal constructors; steps_correct
    follows from it by step_ok_trans rather than by a second induction.

    Everything it depends on is proven:
      the wire            comp_op, step_rcomp_op_1, step_comp_op_2   (Correct)
      the invariant       wf_state, 8 constructors                      (Correct)
      the obligation      step_ok, step_ok_trans, step_ok_Nil         (Spec.thy)
      monotonicity        oooverdicts_mono(_list), compl_set_mono(_list)  (Spec.thy)
      per operator        <op>_op_step_ok / _state_steps                (per-operator theories)
*)

section \<open>The step theorem, by induction over wf_state\<close>

section \<open>The step theorem: ONE statement, by induction over wf_state\<close>

text \<open>The obligation of the whole development, in the shape the prefix track uses
  (\<open>Correct.step_correct\<close>): a well-formed monitor takes one legal input to a monitor that is
  still well-formed, and its output discharges \<^const>\<open>step_ok\<close>.  The first conjunct is what
  makes the second usable over a run, and it is also the PRESERVATION statement for every
  operator's invariant, so there is no separate maintenance lemma to write.

  Per constructor the remaining work is exactly this:

    \<^item> \<open>rwf_Pred\<close>, \<open>rwf_Equality\<close>  the per-operator theorem is already the
        conclusion; preservation is trivial because the leaves hold no state.
    \<^item> \<open>rwf_FilterEq\<close>, \<open>rwf_ExtendEq\<close>  relay the child's batch through
        \<open>step_rcomp_op_1\<close>, then apply the operator's own \<open>_step_ok\<close>; preservation is
        again trivial (no state).
    \<^item> \<open>rwf_Exists\<close>  as above, plus re-establishing \<open>wf_exists\<close>: the buffer
        gains exactly the emitted tuples and the completed set gains the announced range.
    \<^item> \<open>rwf_Union\<close>, \<open>rwf_Join\<close>, \<open>rwf_AntiJoin\<close>  use
        \<open>step_comp_op_2\<close> (channel 2 FIRST), discharge the merged-stream side conditions
        (\<open>merge1\<close>/\<open>merge2\<close>/\<open>fin1\<close>/\<open>fin2\<close>) from the two children's
        conclusions, and re-establish \<open>wf_union\<close> / \<open>wf_join\<close> /
        \<open>wf_antijoin\<close>.

  Stated here and left open deliberately: it is the single obligation the operator layer was built
  to discharge, and every hypothesis it needs is now in place.\<close>


text \<open>The case skeleton, with the fact to cite in each.  Every lemma named here is PROVEN and in
  the session; only the four invariant-preservation arguments are new work.

  \<^item> \<open>rwf_Pred\<close>      \<open>pred_op_state\<close> gives \<open>M' = M\<close>, so preservation is
      \<open>rwf_Pred\<close> again with the same \<open>vars\<close>; the obligation is
      \<open>pred_op_step_ok\<close>.
  \<^item> \<open>rwf_Equality\<close>  \<open>equality_op_state\<close> and \<open>equality_op_step_ok\<close>,
      likewise.
  \<^item> \<open>rwf_FilterEq\<close>  \<open>step_rcomp_op_1\<close> unfolds the wire;
      \<open>steps_ii_filtereq\<close> kills the timestamp contribution, leaving the child relay;
      \<open>filtereq_op_step_ok\<close> is the obligation with the IH supplying its \<open>child\<close>
      premise; preservation is \<open>rwf_FilterEq\<close> with the IH's \<open>wf_state \<pi>' M\<^sub>\<alpha>' \<alpha>\<close>
      and the same three side conditions, none of which mention the trace.
  \<^item> \<open>rwf_ExtendEq\<close>  identical, with \<open>steps_ii_extendeq\<close> and
      \<open>extendeq_op_step_ok\<close>.
  \<^item> \<open>rwf_Exists\<close>    as above with \<open>steps_ii_exists\<close> and
      \<open>exists_op_step_ok\<close>, PLUS re-establishing \<open>wf_exists\<close>: the completed set
      grows by the child's announced range (\<open>set_of_final_dn_map_oi_same\<close> at arity one)
      and the buffer grows by exactly the emitted tuples (\<open>exists_op_emitted_step\<close>).
  \<^item> \<open>rwf_Union\<close>, \<open>rwf_Join\<close>, \<open>rwf_AntiJoin\<close>
      \<open>step_comp_op_2\<close> unfolds the wire, CHANNEL 2 FIRST, so the parent's input list is
      \<open>ii ev @ map (oi 2) out\<^sub>\<beta> @ map (oi 1) out\<^sub>\<alpha>\<close>; \<open>steps_ii_*\<close> drops the
      first part and \<open>steps_append\<close> merges the rest into one batch.  Then:
        \<open>legal\<close>              \<open>valid_inputs_map_oi\<close> + \<open>valid_inputs_append\<close>
        \<open>merge1\<close>/\<open>merge2\<close>  the two children's verdict conjuncts, since \<open>oi k\<close>
                                  tags exactly channel \<open>k\<close>
        \<open>fin1\<close>/\<open>fin2\<close>      \<open>set_of_final_dn_map_oi_same\<close>/\<open>_other\<close> plus
                                  \<open>final_dn_append\<close> and the children's completion conjuncts
      and the operator's \<open>_step_ok\<close> closes the obligation.  Preservation re-establishes
      \<open>wf_union\<close> / \<open>wf_join\<close> / \<open>wf_antijoin\<close> from the same facts.\<close>

theorem step_correct:
  "wf_state \<pi> M \<phi> \<Longrightarrow> extends ev \<pi> \<pi>' \<Longrightarrow> step M ev = (out, M') \<Longrightarrow>
   wf_state \<pi>' M' \<phi> \<and> step_ok \<pi> \<pi>' out \<phi>"
proof (induct \<pi> M \<phi> arbitrary: ev \<pi>' out M' rule: wf_state.induct)
  case (rwf_Pred M p ts \<pi>)
  text \<open>The leaf holds no state, so the operator that comes back is the one that went in and
    preservation is the same constructor with the same side condition.\<close>
  have Meq: "M = pred_op p ts" by (rule rwf_Pred.hyps(1))
  have vars: "\<forall>t \<in> set ts. Formula.is_Var t \<or> Formula.is_Const t" by (rule rwf_Pred.hyps(2))
  have M'eq: "M' = pred_op p ts"
    using rwf_Pred.prems(2) unfolding Meq using pred_op_state[of p ts ev] by (metis snd_conv)
  have outeq: "out = fst (step (pred_op p ts) ev)"
    using rwf_Pred.prems(2) unfolding Meq by (metis fst_conv)
  show ?case
  proof (intro conjI)
    show "wf_state \<pi>' M' (Pred p ts)"
      by (rule wf_state.rwf_Pred[OF M'eq vars])
    show "step_ok \<pi> \<pi>' out (Pred p ts)"
      unfolding outeq by (rule pred_op_step_ok[OF rwf_Pred.prems(1) vars])
  qed
next
  case (rwf_Equality M t1 t2 n \<pi>)
  have Meq: "M = equality_op t1 t2 n" by (rule rwf_Equality.hyps(1))
  have inv: "\<forall>j. known \<pi> j = (j < n)" by (rule rwf_Equality.hyps(2))
  have wf: "wf_tra (Equality t1 t2)" by (rule rwf_Equality.hyps(3))
  define n' where "n' = (case ev of pCmp lo hi \<Rightarrow> n | pVal q i v \<Rightarrow> max n (Suc i)
                                   | pTS i t \<Rightarrow> max n (Suc i))"
  have M'0: "M' = snd (step (equality_op t1 t2 n) ev)"
    using rwf_Equality.prems(2) unfolding Meq by (metis snd_conv)
  have M'eq: "M' = equality_op t1 t2 n'"
    unfolding M'0 n'_def by (cases ev) simp_all
  have outeq: "out = fst (step (equality_op t1 t2 n) ev)"
    using rwf_Equality.prems(2) unfolding Meq by (metis fst_conv)
  have inv': "\<forall>j. known \<pi>' j = (j < n')"
  proof (cases ev)
    case (pVal q i v)
    show ?thesis unfolding n'_def pVal
      by (simp add: known_pVal[OF rwf_Equality.prems(1)[unfolded pVal]] inv
                    less_max_iff_disj less_Suc_eq_le)
  next
    case (pTS i t)
    show ?thesis unfolding n'_def pTS
      by (simp add: known_pTS[OF rwf_Equality.prems(1)[unfolded pTS]] inv
                    less_max_iff_disj less_Suc_eq_le)
  next
    case (pCmp lo hi)
    show ?thesis unfolding n'_def pCmp
      by (simp add: known_pCmp[OF rwf_Equality.prems(1)[unfolded pCmp]] inv)
  qed
  show ?case
  proof (intro conjI)
    show "wf_state \<pi>' M' (Equality t1 t2)"
      by (rule wf_state.rwf_Equality[OF M'eq inv' wf])
    show "step_ok \<pi> \<pi>' out (Equality t1 t2)"
      unfolding outeq by (rule equality_op_step_ok[OF rwf_Equality.prems(1) wf inv])
  qed
next
  case (rwf_FilterEq M M\<^sub>\<alpha> attrs neg t1 t2 \<pi> \<alpha>)
  text \<open>A relay.  The wire unfolding splits the parent's output into the timestamp contribution,
    which \<open>steps_ii_filtereq\<close> shows is empty, and the child relay, which the operator's own
    batch theorem handles.  Preservation is the same constructor: the operator is stateless and the
    three side conditions do not mention the trace.\<close>
  have Meq: "M = comp_op (\<lambda>_ :: 1. M\<^sub>\<alpha>) (filtereq_op attrs neg t1 t2)" by (rule rwf_FilterEq.hyps(1))
  have attrs: "attrs = fv_tra \<alpha>" by (rule rwf_FilterEq.hyps(4))
  have fvt1: "Formula.fv_trm t1 \<subseteq> FV_tra \<alpha>" by (rule rwf_FilterEq.hyps(5))
  have fvt2: "Formula.fv_trm t2 \<subseteq> FV_tra \<alpha>" by (rule rwf_FilterEq.hyps(6))
  obtain outs M\<^sub>\<alpha>' where cs: "step M\<^sub>\<alpha> ev = (outs, M\<^sub>\<alpha>')" by fastforce
  obtain o' op' where os: "steps (filtereq_op attrs neg t1 t2) (map (oi 0) outs) = (o', op')"
    by fastforce
  have unf: "step M ev = (o', comp_op (\<lambda>_. M\<^sub>\<alpha>') op')"
    unfolding Meq using step_rcomp_op_1[of M\<^sub>\<alpha> "filtereq_op attrs neg t1 t2" ev]
      steps_ii_filtereq[of attrs neg t1 t2 ev] cs os by (simp add: split_beta)
  have outeq: "out = o'" and M'eq: "M' = comp_op (\<lambda>_. M\<^sub>\<alpha>') op'"
    using rwf_FilterEq.prems(2) unf by simp_all
  from rwf_FilterEq.hyps(3)[OF rwf_FilterEq.prems(1) cs]
  have wf\<alpha>: "wf_state \<pi>' M\<^sub>\<alpha>' \<alpha>" and ok\<alpha>: "step_ok \<pi> \<pi>' outs \<alpha>" by simp_all
  text \<open>The batch theorem is universally quantified over the completed set it is read against, so
    the instance must be supplied explicitly: \<open>simp\<close> will not pick \<open>D\<close> for us.\<close>
  have cl: "valid_outputs (compl_set \<pi> \<alpha>) (length attrs) outs"
    using ok\<alpha> attrs unfolding step_ok_def by simp
  have opeq: "op' = filtereq_op attrs neg t1 t2"
    using filtereq_op_steps[OF cl os] by blast
  show ?case
  proof (intro conjI)
    show "wf_state \<pi>' M' (FilterEq \<alpha> neg t1 t2)"
      unfolding M'eq opeq by (rule wf_state.rwf_FilterEq[OF refl wf\<alpha> attrs fvt1 fvt2])
    show "step_ok \<pi> \<pi>' out (FilterEq \<alpha> neg t1 t2)"
      unfolding outeq by (rule filtereq_op_step_ok[OF ok\<alpha> attrs fvt1 fvt2 os])
  qed
next
  case (rwf_ExtendEq M M\<^sub>\<alpha> attrs out_attrs x t \<pi> \<alpha>)
  have Meq: "M = comp_op (\<lambda>_ :: 1. M\<^sub>\<alpha>) (extendeq_op attrs out_attrs x t)"
    by (rule rwf_ExtendEq.hyps(1))
  have attrs: "attrs = fv_tra \<alpha>" by (rule rwf_ExtendEq.hyps(4))
  have outa: "out_attrs = fv_tra (ExtendEq \<alpha> x t)" by (rule rwf_ExtendEq.hyps(5))
  have fvt: "Formula.fv_trm t \<subseteq> FV_tra \<alpha>" by (rule rwf_ExtendEq.hyps(6))
  obtain outs M\<^sub>\<alpha>' where cs: "step M\<^sub>\<alpha> ev = (outs, M\<^sub>\<alpha>')" by fastforce
  obtain o' op' where os: "steps (extendeq_op attrs out_attrs x t) (map (oi 0) outs) = (o', op')"
    by fastforce
  have unf: "step M ev = (o', comp_op (\<lambda>_. M\<^sub>\<alpha>') op')"
    unfolding Meq using step_rcomp_op_1[of M\<^sub>\<alpha> "extendeq_op attrs out_attrs x t" ev]
      steps_ii_extendeq[of attrs out_attrs x t ev] cs os by (simp add: split_beta)
  have outeq: "out = o'" and M'eq: "M' = comp_op (\<lambda>_. M\<^sub>\<alpha>') op'"
    using rwf_ExtendEq.prems(2) unf by simp_all
  from rwf_ExtendEq.hyps(3)[OF rwf_ExtendEq.prems(1) cs]
  have wf\<alpha>: "wf_state \<pi>' M\<^sub>\<alpha>' \<alpha>" and ok\<alpha>: "step_ok \<pi> \<pi>' outs \<alpha>" by simp_all
  have cl: "valid_outputs (compl_set \<pi> \<alpha>) (length attrs) outs"
    using ok\<alpha> attrs unfolding step_ok_def by simp
  have opeq: "op' = extendeq_op attrs out_attrs x t"
    using extendeq_op_steps[OF cl os] by blast
  show ?case
  proof (intro conjI)
    show "wf_state \<pi>' M' (ExtendEq \<alpha> x t)"
      unfolding M'eq opeq by (rule wf_state.rwf_ExtendEq[OF refl wf\<alpha> attrs outa fvt])
    show "step_ok \<pi> \<pi>' out (ExtendEq \<alpha> x t)"
      unfolding outeq by (rule extendeq_op_step_ok[OF ok\<alpha> attrs outa fvt os])
  qed
next
  case (rwf_Exists M M\<^sub>\<alpha> attrs dnc bufs \<pi> \<alpha>)
  text \<open>The relay shape again, but now preservation has content: \<open>exists_op_state_steps\<close>
    says the completed set gains exactly the child's announced range and the buffer gains exactly the
    batch's projections, cut at the new hull.  Read against \<open>oooverdicts_Exists\<close> and the child's
    completion conjunct, that IS \<open>wf_exists\<close> at the new trace.\<close>
  have Meq: "M = comp_op (\<lambda>_ :: 1. M\<^sub>\<alpha>) (exists_op attrs dnc bufs)" by (rule rwf_Exists.hyps(1))
  have wf: "wf_exists \<pi> \<alpha> attrs dnc bufs" by (rule rwf_Exists.hyps(4))
  from wf have attrs: "attrs = fv_tra \<alpha>" and cpl: "set_of dnc = compl_set \<pi> \<alpha>"
    and hist: "emitted bufs = {(w, j) \<in> oooverdicts \<pi> (Exists \<alpha>). hull_of dnc \<le> j}"
    unfolding wf_exists_def by auto
  obtain outs M\<^sub>\<alpha>' where cs: "step M\<^sub>\<alpha> ev = (outs, M\<^sub>\<alpha>')" by fastforce
  obtain o' op' where os: "steps (exists_op attrs dnc bufs) (map (oi 0) outs) = (o', op')"
    by fastforce
  have unf: "step M ev = (o', comp_op (\<lambda>_. M\<^sub>\<alpha>') op')"
    unfolding Meq using step_rcomp_op_1[of M\<^sub>\<alpha> "exists_op attrs dnc bufs" ev]
      steps_ii_exists[of attrs dnc bufs ev] cs os by (simp add: split_beta)
  have outeq: "out = o'" and M'eq: "M' = comp_op (\<lambda>_. M\<^sub>\<alpha>') op'"
    using rwf_Exists.prems(2) unf by simp_all
  from rwf_Exists.hyps(3)[OF rwf_Exists.prems(1) cs]
  have wf\<alpha>: "wf_state \<pi>' M\<^sub>\<alpha>' \<alpha>" and ok\<alpha>: "step_ok \<pi> \<pi>' outs \<alpha>" by simp_all
  have mono: "oooverdicts \<pi> \<alpha> \<subseteq> oooverdicts \<pi>' \<alpha>" by (rule oooverdicts_mono[OF rwf_Exists.prems(1)])
  from ok\<alpha> have cv: "{(v, i). oVal i v \<in> set outs} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>"
    and cc: "announced outs = compl_set \<pi>' \<alpha> - compl_set \<pi> \<alpha>"
    and cl: "valid_outputs (compl_set \<pi> \<alpha>) (length (fv_tra \<alpha>)) outs"
    unfolding step_ok_def by auto
  have cl': "valid_outputs (set_of dnc) (length (fv_tra \<alpha>)) outs" using cl cpl by simp
  have cut0: "emitted bufs \<subseteq> {(w, j). hull_of dnc \<le> j}" using hist by auto
  from exists_op_state_steps[OF cl' refl cut0 os]
  obtain dnc' bufs' where opeq: "op' = exists_op attrs dnc' bufs'"
    and dnew: "set_of dnc' = set_of dnc \<union> announced outs"
    and bnew: "emitted bufs'
             = {(w, j) \<in> emitted bufs \<union> EXISTS attrs {(v, i). oVal i v \<in> set outs}.
                  hull_of dnc' \<le> j}" by blast
  text \<open>The completed set only grows, so the OLD hull is below the new one: needed to move a
    below-the-new-hull membership back to the old history's cut.\<close>
  have hmono: "hull_of dnc \<le> hull_of dnc'" using dnew by (intro hull_of_mono) blast
  text \<open>The new completed set is the child's new one, since \<^const>\<open>compl_set\<close> at Exists IS the
    child's and the announced set is its delta.\<close>
  have dnc'set: "set_of dnc' = compl_set \<pi>' \<alpha>"
    unfolding dnew cpl cc using compl_set_mono[OF rwf_Exists.prems(1), of \<alpha>] by blast
  text \<open>And the new history is the new verdict set cut at the new hull: the old history is the old
    verdict set (cut), and the batch contributes the projection of the child's delta, so together
    they are the projection of the child's new verdict set.\<close>
  have specnew: "emitted bufs' = {(w, j) \<in> oooverdicts \<pi>' (Exists \<alpha>). hull_of dnc' \<le> j}"
  proof -
    have "emitted bufs \<union> EXISTS attrs {(v, i). oVal i v \<in> set outs}
        \<subseteq> oooverdicts \<pi>' (Exists \<alpha>)"
    proof -
      have "emitted bufs \<subseteq> oooverdicts \<pi> (Exists \<alpha>)" using hist by auto
      moreover have "oooverdicts \<pi> (Exists \<alpha>) \<subseteq> oooverdicts \<pi>' (Exists \<alpha>)"
        by (rule oooverdicts_mono[OF rwf_Exists.prems(1)])
      moreover have "EXISTS attrs {(v, i). oVal i v \<in> set outs} \<subseteq> oooverdicts \<pi>' (Exists \<alpha>)"
        unfolding cv attrs oooverdicts_Exists by (auto simp: EXISTS_def map_prod_def)
      ultimately show ?thesis by blast
    qed
    moreover have "{(w, j) \<in> oooverdicts \<pi>' (Exists \<alpha>). hull_of dnc' \<le> j}
                 \<subseteq> emitted bufs \<union> EXISTS attrs {(v, i). oVal i v \<in> set outs}"
    proof (intro subsetI)
      fix p assume p: "p \<in> {(w, j) \<in> oooverdicts \<pi>' (Exists \<alpha>). hull_of dnc' \<le> j}"
      obtain u j where pj: "p = (u, j)" by (cases p)
      from p pj have inN: "(u, j) \<in> oooverdicts \<pi>' (Exists \<alpha>)" and jh: "hull_of dnc' \<le> j" by auto
      from inN obtain v where vmem: "(v, j) \<in> oooverdicts \<pi>' \<alpha>"
        and ueq: "u = perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) v"
        unfolding attrs oooverdicts_Exists EXISTS_def by (auto simp: map_prod_def)
      show "p \<in> emitted bufs \<union> EXISTS attrs {(v, i). oVal i v \<in> set outs}"
      proof (cases "(v, j) \<in> oooverdicts \<pi> \<alpha>")
        case True
        hence "(u, j) \<in> oooverdicts \<pi> (Exists \<alpha>)"
          unfolding ueq attrs oooverdicts_Exists EXISTS_def by (auto simp: map_prod_def)
        thus ?thesis unfolding pj hist using jh hmono by auto
      next
        case False
        hence "(v, j) \<in> {(v, i). oVal i v \<in> set outs}" unfolding cv using vmem by simp
        thus ?thesis unfolding pj ueq by (auto simp: EXISTS_def map_prod_def)
      qed
    qed
    ultimately show ?thesis unfolding bnew by blast
  qed
  show ?case
  proof (intro conjI)
    show "wf_state \<pi>' M' (Exists \<alpha>)"
      unfolding M'eq opeq
      by (rule wf_state.rwf_Exists[OF refl wf\<alpha>])
         (simp add: wf_exists_def attrs dnc'set specnew)
    show "step_ok \<pi> \<pi>' out (Exists \<alpha>)"
      unfolding outeq by (rule exists_op_step_ok[OF ok\<alpha> wf mono os])
  qed
next
  case (rwf_Union M M\<^sub>\<alpha> M\<^sub>\<beta> dn attrs X \<pi> \<alpha> \<beta>)
  text \<open>The binary shape.  \<open>step_comp_op_2\<close> unfolds the wire CHANNEL 2 FIRST, so the parent's
    input list is \<open>map (oi 2) outs\<^sub>\<beta> @ map (oi 1) outs\<^sub>\<alpha>\<close> once
    \<open>steps_ii_union\<close> has dropped the timestamp part, and \<open>steps_append\<close> merges the two
    relays into one batch.  Every side condition of the operator's theorem is then discharged from
    the two children's conclusions by the bridge lemmas.\<close>
  have Meq: "M = comp_op (\<lambda>k. if k = (1 :: 2) then M\<^sub>\<alpha> else M\<^sub>\<beta>) (union_op dn attrs X)"
    by (rule rwf_Union.hyps(1))
  have wf: "wf_union \<pi> \<alpha> \<beta> dn attrs X" by (rule rwf_Union.hyps(6))
  from wf have d1: "set_of (dn 1) = compl_set \<pi> \<alpha>" and d2: "set_of (dn 2) = compl_set \<pi> \<beta>"
    and a1: "attrs 1 = fv_tra \<alpha>" and a2: "attrs 2 = fv_tra \<beta>"
    and fvab: "FV_tra \<alpha> = FV_tra \<beta>"
    and hist: "emitted X = {(w, j) \<in> oooverdicts \<pi> (tra.Union \<alpha> \<beta>).
                              min (hull_of (dn 1)) (hull_of (dn 2)) \<le> j}"
    unfolding wf_union_def by auto
  obtain outs\<^sub>\<alpha> M\<^sub>\<alpha>' where cs1: "step M\<^sub>\<alpha> ev = (outs\<^sub>\<alpha>, M\<^sub>\<alpha>')" by fastforce
  obtain outs\<^sub>\<beta> M\<^sub>\<beta>' where cs2: "step M\<^sub>\<beta> ev = (outs\<^sub>\<beta>, M\<^sub>\<beta>')" by fastforce
  define ins where "ins = map (oi (2::2)) outs\<^sub>\<beta> @ map (oi (1::2)) outs\<^sub>\<alpha>"
  obtain o' op' where os: "steps (union_op dn attrs X) ins = (o', op')" by fastforce
  have unf: "step M ev = (o', comp_op (\<lambda>k. if k = 1 then M\<^sub>\<alpha>' else M\<^sub>\<beta>') op')"
    unfolding Meq ins_def
    using step_comp_op_2[of M\<^sub>\<alpha> M\<^sub>\<beta> "union_op dn attrs X" ev]
      steps_ii_union[of dn attrs X ev] cs1 cs2 os[unfolded ins_def]
    by (simp add: split_beta steps_append)
  have outeq: "out = o'" and M'eq: "M' = comp_op (\<lambda>k. if k = 1 then M\<^sub>\<alpha>' else M\<^sub>\<beta>') op'"
    using rwf_Union.prems(2) unf by simp_all
  from rwf_Union.hyps(3)[OF rwf_Union.prems(1) cs1]
  have wf\<alpha>: "wf_state \<pi>' M\<^sub>\<alpha>' \<alpha>" and ok\<alpha>: "step_ok \<pi> \<pi>' outs\<^sub>\<alpha> \<alpha>" by simp_all
  from rwf_Union.hyps(5)[OF rwf_Union.prems(1) cs2]
  have wf\<beta>: "wf_state \<pi>' M\<^sub>\<beta>' \<beta>" and ok\<beta>: "step_ok \<pi> \<pi>' outs\<^sub>\<beta> \<beta>" by simp_all
  from ok\<alpha> have cv1: "{(v, i). oVal i v \<in> set outs\<^sub>\<alpha>} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>"
    and cc1: "announced outs\<^sub>\<alpha> = compl_set \<pi>' \<alpha> - compl_set \<pi> \<alpha>"
    and cl1: "valid_outputs (compl_set \<pi> \<alpha>) (length (fv_tra \<alpha>)) outs\<^sub>\<alpha>"
    unfolding step_ok_def by auto
  from ok\<beta> have cv2: "{(v, i). oVal i v \<in> set outs\<^sub>\<beta>} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
    and cc2: "announced outs\<^sub>\<beta> = compl_set \<pi>' \<beta> - compl_set \<pi> \<beta>"
    and cl2: "valid_outputs (compl_set \<pi> \<beta>) (length (fv_tra \<beta>)) outs\<^sub>\<beta>"
    unfolding step_ok_def by auto
  text \<open>The channel tags are exactly what \<open>oi\<close> writes, so the merged stream's per-channel
    content is each child's batch.\<close>
  have merge1: "{(v, i). Val (1::2) i v \<in> set ins} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>"
    unfolding ins_def cv1[symmetric] by (auto simp: Val_in_map_roi Val_in_roi_image)
  have merge2: "{(v, i). Val (2::2) i v \<in> set ins} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
    unfolding ins_def cv2[symmetric] by (auto simp: Val_in_map_roi Val_in_roi_image)
  text \<open>Completed sets: the channel-2 relay moves only channel 2 and the channel-1 relay only
    channel 1, and each moves it by exactly that child's announced set.\<close>
  have fsplit: "final_dn dn ins
              = final_dn (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>)) (map (oi (1::2)) outs\<^sub>\<alpha>)"
    unfolding ins_def by (rule final_dn_append)
  have fin1: "set_of (final_dn dn ins 1) = compl_set \<pi>' \<alpha>"
  proof -
    have "set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 1) = set_of (dn 1)"
      by (rule set_of_final_dn_map_oi_other) simp
    thus ?thesis unfolding fsplit set_of_final_dn_map_oi_same
      using d1 cc1 compl_set_mono[OF rwf_Union.prems(1), of \<alpha>] by blast
  qed
  have fin2: "set_of (final_dn dn ins 2) = compl_set \<pi>' \<beta>"
  proof -
    have "set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 2) = set_of (dn 2) \<union> announced outs\<^sub>\<beta>"
      by (rule set_of_final_dn_map_oi_same)
    moreover have "set_of (final_dn (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>))
                             (map (oi (1::2)) outs\<^sub>\<alpha>) 2)
                 = set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 2)"
      by (rule set_of_final_dn_map_oi_other) simp
    ultimately show ?thesis unfolding fsplit
      using d2 cc2 compl_set_mono[OF rwf_Union.prems(1), of \<beta>] by blast
  qed
  text \<open>Legality: each child's legal output batch is a legal input batch on its own channel, and
    the two compose because the second is read against the sets the first has grown.\<close>
  have legal2: "valid_inputs dn attrs (map (oi (2::2)) outs\<^sub>\<beta>)"
    by (rule valid_inputs_map_oi) (use cl2 d2 a2 in simp)
  have legal1: "valid_inputs (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>)) attrs
                  (map (oi (1::2)) outs\<^sub>\<alpha>)"
  proof (rule valid_inputs_map_oi)
    have "set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 1) = set_of (dn 1)"
      by (rule set_of_final_dn_map_oi_other) simp
    thus "valid_outputs (set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 1)) (length (attrs 1))
            outs\<^sub>\<alpha>" using cl1 d1 a1 by simp
  qed
  have legal: "valid_inputs dn attrs ins"
    unfolding ins_def by (rule valid_inputs_append[OF legal2 legal1])
  have fvU: "length (fv_tra (tra.Union \<alpha> \<beta>)) = length (attrs 1)"
    using a1 fvab by (simp add: sane_union_idle)
  text \<open>Preservation.  The state lemma gives the final buffer; matching it against the
    specification is the old-vs-new split again, with the OLD floor below the new one.\<close>
  have cut0: "emitted X \<subseteq> {(w, j). min (hull_of (dn 1)) (hull_of (dn 2)) \<le> j}"
    using hist by auto
  from union_op_state_steps[OF legal cut0 os]
  obtain X' where opeq: "op' = union_op (final_dn dn ins) attrs X'"
    and bnew: "emitted X'
             = {(w, j) \<in> emitted X \<union> UNION attrs {(v, i). Val (1::2) i v \<in> set ins}
                                          {(v, i). Val 2 i v \<in> set ins}.
                  min (hull_of (final_dn dn ins 1)) (hull_of (final_dn dn ins 2)) \<le> j}" by blast
  have hm1: "hull_of (dn 1) \<le> hull_of (final_dn dn ins 1)"
    by (rule hull_of_mono[OF final_dn_mono])
  have hm2: "hull_of (dn 2) \<le> hull_of (final_dn dn ins 2)"
    by (rule hull_of_mono[OF final_dn_mono])
  have hmm: "min (hull_of (dn 1)) (hull_of (dn 2))
           \<le> min (hull_of (final_dn dn ins 1)) (hull_of (final_dn dn ins 2))"
    using hm1 hm2 by (simp add: min_le_iff_disj)
  have attrsE: "(\<lambda>k. if k = (1::2) then fv_tra \<alpha> else fv_tra \<beta>) = attrs"
  proof (rule ext)
    fix k :: 2
    show "(if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) = attrs k"
      using a1 a2 exhaust_2'[of k] by auto
  qed
  have spec: "oooverdicts \<pi>' (tra.Union \<alpha> \<beta>) = UNION attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)"
    using oooverdicts_Union[OF fvab, of \<pi>'] unfolding attrsE .
  have spec': "oooverdicts \<pi> (tra.Union \<alpha> \<beta>) = UNION attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
    using oooverdicts_Union[OF fvab, of \<pi>] unfolding attrsE .
  text \<open>UNION distributes over the split of each argument into old and new, so the new verdict set
    is the old one plus the batch's contribution.\<close>
  have specsplit: "oooverdicts \<pi>' (tra.Union \<alpha> \<beta>)
                 = oooverdicts \<pi> (tra.Union \<alpha> \<beta>)
                   \<union> UNION attrs (oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>)
                         (oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>)"
    unfolding spec spec' using oooverdicts_mono[OF rwf_Union.prems(1), of \<alpha>]
      oooverdicts_mono[OF rwf_Union.prems(1), of \<beta>] by (auto simp: UNION_def map_prod_def)
  have bspec: "emitted X' = {(w, j) \<in> oooverdicts \<pi>' (tra.Union \<alpha> \<beta>).
                                min (hull_of (final_dn dn ins 1)) (hull_of (final_dn dn ins 2)) \<le> j}"
    unfolding bnew merge1 merge2 specsplit hist using hmm by auto
  show ?case
  proof (intro conjI)
    text \<open>Build the predicate from the facts as PREMISES rather than as simp rewrites: some of
      them (\<open>fvab\<close>) are equations whose left-hand sides simp has already normalised away
      in the goal, so they never fire as rules.\<close>
    have wf': "wf_union \<pi>' \<alpha> \<beta> (final_dn dn ins) attrs X'"
      unfolding wf_union_def using fin1 fin2 a1 a2 fvab bspec by blast
    show "wf_state \<pi>' M' (tra.Union \<alpha> \<beta>)"
      unfolding M'eq opeq by (rule wf_state.rwf_Union[OF refl wf\<alpha> wf\<beta> wf'])
    show "step_ok \<pi> \<pi>' out (tra.Union \<alpha> \<beta>)"
      unfolding outeq
      by (rule union_op_step_ok[OF wf os legal fvU merge1 merge2 fin1 fin2])
  qed
next
  case (rwf_Join M M\<^sub>\<alpha> M\<^sub>\<beta> dn attrs bufs \<pi> \<alpha> \<beta>)
  text \<open>Same shape as Union.  The one difference is that both buffers are FLOOR-CUT, so the
    preservation half must show the cut buffers still equal the cut verdict sets -- which is what
    \<open>join_op_state_steps\<close> delivers directly.\<close>
  have Meq: "M = comp_op (\<lambda>k. if k = (1 :: 2) then M\<^sub>\<alpha> else M\<^sub>\<beta>) (join_op dn attrs bufs)"
    by (rule rwf_Join.hyps(1))
  have wf: "wf_join \<pi> \<alpha> \<beta> dn attrs bufs" by (rule rwf_Join.hyps(6))
  from wf have d1: "set_of (dn 1) = compl_set \<pi> \<alpha>" and d2: "set_of (dn 2) = compl_set \<pi> \<beta>"
    and a1: "attrs 1 = fv_tra \<alpha>" and a2: "attrs 2 = fv_tra \<beta>"
    and b1: "buf_set bufs 1 = {(v, i) \<in> oooverdicts \<pi> \<alpha>.
                                 min (hull_of (dn 1)) (hull_of (dn 2)) \<le> i}"
    and b2: "buf_set bufs 2 = {(v, i) \<in> oooverdicts \<pi> \<beta>.
                                 min (hull_of (dn 1)) (hull_of (dn 2)) \<le> i}"
    unfolding wf_join_def by auto
  obtain outs\<^sub>\<alpha> M\<^sub>\<alpha>' where cs1: "step M\<^sub>\<alpha> ev = (outs\<^sub>\<alpha>, M\<^sub>\<alpha>')" by fastforce
  obtain outs\<^sub>\<beta> M\<^sub>\<beta>' where cs2: "step M\<^sub>\<beta> ev = (outs\<^sub>\<beta>, M\<^sub>\<beta>')" by fastforce
  define ins where "ins = map (oi (2::2)) outs\<^sub>\<beta> @ map (oi (1::2)) outs\<^sub>\<alpha>"
  obtain o' op' where os: "steps (join_op dn attrs bufs) ins = (o', op')" by fastforce
  have unf: "step M ev = (o', comp_op (\<lambda>k. if k = 1 then M\<^sub>\<alpha>' else M\<^sub>\<beta>') op')"
    unfolding Meq ins_def
    using step_comp_op_2[of M\<^sub>\<alpha> M\<^sub>\<beta> "join_op dn attrs bufs" ev]
      steps_ii_join[of dn attrs bufs ev] cs1 cs2 os[unfolded ins_def]
    by (simp add: split_beta steps_append)
  have outeq: "out = o'" and M'eq: "M' = comp_op (\<lambda>k. if k = 1 then M\<^sub>\<alpha>' else M\<^sub>\<beta>') op'"
    using rwf_Join.prems(2) unf by simp_all
  from rwf_Join.hyps(3)[OF rwf_Join.prems(1) cs1]
  have wf\<alpha>: "wf_state \<pi>' M\<^sub>\<alpha>' \<alpha>" and ok\<alpha>: "step_ok \<pi> \<pi>' outs\<^sub>\<alpha> \<alpha>" by simp_all
  from rwf_Join.hyps(5)[OF rwf_Join.prems(1) cs2]
  have wf\<beta>: "wf_state \<pi>' M\<^sub>\<beta>' \<beta>" and ok\<beta>: "step_ok \<pi> \<pi>' outs\<^sub>\<beta> \<beta>" by simp_all
  from ok\<alpha> have cv1: "{(v, i). oVal i v \<in> set outs\<^sub>\<alpha>} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>"
    and cc1: "announced outs\<^sub>\<alpha> = compl_set \<pi>' \<alpha> - compl_set \<pi> \<alpha>"
    and cl1: "valid_outputs (compl_set \<pi> \<alpha>) (length (fv_tra \<alpha>)) outs\<^sub>\<alpha>"
    unfolding step_ok_def by auto
  from ok\<beta> have cv2: "{(v, i). oVal i v \<in> set outs\<^sub>\<beta>} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
    and cc2: "announced outs\<^sub>\<beta> = compl_set \<pi>' \<beta> - compl_set \<pi> \<beta>"
    and cl2: "valid_outputs (compl_set \<pi> \<beta>) (length (fv_tra \<beta>)) outs\<^sub>\<beta>"
    unfolding step_ok_def by auto
  have merge1: "{(v, i). Val (1::2) i v \<in> set ins} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>"
    unfolding ins_def cv1[symmetric] by (auto simp: Val_in_map_roi Val_in_roi_image)
  have merge2: "{(v, i). Val (2::2) i v \<in> set ins} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
    unfolding ins_def cv2[symmetric] by (auto simp: Val_in_map_roi Val_in_roi_image)
  have fsplit: "final_dn dn ins
              = final_dn (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>)) (map (oi (1::2)) outs\<^sub>\<alpha>)"
    unfolding ins_def by (rule final_dn_append)
  have fin1: "set_of (final_dn dn ins 1) = compl_set \<pi>' \<alpha>"
  proof -
    have "set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 1) = set_of (dn 1)"
      by (rule set_of_final_dn_map_oi_other) simp
    thus ?thesis unfolding fsplit set_of_final_dn_map_oi_same
      using d1 cc1 compl_set_mono[OF rwf_Join.prems(1), of \<alpha>] by blast
  qed
  have fin2: "set_of (final_dn dn ins 2) = compl_set \<pi>' \<beta>"
  proof -
    have "set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 2) = set_of (dn 2) \<union> announced outs\<^sub>\<beta>"
      by (rule set_of_final_dn_map_oi_same)
    moreover have "set_of (final_dn (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>))
                             (map (oi (1::2)) outs\<^sub>\<alpha>) 2)
                 = set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 2)"
      by (rule set_of_final_dn_map_oi_other) simp
    ultimately show ?thesis unfolding fsplit
      using d2 cc2 compl_set_mono[OF rwf_Join.prems(1), of \<beta>] by blast
  qed
  have legal2: "valid_inputs dn attrs (map (oi (2::2)) outs\<^sub>\<beta>)"
    by (rule valid_inputs_map_oi) (use cl2 d2 a2 in simp)
  have legal1: "valid_inputs (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>)) attrs
                  (map (oi (1::2)) outs\<^sub>\<alpha>)"
  proof (rule valid_inputs_map_oi)
    have "set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 1) = set_of (dn 1)"
      by (rule set_of_final_dn_map_oi_other) simp
    thus "valid_outputs (set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 1)) (length (attrs 1))
            outs\<^sub>\<alpha>" using cl1 d1 a1 by simp
  qed
  have legal: "valid_inputs dn attrs ins"
    unfolding ins_def by (rule valid_inputs_append[OF legal2 legal1])
  have mono1: "oooverdicts \<pi> \<alpha> \<subseteq> oooverdicts \<pi>' \<alpha>" by (rule oooverdicts_mono[OF rwf_Join.prems(1)])
  have mono2: "oooverdicts \<pi> \<beta> \<subseteq> oooverdicts \<pi>' \<beta>" by (rule oooverdicts_mono[OF rwf_Join.prems(1)])
  have fvJ: "length (fv_tra (Join \<alpha> \<beta>)) = length (sane_union (attrs 1) (attrs 2))"
    using a1 a2 by simp
  text \<open>Preservation: the state lemma gives both final buffers, and each is the child's verdict set
    cut at the new floor -- the old cut plus the batch, re-cut, with the old floor below the new.\<close>
  have c1: "buf_set bufs 1 \<subseteq> {(v, i). min (hull_of (dn 1)) (hull_of (dn 2)) \<le> i}"
    using b1 by auto
  have c2: "buf_set bufs 2 \<subseteq> {(v, i). min (hull_of (dn 1)) (hull_of (dn 2)) \<le> i}"
    using b2 by auto
  from join_op_state_steps[OF legal c1 c2 os]
  obtain bufs' where opeq: "op' = join_op (final_dn dn ins) attrs bufs'"
    and bnew: "\<forall>c. buf_set bufs' c
                   = {(u, j) \<in> buf_set bufs c \<union> {(u, j). Val c j u \<in> set ins}.
                        min (hull_of (final_dn dn ins 1)) (hull_of (final_dn dn ins 2)) \<le> j}"
    by blast
  have hm1: "hull_of (dn 1) \<le> hull_of (final_dn dn ins 1)"
    by (rule hull_of_mono[OF final_dn_mono])
  have hm2: "hull_of (dn 2) \<le> hull_of (final_dn dn ins 2)"
    by (rule hull_of_mono[OF final_dn_mono])
  have hmm: "min (hull_of (dn 1)) (hull_of (dn 2))
           \<le> min (hull_of (final_dn dn ins 1)) (hull_of (final_dn dn ins 2))"
    using hm1 hm2 by (simp add: min_le_iff_disj)
  have bs1: "buf_set bufs' 1 = {(v, i) \<in> oooverdicts \<pi>' \<alpha>.
                                  min (hull_of (final_dn dn ins 1))
                                      (hull_of (final_dn dn ins 2)) \<le> i}"
    using bnew[THEN spec, of 1] unfolding b1 merge1 using hmm mono1 by auto
  have bs2: "buf_set bufs' 2 = {(v, i) \<in> oooverdicts \<pi>' \<beta>.
                                  min (hull_of (final_dn dn ins 1))
                                      (hull_of (final_dn dn ins 2)) \<le> i}"
    using bnew[THEN spec, of 2] unfolding b2 merge2 using hmm mono2 by auto
  have wf': "wf_join \<pi>' \<alpha> \<beta> (final_dn dn ins) attrs bufs'"
    unfolding wf_join_def using fin1 fin2 a1 a2 bs1 bs2 by blast
  show ?case
  proof (intro conjI)
    show "wf_state \<pi>' M' (Join \<alpha> \<beta>)"
      unfolding M'eq opeq by (rule wf_state.rwf_Join[OF refl wf\<alpha> wf\<beta> wf'])
    show "step_ok \<pi> \<pi>' out (Join \<alpha> \<beta>)"
      unfolding outeq
      by (rule join_op_step_ok[OF wf os legal merge1 merge2 fin1 fin2 mono1 mono2 fvJ])
  qed
next
  case (rwf_AntiJoin M M\<^sub>\<alpha> M\<^sub>\<beta> dn proj bufs \<pi> \<alpha> \<beta>)
  text \<open>Same skeleton as Join.  The preservation half is where AntiJoin differs: both buffers are
    collected, the alpha one at a beta claim and the beta one at an alpha claim, so both halves of
    \<open>wf_antijoin\<close> have to be re-derived from \<open>antijoin_op_state_steps\<close> against the
    NEW completed sets rather than carried over.\<close>
  have Meq: "M = comp_op (\<lambda>k. if k = (1 :: 2) then M\<^sub>\<alpha> else M\<^sub>\<beta>) (antijoin_op dn proj bufs)"
    by (rule rwf_AntiJoin.hyps(1))
  have wf: "wf_antijoin \<pi> \<alpha> \<beta> dn proj bufs" by (rule rwf_AntiJoin.hyps(6))
  define attrs :: "2 \<Rightarrow> nat list" where "attrs = (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>)"
  have a1: "attrs 1 = fv_tra \<alpha>" and a2: "attrs 2 = fv_tra \<beta>"
    unfolding attrs_def by simp_all
  from wf have d1: "set_of (dn 1) = compl_set \<pi> \<alpha>" and d2: "set_of (dn 2) = compl_set \<pi> \<beta>"
    and proj_eq: "proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)"
    and fvsub: "FV_tra \<beta> \<subseteq> FV_tra \<alpha>"
    and b1: "buf_set bufs 1 = {(v, i) \<in> ANTIJOIN proj (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>).
                                 i \<notin> compl_set \<pi> \<beta>}"
    and b2: "buf_set bufs 2 = {(v, i) \<in> oooverdicts \<pi> \<beta>. i \<notin> compl_set \<pi> \<alpha>}"
    unfolding wf_antijoin_def by auto
  obtain outs\<^sub>\<alpha> M\<^sub>\<alpha>' where cs1: "step M\<^sub>\<alpha> ev = (outs\<^sub>\<alpha>, M\<^sub>\<alpha>')" by fastforce
  obtain outs\<^sub>\<beta> M\<^sub>\<beta>' where cs2: "step M\<^sub>\<beta> ev = (outs\<^sub>\<beta>, M\<^sub>\<beta>')" by fastforce
  define ins where "ins = map (oi (2::2)) outs\<^sub>\<beta> @ map (oi (1::2)) outs\<^sub>\<alpha>"
  obtain o' op' where os: "steps (antijoin_op dn proj bufs) ins = (o', op')" by fastforce
  have unf: "step M ev = (o', comp_op (\<lambda>k. if k = 1 then M\<^sub>\<alpha>' else M\<^sub>\<beta>') op')"
    unfolding Meq ins_def
    using step_comp_op_2[of M\<^sub>\<alpha> M\<^sub>\<beta> "antijoin_op dn proj bufs" ev]
      steps_ii_antijoin[of dn proj bufs ev] cs1 cs2 os[unfolded ins_def]
    by (simp add: split_beta steps_append)
  have outeq: "out = o'" and M'eq: "M' = comp_op (\<lambda>k. if k = 1 then M\<^sub>\<alpha>' else M\<^sub>\<beta>') op'"
    using rwf_AntiJoin.prems(2) unf by simp_all
  from rwf_AntiJoin.hyps(3)[OF rwf_AntiJoin.prems(1) cs1]
  have wf\<alpha>: "wf_state \<pi>' M\<^sub>\<alpha>' \<alpha>" and ok\<alpha>: "step_ok \<pi> \<pi>' outs\<^sub>\<alpha> \<alpha>" by simp_all
  from rwf_AntiJoin.hyps(5)[OF rwf_AntiJoin.prems(1) cs2]
  have wf\<beta>: "wf_state \<pi>' M\<^sub>\<beta>' \<beta>" and ok\<beta>: "step_ok \<pi> \<pi>' outs\<^sub>\<beta> \<beta>" by simp_all
  from ok\<alpha> have cv1: "{(v, i). oVal i v \<in> set outs\<^sub>\<alpha>} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>"
    and cc1: "announced outs\<^sub>\<alpha> = compl_set \<pi>' \<alpha> - compl_set \<pi> \<alpha>"
    and cl1: "valid_outputs (compl_set \<pi> \<alpha>) (length (fv_tra \<alpha>)) outs\<^sub>\<alpha>"
    unfolding step_ok_def by auto
  from ok\<beta> have cv2: "{(v, i). oVal i v \<in> set outs\<^sub>\<beta>} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
    and cc2: "announced outs\<^sub>\<beta> = compl_set \<pi>' \<beta> - compl_set \<pi> \<beta>"
    and cl2: "valid_outputs (compl_set \<pi> \<beta>) (length (fv_tra \<beta>)) outs\<^sub>\<beta>"
    unfolding step_ok_def by auto
  have merge1: "{(v, i). Val (1::2) i v \<in> set ins} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>"
    unfolding ins_def cv1[symmetric] by (auto simp: Val_in_map_roi Val_in_roi_image)
  have merge2: "{(v, i). Val (2::2) i v \<in> set ins} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
    unfolding ins_def cv2[symmetric] by (auto simp: Val_in_map_roi Val_in_roi_image)
  have fsplit: "final_dn dn ins
              = final_dn (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>)) (map (oi (1::2)) outs\<^sub>\<alpha>)"
    unfolding ins_def by (rule final_dn_append)
  have fin1: "set_of (final_dn dn ins 1) = compl_set \<pi>' \<alpha>"
  proof -
    have "set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 1) = set_of (dn 1)"
      by (rule set_of_final_dn_map_oi_other) simp
    thus ?thesis unfolding fsplit set_of_final_dn_map_oi_same
      using d1 cc1 compl_set_mono[OF rwf_AntiJoin.prems(1), of \<alpha>] by blast
  qed
  have fin2: "set_of (final_dn dn ins 2) = compl_set \<pi>' \<beta>"
  proof -
    have "set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 2) = set_of (dn 2) \<union> announced outs\<^sub>\<beta>"
      by (rule set_of_final_dn_map_oi_same)
    moreover have "set_of (final_dn (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>))
                             (map (oi (1::2)) outs\<^sub>\<alpha>) 2)
                 = set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 2)"
      by (rule set_of_final_dn_map_oi_other) simp
    ultimately show ?thesis unfolding fsplit
      using d2 cc2 compl_set_mono[OF rwf_AntiJoin.prems(1), of \<beta>] by blast
  qed
  have legal2: "valid_inputs dn attrs (map (oi (2::2)) outs\<^sub>\<beta>)"
    by (rule valid_inputs_map_oi) (use cl2 d2 a2 in simp)
  have legal1: "valid_inputs (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>)) attrs
                  (map (oi (1::2)) outs\<^sub>\<alpha>)"
  proof (rule valid_inputs_map_oi)
    have "set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 1) = set_of (dn 1)"
      by (rule set_of_final_dn_map_oi_other) simp
    thus "valid_outputs (set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 1)) (length (attrs 1))
            outs\<^sub>\<alpha>" using cl1 d1 a1 by simp
  qed
  have legal: "valid_inputs dn attrs ins"
    unfolding ins_def by (rule valid_inputs_append[OF legal2 legal1])
  have mono1: "oooverdicts \<pi> \<alpha> \<subseteq> oooverdicts \<pi>' \<alpha>" by (rule oooverdicts_mono[OF rwf_AntiJoin.prems(1)])
  have mono2: "oooverdicts \<pi> \<beta> \<subseteq> oooverdicts \<pi>' \<beta>" by (rule oooverdicts_mono[OF rwf_AntiJoin.prems(1)])
  have fvA: "fv_tra (AntiJoin \<alpha> \<beta>) = fv_tra \<alpha>"
    using sane_union_absorb[OF fvsub distinct_fv_tra] by simp
  text \<open>Preservation.  The state lemma delivers both buffers as the anti-join of everything seen,
    cut at the new completed sets; matching them against \<open>wf_antijoin\<close> at \<open>\<pi>'\<close> is
    then set algebra plus the two freshness facts -- a new verdict never lands at a time-point its
    own channel has completed, which is what makes the collected halves faithful.\<close>
  have h2: "buf_set bufs 1 \<subseteq> {(u, j). \<not> covered (dn 2) j}"
    unfolding b1 covered_def d2 by auto
  have h3: "buf_set bufs 2 \<subseteq> {(u, j). \<not> covered (dn 1) j}"
    unfolding b2 covered_def d1 by auto
  have h4: "ANTIJOIN proj (buf_set bufs 1) (buf_set bufs 2) = buf_set bufs 1"
    unfolding b1 b2 ANTIJOIN_alt by auto
  from antijoin_op_state_steps[OF legal h2 h3 h4 os]
  obtain bufs' where opeq: "op' = antijoin_op (final_dn dn ins) proj bufs'"
    and bn1: "buf_set bufs' 1
            = {(u, j) \<in> ANTIJOIN proj (buf_set bufs 1 \<union> {(u, j). Val 1 j u \<in> set ins})
                                  (buf_set bufs 2 \<union> {(u, j). Val 2 j u \<in> set ins}).
                 \<not> covered (final_dn dn ins 2) j}"
    and bn2: "buf_set bufs' 2
            = {(u, j) \<in> buf_set bufs 2 \<union> {(u, j). Val 2 j u \<in> set ins}.
                 \<not> covered (final_dn dn ins 1) j}" by blast
  have freshA: "j \<notin> compl_set \<pi> \<alpha>" if "(u, j) \<in> oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>" for u j
  proof -
    from that merge1 have "Val (1::2) j u \<in> set ins" by auto
    from valid_inputs_Val_uncovered[OF legal this] show ?thesis unfolding covered_def d1 .
  qed
  have freshB: "j \<notin> compl_set \<pi> \<beta>" if "(u, j) \<in> oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>" for u j
  proof -
    from that merge2 have "Val (2::2) j u \<in> set ins" by auto
    from valid_inputs_Val_uncovered[OF legal this] show ?thesis unfolding covered_def d2 .
  qed
  have bs1: "buf_set bufs' 1 = {(v, i) \<in> ANTIJOIN proj (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>).
                                  i \<notin> compl_set \<pi>' \<beta>}"
    unfolding bn1 b1 b2 merge1 merge2 covered_def fin2 ANTIJOIN_alt
    using mono1 mono2 freshA freshB compl_set_mono[OF rwf_AntiJoin.prems(1), of \<beta>] by auto
  have bs2: "buf_set bufs' 2 = {(v, i) \<in> oooverdicts \<pi>' \<beta>. i \<notin> compl_set \<pi>' \<alpha>}"
    unfolding bn2 b2 merge2 covered_def fin1
    using mono2 freshB compl_set_mono[OF rwf_AntiJoin.prems(1), of \<alpha>] by auto
  have wf': "wf_antijoin \<pi>' \<alpha> \<beta> (final_dn dn ins) proj bufs'"
    unfolding wf_antijoin_def
    using fin1 fin2 proj_eq fvsub bs1 bs2 by blast
  show ?case
  proof (intro conjI)
    show "wf_state \<pi>' M' (AntiJoin \<alpha> \<beta>)"
      unfolding M'eq opeq by (rule wf_state.rwf_AntiJoin[OF refl wf\<alpha> wf\<beta> wf'])
    show "step_ok \<pi> \<pi>' out (AntiJoin \<alpha> \<beta>)"
      unfolding outeq
      by (rule antijoin_op_step_ok[OF wf os legal[unfolded attrs_def] merge1 merge2 fin1 fin2 mono1 mono2 fvA])
  qed
next
  case (rwf_Prev M M\<^sub>\<beta> I dnc obs pend \<pi> \<beta>)
  text \<open>The relay shape once more, but this is the first case where the parent's own
    \<open>ii\<close> contribution is NOT empty.  A timestamp is exactly the event
    \<^const>\<open>special_op\<close> acts on, so the batch is \<open>ii ev @ map (oi 0) outs\<close> and
    the emission is the whole of it; \<open>steps_append\<close> keeps that a single batch, which is the
    form all three step-obligation lemmas are stated in.  Everything then dispatches on the event
    kind, because the three lemmas differ in which set moves: a fact moves nothing, a claim moves
    the completed set, and a timestamp moves the observation sequence AND relays whatever the child
    announced, so it moves the completed set too.\<close>
  have Meq: "M = comp_op (\<lambda>_ :: 1. M\<^sub>\<beta>) (special_op True I dnc obs pend)"
    by (rule rwf_Prev.hyps(1))
  have wf: "wf_special \<pi> True I \<beta> dnc obs pend" by (rule rwf_Prev.hyps(4))
  have dn: "set_of dnc = compl_set \<pi> \<beta>" by (rule wf_specialD_dnc[OF wf])
  obtain outs M\<^sub>\<beta>' where cs: "step M\<^sub>\<beta> ev = (outs, M\<^sub>\<beta>')" by fastforce
  define ins where "ins = ii ev @ map (oi (0::1)) outs"
  obtain o' op' where os: "steps (special_op True I dnc obs pend) ins = (o', op')"
    by fastforce
  have unf: "step M ev = (o', comp_op (\<lambda>_. M\<^sub>\<beta>') op')"
    unfolding Meq ins_def
    using step_rcomp_op_1[of M\<^sub>\<beta> "special_op True I dnc obs pend" ev]
      cs os[unfolded ins_def] by (simp add: split_beta steps_append)
  have outeq: "out = o'" and M'eq: "M' = comp_op (\<lambda>_. M\<^sub>\<beta>') op'"
    using rwf_Prev.prems(2) unf by simp_all
  from rwf_Prev.hyps(3)[OF rwf_Prev.prems(1) cs]
  have wf\<beta>: "wf_state \<pi>' M\<^sub>\<beta>' \<beta>" and ok\<beta>: "step_ok \<pi> \<pi>' outs \<beta>" by simp_all
  from ok\<beta> have cv: "{(v, i). oVal i v \<in> set outs} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
    and cc: "announced outs = compl_set \<pi>' \<beta> - compl_set \<pi> \<beta>"
    and cl: "valid_outputs (compl_set \<pi> \<beta>) (length (fv_tra \<beta>)) outs"
    unfolding step_ok_def by auto
  have mono: "compl_set \<pi> \<beta> \<subseteq> compl_set \<pi>' \<beta>"
    by (rule compl_set_mono[OF rwf_Prev.prems(1)])
  have child: "{(u, tp). \<exists>k'. Val k' tp u \<in> set (map (oi (0::1)) outs)}
             = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
    unfolding cv[symmetric] by (auto simp: Val_in_map_roi Val_in_roi_image)
  have leg: "valid_inputs (\<lambda>_::1. dnc) (\<lambda>_::1. fv_tra \<beta>) (map (oi (0::1)) outs)"
    by (rule valid_inputs_map_oi) (use cl dn in simp)
  text \<open>\<^const>\<open>oi\<close> tags a verdict or a claim and never a timestamp, so the relay segment
    carries none and the broadcast one is the only one in the batch.\<close>
  have ntsi: "\<And>j u. TS j u \<notin> set (map (oi (0::1)) outs)"
  proof -
    fix j u
    have novs: "\<forall>y \<in> set outs. oi (0::1) y \<noteq> TS j u"
    proof
      fix y assume "y \<in> set outs"
      show "oi (0::1) y \<noteq> TS j u" by (cases y) auto
    qed
    thus "TS j u \<notin> set (map (oi (0::1)) outs)" by auto
  qed
  show ?case
  proof (cases ev)
    case (pVal p j0 w)
    have ext': "extends (pVal p j0 w) \<pi> \<pi>'" using rwf_Prev.prems(1) unfolding pVal .
    have inse: "ins = map (oi (0::1)) outs" unfolding ins_def pVal by simp
    have osv: "steps (special_op True I dnc obs pend) (map (oi (0::1)) outs) = (o', op')"
      using os unfolding inse .
    text \<open>A fact moves no completed set, so the child announced nothing and every claim token it
      relayed covers an empty range.\<close>
    have deg: "\<forall>k' lo hi. Cmp k' lo hi \<in> set (map (oi (0::1)) outs) \<longrightarrow> hi \<le> lo"
    proof (rule oi_Cmp_degen)
      show "announced outs = {}" using cc compl_set_pVal[OF ext'] by simp
    qed
    from wf_special_step_Val[OF wf ext' ntsi deg leg osv child]
    obtain pend' where opeq: "op' = special_op True I dnc obs pend'"
      and wfn: "wf_special \<pi>' True I \<beta> dnc obs pend'" by blast
    show ?thesis
    proof (intro conjI)
      show "wf_state \<pi>' M' (Prev I \<beta>)"
        unfolding M'eq opeq by (rule wf_state.rwf_Prev[OF refl wf\<beta> wfn])
      show "step_ok \<pi> \<pi>' out (Prev I \<beta>)"
        unfolding outeq
        by (rule special_op_Val_step_ok_Prev[OF wf ext' ntsi deg osv child leg refl])
    qed
  next
    case (pTS i t)
    have ext': "extends (pTS i t) \<pi> \<pi>'" using rwf_Prev.prems(1) unfolding pTS .
    have vnone: "r\<tau> \<pi> i = None" using ext' unfolding extends_def by simp
    have inse: "ins = TS i t # map (oi (0::1)) outs" unfolding ins_def pTS by simp
    have ost: "steps (special_op True I dnc obs pend)
                 (TS i t # map (oi (0::1)) outs) = (o', op')"
      using os unfolding inse .
    have legTS: "valid_inputs (\<lambda>_::1. dnc) (\<lambda>_::1. fv_tra \<beta>)
                   (TS i t # map (oi (0::1)) outs)" using leg by simp
    text \<open>The relay segment of a timestamp event is NOT claim-free: the child's own completion
      delta rides on it, so this branch passes \<open>cc\<close> and \<open>mono\<close> through exactly
      as the claim branch does, and the completed set the batch ends with is
      \<^const>\<open>final_dnc\<close> rather than \<open>dnc\<close>.\<close>
    from wf_special_step[OF wf ext' vnone ntsi leg ost child cc mono]
    obtain pend' where
      opeq: "op' = special_op True I (final_dnc dnc (map (oi (0::1)) outs))
                     (insert_into_obsseq i t obs) pend'"
      and wfn: "wf_special \<pi>' True I \<beta> (final_dnc dnc (map (oi (0::1)) outs))
                     (insert_into_obsseq i t obs) pend'" by blast
    show ?thesis
    proof (intro conjI)
      show "wf_state \<pi>' M' (Prev I \<beta>)"
        unfolding M'eq opeq by (rule wf_state.rwf_Prev[OF refl wf\<beta> wfn])
      show "step_ok \<pi> \<pi>' out (Prev I \<beta>)"
        unfolding outeq
        by (rule special_op_TS_step_ok_Prev[OF wf ext' vnone ntsi ost child cc mono legTS refl])
    qed
  next
    case (pCmp lo hi)
    have ext': "extends (pCmp lo hi) \<pi> \<pi>'" using rwf_Prev.prems(1) unfolding pCmp .
    have inse: "ins = map (oi (0::1)) outs" unfolding ins_def pCmp by simp
    have osc: "steps (special_op True I dnc obs pend) (map (oi (0::1)) outs) = (o', op')"
      using os unfolding inse .
    from wf_special_step_Cmp[OF wf ext' ntsi osc child cc mono leg]
    obtain pend' where
      opeq: "op' = special_op True I (final_dnc dnc (map (oi (0::1)) outs)) obs pend'"
      and wfn: "wf_special \<pi>' True I \<beta> (final_dnc dnc (map (oi (0::1)) outs)) obs pend'"
      by blast
    show ?thesis
    proof (intro conjI)
      show "wf_state \<pi>' M' (Prev I \<beta>)"
        unfolding M'eq opeq by (rule wf_state.rwf_Prev[OF refl wf\<beta> wfn])
      show "step_ok \<pi> \<pi>' out (Prev I \<beta>)"
        unfolding outeq
        by (rule special_op_Cmp_step_ok_Prev[OF wf ext' ntsi osc child cc mono leg refl])
    qed
  qed
next
  case (rwf_Next M M\<^sub>\<beta> I dnc obs pend \<pi> \<beta>)
  text \<open>The relay shape once more, but this is the first case where the parent's own
    \<open>ii\<close> contribution is NOT empty.  A timestamp is exactly the event
    \<^const>\<open>special_op\<close> acts on, so the batch is \<open>ii ev @ map (oi 0) outs\<close> and
    the emission is the whole of it; \<open>steps_append\<close> keeps that a single batch, which is the
    form all three step-obligation lemmas are stated in.  Everything then dispatches on the event
    kind, because the three lemmas differ in which set moves: a fact moves nothing, a claim moves
    the completed set, and a timestamp moves the observation sequence AND relays whatever the child
    announced, so it moves the completed set too.\<close>
  have Meq: "M = comp_op (\<lambda>_ :: 1. M\<^sub>\<beta>) (special_op False I dnc obs pend)"
    by (rule rwf_Next.hyps(1))
  have wf: "wf_special \<pi> False I \<beta> dnc obs pend" by (rule rwf_Next.hyps(4))
  have dn: "set_of dnc = compl_set \<pi> \<beta>" by (rule wf_specialD_dnc[OF wf])
  obtain outs M\<^sub>\<beta>' where cs: "step M\<^sub>\<beta> ev = (outs, M\<^sub>\<beta>')" by fastforce
  define ins where "ins = ii ev @ map (oi (0::1)) outs"
  obtain o' op' where os: "steps (special_op False I dnc obs pend) ins = (o', op')"
    by fastforce
  have unf: "step M ev = (o', comp_op (\<lambda>_. M\<^sub>\<beta>') op')"
    unfolding Meq ins_def
    using step_rcomp_op_1[of M\<^sub>\<beta> "special_op False I dnc obs pend" ev]
      cs os[unfolded ins_def] by (simp add: split_beta steps_append)
  have outeq: "out = o'" and M'eq: "M' = comp_op (\<lambda>_. M\<^sub>\<beta>') op'"
    using rwf_Next.prems(2) unf by simp_all
  from rwf_Next.hyps(3)[OF rwf_Next.prems(1) cs]
  have wf\<beta>: "wf_state \<pi>' M\<^sub>\<beta>' \<beta>" and ok\<beta>: "step_ok \<pi> \<pi>' outs \<beta>" by simp_all
  from ok\<beta> have cv: "{(v, i). oVal i v \<in> set outs} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
    and cc: "announced outs = compl_set \<pi>' \<beta> - compl_set \<pi> \<beta>"
    and cl: "valid_outputs (compl_set \<pi> \<beta>) (length (fv_tra \<beta>)) outs"
    unfolding step_ok_def by auto
  have mono: "compl_set \<pi> \<beta> \<subseteq> compl_set \<pi>' \<beta>"
    by (rule compl_set_mono[OF rwf_Next.prems(1)])
  have child: "{(u, tp). \<exists>k'. Val k' tp u \<in> set (map (oi (0::1)) outs)}
             = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
    unfolding cv[symmetric] by (auto simp: Val_in_map_roi Val_in_roi_image)
  have leg: "valid_inputs (\<lambda>_::1. dnc) (\<lambda>_::1. fv_tra \<beta>) (map (oi (0::1)) outs)"
    by (rule valid_inputs_map_oi) (use cl dn in simp)
  text \<open>\<^const>\<open>oi\<close> tags a verdict or a claim and never a timestamp, so the relay segment
    carries none and the broadcast one is the only one in the batch.\<close>
  have ntsi: "\<And>j u. TS j u \<notin> set (map (oi (0::1)) outs)"
  proof -
    fix j u
    have novs: "\<forall>y \<in> set outs. oi (0::1) y \<noteq> TS j u"
    proof
      fix y assume "y \<in> set outs"
      show "oi (0::1) y \<noteq> TS j u" by (cases y) auto
    qed
    thus "TS j u \<notin> set (map (oi (0::1)) outs)" by auto
  qed
  show ?case
  proof (cases ev)
    case (pVal p j0 w)
    have ext': "extends (pVal p j0 w) \<pi> \<pi>'" using rwf_Next.prems(1) unfolding pVal .
    have inse: "ins = map (oi (0::1)) outs" unfolding ins_def pVal by simp
    have osv: "steps (special_op False I dnc obs pend) (map (oi (0::1)) outs) = (o', op')"
      using os unfolding inse .
    text \<open>A fact moves no completed set, so the child announced nothing and every claim token it
      relayed covers an empty range.\<close>
    have deg: "\<forall>k' lo hi. Cmp k' lo hi \<in> set (map (oi (0::1)) outs) \<longrightarrow> hi \<le> lo"
    proof (rule oi_Cmp_degen)
      show "announced outs = {}" using cc compl_set_pVal[OF ext'] by simp
    qed
    from wf_special_step_Val[OF wf ext' ntsi deg leg osv child]
    obtain pend' where opeq: "op' = special_op False I dnc obs pend'"
      and wfn: "wf_special \<pi>' False I \<beta> dnc obs pend'" by blast
    show ?thesis
    proof (intro conjI)
      show "wf_state \<pi>' M' (Next I \<beta>)"
        unfolding M'eq opeq by (rule wf_state.rwf_Next[OF refl wf\<beta> wfn])
      show "step_ok \<pi> \<pi>' out (Next I \<beta>)"
        unfolding outeq
        by (rule special_op_Val_step_ok_Next[OF wf ext' ntsi deg osv child leg refl])
    qed
  next
    case (pTS i t)
    have ext': "extends (pTS i t) \<pi> \<pi>'" using rwf_Next.prems(1) unfolding pTS .
    have vnone: "r\<tau> \<pi> i = None" using ext' unfolding extends_def by simp
    have inse: "ins = TS i t # map (oi (0::1)) outs" unfolding ins_def pTS by simp
    have ost: "steps (special_op False I dnc obs pend)
                 (TS i t # map (oi (0::1)) outs) = (o', op')"
      using os unfolding inse .
    have legTS: "valid_inputs (\<lambda>_::1. dnc) (\<lambda>_::1. fv_tra \<beta>)
                   (TS i t # map (oi (0::1)) outs)" using leg by simp
    text \<open>The relay segment of a timestamp event is NOT claim-free: the child's own completion
      delta rides on it, so this branch passes \<open>cc\<close> and \<open>mono\<close> through exactly
      as the claim branch does, and the completed set the batch ends with is
      \<^const>\<open>final_dnc\<close> rather than \<open>dnc\<close>.\<close>
    from wf_special_step[OF wf ext' vnone ntsi leg ost child cc mono]
    obtain pend' where
      opeq: "op' = special_op False I (final_dnc dnc (map (oi (0::1)) outs))
                     (insert_into_obsseq i t obs) pend'"
      and wfn: "wf_special \<pi>' False I \<beta> (final_dnc dnc (map (oi (0::1)) outs))
                     (insert_into_obsseq i t obs) pend'" by blast
    show ?thesis
    proof (intro conjI)
      show "wf_state \<pi>' M' (Next I \<beta>)"
        unfolding M'eq opeq by (rule wf_state.rwf_Next[OF refl wf\<beta> wfn])
      show "step_ok \<pi> \<pi>' out (Next I \<beta>)"
        unfolding outeq
        by (rule special_op_TS_step_ok_Next[OF wf ext' vnone ntsi ost child cc mono legTS refl])
    qed
  next
    case (pCmp lo hi)
    have ext': "extends (pCmp lo hi) \<pi> \<pi>'" using rwf_Next.prems(1) unfolding pCmp .
    have inse: "ins = map (oi (0::1)) outs" unfolding ins_def pCmp by simp
    have osc: "steps (special_op False I dnc obs pend) (map (oi (0::1)) outs) = (o', op')"
      using os unfolding inse .
    from wf_special_step_Cmp[OF wf ext' ntsi osc child cc mono leg]
    obtain pend' where
      opeq: "op' = special_op False I (final_dnc dnc (map (oi (0::1)) outs)) obs pend'"
      and wfn: "wf_special \<pi>' False I \<beta> (final_dnc dnc (map (oi (0::1)) outs)) obs pend'"
      by blast
    show ?thesis
    proof (intro conjI)
      show "wf_state \<pi>' M' (Next I \<beta>)"
        unfolding M'eq opeq by (rule wf_state.rwf_Next[OF refl wf\<beta> wfn])
      show "step_ok \<pi> \<pi>' out (Next I \<beta>)"
        unfolding outeq
        by (rule special_op_Cmp_step_ok_Next[OF wf ext' ntsi osc child cc mono leg refl])
    qed
  qed
next
  case (rwf_Since M M\<^sub>\<alpha> M\<^sub>\<beta> dn proj I obs attrs back_index sats \<pi> \<alpha> \<beta>)
  text \<open>The binary shape of \<open>rwf_Join\<close> and the asymmetric relay of \<open>rwf_Prev\<close> at
    the same time, which is what makes this the first case that is not a variant of one already
    done: the wire unfolding is \<open>step_comp_op_2\<close> (CHANNEL 2 FIRST) so the batch is
    \<open>ii ev @ map (oi 2) outs\<^sub>\<beta> @ map (oi 1) outs\<^sub>\<alpha>\<close>, and the leading
    broadcast does NOT drop out, because a timestamp is exactly the event this operator acts on.

    Two obligations are new here and neither has an analogue in the eight spatial cases.
    \<^const>\<open>valid_ts\<close> demands a literal cover below the floor every claim in the batch
    produces, and \<open>refl'\<close> demands that the observation sequence the batch ENDS with reflect
    the new trace.  Both are settled once, by \<open>key\<close> below, and both dispatch on the event
    kind for the same reason the Prev/Next cases do: only a timestamp moves the observation
    sequence, and only a claim moves a completed set.\<close>
  have Meq: "M = comp_op (\<lambda>k. if k = (1 :: 2) then M\<^sub>\<alpha> else M\<^sub>\<beta>)
                   (since_op dn proj I obs attrs back_index sats)"
    by (rule rwf_Since.hyps(1))
  have wf: "wf_since \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats" by (rule rwf_Since.hyps(6))
  note core = wf_sinceD_core[OF wf]
  have sm: "sats_maximal proj (oooverdicts \<pi> \<alpha>) sats" by (rule wf_sinceD_sats[OF wf])
  from core[unfolded wf_temporal_gc_Past_unfold] have a1: "attrs (1::2) = fv_tra \<alpha>"
    and a2: "attrs (2::2) = fv_tra \<beta>" by blast+
  have d1: "set_of (dn 1) = compl_set \<pi> \<alpha>" and d2: "set_of (dn 2) = compl_set \<pi> \<beta>"
    using wf_temporal_shapeD_dn[OF wf_sinceD_shape[OF wf]] by blast+
  have obsref: "obs_reflects \<pi> obs" and wfobs: "wf_obs_seq obs"
    using wf_temporal_shapeD_obs[OF wf_sinceD_shape[OF wf]] by blast+
  obtain outs\<^sub>\<alpha> M\<^sub>\<alpha>' where cs1: "step M\<^sub>\<alpha> ev = (outs\<^sub>\<alpha>, M\<^sub>\<alpha>')" by fastforce
  obtain outs\<^sub>\<beta> M\<^sub>\<beta>' where cs2: "step M\<^sub>\<beta> ev = (outs\<^sub>\<beta>, M\<^sub>\<beta>')" by fastforce
  define rel where "rel = map (oi (2::2)) outs\<^sub>\<beta> @ map (oi (1::2)) outs\<^sub>\<alpha>"
  define ins where "ins = ii ev @ rel"
  obtain o' op' where os: "steps (since_op dn proj I obs attrs back_index sats) ins = (o', op')"
    by fastforce
  have unf: "step M ev = (o', comp_op (\<lambda>k. if k = 1 then M\<^sub>\<alpha>' else M\<^sub>\<beta>') op')"
    unfolding Meq
    using step_comp_op_2[of M\<^sub>\<alpha> M\<^sub>\<beta> "since_op dn proj I obs attrs back_index sats" ev]
      cs1 cs2 os[unfolded ins_def rel_def]
    by (simp add: split_beta steps_append)
  have outeq: "out = o'" and M'eq: "M' = comp_op (\<lambda>k. if k = 1 then M\<^sub>\<alpha>' else M\<^sub>\<beta>') op'"
    using rwf_Since.prems(2) unf by simp_all
  from rwf_Since.hyps(3)[OF rwf_Since.prems(1) cs1]
  have wf\<alpha>: "wf_state \<pi>' M\<^sub>\<alpha>' \<alpha>" and ok\<alpha>: "step_ok \<pi> \<pi>' outs\<^sub>\<alpha> \<alpha>" by simp_all
  from rwf_Since.hyps(5)[OF rwf_Since.prems(1) cs2]
  have wf\<beta>: "wf_state \<pi>' M\<^sub>\<beta>' \<beta>" and ok\<beta>: "step_ok \<pi> \<pi>' outs\<^sub>\<beta> \<beta>" by simp_all
  from ok\<alpha> have cv1: "{(v, i). oVal i v \<in> set outs\<^sub>\<alpha>} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>"
    and cc1: "announced outs\<^sub>\<alpha> = compl_set \<pi>' \<alpha> - compl_set \<pi> \<alpha>"
    and cl1: "valid_outputs (compl_set \<pi> \<alpha>) (length (fv_tra \<alpha>)) outs\<^sub>\<alpha>"
    unfolding step_ok_def by auto
  from ok\<beta> have cv2: "{(v, i). oVal i v \<in> set outs\<^sub>\<beta>} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
    and cc2: "announced outs\<^sub>\<beta> = compl_set \<pi>' \<beta> - compl_set \<pi> \<beta>"
    and cl2: "valid_outputs (compl_set \<pi> \<beta>) (length (fv_tra \<beta>)) outs\<^sub>\<beta>"
    unfolding step_ok_def by auto
  have mono1: "oooverdicts \<pi> \<alpha> \<subseteq> oooverdicts \<pi>' \<alpha>" by (rule oooverdicts_mono[OF rwf_Since.prems(1)])
  have mono2: "oooverdicts \<pi> \<beta> \<subseteq> oooverdicts \<pi>' \<beta>" by (rule oooverdicts_mono[OF rwf_Since.prems(1)])
  text \<open>The broadcast segment carries no verdict, so the merged stream's per-channel content is
    still exactly the two children's batches.\<close>
  have merge1: "{(v, i). Val (1::2) i v \<in> set ins} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>"
    unfolding ins_def rel_def cv1[symmetric]
    by (auto simp: ii_no_Val Val_in_map_roi Val_in_roi_image)
  have merge2: "{(v, i). Val (2::2) i v \<in> set ins} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
    unfolding ins_def rel_def cv2[symmetric]
    by (auto simp: ii_no_Val Val_in_map_roi Val_in_roi_image)
  have legal2: "valid_inputs dn attrs (map (oi (2::2)) outs\<^sub>\<beta>)"
    by (rule valid_inputs_map_oi) (use cl2 d2 a2 in simp)
  have legal1: "valid_inputs (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>)) attrs
                  (map (oi (1::2)) outs\<^sub>\<alpha>)"
  proof (rule valid_inputs_map_oi)
    have "set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 1) = set_of (dn 1)"
      by (rule set_of_final_dn_map_oi_other) simp
    thus "valid_outputs (set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 1)) (length (attrs 1))
            outs\<^sub>\<alpha>" using cl1 d1 a1 by simp
  qed
  have legalrel: "valid_inputs dn attrs rel"
    unfolding rel_def by (rule valid_inputs_append[OF legal2 legal1])
  have legalrel': "valid_inputs (final_dn dn (ii ev)) attrs rel"
    unfolding final_dn_ii by (rule legalrel)
  have legal: "valid_inputs dn attrs ins"
    unfolding ins_def by (rule valid_inputs_append[OF valid_inputs_ii legalrel'])
  have dnfin: "final_dn dn ins = final_dn dn rel"
    unfolding ins_def by (simp add: final_dn_append final_dn_ii)
  have fsplit: "final_dn dn ins
              = final_dn (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>)) (map (oi (1::2)) outs\<^sub>\<alpha>)"
    unfolding dnfin rel_def by (rule final_dn_append)
  have fin1: "set_of (final_dn dn ins 1) = compl_set \<pi>' \<alpha>"
  proof -
    have "set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 1) = set_of (dn 1)"
      by (rule set_of_final_dn_map_oi_other) simp
    thus ?thesis unfolding fsplit set_of_final_dn_map_oi_same
      using d1 cc1 compl_set_mono[OF rwf_Since.prems(1), of \<alpha>] by blast
  qed
  have fin2: "set_of (final_dn dn ins 2) = compl_set \<pi>' \<beta>"
  proof -
    have "set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 2) = set_of (dn 2) \<union> announced outs\<^sub>\<beta>"
      by (rule set_of_final_dn_map_oi_same)
    moreover have "set_of (final_dn (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>))
                             (map (oi (1::2)) outs\<^sub>\<alpha>) 2)
                 = set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 2)"
      by (rule set_of_final_dn_map_oi_other) simp
    ultimately show ?thesis unfolding fsplit
      using d2 cc2 compl_set_mono[OF rwf_Since.prems(1), of \<beta>] by blast
  qed
  text \<open>Everything the relayed segment can push below a floor is a DECIDED time-point of the new
    trace: it either already sat in a completed set, which is contained in
    \<^const>\<open>dset\<close>, or the child just announced it, and an announcement is a completion
    delta.  That containment is the whole hypothesis \<open>valid_ts_no_TS\<close> needs.\<close>
  have dsub: "dset \<pi> \<subseteq> dset \<pi>'" by (rule extends_dset_mono[OF rwf_Since.prems(1)])
  have dnsub: "set_of (dn k) \<subseteq> dset \<pi>'" for k :: 2
  proof (cases "k = 1")
    case True
    show ?thesis unfolding True d1 using compl_set_subset_dset[of \<pi> \<alpha>] dsub by blast
  next
    case False
    hence k2: "k = 2" by (rule not1_2_eq_2)
    show ?thesis unfolding k2 d2 using compl_set_subset_dset[of \<pi> \<beta>] dsub by blast
  qed
  have nts: "\<forall>y \<in> set rel. \<not> is_TS y"
    unfolding rel_def by (auto simp: not_is_TS_oi)
  have relCmp: "{lo ..< hi} \<subseteq> dset \<pi>'" if m: "Cmp k lo hi \<in> set rel" for k lo hi
  proof -
    have ann1: "announced outs\<^sub>\<alpha> \<subseteq> dset \<pi>'"
      using cc1 compl_set_subset_dset[of \<pi>' \<alpha>] by blast
    have ann2: "announced outs\<^sub>\<beta> \<subseteq> dset \<pi>'"
      using cc2 compl_set_subset_dset[of \<pi>' \<beta>] by blast
    from m[unfolded rel_def]
    have "Cmp k lo hi \<in> set (map (oi (2::2)) outs\<^sub>\<beta>)
        \<or> Cmp k lo hi \<in> set (map (oi (1::2)) outs\<^sub>\<alpha>)" by auto
    thus ?thesis
    proof
      assume "Cmp k lo hi \<in> set (map (oi (2::2)) outs\<^sub>\<beta>)"
      hence "{lo ..< hi} \<subseteq> announced outs\<^sub>\<beta>" by (rule Cmp_in_map_roi_announced)
      thus ?thesis using ann2 by blast
    next
      assume "Cmp k lo hi \<in> set (map (oi (1::2)) outs\<^sub>\<alpha>)"
      hence "{lo ..< hi} \<subseteq> announced outs\<^sub>\<alpha>" by (rule Cmp_in_map_roi_announced)
      thus ?thesis using ann1 by blast
    qed
  qed
  text \<open>\<^bold>\<open>The three new obligations, together.\<close>  They travel as a group because
    they depend on the same case split, and because the observation sequence the first two speak
    about is the one the first has to be read against: on a timestamp the batch ends with the
    INSERTED sequence, and it is that sequence which must reflect \<open>\<pi>'\<close> and carry the
    literals the relayed claims demand.  \<^const>\<open>pinned_ins\<close> is the third, and it is the
    one \<^const>\<open>valid_ts\<close> does NOT imply: a completed time-point must be DATED, or a
    later timestamp could release a verdict inside a set this operator has already announced.  It
    is discharged from exactly the same facts, plus \<open>wf_temporal_shape_pinned\<close> for the head of a
    timestamp batch.\<close>
  have key: "obs_reflects \<pi>' (obs_after obs ins) \<and> valid_ts obs ins
           \<and> pinned_ins dn obs ins"
  proof (cases ev)
    case (pVal p j0 w)
    have ext': "extends (pVal p j0 w) \<pi> \<pi>'" using rwf_Since.prems(1) unfolding pVal .
    have tauc: "\<And>j. r\<tau> \<pi>' j = r\<tau> \<pi> j" using ext' unfolding extends_def by simp
    have len: "rlength \<pi> \<le> rlength \<pi>'" using ext' unfolding extends_def by simp
    have refl2: "obs_reflects \<pi>' obs"
      using obsref
      unfolding obs_reflects_def tauc lower_tau_cong[OF tauc] upper_tau_cong[OF tauc len] .
    have inse: "ins = rel" unfolding ins_def pVal by simp
    have oaf: "obs_after obs ins = obs" unfolding inse by (rule obs_after_no_TS[OF nts])
    have vt: "valid_ts obs ins"
      unfolding inse by (rule valid_ts_no_TS[OF refl2 relCmp nts])
    have pin: "pinned_ins dn obs ins"
      unfolding inse by (rule pinned_ins_no_TS[OF refl2 dnsub relCmp nts])
    show ?thesis unfolding oaf using refl2 vt pin by blast
  next
    case (pTS i t)
    have ext': "extends (pTS i t) \<pi> \<pi>'" using rwf_Since.prems(1) unfolding pTS .
    have tau: "\<And>j. r\<tau> \<pi>' j = (if j = i then Some t else r\<tau> \<pi> j)"
      using ext' unfolding extends_def by simp
    have vnone: "r\<tau> \<pi> i = None" using ext' unfolding extends_def by simp
    have len: "rlength \<pi> \<le> rlength \<pi>'" using ext' unfolding extends_def by simp
    have refl2: "obs_reflects \<pi>' (insert_into_obsseq i t obs)"
      by (rule obs_reflects_TS[OF obsref wfobs tau vnone len])
    have cond: "(\<forall>u. obs ! (find_index_obs i compare_tp obs) \<noteq> Literal i u)
              \<and> fst (to_ts_range (obs ! (find_index_obs i compare_tp obs))) \<le> t
              \<and> enat t \<le> snd (to_ts_range (obs ! (find_index_obs i compare_tp obs)))"
      by (rule obs_reflects_TS_conditions[OF obsref wfobs tau vnone len])
    have inse: "ins = TS i t # rel" unfolding ins_def pTS by simp
    have oaf: "obs_after obs ins = insert_into_obsseq i t obs"
      unfolding inse by (simp add: obs_after_no_TS[OF nts])
    text \<open>The timestamp lands at or above the joint floor, because it lands at a time-point the
      trace has not decided and the floor is below every decided one.\<close>
    have notd: "i \<notin> dset \<pi>"
    proof
      assume "i \<in> dset \<pi>"
      hence "r\<tau> \<pi> i \<noteq> None" by (rule dset_complete_has_ts)
      thus False using vnone by simp
    qed
    have nc1: "\<not> covered (dn 1) i"
    proof
      assume "covered (dn 1) i"
      hence "i \<in> compl_set \<pi> \<alpha>" using d1 unfolding covered_def by simp
      hence "i \<in> dset \<pi>" using compl_set_subset_dset by blast
      thus False using notd by simp
    qed
    have vtrel: "valid_ts (insert_into_obsseq i t obs) rel"
      by (rule valid_ts_no_TS[OF refl2 relCmp nts])
    have vt: "valid_ts obs ins"
      unfolding inse using cond vtrel by simp
    have pinrel: "pinned_ins dn (insert_into_obsseq i t obs) rel"
      by (rule pinned_ins_no_TS[OF refl2 dnsub relCmp nts])
    have pin: "pinned_ins dn obs ins"
      unfolding inse using wf_temporal_shape_pinned[OF wf_sinceD_shape[OF wf]] pinrel by simp
    show ?thesis unfolding oaf using refl2 vt pin by blast
  next
    case (pCmp lo hi)
    have ext': "extends (pCmp lo hi) \<pi> \<pi>'" using rwf_Since.prems(1) unfolding pCmp .
    have tauc: "\<And>j. r\<tau> \<pi>' j = r\<tau> \<pi> j" using ext' unfolding extends_def by simp
    have len: "rlength \<pi> \<le> rlength \<pi>'" using ext' unfolding extends_def by simp
    have refl2: "obs_reflects \<pi>' obs"
      using obsref
      unfolding obs_reflects_def tauc lower_tau_cong[OF tauc] upper_tau_cong[OF tauc len] .
    have inse: "ins = rel" unfolding ins_def pCmp by simp
    have oaf: "obs_after obs ins = obs" unfolding inse by (rule obs_after_no_TS[OF nts])
    have vt: "valid_ts obs ins"
      unfolding inse by (rule valid_ts_no_TS[OF refl2 relCmp nts])
    have pin: "pinned_ins dn obs ins"
      unfolding inse by (rule pinned_ins_no_TS[OF refl2 dnsub relCmp nts])
    show ?thesis unfolding oaf using refl2 vt pin by blast
  qed
  have obsref': "obs_reflects \<pi>' (obs_after obs ins)" using key by blast
  have legalts: "valid_ts obs ins" using key by blast
  have pin: "pinned_ins dn obs ins" using key by blast
  text \<open>Preservation.  The batch theorem delivers the state, the core invariant at the new
    frontier and the maximality conjunct in one go; the two channel batches complete the children's
    verdict sets, which is what turns its operator-level arguments into specification sets.\<close>
  note batch = since_op_steps[OF conjI[OF core sm] legal legalts os wf_temporal_shape_compl[OF wf_sinceD_shape[OF wf]] pin
                               wf_temporal_shape_complS[OF wf_sinceD_shape[OF wf]] wfobs]
  from batch obtain bi' ss' where
        opeq: "op' = since_op (final_dn dn ins) proj I (obs_after obs ins) attrs bi' ss'"
    and core': "wf_temporal_gc Temporal.Past (min (hull_of (final_dn dn ins 1)) (hull_of (final_dn dn ins 2)) - 1)
                  (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1::2) i v \<in> set ins})
                  (oooverdicts \<pi> \<beta> \<union> {(v, i). Val (2::2) i v \<in> set ins})
                  \<alpha> \<beta> proj I
                  (obs_after obs ins) attrs bi' ss'"
    and smf: "sats_maximal proj (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1::2) i v \<in> set ins}) ss'"
    by blast
  have A: "oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1::2) i v \<in> set ins} = oooverdicts \<pi>' \<alpha>"
    unfolding merge1 using mono1 by blast
  have B: "oooverdicts \<pi> \<beta> \<union> {(v, i). Val (2::2) i v \<in> set ins} = oooverdicts \<pi>' \<beta>"
    unfolding merge2 using mono2 by blast
  have core'': "wf_temporal_gc Temporal.Past (min (hull_of (final_dn dn ins 1)) (hull_of (final_dn dn ins 2)) - 1)
                  (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)
                  \<alpha> \<beta> proj I
                  (obs_after obs ins) attrs bi' ss'"
    using core' unfolding A B .
  have wfobs': "wf_obs_seq (obs_after obs ins)" by (rule wf_obs_seq_obs_after[OF legalts wfobs])
  have smf': "sats_maximal proj (oooverdicts \<pi>' \<alpha>) ss'" using smf unfolding A .
  have wf': "wf_since \<pi>' \<alpha> \<beta> (final_dn dn ins) proj I (obs_after obs ins) attrs bi' ss'"
    unfolding wf_since_def wf_temporal_shape_def
    using core'' fin1 fin2 wf_temporal_shapeD_fv[OF wf_sinceD_shape[OF wf]] obsref' wfobs' smf' by blast
  show ?case
  proof (intro conjI)
    show "wf_state \<pi>' M' (Since \<alpha> I \<beta>)"
      unfolding M'eq opeq by (rule wf_state.rwf_Since[OF refl wf\<alpha> wf\<beta> wf'])
    show "step_ok \<pi> \<pi>' out (Since \<alpha> I \<beta>)"
      unfolding outeq
      by (rule since_op_step_ok[OF wf os legal legalts merge1 merge2 mono1 mono2
                                    pin fin1 fin2 obsref'])
  qed
next
  case (rwf_Until M M\<^sub>\<alpha> M\<^sub>\<beta> dn proj I obs attrs back_index sats \<pi> \<alpha> \<beta>)
  text \<open>Line for line the case above, and deliberately so: nothing in the WIRE knows which
    temporal direction the operator reads.  The batch, the three obligations of \<open>key\<close>
    (\<^const>\<open>valid_ts\<close>, \<open>refl'\<close> and \<^const>\<open>pinned_ins\<close>) and the three
    merged-stream side conditions are settled by the identical argument, because all of them speak
    about the token stream and the completed sets rather than about the window.

    One conjunct of the invariant is new, and it is re-established from the SAME merge equation
    that turns the operator's verdict arguments into specification sets.  Finiteness of the
    \<open>\<alpha>\<close>-verdicts survives because a batch is a list, so it contributes finitely many
    pairs.\<close>
  have Meq: "M = comp_op (\<lambda>k. if k = (1 :: 2) then M\<^sub>\<alpha> else M\<^sub>\<beta>)
                   (until_op dn proj I obs attrs back_index sats)"
    by (rule rwf_Until.hyps(1))
  have wf: "wf_until \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats" by (rule rwf_Until.hyps(6))
  note core = wf_untilD_core[OF wf]
  have sm: "sats_maximal_fut proj (oooverdicts \<pi> \<alpha>) sats" by (rule wf_untilD_sats[OF wf])
  have fin: "finite (oooverdicts \<pi> \<alpha>)" by (rule wf_untilD_fin[OF wf])
  from core[unfolded wf_temporal_gc_Future_unfold] have a1: "attrs (1::2) = fv_tra \<alpha>"
    and a2: "attrs (2::2) = fv_tra \<beta>" by blast+
  have d1: "set_of (dn 1) = compl_set \<pi> \<alpha>" and d2: "set_of (dn 2) = compl_set \<pi> \<beta>"
    using wf_temporal_shapeD_dn[OF wf_untilD_shape[OF wf]] by blast+
  have obsref: "obs_reflects \<pi> obs" and wfobs: "wf_obs_seq obs"
    using wf_temporal_shapeD_obs[OF wf_untilD_shape[OF wf]] by blast+
  obtain outs\<^sub>\<alpha> M\<^sub>\<alpha>' where cs1: "step M\<^sub>\<alpha> ev = (outs\<^sub>\<alpha>, M\<^sub>\<alpha>')" by fastforce
  obtain outs\<^sub>\<beta> M\<^sub>\<beta>' where cs2: "step M\<^sub>\<beta> ev = (outs\<^sub>\<beta>, M\<^sub>\<beta>')" by fastforce
  define rel where "rel = map (oi (2::2)) outs\<^sub>\<beta> @ map (oi (1::2)) outs\<^sub>\<alpha>"
  define ins where "ins = ii ev @ rel"
  obtain o' op' where os: "steps (until_op dn proj I obs attrs back_index sats) ins = (o', op')"
    by fastforce
  have unf: "step M ev = (o', comp_op (\<lambda>k. if k = 1 then M\<^sub>\<alpha>' else M\<^sub>\<beta>') op')"
    unfolding Meq
    using step_comp_op_2[of M\<^sub>\<alpha> M\<^sub>\<beta> "until_op dn proj I obs attrs back_index sats" ev]
      cs1 cs2 os[unfolded ins_def rel_def]
    by (simp add: split_beta steps_append)
  have outeq: "out = o'" and M'eq: "M' = comp_op (\<lambda>k. if k = 1 then M\<^sub>\<alpha>' else M\<^sub>\<beta>') op'"
    using rwf_Until.prems(2) unf by simp_all
  from rwf_Until.hyps(3)[OF rwf_Until.prems(1) cs1]
  have wf\<alpha>: "wf_state \<pi>' M\<^sub>\<alpha>' \<alpha>" and ok\<alpha>: "step_ok \<pi> \<pi>' outs\<^sub>\<alpha> \<alpha>" by simp_all
  from rwf_Until.hyps(5)[OF rwf_Until.prems(1) cs2]
  have wf\<beta>: "wf_state \<pi>' M\<^sub>\<beta>' \<beta>" and ok\<beta>: "step_ok \<pi> \<pi>' outs\<^sub>\<beta> \<beta>" by simp_all
  from ok\<alpha> have cv1: "{(v, i). oVal i v \<in> set outs\<^sub>\<alpha>} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>"
    and cc1: "announced outs\<^sub>\<alpha> = compl_set \<pi>' \<alpha> - compl_set \<pi> \<alpha>"
    and cl1: "valid_outputs (compl_set \<pi> \<alpha>) (length (fv_tra \<alpha>)) outs\<^sub>\<alpha>"
    unfolding step_ok_def by auto
  from ok\<beta> have cv2: "{(v, i). oVal i v \<in> set outs\<^sub>\<beta>} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
    and cc2: "announced outs\<^sub>\<beta> = compl_set \<pi>' \<beta> - compl_set \<pi> \<beta>"
    and cl2: "valid_outputs (compl_set \<pi> \<beta>) (length (fv_tra \<beta>)) outs\<^sub>\<beta>"
    unfolding step_ok_def by auto
  have mono1: "oooverdicts \<pi> \<alpha> \<subseteq> oooverdicts \<pi>' \<alpha>" by (rule oooverdicts_mono[OF rwf_Until.prems(1)])
  have mono2: "oooverdicts \<pi> \<beta> \<subseteq> oooverdicts \<pi>' \<beta>" by (rule oooverdicts_mono[OF rwf_Until.prems(1)])
  have merge1: "{(v, i). Val (1::2) i v \<in> set ins} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>"
    unfolding ins_def rel_def cv1[symmetric]
    by (auto simp: ii_no_Val Val_in_map_roi Val_in_roi_image)
  have merge2: "{(v, i). Val (2::2) i v \<in> set ins} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
    unfolding ins_def rel_def cv2[symmetric]
    by (auto simp: ii_no_Val Val_in_map_roi Val_in_roi_image)
  have legal2: "valid_inputs dn attrs (map (oi (2::2)) outs\<^sub>\<beta>)"
    by (rule valid_inputs_map_oi) (use cl2 d2 a2 in simp)
  have legal1: "valid_inputs (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>)) attrs
                  (map (oi (1::2)) outs\<^sub>\<alpha>)"
  proof (rule valid_inputs_map_oi)
    have "set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 1) = set_of (dn 1)"
      by (rule set_of_final_dn_map_oi_other) simp
    thus "valid_outputs (set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 1)) (length (attrs 1))
            outs\<^sub>\<alpha>" using cl1 d1 a1 by simp
  qed
  have legalrel: "valid_inputs dn attrs rel"
    unfolding rel_def by (rule valid_inputs_append[OF legal2 legal1])
  have legalrel': "valid_inputs (final_dn dn (ii ev)) attrs rel"
    unfolding final_dn_ii by (rule legalrel)
  have legal: "valid_inputs dn attrs ins"
    unfolding ins_def by (rule valid_inputs_append[OF valid_inputs_ii legalrel'])
  have dnfin: "final_dn dn ins = final_dn dn rel"
    unfolding ins_def by (simp add: final_dn_append final_dn_ii)
  have fsplit: "final_dn dn ins
              = final_dn (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>)) (map (oi (1::2)) outs\<^sub>\<alpha>)"
    unfolding dnfin rel_def by (rule final_dn_append)
  have fin1: "set_of (final_dn dn ins 1) = compl_set \<pi>' \<alpha>"
  proof -
    have "set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 1) = set_of (dn 1)"
      by (rule set_of_final_dn_map_oi_other) simp
    thus ?thesis unfolding fsplit set_of_final_dn_map_oi_same
      using d1 cc1 compl_set_mono[OF rwf_Until.prems(1), of \<alpha>] by blast
  qed
  have fin2: "set_of (final_dn dn ins 2) = compl_set \<pi>' \<beta>"
  proof -
    have "set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 2) = set_of (dn 2) \<union> announced outs\<^sub>\<beta>"
      by (rule set_of_final_dn_map_oi_same)
    moreover have "set_of (final_dn (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>))
                             (map (oi (1::2)) outs\<^sub>\<alpha>) 2)
                 = set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 2)"
      by (rule set_of_final_dn_map_oi_other) simp
    ultimately show ?thesis unfolding fsplit
      using d2 cc2 compl_set_mono[OF rwf_Until.prems(1), of \<beta>] by blast
  qed
  have dsub: "dset \<pi> \<subseteq> dset \<pi>'" by (rule extends_dset_mono[OF rwf_Until.prems(1)])
  have dnsub: "set_of (dn k) \<subseteq> dset \<pi>'" for k :: 2
  proof (cases "k = 1")
    case True
    show ?thesis unfolding True d1 using compl_set_subset_dset[of \<pi> \<alpha>] dsub by blast
  next
    case False
    hence k2: "k = 2" by (rule not1_2_eq_2)
    show ?thesis unfolding k2 d2 using compl_set_subset_dset[of \<pi> \<beta>] dsub by blast
  qed
  have nts: "\<forall>y \<in> set rel. \<not> is_TS y"
    unfolding rel_def by (auto simp: not_is_TS_oi)
  have relCmp: "{lo ..< hi} \<subseteq> dset \<pi>'" if m: "Cmp k lo hi \<in> set rel" for k lo hi
  proof -
    have ann1: "announced outs\<^sub>\<alpha> \<subseteq> dset \<pi>'"
      using cc1 compl_set_subset_dset[of \<pi>' \<alpha>] by blast
    have ann2: "announced outs\<^sub>\<beta> \<subseteq> dset \<pi>'"
      using cc2 compl_set_subset_dset[of \<pi>' \<beta>] by blast
    from m[unfolded rel_def]
    have "Cmp k lo hi \<in> set (map (oi (2::2)) outs\<^sub>\<beta>)
        \<or> Cmp k lo hi \<in> set (map (oi (1::2)) outs\<^sub>\<alpha>)" by auto
    thus ?thesis
    proof
      assume "Cmp k lo hi \<in> set (map (oi (2::2)) outs\<^sub>\<beta>)"
      hence "{lo ..< hi} \<subseteq> announced outs\<^sub>\<beta>" by (rule Cmp_in_map_roi_announced)
      thus ?thesis using ann2 by blast
    next
      assume "Cmp k lo hi \<in> set (map (oi (1::2)) outs\<^sub>\<alpha>)"
      hence "{lo ..< hi} \<subseteq> announced outs\<^sub>\<alpha>" by (rule Cmp_in_map_roi_announced)
      thus ?thesis using ann1 by blast
    qed
  qed
  text \<open>\<^bold>\<open>The same three obligations as the Past case, and by the same argument.\<close>
    \<^const>\<open>pinned_ins\<close> is the one the Future batch theorem newly asks for, and neither the
    direction of the window nor the shape of the claim enters its proof: it says a DECIDED
    time-point is DATED, which is a statement about the completed sets and the observation
    sequence.  So the two no-timestamp branches are \<open>pinned_ins_no_TS\<close> off the facts
    \<open>valid_ts_no_TS\<close> already consumes, and the timestamp branch is
    \<open>wf_temporal_shape_pinned\<close> for the head plus the relayed tail.\<close>
  have key: "obs_reflects \<pi>' (obs_after obs ins) \<and> valid_ts obs ins
           \<and> pinned_ins dn obs ins"
  proof (cases ev)
    case (pVal p j0 w)
    have ext': "extends (pVal p j0 w) \<pi> \<pi>'" using rwf_Until.prems(1) unfolding pVal .
    have tauc: "\<And>j. r\<tau> \<pi>' j = r\<tau> \<pi> j" using ext' unfolding extends_def by simp
    have len: "rlength \<pi> \<le> rlength \<pi>'" using ext' unfolding extends_def by simp
    have refl2: "obs_reflects \<pi>' obs"
      using obsref
      unfolding obs_reflects_def tauc lower_tau_cong[OF tauc] upper_tau_cong[OF tauc len] .
    have inse: "ins = rel" unfolding ins_def pVal by simp
    have oaf: "obs_after obs ins = obs" unfolding inse by (rule obs_after_no_TS[OF nts])
    have vt: "valid_ts obs ins"
      unfolding inse by (rule valid_ts_no_TS[OF refl2 relCmp nts])
    have pin: "pinned_ins dn obs ins"
      unfolding inse by (rule pinned_ins_no_TS[OF refl2 dnsub relCmp nts])
    show ?thesis unfolding oaf using refl2 vt pin by blast
  next
    case (pTS i t)
    have ext': "extends (pTS i t) \<pi> \<pi>'" using rwf_Until.prems(1) unfolding pTS .
    have tau: "\<And>j. r\<tau> \<pi>' j = (if j = i then Some t else r\<tau> \<pi> j)"
      using ext' unfolding extends_def by simp
    have vnone: "r\<tau> \<pi> i = None" using ext' unfolding extends_def by simp
    have len: "rlength \<pi> \<le> rlength \<pi>'" using ext' unfolding extends_def by simp
    have refl2: "obs_reflects \<pi>' (insert_into_obsseq i t obs)"
      by (rule obs_reflects_TS[OF obsref wfobs tau vnone len])
    have cond: "(\<forall>u. obs ! (find_index_obs i compare_tp obs) \<noteq> Literal i u)
              \<and> fst (to_ts_range (obs ! (find_index_obs i compare_tp obs))) \<le> t
              \<and> enat t \<le> snd (to_ts_range (obs ! (find_index_obs i compare_tp obs)))"
      by (rule obs_reflects_TS_conditions[OF obsref wfobs tau vnone len])
    have inse: "ins = TS i t # rel" unfolding ins_def pTS by simp
    have oaf: "obs_after obs ins = insert_into_obsseq i t obs"
      unfolding inse by (simp add: obs_after_no_TS[OF nts])
    have notd: "i \<notin> dset \<pi>"
    proof
      assume "i \<in> dset \<pi>"
      hence "r\<tau> \<pi> i \<noteq> None" by (rule dset_complete_has_ts)
      thus False using vnone by simp
    qed
    have nc1: "\<not> covered (dn 1) i"
    proof
      assume "covered (dn 1) i"
      hence "i \<in> compl_set \<pi> \<alpha>" using d1 unfolding covered_def by simp
      hence "i \<in> dset \<pi>" using compl_set_subset_dset by blast
      thus False using notd by simp
    qed
    have vtrel: "valid_ts (insert_into_obsseq i t obs) rel"
      by (rule valid_ts_no_TS[OF refl2 relCmp nts])
    have vt: "valid_ts obs ins"
      unfolding inse using cond vtrel by simp
    have pinrel: "pinned_ins dn (insert_into_obsseq i t obs) rel"
      by (rule pinned_ins_no_TS[OF refl2 dnsub relCmp nts])
    have pin: "pinned_ins dn obs ins"
      unfolding inse using wf_temporal_shape_pinned[OF wf_untilD_shape[OF wf]] pinrel by simp
    show ?thesis unfolding oaf using refl2 vt pin by blast
  next
    case (pCmp lo hi)
    have ext': "extends (pCmp lo hi) \<pi> \<pi>'" using rwf_Until.prems(1) unfolding pCmp .
    have tauc: "\<And>j. r\<tau> \<pi>' j = r\<tau> \<pi> j" using ext' unfolding extends_def by simp
    have len: "rlength \<pi> \<le> rlength \<pi>'" using ext' unfolding extends_def by simp
    have refl2: "obs_reflects \<pi>' obs"
      using obsref
      unfolding obs_reflects_def tauc lower_tau_cong[OF tauc] upper_tau_cong[OF tauc len] .
    have inse: "ins = rel" unfolding ins_def pCmp by simp
    have oaf: "obs_after obs ins = obs" unfolding inse by (rule obs_after_no_TS[OF nts])
    have vt: "valid_ts obs ins"
      unfolding inse by (rule valid_ts_no_TS[OF refl2 relCmp nts])
    have pin: "pinned_ins dn obs ins"
      unfolding inse by (rule pinned_ins_no_TS[OF refl2 dnsub relCmp nts])
    show ?thesis unfolding oaf using refl2 vt pin by blast
  qed
  have obsref': "obs_reflects \<pi>' (obs_after obs ins)" using key by blast
  have legalts: "valid_ts obs ins" using key by blast
  have pin: "pinned_ins dn obs ins" using key by blast
  have len\<beta>: "\<forall>(w, j) \<in> oooverdicts \<pi> \<beta>. length w = length (attrs 2)"
  proof (intro ballI, clarify)
    fix w j assume "(w, j) \<in> oooverdicts \<pi> \<beta>"
    hence "length w = length (fv_tra \<beta>)" by (rule oooverdicts_length)
    thus "length w = length (attrs 2)" unfolding a2 .
  qed
  note batch = until_op_steps[OF conjI[OF core sm] legal legalts os
                                  wf_temporal_shape_compl[OF wf_untilD_shape[OF wf]] len\<beta> fin pin wf_temporal_shape_complS[OF wf_untilD_shape[OF wf]] wfobs]
  from batch obtain bi' ss' where
        opeq: "op' = until_op (final_dn dn ins) proj I (obs_after obs ins) attrs bi' ss'"
    and core': "wf_temporal_gc Temporal.Future (wm_until_op I (obs_after obs ins)
                    (min (hull_of (final_dn dn ins 1)) (hull_of (final_dn dn ins 2))) - 1)
                  (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1::2) i v \<in> set ins})
                  (oooverdicts \<pi> \<beta> \<union> {(v, i). Val (2::2) i v \<in> set ins})
                  \<alpha> \<beta> proj I
                  (obs_after obs ins) attrs bi' ss'"
    and smf: "sats_maximal_fut proj (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1::2) i v \<in> set ins}) ss'"
    by blast
  have A: "oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1::2) i v \<in> set ins} = oooverdicts \<pi>' \<alpha>"
    unfolding merge1 using mono1 by blast
  have B: "oooverdicts \<pi> \<beta> \<union> {(v, i). Val (2::2) i v \<in> set ins} = oooverdicts \<pi>' \<beta>"
    unfolding merge2 using mono2 by blast
  have core'': "wf_temporal_gc Temporal.Future (wm_until_op I (obs_after obs ins)
                    (min (hull_of (final_dn dn ins 1)) (hull_of (final_dn dn ins 2))) - 1)
                  (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)
                  \<alpha> \<beta> proj I
                  (obs_after obs ins) attrs bi' ss'"
    using core' unfolding A B .
  have wfobs': "wf_obs_seq (obs_after obs ins)" by (rule wf_obs_seq_obs_after[OF legalts wfobs])
  have smf': "sats_maximal_fut proj (oooverdicts \<pi>' \<alpha>) ss'" using smf unfolding A .
  have fin': "finite (oooverdicts \<pi>' \<alpha>)"
  proof -
    have "finite (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1::2) i v \<in> set ins})"
      by (rule finite_UnI[OF fin finite_input_Val_pairs])
    thus ?thesis unfolding A .
  qed
  have wf': "wf_until \<pi>' \<alpha> \<beta> (final_dn dn ins) proj I (obs_after obs ins) attrs bi' ss'"
    unfolding wf_until_def wf_temporal_shape_def
    using core'' fin1 fin2 wf_temporal_shapeD_fv[OF wf_untilD_shape[OF wf]] obsref' wfobs' smf' fin' by blast
  show ?case
  proof (intro conjI)
    show "wf_state \<pi>' M' (Until \<alpha> I \<beta>)"
      unfolding M'eq opeq by (rule wf_state.rwf_Until[OF refl wf\<alpha> wf\<beta> wf'])
    show "step_ok \<pi> \<pi>' out (Until \<alpha> I \<beta>)"
      unfolding outeq
      by (rule until_op_step_ok[OF wf os legal legalts merge1 merge2 mono1 mono2
                                    pin fin1 fin2 obsref'])
  qed
next
  case (rwf_NegSince M M\<^sub>\<alpha> M\<^sub>\<beta> dn proj I obs attrs back_index sats \<pi> \<alpha> \<beta>)
  text \<open>Structurally the \<open>rwf_Since\<close> case, and deliberately so.  The three places it
    differs all trace back to one fact, that this operator READS its alpha completed set:

    \<^item> the maximality conjunct travels over \<open>absent (set_of (dn 1)) (oooverdicts \<pi> \<alpha>)\<close>
      rather than over the verdict set, so \<open>fin1\<close> is needed to move it to \<open>\<pi>'\<close>;
    \<^item> \<open>neg_since_op_step_ok\<close> takes \<open>fin1\<close> a SECOND time, as its \<open>mergeC\<close>
      hypothesis, because the completed set appears in the specification of
      \<^const>\<open>NegSince\<close> through \<^const>\<open>absent\<close>;
    \<^item> nothing else.  In particular \<open>key\<close> -- the three obligations that made the
      \<open>rwf_Since\<close> case the first non-variant -- is word for word the same, because it is a
      statement about the OBSERVATION sequence and the completed sets, and neither the negation nor
      the emitting claim branch touches that argument.

    What the window clause DID change is which facts leave this case.  The operator now announces,
    so \<^const>\<open>pinned_ins\<close> travels to the batch theorem and \<open>fin2\<close> travels a
    second time as \<open>chann2\<close>: the completion channel reads BOTH children's completed sets,
    whereas the negated verdict channel reads only the alpha one.  Neither is a new burden on the
    wire.  Both were already assembled here for other purposes.\<close>
  have Meq: "M = comp_op (\<lambda>k. if k = (1 :: 2) then M\<^sub>\<alpha> else M\<^sub>\<beta>)
                   (neg_since_op dn proj I obs attrs back_index sats)"
    by (rule rwf_NegSince.hyps(1))
  have wf: "wf_NegSince \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats"
    by (rule rwf_NegSince.hyps(6))
  note core = wf_NegSinceD_core[OF wf]
  have sm: "sats_maximal proj (absent (set_of (dn 1)) (oooverdicts \<pi> \<alpha>)) sats"
    by (rule wf_NegSinceD_sats[OF wf])
  from core[unfolded rwf_negi_gc_unfold] have a1: "attrs (1::2) = fv_tra \<alpha>"
    and a2: "attrs (2::2) = fv_tra \<beta>" by blast+
  have d1: "set_of (dn 1) = compl_set \<pi> \<alpha>" and d2: "set_of (dn 2) = compl_set \<pi> \<beta>"
    using wf_temporal_shapeD_dn[OF wf_NegSinceD_shape[OF wf]] by blast+
  have obsref: "obs_reflects \<pi> obs" and wfobs: "wf_obs_seq obs"
    using wf_temporal_shapeD_obs[OF wf_NegSinceD_shape[OF wf]] by blast+
  obtain outs\<^sub>\<alpha> M\<^sub>\<alpha>' where cs1: "step M\<^sub>\<alpha> ev = (outs\<^sub>\<alpha>, M\<^sub>\<alpha>')" by fastforce
  obtain outs\<^sub>\<beta> M\<^sub>\<beta>' where cs2: "step M\<^sub>\<beta> ev = (outs\<^sub>\<beta>, M\<^sub>\<beta>')" by fastforce
  define rel where "rel = map (oi (2::2)) outs\<^sub>\<beta> @ map (oi (1::2)) outs\<^sub>\<alpha>"
  define ins where "ins = ii ev @ rel"
  obtain o' op' where os: "steps (neg_since_op dn proj I obs attrs back_index sats) ins = (o', op')"
    by fastforce
  have unf: "step M ev = (o', comp_op (\<lambda>k. if k = 1 then M\<^sub>\<alpha>' else M\<^sub>\<beta>') op')"
    unfolding Meq
    using step_comp_op_2[of M\<^sub>\<alpha> M\<^sub>\<beta> "neg_since_op dn proj I obs attrs back_index sats" ev]
      cs1 cs2 os[unfolded ins_def rel_def]
    by (simp add: split_beta steps_append)
  have outeq: "out = o'" and M'eq: "M' = comp_op (\<lambda>k. if k = 1 then M\<^sub>\<alpha>' else M\<^sub>\<beta>') op'"
    using rwf_NegSince.prems(2) unf by simp_all
  from rwf_NegSince.hyps(3)[OF rwf_NegSince.prems(1) cs1]
  have wf\<alpha>: "wf_state \<pi>' M\<^sub>\<alpha>' \<alpha>" and ok\<alpha>: "step_ok \<pi> \<pi>' outs\<^sub>\<alpha> \<alpha>" by simp_all
  from rwf_NegSince.hyps(5)[OF rwf_NegSince.prems(1) cs2]
  have wf\<beta>: "wf_state \<pi>' M\<^sub>\<beta>' \<beta>" and ok\<beta>: "step_ok \<pi> \<pi>' outs\<^sub>\<beta> \<beta>" by simp_all
  from ok\<alpha> have cv1: "{(v, i). oVal i v \<in> set outs\<^sub>\<alpha>} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>"
    and cc1: "announced outs\<^sub>\<alpha> = compl_set \<pi>' \<alpha> - compl_set \<pi> \<alpha>"
    and cl1: "valid_outputs (compl_set \<pi> \<alpha>) (length (fv_tra \<alpha>)) outs\<^sub>\<alpha>"
    unfolding step_ok_def by auto
  from ok\<beta> have cv2: "{(v, i). oVal i v \<in> set outs\<^sub>\<beta>} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
    and cc2: "announced outs\<^sub>\<beta> = compl_set \<pi>' \<beta> - compl_set \<pi> \<beta>"
    and cl2: "valid_outputs (compl_set \<pi> \<beta>) (length (fv_tra \<beta>)) outs\<^sub>\<beta>"
    unfolding step_ok_def by auto
  have mono1: "oooverdicts \<pi> \<alpha> \<subseteq> oooverdicts \<pi>' \<alpha>"
    by (rule oooverdicts_mono[OF rwf_NegSince.prems(1)])
  have mono2: "oooverdicts \<pi> \<beta> \<subseteq> oooverdicts \<pi>' \<beta>"
    by (rule oooverdicts_mono[OF rwf_NegSince.prems(1)])
  have merge1: "{(v, i). Val (1::2) i v \<in> set ins} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>"
    unfolding ins_def rel_def cv1[symmetric]
    by (auto simp: ii_no_Val Val_in_map_roi Val_in_roi_image)
  have merge2: "{(v, i). Val (2::2) i v \<in> set ins} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
    unfolding ins_def rel_def cv2[symmetric]
    by (auto simp: ii_no_Val Val_in_map_roi Val_in_roi_image)
  have legal2: "valid_inputs dn attrs (map (oi (2::2)) outs\<^sub>\<beta>)"
    by (rule valid_inputs_map_oi) (use cl2 d2 a2 in simp)
  have legal1: "valid_inputs (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>)) attrs
                  (map (oi (1::2)) outs\<^sub>\<alpha>)"
  proof (rule valid_inputs_map_oi)
    have "set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 1) = set_of (dn 1)"
      by (rule set_of_final_dn_map_oi_other) simp
    thus "valid_outputs (set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 1)) (length (attrs 1))
            outs\<^sub>\<alpha>" using cl1 d1 a1 by simp
  qed
  have legalrel: "valid_inputs dn attrs rel"
    unfolding rel_def by (rule valid_inputs_append[OF legal2 legal1])
  have legalrel': "valid_inputs (final_dn dn (ii ev)) attrs rel"
    unfolding final_dn_ii by (rule legalrel)
  have legal: "valid_inputs dn attrs ins"
    unfolding ins_def by (rule valid_inputs_append[OF valid_inputs_ii legalrel'])
  have nts: "\<forall>y \<in> set rel. \<not> is_TS y"
    unfolding rel_def by (auto simp: not_is_TS_oi)
  have dnfin: "final_dn dn ins = final_dn dn rel"
    unfolding ins_def by (simp add: final_dn_append final_dn_ii)
  have fsplit: "final_dn dn ins
              = final_dn (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>)) (map (oi (1::2)) outs\<^sub>\<alpha>)"
    unfolding dnfin rel_def by (rule final_dn_append)
  have fin1: "set_of (final_dn dn ins 1) = compl_set \<pi>' \<alpha>"
  proof -
    have "set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 1) = set_of (dn 1)"
      by (rule set_of_final_dn_map_oi_other) simp
    thus ?thesis unfolding fsplit set_of_final_dn_map_oi_same
      using d1 cc1 compl_set_mono[OF rwf_NegSince.prems(1), of \<alpha>] by blast
  qed
  have fin2: "set_of (final_dn dn ins 2) = compl_set \<pi>' \<beta>"
  proof -
    have "set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 2) = set_of (dn 2) \<union> announced outs\<^sub>\<beta>"
      by (rule set_of_final_dn_map_oi_same)
    moreover have "set_of (final_dn (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>))
                             (map (oi (1::2)) outs\<^sub>\<alpha>) 2)
                 = set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 2)"
      by (rule set_of_final_dn_map_oi_other) simp
    ultimately show ?thesis unfolding fsplit
      using d2 cc2 compl_set_mono[OF rwf_NegSince.prems(1), of \<beta>] by blast
  qed
  have dsub: "dset \<pi> \<subseteq> dset \<pi>'" by (rule extends_dset_mono[OF rwf_NegSince.prems(1)])
  have dnsub: "set_of (dn k) \<subseteq> dset \<pi>'" for k :: 2
  proof (cases "k = 1")
    case True
    show ?thesis unfolding True d1 using compl_set_subset_dset[of \<pi> \<alpha>] dsub by blast
  next
    case False
    hence k2: "k = 2" by (rule not1_2_eq_2)
    show ?thesis unfolding k2 d2 using compl_set_subset_dset[of \<pi> \<beta>] dsub by blast
  qed
  have relCmp: "{lo ..< hi} \<subseteq> dset \<pi>'" if m: "Cmp k lo hi \<in> set rel" for k lo hi
  proof -
    have ann1: "announced outs\<^sub>\<alpha> \<subseteq> dset \<pi>'"
      using cc1 compl_set_subset_dset[of \<pi>' \<alpha>] by blast
    have ann2: "announced outs\<^sub>\<beta> \<subseteq> dset \<pi>'"
      using cc2 compl_set_subset_dset[of \<pi>' \<beta>] by blast
    from m[unfolded rel_def]
    have "Cmp k lo hi \<in> set (map (oi (2::2)) outs\<^sub>\<beta>)
        \<or> Cmp k lo hi \<in> set (map (oi (1::2)) outs\<^sub>\<alpha>)" by auto
    thus ?thesis
    proof
      assume "Cmp k lo hi \<in> set (map (oi (2::2)) outs\<^sub>\<beta>)"
      hence "{lo ..< hi} \<subseteq> announced outs\<^sub>\<beta>" by (rule Cmp_in_map_roi_announced)
      thus ?thesis using ann2 by blast
    next
      assume "Cmp k lo hi \<in> set (map (oi (1::2)) outs\<^sub>\<alpha>)"
      hence "{lo ..< hi} \<subseteq> announced outs\<^sub>\<alpha>" by (rule Cmp_in_map_roi_announced)
      thus ?thesis using ann1 by blast
    qed
  qed
  have key: "obs_reflects \<pi>' (obs_after obs ins) \<and> valid_ts obs ins
           \<and> pinned_ins dn obs ins"
  proof (cases ev)
    case (pVal p j0 w)
    have ext': "extends (pVal p j0 w) \<pi> \<pi>'" using rwf_NegSince.prems(1) unfolding pVal .
    have tauc: "\<And>j. r\<tau> \<pi>' j = r\<tau> \<pi> j" using ext' unfolding extends_def by simp
    have len: "rlength \<pi> \<le> rlength \<pi>'" using ext' unfolding extends_def by simp
    have refl2: "obs_reflects \<pi>' obs"
      using obsref
      unfolding obs_reflects_def tauc lower_tau_cong[OF tauc] upper_tau_cong[OF tauc len] .
    have inse: "ins = rel" unfolding ins_def pVal by simp
    have oaf: "obs_after obs ins = obs" unfolding inse by (rule obs_after_no_TS[OF nts])
    have vt: "valid_ts obs ins"
      unfolding inse by (rule valid_ts_no_TS[OF refl2 relCmp nts])
    have pin: "pinned_ins dn obs ins"
      unfolding inse by (rule pinned_ins_no_TS[OF refl2 dnsub relCmp nts])
    show ?thesis unfolding oaf using refl2 vt pin by blast
  next
    case (pTS i t)
    have ext': "extends (pTS i t) \<pi> \<pi>'" using rwf_NegSince.prems(1) unfolding pTS .
    have tau: "\<And>j. r\<tau> \<pi>' j = (if j = i then Some t else r\<tau> \<pi> j)"
      using ext' unfolding extends_def by simp
    have vnone: "r\<tau> \<pi> i = None" using ext' unfolding extends_def by simp
    have len: "rlength \<pi> \<le> rlength \<pi>'" using ext' unfolding extends_def by simp
    have refl2: "obs_reflects \<pi>' (insert_into_obsseq i t obs)"
      by (rule obs_reflects_TS[OF obsref wfobs tau vnone len])
    have cond: "(\<forall>u. obs ! (find_index_obs i compare_tp obs) \<noteq> Literal i u)
              \<and> fst (to_ts_range (obs ! (find_index_obs i compare_tp obs))) \<le> t
              \<and> enat t \<le> snd (to_ts_range (obs ! (find_index_obs i compare_tp obs)))"
      by (rule obs_reflects_TS_conditions[OF obsref wfobs tau vnone len])
    have inse: "ins = TS i t # rel" unfolding ins_def pTS by simp
    have oaf: "obs_after obs ins = insert_into_obsseq i t obs"
      unfolding inse by (simp add: obs_after_no_TS[OF nts])
    have notd: "i \<notin> dset \<pi>"
    proof
      assume "i \<in> dset \<pi>"
      hence "r\<tau> \<pi> i \<noteq> None" by (rule dset_complete_has_ts)
      thus False using vnone by simp
    qed
    have nc1: "\<not> covered (dn 1) i"
    proof
      assume "covered (dn 1) i"
      hence "i \<in> compl_set \<pi> \<alpha>" using d1 unfolding covered_def by simp
      hence "i \<in> dset \<pi>" using compl_set_subset_dset by blast
      thus False using notd by simp
    qed
    have vtrel: "valid_ts (insert_into_obsseq i t obs) rel"
      by (rule valid_ts_no_TS[OF refl2 relCmp nts])
    have vt: "valid_ts obs ins"
      unfolding inse using cond vtrel by simp
    have pinrel: "pinned_ins dn (insert_into_obsseq i t obs) rel"
      by (rule pinned_ins_no_TS[OF refl2 dnsub relCmp nts])
    have pin: "pinned_ins dn obs ins"
      unfolding inse using wf_temporal_shape_pinned[OF wf_NegSinceD_shape[OF wf]] pinrel by simp
    show ?thesis unfolding oaf using refl2 vt pin by blast
  next
    case (pCmp lo hi)
    have ext': "extends (pCmp lo hi) \<pi> \<pi>'" using rwf_NegSince.prems(1) unfolding pCmp .
    have tauc: "\<And>j. r\<tau> \<pi>' j = r\<tau> \<pi> j" using ext' unfolding extends_def by simp
    have len: "rlength \<pi> \<le> rlength \<pi>'" using ext' unfolding extends_def by simp
    have refl2: "obs_reflects \<pi>' obs"
      using obsref
      unfolding obs_reflects_def tauc lower_tau_cong[OF tauc] upper_tau_cong[OF tauc len] .
    have inse: "ins = rel" unfolding ins_def pCmp by simp
    have oaf: "obs_after obs ins = obs" unfolding inse by (rule obs_after_no_TS[OF nts])
    have vt: "valid_ts obs ins"
      unfolding inse by (rule valid_ts_no_TS[OF refl2 relCmp nts])
    have pin: "pinned_ins dn obs ins"
      unfolding inse by (rule pinned_ins_no_TS[OF refl2 dnsub relCmp nts])
    show ?thesis unfolding oaf using refl2 vt pin by blast
  qed
  have obsref': "obs_reflects \<pi>' (obs_after obs ins)" using key by blast
  have legalts: "valid_ts obs ins" using key by blast
  have pin: "pinned_ins dn obs ins" using key by blast
  note batch = neg_since_op_steps[OF conjI[OF core sm] legal legalts os
                 wf_temporal_shape_compl[OF wf_NegSinceD_shape[OF wf]] pin wf_temporal_shape_complS[OF wf_NegSinceD_shape[OF wf]] wfobs]
  from batch obtain bi' ss' where
        opeq: "op' = neg_since_op (final_dn dn ins) proj I (obs_after obs ins) attrs bi' ss'"
    and core': "rwf_negi_gc Temporal.Past
                  (min (hull_of (final_dn dn ins 1)) (hull_of (final_dn dn ins 2)) - 1)
                  (final_dn dn ins)
                  (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1::2) i v \<in> set ins})
                  (oooverdicts \<pi> \<beta> \<union> {(v, i). Val (2::2) i v \<in> set ins})
                  \<alpha> \<beta> proj I (obs_after obs ins) attrs bi' ss'"
    and smf: "sats_maximal proj (absent (set_of (final_dn dn ins 1))
                (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1::2) i v \<in> set ins})) ss'"
    by blast
  have A: "oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1::2) i v \<in> set ins} = oooverdicts \<pi>' \<alpha>"
    unfolding merge1 using mono1 by blast
  have B: "oooverdicts \<pi> \<beta> \<union> {(v, i). Val (2::2) i v \<in> set ins} = oooverdicts \<pi>' \<beta>"
    unfolding merge2 using mono2 by blast
  have core'': "rwf_negi_gc Temporal.Past
                  (min (hull_of (final_dn dn ins 1)) (hull_of (final_dn dn ins 2)) - 1)
                  (final_dn dn ins) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)
                  \<alpha> \<beta> proj I (obs_after obs ins) attrs bi' ss'"
    using core' unfolding A B .
  have wfobs': "wf_obs_seq (obs_after obs ins)" by (rule wf_obs_seq_obs_after[OF legalts wfobs])
  have smf': "sats_maximal proj
                (absent (set_of (final_dn dn ins 1)) (oooverdicts \<pi>' \<alpha>)) ss'"
    using smf unfolding A .
  have wf': "wf_NegSince \<pi>' \<alpha> \<beta> (final_dn dn ins) proj I (obs_after obs ins) attrs bi' ss'"
    unfolding wf_NegSince_def wf_temporal_shape_def
    using core'' fin1 fin2 wf_temporal_shapeD_fv[OF wf_NegSinceD_shape[OF wf]] obsref' wfobs' smf' by blast
  show ?case
  proof (intro conjI)
    show "wf_state \<pi>' M' (NegSince \<alpha> I \<beta>)"
      unfolding M'eq opeq by (rule wf_state.rwf_NegSince[OF refl wf\<alpha> wf\<beta> wf'])
    show "step_ok \<pi> \<pi>' out (NegSince \<alpha> I \<beta>)"
      unfolding outeq
      by (rule neg_since_op_step_ok[OF wf os legal legalts merge1 merge2 mono1 mono2
                                        pin fin1 fin2 obsref'])
  qed
next
  case (rwf_NegUntil M M\<^sub>\<alpha> M\<^sub>\<beta> dn proj I obs attrs back_index sats \<pi> \<alpha> \<beta>)
  text \<open>The \<open>wf_NegSince\<close> case with the mode flipped, and the wire does not notice the
    difference: every fact this case assembles -- the two merge equations, the two completion
    equations, the legality of the relayed segment, and the \<open>key\<close> triple -- is a statement
    about the CARRIER and the OBSERVATION SEQUENCE, and the frontier a Future operator derives from
    them appears only inside the operator's own invariant.  So the derived frontier costs nothing
    HERE; it was paid for inside \<open>neg_until_op_steps\<close>, where the timestamp branch had to
    prove it stable.

    The one textual difference is that facts are extracted through
    \<open>rwf_negi_gc_Future_unfold\<close> rather than through \<open>rwf_negi_gc_unfold\<close>: at
    \<^const>\<open>Temporal.Future\<close> the raw definition still carries the mode test, and
    \<open>blast\<close> does not clear it.\<close>
  have Meq: "M = comp_op (\<lambda>k. if k = (1 :: 2) then M\<^sub>\<alpha> else M\<^sub>\<beta>)
                   (neg_until_op dn proj I obs attrs back_index sats)"
    by (rule rwf_NegUntil.hyps(1))
  have wf: "wf_NegUntil \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats"
    by (rule rwf_NegUntil.hyps(6))
  note core = wf_NegUntilD_core[OF wf]
  have sm: "sats_maximal_fut proj (absent (set_of (dn 1)) (oooverdicts \<pi> \<alpha>)) sats"
    by (rule wf_NegUntilD_sats[OF wf])
  from core[unfolded rwf_negi_gc_Future_unfold] have a1: "attrs (1::2) = fv_tra \<alpha>"
    and a2: "attrs (2::2) = fv_tra \<beta>" by blast+
  have d1: "set_of (dn 1) = compl_set \<pi> \<alpha>" and d2: "set_of (dn 2) = compl_set \<pi> \<beta>"
    using wf_temporal_shapeD_dn[OF wf_NegUntilD_shape[OF wf]] by blast+
  have obsref: "obs_reflects \<pi> obs" and wfobs: "wf_obs_seq obs"
    using wf_temporal_shapeD_obs[OF wf_NegUntilD_shape[OF wf]] by blast+
  obtain outs\<^sub>\<alpha> M\<^sub>\<alpha>' where cs1: "step M\<^sub>\<alpha> ev = (outs\<^sub>\<alpha>, M\<^sub>\<alpha>')" by fastforce
  obtain outs\<^sub>\<beta> M\<^sub>\<beta>' where cs2: "step M\<^sub>\<beta> ev = (outs\<^sub>\<beta>, M\<^sub>\<beta>')" by fastforce
  define rel where "rel = map (oi (2::2)) outs\<^sub>\<beta> @ map (oi (1::2)) outs\<^sub>\<alpha>"
  define ins where "ins = ii ev @ rel"
  obtain o' op' where os: "steps (neg_until_op dn proj I obs attrs back_index sats) ins = (o', op')"
    by fastforce
  have unf: "step M ev = (o', comp_op (\<lambda>k. if k = 1 then M\<^sub>\<alpha>' else M\<^sub>\<beta>') op')"
    unfolding Meq
    using step_comp_op_2[of M\<^sub>\<alpha> M\<^sub>\<beta> "neg_until_op dn proj I obs attrs back_index sats" ev]
      cs1 cs2 os[unfolded ins_def rel_def]
    by (simp add: split_beta steps_append)
  have outeq: "out = o'" and M'eq: "M' = comp_op (\<lambda>k. if k = 1 then M\<^sub>\<alpha>' else M\<^sub>\<beta>') op'"
    using rwf_NegUntil.prems(2) unf by simp_all
  from rwf_NegUntil.hyps(3)[OF rwf_NegUntil.prems(1) cs1]
  have wf\<alpha>: "wf_state \<pi>' M\<^sub>\<alpha>' \<alpha>" and ok\<alpha>: "step_ok \<pi> \<pi>' outs\<^sub>\<alpha> \<alpha>" by simp_all
  from rwf_NegUntil.hyps(5)[OF rwf_NegUntil.prems(1) cs2]
  have wf\<beta>: "wf_state \<pi>' M\<^sub>\<beta>' \<beta>" and ok\<beta>: "step_ok \<pi> \<pi>' outs\<^sub>\<beta> \<beta>" by simp_all
  from ok\<alpha> have cv1: "{(v, i). oVal i v \<in> set outs\<^sub>\<alpha>} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>"
    and cc1: "announced outs\<^sub>\<alpha> = compl_set \<pi>' \<alpha> - compl_set \<pi> \<alpha>"
    and cl1: "valid_outputs (compl_set \<pi> \<alpha>) (length (fv_tra \<alpha>)) outs\<^sub>\<alpha>"
    unfolding step_ok_def by auto
  from ok\<beta> have cv2: "{(v, i). oVal i v \<in> set outs\<^sub>\<beta>} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
    and cc2: "announced outs\<^sub>\<beta> = compl_set \<pi>' \<beta> - compl_set \<pi> \<beta>"
    and cl2: "valid_outputs (compl_set \<pi> \<beta>) (length (fv_tra \<beta>)) outs\<^sub>\<beta>"
    unfolding step_ok_def by auto
  have mono1: "oooverdicts \<pi> \<alpha> \<subseteq> oooverdicts \<pi>' \<alpha>"
    by (rule oooverdicts_mono[OF rwf_NegUntil.prems(1)])
  have mono2: "oooverdicts \<pi> \<beta> \<subseteq> oooverdicts \<pi>' \<beta>"
    by (rule oooverdicts_mono[OF rwf_NegUntil.prems(1)])
  have merge1: "{(v, i). Val (1::2) i v \<in> set ins} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>"
    unfolding ins_def rel_def cv1[symmetric]
    by (auto simp: ii_no_Val Val_in_map_roi Val_in_roi_image)
  have merge2: "{(v, i). Val (2::2) i v \<in> set ins} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
    unfolding ins_def rel_def cv2[symmetric]
    by (auto simp: ii_no_Val Val_in_map_roi Val_in_roi_image)
  have legal2: "valid_inputs dn attrs (map (oi (2::2)) outs\<^sub>\<beta>)"
    by (rule valid_inputs_map_oi) (use cl2 d2 a2 in simp)
  have legal1: "valid_inputs (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>)) attrs
                  (map (oi (1::2)) outs\<^sub>\<alpha>)"
  proof (rule valid_inputs_map_oi)
    have "set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 1) = set_of (dn 1)"
      by (rule set_of_final_dn_map_oi_other) simp
    thus "valid_outputs (set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 1)) (length (attrs 1))
            outs\<^sub>\<alpha>" using cl1 d1 a1 by simp
  qed
  have legalrel: "valid_inputs dn attrs rel"
    unfolding rel_def by (rule valid_inputs_append[OF legal2 legal1])
  have legalrel': "valid_inputs (final_dn dn (ii ev)) attrs rel"
    unfolding final_dn_ii by (rule legalrel)
  have legal: "valid_inputs dn attrs ins"
    unfolding ins_def by (rule valid_inputs_append[OF valid_inputs_ii legalrel'])
  have nts: "\<forall>y \<in> set rel. \<not> is_TS y"
    unfolding rel_def by (auto simp: not_is_TS_oi)
  have dnfin: "final_dn dn ins = final_dn dn rel"
    unfolding ins_def by (simp add: final_dn_append final_dn_ii)
  have fsplit: "final_dn dn ins
              = final_dn (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>)) (map (oi (1::2)) outs\<^sub>\<alpha>)"
    unfolding dnfin rel_def by (rule final_dn_append)
  have fin1: "set_of (final_dn dn ins 1) = compl_set \<pi>' \<alpha>"
  proof -
    have "set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 1) = set_of (dn 1)"
      by (rule set_of_final_dn_map_oi_other) simp
    thus ?thesis unfolding fsplit set_of_final_dn_map_oi_same
      using d1 cc1 compl_set_mono[OF rwf_NegUntil.prems(1), of \<alpha>] by blast
  qed
  have fin2: "set_of (final_dn dn ins 2) = compl_set \<pi>' \<beta>"
  proof -
    have "set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 2) = set_of (dn 2) \<union> announced outs\<^sub>\<beta>"
      by (rule set_of_final_dn_map_oi_same)
    moreover have "set_of (final_dn (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>))
                             (map (oi (1::2)) outs\<^sub>\<alpha>) 2)
                 = set_of (final_dn dn (map (oi (2::2)) outs\<^sub>\<beta>) 2)"
      by (rule set_of_final_dn_map_oi_other) simp
    ultimately show ?thesis unfolding fsplit
      using d2 cc2 compl_set_mono[OF rwf_NegUntil.prems(1), of \<beta>] by blast
  qed
  have dsub: "dset \<pi> \<subseteq> dset \<pi>'" by (rule extends_dset_mono[OF rwf_NegUntil.prems(1)])
  have dnsub: "set_of (dn k) \<subseteq> dset \<pi>'" for k :: 2
  proof (cases "k = 1")
    case True
    show ?thesis unfolding True d1 using compl_set_subset_dset[of \<pi> \<alpha>] dsub by blast
  next
    case False
    hence k2: "k = 2" by (rule not1_2_eq_2)
    show ?thesis unfolding k2 d2 using compl_set_subset_dset[of \<pi> \<beta>] dsub by blast
  qed
  have relCmp: "{lo ..< hi} \<subseteq> dset \<pi>'" if m: "Cmp k lo hi \<in> set rel" for k lo hi
  proof -
    have ann1: "announced outs\<^sub>\<alpha> \<subseteq> dset \<pi>'"
      using cc1 compl_set_subset_dset[of \<pi>' \<alpha>] by blast
    have ann2: "announced outs\<^sub>\<beta> \<subseteq> dset \<pi>'"
      using cc2 compl_set_subset_dset[of \<pi>' \<beta>] by blast
    from m[unfolded rel_def]
    have "Cmp k lo hi \<in> set (map (oi (2::2)) outs\<^sub>\<beta>)
        \<or> Cmp k lo hi \<in> set (map (oi (1::2)) outs\<^sub>\<alpha>)" by auto
    thus ?thesis
    proof
      assume "Cmp k lo hi \<in> set (map (oi (2::2)) outs\<^sub>\<beta>)"
      hence "{lo ..< hi} \<subseteq> announced outs\<^sub>\<beta>" by (rule Cmp_in_map_roi_announced)
      thus ?thesis using ann2 by blast
    next
      assume "Cmp k lo hi \<in> set (map (oi (1::2)) outs\<^sub>\<alpha>)"
      hence "{lo ..< hi} \<subseteq> announced outs\<^sub>\<alpha>" by (rule Cmp_in_map_roi_announced)
      thus ?thesis using ann1 by blast
    qed
  qed
  have key: "obs_reflects \<pi>' (obs_after obs ins) \<and> valid_ts obs ins
           \<and> pinned_ins dn obs ins"
  proof (cases ev)
    case (pVal p j0 w)
    have ext': "extends (pVal p j0 w) \<pi> \<pi>'" using rwf_NegUntil.prems(1) unfolding pVal .
    have tauc: "\<And>j. r\<tau> \<pi>' j = r\<tau> \<pi> j" using ext' unfolding extends_def by simp
    have len: "rlength \<pi> \<le> rlength \<pi>'" using ext' unfolding extends_def by simp
    have refl2: "obs_reflects \<pi>' obs"
      using obsref
      unfolding obs_reflects_def tauc lower_tau_cong[OF tauc] upper_tau_cong[OF tauc len] .
    have inse: "ins = rel" unfolding ins_def pVal by simp
    have oaf: "obs_after obs ins = obs" unfolding inse by (rule obs_after_no_TS[OF nts])
    have vt: "valid_ts obs ins"
      unfolding inse by (rule valid_ts_no_TS[OF refl2 relCmp nts])
    have pin: "pinned_ins dn obs ins"
      unfolding inse by (rule pinned_ins_no_TS[OF refl2 dnsub relCmp nts])
    show ?thesis unfolding oaf using refl2 vt pin by blast
  next
    case (pTS i t)
    have ext': "extends (pTS i t) \<pi> \<pi>'" using rwf_NegUntil.prems(1) unfolding pTS .
    have tau: "\<And>j. r\<tau> \<pi>' j = (if j = i then Some t else r\<tau> \<pi> j)"
      using ext' unfolding extends_def by simp
    have vnone: "r\<tau> \<pi> i = None" using ext' unfolding extends_def by simp
    have len: "rlength \<pi> \<le> rlength \<pi>'" using ext' unfolding extends_def by simp
    have refl2: "obs_reflects \<pi>' (insert_into_obsseq i t obs)"
      by (rule obs_reflects_TS[OF obsref wfobs tau vnone len])
    have cond: "(\<forall>u. obs ! (find_index_obs i compare_tp obs) \<noteq> Literal i u)
              \<and> fst (to_ts_range (obs ! (find_index_obs i compare_tp obs))) \<le> t
              \<and> enat t \<le> snd (to_ts_range (obs ! (find_index_obs i compare_tp obs)))"
      by (rule obs_reflects_TS_conditions[OF obsref wfobs tau vnone len])
    have inse: "ins = TS i t # rel" unfolding ins_def pTS by simp
    have oaf: "obs_after obs ins = insert_into_obsseq i t obs"
      unfolding inse by (simp add: obs_after_no_TS[OF nts])
    have notd: "i \<notin> dset \<pi>"
    proof
      assume "i \<in> dset \<pi>"
      hence "r\<tau> \<pi> i \<noteq> None" by (rule dset_complete_has_ts)
      thus False using vnone by simp
    qed
    have nc1: "\<not> covered (dn 1) i"
    proof
      assume "covered (dn 1) i"
      hence "i \<in> compl_set \<pi> \<alpha>" using d1 unfolding covered_def by simp
      hence "i \<in> dset \<pi>" using compl_set_subset_dset by blast
      thus False using notd by simp
    qed
    have vtrel: "valid_ts (insert_into_obsseq i t obs) rel"
      by (rule valid_ts_no_TS[OF refl2 relCmp nts])
    have vt: "valid_ts obs ins"
      unfolding inse using cond vtrel by simp
    have pinrel: "pinned_ins dn (insert_into_obsseq i t obs) rel"
      by (rule pinned_ins_no_TS[OF refl2 dnsub relCmp nts])
    have pin: "pinned_ins dn obs ins"
      unfolding inse using wf_temporal_shape_pinned[OF wf_NegUntilD_shape[OF wf]] pinrel by simp
    show ?thesis unfolding oaf using refl2 vt pin by blast
  next
    case (pCmp lo hi)
    have ext': "extends (pCmp lo hi) \<pi> \<pi>'" using rwf_NegUntil.prems(1) unfolding pCmp .
    have tauc: "\<And>j. r\<tau> \<pi>' j = r\<tau> \<pi> j" using ext' unfolding extends_def by simp
    have len: "rlength \<pi> \<le> rlength \<pi>'" using ext' unfolding extends_def by simp
    have refl2: "obs_reflects \<pi>' obs"
      using obsref
      unfolding obs_reflects_def tauc lower_tau_cong[OF tauc] upper_tau_cong[OF tauc len] .
    have inse: "ins = rel" unfolding ins_def pCmp by simp
    have oaf: "obs_after obs ins = obs" unfolding inse by (rule obs_after_no_TS[OF nts])
    have vt: "valid_ts obs ins"
      unfolding inse by (rule valid_ts_no_TS[OF refl2 relCmp nts])
    have pin: "pinned_ins dn obs ins"
      unfolding inse by (rule pinned_ins_no_TS[OF refl2 dnsub relCmp nts])
    show ?thesis unfolding oaf using refl2 vt pin by blast
  qed
  have obsref': "obs_reflects \<pi>' (obs_after obs ins)" using key by blast
  have legalts: "valid_ts obs ins" using key by blast
  have pin: "pinned_ins dn obs ins" using key by blast
  note batch = neg_until_op_steps[OF conjI[OF core sm] legal legalts os
                 wf_temporal_shape_compl[OF wf_NegUntilD_shape[OF wf]] pin wf_temporal_shape_complS[OF wf_NegUntilD_shape[OF wf]] wfobs]
  from batch obtain bi' ss' where
        opeq: "op' = neg_until_op (final_dn dn ins) proj I (obs_after obs ins) attrs bi' ss'"
    and core': "rwf_negi_gc Temporal.Future
                  (wm_until_op I (obs_after obs ins)
                     (min (hull_of (final_dn dn ins 1)) (hull_of (final_dn dn ins 2))) - 1)
                  (final_dn dn ins)
                  (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1::2) i v \<in> set ins})
                  (oooverdicts \<pi> \<beta> \<union> {(v, i). Val (2::2) i v \<in> set ins})
                  \<alpha> \<beta> proj I (obs_after obs ins) attrs bi' ss'"
    and smf: "sats_maximal_fut proj (absent (set_of (final_dn dn ins 1))
                (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1::2) i v \<in> set ins})) ss'"
    by blast
  have A: "oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1::2) i v \<in> set ins} = oooverdicts \<pi>' \<alpha>"
    unfolding merge1 using mono1 by blast
  have B: "oooverdicts \<pi> \<beta> \<union> {(v, i). Val (2::2) i v \<in> set ins} = oooverdicts \<pi>' \<beta>"
    unfolding merge2 using mono2 by blast
  have core'': "rwf_negi_gc Temporal.Future
                  (wm_until_op I (obs_after obs ins)
                     (min (hull_of (final_dn dn ins 1)) (hull_of (final_dn dn ins 2))) - 1)
                  (final_dn dn ins) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)
                  \<alpha> \<beta> proj I (obs_after obs ins) attrs bi' ss'"
    using core' unfolding A B .
  have wfobs': "wf_obs_seq (obs_after obs ins)"
    by (rule wf_obs_seq_obs_after[OF legalts wfobs])
  have smf': "sats_maximal_fut proj
                (absent (set_of (final_dn dn ins 1)) (oooverdicts \<pi>' \<alpha>)) ss'"
    using smf unfolding A .
  have wf': "wf_NegUntil \<pi>' \<alpha> \<beta> (final_dn dn ins) proj I (obs_after obs ins) attrs bi' ss'"
    unfolding wf_NegUntil_def wf_temporal_shape_def
    using core'' fin1 fin2 wf_temporal_shapeD_fv[OF wf_NegUntilD_shape[OF wf]] obsref' wfobs' smf' by blast
  show ?case
  proof (intro conjI)
    show "wf_state \<pi>' M' (NegUntil \<alpha> I \<beta>)"
      unfolding M'eq opeq by (rule wf_state.rwf_NegUntil[OF refl wf\<alpha> wf\<beta> wf'])
    show "step_ok \<pi> \<pi>' out (NegUntil \<alpha> I \<beta>)"
      unfolding outeq
      by (rule neg_until_op_step_ok[OF wf os legal legalts merge1 merge2 mono1 mono2
                                        pin fin1 fin2 obsref'])
  qed
qed

section \<open>The batch theorem, DERIVED from the step theorem\<close>

text \<open>No new content: the step theorem plus \<open>step_ok_trans\<close> and list-level
  monotonicity give the batch statement by plain list induction, exactly as
  \<open>Correct.steps_correct\<close> does.  This is what \<open>step_ok_trans\<close> was for, and it is
  why the obligation had to be phrased as a DELTA in the first place: deltas concatenate.\<close>

theorem steps_correct:
  "wf_state \<pi> M \<phi> \<Longrightarrow> extends_list evs \<pi> \<pi>' \<Longrightarrow> steps M evs = (out, M') \<Longrightarrow>
   wf_state \<pi>' M' \<phi> \<and> step_ok \<pi> \<pi>' out \<phi>"
proof (induct evs arbitrary: \<pi> M out M')
  case Nil
  hence "\<pi>' = \<pi>" and "M' = M" and "out = []" by simp_all
  thus ?case using Nil.prems(1) step_ok_Nil by simp
next
  case (Cons ev evs)
  from Cons.prems(2) obtain \<pi>\<^sub>1
    where e: "extends ev \<pi> \<pi>\<^sub>1" and es: "extends_list evs \<pi>\<^sub>1 \<pi>'" by auto
  obtain out\<^sub>1 M\<^sub>1 where s1: "step M ev = (out\<^sub>1, M\<^sub>1)" by fastforce
  obtain out\<^sub>2 M\<^sub>2 where s2: "steps M\<^sub>1 evs = (out\<^sub>2, M\<^sub>2)" by fastforce
  from Cons.prems(3) s1 s2 have o: "out = out\<^sub>1 @ out\<^sub>2" and m: "M' = M\<^sub>2"
    by (simp_all add: steps_Cons)
  from step_correct[OF Cons.prems(1) e s1]
  have wf1: "wf_state \<pi>\<^sub>1 M\<^sub>1 \<phi>" and ok1: "step_ok \<pi> \<pi>\<^sub>1 out\<^sub>1 \<phi>" by simp_all
  from Cons.hyps[OF wf1 es s2]
  have wf2: "wf_state \<pi>' M\<^sub>2 \<phi>" and ok2: "step_ok \<pi>\<^sub>1 \<pi>' out\<^sub>2 \<phi>" by simp_all
  show ?case
  proof (intro conjI)
    show "wf_state \<pi>' M' \<phi>" unfolding m by (rule wf2)
    show "step_ok \<pi> \<pi>' out \<phi>"
      unfolding o
      by (rule step_ok_trans[OF ok1 ok2 oooverdicts_mono[OF e] compl_set_mono[OF e]
                                 oooverdicts_mono_list[OF es] compl_set_mono_list[OF es]])
  qed
qed

end
