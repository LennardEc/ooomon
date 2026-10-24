(*  Whole-monitor correctness.

    comp_op wires a parent operator to its children, each wf_state constructor bundles the side
    conditions and state invariant that operator's correctness theorem assumes, and step_correct
    says one step of a well-formed monitor discharges step_ok.
*)

theory Correct
  imports Pred Equality FilterEq ExtendEq Exists
          Union Join AntiJoin PrevNext Since Until
          NegSince NegUntil
begin

section \<open>The wire: composing a parent operator with its children\<close>

text \<open>A parent input is offered to the children, each child's output batch is relayed into the
  parent operator tagged with that child's channel, and timestamps are passed to the parent
  directly since no child produces them.\<close>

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

text \<open>One constructor per formula shape, carrying exactly what that operator's correctness theorem
  assumes: the operator's parameters (the attribute lists) agree with the formula, and its state
  satisfies the operator's invariant against the current trace.\<close>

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

section \<open>Unfolding the wire: one parent step in terms of its children\<close>

text \<open>The \<^const>\<open>ii\<close> part vanishes only for operators that emit nothing on \<^const>\<open>TS\<close>.\<close>

lemma step_rcomp_op_1:
  "step (comp_op (\<lambda>_ :: 1. N) op) ev =
   (let (vsi, opi) = steps op (ii ev);
        (vsk, Nk)  = step N ev;
        (vs', op') = steps opi (map (oi 0) vsk)
    in (vsi @ vs', comp_op (\<lambda>_. Nk) op'))"
  by (cases ev) (simp_all add: fun_upd_1 enum_1 steps_Cons Let_def split_beta)

text \<open>\<open>Enum.enum\<close> on the two-element index type is \<open>[2, 1]\<close>, so the parent sees channel 2's
  batch before channel 1's; this matters for operators with asymmetric channels such as AntiJoin.\<close>

text \<open>The two-element analogue of \<open>fun_upd_1\<close>, needed by the binary fold.\<close>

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

section \<open>What each operator does with the broadcast timestamp\<close>

text \<open>Every non-temporal operator emits nothing for a timestamp, so the parent's
  \<open>ii\<close> contribution is empty and its state is unchanged.\<close>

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

text \<open>\<^const>\<open>special_op\<close> does not absorb the broadcast: a timestamp is the event it acts on,
  releasing pending verdicts whose interval test has just become decidable.\<close>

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

text \<open>Like \<^const>\<open>special_op\<close>, \<^const>\<open>since_op\<close> acts on a timestamp (\<open>insert_time\<close>).
  Its output is the released verdicts followed by claims: the timestamp that releases a verdict can
  also retire the last live candidate at a time-point and so complete it.\<close>

lemma steps_ii_since:
  "steps (since_op dn proj I obs attrs back_index sats) (ii ev)
   = (case ev of
        pTS i t \<Rightarrow>
          (let obs' = insert_into_obsseq i t obs;
               (sats', out) = insert_time Temporal.Past i obs' I back_index sats;
               (bi', sats'') = clean_up_temporal (op_LB I dn obs' sats') (op_LA I dn obs' sats') back_index sats'
           in (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
                   (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) out
                 @ settle (newly_since dn obs dn obs' I),
               since_op dn proj I obs' attrs bi' sats''))
      | _ \<Rightarrow> ([], since_op dn proj I obs attrs back_index sats))"
  by (cases ev) (simp_all add: steps_Cons since_op_TS Let_def case_prod_beta)

text \<open>As \<^const>\<open>since_op\<close>, in the Future mode: the candidates a timestamp retires are a suffix
  \<open>j \<ge> i\<close> rather than a prefix.\<close>

lemma steps_ii_until:
  "steps (until_op dn proj I obs attrs back_index sats) (ii ev)
   = (case ev of
        pTS i t \<Rightarrow>
          (let obs' = insert_into_obsseq i t obs;
               (sats', out) = insert_time Temporal.Future i obs' I back_index sats;
               (bi', sats'') = clean_up_temporal (op_LB_fut I dn obs' sats') (op_LA_fut I dn obs' sats') back_index sats'
           in (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
                   (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) out
                 @ settle (newly_until dn obs dn obs' I),
               until_op dn proj I obs' attrs bi' sats''))
      | _ \<Rightarrow> ([], until_op dn proj I obs attrs back_index sats))"
  by (cases ev) (simp_all add: steps_Cons until_op_TS Let_def case_prod_beta)

text \<open>\<^const>\<open>neg_since_op\<close> sits in the same position: a timestamp settles a negated window
  test as it settles a positive one.  The claim tail is there for the reason it is there on the
  positive relay, and the verdict block precedes it: the timestamp that retires a candidate can
  both release a negated verdict at \<open>i\<close> and complete \<open>i\<close>, and
  \<^const>\<open>valid_outputs\<close> reads the verdict against the pre-claim completed set.\<close>

lemma steps_ii_negsince:
  "steps (neg_since_op dn proj I obs attrs back_index sats) (ii ev)
   = (case ev of
        pTS i t \<Rightarrow>
          (let obs' = insert_into_obsseq i t obs;
               (sats', out) = insert_time Temporal.Past i obs' I back_index sats;
               (bi', sats'') = clean_up_temporal (op_LB_neg Temporal.Past I dn obs' sats')
                                 (\<lambda>_. neg_LP Temporal.Past I dn obs') back_index sats'
           in (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
                   (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) out
                 @ settle (newly_since dn obs dn obs' I),
               neg_since_op dn proj I obs' attrs bi' sats''))
      | _ \<Rightarrow> ([], neg_since_op dn proj I obs attrs back_index sats))"
  by (cases ev) (simp_all add: steps_Cons neg_since_op_TS Let_def case_prod_beta)

text \<open>And \<^const>\<open>neg_until_op\<close>, the same relay read forward.\<close>

lemma steps_ii_neguntil:
  "steps (neg_until_op dn proj I obs attrs back_index sats) (ii ev)
   = (case ev of
        pTS i t \<Rightarrow>
          (let obs' = insert_into_obsseq i t obs;
               (sats', out) = insert_time Temporal.Future i obs' I back_index sats;
               (bi', sats'') = clean_up_temporal (op_LB_neg Temporal.Future I dn obs' sats')
                                 (\<lambda>_. neg_LP Temporal.Future I dn obs') back_index sats'
           in (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
                   (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) out
                 @ settle (newly_until dn obs dn obs' I),
               neg_until_op dn proj I obs' attrs bi' sats''))
      | _ \<Rightarrow> ([], neg_until_op dn proj I obs attrs back_index sats))"
  by (cases ev) (simp_all add: steps_Cons neg_until_op_TS Let_def case_prod_beta)

section \<open>What the broadcast segment contributes to the batch\<close>

text \<open>The broadcast segment carries no verdict and no claim, is legal on any completed sets and
  moves none of them, so a batch \<open>ii ev @ relay\<close> reads like a pure relay.\<close>

lemma ii_no_Val: "Val k i v \<notin> set (ii ev)"
  by (cases ev) auto

lemma ii_no_Stl: "Stl k c \<notin> set (ii ev)"
  by (cases ev) auto

lemma valid_inputs_ii: "valid_inputs dn attrs (ii ev)"
  by (cases ev) simp_all

lemma final_dn_ii: "final_dn dn (ii ev) = dn"
  by (cases ev) simp_all

text \<open>The relayed segment, dually: \<^const>\<open>oi\<close> writes a verdict or a claim and never a
  timestamp, and a claim it writes covers exactly what the child announced (the
  \<^const>\<open>Stl\<close> counterpart of \<open>Val_in_map_roi\<close>).\<close>

text \<open>Stated on the SINGLE relayed token rather than on the batch: \<open>auto\<close> pushes a
  bounded quantifier through \<open>set (map f xs)\<close> before any batch-shaped rule can fire, so a
  rule phrased on the batch never matches the goal it is meant to close.\<close>

lemma not_is_TS_oi: "\<not> is_TS (oi k y)"
  by (cases y) auto

lemma Stl_in_map_roi_announced:
  assumes "Stl k c \<in> set (map (oi k') os)"
  shows "{c} \<subseteq> announced os"
proof -
  from assms obtain y where y: "y \<in> set os" and r: "oi k' y = Stl k c" by auto
  have yc: "y = oStl c" using r by (cases y) auto
  show ?thesis using announced_oStl y unfolding yc by simp
qed
text \<open>\<^const>\<open>pred_op\<close> is stateless, and \<^const>\<open>equality_op\<close> only advances its high-water mark.\<close>

lemma pred_op_state: "snd (step (pred_op p ts) ev) = pred_op p ts"
  by (cases ev) simp_all

lemma equality_op_state:
  "snd (step (equality_op t1 t2 n) ev) =
   equality_op t1 t2 (case ev of pStl c \<Rightarrow> n | pVal q i v \<Rightarrow> max n (Suc i)
                                | pTS i t \<Rightarrow> max n (Suc i))"
  by (cases ev) simp_all

section \<open>The step theorem, by induction over \<^const>\<open>wf_state\<close>\<close>

text \<open>The first conjunct, preservation of \<^const>\<open>wf_state\<close>, makes the second usable over a run;
  it is also the preservation statement of every operator's invariant.\<close>

theorem step_correct:
  "wf_state \<pi> M \<phi> \<Longrightarrow> extends ev \<pi> \<pi>' \<Longrightarrow> step M ev = (out, M') \<Longrightarrow>
   wf_state \<pi>' M' \<phi> \<and> step_ok \<pi> \<pi>' out \<phi>"
proof (induct \<pi> M \<phi> arbitrary: ev \<pi>' out M' rule: wf_state.induct)
  case (rwf_Pred M p ts \<pi>)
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
  define n' where "n' = (case ev of pStl c \<Rightarrow> n | pVal q i v \<Rightarrow> max n (Suc i)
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
    case (pStl c)
    show ?thesis unfolding n'_def pStl
      by (simp add: known_pStl[OF rwf_Equality.prems(1)[unfolded pStl]] inv)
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
  text \<open>Preservation is the same constructor: \<^const>\<open>filtereq_op\<close> is stateless and the three
    side conditions do not mention the trace.\<close>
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
    batch's projections, cut at the new completed set.  Read against \<open>oooverdicts_Exists\<close> and the
    child's completion conjunct, that IS \<open>wf_exists\<close> at the new trace.\<close>
  have Meq: "M = comp_op (\<lambda>_ :: 1. M\<^sub>\<alpha>) (exists_op attrs dnc bufs)" by (rule rwf_Exists.hyps(1))
  have wf: "wf_exists \<pi> \<alpha> attrs dnc bufs" by (rule rwf_Exists.hyps(4))
  from wf have attrs: "attrs = fv_tra \<alpha>" and cpl: "set_of dnc = compl_set \<pi> \<alpha>"
    and hist: "emitted bufs = {(w, j) \<in> oooverdicts \<pi> (Exists \<alpha>). j \<notin> compl_set \<pi> \<alpha>}"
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
  have cut0: "emitted bufs \<subseteq> {(w, j). j \<notin> set_of dnc}" using hist cpl by auto
  from exists_op_state_steps[OF cl' refl cut0 os]
  obtain dnc' bufs' where opeq: "op' = exists_op attrs dnc' bufs'"
    and dnew: "set_of dnc' = set_of dnc \<union> announced outs"
    and bnew: "emitted bufs'
             = {(w, j) \<in> emitted bufs \<union> EXISTS attrs {(v, i). oVal i v \<in> set outs}.
                  j \<notin> set_of dnc'}" by blast
  text \<open>The new completed set is the child's new one, since \<^const>\<open>compl_set\<close> at Exists IS the
    child's and the announced set is its delta.\<close>
  have dnc'set: "set_of dnc' = compl_set \<pi>' \<alpha>"
    unfolding dnew cpl cc using compl_set_mono[OF rwf_Exists.prems(1), of \<alpha>] by blast
  have dsub: "compl_set \<pi> \<alpha> \<subseteq> compl_set \<pi>' \<alpha>" using dnc'set dnew cpl by blast
  text \<open>And the new history is the new verdict set cut at the new completed set: the old history
    is the old verdict set (cut), and the batch contributes the projection of the child's delta, so
    together they are the projection of the child's new verdict set.\<close>
  have specnew: "emitted bufs' = {(w, j) \<in> oooverdicts \<pi>' (Exists \<alpha>). j \<notin> compl_set \<pi>' \<alpha>}"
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
    moreover have "{(w, j) \<in> oooverdicts \<pi>' (Exists \<alpha>). j \<notin> compl_set \<pi>' \<alpha>}
                 \<subseteq> emitted bufs \<union> EXISTS attrs {(v, i). oVal i v \<in> set outs}"
    proof (intro subsetI)
      fix p assume p: "p \<in> {(w, j) \<in> oooverdicts \<pi>' (Exists \<alpha>). j \<notin> compl_set \<pi>' \<alpha>}"
      obtain u j where pj: "p = (u, j)" by (cases p)
      from p pj have inN: "(u, j) \<in> oooverdicts \<pi>' (Exists \<alpha>)" and jh: "j \<notin> compl_set \<pi>' \<alpha>" by auto
      from inN obtain v where vmem: "(v, j) \<in> oooverdicts \<pi>' \<alpha>"
        and ueq: "u = perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) v"
        unfolding attrs oooverdicts_Exists EXISTS_def by (auto simp: map_prod_def)
      show "p \<in> emitted bufs \<union> EXISTS attrs {(v, i). oVal i v \<in> set outs}"
      proof (cases "(v, j) \<in> oooverdicts \<pi> \<alpha>")
        case True
        hence "(u, j) \<in> oooverdicts \<pi> (Exists \<alpha>)"
          unfolding ueq attrs oooverdicts_Exists EXISTS_def by (auto simp: map_prod_def)
        thus ?thesis unfolding pj hist using jh dsub by auto
      next
        case False
        hence "(v, j) \<in> {(v, i). oVal i v \<in> set outs}" unfolding cv using vmem by simp
        thus ?thesis unfolding pj ueq by (auto simp: EXISTS_def map_prod_def)
      qed
    qed
    ultimately show ?thesis unfolding bnew dnc'set by blast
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
  have Meq: "M = comp_op (\<lambda>k. if k = (1 :: 2) then M\<^sub>\<alpha> else M\<^sub>\<beta>) (union_op dn attrs X)"
    by (rule rwf_Union.hyps(1))
  have wf: "wf_union \<pi> \<alpha> \<beta> dn attrs X" by (rule rwf_Union.hyps(6))
  from wf have d1: "set_of (dn 1) = compl_set \<pi> \<alpha>" and d2: "set_of (dn 2) = compl_set \<pi> \<beta>"
    and a1: "attrs 1 = fv_tra \<alpha>" and a2: "attrs 2 = fv_tra \<beta>"
    and fvab: "FV_tra \<alpha> = FV_tra \<beta>"
    and hist: "emitted X = {(w, j) \<in> oooverdicts \<pi> (tra.Union \<alpha> \<beta>).
                              j \<notin> compl_set \<pi> \<alpha> \<inter> compl_set \<pi> \<beta>}"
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
    specification is the old-vs-new split again, with the old jointly settled set inside the new
    one.\<close>
  have cut0: "emitted X \<subseteq> {(w, j). \<not> (covered (dn 1) j \<and> covered (dn 2) j)}"
    using hist d1 d2 by (auto simp: covered_def)
  from union_op_state_steps[OF legal cut0 os]
  obtain X' where opeq: "op' = union_op (final_dn dn ins) attrs X'"
    and bnew: "emitted X'
             = {(w, j) \<in> emitted X \<union> UNION attrs {(v, i). Val (1::2) i v \<in> set ins}
                                          {(v, i). Val 2 i v \<in> set ins}.
                  \<not> (covered (final_dn dn ins 1) j \<and> covered (final_dn dn ins 2) j)}" by blast
  have jfin: "(covered (final_dn dn ins 1) j \<and> covered (final_dn dn ins 2) j)
              \<longleftrightarrow> j \<in> compl_set \<pi>' \<alpha> \<inter> compl_set \<pi>' \<beta>" for j
    using fin1 fin2 by (auto simp: covered_def)
  have hmm: "compl_set \<pi> \<alpha> \<inter> compl_set \<pi> \<beta> \<subseteq> compl_set \<pi>' \<alpha> \<inter> compl_set \<pi>' \<beta>"
    using compl_set_mono[OF rwf_Union.prems(1), of \<alpha>] compl_set_mono[OF rwf_Union.prems(1), of \<beta>]
    by blast  have attrsE: "(\<lambda>k. if k = (1::2) then fv_tra \<alpha> else fv_tra \<beta>) = attrs"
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
                                j \<notin> compl_set \<pi>' \<alpha> \<inter> compl_set \<pi>' \<beta>}"
    unfolding bnew merge1 merge2 specsplit hist jfin using hmm by auto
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
  text \<open>Same shape as Union.  The one difference is that each buffer is cut at the OTHER
    channel's settled set, so the preservation half must show the cut buffers still equal the cut
    verdict sets -- which is what \<open>join_op_state_steps\<close> delivers directly.\<close>
  have Meq: "M = comp_op (\<lambda>k. if k = (1 :: 2) then M\<^sub>\<alpha> else M\<^sub>\<beta>) (join_op dn attrs bufs)"
    by (rule rwf_Join.hyps(1))
  have wf: "wf_join \<pi> \<alpha> \<beta> dn attrs bufs" by (rule rwf_Join.hyps(6))
  from wf have d1: "set_of (dn 1) = compl_set \<pi> \<alpha>" and d2: "set_of (dn 2) = compl_set \<pi> \<beta>"
    and a1: "attrs 1 = fv_tra \<alpha>" and a2: "attrs 2 = fv_tra \<beta>"
    and b1: "buf_set bufs 1 = {(v, i) \<in> oooverdicts \<pi> \<alpha>. i \<notin> compl_set \<pi> \<beta>}"
    and b2: "buf_set bufs 2 = {(v, i) \<in> oooverdicts \<pi> \<beta>. i \<notin> compl_set \<pi> \<alpha>}"
    unfolding wf_join_def by auto  obtain outs\<^sub>\<alpha> M\<^sub>\<alpha>' where cs1: "step M\<^sub>\<alpha> ev = (outs\<^sub>\<alpha>, M\<^sub>\<alpha>')" by fastforce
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
    cut at the other channel's new settled set -- the old cut plus the batch, re-cut, with the old
    settled set inside the new one.\<close>
  have c1: "buf_set bufs 1 \<subseteq> {(v, i). \<not> covered (dn 2) i}"
    using b1 d2 by (auto simp: covered_def)
  have c2: "buf_set bufs 2 \<subseteq> {(v, i). \<not> covered (dn 1) i}"
    using b2 d1 by (auto simp: covered_def)
  from join_op_state_steps[OF legal c1 c2 os]
  obtain bufs' where opeq: "op' = join_op (final_dn dn ins) attrs bufs'"
    and bnew1: "buf_set bufs' 1 = {(u, j) \<in> buf_set bufs 1 \<union> {(u, j). Val 1 j u \<in> set ins}.
                                     \<not> covered (final_dn dn ins 2) j}"
    and bnew2: "buf_set bufs' 2 = {(u, j) \<in> buf_set bufs 2 \<union> {(u, j). Val 2 j u \<in> set ins}.
                                     \<not> covered (final_dn dn ins 1) j}"
    by blast
  have cf1: "covered (final_dn dn ins 1) j \<longleftrightarrow> j \<in> compl_set \<pi>' \<alpha>" for j
    using fin1 by (simp add: covered_def)
  have cf2: "covered (final_dn dn ins 2) j \<longleftrightarrow> j \<in> compl_set \<pi>' \<beta>" for j
    using fin2 by (simp add: covered_def)
  have sub1: "compl_set \<pi> \<alpha> \<subseteq> compl_set \<pi>' \<alpha>" by (rule compl_set_mono[OF rwf_Join.prems(1)])
  have sub2: "compl_set \<pi> \<beta> \<subseteq> compl_set \<pi>' \<beta>" by (rule compl_set_mono[OF rwf_Join.prems(1)])
  have bs1: "buf_set bufs' 1 = {(v, i) \<in> oooverdicts \<pi>' \<alpha>. i \<notin> compl_set \<pi>' \<beta>}"
    unfolding bnew1 b1 merge1 cf2 using sub2 mono1 by auto
  have bs2: "buf_set bufs' 2 = {(v, i) \<in> oooverdicts \<pi>' \<beta>. i \<notin> compl_set \<pi>' \<alpha>}"
    unfolding bnew2 b2 merge2 cf1 using sub1 mono2 by auto  have wf': "wf_join \<pi>' \<alpha> \<beta> (final_dn dn ins) attrs bufs'"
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
  text \<open>The broadcast does not drop out here: a timestamp is the event \<^const>\<open>special_op\<close>
    acts on, so the batch is \<open>ii ev @ map (oi 0) outs\<close>.  The proof dispatches on the event
    kind: a fact moves nothing, a claim moves the completed set, and a timestamp moves the
    observation sequence and, through the relayed announcements, the completed set.\<close>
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
    have deg: "\<forall>k' c. Stl k' c \<notin> set (map (oi (0::1)) outs)"
    proof (rule oi_no_Stl)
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
    case (pStl c)
    have ext': "extends (pStl c) \<pi> \<pi>'" using rwf_Prev.prems(1) unfolding pStl .
    have inse: "ins = map (oi (0::1)) outs" unfolding ins_def pStl by simp
    have osc: "steps (special_op True I dnc obs pend) (map (oi (0::1)) outs) = (o', op')"
      using os unfolding inse .
    from wf_special_step_Stl[OF wf ext' ntsi osc child cc mono leg]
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
        by (rule special_op_Stl_step_ok_Prev[OF wf ext' ntsi osc child cc mono leg refl])
    qed
  qed
next
  case (rwf_Next M M\<^sub>\<beta> I dnc obs pend \<pi> \<beta>)
  text \<open>As the \<open>rwf_Prev\<close> case, with mode flag \<open>False\<close>.\<close>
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
    have deg: "\<forall>k' c. Stl k' c \<notin> set (map (oi (0::1)) outs)"
    proof (rule oi_no_Stl)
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
    case (pStl c)
    have ext': "extends (pStl c) \<pi> \<pi>'" using rwf_Next.prems(1) unfolding pStl .
    have inse: "ins = map (oi (0::1)) outs" unfolding ins_def pStl by simp
    have osc: "steps (special_op False I dnc obs pend) (map (oi (0::1)) outs) = (o', op')"
      using os unfolding inse .
    from wf_special_step_Stl[OF wf ext' ntsi osc child cc mono leg]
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
        by (rule special_op_Stl_step_ok_Next[OF wf ext' ntsi osc child cc mono leg refl])
    qed
  qed
next
  case (rwf_Since M M\<^sub>\<alpha> M\<^sub>\<beta> dn proj I obs attrs back_index sats \<pi> \<alpha> \<beta>)
  text \<open>The binary wire of \<open>rwf_Join\<close> with the non-vanishing broadcast of \<open>rwf_Prev\<close>:
    the batch is \<open>ii ev @ map (oi 2) outs\<^sub>\<beta> @ map (oi 1) outs\<^sub>\<alpha>\<close>.  Unlike the spatial
    cases, it must satisfy \<^const>\<open>valid_ts\<close> and \<^const>\<open>pinned_ins\<close>, and the observation
    sequence it ends with must reflect \<open>\<pi>'\<close>; \<open>key\<close> proves all three by cases on the event.\<close>
  have Meq: "M = comp_op (\<lambda>k. if k = (1 :: 2) then M\<^sub>\<alpha> else M\<^sub>\<beta>)
                   (since_op dn proj I obs attrs back_index sats)"
    by (rule rwf_Since.hyps(1))
  have wf: "wf_since \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats" by (rule rwf_Since.hyps(6))
  note core = wf_sinceD_core[OF wf]
  have sm: "since_cover proj I dn obs (oooverdicts \<pi> \<alpha>) sats" by (rule wf_sinceD_sats[OF wf])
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
  text \<open>Every completed and every relayed-claimed time-point is decided in \<open>\<pi>'\<close>: a completed
    set is contained in \<^const>\<open>dset\<close>, and an announcement is a completion delta.  These are the
    hypotheses of \<open>valid_ts_no_TS\<close> and \<open>pinned_ins_no_TS\<close>.\<close>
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
  have relStl: "{c} \<subseteq> dset \<pi>'" if m: "Stl k c \<in> set rel" for k c
  proof -
    have ann1: "announced outs\<^sub>\<alpha> \<subseteq> dset \<pi>'"
      using cc1 compl_set_subset_dset[of \<pi>' \<alpha>] by blast
    have ann2: "announced outs\<^sub>\<beta> \<subseteq> dset \<pi>'"
      using cc2 compl_set_subset_dset[of \<pi>' \<beta>] by blast
    from m[unfolded rel_def]
    have "Stl k c \<in> set (map (oi (2::2)) outs\<^sub>\<beta>)
        \<or> Stl k c \<in> set (map (oi (1::2)) outs\<^sub>\<alpha>)" by auto
    thus ?thesis
    proof
      assume "Stl k c \<in> set (map (oi (2::2)) outs\<^sub>\<beta>)"
      hence "{c} \<subseteq> announced outs\<^sub>\<beta>" by (rule Stl_in_map_roi_announced)
      thus ?thesis using ann2 by blast
    next
      assume "Stl k c \<in> set (map (oi (1::2)) outs\<^sub>\<alpha>)"
      hence "{c} \<subseteq> announced outs\<^sub>\<alpha>" by (rule Stl_in_map_roi_announced)
      thus ?thesis using ann1 by blast
    qed
  qed
  text \<open>On a timestamp the batch ends with the inserted observation sequence, which must reflect
    \<open>\<pi>'\<close>.  \<^const>\<open>pinned_ins\<close> does not follow from \<^const>\<open>valid_ts\<close>: a completed
    time-point must be dated, or a later timestamp could release a verdict inside a set this
    operator has already announced.\<close>
  have key: "obs_reflects \<pi>' (obs_after obs ins) \<and> valid_ts obs ins
           \<and> pinned_ins dn obs ins"
  proof (cases ev)
    case (pVal p j0 w)
    have ext': "extends (pVal p j0 w) \<pi> \<pi>'" using rwf_Since.prems(1) unfolding pVal .
    have tauc: "\<And>j. r\<tau> \<pi>' j = r\<tau> \<pi> j" using ext' unfolding extends_def by simp
    have len: "rlength \<pi> \<le> rlength \<pi>'" by (rule extends_rlength_mono[OF ext'])
    have refl2: "obs_reflects \<pi>' obs"
      using obsref
      unfolding obs_reflects_def tauc lower_tau_cong[OF tauc] upper_tau_cong[OF tauc len] .
    have inse: "ins = rel" unfolding ins_def pVal by simp
    have oaf: "obs_after obs ins = obs" unfolding inse by (rule obs_after_no_TS[OF nts])
    have vt: "valid_ts obs ins"
      unfolding inse by (rule valid_ts_no_TS[OF refl2 relStl nts])
    have pin: "pinned_ins dn obs ins"
      unfolding inse by (rule pinned_ins_no_TS[OF refl2 dnsub relStl nts])
    show ?thesis unfolding oaf using refl2 vt pin by blast
  next
    case (pTS i t)
    have ext': "extends (pTS i t) \<pi> \<pi>'" using rwf_Since.prems(1) unfolding pTS .
    have tau: "\<And>j. r\<tau> \<pi>' j = (if j = i then Some t else r\<tau> \<pi> j)"
      using ext' unfolding extends_def by simp
    have vnone: "r\<tau> \<pi> i = None" using ext' unfolding extends_def by simp
    have len: "rlength \<pi> \<le> rlength \<pi>'" by (rule extends_rlength_mono[OF ext'])
    have refl2: "obs_reflects \<pi>' (insert_into_obsseq i t obs)"
      by (rule obs_reflects_TS[OF obsref wfobs tau vnone len])
    have cond: "(\<forall>u. obs ! (find_index_obs i compare_tp obs) \<noteq> Literal i u)
              \<and> fst (to_ts_range (obs ! (find_index_obs i compare_tp obs))) \<le> t
              \<and> enat t \<le> snd (to_ts_range (obs ! (find_index_obs i compare_tp obs)))"
      by (rule obs_reflects_TS_conditions[OF obsref wfobs tau vnone len])
    have inse: "ins = TS i t # rel" unfolding ins_def pTS by simp
    have oaf: "obs_after obs ins = insert_into_obsseq i t obs"
      unfolding inse by (simp add: obs_after_no_TS[OF nts])
    text \<open>The timestamp lands at a time-point the trace has not decided, hence one the alpha
      channel has not completed.\<close>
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
      by (rule valid_ts_no_TS[OF refl2 relStl nts])
    have vt: "valid_ts obs ins"
      unfolding inse using cond vtrel by simp
    have pinrel: "pinned_ins dn (insert_into_obsseq i t obs) rel"
      by (rule pinned_ins_no_TS[OF refl2 dnsub relStl nts])
    have pin: "pinned_ins dn obs ins"
      unfolding inse using wf_temporal_shape_pinned[OF wf_sinceD_shape[OF wf]] pinrel by simp
    show ?thesis unfolding oaf using refl2 vt pin by blast
  next
    case (pStl c)
    have ext': "extends (pStl c) \<pi> \<pi>'" using rwf_Since.prems(1) unfolding pStl .
    have tauc: "\<And>j. r\<tau> \<pi>' j = r\<tau> \<pi> j" using ext' unfolding extends_def by simp
    have len: "rlength \<pi> \<le> rlength \<pi>'" by (rule extends_rlength_mono[OF ext'])
    have refl2: "obs_reflects \<pi>' obs"
      using obsref
      unfolding obs_reflects_def tauc lower_tau_cong[OF tauc] upper_tau_cong[OF tauc len] .
    have inse: "ins = rel" unfolding ins_def pStl by simp
    have oaf: "obs_after obs ins = obs" unfolding inse by (rule obs_after_no_TS[OF nts])
    have vt: "valid_ts obs ins"
      unfolding inse by (rule valid_ts_no_TS[OF refl2 relStl nts])
    have pin: "pinned_ins dn obs ins"
      unfolding inse by (rule pinned_ins_no_TS[OF refl2 dnsub relStl nts])
    show ?thesis unfolding oaf using refl2 vt pin by blast
  qed
  have obsref': "obs_reflects \<pi>' (obs_after obs ins)" using key by blast
  have legalts: "valid_ts obs ins" using key by blast
  have pin: "pinned_ins dn obs ins" using key by blast
  text \<open>Preservation.  The batch theorem delivers the state, the core invariant at the new
    completed sets and the cover in one go; the two channel batches complete the children's
    verdict sets, which is what turns its operator-level arguments into specification sets.\<close>
  note batch = since_op_steps[OF conjI[OF core sm] legal legalts os pin wfobs]
  from batch obtain bi' ss' where
        opeq: "op' = since_op (final_dn dn ins) proj I (obs_after obs ins) attrs bi' ss'"
    and core': "wf_temporal_gc Temporal.Past
                  (since_LB I (final_dn dn ins) (obs_after obs ins) (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1::2) i v \<in> set ins}))
                  (since_LA I (final_dn dn ins) (obs_after obs ins) (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1::2) i v \<in> set ins}))
                  (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1::2) i v \<in> set ins})
                  (oooverdicts \<pi> \<beta> \<union> {(v, i). Val (2::2) i v \<in> set ins})
                  \<alpha> \<beta> proj I
                  (obs_after obs ins) attrs bi' ss'"
    and smf: "since_cover proj I (final_dn dn ins) (obs_after obs ins) (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1::2) i v \<in> set ins}) ss'"
    by blast
  have A: "oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1::2) i v \<in> set ins} = oooverdicts \<pi>' \<alpha>"
    unfolding merge1 using mono1 by blast
  have B: "oooverdicts \<pi> \<beta> \<union> {(v, i). Val (2::2) i v \<in> set ins} = oooverdicts \<pi>' \<beta>"
    unfolding merge2 using mono2 by blast
  have core'': "wf_temporal_gc Temporal.Past
                  (since_LB I (final_dn dn ins) (obs_after obs ins) (oooverdicts \<pi>' \<alpha>))
                  (since_LA I (final_dn dn ins) (obs_after obs ins) (oooverdicts \<pi>' \<alpha>))
                  (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)
                  \<alpha> \<beta> proj I
                  (obs_after obs ins) attrs bi' ss'"
    using core' unfolding A B .
  have wfobs': "wf_obs_seq (obs_after obs ins)" by (rule wf_obs_seq_obs_after[OF legalts wfobs])
  have smf': "since_cover proj I (final_dn dn ins) (obs_after obs ins) (oooverdicts \<pi>' \<alpha>) ss'"
    using smf unfolding A .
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
  text \<open>As the \<open>rwf_Since\<close> case: none of the facts assembled here depends on the window direction.\<close>
  have Meq: "M = comp_op (\<lambda>k. if k = (1 :: 2) then M\<^sub>\<alpha> else M\<^sub>\<beta>)
                   (until_op dn proj I obs attrs back_index sats)"
    by (rule rwf_Until.hyps(1))
  have wf: "wf_until \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats" by (rule rwf_Until.hyps(6))
  note core = wf_untilD_core[OF wf]
  have sm: "until_cover proj I dn obs (oooverdicts \<pi> \<alpha>) sats" by (rule wf_untilD_sats[OF wf])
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
  have relStl: "{c} \<subseteq> dset \<pi>'" if m: "Stl k c \<in> set rel" for k c
  proof -
    have ann1: "announced outs\<^sub>\<alpha> \<subseteq> dset \<pi>'"
      using cc1 compl_set_subset_dset[of \<pi>' \<alpha>] by blast
    have ann2: "announced outs\<^sub>\<beta> \<subseteq> dset \<pi>'"
      using cc2 compl_set_subset_dset[of \<pi>' \<beta>] by blast
    from m[unfolded rel_def]
    have "Stl k c \<in> set (map (oi (2::2)) outs\<^sub>\<beta>)
        \<or> Stl k c \<in> set (map (oi (1::2)) outs\<^sub>\<alpha>)" by auto
    thus ?thesis
    proof
      assume "Stl k c \<in> set (map (oi (2::2)) outs\<^sub>\<beta>)"
      hence "{c} \<subseteq> announced outs\<^sub>\<beta>" by (rule Stl_in_map_roi_announced)
      thus ?thesis using ann2 by blast
    next
      assume "Stl k c \<in> set (map (oi (1::2)) outs\<^sub>\<alpha>)"
      hence "{c} \<subseteq> announced outs\<^sub>\<alpha>" by (rule Stl_in_map_roi_announced)
      thus ?thesis using ann1 by blast
    qed
  qed
  have key: "obs_reflects \<pi>' (obs_after obs ins) \<and> valid_ts obs ins
           \<and> pinned_ins dn obs ins"
  proof (cases ev)
    case (pVal p j0 w)
    have ext': "extends (pVal p j0 w) \<pi> \<pi>'" using rwf_Until.prems(1) unfolding pVal .
    have tauc: "\<And>j. r\<tau> \<pi>' j = r\<tau> \<pi> j" using ext' unfolding extends_def by simp
    have len: "rlength \<pi> \<le> rlength \<pi>'" by (rule extends_rlength_mono[OF ext'])
    have refl2: "obs_reflects \<pi>' obs"
      using obsref
      unfolding obs_reflects_def tauc lower_tau_cong[OF tauc] upper_tau_cong[OF tauc len] .
    have inse: "ins = rel" unfolding ins_def pVal by simp
    have oaf: "obs_after obs ins = obs" unfolding inse by (rule obs_after_no_TS[OF nts])
    have vt: "valid_ts obs ins"
      unfolding inse by (rule valid_ts_no_TS[OF refl2 relStl nts])
    have pin: "pinned_ins dn obs ins"
      unfolding inse by (rule pinned_ins_no_TS[OF refl2 dnsub relStl nts])
    show ?thesis unfolding oaf using refl2 vt pin by blast
  next
    case (pTS i t)
    have ext': "extends (pTS i t) \<pi> \<pi>'" using rwf_Until.prems(1) unfolding pTS .
    have tau: "\<And>j. r\<tau> \<pi>' j = (if j = i then Some t else r\<tau> \<pi> j)"
      using ext' unfolding extends_def by simp
    have vnone: "r\<tau> \<pi> i = None" using ext' unfolding extends_def by simp
    have len: "rlength \<pi> \<le> rlength \<pi>'" by (rule extends_rlength_mono[OF ext'])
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
      by (rule valid_ts_no_TS[OF refl2 relStl nts])
    have vt: "valid_ts obs ins"
      unfolding inse using cond vtrel by simp
    have pinrel: "pinned_ins dn (insert_into_obsseq i t obs) rel"
      by (rule pinned_ins_no_TS[OF refl2 dnsub relStl nts])
    have pin: "pinned_ins dn obs ins"
      unfolding inse using wf_temporal_shape_pinned[OF wf_untilD_shape[OF wf]] pinrel by simp
    show ?thesis unfolding oaf using refl2 vt pin by blast
  next
    case (pStl c)
    have ext': "extends (pStl c) \<pi> \<pi>'" using rwf_Until.prems(1) unfolding pStl .
    have tauc: "\<And>j. r\<tau> \<pi>' j = r\<tau> \<pi> j" using ext' unfolding extends_def by simp
    have len: "rlength \<pi> \<le> rlength \<pi>'" by (rule extends_rlength_mono[OF ext'])
    have refl2: "obs_reflects \<pi>' obs"
      using obsref
      unfolding obs_reflects_def tauc lower_tau_cong[OF tauc] upper_tau_cong[OF tauc len] .
    have inse: "ins = rel" unfolding ins_def pStl by simp
    have oaf: "obs_after obs ins = obs" unfolding inse by (rule obs_after_no_TS[OF nts])
    have vt: "valid_ts obs ins"
      unfolding inse by (rule valid_ts_no_TS[OF refl2 relStl nts])
    have pin: "pinned_ins dn obs ins"
      unfolding inse by (rule pinned_ins_no_TS[OF refl2 dnsub relStl nts])
    show ?thesis unfolding oaf using refl2 vt pin by blast
  qed
  have obsref': "obs_reflects \<pi>' (obs_after obs ins)" using key by blast
  have legalts: "valid_ts obs ins" using key by blast
  have pin: "pinned_ins dn obs ins" using key by blast
  note batch = until_op_steps[OF conjI[OF core sm] legal legalts os pin wfobs]
  from batch obtain bi' ss' where
        opeq: "op' = until_op (final_dn dn ins) proj I (obs_after obs ins) attrs bi' ss'"
    and core': "wf_temporal_gc Temporal.Future
                  (until_LB I (final_dn dn ins) (obs_after obs ins) (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1::2) i v \<in> set ins}))
                  (until_LA I (final_dn dn ins) (obs_after obs ins) (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1::2) i v \<in> set ins}))
                  (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1::2) i v \<in> set ins})
                  (oooverdicts \<pi> \<beta> \<union> {(v, i). Val (2::2) i v \<in> set ins})
                  \<alpha> \<beta> proj I
                  (obs_after obs ins) attrs bi' ss'"
    and smf: "until_cover proj I (final_dn dn ins) (obs_after obs ins) (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1::2) i v \<in> set ins}) ss'"
    by blast
  have A: "oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1::2) i v \<in> set ins} = oooverdicts \<pi>' \<alpha>"
    unfolding merge1 using mono1 by blast
  have B: "oooverdicts \<pi> \<beta> \<union> {(v, i). Val (2::2) i v \<in> set ins} = oooverdicts \<pi>' \<beta>"
    unfolding merge2 using mono2 by blast
  have core'': "wf_temporal_gc Temporal.Future
                  (until_LB I (final_dn dn ins) (obs_after obs ins) (oooverdicts \<pi>' \<alpha>))
                  (until_LA I (final_dn dn ins) (obs_after obs ins) (oooverdicts \<pi>' \<alpha>))
                  (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)
                  \<alpha> \<beta> proj I
                  (obs_after obs ins) attrs bi' ss'"
    using core' unfolding A B .
  have wfobs': "wf_obs_seq (obs_after obs ins)" by (rule wf_obs_seq_obs_after[OF legalts wfobs])
  have smf': "until_cover proj I (final_dn dn ins) (obs_after obs ins) (oooverdicts \<pi>' \<alpha>) ss'"
    using smf unfolding A .
  have wf': "wf_until \<pi>' \<alpha> \<beta> (final_dn dn ins) proj I (obs_after obs ins) attrs bi' ss'"
    unfolding wf_until_def wf_temporal_shape_def
    using core'' fin1 fin2 wf_temporal_shapeD_fv[OF wf_untilD_shape[OF wf]] obsref' wfobs' smf' by blast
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
  text \<open>As the \<open>rwf_Since\<close> case, with the invariant and the cover read at
    \<open>absent (set_of (dn 1)) (oooverdicts \<pi> \<alpha>)\<close>; \<open>key\<close> is unchanged.\<close>
  have Meq: "M = comp_op (\<lambda>k. if k = (1 :: 2) then M\<^sub>\<alpha> else M\<^sub>\<beta>)
                   (neg_since_op dn proj I obs attrs back_index sats)"
    by (rule rwf_NegSince.hyps(1))
  have wf: "wf_NegSince \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats"
    by (rule rwf_NegSince.hyps(6))
  note core = wf_NegSinceD_core[OF wf]
  have sm: "since_cover proj I dn obs (absent (set_of (dn 1)) (oooverdicts \<pi> \<alpha>)) sats"
    by (rule wf_NegSinceD_sats[OF wf])
  from core[unfolded wf_neg_gc_def] have a1: "attrs (1::2) = fv_tra \<alpha>"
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
  have relStl: "{c} \<subseteq> dset \<pi>'" if m: "Stl k c \<in> set rel" for k c
  proof -
    have ann1: "announced outs\<^sub>\<alpha> \<subseteq> dset \<pi>'"
      using cc1 compl_set_subset_dset[of \<pi>' \<alpha>] by blast
    have ann2: "announced outs\<^sub>\<beta> \<subseteq> dset \<pi>'"
      using cc2 compl_set_subset_dset[of \<pi>' \<beta>] by blast
    from m[unfolded rel_def]
    have "Stl k c \<in> set (map (oi (2::2)) outs\<^sub>\<beta>)
        \<or> Stl k c \<in> set (map (oi (1::2)) outs\<^sub>\<alpha>)" by auto
    thus ?thesis
    proof
      assume "Stl k c \<in> set (map (oi (2::2)) outs\<^sub>\<beta>)"
      hence "{c} \<subseteq> announced outs\<^sub>\<beta>" by (rule Stl_in_map_roi_announced)
      thus ?thesis using ann2 by blast
    next
      assume "Stl k c \<in> set (map (oi (1::2)) outs\<^sub>\<alpha>)"
      hence "{c} \<subseteq> announced outs\<^sub>\<alpha>" by (rule Stl_in_map_roi_announced)
      thus ?thesis using ann1 by blast
    qed
  qed
  have key: "obs_reflects \<pi>' (obs_after obs ins) \<and> valid_ts obs ins
           \<and> pinned_ins dn obs ins"
  proof (cases ev)
    case (pVal p j0 w)
    have ext': "extends (pVal p j0 w) \<pi> \<pi>'" using rwf_NegSince.prems(1) unfolding pVal .
    have tauc: "\<And>j. r\<tau> \<pi>' j = r\<tau> \<pi> j" using ext' unfolding extends_def by simp
    have len: "rlength \<pi> \<le> rlength \<pi>'" by (rule extends_rlength_mono[OF ext'])
    have refl2: "obs_reflects \<pi>' obs"
      using obsref
      unfolding obs_reflects_def tauc lower_tau_cong[OF tauc] upper_tau_cong[OF tauc len] .
    have inse: "ins = rel" unfolding ins_def pVal by simp
    have oaf: "obs_after obs ins = obs" unfolding inse by (rule obs_after_no_TS[OF nts])
    have vt: "valid_ts obs ins"
      unfolding inse by (rule valid_ts_no_TS[OF refl2 relStl nts])
    have pin: "pinned_ins dn obs ins"
      unfolding inse by (rule pinned_ins_no_TS[OF refl2 dnsub relStl nts])
    show ?thesis unfolding oaf using refl2 vt pin by blast
  next
    case (pTS i t)
    have ext': "extends (pTS i t) \<pi> \<pi>'" using rwf_NegSince.prems(1) unfolding pTS .
    have tau: "\<And>j. r\<tau> \<pi>' j = (if j = i then Some t else r\<tau> \<pi> j)"
      using ext' unfolding extends_def by simp
    have vnone: "r\<tau> \<pi> i = None" using ext' unfolding extends_def by simp
    have len: "rlength \<pi> \<le> rlength \<pi>'" by (rule extends_rlength_mono[OF ext'])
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
      by (rule valid_ts_no_TS[OF refl2 relStl nts])
    have vt: "valid_ts obs ins"
      unfolding inse using cond vtrel by simp
    have pinrel: "pinned_ins dn (insert_into_obsseq i t obs) rel"
      by (rule pinned_ins_no_TS[OF refl2 dnsub relStl nts])
    have pin: "pinned_ins dn obs ins"
      unfolding inse using wf_temporal_shape_pinned[OF wf_NegSinceD_shape[OF wf]] pinrel by simp
    show ?thesis unfolding oaf using refl2 vt pin by blast
  next
    case (pStl c)
    have ext': "extends (pStl c) \<pi> \<pi>'" using rwf_NegSince.prems(1) unfolding pStl .
    have tauc: "\<And>j. r\<tau> \<pi>' j = r\<tau> \<pi> j" using ext' unfolding extends_def by simp
    have len: "rlength \<pi> \<le> rlength \<pi>'" by (rule extends_rlength_mono[OF ext'])
    have refl2: "obs_reflects \<pi>' obs"
      using obsref
      unfolding obs_reflects_def tauc lower_tau_cong[OF tauc] upper_tau_cong[OF tauc len] .
    have inse: "ins = rel" unfolding ins_def pStl by simp
    have oaf: "obs_after obs ins = obs" unfolding inse by (rule obs_after_no_TS[OF nts])
    have vt: "valid_ts obs ins"
      unfolding inse by (rule valid_ts_no_TS[OF refl2 relStl nts])
    have pin: "pinned_ins dn obs ins"
      unfolding inse by (rule pinned_ins_no_TS[OF refl2 dnsub relStl nts])
    show ?thesis unfolding oaf using refl2 vt pin by blast
  qed
  have obsref': "obs_reflects \<pi>' (obs_after obs ins)" using key by blast
  have legalts: "valid_ts obs ins" using key by blast
  have pin: "pinned_ins dn obs ins" using key by blast
  note batch = neg_since_op_steps[OF wf_NegSince_inv[OF wf] legal legalts os pin wfobs]
  from batch obtain bi' ss' where
        opeq: "op' = neg_since_op (final_dn dn ins) proj I (obs_after obs ins) attrs bi' ss'"
    and inv': "neg_since_inv I (final_dn dn ins) (obs_after obs ins)
                  (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1::2) i v \<in> set ins})
                  (oooverdicts \<pi> \<beta> \<union> {(v, i). Val (2::2) i v \<in> set ins})
                  \<alpha> \<beta> proj attrs bi' ss'"
    by blast
  have A: "oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1::2) i v \<in> set ins} = oooverdicts \<pi>' \<alpha>"
    unfolding merge1 using mono1 by blast
  have B: "oooverdicts \<pi> \<beta> \<union> {(v, i). Val (2::2) i v \<in> set ins} = oooverdicts \<pi>' \<beta>"
    unfolding merge2 using mono2 by blast
  have inv'': "neg_since_inv I (final_dn dn ins) (obs_after obs ins) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)
                 \<alpha> \<beta> proj attrs bi' ss'"
    using inv' unfolding A B .
  have wfobs': "wf_obs_seq (obs_after obs ins)" by (rule wf_obs_seq_obs_after[OF legalts wfobs])
  have wf': "wf_NegSince \<pi>' \<alpha> \<beta> (final_dn dn ins) proj I (obs_after obs ins) attrs bi' ss'"
    unfolding wf_NegSince_def wf_temporal_shape_def
    using inv''[unfolded neg_since_inv_def] fin1 fin2 wf_temporal_shapeD_fv[OF wf_NegSinceD_shape[OF wf]]
      obsref' wfobs' by blast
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
  text \<open>As the \<open>rwf_NegSince\<close> case, with the mode flipped.\<close>
  have Meq: "M = comp_op (\<lambda>k. if k = (1 :: 2) then M\<^sub>\<alpha> else M\<^sub>\<beta>)
                   (neg_until_op dn proj I obs attrs back_index sats)"
    by (rule rwf_NegUntil.hyps(1))
  have wf: "wf_NegUntil \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats"
    by (rule rwf_NegUntil.hyps(6))
  note core = wf_NegUntilD_core[OF wf]
  from core[unfolded wf_neg_gc_def] have a1: "attrs (1::2) = fv_tra \<alpha>"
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
  have relStl: "{c} \<subseteq> dset \<pi>'" if m: "Stl k c \<in> set rel" for k c
  proof -
    have ann1: "announced outs\<^sub>\<alpha> \<subseteq> dset \<pi>'"
      using cc1 compl_set_subset_dset[of \<pi>' \<alpha>] by blast
    have ann2: "announced outs\<^sub>\<beta> \<subseteq> dset \<pi>'"
      using cc2 compl_set_subset_dset[of \<pi>' \<beta>] by blast
    from m[unfolded rel_def]
    have "Stl k c \<in> set (map (oi (2::2)) outs\<^sub>\<beta>)
        \<or> Stl k c \<in> set (map (oi (1::2)) outs\<^sub>\<alpha>)" by auto
    thus ?thesis
    proof
      assume "Stl k c \<in> set (map (oi (2::2)) outs\<^sub>\<beta>)"
      hence "{c} \<subseteq> announced outs\<^sub>\<beta>" by (rule Stl_in_map_roi_announced)
      thus ?thesis using ann2 by blast
    next
      assume "Stl k c \<in> set (map (oi (1::2)) outs\<^sub>\<alpha>)"
      hence "{c} \<subseteq> announced outs\<^sub>\<alpha>" by (rule Stl_in_map_roi_announced)
      thus ?thesis using ann1 by blast
    qed
  qed
  have key: "obs_reflects \<pi>' (obs_after obs ins) \<and> valid_ts obs ins
           \<and> pinned_ins dn obs ins"
  proof (cases ev)
    case (pVal p j0 w)
    have ext': "extends (pVal p j0 w) \<pi> \<pi>'" using rwf_NegUntil.prems(1) unfolding pVal .
    have tauc: "\<And>j. r\<tau> \<pi>' j = r\<tau> \<pi> j" using ext' unfolding extends_def by simp
    have len: "rlength \<pi> \<le> rlength \<pi>'" by (rule extends_rlength_mono[OF ext'])
    have refl2: "obs_reflects \<pi>' obs"
      using obsref
      unfolding obs_reflects_def tauc lower_tau_cong[OF tauc] upper_tau_cong[OF tauc len] .
    have inse: "ins = rel" unfolding ins_def pVal by simp
    have oaf: "obs_after obs ins = obs" unfolding inse by (rule obs_after_no_TS[OF nts])
    have vt: "valid_ts obs ins"
      unfolding inse by (rule valid_ts_no_TS[OF refl2 relStl nts])
    have pin: "pinned_ins dn obs ins"
      unfolding inse by (rule pinned_ins_no_TS[OF refl2 dnsub relStl nts])
    show ?thesis unfolding oaf using refl2 vt pin by blast
  next
    case (pTS i t)
    have ext': "extends (pTS i t) \<pi> \<pi>'" using rwf_NegUntil.prems(1) unfolding pTS .
    have tau: "\<And>j. r\<tau> \<pi>' j = (if j = i then Some t else r\<tau> \<pi> j)"
      using ext' unfolding extends_def by simp
    have vnone: "r\<tau> \<pi> i = None" using ext' unfolding extends_def by simp
    have len: "rlength \<pi> \<le> rlength \<pi>'" by (rule extends_rlength_mono[OF ext'])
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
      by (rule valid_ts_no_TS[OF refl2 relStl nts])
    have vt: "valid_ts obs ins"
      unfolding inse using cond vtrel by simp
    have pinrel: "pinned_ins dn (insert_into_obsseq i t obs) rel"
      by (rule pinned_ins_no_TS[OF refl2 dnsub relStl nts])
    have pin: "pinned_ins dn obs ins"
      unfolding inse using wf_temporal_shape_pinned[OF wf_NegUntilD_shape[OF wf]] pinrel by simp
    show ?thesis unfolding oaf using refl2 vt pin by blast
  next
    case (pStl c)
    have ext': "extends (pStl c) \<pi> \<pi>'" using rwf_NegUntil.prems(1) unfolding pStl .
    have tauc: "\<And>j. r\<tau> \<pi>' j = r\<tau> \<pi> j" using ext' unfolding extends_def by simp
    have len: "rlength \<pi> \<le> rlength \<pi>'" by (rule extends_rlength_mono[OF ext'])
    have refl2: "obs_reflects \<pi>' obs"
      using obsref
      unfolding obs_reflects_def tauc lower_tau_cong[OF tauc] upper_tau_cong[OF tauc len] .
    have inse: "ins = rel" unfolding ins_def pStl by simp
    have oaf: "obs_after obs ins = obs" unfolding inse by (rule obs_after_no_TS[OF nts])
    have vt: "valid_ts obs ins"
      unfolding inse by (rule valid_ts_no_TS[OF refl2 relStl nts])
    have pin: "pinned_ins dn obs ins"
      unfolding inse by (rule pinned_ins_no_TS[OF refl2 dnsub relStl nts])
    show ?thesis unfolding oaf using refl2 vt pin by blast
  qed
  have obsref': "obs_reflects \<pi>' (obs_after obs ins)" using key by blast
  have legalts: "valid_ts obs ins" using key by blast
  have pin: "pinned_ins dn obs ins" using key by blast
  note batch = neg_until_op_steps[OF wf_NegUntil_inv[OF wf] legal legalts os pin wfobs]
  from batch obtain bi' ss' where
        opeq: "op' = neg_until_op (final_dn dn ins) proj I (obs_after obs ins) attrs bi' ss'"
    and inv': "neg_until_inv I (final_dn dn ins) (obs_after obs ins)
                  (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1::2) i v \<in> set ins})
                  (oooverdicts \<pi> \<beta> \<union> {(v, i). Val (2::2) i v \<in> set ins})
                  \<alpha> \<beta> proj attrs bi' ss'"
    by blast
  have A: "oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1::2) i v \<in> set ins} = oooverdicts \<pi>' \<alpha>"
    unfolding merge1 using mono1 by blast
  have B: "oooverdicts \<pi> \<beta> \<union> {(v, i). Val (2::2) i v \<in> set ins} = oooverdicts \<pi>' \<beta>"
    unfolding merge2 using mono2 by blast
  have inv'': "neg_until_inv I (final_dn dn ins) (obs_after obs ins) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)
                 \<alpha> \<beta> proj attrs bi' ss'"
    using inv' unfolding A B .
  have wfobs': "wf_obs_seq (obs_after obs ins)"
    by (rule wf_obs_seq_obs_after[OF legalts wfobs])
  have wf': "wf_NegUntil \<pi>' \<alpha> \<beta> (final_dn dn ins) proj I (obs_after obs ins) attrs bi' ss'"
    unfolding wf_NegUntil_def wf_temporal_shape_def
    using inv''[unfolded neg_until_inv_def] fin1 fin2 wf_temporal_shapeD_fv[OF wf_NegUntilD_shape[OF wf]]
      obsref' wfobs' by blast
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

section \<open>The batch theorem, derived from the step theorem\<close>

text \<open>\<^const>\<open>step_ok\<close> is phrased as a delta so that \<open>step_ok_trans\<close> concatenates steps;
  the batch theorem then follows by list induction.\<close>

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
