theory CorrectRefined  imports BaseRefined AntiJoinRefined AntiJoinAtomRefined NegTemporalAtomRefined UnionRefined JoinRefined FilterEqRefined ExtendEqRefined
EqualityRefined ExistsRefined PrevNextRefined SinceRefined UntilRefined NegTemporalRefined
begin

section \<open>Composition machinery for binary operators\<close>

text \<open>A binary node is @{const comp_op_r} over the two children; @{const roi} tags a child's
  outputs with its channel and feeds them to the inner operator.  The input Val-pairs / Adv-claims
  the inner operator receives on channel \<open>k\<close> are exactly the child's emitted verdicts / claims.\<close>

lemma roi_Val_mem: "(rinput.Val k' i v \<in> set (map (roi k) os)) \<longleftrightarrow> (k' = k \<and> routput.Val i v \<in> set os)"
proof (induct os)
  case (Cons a os) then show ?case by (cases a) auto
qed simp

lemma roi_Adv_mem: "(rinput.Adv k' A \<in> set (map (roi k) os)) \<longleftrightarrow> (k' = k \<and> routput.Adv A \<in> set os)"
proof (induct os)
  case (Cons a os) then show ?case by (cases a) auto
qed simp

lemma claims_of_eq_UN: "claims_of os = \<Union> {A. routput.Adv A \<in> set os}"
  by (induct os rule: claims_of.induct) auto

lemma InV_map_roi[simp]:
  "InV k' (map (roi k) os) = (if k' = k then {(v, i). routput.Val i v \<in> set os} else {})"
proof (induct os)
  case (Cons a os) then show ?case by (cases a) (auto simp: InV_Cons_Val)
qed simp

lemma InA_map_roi[simp]:
  "InA k' (map (roi k) os) = (if k' = k then claims_of os else {})"
proof (induct os)
  case (Cons a os) then show ?case by (cases a) (auto simp: InA_Cons_Adv)
qed simp

lemma InV_rii[simp]: "InV k (rii x) = {}" by (cases x) (auto simp: InV_def)
lemma InA_rii[simp]: "InA k (rii x) = {}" by (cases x) (auto simp: InA_def)

lemma InV_append[simp]: "InV k (xs @ ys) = InV k xs \<union> InV k ys" by (auto simp: InV_def)
lemma InA_append[simp]: "InA k (xs @ ys) = InA k xs \<union> InA k ys" by (auto simp: InA_def)

fun rin_D :: "('k \<Rightarrow> ('a list \<times> nat) set) \<Rightarrow> ('k, 'a) rinput list \<Rightarrow> ('k \<Rightarrow> ('a list \<times> nat) set)" where
  "rin_D D [] = D"
| "rin_D D (rinput.Val k i v # is) = rin_D D is"
| "rin_D D (rinput.Adv k A # is) = rin_D (D(k := D k \<union> A)) is"
| "rin_D D (rinput.TS tp ts # is) = rin_D D is"

lemma rvalid_inputs_append:
  "rvalid_inputs D attrs (xs @ ys) \<longleftrightarrow> rvalid_inputs D attrs xs \<and> rvalid_inputs (rin_D D xs) attrs ys"
proof (induct xs arbitrary: D)
  case (Cons a xs)
  show ?case by (cases a) (simp_all add: Cons.hyps fun_upd_def)
qed simp

text \<open>The step of a two-child @{const comp_op_r}: the children step on the monitor input, and the
  inner operator consumes the \<open>TS\<close> pass-through then each child's channel-tagged outputs.  With
  @{thm enum_2'} the fold visits channel \<open>2\<close> before \<open>1\<close>.\<close>

lemma comp_op_r_step_2:
  fixes ops :: "2 \<Rightarrow> 'a rpoperator"
  assumes \<alpha>: "step (ops 1) x = (o\<alpha>, M\<alpha>')"
  assumes \<beta>: "step (ops 2) x = (o\<beta>, M\<beta>')"
  assumes inner: "steps op (rii x @ map (roi 2) o\<beta> @ map (roi 1) o\<alpha>) = (out, op')"
  shows "step (comp_op_r ops op) x = (out, comp_op_r (ops(1 := M\<alpha>', 2 := M\<beta>')) op')"
proof -
  obtain vsi opi where si: "steps op (rii x) = (vsi, opi)" by (metis surj_pair)
  obtain vs2 op2 where s2: "steps opi (map (roi 2) o\<beta>) = (vs2, op2)" by (metis surj_pair)
  obtain vs1 op1 where s1: "steps op2 (map (roi 1) o\<alpha>) = (vs1, op1)" by (metis surj_pair)
  have io1: "out = vsi @ vs2 @ vs1" and io2: "op' = op1"
    using inner by (simp_all add: steps_append si s2 s1 Let_def split_beta)
  have fu: "ops(2 := M\<beta>', 1 := M\<alpha>') = ops(1 := M\<alpha>', 2 := M\<beta>')"
    by (rule ext) (auto simp: fun_upd_def)
  show ?thesis
    unfolding comp_op_r.sel
    by (simp add: si enum_2' \<alpha> \<beta> s2 s1 fu io1 io2 Let_def split_beta)
qed

text \<open>The unary analogue: a single child on channel @{term "0::1"} (@{thm enum_1}), the inner
  operator consumes the \<open>TS\<close> pass-through then that child's channel-\<open>0\<close> outputs.\<close>

lemma comp_op_r_step_1:
  fixes ops :: "1 \<Rightarrow> 'a rpoperator"
  assumes \<alpha>: "step (ops 0) x = (o\<alpha>, M\<alpha>')"
  assumes inner: "steps op (rii x @ map (roi 0) o\<alpha>) = (out, op')"
  shows "step (comp_op_r ops op) x = (out, comp_op_r (ops(0 := M\<alpha>')) op')"
proof -
  obtain vsi opi where si: "steps op (rii x) = (vsi, opi)" by (metis surj_pair)
  obtain vs1 op1 where s1: "steps opi (map (roi 0) o\<alpha>) = (vs1, op1)" by (metis surj_pair)
  have io1: "out = vsi @ vs1" and io2: "op' = op1"
    using inner by (simp_all add: steps_append si s1 Let_def split_beta)
  show ?thesis
    unfolding comp_op_r.sel
    by (simp add: si enum_1 \<alpha> s1 io1 io2 Let_def split_beta)
qed

text \<open>Channel locality: a channel-\<open>k\<close> batch touches only \<open>D k\<close>, so it is valid exactly against
  \<open>D k\<close> and leaves every other channel of the done-carrier untouched.\<close>

lemma rin_D_map_roi_other:
  "k' \<noteq> k \<Longrightarrow> rin_D D (map (roi k) os) k' = D k'"
proof (induct os arbitrary: D)
  case (Cons a os) then show ?case by (cases a) (auto simp: Cons)
qed simp

lemma rvalid_inputs_map_roi_cong:
  "D k = D' k \<Longrightarrow> rvalid_inputs D attrs (map (roi k) os) = rvalid_inputs D' attrs (map (roi k) os)"
proof (induct os arbitrary: D D')
  case (Cons a os)
  note IH = Cons.hyps and pk = Cons.prems
  show ?case
  proof (cases a)
    case (Val j w)
    have "rvalid_inputs D attrs (map (roi k) os) = rvalid_inputs D' attrs (map (roi k) os)"
      using IH pk by blast
    then show ?thesis using Val pk by simp
  next
    case (Adv A)
    have "(D(k := D k \<union> A)) k = (D'(k := D' k \<union> A)) k" using pk by simp
    then have "rvalid_inputs (D(k := D k \<union> A)) attrs (map (roi k) os)
             = rvalid_inputs (D'(k := D' k \<union> A)) attrs (map (roi k) os)" using IH by blast
    then show ?thesis using Adv pk by simp
  qed
qed simp

lemma rvalid_inputs_rii[simp]: "rvalid_inputs D attrs (rii x)" by (cases x) auto

lemma rin_D_rii[simp]: "rin_D D (rii x) = D" by (cases x) auto

lemma jvalid_inputs_append:
  "jvalid_inputs D attrs (xs @ ys) \<longleftrightarrow> jvalid_inputs D attrs xs \<and> jvalid_inputs (rin_D D xs) attrs ys"
proof (induct xs arbitrary: D)
  case (Cons a xs)
  show ?case by (cases a) (simp_all add: Cons.hyps fun_upd_def)
qed simp

lemma jvalid_inputs_rii[simp]: "jvalid_inputs D attrs (rii x)" by (cases x) auto

lemma jvalid_inputs_map_roi_cong:
  "D k = D' k \<Longrightarrow> jvalid_inputs D attrs (map (roi k) os) = jvalid_inputs D' attrs (map (roi k) os)"
proof (induct os arbitrary: D D')
  case (Cons a os)
  note IH = Cons.hyps and pk = Cons.prems
  show ?case
  proof (cases a)
    case (Val j w)
    have "jvalid_inputs D attrs (map (roi k) os) = jvalid_inputs D' attrs (map (roi k) os)" using IH pk by blast
    then show ?thesis using Val pk by simp
  next
    case (Adv A)
    have "(D(k := D k \<union> A)) k = (D'(k := D' k \<union> A)) k" using pk by simp
    then have "jvalid_inputs (D(k := D k \<union> A)) attrs (map (roi k) os)
             = jvalid_inputs (D'(k := D' k \<union> A)) attrs (map (roi k) os)" using IH by blast
    then show ?thesis using Adv pk by simp
  qed
qed simp

lemma Adv_sub_claims_of: "routput.Adv A \<in> set os \<Longrightarrow> A \<subseteq> claims_of os"
proof (induct os)
  case (Cons a os) then show ?case by (cases a) auto
qed simp

lemma rvalid_outputs_jvalid_inputs:
  "rvalid_outputs (D k) n os \<Longrightarrow> (\<forall>A. routput.Adv A \<in> set os \<longrightarrow> (\<forall>(v,_) \<in> A. length v = n)) \<Longrightarrow>
   n = length (attrs k) \<Longrightarrow> jvalid_inputs D attrs (map (roi k) os)"
proof (induct os arbitrary: D)
  case Nil then show ?case by simp
next
  case (Cons a os)
  show ?case
  proof (cases a)
    case (Val i v)
    have "(v, i) \<notin> D k" and "length v = n" using Cons.prems(1) Val by auto
    moreover have "jvalid_inputs D attrs (map (roi k) os)"
      using Cons.prems Val by (intro Cons.hyps) auto
    ultimately show ?thesis using Val Cons.prems(3) by simp
  next
    case (Adv A)
    have dis: "A \<inter> D k = {}" using Cons.prems(1) Adv by simp
    have lenA: "\<forall>(v,_) \<in> A. length v = n" using Cons.prems(2) Adv by simp
    have "rvalid_outputs ((D(k := D k \<union> A)) k) n os" using Cons.prems(1) Adv by simp
    then have "jvalid_inputs (D(k := D k \<union> A)) attrs (map (roi k) os)"
      using Cons.prems(2,3) Adv by (intro Cons.hyps) auto
    then show ?thesis using Adv dis lenA Cons.prems(3) by simp
  qed
qed

lemma rvalid_outputs_Val_disjoint:
  "rvalid_outputs D n os \<Longrightarrow> {(v, i). routput.Val i v \<in> set os} \<inter> D = {}"
proof (induct D n os rule: rvalid_outputs.induct)
  case (3 D n A os) then show ?case by auto
qed auto

section \<open>Correctness of the rebuilt pipeline\<close>

text \<open>The same statement shape as the original \<open>Correct.thy\<close>: a coupling invariant between
  monitor state and trace, preserved by every step, with the outputs characterised exactly.
  The trace is the refined trace itself and the protocol is \<open>extend_rt\<close>, so progress enters
  as claims over (fact, time-point) pairs.  The invariant threads both the announced
  settledness \<open>SS\<close> and the emitted-verdict set \<open>VV\<close> of each node, pinned per constructor, so
  the pipeline is proven at the per-valuation granularity of the semantics and every coarser
  instance is a special case, the per-time-point tool in particular.  The inductive predicate
  grows one constructor per rebuilt operator.\<close>

definition pred_verdicts ::
  "Formula.name \<Rightarrow> Formula.trm list \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow> (event_data list \<times> nat) set" where
  "pred_verdicts p ts \<pi> = {(map (the o v) (fv_tra (Pred p ts)), i) | v i.
      (p, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> i \<and> FV_tra (Pred p ts) \<subseteq> dom v}"

text \<open>The verdicts of a predicate are settledness-free, so this is its @{const ooomon_rt}
  verdict set at every settledness family alike.\<close>

lemma pred_verdicts_ooomon_rt:
  "pred_verdicts p ts \<pi> = {(map (the o v) (fv_tra (Pred p ts)), i) | v i.
      ooomon_rt S \<pi> v i (Pred p ts) \<and> FV_tra (Pred p ts) \<subseteq> dom v}"
  unfolding pred_verdicts_def by simp

definition pred_settled ::
  "Formula.name \<Rightarrow> Formula.trm list \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow> (event_data list \<times> nat) set" where
  "pred_settled p ts \<pi> = {(u, i). \<exists>w f. (((p, w), i) \<in> rsettled \<pi> \<or> (p, w) \<in> r\<Gamma> \<pi> i) \<and>
      Monitor.match ts w = Some f \<and> u = map (the \<circ> f) (fv_tra (Pred p ts))}"

definition pred_present ::
  "Formula.name \<Rightarrow> Formula.trm list \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow> (event_data list \<times> nat) set" where
  "pred_present p ts \<pi> = {(u, i). \<exists>w f. (p, w) \<in> r\<Gamma> \<pi> i \<and> Monitor.match ts w = Some f \<and>
      u = map (the \<circ> f) (fv_tra (Pred p ts))}"

text \<open>Over variable-and-constant argument lists a verdict tuple determines the fact it came
  from, which is what makes the per-fact claims of the trace translate injectively into
  verdict-pair claims.\<close>

lemma match_args_eq:
  assumes vc: "\<forall>t\<in>set ts. trm.is_Var t \<or> trm.is_Const t"
      and m: "Monitor.match ts w = Some f"
      and m': "Monitor.match ts w' = Some f'"
      and eq: "map (the \<circ> f) (fv_tra (Pred p ts)) = map (the \<circ> f') (fv_tra (Pred p ts))"
  shows "w = w'"
proof -
  have fvname: "fv_tra (Pred STR '''' ts) = fv_tra (Pred p ts)" by simp
  have sd: "dom f = FV_tra (Pred p ts)" "map (eval_trm f) ts = w"
    using match_SomeD[OF m vc] by (auto simp: fvname[symmetric])
  have sd': "dom f' = FV_tra (Pred p ts)" "map (eval_trm f') ts = w'"
    using match_SomeD[OF m' vc] by (auto simp: fvname[symmetric])
  have ff': "f x = f' x" if xf: "x \<in> FV_tra (Pred p ts)" for x
  proof -
    have "\<forall>t\<in>set (fv_tra (Pred p ts)). (the \<circ> f) t = (the \<circ> f') t" using eq by simp
    then have "the (f x) = the (f' x)" using xf by (auto simp: comp_def)
    moreover have "f x \<noteq> None" "f' x \<noteq> None" using sd(1) sd'(1) xf by (auto simp: domIff)
    ultimately show ?thesis by (cases "f x"; cases "f' x") auto
  qed
  have "map (eval_trm f) ts = map (eval_trm f') ts"
    by (intro map_cong refl eval_trm_cong ballI ff') (auto simp: fv_tra_def)
  then show ?thesis using sd(2) sd'(2) by simp
qed

lemma claims_of_all_Val[simp]: "claims_of (map (routput.Val i) ws) = {}"
  by (induct ws) auto

inductive wf_rstate where
  wf_Pred: "M = pred_op_r p ts (pred_present p ts \<pi>) \<Longrightarrow>
    (\<forall>t \<in> set ts. Formula.is_Const t \<or> Formula.is_Var t) \<Longrightarrow>
    wf_rstate \<pi> M (Pred p ts) (pred_settled p ts \<pi>) (pred_verdicts p ts \<pi>)"
| wf_AntiJoin: "M = comp_op_r (\<lambda>k. if k = 1 then M_\<alpha> else M_\<beta>) (antijoin_op_r dn proj bufs) \<Longrightarrow>
    wf_rstate \<pi> M_\<alpha> \<alpha> dn\<alpha> ooov\<alpha> \<Longrightarrow>
    wf_rstate \<pi> M_\<beta> \<beta> dn\<beta> ooov\<beta> \<Longrightarrow>
    wf_antijoini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn proj attrs bufs \<Longrightarrow>
    \<not> atomic_tra \<beta> \<Longrightarrow>
    wf_rstate \<pi> M (AntiJoin \<alpha> \<beta>) (SSA dn\<alpha> dn\<beta> proj) (VVA ooov\<alpha> ooov\<beta> dn\<beta> proj)"
| wf_AntiJoinAtom: "M = comp_op_r (\<lambda>k. if k = 1 then M_\<alpha> else M_\<beta>) (antijoin_atom_op_r n dn proj v\<beta>s bufs) \<Longrightarrow>
    wf_rstate \<pi> M_\<alpha> \<alpha> dn\<alpha> ooov\<alpha> \<Longrightarrow>
    wf_rstate \<pi> M_\<beta> (Pred r ts) dn\<beta> ooov\<beta> \<Longrightarrow>
    wf_antijoin_atomi_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> (Pred r ts) n dn proj attrs v\<beta>s bufs \<Longrightarrow>
    wf_rstate \<pi> M (AntiJoin \<alpha> (Pred r ts)) (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n) (VVA ooov\<alpha> ooov\<beta> dn\<beta> proj)"
| wf_Union: "M = comp_op_r (\<lambda>k. if k = 1 then M_\<alpha> else M_\<beta>) (union_op_r dn attrs X) \<Longrightarrow>
    wf_rstate \<pi> M_\<alpha> \<alpha> dn\<alpha> ooov\<alpha> \<Longrightarrow>
    wf_rstate \<pi> M_\<beta> \<beta> dn\<beta> ooov\<beta> \<Longrightarrow>
    wf_unioni_r dn\<alpha> dn\<beta> (UNION attrs ooov\<alpha> ooov\<beta>) \<alpha> \<beta> dn attrs X \<Longrightarrow>
    wf_rstate \<pi> M (Union \<alpha> \<beta>) (SSU dn\<alpha> dn\<beta> attrs) (UNION attrs ooov\<alpha> ooov\<beta>)"
| wf_Join: "M = comp_op_r (\<lambda>k. if k = 1 then M_\<alpha> else M_\<beta>) (join_op_r dn attrs bufs) \<Longrightarrow>
    wf_rstate \<pi> M_\<alpha> \<alpha> dn\<alpha> ooov\<alpha> \<Longrightarrow>
    wf_rstate \<pi> M_\<beta> \<beta> dn\<beta> ooov\<beta> \<Longrightarrow>
    wf_joini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn attrs bufs \<Longrightarrow>
    wf_rstate \<pi> M (Join \<alpha> \<beta>) (SSJ dn\<alpha> dn\<beta> attrs) (JOIN attrs ooov\<alpha> ooov\<beta>)"
| wf_FilterEq: "M = comp_op_r (\<lambda>k::1. M_\<alpha>) (filtereq_op_r attrs neg t1 t2) \<Longrightarrow>
    wf_rstate \<pi> M_\<alpha> \<alpha> dn\<alpha> ooov\<alpha> \<Longrightarrow>
    attrs = fv_tra \<alpha> \<Longrightarrow>
    Formula.fv_trm t1 \<subseteq> FV_tra \<alpha> \<Longrightarrow>
    Formula.fv_trm t2 \<subseteq> FV_tra \<alpha> \<Longrightarrow>
    wf_rstate \<pi> M (FilterEq \<alpha> neg t1 t2) dn\<alpha> (FILTER neg t1 t2 attrs ooov\<alpha>)"
| wf_ExtendEq: "M = comp_op_r (\<lambda>k::1. M_\<alpha>) (extendeq_op_r attrs out_attrs x t) \<Longrightarrow>
    wf_rstate \<pi> M_\<alpha> \<alpha> dn\<alpha> ooov\<alpha> \<Longrightarrow>
    attrs = fv_tra \<alpha> \<Longrightarrow>
    out_attrs = fv_tra (ExtendEq \<alpha> x t) \<Longrightarrow>
    Formula.fv_trm t \<subseteq> FV_tra \<alpha> \<Longrightarrow>
    wf_rstate \<pi> M (ExtendEq \<alpha> x t) (CYL out_attrs attrs dn\<alpha>) (EXTEND out_attrs attrs x t ooov\<alpha>)"
| wf_Equality: "M = equality_op_r t1 t2 \<Longrightarrow>
    wf_tra (Equality t1 t2) \<Longrightarrow>
    wf_rstate \<pi> M (Equality t1 t2) (equality_settled t1 t2 \<pi>) (equality_verdicts t1 t2 \<pi>)"
| wf_Exists: "M = comp_op_r (\<lambda>k::1. M_\<alpha>) (exists_op_r attrs dn\<alpha> X) \<Longrightarrow>
    wf_rstate \<pi> M_\<alpha> \<alpha> dn\<alpha> ooov\<alpha> \<Longrightarrow>
    wf_existsi_r \<alpha> ooov\<alpha> attrs X \<Longrightarrow>
    wf_rstate \<pi> M (Exists \<alpha>) (SSE attrs dn\<alpha>) (EXISTS attrs ooov\<alpha>)"
| wf_Prev: "M = comp_op_r (\<lambda>k::1. M_\<beta>) (prev_op_r I n obs dn\<beta> pend) \<Longrightarrow>
    wf_rstate \<pi> M_\<beta> \<beta> dn\<beta> ooov\<beta> \<Longrightarrow>
    wf_previ_r I obs dn\<beta> ooov\<beta> n pend \<Longrightarrow>
    robs_reflects \<pi> obs \<Longrightarrow>
    n = card (FV_tra \<beta>) \<Longrightarrow>
    wf_rstate \<pi> M (Prev I \<beta>) (prev_settled (r\<tau> \<pi>) n dn\<beta>) (prev_emitted I (r\<tau> \<pi>) ooov\<beta>)"
| wf_Next: "M = comp_op_r (\<lambda>k::1. M_\<beta>) (next_op_r I n obs dn\<beta> pend) \<Longrightarrow>
    wf_rstate \<pi> M_\<beta> \<beta> dn\<beta> ooov\<beta> \<Longrightarrow>
    wf_nexti_r I obs dn\<beta> ooov\<beta> n pend \<Longrightarrow>
    robs_reflects \<pi> obs \<Longrightarrow>
    n = card (FV_tra \<beta>) \<Longrightarrow>
    wf_rstate \<pi> M (Next I \<beta>) (next_settled (r\<tau> \<pi>) n dn\<beta>) (next_emitted I (r\<tau> \<pi>) ooov\<beta>)"
| wf_Since: "M = comp_op_r (\<lambda>k. if k = 1 then M_\<alpha> else M_\<beta>)
      (relayout_op outp (since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)) \<Longrightarrow>
    wf_rstate \<pi> M_\<alpha> \<alpha> dn\<alpha> ooov\<alpha> \<Longrightarrow>
    wf_rstate \<pi> M_\<beta> \<beta> dn\<beta> ooov\<beta> \<Longrightarrow>
    wf_sincei_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta> \<Longrightarrow>
    robs_reflects \<pi> obs \<Longrightarrow>
    n = card (FV_tra \<beta>) \<Longrightarrow>
    proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) \<Longrightarrow>
    outp = perm_tuple (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>)) \<Longrightarrow>
    FV_tra \<alpha> \<subseteq> FV_tra \<beta> \<Longrightarrow>
    wf_rstate \<pi> M (Since \<alpha> I \<beta>)
      (apfst outp ` since_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>)
      (apfst outp ` since_emitted proj I (r\<tau> \<pi>) ooov\<alpha> ooov\<beta>)"
| wf_Until: "M = comp_op_r (\<lambda>k. if k = 1 then M_\<alpha> else M_\<beta>)
      (relayout_op outp (until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)) \<Longrightarrow>
    wf_rstate \<pi> M_\<alpha> \<alpha> dn\<alpha> ooov\<alpha> \<Longrightarrow>
    wf_rstate \<pi> M_\<beta> \<beta> dn\<beta> ooov\<beta> \<Longrightarrow>
    wf_untili_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta> \<Longrightarrow>
    robs_reflects \<pi> obs \<Longrightarrow>
    n = card (FV_tra \<beta>) \<Longrightarrow>
    proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) \<Longrightarrow>
    outp = perm_tuple (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>)) \<Longrightarrow>
    FV_tra \<alpha> \<subseteq> FV_tra \<beta> \<Longrightarrow>
    wf_rstate \<pi> M (Until \<alpha> I \<beta>)
      (apfst outp ` until_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>)
      (apfst outp ` until_emitted proj I (r\<tau> \<pi>) ooov\<alpha> ooov\<beta>)"
| wf_NegSince: "M = comp_op_r (\<lambda>k. if k = 1 then M_\<alpha> else M_\<beta>)
      (relayout_op outp (negsince_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)) \<Longrightarrow>
    wf_rstate \<pi> M_\<alpha> \<alpha> dn\<alpha> ooov\<alpha> \<Longrightarrow>
    wf_rstate \<pi> M_\<beta> \<beta> dn\<beta> ooov\<beta> \<Longrightarrow>
    wf_negi_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta> \<Longrightarrow>
    robs_reflects \<pi> obs \<Longrightarrow>
    n = card (FV_tra \<beta>) \<Longrightarrow>
    proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) \<Longrightarrow>
    outp = perm_tuple (fv_tra \<beta>) (fv_tra (NegSince \<alpha> I \<beta>)) \<Longrightarrow>
    FV_tra \<alpha> \<subseteq> FV_tra \<beta> \<Longrightarrow>
    \<not> atomic_tra \<alpha> \<Longrightarrow>
    wf_rstate \<pi> M (NegSince \<alpha> I \<beta>)
      (apfst outp ` since_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>)
      (apfst outp ` negsince_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>)"
| wf_NegSinceAtom: "M = comp_op_r (\<lambda>k. if k = 1 then M_\<alpha> else M_\<beta>)
      (relayout_op outp (negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)) \<Longrightarrow>
    wf_rstate \<pi> M_\<alpha> (Pred r ts) dn\<alpha> ooov\<alpha> \<Longrightarrow>
    wf_rstate \<pi> M_\<beta> \<beta> dn\<beta> ooov\<beta> \<Longrightarrow>
    wf_negi_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta> \<Longrightarrow>
    robs_reflects \<pi> obs \<Longrightarrow>
    n = card (FV_tra \<beta>) \<Longrightarrow>
    proj = perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts)) \<Longrightarrow>
    outp = perm_tuple (fv_tra \<beta>) (fv_tra (NegSince (Pred r ts) I \<beta>)) \<Longrightarrow>
    FV_tra (Pred r ts) \<subseteq> FV_tra \<beta> \<Longrightarrow>
    wf_rstate \<pi> M (NegSince (Pred r ts) I \<beta>)
      (apfst outp ` nssn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> ooov\<alpha>)
      (apfst outp ` negsince_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>)"
| wf_NegUntil: "M = comp_op_r (\<lambda>k. if k = 1 then M_\<alpha> else M_\<beta>)
      (relayout_op outp (neguntil_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)) \<Longrightarrow>
    wf_rstate \<pi> M_\<alpha> \<alpha> dn\<alpha> ooov\<alpha> \<Longrightarrow>
    wf_rstate \<pi> M_\<beta> \<beta> dn\<beta> ooov\<beta> \<Longrightarrow>
    wf_negi_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta> \<Longrightarrow>
    robs_reflects \<pi> obs \<Longrightarrow>
    n = card (FV_tra \<beta>) \<Longrightarrow>
    proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) \<Longrightarrow>
    outp = perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil \<alpha> I \<beta>)) \<Longrightarrow>
    FV_tra \<alpha> \<subseteq> FV_tra \<beta> \<Longrightarrow>
    \<not> atomic_tra \<alpha> \<Longrightarrow>
    wf_rstate \<pi> M (NegUntil \<alpha> I \<beta>)
      (apfst outp ` until_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>)
      (apfst outp ` neguntil_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>)"
| wf_NegUntilAtom: "M = comp_op_r (\<lambda>k. if k = 1 then M_\<alpha> else M_\<beta>)
      (relayout_op outp (neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)) \<Longrightarrow>
    wf_rstate \<pi> M_\<alpha> (Pred r ts) dn\<alpha> ooov\<alpha> \<Longrightarrow>
    wf_rstate \<pi> M_\<beta> \<beta> dn\<beta> ooov\<beta> \<Longrightarrow>
    wf_negi_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta> \<Longrightarrow>
    robs_reflects \<pi> obs \<Longrightarrow>
    n = card (FV_tra \<beta>) \<Longrightarrow>
    proj = perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts)) \<Longrightarrow>
    outp = perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil (Pred r ts) I \<beta>)) \<Longrightarrow>
    FV_tra (Pred r ts) \<subseteq> FV_tra \<beta> \<Longrightarrow>
    wf_rstate \<pi> M (NegUntil (Pred r ts) I \<beta>)
      (apfst outp ` nusn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> ooov\<alpha>)
      (apfst outp ` neguntil_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>)"

lemma r\<tau>_Some_rlength': "r\<tau> \<pi> i = Some t \<Longrightarrow> i < rlength \<pi>"
  by (simp add: r\<tau>_Some_rlength)

lemma since_settled_index_rlength:
  assumes "(v, i) \<in> since_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>"
  shows "i < rlength \<pi>"
proof -
  have "r\<tau> \<pi> i \<noteq> None" using assms unfolding since_settled_def by auto
  then show ?thesis by (rule r\<tau>_Some_rlength)
qed

lemma until_settled_index_rlength:
  assumes "(v, i) \<in> until_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>"
  shows "i < rlength \<pi>"
proof -
  have "r\<tau> \<pi> i \<noteq> None" using assms unfolding until_settled_def by auto
  then show ?thesis by (rule r\<tau>_Some_rlength)
qed

lemma SSE_pbnd:
  assumes d: "distinct attrs" and pb: "pbnd dn"
  shows "pbnd (SSE attrs dn)"
proof -
  obtain N where N: "\<forall>(a, k) \<in> dn. k < N" using pb unfolding pbnd_def by blast
  have "\<forall>(u, i) \<in> SSE attrs dn. i < N"
  proof clarify
    fix u i assume "(u, i) \<in> SSE attrs dn"
    then have len: "length u = length (filter (\<lambda>x. x \<noteq> 0) attrs)"
      and allv: "\<forall>v. length v = length attrs \<and>
          perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) v = u \<longrightarrow> (v, i) \<in> dn"
      unfolding SSE_def by auto
    define f where "f = the \<circ> (Map.empty(filter (\<lambda>x. x \<noteq> 0) attrs [\<mapsto>] u))"
    define v where "v = map f attrs"
    have lv: "length v = length attrs" unfolding v_def by simp
    have pv: "perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) v = u"
    proof -
      have sub: "set (filter (\<lambda>x. x \<noteq> 0) attrs) \<subseteq> set attrs" by auto
      have "perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) v = map f (filter (\<lambda>x. x \<noteq> 0) attrs)"
        unfolding v_def by (rule perm_tuple_restrict[OF sub])
      also have "\<dots> = u"
        unfolding f_def using len d by (simp add: map_upds_map_same distinct_filter)
      finally show ?thesis .
    qed
    have "(v, i) \<in> dn" using allv lv pv by blast
    then show "i < N" using N by auto
  qed
  then show ?thesis unfolding pbnd_def by blast
qed

lemma wf_rstate_SS_pbnd:
  "wf_rstate \<pi> M \<phi> SS VV \<Longrightarrow> pbnd SS"
proof (induction rule: wf_rstate.induct)
  case (wf_Pred M p ts \<pi>)
  show ?case unfolding pbnd_def
    by (rule exI[of _ "rlength \<pi>"]) (auto simp: pred_settled_def dest: rsettled_rlength r\<Gamma>_rlength)
next
  case (wf_AntiJoin M M_\<alpha> M_\<beta> dn proj bufs \<pi> \<alpha> dn\<alpha> ooov\<alpha> \<beta> dn\<beta> ooov\<beta> attrs)
  have "SSA dn\<alpha> dn\<beta> proj \<subseteq> dn\<alpha>" by (auto simp: SSA_def)
  then show ?case using pbnd_subset wf_AntiJoin.IH(1) by blast
next
  case (wf_AntiJoinAtom M M_\<alpha> M_\<beta> n dn proj v\<beta>s bufs \<pi> \<alpha> dn\<alpha> ooov\<alpha> r ts dn\<beta> ooov\<beta> attrs)
  have ov: "ooov\<beta> = pred_verdicts r ts \<pi>"
    by (rule wf_rstate.cases[OF wf_AntiJoinAtom.hyps(3)]) auto
  have pe: "pbnd (ESCA ooov\<beta> proj n)"
    unfolding pbnd_def
  proof (rule exI[of _ "rlength \<pi>"], clarify)
    fix a k assume "(a, k) \<in> ESCA ooov\<beta> proj n"
    then have "(proj a, k) \<in> pred_verdicts r ts \<pi>" using ov by (auto simp: ESCA_def)
    then show "k < rlength \<pi>" by (auto simp: pred_verdicts_def dest: r\<Gamma>_rlength)
  qed
  have "SSA dn\<alpha> dn\<beta> proj \<subseteq> dn\<alpha>" by (auto simp: SSA_def)
  then have ps: "pbnd (SSA dn\<alpha> dn\<beta> proj)" using pbnd_subset wf_AntiJoinAtom.IH(1) by blast
  show ?case unfolding SSAE_def by (rule pbnd_Un[OF ps pe])
next
  case (wf_Union M M_\<alpha> M_\<beta> dn attrs X \<pi> \<alpha> dn\<alpha> ooov\<alpha> \<beta> dn\<beta> ooov\<beta>)
  have "SSU dn\<alpha> dn\<beta> attrs \<subseteq> dn\<alpha>" by (auto simp: SSU_def)
  then show ?case using pbnd_subset wf_Union.IH(1) by blast
next
  case (wf_Join M M_\<alpha> M_\<beta> dn attrs bufs \<pi> \<alpha> dn\<alpha> ooov\<alpha> \<beta> dn\<beta> ooov\<beta>)
  obtain N where N: "\<forall>(a, k) \<in> dn\<alpha>. k < N" using wf_Join.IH(1) unfolding pbnd_def by blast
  have "\<forall>(u, i) \<in> SSJ dn\<alpha> dn\<beta> attrs. i < N" using N by (fastforce simp: SSJ_def JOIN_def)
  then show ?case unfolding pbnd_def by blast
next
  case (wf_FilterEq M M_\<alpha> attrs neg t1 t2 \<pi> \<alpha> dn\<alpha> ooov\<alpha>)
  show ?case using wf_FilterEq.IH by simp
next
  case (wf_ExtendEq M M_\<alpha> attrs out_attrs x t \<pi> \<alpha> dn\<alpha> ooov\<alpha>)
  obtain N where N: "\<forall>(a, k) \<in> dn\<alpha>. k < N" using wf_ExtendEq.IH unfolding pbnd_def by blast
  have "\<forall>(u, i) \<in> CYL out_attrs attrs dn\<alpha>. i < N" using N by (fastforce simp: CYL_def)
  then show ?case unfolding pbnd_def by blast
next
  case (wf_Equality M t1 t2 \<pi>)
  show ?case unfolding pbnd_def
    by (rule exI[of _ "rlength \<pi>"]) (auto simp: equality_settled_def dest: r\<tau>_Some_rlength')
next
  case (wf_Exists M M_\<alpha> attrs dn\<alpha> X \<pi> \<alpha> ooov\<alpha>)
  have "attrs = fv_tra \<alpha>" using wf_Exists.hyps(3) unfolding wf_existsi_r_def by simp
  then have d: "distinct attrs" by (simp add: distinct_fv_tra)
  show ?case by (rule SSE_pbnd[OF d wf_Exists.IH])
next
  case (wf_Prev M M_\<beta> I n obs dn\<beta> pend \<pi> \<beta> ooov\<beta>)
  show ?case unfolding pbnd_def
    by (rule exI[of _ "rlength \<pi>"]) (auto simp: prev_settled_def dest: r\<tau>_Some_rlength')
next
  case (wf_Next M M_\<beta> I n obs dn\<beta> pend \<pi> \<beta> ooov\<beta>)
  show ?case unfolding pbnd_def
    by (rule exI[of _ "rlength \<pi>"]) (auto simp: next_settled_def dest: r\<tau>_Some_rlength')
next
  case (wf_Since M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> \<alpha> ooov\<alpha> \<beta> ooov\<beta>)
  have "\<forall>(u, i) \<in> apfst outp ` since_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>. i < rlength \<pi>"
    using since_settled_index_rlength by fastforce
  then show ?case unfolding pbnd_def by blast
next
  case (wf_Until M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> \<alpha> ooov\<alpha> \<beta> ooov\<beta>)
  have "\<forall>(u, i) \<in> apfst outp ` until_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>. i < rlength \<pi>"
    using until_settled_index_rlength by fastforce
  then show ?case unfolding pbnd_def by blast
next
  case (wf_NegSince M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> \<alpha> ooov\<alpha> \<beta> ooov\<beta>)
  have "\<forall>(u, i) \<in> apfst outp ` since_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>. i < rlength \<pi>"
    using since_settled_index_rlength by fastforce
  then show ?case unfolding pbnd_def by blast
next
  case (wf_NegUntil M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> \<alpha> ooov\<alpha> \<beta> ooov\<beta>)
  have "\<forall>(u, i) \<in> apfst outp ` until_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>. i < rlength \<pi>"
    using until_settled_index_rlength by fastforce
  then show ?case unfolding pbnd_def by blast
next
  case (wf_NegSinceAtom M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> r ts ooov\<alpha> \<beta> ooov\<beta>)
  have ov: "ooov\<alpha> = pred_verdicts r ts \<pi>"
    by (rule wf_rstate.cases[OF wf_NegSinceAtom.hyps(2)]) auto
  have bnd: "\<forall>(a, m) \<in> ooov\<alpha>. m < rlength \<pi>"
    unfolding ov by (auto simp: pred_verdicts_def dest: r\<Gamma>_rlength)
  have bound: "i < Suc (rlength \<pi>)"
    if "(u, i) \<in> apfst outp ` nssn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> ooov\<alpha>" for u i
  proof -
    from that obtain p where pS: "p \<in> nssn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> ooov\<alpha>"
      and up: "(u, i) = apfst outp p" by blast
    then obtain w where "(w, i) \<in> nssn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> ooov\<alpha>" by (cases p) auto
    then consider "(w, i) \<in> since_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>"
      | "(w, i) \<in> nkill_past proj I (r\<tau> \<pi>) n ooov\<alpha>" unfolding nssn_def by blast
    then show ?thesis
    proof cases
      case 1 then show ?thesis using since_settled_index_rlength by fastforce
    next
      case 2 then show ?thesis using nkill_past_index_rlength[OF _ bnd] by fastforce
    qed
  qed
  show ?case unfolding pbnd_def using bound by blast
next
  case (wf_NegUntilAtom M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> r ts ooov\<alpha> \<beta> ooov\<beta>)
  have ov: "ooov\<alpha> = pred_verdicts r ts \<pi>"
    by (rule wf_rstate.cases[OF wf_NegUntilAtom.hyps(2)]) auto
  have bnd: "\<forall>(a, m) \<in> ooov\<alpha>. m < rlength \<pi>"
    unfolding ov by (auto simp: pred_verdicts_def dest: r\<Gamma>_rlength)
  have bound: "i < Suc (rlength \<pi>)"
    if "(u, i) \<in> apfst outp ` nusn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> ooov\<alpha>" for u i
  proof -
    from that obtain p where pS: "p \<in> nusn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> ooov\<alpha>"
      and up: "(u, i) = apfst outp p" by blast
    then obtain w where "(w, i) \<in> nusn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> ooov\<alpha>" by (cases p) auto
    then consider "(w, i) \<in> until_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>"
      | "(w, i) \<in> nkill_fut proj I (r\<tau> \<pi>) n ooov\<alpha>" unfolding nusn_def by blast
    then show ?thesis
    proof cases
      case 1 then show ?thesis using until_settled_index_rlength by fastforce
    next
      case 2 then show ?thesis using nkill_fut_index_rlength[OF _ bnd] by fastforce
    qed
  qed
  show ?case unfolding pbnd_def using bound by blast
qed

lemma wf_rstate_SS_arity:
  "wf_rstate \<pi> M \<phi> SS VV \<Longrightarrow> \<forall>(v, i) \<in> SS. length v = card (FV_tra \<phi>)"
proof (induction rule: wf_rstate.induct)
  case (wf_Pred M p ts \<pi>)
  show ?case
  proof clarify
    fix v i assume "(v, i) \<in> pred_settled p ts \<pi>"
    then obtain w f where veq: "v = map (the \<circ> f) (fv_tra (Pred p ts))" by (auto simp: pred_settled_def)
    show "length v = card (FV_tra (Pred p ts))"
      unfolding veq by (metis distinct_card distinct_fv_tra length_map)
  qed
next
  case (wf_AntiJoin M M_\<alpha> M_\<beta> dn proj bufs \<pi> \<alpha> dn\<alpha> ooov\<alpha> \<beta> dn\<beta> ooov\<beta> attrs)
  have fvsub: "FV_tra \<beta> \<subseteq> FV_tra \<alpha>" using wf_AntiJoin.hyps(4) unfolding wf_antijoini_r_def by simp
  have fveq: "FV_tra (AntiJoin \<alpha> \<beta>) = FV_tra \<alpha>"
    using sane_union_absorb[OF fvsub distinct_fv_tra] by simp
  show ?case
  proof clarify
    fix v i assume "(v, i) \<in> SSA dn\<alpha> dn\<beta> proj"
    then have "(v, i) \<in> dn\<alpha>" by (auto simp: SSA_def)
    then have "length v = card (FV_tra \<alpha>)" using wf_AntiJoin.IH(1) by auto
    then show "length v = card (FV_tra (AntiJoin \<alpha> \<beta>))" using fveq by simp
  qed
next
  case (wf_AntiJoinAtom M M_\<alpha> M_\<beta> n dn proj v\<beta>s bufs \<pi> \<alpha> dn\<alpha> ooov\<alpha> r ts dn\<beta> ooov\<beta> attrs)
  have fvsub: "FV_tra (Pred r ts) \<subseteq> FV_tra \<alpha>" and neq: "n = length (attrs (1::2))"
    and at1: "attrs (1::2) = fv_tra \<alpha>"
    using wf_AntiJoinAtom.hyps(4) unfolding wf_antijoin_atomi_r_def by simp_all
  have fveq: "FV_tra (AntiJoin \<alpha> (Pred r ts)) = FV_tra \<alpha>"
    using sane_union_absorb[OF fvsub distinct_fv_tra] by simp
  have ncard: "card (FV_tra \<alpha>) = length (attrs 1)" unfolding at1 by (simp add: distinct_card)
  show ?case
  proof clarify
    fix v i assume "(v, i) \<in> SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n"
    then consider "(v, i) \<in> dn\<alpha>" | "length v = n"
      unfolding SSAE_def SSA_def ESCA_def by auto
    then show "length v = card (FV_tra (AntiJoin \<alpha> (Pred r ts)))"
    proof cases
      case 1
      then have "length v = card (FV_tra \<alpha>)" using wf_AntiJoinAtom.IH(1) by auto
      then show ?thesis using fveq by simp
    next
      case 2
      then show ?thesis using neq ncard fveq by simp
    qed
  qed
next
  case (wf_Union M M_\<alpha> M_\<beta> dn attrs X \<pi> \<alpha> dn\<alpha> ooov\<alpha> \<beta> dn\<beta> ooov\<beta>)
  have fveq\<alpha>\<beta>: "FV_tra \<alpha> = FV_tra \<beta>" using wf_Union.hyps(4) unfolding wf_unioni_r_def by simp
  have sub: "FV_tra \<beta> \<subseteq> FV_tra \<alpha>" using fveq\<alpha>\<beta> by blast
  have fveq: "FV_tra (Union \<alpha> \<beta>) = FV_tra \<alpha>"
    using sane_union_absorb[OF sub distinct_fv_tra] by simp
  show ?case
  proof clarify
    fix v i assume "(v, i) \<in> SSU dn\<alpha> dn\<beta> attrs"
    then have "(v, i) \<in> dn\<alpha>" by (auto simp: SSU_def)
    then have "length v = card (FV_tra \<alpha>)" using wf_Union.IH(1) by auto
    then show "length v = card (FV_tra (Union \<alpha> \<beta>))" using fveq by simp
  qed
next
  case (wf_Join M M_\<alpha> M_\<beta> dn attrs bufs \<pi> \<alpha> dn\<alpha> ooov\<alpha> \<beta> dn\<beta> ooov\<beta>)
  have at1: "attrs 1 = fv_tra \<alpha>" and at2: "attrs 2 = fv_tra \<beta>"
    using wf_Join.hyps(4) unfolding wf_joini_r_def by simp_all
  have cardj: "card (FV_tra (Join \<alpha> \<beta>)) = length (sane_union (attrs 1) (attrs 2))"
    unfolding at1 at2 using distinct_card[OF distinct_fv_tra, of "Join \<alpha> \<beta>"] by (simp del: set_fv_tra)
  show ?case
  proof clarify
    fix v i assume "(v, i) \<in> SSJ dn\<alpha> dn\<beta> attrs"
    then have "length v = length (sane_union (attrs 1) (attrs 2))"
      unfolding SSJ_def by (auto simp: JOIN_def)
    then show "length v = card (FV_tra (Join \<alpha> \<beta>))" unfolding cardj .
  qed
next
  case (wf_FilterEq M M_\<alpha> attrs neg t1 t2 \<pi> \<alpha> dn\<alpha> ooov\<alpha>)
  have fveq: "FV_tra (FilterEq \<alpha> neg t1 t2) = FV_tra \<alpha>"
    using fv_tra_FilterEq[OF wf_FilterEq.hyps(4) wf_FilterEq.hyps(5)] by simp
  show ?case
  proof clarify
    fix v i assume "(v, i) \<in> dn\<alpha>"
    then have "length v = card (FV_tra \<alpha>)" using wf_FilterEq.IH by auto
    then show "length v = card (FV_tra (FilterEq \<alpha> neg t1 t2))" using fveq by simp
  qed
next
  case (wf_ExtendEq M M_\<alpha> attrs out_attrs x t \<pi> \<alpha> dn\<alpha> ooov\<alpha>)
  have oa: "out_attrs = fv_tra (ExtendEq \<alpha> x t)" by (rule wf_ExtendEq.hyps(4))
  have cardE: "card (FV_tra (ExtendEq \<alpha> x t)) = length out_attrs"
    unfolding oa by (simp add: distinct_card[OF distinct_fv_tra] del: set_fv_tra)
  show ?case
  proof clarify
    fix v i assume "(v, i) \<in> CYL out_attrs attrs dn\<alpha>"
    then have "length v = length out_attrs" by (auto simp: CYL_def)
    then show "length v = card (FV_tra (ExtendEq \<alpha> x t))" using cardE by simp
  qed
next
  case (wf_Equality M t1 t2 \<pi>)
  have cardEq: "card (FV_tra (Equality t1 t2)) = length (fv_tra (Equality t1 t2))"
    using distinct_card[OF distinct_fv_tra, of "Equality t1 t2"] by (simp del: set_fv_tra)
  show ?case
  proof clarify
    fix v i assume "(v, i) \<in> equality_settled t1 t2 \<pi>"
    then have "length v = length (fv_tra (Equality t1 t2))" by (auto simp: equality_settled_def)
    then show "length v = card (FV_tra (Equality t1 t2))" using cardEq by simp
  qed
next
  case (wf_Exists M M_\<alpha> attrs dn\<alpha> X \<pi> \<alpha> ooov\<alpha>)
  have attrs_eq: "attrs = fv_tra \<alpha>" using wf_Exists.hyps(3) unfolding wf_existsi_r_def by simp
  have cardE: "card (FV_tra (Exists \<alpha>)) = length (filter (\<lambda>x. x \<noteq> 0) attrs)"
    unfolding attrs_eq by (rule card_FV_tra_Exists)
  show ?case
  proof clarify
    fix v i assume "(v, i) \<in> SSE attrs dn\<alpha>"
    then have "length v = length (filter (\<lambda>x. x \<noteq> 0) attrs)" by (rule SSE_length)
    then show "length v = card (FV_tra (Exists \<alpha>))" using cardE by simp
  qed
next
  case (wf_Prev M M_\<beta> I n obs dn\<beta> pend \<pi> \<beta> ooov\<beta>)
  show ?case using wf_Prev.hyps(5) by (auto simp: prev_settled_def fv_tra_def)
next
  case (wf_Next M M_\<beta> I n obs dn\<beta> pend \<pi> \<beta> ooov\<beta>)
  show ?case using wf_Next.hyps(5) by (auto simp: next_settled_def fv_tra_def)
next
  case (wf_Since M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> \<alpha> ooov\<alpha> \<beta> ooov\<beta>)
  have cardl: "card (FV_tra (Since \<alpha> I \<beta>)) = length (fv_tra (Since \<alpha> I \<beta>))"
    by (metis distinct_card distinct_fv_tra)
  show ?case unfolding wf_Since.hyps(8) cardl by (auto simp: since_settled_def)
next
  case (wf_Until M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> \<alpha> ooov\<alpha> \<beta> ooov\<beta>)
  have cardl: "card (FV_tra (Until \<alpha> I \<beta>)) = length (fv_tra (Until \<alpha> I \<beta>))"
    by (metis distinct_card distinct_fv_tra)
  show ?case unfolding wf_Until.hyps(8) cardl by (auto simp: until_settled_def)
next
  case (wf_NegSince M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> \<alpha> ooov\<alpha> \<beta> ooov\<beta>)
  have cardl: "card (FV_tra (NegSince \<alpha> I \<beta>)) = length (fv_tra (NegSince \<alpha> I \<beta>))"
    by (metis distinct_card distinct_fv_tra)
  show ?case unfolding wf_NegSince.hyps(8) cardl by (auto simp: since_settled_def)
next
  case (wf_NegUntil M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> \<alpha> ooov\<alpha> \<beta> ooov\<beta>)
  have cardl: "card (FV_tra (NegUntil \<alpha> I \<beta>)) = length (fv_tra (NegUntil \<alpha> I \<beta>))"
    by (metis distinct_card distinct_fv_tra)
  show ?case unfolding wf_NegUntil.hyps(8) cardl by (auto simp: until_settled_def)
next
  case (wf_NegSinceAtom M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> r ts ooov\<alpha> \<beta> ooov\<beta>)
  have cardl: "card (FV_tra (NegSince (Pred r ts) I \<beta>)) = length (fv_tra (NegSince (Pred r ts) I \<beta>))"
    by (metis distinct_card distinct_fv_tra)
  show ?case unfolding wf_NegSinceAtom.hyps(8) cardl
    by (auto simp: nssn_def since_settled_def nkill_past_def)
next
  case (wf_NegUntilAtom M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> r ts ooov\<alpha> \<beta> ooov\<beta>)
  have cardl: "card (FV_tra (NegUntil (Pred r ts) I \<beta>)) = length (fv_tra (NegUntil (Pred r ts) I \<beta>))"
    by (metis distinct_card distinct_fv_tra)
  show ?case unfolding wf_NegUntilAtom.hyps(8) cardl
    by (auto simp: nusn_def until_settled_def nkill_fut_def)
qed

lemma wf_rstate_VV_arity:
  "wf_rstate \<pi> M \<phi> SS VV \<Longrightarrow> \<forall>(v, i) \<in> VV. length v = card (FV_tra \<phi>)"
proof (induction rule: wf_rstate.induct)
  case (wf_Pred M p ts \<pi>)
  show ?case
  proof clarify
    fix v i assume "(v, i) \<in> pred_verdicts p ts \<pi>"
    then obtain u where veq: "v = map (the \<circ> u) (fv_tra (Pred p ts))" by (auto simp: pred_verdicts_def)
    show "length v = card (FV_tra (Pred p ts))" unfolding veq by (simp del: fv_tra_simps)
  qed
next
  case (wf_AntiJoin M M_\<alpha> M_\<beta> dn proj bufs \<pi> \<alpha> dn\<alpha> ooov\<alpha> \<beta> dn\<beta> ooov\<beta> attrs)
  have fvsub: "FV_tra \<beta> \<subseteq> FV_tra \<alpha>" using wf_AntiJoin.hyps(4) unfolding wf_antijoini_r_def by simp
  have fveq: "FV_tra (AntiJoin \<alpha> \<beta>) = FV_tra \<alpha>" using sane_union_absorb[OF fvsub distinct_fv_tra] by simp
  show ?case
  proof clarify
    fix v i assume "(v, i) \<in> VVA ooov\<alpha> ooov\<beta> dn\<beta> proj"
    then have "(v, i) \<in> ooov\<alpha>" by (auto simp: VVA_def ANTIJOIN_alt)
    then have "length v = card (FV_tra \<alpha>)" using wf_AntiJoin.IH(1) by auto
    then show "length v = card (FV_tra (AntiJoin \<alpha> \<beta>))" using fveq by simp
  qed
next
  case (wf_AntiJoinAtom M M_\<alpha> M_\<beta> n dn proj v\<beta>s bufs \<pi> \<alpha> dn\<alpha> ooov\<alpha> r ts dn\<beta> ooov\<beta> attrs)
  have fvsub: "FV_tra (Pred r ts) \<subseteq> FV_tra \<alpha>"
    using wf_AntiJoinAtom.hyps(4) unfolding wf_antijoin_atomi_r_def by simp
  have fveq: "FV_tra (AntiJoin \<alpha> (Pred r ts)) = FV_tra \<alpha>"
    using sane_union_absorb[OF fvsub distinct_fv_tra] by simp
  show ?case
  proof clarify
    fix v i assume "(v, i) \<in> VVA ooov\<alpha> ooov\<beta> dn\<beta> proj"
    then have "(v, i) \<in> ooov\<alpha>" by (auto simp: VVA_def ANTIJOIN_alt)
    then have "length v = card (FV_tra \<alpha>)" using wf_AntiJoinAtom.IH(1) by auto
    then show "length v = card (FV_tra (AntiJoin \<alpha> (Pred r ts)))" using fveq by simp
  qed
next
  case (wf_Union M M_\<alpha> M_\<beta> dn attrs X \<pi> \<alpha> dn\<alpha> ooov\<alpha> \<beta> dn\<beta> ooov\<beta>)
  have fveq\<alpha>\<beta>: "FV_tra \<alpha> = FV_tra \<beta>" and at1: "attrs 1 = fv_tra \<alpha>"
    using wf_Union.hyps(4) unfolding wf_unioni_r_def by simp_all
  have sub: "FV_tra \<beta> \<subseteq> FV_tra \<alpha>" using fveq\<alpha>\<beta> by blast
  have fveq: "FV_tra (Union \<alpha> \<beta>) = FV_tra \<alpha>" using sane_union_absorb[OF sub distinct_fv_tra] by simp
  have cardU: "card (FV_tra (Union \<alpha> \<beta>)) = length (attrs 1)"
    using fveq unfolding at1 by (simp add: distinct_card[OF distinct_fv_tra] del: set_fv_tra)
  show ?case
  proof clarify
    fix v i assume "(v, i) \<in> UNION attrs ooov\<alpha> ooov\<beta>"
    then consider (a) "(v, i) \<in> ooov\<alpha>"
      | (b) w where "(w, i) \<in> ooov\<beta>" "v = perm_tuple (attrs 2) (attrs 1) w"
      by (auto simp: UNION_def)
    then show "length v = card (FV_tra (Union \<alpha> \<beta>))"
    proof cases
      case a
      then have "length v = card (FV_tra \<alpha>)" using wf_Union.IH(1) by auto
      then show ?thesis using fveq by simp
    next
      case b
      then show ?thesis unfolding cardU by simp
    qed
  qed
next
  case (wf_Join M M_\<alpha> M_\<beta> dn attrs bufs \<pi> \<alpha> dn\<alpha> ooov\<alpha> \<beta> dn\<beta> ooov\<beta>)
  have at1: "attrs 1 = fv_tra \<alpha>" and at2: "attrs 2 = fv_tra \<beta>"
    using wf_Join.hyps(4) unfolding wf_joini_r_def by simp_all
  have cardj: "card (FV_tra (Join \<alpha> \<beta>)) = length (sane_union (attrs 1) (attrs 2))"
    unfolding at1 at2 using distinct_card[OF distinct_fv_tra, of "Join \<alpha> \<beta>"] by (simp del: set_fv_tra)
  show ?case
  proof clarify
    fix v i assume "(v, i) \<in> JOIN attrs ooov\<alpha> ooov\<beta>"
    then have "length v = length (sane_union (attrs 1) (attrs 2))" by (auto simp: JOIN_def)
    then show "length v = card (FV_tra (Join \<alpha> \<beta>))" unfolding cardj .
  qed
next
  case (wf_FilterEq M M_\<alpha> attrs neg t1 t2 \<pi> \<alpha> dn\<alpha> ooov\<alpha>)
  have fveq: "FV_tra (FilterEq \<alpha> neg t1 t2) = FV_tra \<alpha>"
    using fv_tra_FilterEq[OF wf_FilterEq.hyps(4) wf_FilterEq.hyps(5)] by simp
  show ?case
  proof clarify
    fix v i assume "(v, i) \<in> FILTER neg t1 t2 attrs ooov\<alpha>"
    then have "(v, i) \<in> ooov\<alpha>" by (auto simp: FILTER_def)
    then have "length v = card (FV_tra \<alpha>)" using wf_FilterEq.IH by auto
    then show "length v = card (FV_tra (FilterEq \<alpha> neg t1 t2))" using fveq by simp
  qed
next
  case (wf_ExtendEq M M_\<alpha> attrs out_attrs x t \<pi> \<alpha> dn\<alpha> ooov\<alpha>)
  have oa: "out_attrs = fv_tra (ExtendEq \<alpha> x t)" by (rule wf_ExtendEq.hyps(4))
  have cardE: "card (FV_tra (ExtendEq \<alpha> x t)) = length out_attrs"
    unfolding oa by (simp add: distinct_card[OF distinct_fv_tra] del: set_fv_tra)
  show ?case
  proof clarify
    fix v i assume "(v, i) \<in> EXTEND out_attrs attrs x t ooov\<alpha>"
    then have "length v = length out_attrs" by (auto simp: EXTEND_def ext_tuple_length)
    then show "length v = card (FV_tra (ExtendEq \<alpha> x t))" using cardE by simp
  qed
next
  case (wf_Equality M t1 t2 \<pi>)
  have cardEq: "card (FV_tra (Equality t1 t2)) = length (fv_tra (Equality t1 t2))"
    using distinct_card[OF distinct_fv_tra, of "Equality t1 t2"] by (simp del: set_fv_tra)
  show ?case
  proof clarify
    fix v i assume "(v, i) \<in> equality_verdicts t1 t2 \<pi>"
    then obtain u where veq: "v = map (the \<circ> u) (fv_tra (Equality t1 t2))"
      by (auto simp: equality_verdicts_def)
    then have "length v = length (fv_tra (Equality t1 t2))" by simp
    then show "length v = card (FV_tra (Equality t1 t2))" using cardEq by simp
  qed
next
  case (wf_Exists M M_\<alpha> attrs dn\<alpha> X \<pi> \<alpha> ooov\<alpha>)
  have attrs_eq: "attrs = fv_tra \<alpha>" using wf_Exists.hyps(3) unfolding wf_existsi_r_def by simp
  have cardE: "card (FV_tra (Exists \<alpha>)) = length (filter (\<lambda>x. x \<noteq> 0) attrs)"
    unfolding attrs_eq by (rule card_FV_tra_Exists)
  show ?case
  proof clarify
    fix v i assume "(v, i) \<in> EXISTS attrs ooov\<alpha>"
    then have "length v = length (filter (\<lambda>x. x \<noteq> 0) attrs)"
      by (auto simp: EXISTS_def length_perm_tuple)
    then show "length v = card (FV_tra (Exists \<alpha>))" using cardE by simp
  qed
next
  case (wf_Prev M M_\<beta> I n obs dn\<beta> pend \<pi> \<beta> ooov\<beta>)
  show ?case using wf_Prev.IH by (auto simp: prev_emitted_def fv_tra_def)
next
  case (wf_Next M M_\<beta> I n obs dn\<beta> pend \<pi> \<beta> ooov\<beta>)
  show ?case using wf_Next.IH by (auto simp: next_emitted_def fv_tra_def)
next
  case (wf_Since M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> \<alpha> ooov\<alpha> \<beta> ooov\<beta>)
  have cardl: "card (FV_tra (Since \<alpha> I \<beta>)) = length (fv_tra (Since \<alpha> I \<beta>))"
    by (metis distinct_card distinct_fv_tra)
  show ?case unfolding wf_Since.hyps(8) cardl by (auto simp: since_emitted_def)
next
  case (wf_Until M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> \<alpha> ooov\<alpha> \<beta> ooov\<beta>)
  have cardl: "card (FV_tra (Until \<alpha> I \<beta>)) = length (fv_tra (Until \<alpha> I \<beta>))"
    by (metis distinct_card distinct_fv_tra)
  show ?case unfolding wf_Until.hyps(8) cardl by (auto simp: until_emitted_def)
next
  case (wf_NegSince M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> \<alpha> ooov\<alpha> \<beta> ooov\<beta>)
  have ar\<beta>: "\<forall>(u, k) \<in> ooov\<beta>. length u = n"
    using wf_NegSince.IH(2) wf_NegSince.hyps(6) by auto
  have cardl: "card (FV_tra (NegSince \<alpha> I \<beta>)) = length (fv_tra (NegSince \<alpha> I \<beta>))"
    by (metis distinct_card distinct_fv_tra)
  show ?case unfolding cardl
    using negsince_emitted_arity[OF ar\<beta>] wf_NegSince.hyps(6,8) by fastforce
next
  case (wf_NegUntil M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> \<alpha> ooov\<alpha> \<beta> ooov\<beta>)
  have ar\<beta>: "\<forall>(u, k) \<in> ooov\<beta>. length u = n"
    using wf_NegUntil.IH(2) wf_NegUntil.hyps(6) by auto
  have cardl: "card (FV_tra (NegUntil \<alpha> I \<beta>)) = length (fv_tra (NegUntil \<alpha> I \<beta>))"
    by (metis distinct_card distinct_fv_tra)
  show ?case unfolding cardl
    using neguntil_emitted_arity[OF ar\<beta>] wf_NegUntil.hyps(6,8) by fastforce
next
  case (wf_NegSinceAtom M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> r ts ooov\<alpha> \<beta> ooov\<beta>)
  have ar\<beta>: "\<forall>(u, k) \<in> ooov\<beta>. length u = n"
    using wf_NegSinceAtom.IH(2) wf_NegSinceAtom.hyps(6) by auto
  have cardl: "card (FV_tra (NegSince (Pred r ts) I \<beta>)) = length (fv_tra (NegSince (Pred r ts) I \<beta>))"
    by (metis distinct_card distinct_fv_tra)
  show ?case unfolding cardl
    using negsince_emitted_arity[OF ar\<beta>] wf_NegSinceAtom.hyps(6,8) by fastforce
next
  case (wf_NegUntilAtom M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> r ts ooov\<alpha> \<beta> ooov\<beta>)
  have ar\<beta>: "\<forall>(u, k) \<in> ooov\<beta>. length u = n"
    using wf_NegUntilAtom.IH(2) wf_NegUntilAtom.hyps(6) by auto
  have cardl: "card (FV_tra (NegUntil (Pred r ts) I \<beta>)) = length (fv_tra (NegUntil (Pred r ts) I \<beta>))"
    by (metis distinct_card distinct_fv_tra)
  show ?case unfolding cardl
    using neguntil_emitted_arity[OF ar\<beta>] wf_NegUntilAtom.hyps(6,8) by fastforce
qed

theorem step_correct_r:
  "wf_rstate \<pi> M \<phi> SS VV \<Longrightarrow> extend_rt x \<pi> = Some \<pi>' \<Longrightarrow> step M x = (out, M') \<Longrightarrow>
   \<exists>SS' VV'. wf_rstate \<pi>' M' \<phi> SS' VV' \<and>
   rvalid_outputs SS (card (FV_tra \<phi>)) out \<and>
   VV \<subseteq> VV' \<and>
   {(v, i). routput.Val i v \<in> set out} = VV' - VV \<and>
   rvalid_claims (claims_of out) SS SS'"
proof (induct \<pi> M \<phi> SS VV arbitrary: x \<pi>' out M' rule: wf_rstate.induct)
  case (wf_Pred M_Pred pred terms \<pi>)
  have vc': "\<forall>t\<in>set terms. trm.is_Var t \<or> trm.is_Const t" using wf_Pred(2) by blast
  show ?case
  proof (cases x)
    case (Val q i v)
    have ext: "extend_rt (rpin.Val q i v) \<pi> = Some \<pi>'"
      using wf_Pred(3) Val by simp
    have gam: "r\<Gamma> \<pi>' j = (if j = i then insert (q, v) (r\<Gamma> \<pi> j) else r\<Gamma> \<pi> j)" for j
      by (rule extend_rt_Val_facts(1)[OF ext])
    have vl: "rvalid_pin (rpin.Val q i v) \<pi>" by (rule extend_rt_Some_valid[OF ext])
    have gnew: "(q, v) \<notin> r\<Gamma> \<pi> i" and uns: "((q, v), i) \<notin> rsettled \<pi>" using vl by simp_all
    have st': "rsettled \<pi>' = rsettled \<pi>" by (rule extend_rt_Val_facts(3)[OF ext])
    have fvname: "fv_tra (Pred STR '''' terms) = fv_tra (Pred pred terms)" by simp
    define Tset where "Tset = {(u, i) | u. u \<in> set (match terms v)}"
    have Tset_conv: "Tset = (case Monitor.match terms v of None \<Rightarrow> {}
        | Some f \<Rightarrow> {(map (the \<circ> f) (fv_tra (Pred pred terms)), i)})"
      unfolding Tset_def by (auto simp: fvname split: option.splits)
    have step: "step M_Pred x =
      (if pred = q then map (routput.Val i) (match terms v) @ [routput.Adv Tset] else [],
       if pred = q then pred_op_r pred terms (pred_present pred terms \<pi> \<union> Tset)
       else pred_op_r pred terms (pred_present pred terms \<pi>))"
      using wf_Pred(1) Val unfolding Tset_def by simp
    with wf_Pred(4) have out:
        "out = (if pred = q then map (routput.Val i) (match terms v) @ [routput.Adv Tset] else [])"
      and m': "M' = (if pred = q then pred_op_r pred terms (pred_present pred terms \<pi> \<union> Tset)
                     else pred_op_r pred terms (pred_present pred terms \<pi>))" by auto
    have pres': "pred_present pred terms \<pi>' =
        pred_present pred terms \<pi> \<union> (if pred = q then Tset else {})"
    proof (intro set_eqI iffI)
      fix y assume "y \<in> pred_present pred terms \<pi>'"
      then obtain u j w f where y: "y = (u, j)" and g: "(pred, w) \<in> r\<Gamma> \<pi>' j"
        and mf: "Monitor.match terms w = Some f"
        and uf: "u = map (the \<circ> f) (fv_tra (Pred pred terms))"
        unfolding pred_present_def by auto
      show "y \<in> pred_present pred terms \<pi> \<union> (if pred = q then Tset else {})"
      proof (cases "(pred, w) \<in> r\<Gamma> \<pi> j")
        case True
        then show ?thesis unfolding y pred_present_def using mf uf by auto
      next
        case False
        with g gam have ji: "j = i" and pq: "pred = q" and wv: "w = v"
          by (auto split: if_splits)
        show ?thesis unfolding y ji using mf uf pq wv by (auto simp: Tset_conv)
      qed
    next
      fix y assume "y \<in> pred_present pred terms \<pi> \<union> (if pred = q then Tset else {})"
      then consider "y \<in> pred_present pred terms \<pi>" | "pred = q" "y \<in> Tset"
        by (auto split: if_splits)
      then show "y \<in> pred_present pred terms \<pi>'"
      proof cases
        case 1
        then obtain u j w f where y: "y = (u, j)" and g: "(pred, w) \<in> r\<Gamma> \<pi> j"
          and mf: "Monitor.match terms w = Some f"
          and uf: "u = map (the \<circ> f) (fv_tra (Pred pred terms))"
          unfolding pred_present_def by auto
        have "(pred, w) \<in> r\<Gamma> \<pi>' j" using g gam by auto
        then show ?thesis unfolding y pred_present_def using mf uf by auto
      next
        case 2
        then obtain f where mf: "Monitor.match terms v = Some f"
          and y: "y = (map (the \<circ> f) (fv_tra (Pred pred terms)), i)"
          by (auto simp: Tset_conv split: option.splits)
        have "(pred, v) \<in> r\<Gamma> \<pi>' i" using gam 2(1) by simp
        then show ?thesis unfolding y pred_present_def using mf by auto
      qed
    qed
    have SSsplit: "\<And>\<rho>. pred_settled pred terms \<rho> =
        {(u, j). \<exists>w f. ((pred, w), j) \<in> rsettled \<rho> \<and> Monitor.match terms w = Some f \<and>
            u = map (the \<circ> f) (fv_tra (Pred pred terms))} \<union> pred_present pred terms \<rho>"
      unfolding pred_settled_def pred_present_def by auto
    have SS': "pred_settled pred terms \<pi>' =
        pred_settled pred terms \<pi> \<union> (if pred = q then Tset else {})"
      unfolding SSsplit st' pres' by auto
    have Tfresh: "Tset \<inter> pred_settled pred terms \<pi> = {}" if pq: "pred = q"
    proof (rule equals0I)
      fix y assume "y \<in> Tset \<inter> pred_settled pred terms \<pi>"
      then obtain u where y: "y = (u, i)" and uT: "(u, i) \<in> Tset"
        and uS: "(u, i) \<in> pred_settled pred terms \<pi>"
        unfolding Tset_def by auto
      from uT obtain f where mf: "Monitor.match terms v = Some f"
        and uf: "u = map (the \<circ> f) (fv_tra (Pred pred terms))"
        unfolding Tset_conv by (auto split: option.splits)
      from uS obtain w' f' where dsj: "((pred, w'), i) \<in> rsettled \<pi> \<or> (pred, w') \<in> r\<Gamma> \<pi> i"
        and mf': "Monitor.match terms w' = Some f'"
        and uf': "u = map (the \<circ> f') (fv_tra (Pred pred terms))"
        unfolding pred_settled_def by auto
      have tup: "map (the \<circ> f) (fv_tra (Pred pred terms)) = map (the \<circ> f') (fv_tra (Pred pred terms))"
        by (metis uf uf')
      have "v = w'" by (rule match_args_eq[OF vc' mf mf' tup])
      then show False using dsj uns gnew pq by auto
    qed
    have vo: "rvalid_outputs (pred_settled pred terms \<pi>) (card (FV_tra (Pred pred terms))) out"
    proof (cases "pred = q")
      case False then show ?thesis unfolding out by simp
    next
      case True
      show ?thesis
      proof (cases "Monitor.match terms v")
        case None
        then have o: "out = [routput.Adv {}]"
          unfolding out Tset_def using True by simp
        show ?thesis unfolding o by simp
      next
        case (Some f)
        have o: "out = [routput.Val i (map (the o f) (fv_tra (Pred pred terms))), routput.Adv Tset]"
          unfolding out Tset_def using True Some by (simp add: fvname)
        have lf: "length (map (the o f) (fv_tra (Pred pred terms))) = card (FV_tra (Pred pred terms))"
          by (metis distinct_card distinct_fv_tra length_map)
        have nf: "(map (the o f) (fv_tra (Pred pred terms)), i) \<notin> pred_settled pred terms \<pi>"
          using Tfresh[OF True] Some by (auto simp: Tset_conv)
        show ?thesis unfolding o using lf nf Tfresh[OF True] by simp
      qed
    qed
    have cl: "claims_of out = (if pred = q then Tset else {})"
      unfolding out by (simp add: claims_of_append split: if_splits)
    have va: "rvalid_claims (claims_of out) (pred_settled pred terms \<pi>) (pred_settled pred terms \<pi>')"
      unfolding cl SS' rvalid_claims_def using Tfresh by (auto split: if_splits)
    have wf: "wf_rstate \<pi>' M' (Pred pred terms) (pred_settled pred terms \<pi>') (pred_verdicts pred terms \<pi>')"
    proof -
      have "M' = pred_op_r pred terms (pred_present pred terms \<pi>')"
        unfolding m' pres' by (cases "pred = q") auto
      then show ?thesis by (rule wf_rstate.wf_Pred[OF _ wf_Pred(2)])
    qed
    have mono: "pred_verdicts pred terms \<pi> \<subseteq> pred_verdicts pred terms \<pi>'"
      unfolding pred_verdicts_def using gam by auto
    have oe: "{(w, j). routput.Val j w \<in> set out} = pred_verdicts pred terms \<pi>' - pred_verdicts pred terms \<pi>"
    proof (cases "pred = q")
      case False
      then have "out = []" unfolding out by simp
      moreover have "pred_verdicts pred terms \<pi>' = pred_verdicts pred terms \<pi>"
        using False by (auto simp: pred_verdicts_def gam)
      ultimately show ?thesis by simp
    next
      case True
      show ?thesis
      proof (cases "Monitor.match terms v")
        case None
        have vs: "{(w, j). routput.Val j w \<in> set out} = {}"
          unfolding out using True None by auto
        have nomatch: "map (eval_trm u) terms \<noteq> v" if "FV_tra (Pred pred terms) \<subseteq> dom u" for u
          using match_NoneD[OF None vc'] that
          by (auto simp: fvname[symmetric] dest: map_eq_imp_length_eq)
        have "pred_verdicts pred terms \<pi>' = pred_verdicts pred terms \<pi>"
          using gam gnew True nomatch by (auto simp: pred_verdicts_def)
        then show ?thesis unfolding vs by simp
      next
        case (Some f)
        have sd: "dom f = FV_tra (Pred pred terms)" "map (eval_trm f) terms = v"
          using match_SomeD[OF Some vc'] by (auto simp: fvname[symmetric])
        have o: "out = [routput.Val i (map (the o f) (fv_tra (Pred pred terms))), routput.Adv Tset]"
          unfolding out Tset_def using True Some by (simp add: fvname)
        have tvar: "trm.Var x \<in> set terms" if "x \<in> FV_tra (Pred pred terms)" for x
        proof -
          from that obtain t where "t \<in> set terms" "x \<in> fv_trm t" by (auto simp: fv_tra_def)
          with vc' show ?thesis by (cases t) auto
        qed
        have vw: "map (the o u) (fv_tra (Pred pred terms)) = map (the o f) (fv_tra (Pred pred terms))"
          if "map (eval_trm u) terms = v" for u
          by (smt (verit, del_insts) Base.eval_trm.simps(1) comp_def map_eq_conv sd(2) that tvar)
        have veval: "map (eval_trm u) terms = v"
          if uv: "map (the o u) (fv_tra (Pred pred terms)) = map (the o f) (fv_tra (Pred pred terms))"
          and du: "FV_tra (Pred pred terms) \<subseteq> dom u" for u
        proof -
          have uf: "u x = f x" if xf: "x \<in> FV_tra (Pred pred terms)" for x
          proof -
            have "\<forall>t\<in>set (fv_tra (Pred pred terms)). (the o u) t = (the o f) t"
              using uv by simp
            then have "the (u x) = the (f x)" using xf by (auto simp: comp_def)
            moreover have "u x \<noteq> None" "f x \<noteq> None" using du sd(1) xf by (auto simp: domIff)
            ultimately show ?thesis by (cases "u x"; cases "f x") auto
          qed
          have "map (eval_trm u) terms = map (eval_trm f) terms"
            by (intro map_cong refl eval_trm_cong ballI uf) (auto simp: fv_tra_def)
          then show ?thesis using sd(2) by simp
        qed
        have diff: "pred_verdicts pred terms \<pi>' - pred_verdicts pred terms \<pi>
            = {(map (the o f) (fv_tra (Pred pred terms)), i)}"
        proof (intro equalityI subsetI)
          fix y assume "y \<in> pred_verdicts pred terms \<pi>' - pred_verdicts pred terms \<pi>"
          then obtain u j where u: "y = (map (the o u) (fv_tra (Pred pred terms)), j)"
              "(pred, map (eval_trm u) terms) \<in> r\<Gamma> \<pi>' j" "FV_tra (Pred pred terms) \<subseteq> dom u"
              and ni: "(map (the o u) (fv_tra (Pred pred terms)), j) \<notin> pred_verdicts pred terms \<pi>"
            by (auto simp: pred_verdicts_def) metis
          have "(pred, map (eval_trm u) terms) \<notin> r\<Gamma> \<pi> j"
            using u(3) ni by (auto simp: pred_verdicts_def)
          with u(2) gam True have "j = i" "map (eval_trm u) terms = v" by (auto split: if_splits)
          then show "y \<in> {(map (the o f) (fv_tra (Pred pred terms)), i)}" using u(1) vw by simp
        next
          fix y assume "y \<in> {(map (the o f) (fv_tra (Pred pred terms)), i)}"
          then have y: "y = (map (the o f) (fv_tra (Pred pred terms)), i)" by simp
          have in': "y \<in> pred_verdicts pred terms \<pi>'"
            unfolding y using sd gam True by (auto simp: pred_verdicts_def) blast
          have "y \<notin> pred_verdicts pred terms \<pi>"
          proof
            assume "y \<in> pred_verdicts pred terms \<pi>"
            then obtain u where "map (the o u) (fv_tra (Pred pred terms)) = map (the o f) (fv_tra (Pred pred terms))"
                "(pred, map (eval_trm u) terms) \<in> r\<Gamma> \<pi> i" "FV_tra (Pred pred terms) \<subseteq> dom u"
              unfolding y by (auto simp: pred_verdicts_def) blast
            then have "(q, v) \<in> r\<Gamma> \<pi> i" using veval True by simp
            with gnew show False by simp
          qed
          with in' show "y \<in> pred_verdicts pred terms \<pi>' - pred_verdicts pred terms \<pi>" by simp
        qed
        show ?thesis unfolding o diff by auto
      qed
    qed
    from wf vo mono oe va show ?thesis
      by (intro exI[of _ "pred_settled pred terms \<pi>'"] exI[of _ "pred_verdicts pred terms \<pi>'"]) blast
  next
    case (Adv A)
    have ext: "extend_rt (rpin.Adv A) \<pi> = Some \<pi>'"
      using wf_Pred(3) Adv by simp
    define C where "C = {(u, i). \<exists>w f. ((pred, w), i) \<in> A \<and> Monitor.match terms w = Some f \<and>
                          u = map (the \<circ> f) (fv_tra (Pred pred terms))}"
    have step: "step M_Pred x = ([routput.Adv (C - pred_present pred terms \<pi>)],
                                 pred_op_r pred terms (pred_present pred terms \<pi>))"
      using wf_Pred(1) Adv unfolding C_def by simp
    with wf_Pred(4) have out: "out = [routput.Adv (C - pred_present pred terms \<pi>)]"
      and m': "M' = pred_op_r pred terms (pred_present pred terms \<pi>)" by auto
    have vl: "rvalid_pin (rpin.Adv A) \<pi>" by (rule extend_rt_Some_valid[OF ext])
    have AS: "A \<inter> rsettled \<pi> = {}" using vl by simp
    note facts = extend_rt_Adv_facts[OF ext]
    have pres': "pred_present pred terms \<pi>' = pred_present pred terms \<pi>"
      unfolding pred_present_def facts(1) by (rule refl)
    have wf: "wf_rstate \<pi>' M' (Pred pred terms) (pred_settled pred terms \<pi>') (pred_verdicts pred terms \<pi>')"
      unfolding m' pres'[symmetric] by (rule wf_rstate.wf_Pred[OF refl wf_Pred(2)])
    have veq: "pred_verdicts pred terms \<pi>' = pred_verdicts pred terms \<pi>"
      unfolding pred_verdicts_def facts(1) by (rule refl)
    have SS'eq: "pred_settled pred terms \<pi>' = pred_settled pred terms \<pi> \<union> C"
      unfolding pred_settled_def C_def facts(4) facts(1) by auto
    have PS: "pred_present pred terms \<pi> \<subseteq> pred_settled pred terms \<pi>"
      unfolding pred_present_def pred_settled_def by auto
    have fresh: "(C - pred_present pred terms \<pi>) \<inter> pred_settled pred terms \<pi> = {}"
    proof (rule equals0I)
      fix y assume "y \<in> (C - pred_present pred terms \<pi>) \<inter> pred_settled pred terms \<pi>"
      then obtain u i where y: "y = (u, i)" and inC: "(u, i) \<in> C"
        and notP: "(u, i) \<notin> pred_present pred terms \<pi>"
        and inS: "(u, i) \<in> pred_settled pred terms \<pi>" by (cases y) auto
      from inC obtain w f where w: "((pred, w), i) \<in> A" "Monitor.match terms w = Some f"
        and uf: "u = map (the \<circ> f) (fv_tra (Pred pred terms))" unfolding C_def by auto
      from inS obtain w' f' where dsj: "((pred, w'), i) \<in> rsettled \<pi> \<or> (pred, w') \<in> r\<Gamma> \<pi> i"
        and w'2: "Monitor.match terms w' = Some f'"
        and uf': "u = map (the \<circ> f') (fv_tra (Pred pred terms))" unfolding pred_settled_def by auto
      from dsj show False
      proof
        assume st: "((pred, w'), i) \<in> rsettled \<pi>"
        have tup: "map (the \<circ> f) (fv_tra (Pred pred terms)) = map (the \<circ> f') (fv_tra (Pred pred terms))"
          by (metis uf uf')
        have "w = w'" by (rule match_args_eq[OF vc' w(2) w'2 tup])
        then show False using w(1) st AS by auto
      next
        assume "(pred, w') \<in> r\<Gamma> \<pi> i"
        then have "(u, i) \<in> pred_present pred terms \<pi>"
          unfolding pred_present_def using w'2 uf' by auto
        then show False using notP by simp
      qed
    qed
    have cP: "C - pred_settled pred terms \<pi> = C - pred_present pred terms \<pi>"
      using fresh PS by auto
    have vo: "rvalid_outputs (pred_settled pred terms \<pi>) (card (FV_tra (Pred pred terms))) out"
      unfolding out using fresh by simp
    have va: "rvalid_claims (claims_of out) (pred_settled pred terms \<pi>) (pred_settled pred terms \<pi>')"
      unfolding out SS'eq rvalid_claims_def using fresh cP by auto
    from wf vo veq va show ?thesis unfolding out
      by (intro exI[of _ "pred_settled pred terms \<pi>'"] exI[of _ "pred_verdicts pred terms \<pi>'"]) simp
  next
    case (TS i t)
    have ext: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'"
      using wf_Pred(3) TS by simp
    have step: "step M_Pred x = ([], pred_op_r pred terms (pred_present pred terms \<pi>))"
      using wf_Pred(1) TS by simp
    with wf_Pred(4) have out: "out = []"
      and m': "M' = pred_op_r pred terms (pred_present pred terms \<pi>)" by auto
    note facts = extend_rt_TS_facts[OF ext]
    have pres': "pred_present pred terms \<pi>' = pred_present pred terms \<pi>"
      unfolding pred_present_def facts(2) by (rule refl)
    have wf: "wf_rstate \<pi>' M' (Pred pred terms) (pred_settled pred terms \<pi>') (pred_verdicts pred terms \<pi>')"
      unfolding m' pres'[symmetric] by (rule wf_rstate.wf_Pred[OF refl wf_Pred(2)])
    have veq: "pred_verdicts pred terms \<pi>' = pred_verdicts pred terms \<pi>"
      unfolding pred_verdicts_def facts(2) by (rule refl)
    have SSeq: "pred_settled pred terms \<pi>' = pred_settled pred terms \<pi>"
      unfolding pred_settled_def facts(3) facts(2) by (rule refl)
    from wf veq SSeq show ?thesis unfolding out
      by (intro exI[of _ "pred_settled pred terms \<pi>'"] exI[of _ "pred_verdicts pred terms \<pi>'"])
         (simp add: rvalid_claims_empty)
  qed
next
  case (wf_AntiJoin M M_\<alpha> M_\<beta> dn proj bufs \<pi> \<alpha> dn\<alpha> ooov\<alpha> \<beta> dn\<beta> ooov\<beta> attrs)
  obtain o\<alpha> M\<alpha>' where s\<alpha>: "step M_\<alpha> x = (o\<alpha>, M\<alpha>')" by (metis surj_pair)
  obtain o\<beta> M\<beta>' where s\<beta>: "step M_\<beta> x = (o\<beta>, M\<beta>')" by (metis surj_pair)
  define insq :: "(2, event_data) rinput list" where "insq = rii x @ map (roi 2) o\<beta> @ map (roi 1) o\<alpha>"
  obtain outI opI where sI: "steps (antijoin_op_r dn proj bufs) insq = (outI, opI)" by (metis surj_pair)
  have s\<alpha>': "step ((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>) 1) x = (o\<alpha>, M\<alpha>')" using s\<alpha> by simp
  have s\<beta>': "step ((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>) 2) x = (o\<beta>, M\<beta>')" using s\<beta> by simp
  have fnup: "((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>)(1 := M\<alpha>', 2 := M\<beta>')) = (\<lambda>k. if k = 1 then M\<alpha>' else M\<beta>')"
    by (rule ext) (auto simp: fun_upd_def dest: not1_2_eq_2)
  have compstep: "step M x = (outI, comp_op_r (\<lambda>k::2. if k = 1 then M\<alpha>' else M\<beta>') opI)"
    using comp_op_r_step_2[OF s\<alpha>' s\<beta>' sI[unfolded insq_def]] wf_AntiJoin(1) fnup by simp
  have outeq: "out = outI" and M'eq: "M' = comp_op_r (\<lambda>k::2. if k = 1 then M\<alpha>' else M\<beta>') opI"
    using wf_AntiJoin(9) compstep by auto
  from wf_AntiJoin(3)[OF wf_AntiJoin(8) s\<alpha>] obtain SS\<alpha>' VV\<alpha>' where
    wf\<alpha>': "wf_rstate \<pi>' M\<alpha>' \<alpha> SS\<alpha>' VV\<alpha>'" and
    vo\<alpha>: "rvalid_outputs dn\<alpha> (card (FV_tra \<alpha>)) o\<alpha>" and
    mon\<alpha>: "ooov\<alpha> \<subseteq> VV\<alpha>'" and
    vd\<alpha>: "{(v, i). routput.Val i v \<in> set o\<alpha>} = VV\<alpha>' - ooov\<alpha>" and
    vc\<alpha>: "rvalid_claims (claims_of o\<alpha>) dn\<alpha> SS\<alpha>'" by blast
  from wf_AntiJoin(5)[OF wf_AntiJoin(8) s\<beta>] obtain SS\<beta>' VV\<beta>' where
    wf\<beta>': "wf_rstate \<pi>' M\<beta>' \<beta> SS\<beta>' VV\<beta>'" and
    vo\<beta>: "rvalid_outputs dn\<beta> (card (FV_tra \<beta>)) o\<beta>" and
    mon\<beta>: "ooov\<beta> \<subseteq> VV\<beta>'" and
    vd\<beta>: "{(v, i). routput.Val i v \<in> set o\<beta>} = VV\<beta>' - ooov\<beta>" and
    vc\<beta>: "rvalid_claims (claims_of o\<beta>) dn\<beta> SS\<beta>'" by blast
  have dn1: "dn 1 = dn\<alpha>" and dn2: "dn 2 = dn\<beta>" and attrs1: "attrs 1 = fv_tra \<alpha>"
    and attrs2: "attrs 2 = fv_tra \<beta>" and fv_sub: "FV_tra \<beta> \<subseteq> FV_tra \<alpha>"
    using wf_AntiJoin(6) unfolding wf_antijoini_r_def by simp_all
  have card\<alpha>: "card (FV_tra \<alpha>) = length (attrs 1)" unfolding attrs1 by (simp add: distinct_card)
  have card\<beta>: "card (FV_tra \<beta>) = length (attrs 2)" unfolding attrs2 by (simp add: distinct_card)
  have v2: "rvalid_inputs dn attrs (map (roi 2) o\<beta>)"
    by (rule rvalid_outputs_rvalid_inputs[OF vo\<beta>]) (rule dn2[symmetric], rule card\<beta>)
  have v1: "rvalid_inputs dn attrs (map (roi 1) o\<alpha>)"
    by (rule rvalid_outputs_rvalid_inputs[OF vo\<alpha>]) (rule dn1[symmetric], rule card\<alpha>)
  have loc1: "rin_D dn (map (roi 2) o\<beta>) 1 = dn 1" by (rule rin_D_map_roi_other) simp
  have v1': "rvalid_inputs (rin_D dn (map (roi 2) o\<beta>)) attrs (map (roi 1) o\<alpha>)"
  proof -
    have "rvalid_inputs (rin_D dn (map (roi 2) o\<beta>)) attrs (map (roi 1) o\<alpha>) = rvalid_inputs dn attrs (map (roi 1) o\<alpha>)"
      by (rule rvalid_inputs_map_roi_cong) (rule loc1)
    then show ?thesis using v1 by simp
  qed
  have vinsq: "rvalid_inputs dn attrs insq"
    unfolding insq_def by (simp add: rvalid_inputs_append v2 v1')
  note ajall = antijoin_op_r_steps[OF wf_AntiJoin(6) vinsq sI]
  note ajVO = ajall[THEN conjunct1]
  note ajState = ajall[THEN conjunct2, THEN conjunct1]
  note ajVD = ajall[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note ajClaim = ajall[THEN conjunct2, THEN conjunct2, THEN conjunct2]
  have inA1: "InA 1 insq = claims_of o\<alpha>" and inA2: "InA 2 insq = claims_of o\<beta>"
    and inV1: "InV 1 insq = {(v, i). routput.Val i v \<in> set o\<alpha>}"
    and inV2: "InV 2 insq = {(v, i). routput.Val i v \<in> set o\<beta>}"
    unfolding insq_def by simp_all
  have SS\<alpha>'eq: "dn\<alpha> \<union> InA 1 insq = SS\<alpha>'" using vc\<alpha> unfolding rvalid_claims_def inA1 by auto
  have SS\<beta>'eq: "dn\<beta> \<union> InA 2 insq = SS\<beta>'" using vc\<beta> unfolding rvalid_claims_def inA2 by auto
  have VV\<alpha>'eq: "ooov\<alpha> \<union> InV 1 insq = VV\<alpha>'" using vd\<alpha> mon\<alpha> unfolding inV1 by auto
  have VV\<beta>'eq: "ooov\<beta> \<union> InV 2 insq = VV\<beta>'" using vd\<beta> mon\<beta> unfolding inV2 by auto
  from ajState obtain dn' bufs' where opI_eq: "opI = antijoin_op_r dn' proj bufs'"
    and wfaj': "wf_antijoini_r (dn\<alpha> \<union> InA 1 insq) (dn\<beta> \<union> InA 2 insq)
          (ooov\<alpha> \<union> InV 1 insq) (ooov\<beta> \<union> InV 2 insq) \<alpha> \<beta> dn' proj attrs bufs'" by blast
  have wfstate: "wf_rstate \<pi>' M' (AntiJoin \<alpha> \<beta>) (SSA SS\<alpha>' SS\<beta>' proj) (VVA VV\<alpha>' VV\<beta>' SS\<beta>' proj)"
  proof (rule wf_rstate.wf_AntiJoin)
    show "M' = comp_op_r (\<lambda>k. if k = 1 then M\<alpha>' else M\<beta>') (antijoin_op_r dn' proj bufs')"
      using M'eq opI_eq by simp
    show "wf_rstate \<pi>' M\<alpha>' \<alpha> SS\<alpha>' VV\<alpha>'" by (rule wf\<alpha>')
    show "wf_rstate \<pi>' M\<beta>' \<beta> SS\<beta>' VV\<beta>'" by (rule wf\<beta>')
    show "wf_antijoini_r SS\<alpha>' SS\<beta>' VV\<alpha>' VV\<beta>' \<alpha> \<beta> dn' proj attrs bufs'"
      using wfaj' unfolding SS\<alpha>'eq SS\<beta>'eq VV\<alpha>'eq VV\<beta>'eq .
    show "\<not> atomic_tra \<beta>" by (rule wf_AntiJoin(7))
  qed
  have card_aj: "card (FV_tra (AntiJoin \<alpha> \<beta>)) = length (attrs 1)"
  proof -
    have "fv_tra (AntiJoin \<alpha> \<beta>) = fv_tra \<alpha>" using fv_sub by (simp add: sane_union_absorb)
    then show ?thesis unfolding attrs1 by (simp add: distinct_card)
  qed
  have vo: "rvalid_outputs (SSA dn\<alpha> dn\<beta> proj) (card (FV_tra (AntiJoin \<alpha> \<beta>))) out"
    using ajVO outeq card_aj by simp
  have valdisj\<beta>: "{(v, i). routput.Val i v \<in> set o\<beta>} \<inter> dn\<beta> = {}"
    by (rule rvalid_outputs_Val_disjoint[OF vo\<beta>])
  have VV\<beta>'_alt: "VV\<beta>' = ooov\<beta> \<union> {(v, i). routput.Val i v \<in> set o\<beta>}" using VV\<beta>'eq inV2 by simp
  have dn\<beta>sub: "dn\<beta> \<subseteq> SS\<beta>'" using vc\<beta> unfolding rvalid_claims_def by simp
  have mono: "VVA ooov\<alpha> ooov\<beta> dn\<beta> proj \<subseteq> VVA VV\<alpha>' VV\<beta>' SS\<beta>' proj"
    unfolding VVA_def ANTIJOIN_alt VV\<beta>'_alt using mon\<alpha> dn\<beta>sub valdisj\<beta> by auto
  have fresh\<alpha>: "{(v, i). routput.Val i v \<in> set o\<alpha>} \<inter> ooov\<alpha> = {}" using vd\<alpha> by auto
  have old\<alpha>: "ooov\<alpha> - InV 1 insq = ooov\<alpha>" using fresh\<alpha> unfolding inV1 by auto
  have vd: "{(v, i). routput.Val i v \<in> set out} = VVA VV\<alpha>' VV\<beta>' SS\<beta>' proj - VVA ooov\<alpha> ooov\<beta> dn\<beta> proj"
    using ajVD outeq old\<alpha> VV\<alpha>'eq VV\<beta>'eq SS\<beta>'eq by simp
  have vc: "rvalid_claims (claims_of out) (SSA dn\<alpha> dn\<beta> proj) (SSA SS\<alpha>' SS\<beta>' proj)"
    using ajClaim outeq SS\<alpha>'eq SS\<beta>'eq by simp
  show ?case
  proof (rule exI[of _ "SSA SS\<alpha>' SS\<beta>' proj"], rule exI[of _ "VVA VV\<alpha>' VV\<beta>' SS\<beta>' proj"], intro conjI)
    show "wf_rstate \<pi>' M' (AntiJoin \<alpha> \<beta>) (SSA SS\<alpha>' SS\<beta>' proj) (VVA VV\<alpha>' VV\<beta>' SS\<beta>' proj)" by (rule wfstate)
    show "rvalid_outputs (SSA dn\<alpha> dn\<beta> proj) (card (FV_tra (AntiJoin \<alpha> \<beta>))) out" by (rule vo)
    show "VVA ooov\<alpha> ooov\<beta> dn\<beta> proj \<subseteq> VVA VV\<alpha>' VV\<beta>' SS\<beta>' proj" by (rule mono)
    show "{(v, i). routput.Val i v \<in> set out} = VVA VV\<alpha>' VV\<beta>' SS\<beta>' proj - VVA ooov\<alpha> ooov\<beta> dn\<beta> proj" by (rule vd)
    show "rvalid_claims (claims_of out) (SSA dn\<alpha> dn\<beta> proj) (SSA SS\<alpha>' SS\<beta>' proj)" by (rule vc)
  qed
next
  case (wf_AntiJoinAtom M M_\<alpha> M_\<beta> n dn proj v\<beta>s bufs \<pi> \<alpha> dn\<alpha> ooov\<alpha> r ts dn\<beta> ooov\<beta> attrs)
  obtain o\<alpha> M\<alpha>' where s\<alpha>: "step M_\<alpha> x = (o\<alpha>, M\<alpha>')" by (metis surj_pair)
  obtain o\<beta> M\<beta>' where s\<beta>: "step M_\<beta> x = (o\<beta>, M\<beta>')" by (metis surj_pair)
  define insq :: "(2, event_data) rinput list" where "insq = rii x @ map (roi 2) o\<beta> @ map (roi 1) o\<alpha>"
  obtain outI opI where sI: "steps (antijoin_atom_op_r n dn proj v\<beta>s bufs) insq = (outI, opI)"
    by (metis surj_pair)
  have s\<alpha>': "step ((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>) 1) x = (o\<alpha>, M\<alpha>')" using s\<alpha> by simp
  have s\<beta>': "step ((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>) 2) x = (o\<beta>, M\<beta>')" using s\<beta> by simp
  have fnup: "((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>)(1 := M\<alpha>', 2 := M\<beta>')) = (\<lambda>k. if k = 1 then M\<alpha>' else M\<beta>')"
    by (rule ext) (auto simp: fun_upd_def dest: not1_2_eq_2)
  have compstep: "step M x = (outI, comp_op_r (\<lambda>k::2. if k = 1 then M\<alpha>' else M\<beta>') opI)"
    using comp_op_r_step_2[OF s\<alpha>' s\<beta>' sI[unfolded insq_def]] wf_AntiJoinAtom(1) fnup by simp
  have outeq: "out = outI" and M'eq: "M' = comp_op_r (\<lambda>k::2. if k = 1 then M\<alpha>' else M\<beta>') opI"
    using wf_AntiJoinAtom(8) compstep by auto
  from wf_AntiJoinAtom(3)[OF wf_AntiJoinAtom(7) s\<alpha>] obtain SS\<alpha>' VV\<alpha>' where
    wf\<alpha>': "wf_rstate \<pi>' M\<alpha>' \<alpha> SS\<alpha>' VV\<alpha>'" and
    vo\<alpha>: "rvalid_outputs dn\<alpha> (card (FV_tra \<alpha>)) o\<alpha>" and
    mon\<alpha>: "ooov\<alpha> \<subseteq> VV\<alpha>'" and
    vd\<alpha>: "{(v, i). routput.Val i v \<in> set o\<alpha>} = VV\<alpha>' - ooov\<alpha>" and
    vc\<alpha>: "rvalid_claims (claims_of o\<alpha>) dn\<alpha> SS\<alpha>'" by blast
  from wf_AntiJoinAtom(5)[OF wf_AntiJoinAtom(7) s\<beta>] obtain SS\<beta>' VV\<beta>' where
    wf\<beta>': "wf_rstate \<pi>' M\<beta>' (Pred r ts) SS\<beta>' VV\<beta>'" and
    vo\<beta>: "rvalid_outputs dn\<beta> (card (FV_tra (Pred r ts))) o\<beta>" and
    mon\<beta>: "ooov\<beta> \<subseteq> VV\<beta>'" and
    vd\<beta>: "{(v, i). routput.Val i v \<in> set o\<beta>} = VV\<beta>' - ooov\<beta>" and
    vc\<beta>: "rvalid_claims (claims_of o\<beta>) dn\<beta> SS\<beta>'" by blast
  have dn1: "dn 1 = dn\<alpha>" and dn2: "dn 2 = dn\<beta>" and attrs1: "attrs 1 = fv_tra \<alpha>"
    and attrs2: "attrs 2 = fv_tra (Pred r ts)" and fv_sub: "FV_tra (Pred r ts) \<subseteq> FV_tra \<alpha>"
    using wf_AntiJoinAtom(6) unfolding wf_antijoin_atomi_r_def by simp_all
  have card\<alpha>: "card (FV_tra \<alpha>) = length (attrs 1)" unfolding attrs1 by (simp add: distinct_card)
  have card\<beta>: "card (FV_tra (Pred r ts)) = length (attrs 2)"
    unfolding attrs2 by (metis distinct_card distinct_fv_tra set_fv_tra)
  have v2: "rvalid_inputs dn attrs (map (roi 2) o\<beta>)"
    by (rule rvalid_outputs_rvalid_inputs[OF vo\<beta>]) (rule dn2[symmetric], rule card\<beta>)
  have v1: "rvalid_inputs dn attrs (map (roi 1) o\<alpha>)"
    by (rule rvalid_outputs_rvalid_inputs[OF vo\<alpha>]) (rule dn1[symmetric], rule card\<alpha>)
  have loc1: "rin_D dn (map (roi 2) o\<beta>) 1 = dn 1" by (rule rin_D_map_roi_other) simp
  have v1': "rvalid_inputs (rin_D dn (map (roi 2) o\<beta>)) attrs (map (roi 1) o\<alpha>)"
  proof -
    have "rvalid_inputs (rin_D dn (map (roi 2) o\<beta>)) attrs (map (roi 1) o\<alpha>) = rvalid_inputs dn attrs (map (roi 1) o\<alpha>)"
      by (rule rvalid_inputs_map_roi_cong) (rule loc1)
    then show ?thesis using v1 by simp
  qed
  have vinsq: "rvalid_inputs dn attrs insq"
    unfolding insq_def by (simp add: rvalid_inputs_append v2 v1')
  note ajall = antijoin_atom_op_r_steps[OF wf_AntiJoinAtom(6) vinsq sI]
  note ajVO = ajall[THEN conjunct1]
  note ajState = ajall[THEN conjunct2, THEN conjunct1]
  note ajVD = ajall[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note ajClaim = ajall[THEN conjunct2, THEN conjunct2, THEN conjunct2]
  have inA1: "InA 1 insq = claims_of o\<alpha>" and inA2: "InA 2 insq = claims_of o\<beta>"
    and inV1: "InV 1 insq = {(v, i). routput.Val i v \<in> set o\<alpha>}"
    and inV2: "InV 2 insq = {(v, i). routput.Val i v \<in> set o\<beta>}"
    unfolding insq_def by simp_all
  have SS\<alpha>'eq: "dn\<alpha> \<union> InA 1 insq = SS\<alpha>'" using vc\<alpha> unfolding rvalid_claims_def inA1 by auto
  have SS\<beta>'eq: "dn\<beta> \<union> InA 2 insq = SS\<beta>'" using vc\<beta> unfolding rvalid_claims_def inA2 by auto
  have VV\<alpha>'eq: "ooov\<alpha> \<union> InV 1 insq = VV\<alpha>'" using vd\<alpha> mon\<alpha> unfolding inV1 by auto
  have VV\<beta>'eq: "ooov\<beta> \<union> InV 2 insq = VV\<beta>'" using vd\<beta> mon\<beta> unfolding inV2 by auto
  from ajState obtain dn' v\<beta>s' bufs' where opI_eq: "opI = antijoin_atom_op_r n dn' proj v\<beta>s' bufs'"
    and wfaj': "wf_antijoin_atomi_r (dn\<alpha> \<union> InA 1 insq) (dn\<beta> \<union> InA 2 insq)
          (ooov\<alpha> \<union> InV 1 insq) (ooov\<beta> \<union> InV 2 insq) \<alpha> (Pred r ts) n dn' proj attrs v\<beta>s' bufs'" by blast
  have wfstate: "wf_rstate \<pi>' M' (AntiJoin \<alpha> (Pred r ts)) (SSAE SS\<alpha>' SS\<beta>' VV\<beta>' proj n)
                   (VVA VV\<alpha>' VV\<beta>' SS\<beta>' proj)"
  proof (rule wf_rstate.wf_AntiJoinAtom)
    show "M' = comp_op_r (\<lambda>k. if k = 1 then M\<alpha>' else M\<beta>') (antijoin_atom_op_r n dn' proj v\<beta>s' bufs')"
      using M'eq opI_eq by simp
    show "wf_rstate \<pi>' M\<alpha>' \<alpha> SS\<alpha>' VV\<alpha>'" by (rule wf\<alpha>')
    show "wf_rstate \<pi>' M\<beta>' (Pred r ts) SS\<beta>' VV\<beta>'" by (rule wf\<beta>')
    show "wf_antijoin_atomi_r SS\<alpha>' SS\<beta>' VV\<alpha>' VV\<beta>' \<alpha> (Pred r ts) n dn' proj attrs v\<beta>s' bufs'"
      using wfaj' unfolding SS\<alpha>'eq SS\<beta>'eq VV\<alpha>'eq VV\<beta>'eq .
  qed
  have card_aj: "card (FV_tra (AntiJoin \<alpha> (Pred r ts))) = length (attrs 1)"
  proof -
    have "fv_tra (AntiJoin \<alpha> (Pred r ts)) = fv_tra \<alpha>" using fv_sub by (simp add: sane_union_absorb)
    then show ?thesis unfolding attrs1 by (simp add: distinct_card)
  qed
  have vo: "rvalid_outputs (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n) (card (FV_tra (AntiJoin \<alpha> (Pred r ts)))) out"
    using ajVO outeq card_aj by simp
  have valdisj\<beta>: "{(v, i). routput.Val i v \<in> set o\<beta>} \<inter> dn\<beta> = {}"
    by (rule rvalid_outputs_Val_disjoint[OF vo\<beta>])
  have VV\<beta>'_alt: "VV\<beta>' = ooov\<beta> \<union> {(v, i). routput.Val i v \<in> set o\<beta>}" using VV\<beta>'eq inV2 by simp
  have dn\<beta>sub: "dn\<beta> \<subseteq> SS\<beta>'" using vc\<beta> unfolding rvalid_claims_def by simp
  have mono: "VVA ooov\<alpha> ooov\<beta> dn\<beta> proj \<subseteq> VVA VV\<alpha>' VV\<beta>' SS\<beta>' proj"
    unfolding VVA_def ANTIJOIN_alt VV\<beta>'_alt using mon\<alpha> dn\<beta>sub valdisj\<beta> by auto
  have fresh\<alpha>: "{(v, i). routput.Val i v \<in> set o\<alpha>} \<inter> ooov\<alpha> = {}" using vd\<alpha> by auto
  have old\<alpha>: "ooov\<alpha> - InV 1 insq = ooov\<alpha>" using fresh\<alpha> unfolding inV1 by auto
  have vd: "{(v, i). routput.Val i v \<in> set out} = VVA VV\<alpha>' VV\<beta>' SS\<beta>' proj - VVA ooov\<alpha> ooov\<beta> dn\<beta> proj"
    using ajVD outeq old\<alpha> VV\<alpha>'eq VV\<beta>'eq SS\<beta>'eq by simp
  have vc: "rvalid_claims (claims_of out) (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n) (SSAE SS\<alpha>' SS\<beta>' VV\<beta>' proj n)"
    using ajClaim outeq SS\<alpha>'eq SS\<beta>'eq VV\<beta>'eq by simp
  show ?case
  proof (rule exI[of _ "SSAE SS\<alpha>' SS\<beta>' VV\<beta>' proj n"], rule exI[of _ "VVA VV\<alpha>' VV\<beta>' SS\<beta>' proj"], intro conjI)
    show "wf_rstate \<pi>' M' (AntiJoin \<alpha> (Pred r ts)) (SSAE SS\<alpha>' SS\<beta>' VV\<beta>' proj n) (VVA VV\<alpha>' VV\<beta>' SS\<beta>' proj)"
      by (rule wfstate)
    show "rvalid_outputs (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n) (card (FV_tra (AntiJoin \<alpha> (Pred r ts)))) out"
      by (rule vo)
    show "VVA ooov\<alpha> ooov\<beta> dn\<beta> proj \<subseteq> VVA VV\<alpha>' VV\<beta>' SS\<beta>' proj" by (rule mono)
    show "{(v, i). routput.Val i v \<in> set out} = VVA VV\<alpha>' VV\<beta>' SS\<beta>' proj - VVA ooov\<alpha> ooov\<beta> dn\<beta> proj"
      by (rule vd)
    show "rvalid_claims (claims_of out) (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n) (SSAE SS\<alpha>' SS\<beta>' VV\<beta>' proj n)"
      by (rule vc)
  qed
next
  case (wf_Union M M_\<alpha> M_\<beta> dn attrs X \<pi> \<alpha> dn\<alpha> ooov\<alpha> \<beta> dn\<beta> ooov\<beta>)
  obtain o\<alpha> M\<alpha>' where s\<alpha>: "step M_\<alpha> x = (o\<alpha>, M\<alpha>')" by (metis surj_pair)
  obtain o\<beta> M\<beta>' where s\<beta>: "step M_\<beta> x = (o\<beta>, M\<beta>')" by (metis surj_pair)
  define insq :: "(2, event_data) rinput list" where "insq = rii x @ map (roi 2) o\<beta> @ map (roi 1) o\<alpha>"
  obtain outI opI where sI: "steps (union_op_r dn attrs X) insq = (outI, opI)" by (metis surj_pair)
  have s\<alpha>': "step ((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>) 1) x = (o\<alpha>, M\<alpha>')" using s\<alpha> by simp
  have s\<beta>': "step ((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>) 2) x = (o\<beta>, M\<beta>')" using s\<beta> by simp
  have fnup: "((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>)(1 := M\<alpha>', 2 := M\<beta>')) = (\<lambda>k. if k = 1 then M\<alpha>' else M\<beta>')"
    by (rule ext) (auto simp: fun_upd_def dest: not1_2_eq_2)
  have compstep: "step M x = (outI, comp_op_r (\<lambda>k::2. if k = 1 then M\<alpha>' else M\<beta>') opI)"
    using comp_op_r_step_2[OF s\<alpha>' s\<beta>' sI[unfolded insq_def]] wf_Union(1) fnup by simp
  have outeq: "out = outI" and M'eq: "M' = comp_op_r (\<lambda>k::2. if k = 1 then M\<alpha>' else M\<beta>') opI"
    using wf_Union(8) compstep by auto
  from wf_Union(3)[OF wf_Union(7) s\<alpha>] obtain SS\<alpha>' VV\<alpha>' where
    wf\<alpha>': "wf_rstate \<pi>' M\<alpha>' \<alpha> SS\<alpha>' VV\<alpha>'" and vo\<alpha>: "rvalid_outputs dn\<alpha> (card (FV_tra \<alpha>)) o\<alpha>" and
    mon\<alpha>: "ooov\<alpha> \<subseteq> VV\<alpha>'" and vd\<alpha>: "{(v, i). routput.Val i v \<in> set o\<alpha>} = VV\<alpha>' - ooov\<alpha>" and
    vc\<alpha>: "rvalid_claims (claims_of o\<alpha>) dn\<alpha> SS\<alpha>'" by blast
  from wf_Union(5)[OF wf_Union(7) s\<beta>] obtain SS\<beta>' VV\<beta>' where
    wf\<beta>': "wf_rstate \<pi>' M\<beta>' \<beta> SS\<beta>' VV\<beta>'" and vo\<beta>: "rvalid_outputs dn\<beta> (card (FV_tra \<beta>)) o\<beta>" and
    mon\<beta>: "ooov\<beta> \<subseteq> VV\<beta>'" and vd\<beta>: "{(v, i). routput.Val i v \<in> set o\<beta>} = VV\<beta>' - ooov\<beta>" and
    vc\<beta>: "rvalid_claims (claims_of o\<beta>) dn\<beta> SS\<beta>'" by blast
  have dn1: "dn 1 = dn\<alpha>" and dn2: "dn 2 = dn\<beta>" and attrs1: "attrs 1 = fv_tra \<alpha>"
    and attrs2: "attrs 2 = fv_tra \<beta>" and afv: "FV_tra \<alpha> = FV_tra \<beta>"
    using wf_Union(6) unfolding wf_unioni_r_def by simp_all
  have card\<alpha>: "card (FV_tra \<alpha>) = length (attrs 1)" unfolding attrs1 by (simp add: distinct_card)
  have card\<beta>: "card (FV_tra \<beta>) = length (attrs 2)" unfolding attrs2 by (simp add: distinct_card)
  have v2: "rvalid_inputs dn attrs (map (roi 2) o\<beta>)"
    by (rule rvalid_outputs_rvalid_inputs[OF vo\<beta>]) (rule dn2[symmetric], rule card\<beta>)
  have v1: "rvalid_inputs dn attrs (map (roi 1) o\<alpha>)"
    by (rule rvalid_outputs_rvalid_inputs[OF vo\<alpha>]) (rule dn1[symmetric], rule card\<alpha>)
  have loc1: "rin_D dn (map (roi 2) o\<beta>) 1 = dn 1" by (rule rin_D_map_roi_other) simp
  have v1': "rvalid_inputs (rin_D dn (map (roi 2) o\<beta>)) attrs (map (roi 1) o\<alpha>)"
  proof -
    have "rvalid_inputs (rin_D dn (map (roi 2) o\<beta>)) attrs (map (roi 1) o\<alpha>) = rvalid_inputs dn attrs (map (roi 1) o\<alpha>)"
      by (rule rvalid_inputs_map_roi_cong) (rule loc1)
    then show ?thesis using v1 by simp
  qed
  have vinsq: "rvalid_inputs dn attrs insq"
    unfolding insq_def by (simp add: rvalid_inputs_append v2 v1')
  note ujall = union_op_r_steps[OF wf_Union(6) vinsq sI]
  note ujVO = ujall[THEN conjunct1]
  note ujState = ujall[THEN conjunct2, THEN conjunct1]
  note ujVD = ujall[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note ujClaim = ujall[THEN conjunct2, THEN conjunct2, THEN conjunct2]
  have inA1: "InA 1 insq = claims_of o\<alpha>" and inA2: "InA 2 insq = claims_of o\<beta>"
    and inV1: "InV 1 insq = {(v, i). routput.Val i v \<in> set o\<alpha>}"
    and inV2: "InV 2 insq = {(v, i). routput.Val i v \<in> set o\<beta>}"
    unfolding insq_def by simp_all
  have SS\<alpha>'eq: "dn\<alpha> \<union> InA 1 insq = SS\<alpha>'" using vc\<alpha> unfolding rvalid_claims_def inA1 by auto
  have SS\<beta>'eq: "dn\<beta> \<union> InA 2 insq = SS\<beta>'" using vc\<beta> unfolding rvalid_claims_def inA2 by auto
  have VV\<alpha>'eq: "ooov\<alpha> \<union> {(v, i). routput.Val i v \<in> set o\<alpha>} = VV\<alpha>'" using vd\<alpha> mon\<alpha> by auto
  have VV\<beta>'eq: "ooov\<beta> \<union> {(v, i). routput.Val i v \<in> set o\<beta>} = VV\<beta>'" using vd\<beta> mon\<beta> by auto
  have ooovUN: "UNION attrs ooov\<alpha> ooov\<beta> \<union> UNION attrs (InV 1 insq) (InV 2 insq) = UNION attrs VV\<alpha>' VV\<beta>'"
    unfolding inV1 inV2 VV\<alpha>'eq[symmetric] VV\<beta>'eq[symmetric] by (auto simp: UNION_def)
  from ujState obtain dn' X' where opI_eq: "opI = union_op_r dn' attrs X'" and
    wfuj': "wf_unioni_r (dn\<alpha> \<union> InA 1 insq) (dn\<beta> \<union> InA 2 insq)
          (UNION attrs ooov\<alpha> ooov\<beta> \<union> UNION attrs (InV 1 insq) (InV 2 insq)) \<alpha> \<beta> dn' attrs X'" by blast
  have wfstate: "wf_rstate \<pi>' M' (Union \<alpha> \<beta>) (SSU SS\<alpha>' SS\<beta>' attrs) (UNION attrs VV\<alpha>' VV\<beta>')"
  proof (rule wf_rstate.wf_Union)
    show "M' = comp_op_r (\<lambda>k. if k = 1 then M\<alpha>' else M\<beta>') (union_op_r dn' attrs X')"
      using M'eq opI_eq by simp
    show "wf_rstate \<pi>' M\<alpha>' \<alpha> SS\<alpha>' VV\<alpha>'" by (rule wf\<alpha>')
    show "wf_rstate \<pi>' M\<beta>' \<beta> SS\<beta>' VV\<beta>'" by (rule wf\<beta>')
    show "wf_unioni_r SS\<alpha>' SS\<beta>' (UNION attrs VV\<alpha>' VV\<beta>') \<alpha> \<beta> dn' attrs X'"
      using wfuj' unfolding SS\<alpha>'eq SS\<beta>'eq ooovUN .
  qed
  have card_u: "card (FV_tra (Union \<alpha> \<beta>)) = length (attrs 1)"
  proof -
    have "fv_tra (Union \<alpha> \<beta>) = fv_tra \<alpha>" using afv by (simp add: sane_union_absorb)
    then show ?thesis unfolding attrs1 by (simp add: distinct_card)
  qed
  have vo: "rvalid_outputs (SSU dn\<alpha> dn\<beta> attrs) (card (FV_tra (Union \<alpha> \<beta>))) out"
    using ujVO outeq card_u by simp
  have vd: "{(v, i). routput.Val i v \<in> set out} = UNION attrs VV\<alpha>' VV\<beta>' - UNION attrs ooov\<alpha> ooov\<beta>"
  proof -
    have "{(v, i). routput.Val i v \<in> set out} = UNION attrs (InV 1 insq) (InV 2 insq) - UNION attrs ooov\<alpha> ooov\<beta>"
      using ujVD outeq by simp
    also have "\<dots> = UNION attrs VV\<alpha>' VV\<beta>' - UNION attrs ooov\<alpha> ooov\<beta>"
      unfolding inV1 inV2 VV\<alpha>'eq[symmetric] VV\<beta>'eq[symmetric] by (auto simp: UNION_def)
    finally show ?thesis .
  qed
  have mono: "UNION attrs ooov\<alpha> ooov\<beta> \<subseteq> UNION attrs VV\<alpha>' VV\<beta>'"
    using mon\<alpha> mon\<beta> unfolding VV\<alpha>'eq[symmetric] VV\<beta>'eq[symmetric] by (auto simp: UNION_def)
  have vc: "rvalid_claims (claims_of out) (SSU dn\<alpha> dn\<beta> attrs) (SSU SS\<alpha>' SS\<beta>' attrs)"
    using ujClaim outeq SS\<alpha>'eq SS\<beta>'eq by simp
  show ?case
  proof (rule exI[of _ "SSU SS\<alpha>' SS\<beta>' attrs"], rule exI[of _ "UNION attrs VV\<alpha>' VV\<beta>'"], intro conjI)
    show "wf_rstate \<pi>' M' (Union \<alpha> \<beta>) (SSU SS\<alpha>' SS\<beta>' attrs) (UNION attrs VV\<alpha>' VV\<beta>')" by (rule wfstate)
    show "rvalid_outputs (SSU dn\<alpha> dn\<beta> attrs) (card (FV_tra (Union \<alpha> \<beta>))) out" by (rule vo)
    show "UNION attrs ooov\<alpha> ooov\<beta> \<subseteq> UNION attrs VV\<alpha>' VV\<beta>'" by (rule mono)
    show "{(v, i). routput.Val i v \<in> set out} = UNION attrs VV\<alpha>' VV\<beta>' - UNION attrs ooov\<alpha> ooov\<beta>" by (rule vd)
    show "rvalid_claims (claims_of out) (SSU dn\<alpha> dn\<beta> attrs) (SSU SS\<alpha>' SS\<beta>' attrs)" by (rule vc)
  qed
next
  case (wf_Join M M_\<alpha> M_\<beta> dn attrs bufs \<pi> \<alpha> dn\<alpha> ooov\<alpha> \<beta> dn\<beta> ooov\<beta>)
  obtain o\<alpha> M\<alpha>' where s\<alpha>: "step M_\<alpha> x = (o\<alpha>, M\<alpha>')" by (metis surj_pair)
  obtain o\<beta> M\<beta>' where s\<beta>: "step M_\<beta> x = (o\<beta>, M\<beta>')" by (metis surj_pair)
  define insq :: "(2, event_data) rinput list" where "insq = rii x @ map (roi 2) o\<beta> @ map (roi 1) o\<alpha>"
  obtain outI opI where sI: "steps (join_op_r dn attrs bufs) insq = (outI, opI)" by (metis surj_pair)
  have s\<alpha>': "step ((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>) 1) x = (o\<alpha>, M\<alpha>')" using s\<alpha> by simp
  have s\<beta>': "step ((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>) 2) x = (o\<beta>, M\<beta>')" using s\<beta> by simp
  have fnup: "((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>)(1 := M\<alpha>', 2 := M\<beta>')) = (\<lambda>k. if k = 1 then M\<alpha>' else M\<beta>')"
    by (rule ext) (auto simp: fun_upd_def dest: not1_2_eq_2)
  have compstep: "step M x = (outI, comp_op_r (\<lambda>k::2. if k = 1 then M\<alpha>' else M\<beta>') opI)"
    using comp_op_r_step_2[OF s\<alpha>' s\<beta>' sI[unfolded insq_def]] wf_Join(1) fnup by simp
  have outeq: "out = outI" and M'eq: "M' = comp_op_r (\<lambda>k::2. if k = 1 then M\<alpha>' else M\<beta>') opI"
    using wf_Join(8) compstep by auto
  from wf_Join(3)[OF wf_Join(7) s\<alpha>] obtain SS\<alpha>' VV\<alpha>' where
    wf\<alpha>': "wf_rstate \<pi>' M\<alpha>' \<alpha> SS\<alpha>' VV\<alpha>'" and
    vo\<alpha>: "rvalid_outputs dn\<alpha> (card (FV_tra \<alpha>)) o\<alpha>" and
    mon\<alpha>: "ooov\<alpha> \<subseteq> VV\<alpha>'" and
    vd\<alpha>: "{(v, i). routput.Val i v \<in> set o\<alpha>} = VV\<alpha>' - ooov\<alpha>" and
    vc\<alpha>: "rvalid_claims (claims_of o\<alpha>) dn\<alpha> SS\<alpha>'" by blast
  from wf_Join(5)[OF wf_Join(7) s\<beta>] obtain SS\<beta>' VV\<beta>' where
    wf\<beta>': "wf_rstate \<pi>' M\<beta>' \<beta> SS\<beta>' VV\<beta>'" and
    vo\<beta>: "rvalid_outputs dn\<beta> (card (FV_tra \<beta>)) o\<beta>" and
    mon\<beta>: "ooov\<beta> \<subseteq> VV\<beta>'" and
    vd\<beta>: "{(v, i). routput.Val i v \<in> set o\<beta>} = VV\<beta>' - ooov\<beta>" and
    vc\<beta>: "rvalid_claims (claims_of o\<beta>) dn\<beta> SS\<beta>'" by blast
  have dn1: "dn 1 = dn\<alpha>" and dn2: "dn 2 = dn\<beta>" and attrs1: "attrs 1 = fv_tra \<alpha>"
    and attrs2: "attrs 2 = fv_tra \<beta>" and dist1: "distinct (attrs 1)" and dist2: "distinct (attrs 2)"
    using wf_Join(6) unfolding wf_joini_r_def by simp_all
  have card\<alpha>: "card (FV_tra \<alpha>) = length (attrs 1)" unfolding attrs1 by (simp add: distinct_card)
  have card\<beta>: "card (FV_tra \<beta>) = length (attrs 2)" unfolding attrs2 by (simp add: distinct_card)
  have ardn\<alpha>: "\<forall>(v,_) \<in> dn\<alpha>. length v = length (attrs 1)"
    using wf_rstate_SS_arity[OF wf_Join(2)] card\<alpha> by auto
  have ardn\<beta>: "\<forall>(v,_) \<in> dn\<beta>. length v = length (attrs 2)"
    using wf_rstate_SS_arity[OF wf_Join(4)] card\<beta> by auto
  have clen\<beta>: "\<forall>A. routput.Adv A \<in> set o\<beta> \<longrightarrow> (\<forall>(v,_) \<in> A. length v = card (FV_tra \<beta>))"
  proof (intro allI impI)
    fix A assume "routput.Adv A \<in> set o\<beta>"
    then have s1: "A \<subseteq> claims_of o\<beta>" by (rule Adv_sub_claims_of)
    have s2: "claims_of o\<beta> \<subseteq> SS\<beta>'" using vc\<beta> unfolding rvalid_claims_def by auto
    show "\<forall>(v,_) \<in> A. length v = card (FV_tra \<beta>)" using wf_rstate_SS_arity[OF wf\<beta>'] s1 s2 by auto
  qed
  have clen\<alpha>: "\<forall>A. routput.Adv A \<in> set o\<alpha> \<longrightarrow> (\<forall>(v,_) \<in> A. length v = card (FV_tra \<alpha>))"
  proof (intro allI impI)
    fix A assume "routput.Adv A \<in> set o\<alpha>"
    then have s1: "A \<subseteq> claims_of o\<alpha>" by (rule Adv_sub_claims_of)
    have s2: "claims_of o\<alpha> \<subseteq> SS\<alpha>'" using vc\<alpha> unfolding rvalid_claims_def by auto
    show "\<forall>(v,_) \<in> A. length v = card (FV_tra \<alpha>)" using wf_rstate_SS_arity[OF wf\<alpha>'] s1 s2 by auto
  qed
  have j2: "jvalid_inputs dn attrs (map (roi 2) o\<beta>)"
    by (rule rvalid_outputs_jvalid_inputs[where n="card (FV_tra \<beta>)" and k=2]) (use vo\<beta> clen\<beta> dn2 card\<beta> in auto)
  have j1: "jvalid_inputs dn attrs (map (roi 1) o\<alpha>)"
    by (rule rvalid_outputs_jvalid_inputs[where n="card (FV_tra \<alpha>)" and k=1]) (use vo\<alpha> clen\<alpha> dn1 card\<alpha> in auto)
  have loc1: "rin_D dn (map (roi 2) o\<beta>) 1 = dn 1" by (rule rin_D_map_roi_other) simp
  have j1': "jvalid_inputs (rin_D dn (map (roi 2) o\<beta>)) attrs (map (roi 1) o\<alpha>)"
  proof -
    have "jvalid_inputs (rin_D dn (map (roi 2) o\<beta>)) attrs (map (roi 1) o\<alpha>) = jvalid_inputs dn attrs (map (roi 1) o\<alpha>)"
      by (rule jvalid_inputs_map_roi_cong) (rule loc1)
    then show ?thesis using j1 by simp
  qed
  have vinsq: "jvalid_inputs dn attrs insq"
    unfolding insq_def by (simp add: jvalid_inputs_append j2 j1')
  note jall = join_op_r_steps[OF wf_Join(6) vinsq ardn\<alpha> ardn\<beta> sI]
  note jVO = jall[THEN conjunct1]
  note jState = jall[THEN conjunct2, THEN conjunct1]
  note jVD = jall[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note jClaim = jall[THEN conjunct2, THEN conjunct2, THEN conjunct2]
  have inA1: "InA 1 insq = claims_of o\<alpha>" and inA2: "InA 2 insq = claims_of o\<beta>"
    and inV1: "InV 1 insq = {(v, i). routput.Val i v \<in> set o\<alpha>}"
    and inV2: "InV 2 insq = {(v, i). routput.Val i v \<in> set o\<beta>}"
    unfolding insq_def by simp_all
  have SS\<alpha>'eq: "dn\<alpha> \<union> InA 1 insq = SS\<alpha>'" using vc\<alpha> unfolding rvalid_claims_def inA1 by auto
  have SS\<beta>'eq: "dn\<beta> \<union> InA 2 insq = SS\<beta>'" using vc\<beta> unfolding rvalid_claims_def inA2 by auto
  have VV\<alpha>'eq: "ooov\<alpha> \<union> InV 1 insq = VV\<alpha>'" using vd\<alpha> mon\<alpha> unfolding inV1 by auto
  have VV\<beta>'eq: "ooov\<beta> \<union> InV 2 insq = VV\<beta>'" using vd\<beta> mon\<beta> unfolding inV2 by auto
  from jState obtain dn' bufs' where opI_eq: "opI = join_op_r dn' attrs bufs'"
    and wfj': "wf_joini_r (dn\<alpha> \<union> InA 1 insq) (dn\<beta> \<union> InA 2 insq)
          (ooov\<alpha> \<union> InV 1 insq) (ooov\<beta> \<union> InV 2 insq) \<alpha> \<beta> dn' attrs bufs'" by blast
  have wfstate: "wf_rstate \<pi>' M' (Join \<alpha> \<beta>) (SSJ SS\<alpha>' SS\<beta>' attrs) (JOIN attrs VV\<alpha>' VV\<beta>')"
  proof (rule wf_rstate.wf_Join)
    show "M' = comp_op_r (\<lambda>k. if k = 1 then M\<alpha>' else M\<beta>') (join_op_r dn' attrs bufs')"
      using M'eq opI_eq by simp
    show "wf_rstate \<pi>' M\<alpha>' \<alpha> SS\<alpha>' VV\<alpha>'" by (rule wf\<alpha>')
    show "wf_rstate \<pi>' M\<beta>' \<beta> SS\<beta>' VV\<beta>'" by (rule wf\<beta>')
    show "wf_joini_r SS\<alpha>' SS\<beta>' VV\<alpha>' VV\<beta>' \<alpha> \<beta> dn' attrs bufs'"
      using wfj' unfolding SS\<alpha>'eq SS\<beta>'eq VV\<alpha>'eq VV\<beta>'eq .
  qed
  have card_j: "card (FV_tra (Join \<alpha> \<beta>)) = length (sane_union (attrs 1) (attrs 2))"
    unfolding attrs1 attrs2 using distinct_card[OF distinct_fv_tra, of "Join \<alpha> \<beta>"] by (simp del: set_fv_tra)
  have vo: "rvalid_outputs (SSJ dn\<alpha> dn\<beta> attrs) (card (FV_tra (Join \<alpha> \<beta>))) out"
    using jVO outeq card_j by simp
  have mono: "JOIN attrs ooov\<alpha> ooov\<beta> \<subseteq> JOIN attrs VV\<alpha>' VV\<beta>'"
    using mon\<alpha> mon\<beta> by (auto simp: JOIN_def)
  have vd: "{(v, i). routput.Val i v \<in> set out} = JOIN attrs VV\<alpha>' VV\<beta>' - JOIN attrs ooov\<alpha> ooov\<beta>"
    using jVD outeq by (simp add: VV\<alpha>'eq VV\<beta>'eq)
  have vc: "rvalid_claims (claims_of out) (SSJ dn\<alpha> dn\<beta> attrs) (SSJ SS\<alpha>' SS\<beta>' attrs)"
    using jClaim outeq SS\<alpha>'eq SS\<beta>'eq by simp
  show ?case
  proof (rule exI[of _ "SSJ SS\<alpha>' SS\<beta>' attrs"], rule exI[of _ "JOIN attrs VV\<alpha>' VV\<beta>'"], intro conjI)
    show "wf_rstate \<pi>' M' (Join \<alpha> \<beta>) (SSJ SS\<alpha>' SS\<beta>' attrs) (JOIN attrs VV\<alpha>' VV\<beta>')" by (rule wfstate)
    show "rvalid_outputs (SSJ dn\<alpha> dn\<beta> attrs) (card (FV_tra (Join \<alpha> \<beta>))) out" by (rule vo)
    show "JOIN attrs ooov\<alpha> ooov\<beta> \<subseteq> JOIN attrs VV\<alpha>' VV\<beta>'" by (rule mono)
    show "{(v, i). routput.Val i v \<in> set out} = JOIN attrs VV\<alpha>' VV\<beta>' - JOIN attrs ooov\<alpha> ooov\<beta>" by (rule vd)
    show "rvalid_claims (claims_of out) (SSJ dn\<alpha> dn\<beta> attrs) (SSJ SS\<alpha>' SS\<beta>' attrs)" by (rule vc)
  qed
next
  case (wf_FilterEq M M_\<alpha> attrs neg t1 t2 \<pi> \<alpha> dn\<alpha> ooov\<alpha>)
  obtain o\<alpha> M\<alpha>' where s\<alpha>: "step M_\<alpha> x = (o\<alpha>, M\<alpha>')" by (metis surj_pair)
  define insq :: "(1, event_data) rinput list" where "insq = rii x @ map (roi 0) o\<alpha>"
  obtain outI opI where sI: "steps (filtereq_op_r attrs neg t1 t2) insq = (outI, opI)" by (metis surj_pair)
  have s\<alpha>': "step ((\<lambda>k::1. M_\<alpha>) 0) x = (o\<alpha>, M\<alpha>')" using s\<alpha> by simp
  have fnup: "((\<lambda>k::1. M_\<alpha>)(0 := M\<alpha>')) = (\<lambda>k. M\<alpha>')" by (rule ext) (simp add: num1_eq_iff)
  have compstep: "step M x = (outI, comp_op_r (\<lambda>k::1. M\<alpha>') opI)"
    using comp_op_r_step_1[OF s\<alpha>' sI[unfolded insq_def]] wf_FilterEq(1) fnup by simp
  have outeq: "out = outI" and M'eq: "M' = comp_op_r (\<lambda>k::1. M\<alpha>') opI"
    using wf_FilterEq(8) compstep by auto
  from wf_FilterEq(3)[OF wf_FilterEq(7) s\<alpha>] obtain SS\<alpha>' VV\<alpha>' where
    wf\<alpha>': "wf_rstate \<pi>' M\<alpha>' \<alpha> SS\<alpha>' VV\<alpha>'" and
    vo\<alpha>: "rvalid_outputs dn\<alpha> (card (FV_tra \<alpha>)) o\<alpha>" and
    mon\<alpha>: "ooov\<alpha> \<subseteq> VV\<alpha>'" and
    vd\<alpha>: "{(v, i). routput.Val i v \<in> set o\<alpha>} = VV\<alpha>' - ooov\<alpha>" and
    vc\<alpha>: "rvalid_claims (claims_of o\<alpha>) dn\<alpha> SS\<alpha>'" by blast
  have attrs_eq: "attrs = fv_tra \<alpha>" by (rule wf_FilterEq(4))
  have fvt1: "Formula.fv_trm t1 \<subseteq> FV_tra \<alpha>" by (rule wf_FilterEq(5))
  have fvt2: "Formula.fv_trm t2 \<subseteq> FV_tra \<alpha>" by (rule wf_FilterEq(6))
  have sI': "steps (filtereq_op_r attrs neg t1 t2) (map (roi (0::1)) o\<alpha>) = (outI, opI)"
    using sI unfolding insq_def by (simp only: filtereq_op_r_rii)
  note FS = filtereq_op_r_steps[OF vo\<alpha> sI']
  have opI_eq: "opI = filtereq_op_r attrs neg t1 t2"
    and voI: "rvalid_outputs dn\<alpha> (card (FV_tra \<alpha>)) outI"
    and valI: "{(v, i). routput.Val i v \<in> set outI} = FILTER neg t1 t2 attrs {(v, i). routput.Val i v \<in> set o\<alpha>}"
    and clI: "claims_of outI = claims_of o\<alpha>" using FS by blast+
  have fveq: "FV_tra (FilterEq \<alpha> neg t1 t2) = FV_tra \<alpha>" using fv_tra_FilterEq[OF fvt1 fvt2] by simp
  have wfstate: "wf_rstate \<pi>' M' (FilterEq \<alpha> neg t1 t2) SS\<alpha>' (FILTER neg t1 t2 attrs VV\<alpha>')"
  proof (rule wf_rstate.wf_FilterEq)
    show "M' = comp_op_r (\<lambda>k::1. M\<alpha>') (filtereq_op_r attrs neg t1 t2)" using M'eq opI_eq by simp
    show "wf_rstate \<pi>' M\<alpha>' \<alpha> SS\<alpha>' VV\<alpha>'" by (rule wf\<alpha>')
    show "attrs = fv_tra \<alpha>" by (rule attrs_eq)
    show "Formula.fv_trm t1 \<subseteq> FV_tra \<alpha>" by (rule fvt1)
    show "Formula.fv_trm t2 \<subseteq> FV_tra \<alpha>" by (rule fvt2)
  qed
  have vo: "rvalid_outputs dn\<alpha> (card (FV_tra (FilterEq \<alpha> neg t1 t2))) out"
    using voI outeq fveq by simp
  have mono: "FILTER neg t1 t2 attrs ooov\<alpha> \<subseteq> FILTER neg t1 t2 attrs VV\<alpha>'"
    by (rule FILTER_mono[OF mon\<alpha>])
  have vd: "{(v, i). routput.Val i v \<in> set out} = FILTER neg t1 t2 attrs VV\<alpha>' - FILTER neg t1 t2 attrs ooov\<alpha>"
    unfolding outeq using valI vd\<alpha> by (simp add: FILTER_Diff)
  have vc: "rvalid_claims (claims_of out) dn\<alpha> SS\<alpha>'" using vc\<alpha> clI outeq by simp
  show ?case
  proof (rule exI[of _ SS\<alpha>'], rule exI[of _ "FILTER neg t1 t2 attrs VV\<alpha>'"], intro conjI)
    show "wf_rstate \<pi>' M' (FilterEq \<alpha> neg t1 t2) SS\<alpha>' (FILTER neg t1 t2 attrs VV\<alpha>')" by (rule wfstate)
    show "rvalid_outputs dn\<alpha> (card (FV_tra (FilterEq \<alpha> neg t1 t2))) out" by (rule vo)
    show "FILTER neg t1 t2 attrs ooov\<alpha> \<subseteq> FILTER neg t1 t2 attrs VV\<alpha>'" by (rule mono)
    show "{(v, i). routput.Val i v \<in> set out} = FILTER neg t1 t2 attrs VV\<alpha>' - FILTER neg t1 t2 attrs ooov\<alpha>" by (rule vd)
    show "rvalid_claims (claims_of out) dn\<alpha> SS\<alpha>'" by (rule vc)
  qed
next
  case (wf_ExtendEq M M_\<alpha> attrs out_attrs xb t \<pi> \<alpha> dn\<alpha> ooov\<alpha>)
  obtain o\<alpha> M\<alpha>' where s\<alpha>: "step M_\<alpha> x = (o\<alpha>, M\<alpha>')" by (metis surj_pair)
  define insq :: "(1, event_data) rinput list" where "insq = rii x @ map (roi 0) o\<alpha>"
  obtain outI opI where sI: "steps (extendeq_op_r attrs out_attrs xb t) insq = (outI, opI)" by (metis surj_pair)
  have s\<alpha>': "step ((\<lambda>k::1. M_\<alpha>) 0) x = (o\<alpha>, M\<alpha>')" using s\<alpha> by simp
  have fnup: "((\<lambda>k::1. M_\<alpha>)(0 := M\<alpha>')) = (\<lambda>k. M\<alpha>')" by (rule ext) (simp add: num1_eq_iff)
  have compstep: "step M x = (outI, comp_op_r (\<lambda>k::1. M\<alpha>') opI)"
    using comp_op_r_step_1[OF s\<alpha>' sI[unfolded insq_def]] wf_ExtendEq(1) fnup by simp
  have outeq: "out = outI" and M'eq: "M' = comp_op_r (\<lambda>k::1. M\<alpha>') opI"
    using wf_ExtendEq(8) compstep by auto
  from wf_ExtendEq(3)[OF wf_ExtendEq(7) s\<alpha>] obtain SS\<alpha>' VV\<alpha>' where
    wf\<alpha>': "wf_rstate \<pi>' M\<alpha>' \<alpha> SS\<alpha>' VV\<alpha>'" and
    vo\<alpha>: "rvalid_outputs dn\<alpha> (card (FV_tra \<alpha>)) o\<alpha>" and
    mon\<alpha>: "ooov\<alpha> \<subseteq> VV\<alpha>'" and
    vd\<alpha>: "{(v, i). routput.Val i v \<in> set o\<alpha>} = VV\<alpha>' - ooov\<alpha>" and
    vc\<alpha>: "rvalid_claims (claims_of o\<alpha>) dn\<alpha> SS\<alpha>'" by blast
  have attrs_eq: "attrs = fv_tra \<alpha>" by (rule wf_ExtendEq(4))
  have oa_eq: "out_attrs = fv_tra (ExtendEq \<alpha> xb t)" by (rule wf_ExtendEq(5))
  have fvt: "Formula.fv_trm t \<subseteq> FV_tra \<alpha>" by (rule wf_ExtendEq(6))
  have dist_attrs: "distinct attrs" unfolding attrs_eq by (rule distinct_fv_tra)
  have sub: "set attrs \<subseteq> set out_attrs" unfolding attrs_eq oa_eq
    using fv_tra_ExtendEq_set[OF fvt] by auto
  have card\<alpha>: "card (FV_tra \<alpha>) = length attrs" unfolding attrs_eq by (simp add: distinct_card)
  have cardE: "card (FV_tra (ExtendEq \<alpha> xb t)) = length out_attrs"
    unfolding oa_eq by (simp add: distinct_card[OF distinct_fv_tra] del: set_fv_tra)
  have ardn\<alpha>: "\<And>w i. (w, i) \<in> dn\<alpha> \<Longrightarrow> length w = length attrs"
    using wf_rstate_SS_arity[OF wf_ExtendEq(2)] card\<alpha> by auto
  have arSS\<alpha>': "\<And>w i. (w, i) \<in> SS\<alpha>' \<Longrightarrow> length w = length attrs"
    using wf_rstate_SS_arity[OF wf\<alpha>'] card\<alpha> by auto
  have arooov\<alpha>: "\<And>w i. (w, i) \<in> ooov\<alpha> \<Longrightarrow> length w = length attrs"
    using wf_rstate_VV_arity[OF wf_ExtendEq(2)] card\<alpha> by auto
  have arVV\<alpha>': "\<And>w i. (w, i) \<in> VV\<alpha>' \<Longrightarrow> length w = length attrs"
    using wf_rstate_VV_arity[OF wf\<alpha>'] card\<alpha> by auto
  have clen\<alpha>: "\<And>A' w j. routput.Adv A' \<in> set o\<alpha> \<Longrightarrow> (w, j) \<in> A' \<Longrightarrow> length w = length attrs"
  proof -
    fix A' w j assume aA': "routput.Adv A' \<in> set o\<alpha>" and wj: "(w, j) \<in> A'"
    have "A' \<subseteq> claims_of o\<alpha>" by (rule Adv_sub_claims_of[OF aA'])
    then have "(w, j) \<in> SS\<alpha>'" using wj vc\<alpha> unfolding rvalid_claims_def by auto
    then show "length w = length attrs" using arSS\<alpha>' by simp
  qed
  have vo\<alpha>': "rvalid_outputs dn\<alpha> (length attrs) o\<alpha>" using vo\<alpha> card\<alpha> by simp
  have sI': "steps (extendeq_op_r attrs out_attrs xb t) (map (roi (0::1)) o\<alpha>) = (outI, opI)"
    using sI unfolding insq_def by (simp only: extendeq_op_r_rii)
  have ES: "opI = extendeq_op_r attrs out_attrs xb t \<and>
      rvalid_outputs (CYL out_attrs attrs dn\<alpha>) (length out_attrs) outI \<and>
      {(v, i). routput.Val i v \<in> set outI} = EXTEND out_attrs attrs xb t {(v, i). routput.Val i v \<in> set o\<alpha>} \<and>
      claims_of outI = CYL out_attrs attrs (claims_of o\<alpha>)"
  proof (rule extendeq_op_r_steps)
    show "distinct attrs" by (rule dist_attrs)
    show "set attrs \<subseteq> set out_attrs" by (rule sub)
    show "\<And>w j. (w, j) \<in> dn\<alpha> \<Longrightarrow> length w = length attrs" using ardn\<alpha> by blast
    show "\<And>A' w j. routput.Adv A' \<in> set o\<alpha> \<Longrightarrow> (w, j) \<in> A' \<Longrightarrow> length w = length attrs" using clen\<alpha> by blast
    show "rvalid_outputs dn\<alpha> (length attrs) o\<alpha>" by (rule vo\<alpha>')
    show "steps (extendeq_op_r attrs out_attrs xb t) (map (roi (0::1)) o\<alpha>) = (outI, opI)" by (rule sI')
  qed
  have opI_eq: "opI = extendeq_op_r attrs out_attrs xb t"
    and voI: "rvalid_outputs (CYL out_attrs attrs dn\<alpha>) (length out_attrs) outI"
    and valI: "{(v, i). routput.Val i v \<in> set outI} = EXTEND out_attrs attrs xb t {(v, i). routput.Val i v \<in> set o\<alpha>}"
    and clI: "claims_of outI = CYL out_attrs attrs (claims_of o\<alpha>)" using ES by blast+
  have wfstate: "wf_rstate \<pi>' M' (ExtendEq \<alpha> xb t) (CYL out_attrs attrs SS\<alpha>') (EXTEND out_attrs attrs xb t VV\<alpha>')"
  proof (rule wf_rstate.wf_ExtendEq)
    show "M' = comp_op_r (\<lambda>k::1. M\<alpha>') (extendeq_op_r attrs out_attrs xb t)" using M'eq opI_eq by simp
    show "wf_rstate \<pi>' M\<alpha>' \<alpha> SS\<alpha>' VV\<alpha>'" by (rule wf\<alpha>')
    show "attrs = fv_tra \<alpha>" by (rule attrs_eq)
    show "out_attrs = fv_tra (ExtendEq \<alpha> xb t)" by (rule oa_eq)
    show "Formula.fv_trm t \<subseteq> FV_tra \<alpha>" by (rule fvt)
  qed
  have vo: "rvalid_outputs (CYL out_attrs attrs dn\<alpha>) (card (FV_tra (ExtendEq \<alpha> xb t))) out"
    using voI outeq cardE by simp
  have mono: "EXTEND out_attrs attrs xb t ooov\<alpha> \<subseteq> EXTEND out_attrs attrs xb t VV\<alpha>'"
    by (rule EXTEND_mono[OF mon\<alpha>])
  have vd: "{(v, i). routput.Val i v \<in> set out}
          = EXTEND out_attrs attrs xb t VV\<alpha>' - EXTEND out_attrs attrs xb t ooov\<alpha>"
  proof -
    have "{(v, i). routput.Val i v \<in> set out} = EXTEND out_attrs attrs xb t (VV\<alpha>' - ooov\<alpha>)"
      using valI vd\<alpha> by (simp add: outeq)
    also have "... = EXTEND out_attrs attrs xb t VV\<alpha>' - EXTEND out_attrs attrs xb t ooov\<alpha>"
      by (rule EXTEND_Diff[OF arVV\<alpha>' arooov\<alpha> dist_attrs sub])
    finally show ?thesis .
  qed
  have vc: "rvalid_claims (claims_of out) (CYL out_attrs attrs dn\<alpha>) (CYL out_attrs attrs SS\<alpha>')"
  proof -
    have D_sub: "dn\<alpha> \<subseteq> SS\<alpha>'" and cl_eq: "claims_of o\<alpha> = SS\<alpha>' - dn\<alpha>"
      using vc\<alpha> unfolding rvalid_claims_def by simp_all
    have "claims_of out = CYL out_attrs attrs SS\<alpha>' - CYL out_attrs attrs dn\<alpha>"
      using clI cl_eq by (simp add: outeq CYL_Diff)
    moreover have "CYL out_attrs attrs dn\<alpha> \<subseteq> CYL out_attrs attrs SS\<alpha>'"
      by (rule CYL_mono[OF D_sub])
    ultimately show ?thesis unfolding rvalid_claims_def by blast
  qed
  show ?case
  proof (rule exI[of _ "CYL out_attrs attrs SS\<alpha>'"],
         rule exI[of _ "EXTEND out_attrs attrs xb t VV\<alpha>'"], intro conjI)
    show "wf_rstate \<pi>' M' (ExtendEq \<alpha> xb t) (CYL out_attrs attrs SS\<alpha>') (EXTEND out_attrs attrs xb t VV\<alpha>')" by (rule wfstate)
    show "rvalid_outputs (CYL out_attrs attrs dn\<alpha>) (card (FV_tra (ExtendEq \<alpha> xb t))) out" by (rule vo)
    show "EXTEND out_attrs attrs xb t ooov\<alpha> \<subseteq> EXTEND out_attrs attrs xb t VV\<alpha>'" by (rule mono)
    show "{(v, i). routput.Val i v \<in> set out} = EXTEND out_attrs attrs xb t VV\<alpha>' - EXTEND out_attrs attrs xb t ooov\<alpha>" by (rule vd)
    show "rvalid_claims (claims_of out) (CYL out_attrs attrs dn\<alpha>) (CYL out_attrs attrs SS\<alpha>')" by (rule vc)
  qed
next
  case (wf_Equality M_Eq t1 t2 \<pi>)
  show ?case
  proof (cases x)
    case (Val q i v)
    have step: "step M_Eq x = ([], equality_op_r t1 t2)"
      using wf_Equality(1) Val by simp
    with wf_Equality(4) have out: "out = []" and m': "M' = equality_op_r t1 t2" by auto
    have wf: "wf_rstate \<pi>' M' (Equality t1 t2) (equality_settled t1 t2 \<pi>') (equality_verdicts t1 t2 \<pi>')"
      unfolding m' by (rule wf_rstate.wf_Equality[OF refl wf_Equality(2)])
    have ext: "extend_rt (rpin.Val q i v) \<pi> = Some \<pi>'" using wf_Equality(3) Val by simp
    have tau: "r\<tau> \<pi>' = r\<tau> \<pi>" by (rule extend_rt_Val_facts(2)[OF ext])
    have SSeq: "equality_settled t1 t2 \<pi>' = equality_settled t1 t2 \<pi>"
      by (rule equality_settled_cong[OF tau])
    have VVeq: "equality_verdicts t1 t2 \<pi>' = equality_verdicts t1 t2 \<pi>"
      by (rule equality_verdicts_cong[OF tau])
    have wf2: "wf_rstate \<pi>' M' (Equality t1 t2) (equality_settled t1 t2 \<pi>) (equality_verdicts t1 t2 \<pi>)"
      using wf unfolding SSeq VVeq .
    show ?thesis unfolding out
      by (intro exI[of _ "equality_settled t1 t2 \<pi>"] exI[of _ "equality_verdicts t1 t2 \<pi>"])
         (simp add: wf2 rvalid_claims_empty)
  next
    case (Adv A)
    have step: "step M_Eq x = ([], equality_op_r t1 t2)"
      using wf_Equality(1) Adv by simp
    with wf_Equality(4) have out: "out = []" and m': "M' = equality_op_r t1 t2" by auto
    have wf: "wf_rstate \<pi>' M' (Equality t1 t2) (equality_settled t1 t2 \<pi>') (equality_verdicts t1 t2 \<pi>')"
      unfolding m' by (rule wf_rstate.wf_Equality[OF refl wf_Equality(2)])
    have ext: "extend_rt (rpin.Adv A) \<pi> = Some \<pi>'" using wf_Equality(3) Adv by simp
    have tau: "r\<tau> \<pi>' = r\<tau> \<pi>" by (rule extend_rt_Adv_facts(2)[OF ext])
    have SSeq: "equality_settled t1 t2 \<pi>' = equality_settled t1 t2 \<pi>"
      by (rule equality_settled_cong[OF tau])
    have VVeq: "equality_verdicts t1 t2 \<pi>' = equality_verdicts t1 t2 \<pi>"
      by (rule equality_verdicts_cong[OF tau])
    have wf2: "wf_rstate \<pi>' M' (Equality t1 t2) (equality_settled t1 t2 \<pi>) (equality_verdicts t1 t2 \<pi>)"
      using wf unfolding SSeq VVeq .
    show ?thesis unfolding out
      by (intro exI[of _ "equality_settled t1 t2 \<pi>"] exI[of _ "equality_verdicts t1 t2 \<pi>"])
         (simp add: wf2 rvalid_claims_empty)
  next
    case (TS i t)
    have ext: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'" using wf_Equality(3) TS by simp
    define W :: "(event_data list \<times> nat) set" where
      "W = {(v, j). j = i \<and> length v = length (fv_tra (Equality t1 t2))}"
    have step: "step M_Eq x = (map (routput.Val i) (eq_witness t1 t2) @ [routput.Adv W], equality_op_r t1 t2)"
      using wf_Equality(1) TS unfolding W_def by simp
    with wf_Equality(4) have out: "out = map (routput.Val i) (eq_witness t1 t2) @ [routput.Adv W]"
      and m': "M' = equality_op_r t1 t2" by auto
    have wf: "wf_rstate \<pi>' M' (Equality t1 t2) (equality_settled t1 t2 \<pi>') (equality_verdicts t1 t2 \<pi>')"
      unfolding m' by (rule wf_rstate.wf_Equality[OF refl wf_Equality(2)])
    have tn: "r\<tau> \<pi> i = None" using extend_rt_Some_valid[OF ext] by simp
    have SS'eq: "equality_settled t1 t2 \<pi>' = equality_settled t1 t2 \<pi> \<union> W"
      unfolding W_def by (rule equality_settled_TS[OF ext])
    have freshSS: "W \<inter> equality_settled t1 t2 \<pi> = {}"
      unfolding W_def equality_settled_def using tn by auto
    have VV'eq: "equality_verdicts t1 t2 \<pi>' = equality_verdicts t1 t2 \<pi> \<union>
        {(w, j) | w j. j = i \<and> w \<in> set (eq_witness t1 t2)}"
      by (rule equality_verdicts_TS[OF wf_Equality(2) ext])
    have freshVV: "{(w, j) | w j. j = i \<and> w \<in> set (eq_witness t1 t2)} \<inter> equality_verdicts t1 t2 \<pi> = {}"
      unfolding equality_verdicts_char[OF wf_Equality(2)] using tn by auto
    have cardEq: "card (FV_tra (Equality t1 t2)) = length (fv_tra (Equality t1 t2))"
      using distinct_card[OF distinct_fv_tra, of "Equality t1 t2"] by (simp del: set_fv_tra)
    have mono: "equality_verdicts t1 t2 \<pi> \<subseteq> equality_verdicts t1 t2 \<pi>'" unfolding VV'eq by auto
    have vd: "{(v, j). routput.Val j v \<in> set out} = equality_verdicts t1 t2 \<pi>' - equality_verdicts t1 t2 \<pi>"
    proof -
      have so: "{(v, j). routput.Val j v \<in> set out} = {(w, j) | w j. j = i \<and> w \<in> set (eq_witness t1 t2)}"
        unfolding out by auto
      show ?thesis unfolding so VV'eq using freshVV by auto
    qed
    have rdgen: "rout_D D (map (routput.Val i) ws) = D" for D and ws :: "event_data list list"
      by (induct ws) auto
    have voW: "rvalid_outputs (equality_settled t1 t2 \<pi>) (card (FV_tra (Equality t1 t2)))
                 (map (routput.Val i) (eq_witness t1 t2))"
    proof (rule rvalid_outputs_all_Val_gen)
      show "\<forall>z \<in> set (map (routput.Val i) (eq_witness t1 t2)). \<exists>j w. z = routput.Val j w \<and>
              (w, j) \<notin> equality_settled t1 t2 \<pi> \<and> length w = card (FV_tra (Equality t1 t2))"
      proof
        fix z assume "z \<in> set (map (routput.Val i) (eq_witness t1 t2))"
        then obtain w where zw: "z = routput.Val i w" and w: "w \<in> set (eq_witness t1 t2)" by auto
        have "(w, i) \<notin> equality_settled t1 t2 \<pi>" unfolding equality_settled_def using tn by auto
        moreover have "length w = card (FV_tra (Equality t1 t2))"
          using eq_witness_length[OF wf_Equality(2) w] cardEq by simp
        ultimately show "\<exists>j w'. z = routput.Val j w' \<and> (w', j) \<notin> equality_settled t1 t2 \<pi> \<and>
              length w' = card (FV_tra (Equality t1 t2))"
          using zw by blast
      qed
    qed
    have vo: "rvalid_outputs (equality_settled t1 t2 \<pi>) (card (FV_tra (Equality t1 t2))) out"
      unfolding out rvalid_outputs_append_iff rdgen using voW freshSS by simp
    have cl: "claims_of out = W" unfolding out by (simp add: claims_of_append)
    have va: "rvalid_claims (claims_of out) (equality_settled t1 t2 \<pi>) (equality_settled t1 t2 \<pi>')"
      unfolding cl SS'eq rvalid_claims_def using freshSS by auto
    from wf vo mono vd va show ?thesis
      by (intro exI[of _ "equality_settled t1 t2 \<pi>'"] exI[of _ "equality_verdicts t1 t2 \<pi>'"]) simp
  qed
next
  case (wf_Exists M M_\<alpha> attrs dn\<alpha> X \<pi> \<alpha> ooov\<alpha>)
  obtain o\<alpha> M\<alpha>' where s\<alpha>: "step M_\<alpha> x = (o\<alpha>, M\<alpha>')" by (metis surj_pair)
  define insq :: "(1, event_data) rinput list" where "insq = rii x @ map (roi 0) o\<alpha>"
  obtain outI opI where sI: "steps (exists_op_r attrs dn\<alpha> X) insq = (outI, opI)" by (metis surj_pair)
  have s\<alpha>': "step ((\<lambda>k::1. M_\<alpha>) 0) x = (o\<alpha>, M\<alpha>')" using s\<alpha> by simp
  have fnup: "((\<lambda>k::1. M_\<alpha>)(0 := M\<alpha>')) = (\<lambda>k. M\<alpha>')" by (rule ext) (simp add: num1_eq_iff)
  have compstep: "step M x = (outI, comp_op_r (\<lambda>k::1. M\<alpha>') opI)"
    using comp_op_r_step_1[OF s\<alpha>' sI[unfolded insq_def]] wf_Exists(1) fnup by simp
  have outeq: "out = outI" and M'eq: "M' = comp_op_r (\<lambda>k::1. M\<alpha>') opI"
    using wf_Exists(6) compstep by auto
  from wf_Exists(3)[OF wf_Exists(5) s\<alpha>] obtain SS\<alpha>' VV\<alpha>' where
    wf\<alpha>': "wf_rstate \<pi>' M\<alpha>' \<alpha> SS\<alpha>' VV\<alpha>'" and
    vo\<alpha>: "rvalid_outputs dn\<alpha> (card (FV_tra \<alpha>)) o\<alpha>" and
    mon\<alpha>: "ooov\<alpha> \<subseteq> VV\<alpha>'" and
    vd\<alpha>: "{(v, i). routput.Val i v \<in> set o\<alpha>} = VV\<alpha>' - ooov\<alpha>" and
    vc\<alpha>: "rvalid_claims (claims_of o\<alpha>) dn\<alpha> SS\<alpha>'" by blast
  have wfe: "wf_existsi_r \<alpha> ooov\<alpha> attrs X" by (rule wf_Exists(4))
  have attrs_eq: "attrs = fv_tra \<alpha>" using wfe unfolding wf_existsi_r_def by simp
  have card\<alpha>: "card (FV_tra \<alpha>) = length attrs" unfolding attrs_eq by (simp add: distinct_card)
  have vo\<alpha>': "rvalid_outputs dn\<alpha> (length attrs) o\<alpha>" using vo\<alpha> card\<alpha> by simp
  have sI': "steps (exists_op_r attrs dn\<alpha> X) (map (roi (0::1)) o\<alpha>) = (outI, opI)"
    using sI unfolding insq_def by (simp only: exists_op_r_rii)
  note ES = exists_op_r_steps[OF wfe vo\<alpha>' sI']
  from ES obtain X' where
    opI_eq: "opI = exists_op_r attrs (dn\<alpha> \<union> claims_of o\<alpha>) X'" and
    wfX': "wf_existsi_r \<alpha> (ooov\<alpha> \<union> {(v, i). routput.Val i v \<in> set o\<alpha>}) attrs X'" by blast
  have voI: "rvalid_outputs (SSE attrs dn\<alpha>) (length (filter (\<lambda>x. x \<noteq> 0) attrs)) outI" using ES by blast
  have vdI: "{(u, j). routput.Val j u \<in> set outI}
           = EXISTS attrs (ooov\<alpha> \<union> {(v, i). routput.Val i v \<in> set o\<alpha>}) - EXISTS attrs ooov\<alpha>" using ES by blast
  have clI: "claims_of outI = SSE attrs (dn\<alpha> \<union> claims_of o\<alpha>) - SSE attrs dn\<alpha>" using ES by blast
  have SSeq: "dn\<alpha> \<union> claims_of o\<alpha> = SS\<alpha>'" using vc\<alpha> unfolding rvalid_claims_def by auto
  have VVeq: "ooov\<alpha> \<union> {(v, i). routput.Val i v \<in> set o\<alpha>} = VV\<alpha>'" using vd\<alpha> mon\<alpha> by auto
  have cardE: "card (FV_tra (Exists \<alpha>)) = length (filter (\<lambda>x. x \<noteq> 0) attrs)"
    unfolding attrs_eq by (rule card_FV_tra_Exists)
  have wfstate: "wf_rstate \<pi>' M' (Exists \<alpha>) (SSE attrs SS\<alpha>') (EXISTS attrs VV\<alpha>')"
  proof (rule wf_rstate.wf_Exists)
    show "M' = comp_op_r (\<lambda>k::1. M\<alpha>') (exists_op_r attrs SS\<alpha>' X')"
      using M'eq opI_eq SSeq by simp
    show "wf_rstate \<pi>' M\<alpha>' \<alpha> SS\<alpha>' VV\<alpha>'" by (rule wf\<alpha>')
    show "wf_existsi_r \<alpha> VV\<alpha>' attrs X'" using wfX' VVeq by simp
  qed
  have vo: "rvalid_outputs (SSE attrs dn\<alpha>) (card (FV_tra (Exists \<alpha>))) out"
    using voI outeq cardE by simp
  have mono: "EXISTS attrs ooov\<alpha> \<subseteq> EXISTS attrs VV\<alpha>'" by (rule EXISTS_mono[OF mon\<alpha>])
  have vd: "{(v, i). routput.Val i v \<in> set out} = EXISTS attrs VV\<alpha>' - EXISTS attrs ooov\<alpha>"
    using vdI outeq VVeq by simp
  have vc: "rvalid_claims (claims_of out) (SSE attrs dn\<alpha>) (SSE attrs SS\<alpha>')"
  proof -
    have dsub: "dn\<alpha> \<subseteq> SS\<alpha>'" using SSeq by auto
    have "claims_of out = SSE attrs SS\<alpha>' - SSE attrs dn\<alpha>" using clI outeq SSeq by simp
    moreover have "SSE attrs dn\<alpha> \<subseteq> SSE attrs SS\<alpha>'" by (rule SSE_mono[OF dsub])
    ultimately show ?thesis unfolding rvalid_claims_def by simp
  qed
  show ?case
  proof (rule exI[of _ "SSE attrs SS\<alpha>'"], rule exI[of _ "EXISTS attrs VV\<alpha>'"], intro conjI)
    show "wf_rstate \<pi>' M' (Exists \<alpha>) (SSE attrs SS\<alpha>') (EXISTS attrs VV\<alpha>')" by (rule wfstate)
    show "rvalid_outputs (SSE attrs dn\<alpha>) (card (FV_tra (Exists \<alpha>))) out" by (rule vo)
    show "EXISTS attrs ooov\<alpha> \<subseteq> EXISTS attrs VV\<alpha>'" by (rule mono)
    show "{(v, i). routput.Val i v \<in> set out} = EXISTS attrs VV\<alpha>' - EXISTS attrs ooov\<alpha>" by (rule vd)
    show "rvalid_claims (claims_of out) (SSE attrs dn\<alpha>) (SSE attrs SS\<alpha>')" by (rule vc)
  qed
next
  case (wf_Prev M M_\<beta> I n obs dn\<beta> pend \<pi> \<beta> ooov\<beta>)
  obtain o\<beta> M\<beta>' where s\<beta>: "step M_\<beta> x = (o\<beta>, M\<beta>')" by (metis surj_pair)
  define insq :: "(1, event_data) rinput list" where "insq = rii x @ map (roi 0) o\<beta>"
  obtain outI opI where sI: "steps (prev_op_r I n obs dn\<beta> pend) insq = (outI, opI)" by (metis surj_pair)
  have s\<beta>': "step ((\<lambda>k::1. M_\<beta>) 0) x = (o\<beta>, M\<beta>')" using s\<beta> by simp
  have fnup: "((\<lambda>k::1. M_\<beta>)(0 := M\<beta>')) = (\<lambda>k. M\<beta>')" by (rule ext) (simp add: num1_eq_iff)
  have compstep: "step M x = (outI, comp_op_r (\<lambda>k::1. M\<beta>') opI)"
    using comp_op_r_step_1[OF s\<beta>' sI[unfolded insq_def]] wf_Prev(1) fnup by simp
  have outeq: "out = outI" and M'eq: "M' = comp_op_r (\<lambda>k::1. M\<beta>') opI"
    using wf_Prev(8) compstep by auto
  from wf_Prev(3)[OF wf_Prev(7) s\<beta>] obtain SS\<beta>' VV\<beta>' where
    wf\<beta>': "wf_rstate \<pi>' M\<beta>' \<beta> SS\<beta>' VV\<beta>'" and
    vo\<beta>: "rvalid_outputs dn\<beta> (card (FV_tra \<beta>)) o\<beta>" and
    mon\<beta>: "ooov\<beta> \<subseteq> VV\<beta>'" and
    vd\<beta>: "{(v, k). routput.Val k v \<in> set o\<beta>} = VV\<beta>' - ooov\<beta>" and
    vc\<beta>: "rvalid_claims (claims_of o\<beta>) dn\<beta> SS\<beta>'" by blast
  have vo\<beta>': "rvalid_outputs dn\<beta> n o\<beta>" using vo\<beta> wf_Prev(6) by simp
  have SSeq: "dn\<beta> \<union> claims_of o\<beta> = SS\<beta>'" using vc\<beta> unfolding rvalid_claims_def by auto
  have VVeq: "ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>} = VV\<beta>'" using vd\<beta> mon\<beta> by auto
  have wfobs: "wf_obs_seq obs" using wf_Prev(4) unfolding wf_previ_r_def by blast
  have cardP: "card (FV_tra (Prev I \<beta>)) = n" using wf_Prev(6) by (simp add: fv_tra_def)
  have So: "prev_settled_o obs n X = prev_settled (r\<tau> \<pi>) n X"
    for X :: "(event_data list \<times> nat) set" by (rule prev_settled_o_rt[OF wf_Prev(5)])
  have Eo: "prev_emitted_o I obs X = prev_emitted I (r\<tau> \<pi>) X"
    for X :: "(event_data list \<times> nat) set" by (rule prev_emitted_o_rt[OF wf_Prev(5)])
  have VA_main: "\<exists>SS' VV'. wf_rstate \<pi>' M' (Prev I \<beta>) SS' VV' \<and>
     rvalid_outputs (prev_settled (r\<tau> \<pi>) n dn\<beta>) (card (FV_tra (Prev I \<beta>))) out \<and>
     prev_emitted I (r\<tau> \<pi>) ooov\<beta> \<subseteq> VV' \<and>
     {(v, k). routput.Val k v \<in> set out} = VV' - prev_emitted I (r\<tau> \<pi>) ooov\<beta> \<and>
     rvalid_claims (claims_of out) (prev_settled (r\<tau> \<pi>) n dn\<beta>) SS'"
    if taueq: "r\<tau> \<pi>' = r\<tau> \<pi>" and refl': "robs_reflects \<pi>' obs"
       and riie: "rii x = ([] :: (1, event_data) rinput list)"
  proof -
    have sI': "steps (prev_op_r I n obs dn\<beta> pend) (map (roi (0::1)) o\<beta>) = (outI, opI)"
      using sI riie unfolding insq_def by (metis append_Nil)
    from prev_op_r_steps_VA[OF wf_Prev(4) vo\<beta>' sI'] obtain pend2 where
      Pstate: "opI = prev_op_r I n obs (dn\<beta> \<union> claims_of o\<beta>) pend2"
        "wf_previ_r I obs (dn\<beta> \<union> claims_of o\<beta>) (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>}) n pend2" and
      Pvo: "rvalid_outputs (prev_settled_o obs n dn\<beta>) n outI" and
      Pvd: "{(v, k). routput.Val k v \<in> set outI} = prev_emitted_o I obs {(v, k). routput.Val k v \<in> set o\<beta>}" and
      Pcl: "claims_of outI = prev_settled_o obs n (dn\<beta> \<union> claims_of o\<beta>) - prev_settled_o obs n dn\<beta>" by blast
    have wfstate: "wf_rstate \<pi>' M' (Prev I \<beta>) (prev_settled (r\<tau> \<pi>') n SS\<beta>') (prev_emitted I (r\<tau> \<pi>') VV\<beta>')"
    proof (rule wf_rstate.wf_Prev)
      show "M' = comp_op_r (\<lambda>k::1. M\<beta>') (prev_op_r I n obs SS\<beta>' pend2)"
        using M'eq Pstate(1) SSeq by simp
      show "wf_rstate \<pi>' M\<beta>' \<beta> SS\<beta>' VV\<beta>'" by (rule wf\<beta>')
      show "wf_previ_r I obs SS\<beta>' VV\<beta>' n pend2" using Pstate(2) SSeq VVeq by simp
      show "robs_reflects \<pi>' obs" by (rule refl')
      show "n = card (FV_tra \<beta>)" by (rule wf_Prev(6))
    qed
    have vo: "rvalid_outputs (prev_settled (r\<tau> \<pi>) n dn\<beta>) (card (FV_tra (Prev I \<beta>))) out"
      using Pvo outeq cardP unfolding So by simp
    have mono: "prev_emitted I (r\<tau> \<pi>) ooov\<beta> \<subseteq> prev_emitted I (r\<tau> \<pi>') VV\<beta>'"
      unfolding taueq by (rule prev_emitted_mono[OF mon\<beta>])
    have spl: "prev_emitted I (r\<tau> \<pi>) VV\<beta>' - prev_emitted I (r\<tau> \<pi>) ooov\<beta>
        = (prev_emitted I (r\<tau> \<pi>) ooov\<beta> - prev_emitted I (r\<tau> \<pi>) ooov\<beta>) \<union> prev_emitted I (r\<tau> \<pi>) (VV\<beta>' - ooov\<beta>)"
      by (rule prev_emitted_split[OF mon\<beta>])
    have vd: "{(v, k). routput.Val k v \<in> set out}
            = prev_emitted I (r\<tau> \<pi>') VV\<beta>' - prev_emitted I (r\<tau> \<pi>) ooov\<beta>"
    proof -
      have "{(v, k). routput.Val k v \<in> set out} = prev_emitted I (r\<tau> \<pi>) (VV\<beta>' - ooov\<beta>)"
        using Pvd outeq vd\<beta> unfolding Eo by simp
      also have "\<dots> = prev_emitted I (r\<tau> \<pi>) VV\<beta>' - prev_emitted I (r\<tau> \<pi>) ooov\<beta>"
        unfolding spl by auto
      finally show ?thesis unfolding taueq .
    qed
    have vc: "rvalid_claims (claims_of out) (prev_settled (r\<tau> \<pi>) n dn\<beta>) (prev_settled (r\<tau> \<pi>') n SS\<beta>')"
    proof -
      have cl: "claims_of out = prev_settled (r\<tau> \<pi>') n SS\<beta>' - prev_settled (r\<tau> \<pi>) n dn\<beta>"
        using Pcl outeq SSeq unfolding So taueq by simp
      have sub: "prev_settled (r\<tau> \<pi>) n dn\<beta> \<subseteq> prev_settled (r\<tau> \<pi>') n SS\<beta>'"
        unfolding taueq using SSeq by (intro prev_settled_mono_dn) auto
      show ?thesis unfolding rvalid_claims_def cl using sub by simp
    qed
    show ?thesis
      by (rule exI[of _ "prev_settled (r\<tau> \<pi>') n SS\<beta>'"], rule exI[of _ "prev_emitted I (r\<tau> \<pi>') VV\<beta>'"])
         (use wfstate vo mono vd vc in simp)
  qed
  show ?case
  proof (cases x)
    case (Val p i v)
    have e: "extend_rt (rpin.Val p i v) \<pi> = Some \<pi>'" using wf_Prev(7) Val by simp
    show ?thesis
      using VA_main[OF extend_rt_Val_facts(2)[OF e] robs_reflects_Val[OF wf_Prev(5) e]] Val by simp
  next
    case (Adv A)
    have e: "extend_rt (rpin.Adv A) \<pi> = Some \<pi>'" using wf_Prev(7) Adv by simp
    show ?thesis
      using VA_main[OF extend_rt_Adv_facts(2)[OF e] robs_reflects_Adv[OF wf_Prev(5) e]] Adv by simp
  next
    case (TS i t)
    have extTS: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'" using wf_Prev(7) TS by simp
    have sI': "steps (prev_op_r I n obs dn\<beta> pend) (rinput.TS i t # map (roi (0::1)) o\<beta>) = (outI, opI)"
      using sI unfolding insq_def TS by simp
    from prev_op_r_steps_TS_batch[OF wf_Prev(4) wf_Prev(5) extTS vo\<beta>' sI'] obtain pend2 where
      Tstate: "opI = prev_op_r I n (insert_into_obsseq i t obs) (dn\<beta> \<union> claims_of o\<beta>) pend2"
        "wf_previ_r I (insert_into_obsseq i t obs) (dn\<beta> \<union> claims_of o\<beta>)
           (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>}) n pend2" and
      Tvo: "rvalid_outputs (prev_settled_o obs n dn\<beta>) n outI" and
      Tvd: "{(v, k). routput.Val k v \<in> set outI}
          = (prev_emitted_o I (insert_into_obsseq i t obs) ooov\<beta> - prev_emitted_o I obs ooov\<beta>)
            \<union> prev_emitted_o I (insert_into_obsseq i t obs) {(v, k). routput.Val k v \<in> set o\<beta>}" and
      Tcl: "claims_of outI = prev_settled_o (insert_into_obsseq i t obs) n (dn\<beta> \<union> claims_of o\<beta>)
                 - prev_settled_o obs n dn\<beta>" by blast
    have refl': "robs_reflects \<pi>' (insert_into_obsseq i t obs)"
      by (rule robs_reflects_TS[OF wf_Prev(5) wfobs extTS])
    have So': "prev_settled_o (insert_into_obsseq i t obs) n X = prev_settled (r\<tau> \<pi>') n X"
      for X :: "(event_data list \<times> nat) set" by (rule prev_settled_o_rt[OF refl'])
    have Eo': "prev_emitted_o I (insert_into_obsseq i t obs) X = prev_emitted I (r\<tau> \<pi>') X"
      for X :: "(event_data list \<times> nat) set" by (rule prev_emitted_o_rt[OF refl'])
    have wfstate: "wf_rstate \<pi>' M' (Prev I \<beta>) (prev_settled (r\<tau> \<pi>') n SS\<beta>') (prev_emitted I (r\<tau> \<pi>') VV\<beta>')"
    proof (rule wf_rstate.wf_Prev)
      show "M' = comp_op_r (\<lambda>k::1. M\<beta>') (prev_op_r I n (insert_into_obsseq i t obs) SS\<beta>' pend2)"
        using M'eq Tstate(1) SSeq by simp
      show "wf_rstate \<pi>' M\<beta>' \<beta> SS\<beta>' VV\<beta>'" by (rule wf\<beta>')
      show "wf_previ_r I (insert_into_obsseq i t obs) SS\<beta>' VV\<beta>' n pend2"
        using Tstate(2) SSeq VVeq by simp
      show "robs_reflects \<pi>' (insert_into_obsseq i t obs)" by (rule refl')
      show "n = card (FV_tra \<beta>)" by (rule wf_Prev(6))
    qed
    have vo: "rvalid_outputs (prev_settled (r\<tau> \<pi>) n dn\<beta>) (card (FV_tra (Prev I \<beta>))) out"
      using Tvo outeq cardP unfolding So by simp
    have emono: "prev_emitted I (r\<tau> \<pi>) ooov\<beta> \<subseteq> prev_emitted I (r\<tau> \<pi>') ooov\<beta>"
      unfolding Eo[symmetric] Eo'[symmetric]
      using special_certain_TS_mono[OF wf_Prev(5) wfobs extTS] by (auto simp: prev_emitted_o_def)
    have mono: "prev_emitted I (r\<tau> \<pi>) ooov\<beta> \<subseteq> prev_emitted I (r\<tau> \<pi>') VV\<beta>'"
      using emono prev_emitted_mono[OF mon\<beta>, of I "r\<tau> \<pi>'"] by blast
    have spl: "prev_emitted I (r\<tau> \<pi>') VV\<beta>' - prev_emitted I (r\<tau> \<pi>) ooov\<beta>
        = (prev_emitted I (r\<tau> \<pi>') ooov\<beta> - prev_emitted I (r\<tau> \<pi>) ooov\<beta>) \<union> prev_emitted I (r\<tau> \<pi>') (VV\<beta>' - ooov\<beta>)"
      by (rule prev_emitted_split[OF mon\<beta>])
    have vd: "{(v, k). routput.Val k v \<in> set out}
            = prev_emitted I (r\<tau> \<pi>') VV\<beta>' - prev_emitted I (r\<tau> \<pi>) ooov\<beta>"
    proof -
      have "{(v, k). routput.Val k v \<in> set out}
          = (prev_emitted I (r\<tau> \<pi>') ooov\<beta> - prev_emitted I (r\<tau> \<pi>) ooov\<beta>)
            \<union> prev_emitted I (r\<tau> \<pi>') (VV\<beta>' - ooov\<beta>)"
        using Tvd outeq vd\<beta> unfolding Eo Eo' by simp
      then show ?thesis unfolding spl by simp
    qed
    have vc: "rvalid_claims (claims_of out) (prev_settled (r\<tau> \<pi>) n dn\<beta>) (prev_settled (r\<tau> \<pi>') n SS\<beta>')"
    proof -
      have cl: "claims_of out = prev_settled (r\<tau> \<pi>') n SS\<beta>' - prev_settled (r\<tau> \<pi>) n dn\<beta>"
        using Tcl outeq SSeq unfolding So So' by simp
      have s1: "prev_settled (r\<tau> \<pi>) n dn\<beta> \<subseteq> prev_settled (r\<tau> \<pi>') n dn\<beta>"
        by (rule prev_settled_mono_tm[OF extend_rt_TS_r\<tau>_le[OF extTS]])
      have s2: "prev_settled (r\<tau> \<pi>') n dn\<beta> \<subseteq> prev_settled (r\<tau> \<pi>') n SS\<beta>'"
        using SSeq by (intro prev_settled_mono_dn) auto
      show ?thesis unfolding rvalid_claims_def cl using s1 s2 by auto
    qed
    show ?thesis
      by (rule exI[of _ "prev_settled (r\<tau> \<pi>') n SS\<beta>'"], rule exI[of _ "prev_emitted I (r\<tau> \<pi>') VV\<beta>'"])
         (use wfstate vo mono vd vc in simp)
  qed
next
  case (wf_Next M M_\<beta> I n obs dn\<beta> pend \<pi> \<beta> ooov\<beta>)
  obtain o\<beta> M\<beta>' where s\<beta>: "step M_\<beta> x = (o\<beta>, M\<beta>')" by (metis surj_pair)
  define insq :: "(1, event_data) rinput list" where "insq = rii x @ map (roi 0) o\<beta>"
  obtain outI opI where sI: "steps (next_op_r I n obs dn\<beta> pend) insq = (outI, opI)" by (metis surj_pair)
  have s\<beta>': "step ((\<lambda>k::1. M_\<beta>) 0) x = (o\<beta>, M\<beta>')" using s\<beta> by simp
  have fnup: "((\<lambda>k::1. M_\<beta>)(0 := M\<beta>')) = (\<lambda>k. M\<beta>')" by (rule ext) (simp add: num1_eq_iff)
  have compstep: "step M x = (outI, comp_op_r (\<lambda>k::1. M\<beta>') opI)"
    using comp_op_r_step_1[OF s\<beta>' sI[unfolded insq_def]] wf_Next(1) fnup by simp
  have outeq: "out = outI" and M'eq: "M' = comp_op_r (\<lambda>k::1. M\<beta>') opI"
    using wf_Next(8) compstep by auto
  from wf_Next(3)[OF wf_Next(7) s\<beta>] obtain SS\<beta>' VV\<beta>' where
    wf\<beta>': "wf_rstate \<pi>' M\<beta>' \<beta> SS\<beta>' VV\<beta>'" and
    vo\<beta>: "rvalid_outputs dn\<beta> (card (FV_tra \<beta>)) o\<beta>" and
    mon\<beta>: "ooov\<beta> \<subseteq> VV\<beta>'" and
    vd\<beta>: "{(v, k). routput.Val k v \<in> set o\<beta>} = VV\<beta>' - ooov\<beta>" and
    vc\<beta>: "rvalid_claims (claims_of o\<beta>) dn\<beta> SS\<beta>'" by blast
  have vo\<beta>': "rvalid_outputs dn\<beta> n o\<beta>" using vo\<beta> wf_Next(6) by simp
  have SSeq: "dn\<beta> \<union> claims_of o\<beta> = SS\<beta>'" using vc\<beta> unfolding rvalid_claims_def by auto
  have VVeq: "ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>} = VV\<beta>'" using vd\<beta> mon\<beta> by auto
  have wfobs: "wf_obs_seq obs" using wf_Next(4) unfolding wf_nexti_r_def by blast
  have cardN: "card (FV_tra (Next I \<beta>)) = n" using wf_Next(6) by (simp add: fv_tra_def)
  have So: "next_settled_o obs n X = next_settled (r\<tau> \<pi>) n X"
    for X :: "(event_data list \<times> nat) set" by (rule next_settled_o_rt[OF wf_Next(5)])
  have Eo: "next_emitted_o I obs X = next_emitted I (r\<tau> \<pi>) X"
    for X :: "(event_data list \<times> nat) set" by (rule next_emitted_o_rt[OF wf_Next(5)])
  have VA_main: "\<exists>SS' VV'. wf_rstate \<pi>' M' (Next I \<beta>) SS' VV' \<and>
     rvalid_outputs (next_settled (r\<tau> \<pi>) n dn\<beta>) (card (FV_tra (Next I \<beta>))) out \<and>
     next_emitted I (r\<tau> \<pi>) ooov\<beta> \<subseteq> VV' \<and>
     {(v, k). routput.Val k v \<in> set out} = VV' - next_emitted I (r\<tau> \<pi>) ooov\<beta> \<and>
     rvalid_claims (claims_of out) (next_settled (r\<tau> \<pi>) n dn\<beta>) SS'"
    if taueq: "r\<tau> \<pi>' = r\<tau> \<pi>" and refl': "robs_reflects \<pi>' obs"
       and riie: "rii x = ([] :: (1, event_data) rinput list)"
  proof -
    have sI': "steps (next_op_r I n obs dn\<beta> pend) (map (roi (0::1)) o\<beta>) = (outI, opI)"
      using sI riie unfolding insq_def by (metis append_Nil)
    from next_op_r_steps_VA[OF wf_Next(4) vo\<beta>' sI'] obtain pend2 where
      Pstate: "opI = next_op_r I n obs (dn\<beta> \<union> claims_of o\<beta>) pend2"
        "wf_nexti_r I obs (dn\<beta> \<union> claims_of o\<beta>) (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>}) n pend2" and
      Pvo: "rvalid_outputs (next_settled_o obs n dn\<beta>) n outI" and
      Pvd: "{(v, k). routput.Val k v \<in> set outI} = next_emitted_o I obs {(v, k). routput.Val k v \<in> set o\<beta>}" and
      Pcl: "claims_of outI = next_settled_o obs n (dn\<beta> \<union> claims_of o\<beta>) - next_settled_o obs n dn\<beta>" by blast
    have wfstate: "wf_rstate \<pi>' M' (Next I \<beta>) (next_settled (r\<tau> \<pi>') n SS\<beta>') (next_emitted I (r\<tau> \<pi>') VV\<beta>')"
    proof (rule wf_rstate.wf_Next)
      show "M' = comp_op_r (\<lambda>k::1. M\<beta>') (next_op_r I n obs SS\<beta>' pend2)"
        using M'eq Pstate(1) SSeq by simp
      show "wf_rstate \<pi>' M\<beta>' \<beta> SS\<beta>' VV\<beta>'" by (rule wf\<beta>')
      show "wf_nexti_r I obs SS\<beta>' VV\<beta>' n pend2" using Pstate(2) SSeq VVeq by simp
      show "robs_reflects \<pi>' obs" by (rule refl')
      show "n = card (FV_tra \<beta>)" by (rule wf_Next(6))
    qed
    have vo: "rvalid_outputs (next_settled (r\<tau> \<pi>) n dn\<beta>) (card (FV_tra (Next I \<beta>))) out"
      using Pvo outeq cardN unfolding So by simp
    have mono: "next_emitted I (r\<tau> \<pi>) ooov\<beta> \<subseteq> next_emitted I (r\<tau> \<pi>') VV\<beta>'"
      unfolding taueq by (rule next_emitted_mono[OF mon\<beta>])
    have spl: "next_emitted I (r\<tau> \<pi>) VV\<beta>' - next_emitted I (r\<tau> \<pi>) ooov\<beta>
        = (next_emitted I (r\<tau> \<pi>) ooov\<beta> - next_emitted I (r\<tau> \<pi>) ooov\<beta>) \<union> next_emitted I (r\<tau> \<pi>) (VV\<beta>' - ooov\<beta>)"
      by (rule next_emitted_split[OF mon\<beta>])
    have vd: "{(v, k). routput.Val k v \<in> set out}
            = next_emitted I (r\<tau> \<pi>') VV\<beta>' - next_emitted I (r\<tau> \<pi>) ooov\<beta>"
    proof -
      have "{(v, k). routput.Val k v \<in> set out} = next_emitted I (r\<tau> \<pi>) (VV\<beta>' - ooov\<beta>)"
        using Pvd outeq vd\<beta> unfolding Eo by simp
      also have "\<dots> = next_emitted I (r\<tau> \<pi>) VV\<beta>' - next_emitted I (r\<tau> \<pi>) ooov\<beta>"
        unfolding spl by auto
      finally show ?thesis unfolding taueq .
    qed
    have vc: "rvalid_claims (claims_of out) (next_settled (r\<tau> \<pi>) n dn\<beta>) (next_settled (r\<tau> \<pi>') n SS\<beta>')"
    proof -
      have cl: "claims_of out = next_settled (r\<tau> \<pi>') n SS\<beta>' - next_settled (r\<tau> \<pi>) n dn\<beta>"
        using Pcl outeq SSeq unfolding So taueq by simp
      have sub: "next_settled (r\<tau> \<pi>) n dn\<beta> \<subseteq> next_settled (r\<tau> \<pi>') n SS\<beta>'"
        unfolding taueq using SSeq by (intro next_settled_mono_dn) auto
      show ?thesis unfolding rvalid_claims_def cl using sub by simp
    qed
    show ?thesis
      by (rule exI[of _ "next_settled (r\<tau> \<pi>') n SS\<beta>'"], rule exI[of _ "next_emitted I (r\<tau> \<pi>') VV\<beta>'"])
         (use wfstate vo mono vd vc in simp)
  qed
  show ?case
  proof (cases x)
    case (Val p i v)
    have e: "extend_rt (rpin.Val p i v) \<pi> = Some \<pi>'" using wf_Next(7) Val by simp
    show ?thesis
      using VA_main[OF extend_rt_Val_facts(2)[OF e] robs_reflects_Val[OF wf_Next(5) e]] Val by simp
  next
    case (Adv A)
    have e: "extend_rt (rpin.Adv A) \<pi> = Some \<pi>'" using wf_Next(7) Adv by simp
    show ?thesis
      using VA_main[OF extend_rt_Adv_facts(2)[OF e] robs_reflects_Adv[OF wf_Next(5) e]] Adv by simp
  next
    case (TS i t)
    have extTS: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'" using wf_Next(7) TS by simp
    have sI': "steps (next_op_r I n obs dn\<beta> pend) (rinput.TS i t # map (roi (0::1)) o\<beta>) = (outI, opI)"
      using sI unfolding insq_def TS by simp
    from next_op_r_steps_TS_batch[OF wf_Next(4) wf_Next(5) extTS vo\<beta>' sI'] obtain pend2 where
      Tstate: "opI = next_op_r I n (insert_into_obsseq i t obs) (dn\<beta> \<union> claims_of o\<beta>) pend2"
        "wf_nexti_r I (insert_into_obsseq i t obs) (dn\<beta> \<union> claims_of o\<beta>)
           (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>}) n pend2" and
      Tvo: "rvalid_outputs (next_settled_o obs n dn\<beta>) n outI" and
      Tvd: "{(v, k). routput.Val k v \<in> set outI}
          = (next_emitted_o I (insert_into_obsseq i t obs) ooov\<beta> - next_emitted_o I obs ooov\<beta>)
            \<union> next_emitted_o I (insert_into_obsseq i t obs) {(v, k). routput.Val k v \<in> set o\<beta>}" and
      Tcl: "claims_of outI = next_settled_o (insert_into_obsseq i t obs) n (dn\<beta> \<union> claims_of o\<beta>)
                 - next_settled_o obs n dn\<beta>" by blast
    have refl': "robs_reflects \<pi>' (insert_into_obsseq i t obs)"
      by (rule robs_reflects_TS[OF wf_Next(5) wfobs extTS])
    have So': "next_settled_o (insert_into_obsseq i t obs) n X = next_settled (r\<tau> \<pi>') n X"
      for X :: "(event_data list \<times> nat) set" by (rule next_settled_o_rt[OF refl'])
    have Eo': "next_emitted_o I (insert_into_obsseq i t obs) X = next_emitted I (r\<tau> \<pi>') X"
      for X :: "(event_data list \<times> nat) set" by (rule next_emitted_o_rt[OF refl'])
    have wfstate: "wf_rstate \<pi>' M' (Next I \<beta>) (next_settled (r\<tau> \<pi>') n SS\<beta>') (next_emitted I (r\<tau> \<pi>') VV\<beta>')"
    proof (rule wf_rstate.wf_Next)
      show "M' = comp_op_r (\<lambda>k::1. M\<beta>') (next_op_r I n (insert_into_obsseq i t obs) SS\<beta>' pend2)"
        using M'eq Tstate(1) SSeq by simp
      show "wf_rstate \<pi>' M\<beta>' \<beta> SS\<beta>' VV\<beta>'" by (rule wf\<beta>')
      show "wf_nexti_r I (insert_into_obsseq i t obs) SS\<beta>' VV\<beta>' n pend2"
        using Tstate(2) SSeq VVeq by simp
      show "robs_reflects \<pi>' (insert_into_obsseq i t obs)" by (rule refl')
      show "n = card (FV_tra \<beta>)" by (rule wf_Next(6))
    qed
    have vo: "rvalid_outputs (next_settled (r\<tau> \<pi>) n dn\<beta>) (card (FV_tra (Next I \<beta>))) out"
      using Tvo outeq cardN unfolding So by simp
    have emono: "next_emitted I (r\<tau> \<pi>) ooov\<beta> \<subseteq> next_emitted I (r\<tau> \<pi>') ooov\<beta>"
      unfolding Eo[symmetric] Eo'[symmetric]
      using special_certain_TS_mono[OF wf_Next(5) wfobs extTS] by (auto simp: next_emitted_o_def)
    have mono: "next_emitted I (r\<tau> \<pi>) ooov\<beta> \<subseteq> next_emitted I (r\<tau> \<pi>') VV\<beta>'"
      using emono next_emitted_mono[OF mon\<beta>, of I "r\<tau> \<pi>'"] by blast
    have spl: "next_emitted I (r\<tau> \<pi>') VV\<beta>' - next_emitted I (r\<tau> \<pi>) ooov\<beta>
        = (next_emitted I (r\<tau> \<pi>') ooov\<beta> - next_emitted I (r\<tau> \<pi>) ooov\<beta>) \<union> next_emitted I (r\<tau> \<pi>') (VV\<beta>' - ooov\<beta>)"
      by (rule next_emitted_split[OF mon\<beta>])
    have vd: "{(v, k). routput.Val k v \<in> set out}
            = next_emitted I (r\<tau> \<pi>') VV\<beta>' - next_emitted I (r\<tau> \<pi>) ooov\<beta>"
    proof -
      have "{(v, k). routput.Val k v \<in> set out}
          = (next_emitted I (r\<tau> \<pi>') ooov\<beta> - next_emitted I (r\<tau> \<pi>) ooov\<beta>)
            \<union> next_emitted I (r\<tau> \<pi>') (VV\<beta>' - ooov\<beta>)"
        using Tvd outeq vd\<beta> unfolding Eo Eo' by simp
      then show ?thesis unfolding spl by simp
    qed
    have vc: "rvalid_claims (claims_of out) (next_settled (r\<tau> \<pi>) n dn\<beta>) (next_settled (r\<tau> \<pi>') n SS\<beta>')"
    proof -
      have cl: "claims_of out = next_settled (r\<tau> \<pi>') n SS\<beta>' - next_settled (r\<tau> \<pi>) n dn\<beta>"
        using Tcl outeq SSeq unfolding So So' by simp
      have s1: "next_settled (r\<tau> \<pi>) n dn\<beta> \<subseteq> next_settled (r\<tau> \<pi>') n dn\<beta>"
        by (rule next_settled_mono_tm[OF extend_rt_TS_r\<tau>_le[OF extTS]])
      have s2: "next_settled (r\<tau> \<pi>') n dn\<beta> \<subseteq> next_settled (r\<tau> \<pi>') n SS\<beta>'"
        using SSeq by (intro next_settled_mono_dn) auto
      show ?thesis unfolding rvalid_claims_def cl using s1 s2 by auto
    qed
    show ?thesis
      by (rule exI[of _ "next_settled (r\<tau> \<pi>') n SS\<beta>'"], rule exI[of _ "next_emitted I (r\<tau> \<pi>') VV\<beta>'"])
         (use wfstate vo mono vd vc in simp)
  qed
next
  case (wf_Since M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> \<alpha> ooov\<alpha> \<beta> ooov\<beta>)
  obtain o\<alpha> M\<alpha>' where s\<alpha>: "step M_\<alpha> x = (o\<alpha>, M\<alpha>')" by (metis surj_pair)
  obtain o\<beta> M\<beta>' where s\<beta>: "step M_\<beta> x = (o\<beta>, M\<beta>')" by (metis surj_pair)
  define insq :: "(2, event_data) rinput list" where "insq = rii x @ map (roi 2) o\<beta> @ map (roi 1) o\<alpha>"
  obtain outI opI where sI: "steps (since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) insq = (outI, opI)"
    by (metis surj_pair)
  have sIr: "steps (relayout_op outp (since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)) insq
           = (map (rout_map outp) outI, relayout_op outp opI)"
    by (rule relayout_op_steps[OF sI])
  have s\<alpha>': "step ((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>) 1) x = (o\<alpha>, M\<alpha>')" using s\<alpha> by simp
  have s\<beta>': "step ((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>) 2) x = (o\<beta>, M\<beta>')" using s\<beta> by simp
  have fnup: "((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>)(1 := M\<alpha>', 2 := M\<beta>')) = (\<lambda>k. if k = 1 then M\<alpha>' else M\<beta>')"
    by (rule ext) (auto simp: fun_upd_def dest: not1_2_eq_2)
  have compstep: "step M x = (map (rout_map outp) outI,
      comp_op_r (\<lambda>k::2. if k = 1 then M\<alpha>' else M\<beta>') (relayout_op outp opI))"
    using comp_op_r_step_2[OF s\<alpha>' s\<beta>' sIr[unfolded insq_def]] wf_Since(1) fnup by simp
  have outeq: "out = map (rout_map outp) outI"
    and M'eq: "M' = comp_op_r (\<lambda>k::2. if k = 1 then M\<alpha>' else M\<beta>') (relayout_op outp opI)"
    using wf_Since(13) compstep by auto
  from wf_Since(3)[OF wf_Since(12) s\<alpha>] obtain SS\<alpha>' VV\<alpha>' where
    wf\<alpha>': "wf_rstate \<pi>' M\<alpha>' \<alpha> SS\<alpha>' VV\<alpha>'" and
    vo\<alpha>: "rvalid_outputs dn\<alpha> (card (FV_tra \<alpha>)) o\<alpha>" and
    mon\<alpha>: "ooov\<alpha> \<subseteq> VV\<alpha>'" and
    vd\<alpha>: "{(v, k). routput.Val k v \<in> set o\<alpha>} = VV\<alpha>' - ooov\<alpha>" and
    vc\<alpha>: "rvalid_claims (claims_of o\<alpha>) dn\<alpha> SS\<alpha>'" by blast
  from wf_Since(5)[OF wf_Since(12) s\<beta>] obtain SS\<beta>' VV\<beta>' where
    wf\<beta>': "wf_rstate \<pi>' M\<beta>' \<beta> SS\<beta>' VV\<beta>'" and
    vo\<beta>: "rvalid_outputs dn\<beta> (card (FV_tra \<beta>)) o\<beta>" and
    mon\<beta>: "ooov\<beta> \<subseteq> VV\<beta>'" and
    vd\<beta>: "{(v, k). routput.Val k v \<in> set o\<beta>} = VV\<beta>' - ooov\<beta>" and
    vc\<beta>: "rvalid_claims (claims_of o\<beta>) dn\<beta> SS\<beta>'" by blast
  have vo\<beta>': "rvalid_outputs dn\<beta> n o\<beta>" using vo\<beta> wf_Since(8) by simp
  have SS\<alpha>eq: "dn\<alpha> \<union> claims_of o\<alpha> = SS\<alpha>'" using vc\<alpha> unfolding rvalid_claims_def by auto
  have SS\<beta>eq: "dn\<beta> \<union> claims_of o\<beta> = SS\<beta>'" using vc\<beta> unfolding rvalid_claims_def by auto
  have VV\<alpha>eq: "ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>} = VV\<alpha>'" using vd\<alpha> mon\<alpha> by auto
  have VV\<beta>eq: "ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>} = VV\<beta>'" using vd\<beta> mon\<beta> by auto
  have wfobs: "wf_obs_seq obs" using wf_Since(6) unfolding wf_sincei_r_def by blast
  have fveq: "FV_tra (Since \<alpha> I \<beta>) = FV_tra \<beta>" using wf_Since(11) by auto
  have cardS: "card (FV_tra (Since \<alpha> I \<beta>)) = n" using wf_Since(8) fveq by simp
  have len\<beta>: "length (fv_tra \<beta>) = n"
    using wf_Since(8) by (metis distinct_card distinct_fv_tra)
  have lenS: "length (fv_tra (Since \<alpha> I \<beta>)) = n"
    using cardS by (metis distinct_card distinct_fv_tra)
  have lenf: "length (outp u) = n" if "length u = n" for u
    unfolding wf_Since(10) using lenS by simp
  have injn: "u = w" if lu: "length u = n" and lw: "length w = n" and e: "outp u = outp w" for u w
  proof (rule perm_tuple_inj_on[of "fv_tra \<beta>" "fv_tra (Since \<alpha> I \<beta>)"])
    show "distinct (fv_tra \<beta>)" by (rule distinct_fv_tra)
    show "set (fv_tra (Since \<alpha> I \<beta>)) = set (fv_tra \<beta>)" using fveq by simp
    show "length u = length (fv_tra \<beta>)" using lu len\<beta> by simp
    show "length w = length (fv_tra \<beta>)" using lw len\<beta> by simp
    show "perm_tuple (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>)) u
        = perm_tuple (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>)) w"
      using e unfolding wf_Since(10) .
  qed
  have inj_ap: "inj_on (apfst outp) {p. length (fst p) = n}"
  proof (rule inj_onI)
    fix p q assume p: "p \<in> {p. length (fst p) = n}" and q: "q \<in> {p. length (fst p) = n}"
      and e: "apfst outp p = apfst outp q"
    obtain a i where pp: "p = (a, i)" by fastforce
    obtain b j where qq: "q = (b, j)" by fastforce
    have "outp a = outp b" "i = j" using e unfolding pp qq by auto
    then show "p = q" using injn p q unfolding pp qq by auto
  qed
  have ar\<beta>n: "\<forall>(u, k) \<in> ooov\<beta>. length u = n"
    using wf_rstate_VV_arity[OF wf_Since(4)] wf_Since(8) by auto
  have ar\<beta>'n: "\<forall>(u, k) \<in> VV\<beta>'. length u = n"
    using wf_rstate_VV_arity[OF wf\<beta>'] wf_Since(8) by auto
  have Ear: "since_emitted proj I tm X Y \<subseteq> {p. length (fst p) = n}"
    if "\<forall>(u, k) \<in> Y. length u = n" for tm X Y
    using since_emitted_arity[OF that] by fastforce
  have Sar: "since_settled proj I tm n X Y \<subseteq> {p. length (fst p) = n}" for tm X Y
    using since_settled_arity by fastforce
  have imdiff: "apfst outp ` (A - B) = apfst outp ` A - apfst outp ` B"
    if As: "A \<subseteq> {p. length (fst p) = n}" and Bs: "B \<subseteq> {p. length (fst p) = n}" for A B
  proof (intro equalityI subsetI)
    fix q assume "q \<in> apfst outp ` (A - B)"
    then obtain p where pA: "p \<in> A" and pB: "p \<notin> B" and q: "q = apfst outp p" by auto
    have "q \<notin> apfst outp ` B"
    proof
      assume "q \<in> apfst outp ` B"
      then obtain p' where p'B: "p' \<in> B" and q': "q = apfst outp p'" by auto
      have "p = p'"
        by (rule inj_onD[OF inj_ap]) (use q q' As Bs pA p'B in auto)
      then show False using pB p'B by simp
    qed
    then show "q \<in> apfst outp ` A - apfst outp ` B" using pA q by auto
  next
    fix q assume "q \<in> apfst outp ` A - apfst outp ` B"
    then obtain p where pA: "p \<in> A" and q: "q = apfst outp p" and nB: "q \<notin> apfst outp ` B" by auto
    have "p \<notin> B" using nB q by auto
    then show "q \<in> apfst outp ` (A - B)" using pA q by auto
  qed
  define obs2 where "obs2 = (case x of rpin.TS i t \<Rightarrow> insert_into_obsseq i t obs | _ \<Rightarrow> obs)"
  from since_op_r_steps_full[OF wf_Since(6) wf_Since(7) wf_Since(12) vo\<beta>' vo\<alpha>
      sI[unfolded insq_def] obs2_def] obtain v\<alpha>2 v\<beta>2 where
    opIeq: "opI = since_op_r proj I n obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>2 v\<beta>2" and
    Cwf: "wf_sincei_r I obs2 (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
            (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>}) n v\<alpha>2 v\<beta>2" and
    refl': "robs_reflects \<pi>' obs2" and
    Cvo: "rvalid_outputs (since_settled_o proj I obs n dn\<alpha> dn\<beta>) n outI" and
    Cvd: "{(v, k). routput.Val k v \<in> set outI}
        = since_emitted_o proj I obs2 (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
            (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>})
          - since_emitted_o proj I obs ooov\<alpha> ooov\<beta>" and
    Ccl: "claims_of outI = since_settled_o proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
        - since_settled_o proj I obs n dn\<alpha> dn\<beta>" by blast
  have So: "since_settled_o proj I obs n X Y = since_settled proj I (r\<tau> \<pi>) n X Y"
    for X Y :: "(event_data list \<times> nat) set" by (rule since_settled_o_rt[OF wf_Since(7)])
  have Eo: "since_emitted_o proj I obs X Y = since_emitted proj I (r\<tau> \<pi>) X Y"
    for X Y :: "(event_data list \<times> nat) set" by (rule since_emitted_o_rt[OF wf_Since(7)])
  have So': "since_settled_o proj I obs2 n X Y = since_settled proj I (r\<tau> \<pi>') n X Y"
    for X Y :: "(event_data list \<times> nat) set" by (rule since_settled_o_rt[OF refl'])
  have Eo': "since_emitted_o proj I obs2 X Y = since_emitted proj I (r\<tau> \<pi>') X Y"
    for X Y :: "(event_data list \<times> nat) set" by (rule since_emitted_o_rt[OF refl'])
  have qmono: "tp_qualifies I obs2 j k" if q: "tp_qualifies I obs j k" for j k
  proof (cases x)
    case (Val p i v)
    have "obs2 = obs" unfolding obs2_def Val by simp
    then show ?thesis using q by simp
  next
    case (Adv A)
    have "obs2 = obs" unfolding obs2_def Adv by simp
    then show ?thesis using q by simp
  next
    case (TS i t)
    have extTS: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'" using wf_Since(12) TS by simp
    have o2: "obs2 = insert_into_obsseq i t obs" unfolding obs2_def TS by simp
    show ?thesis unfolding o2
      using tp_qualifies_TS_mono[OF wf_Since(7) wfobs extTS] q by blast
  qed
  have taumono: "r\<tau> \<pi> \<subseteq>\<^sub>m r\<tau> \<pi>'"
  proof (cases x)
    case (Val p i v)
    have e: "extend_rt (rpin.Val p i v) \<pi> = Some \<pi>'" using wf_Since(12) Val by simp
    show ?thesis by (simp add: extend_rt_Val_facts(2)[OF e] map_le_refl)
  next
    case (Adv A)
    have e: "extend_rt (rpin.Adv A) \<pi> = Some \<pi>'" using wf_Since(12) Adv by simp
    show ?thesis by (simp add: extend_rt_Adv_facts(2)[OF e] map_le_refl)
  next
    case (TS i t)
    have extTS: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'" using wf_Since(12) TS by simp
    show ?thesis by (rule extend_rt_TS_r\<tau>_le[OF extTS])
  qed
  have wfstate: "wf_rstate \<pi>' M' (Since \<alpha> I \<beta>)
      (apfst outp ` since_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>')
      (apfst outp ` since_emitted proj I (r\<tau> \<pi>') VV\<alpha>' VV\<beta>')"
  proof (rule wf_rstate.wf_Since)
    show "M' = comp_op_r (\<lambda>k. if k = 1 then M\<alpha>' else M\<beta>')
            (relayout_op outp (since_op_r proj I n obs2 SS\<alpha>' SS\<beta>' v\<alpha>2 v\<beta>2))"
      using M'eq opIeq SS\<alpha>eq SS\<beta>eq by simp
    show "wf_rstate \<pi>' M\<alpha>' \<alpha> SS\<alpha>' VV\<alpha>'" by (rule wf\<alpha>')
    show "wf_rstate \<pi>' M\<beta>' \<beta> SS\<beta>' VV\<beta>'" by (rule wf\<beta>')
    show "wf_sincei_r I obs2 VV\<alpha>' VV\<beta>' n v\<alpha>2 v\<beta>2" using Cwf VV\<alpha>eq VV\<beta>eq by simp
    show "robs_reflects \<pi>' obs2" by (rule refl')
    show "n = card (FV_tra \<beta>)" by (rule wf_Since(8))
    show "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" by (rule wf_Since(9))
    show "outp = perm_tuple (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>))" by (rule wf_Since(10))
    show "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" by (rule wf_Since(11))
  qed
  have Aar: "\<forall>A. routput.Adv A \<in> set outI \<longrightarrow> (\<forall>(u, k) \<in> A. length u = n)"
  proof (intro allI impI)
    fix A assume "routput.Adv A \<in> set outI"
    then have "A \<subseteq> claims_of outI" by (rule Adv_sub_claims_of)
    then have "A \<subseteq> since_settled_o proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)"
      unfolding Ccl by auto
    then show "\<forall>(u, k) \<in> A. length u = n" by (auto simp: since_settled_o_def)
  qed
  have Dar: "\<forall>(u, k) \<in> since_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>. length u = n"
    using since_settled_arity by fastforce
  have vo: "rvalid_outputs (apfst outp ` since_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>)
      (card (FV_tra (Since \<alpha> I \<beta>))) out"
    unfolding outeq cardS
    by (rule rvalid_outputs_rout_map[OF injn lenf Cvo[unfolded So] Dar Aar])
  have monocore: "since_emitted proj I (r\<tau> \<pi>) ooov\<alpha> ooov\<beta>
                \<subseteq> since_emitted proj I (r\<tau> \<pi>') VV\<alpha>' VV\<beta>'"
  proof -
    have "since_emitted_o proj I obs ooov\<alpha> ooov\<beta> \<subseteq> since_emitted_o proj I obs2 ooov\<alpha> ooov\<beta>"
      by (rule since_emitted_o_obs_mono) (rule qmono)
    also have "\<dots> \<subseteq> since_emitted_o proj I obs2 VV\<alpha>' VV\<beta>'"
      by (intro since_emitted_o_mono) (use mon\<alpha> mon\<beta> in auto)
    finally show ?thesis unfolding Eo Eo' .
  qed
  have mono: "apfst outp ` since_emitted proj I (r\<tau> \<pi>) ooov\<alpha> ooov\<beta>
            \<subseteq> apfst outp ` since_emitted proj I (r\<tau> \<pi>') VV\<alpha>' VV\<beta>'"
    by (rule image_mono[OF monocore])
  have vdcore: "{(v, k). routput.Val k v \<in> set outI}
          = since_emitted proj I (r\<tau> \<pi>') VV\<alpha>' VV\<beta>' - since_emitted proj I (r\<tau> \<pi>) ooov\<alpha> ooov\<beta>"
    using Cvd unfolding Eo Eo' VV\<alpha>eq VV\<beta>eq by simp
  have vd: "{(w, k). routput.Val k w \<in> set out}
          = apfst outp ` since_emitted proj I (r\<tau> \<pi>') VV\<alpha>' VV\<beta>'
            - apfst outp ` since_emitted proj I (r\<tau> \<pi>) ooov\<alpha> ooov\<beta>"
  proof -
    have "{(w, k). routput.Val k w \<in> set out}
        = apfst outp ` {(v, k). routput.Val k v \<in> set outI}"
      unfolding outeq by (rule val_set_rout_map)
    also have "\<dots> = apfst outp ` (since_emitted proj I (r\<tau> \<pi>') VV\<alpha>' VV\<beta>'
                    - since_emitted proj I (r\<tau> \<pi>) ooov\<alpha> ooov\<beta>)"
      unfolding vdcore by (rule refl)
    also have "\<dots> = apfst outp ` since_emitted proj I (r\<tau> \<pi>') VV\<alpha>' VV\<beta>'
                  - apfst outp ` since_emitted proj I (r\<tau> \<pi>) ooov\<alpha> ooov\<beta>"
      by (rule imdiff[OF Ear[OF ar\<beta>'n] Ear[OF ar\<beta>n]])
    finally show ?thesis .
  qed
  have vc: "rvalid_claims (claims_of out)
      (apfst outp ` since_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>)
      (apfst outp ` since_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>')"
  proof -
    have clcore: "claims_of outI = since_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'
                                 - since_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>"
      using Ccl unfolding So So' SS\<alpha>eq SS\<beta>eq by simp
    have cl: "claims_of out = apfst outp ` since_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'
                            - apfst outp ` since_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>"
    proof -
      have "claims_of out = apfst outp ` claims_of outI"
        unfolding outeq by (rule claims_of_rout_map)
      also have "\<dots> = apfst outp ` (since_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'
                      - since_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>)"
        unfolding clcore by (rule refl)
      also have "\<dots> = apfst outp ` since_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'
                    - apfst outp ` since_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>"
        by (rule imdiff[OF Sar Sar])
      finally show ?thesis .
    qed
    have s1: "since_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> \<subseteq> since_settled proj I (r\<tau> \<pi>') n dn\<alpha> dn\<beta>"
      by (rule since_settled_rextends[OF extend_rt_rextends[OF wf_Since(12)]])
    have s2: "since_settled proj I (r\<tau> \<pi>') n dn\<alpha> dn\<beta> \<subseteq> since_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'"
      using SS\<alpha>eq SS\<beta>eq by (intro since_settled_mono_dn) auto
    have sub: "apfst outp ` since_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>
             \<subseteq> apfst outp ` since_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'"
      by (rule image_mono) (use s1 s2 in auto)
    show ?thesis unfolding rvalid_claims_def cl using sub by auto
  qed
  show ?case
    by (rule exI[of _ "apfst outp ` since_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'"],
        rule exI[of _ "apfst outp ` since_emitted proj I (r\<tau> \<pi>') VV\<alpha>' VV\<beta>'"])
       (use wfstate vo mono vd vc in simp)
next
  case (wf_Until M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> \<alpha> ooov\<alpha> \<beta> ooov\<beta>)
  obtain o\<alpha> M\<alpha>' where s\<alpha>: "step M_\<alpha> x = (o\<alpha>, M\<alpha>')" by (metis surj_pair)
  obtain o\<beta> M\<beta>' where s\<beta>: "step M_\<beta> x = (o\<beta>, M\<beta>')" by (metis surj_pair)
  define insq :: "(2, event_data) rinput list" where "insq = rii x @ map (roi 2) o\<beta> @ map (roi 1) o\<alpha>"
  obtain outI opI where sI: "steps (until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) insq = (outI, opI)"
    by (metis surj_pair)
  have sIr: "steps (relayout_op outp (until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)) insq
           = (map (rout_map outp) outI, relayout_op outp opI)"
    by (rule relayout_op_steps[OF sI])
  have s\<alpha>': "step ((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>) 1) x = (o\<alpha>, M\<alpha>')" using s\<alpha> by simp
  have s\<beta>': "step ((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>) 2) x = (o\<beta>, M\<beta>')" using s\<beta> by simp
  have fnup: "((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>)(1 := M\<alpha>', 2 := M\<beta>')) = (\<lambda>k. if k = 1 then M\<alpha>' else M\<beta>')"
    by (rule ext) (auto simp: fun_upd_def dest: not1_2_eq_2)
  have compstep: "step M x = (map (rout_map outp) outI,
      comp_op_r (\<lambda>k::2. if k = 1 then M\<alpha>' else M\<beta>') (relayout_op outp opI))"
    using comp_op_r_step_2[OF s\<alpha>' s\<beta>' sIr[unfolded insq_def]] wf_Until(1) fnup by simp
  have outeq: "out = map (rout_map outp) outI"
    and M'eq: "M' = comp_op_r (\<lambda>k::2. if k = 1 then M\<alpha>' else M\<beta>') (relayout_op outp opI)"
    using wf_Until(13) compstep by auto
  from wf_Until(3)[OF wf_Until(12) s\<alpha>] obtain SS\<alpha>' VV\<alpha>' where
    wf\<alpha>': "wf_rstate \<pi>' M\<alpha>' \<alpha> SS\<alpha>' VV\<alpha>'" and
    vo\<alpha>: "rvalid_outputs dn\<alpha> (card (FV_tra \<alpha>)) o\<alpha>" and
    mon\<alpha>: "ooov\<alpha> \<subseteq> VV\<alpha>'" and
    vd\<alpha>: "{(v, k). routput.Val k v \<in> set o\<alpha>} = VV\<alpha>' - ooov\<alpha>" and
    vc\<alpha>: "rvalid_claims (claims_of o\<alpha>) dn\<alpha> SS\<alpha>'" by blast
  from wf_Until(5)[OF wf_Until(12) s\<beta>] obtain SS\<beta>' VV\<beta>' where
    wf\<beta>': "wf_rstate \<pi>' M\<beta>' \<beta> SS\<beta>' VV\<beta>'" and
    vo\<beta>: "rvalid_outputs dn\<beta> (card (FV_tra \<beta>)) o\<beta>" and
    mon\<beta>: "ooov\<beta> \<subseteq> VV\<beta>'" and
    vd\<beta>: "{(v, k). routput.Val k v \<in> set o\<beta>} = VV\<beta>' - ooov\<beta>" and
    vc\<beta>: "rvalid_claims (claims_of o\<beta>) dn\<beta> SS\<beta>'" by blast
  have vo\<beta>': "rvalid_outputs dn\<beta> n o\<beta>" using vo\<beta> wf_Until(8) by simp
  have SS\<alpha>eq: "dn\<alpha> \<union> claims_of o\<alpha> = SS\<alpha>'" using vc\<alpha> unfolding rvalid_claims_def by auto
  have SS\<beta>eq: "dn\<beta> \<union> claims_of o\<beta> = SS\<beta>'" using vc\<beta> unfolding rvalid_claims_def by auto
  have VV\<alpha>eq: "ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>} = VV\<alpha>'" using vd\<alpha> mon\<alpha> by auto
  have VV\<beta>eq: "ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>} = VV\<beta>'" using vd\<beta> mon\<beta> by auto
  have wfobs: "wf_obs_seq obs" using wf_Until(6) unfolding wf_untili_r_def by blast
  have fveq: "FV_tra (Until \<alpha> I \<beta>) = FV_tra \<beta>" using wf_Until(11) by auto
  have cardS: "card (FV_tra (Until \<alpha> I \<beta>)) = n" using wf_Until(8) fveq by simp
  have len\<beta>: "length (fv_tra \<beta>) = n"
    using wf_Until(8) by (metis distinct_card distinct_fv_tra)
  have lenS: "length (fv_tra (Until \<alpha> I \<beta>)) = n"
    using cardS by (metis distinct_card distinct_fv_tra)
  have lenf: "length (outp u) = n" if "length u = n" for u
    unfolding wf_Until(10) using lenS by simp
  have injn: "u = w" if lu: "length u = n" and lw: "length w = n" and e: "outp u = outp w" for u w
  proof (rule perm_tuple_inj_on[of "fv_tra \<beta>" "fv_tra (Until \<alpha> I \<beta>)"])
    show "distinct (fv_tra \<beta>)" by (rule distinct_fv_tra)
    show "set (fv_tra (Until \<alpha> I \<beta>)) = set (fv_tra \<beta>)" using fveq by simp
    show "length u = length (fv_tra \<beta>)" using lu len\<beta> by simp
    show "length w = length (fv_tra \<beta>)" using lw len\<beta> by simp
    show "perm_tuple (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>)) u
        = perm_tuple (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>)) w"
      using e unfolding wf_Until(10) .
  qed
  have inj_ap: "inj_on (apfst outp) {p. length (fst p) = n}"
  proof (rule inj_onI)
    fix p q assume p: "p \<in> {p. length (fst p) = n}" and q: "q \<in> {p. length (fst p) = n}"
      and e: "apfst outp p = apfst outp q"
    obtain a i where pp: "p = (a, i)" by fastforce
    obtain b j where qq: "q = (b, j)" by fastforce
    have "outp a = outp b" "i = j" using e unfolding pp qq by auto
    then show "p = q" using injn p q unfolding pp qq by auto
  qed
  have ar\<beta>n: "\<forall>(u, k) \<in> ooov\<beta>. length u = n"
    using wf_rstate_VV_arity[OF wf_Until(4)] wf_Until(8) by auto
  have ar\<beta>'n: "\<forall>(u, k) \<in> VV\<beta>'. length u = n"
    using wf_rstate_VV_arity[OF wf\<beta>'] wf_Until(8) by auto
  have Ear: "until_emitted proj I tm X Y \<subseteq> {p. length (fst p) = n}"
    if "\<forall>(u, k) \<in> Y. length u = n" for tm X Y
    using until_emitted_arity[OF that] by fastforce
  have Sar: "until_settled proj I tm n X Y \<subseteq> {p. length (fst p) = n}" for tm X Y
    using until_settled_arity by fastforce
  have imdiff: "apfst outp ` (A - B) = apfst outp ` A - apfst outp ` B"
    if As: "A \<subseteq> {p. length (fst p) = n}" and Bs: "B \<subseteq> {p. length (fst p) = n}" for A B
  proof (intro equalityI subsetI)
    fix q assume "q \<in> apfst outp ` (A - B)"
    then obtain p where pA: "p \<in> A" and pB: "p \<notin> B" and q: "q = apfst outp p" by auto
    have "q \<notin> apfst outp ` B"
    proof
      assume "q \<in> apfst outp ` B"
      then obtain p' where p'B: "p' \<in> B" and q': "q = apfst outp p'" by auto
      have "p = p'"
        by (rule inj_onD[OF inj_ap]) (use q q' As Bs pA p'B in auto)
      then show False using pB p'B by simp
    qed
    then show "q \<in> apfst outp ` A - apfst outp ` B" using pA q by auto
  next
    fix q assume "q \<in> apfst outp ` A - apfst outp ` B"
    then obtain p where pA: "p \<in> A" and q: "q = apfst outp p" and nB: "q \<notin> apfst outp ` B" by auto
    have "p \<notin> B" using nB q by auto
    then show "q \<in> apfst outp ` (A - B)" using pA q by auto
  qed
  define obs2 where "obs2 = (case x of rpin.TS i t \<Rightarrow> insert_into_obsseq i t obs | _ \<Rightarrow> obs)"
  from until_op_r_steps_full[OF wf_Until(6) wf_Until(7) wf_Until(12) vo\<beta>' vo\<alpha>
      sI[unfolded insq_def] obs2_def] obtain v\<alpha>2 v\<beta>2 where
    opIeq: "opI = until_op_r proj I n obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>2 v\<beta>2" and
    Cwf: "wf_untili_r I obs2 (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
            (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>}) n v\<alpha>2 v\<beta>2" and
    refl': "robs_reflects \<pi>' obs2" and
    Cvo: "rvalid_outputs (until_settled_o proj I obs n dn\<alpha> dn\<beta>) n outI" and
    Cvd: "{(v, k). routput.Val k v \<in> set outI}
        = until_emitted_o proj I obs2 (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
            (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>})
          - until_emitted_o proj I obs ooov\<alpha> ooov\<beta>" and
    Ccl: "claims_of outI = until_settled_o proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
        - until_settled_o proj I obs n dn\<alpha> dn\<beta>" by blast
  have So: "until_settled_o proj I obs n X Y = until_settled proj I (r\<tau> \<pi>) n X Y"
    for X Y :: "(event_data list \<times> nat) set" by (rule until_settled_o_rt[OF wf_Until(7)])
  have Eo: "until_emitted_o proj I obs X Y = until_emitted proj I (r\<tau> \<pi>) X Y"
    for X Y :: "(event_data list \<times> nat) set" by (rule until_emitted_o_rt[OF wf_Until(7)])
  have So': "until_settled_o proj I obs2 n X Y = until_settled proj I (r\<tau> \<pi>') n X Y"
    for X Y :: "(event_data list \<times> nat) set" by (rule until_settled_o_rt[OF refl'])
  have Eo': "until_emitted_o proj I obs2 X Y = until_emitted proj I (r\<tau> \<pi>') X Y"
    for X Y :: "(event_data list \<times> nat) set" by (rule until_emitted_o_rt[OF refl'])
  have qmono: "tp_qualifies I obs2 j k" if q: "tp_qualifies I obs j k" for j k
  proof (cases x)
    case (Val p i v)
    have "obs2 = obs" unfolding obs2_def Val by simp
    then show ?thesis using q by simp
  next
    case (Adv A)
    have "obs2 = obs" unfolding obs2_def Adv by simp
    then show ?thesis using q by simp
  next
    case (TS i t)
    have extTS: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'" using wf_Until(12) TS by simp
    have o2: "obs2 = insert_into_obsseq i t obs" unfolding obs2_def TS by simp
    show ?thesis unfolding o2
      using tp_qualifies_TS_mono[OF wf_Until(7) wfobs extTS] q by blast
  qed
  have taumono: "r\<tau> \<pi> \<subseteq>\<^sub>m r\<tau> \<pi>'"
  proof (cases x)
    case (Val p i v)
    have e: "extend_rt (rpin.Val p i v) \<pi> = Some \<pi>'" using wf_Until(12) Val by simp
    show ?thesis by (simp add: extend_rt_Val_facts(2)[OF e] map_le_refl)
  next
    case (Adv A)
    have e: "extend_rt (rpin.Adv A) \<pi> = Some \<pi>'" using wf_Until(12) Adv by simp
    show ?thesis by (simp add: extend_rt_Adv_facts(2)[OF e] map_le_refl)
  next
    case (TS i t)
    have extTS: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'" using wf_Until(12) TS by simp
    show ?thesis by (rule extend_rt_TS_r\<tau>_le[OF extTS])
  qed
  have wfstate: "wf_rstate \<pi>' M' (Until \<alpha> I \<beta>)
      (apfst outp ` until_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>')
      (apfst outp ` until_emitted proj I (r\<tau> \<pi>') VV\<alpha>' VV\<beta>')"
  proof (rule wf_rstate.wf_Until)
    show "M' = comp_op_r (\<lambda>k. if k = 1 then M\<alpha>' else M\<beta>')
            (relayout_op outp (until_op_r proj I n obs2 SS\<alpha>' SS\<beta>' v\<alpha>2 v\<beta>2))"
      using M'eq opIeq SS\<alpha>eq SS\<beta>eq by simp
    show "wf_rstate \<pi>' M\<alpha>' \<alpha> SS\<alpha>' VV\<alpha>'" by (rule wf\<alpha>')
    show "wf_rstate \<pi>' M\<beta>' \<beta> SS\<beta>' VV\<beta>'" by (rule wf\<beta>')
    show "wf_untili_r I obs2 VV\<alpha>' VV\<beta>' n v\<alpha>2 v\<beta>2" using Cwf VV\<alpha>eq VV\<beta>eq by simp
    show "robs_reflects \<pi>' obs2" by (rule refl')
    show "n = card (FV_tra \<beta>)" by (rule wf_Until(8))
    show "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" by (rule wf_Until(9))
    show "outp = perm_tuple (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>))" by (rule wf_Until(10))
    show "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" by (rule wf_Until(11))
  qed
  have Aar: "\<forall>A. routput.Adv A \<in> set outI \<longrightarrow> (\<forall>(u, k) \<in> A. length u = n)"
  proof (intro allI impI)
    fix A assume "routput.Adv A \<in> set outI"
    then have "A \<subseteq> claims_of outI" by (rule Adv_sub_claims_of)
    then have "A \<subseteq> until_settled_o proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)"
      unfolding Ccl by auto
    then show "\<forall>(u, k) \<in> A. length u = n" by (auto simp: until_settled_o_def)
  qed
  have Dar: "\<forall>(u, k) \<in> until_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>. length u = n"
    using until_settled_arity by fastforce
  have vo: "rvalid_outputs (apfst outp ` until_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>)
      (card (FV_tra (Until \<alpha> I \<beta>))) out"
    unfolding outeq cardS
    by (rule rvalid_outputs_rout_map[OF injn lenf Cvo[unfolded So] Dar Aar])
  have monocore: "until_emitted proj I (r\<tau> \<pi>) ooov\<alpha> ooov\<beta>
                \<subseteq> until_emitted proj I (r\<tau> \<pi>') VV\<alpha>' VV\<beta>'"
  proof -
    have "until_emitted_o proj I obs ooov\<alpha> ooov\<beta> \<subseteq> until_emitted_o proj I obs2 ooov\<alpha> ooov\<beta>"
      by (rule until_emitted_o_obs_mono) (rule qmono)
    also have "\<dots> \<subseteq> until_emitted_o proj I obs2 VV\<alpha>' VV\<beta>'"
      by (intro until_emitted_o_mono) (use mon\<alpha> mon\<beta> in auto)
    finally show ?thesis unfolding Eo Eo' .
  qed
  have mono: "apfst outp ` until_emitted proj I (r\<tau> \<pi>) ooov\<alpha> ooov\<beta>
            \<subseteq> apfst outp ` until_emitted proj I (r\<tau> \<pi>') VV\<alpha>' VV\<beta>'"
    by (rule image_mono[OF monocore])
  have vdcore: "{(v, k). routput.Val k v \<in> set outI}
          = until_emitted proj I (r\<tau> \<pi>') VV\<alpha>' VV\<beta>' - until_emitted proj I (r\<tau> \<pi>) ooov\<alpha> ooov\<beta>"
    using Cvd unfolding Eo Eo' VV\<alpha>eq VV\<beta>eq by simp
  have vd: "{(w, k). routput.Val k w \<in> set out}
          = apfst outp ` until_emitted proj I (r\<tau> \<pi>') VV\<alpha>' VV\<beta>'
            - apfst outp ` until_emitted proj I (r\<tau> \<pi>) ooov\<alpha> ooov\<beta>"
  proof -
    have "{(w, k). routput.Val k w \<in> set out}
        = apfst outp ` {(v, k). routput.Val k v \<in> set outI}"
      unfolding outeq by (rule val_set_rout_map)
    also have "\<dots> = apfst outp ` (until_emitted proj I (r\<tau> \<pi>') VV\<alpha>' VV\<beta>'
                    - until_emitted proj I (r\<tau> \<pi>) ooov\<alpha> ooov\<beta>)"
      unfolding vdcore by (rule refl)
    also have "\<dots> = apfst outp ` until_emitted proj I (r\<tau> \<pi>') VV\<alpha>' VV\<beta>'
                  - apfst outp ` until_emitted proj I (r\<tau> \<pi>) ooov\<alpha> ooov\<beta>"
      by (rule imdiff[OF Ear[OF ar\<beta>'n] Ear[OF ar\<beta>n]])
    finally show ?thesis .
  qed
  have vc: "rvalid_claims (claims_of out)
      (apfst outp ` until_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>)
      (apfst outp ` until_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>')"
  proof -
    have clcore: "claims_of outI = until_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'
                                 - until_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>"
      using Ccl unfolding So So' SS\<alpha>eq SS\<beta>eq by simp
    have cl: "claims_of out = apfst outp ` until_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'
                            - apfst outp ` until_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>"
    proof -
      have "claims_of out = apfst outp ` claims_of outI"
        unfolding outeq by (rule claims_of_rout_map)
      also have "\<dots> = apfst outp ` (until_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'
                      - until_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>)"
        unfolding clcore by (rule refl)
      also have "\<dots> = apfst outp ` until_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'
                    - apfst outp ` until_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>"
        by (rule imdiff[OF Sar Sar])
      finally show ?thesis .
    qed
    have s1: "until_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> \<subseteq> until_settled proj I (r\<tau> \<pi>') n dn\<alpha> dn\<beta>"
      by (rule until_settled_rextends[OF extend_rt_rextends[OF wf_Until(12)]])
    have s2: "until_settled proj I (r\<tau> \<pi>') n dn\<alpha> dn\<beta> \<subseteq> until_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'"
      using SS\<alpha>eq SS\<beta>eq by (intro until_settled_mono_dn) auto
    have sub: "apfst outp ` until_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>
             \<subseteq> apfst outp ` until_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'"
      by (rule image_mono) (use s1 s2 in auto)
    show ?thesis unfolding rvalid_claims_def cl using sub by auto
  qed
  show ?case
    by (rule exI[of _ "apfst outp ` until_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'"],
        rule exI[of _ "apfst outp ` until_emitted proj I (r\<tau> \<pi>') VV\<alpha>' VV\<beta>'"])
       (use wfstate vo mono vd vc in simp)
next
  case (wf_NegSinceAtom M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> r ts ooov\<alpha> \<beta> ooov\<beta>)
  obtain o\<alpha> M\<alpha>' where s\<alpha>: "step M_\<alpha> x = (o\<alpha>, M\<alpha>')" by (metis surj_pair)
  obtain o\<beta> M\<beta>' where s\<beta>: "step M_\<beta> x = (o\<beta>, M\<beta>')" by (metis surj_pair)
  define insq :: "(2, event_data) rinput list" where "insq = rii x @ map (roi 2) o\<beta> @ map (roi 1) o\<alpha>"
  obtain outI opI where sI: "steps (negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) insq = (outI, opI)"
    by (metis surj_pair)
  have sIr: "steps (relayout_op outp (negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)) insq
           = (map (rout_map outp) outI, relayout_op outp opI)"
    by (rule relayout_op_steps[OF sI])
  have s\<alpha>': "step ((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>) 1) x = (o\<alpha>, M\<alpha>')" using s\<alpha> by simp
  have s\<beta>': "step ((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>) 2) x = (o\<beta>, M\<beta>')" using s\<beta> by simp
  have fnup: "((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>)(1 := M\<alpha>', 2 := M\<beta>')) = (\<lambda>k. if k = 1 then M\<alpha>' else M\<beta>')"
    by (rule ext) (auto simp: fun_upd_def dest: not1_2_eq_2)
  have compstep: "step M x = (map (rout_map outp) outI,
      comp_op_r (\<lambda>k::2. if k = 1 then M\<alpha>' else M\<beta>') (relayout_op outp opI))"
    using comp_op_r_step_2[OF s\<alpha>' s\<beta>' sIr[unfolded insq_def]] wf_NegSinceAtom(1) fnup by simp
  have outeq: "out = map (rout_map outp) outI"
    and M'eq: "M' = comp_op_r (\<lambda>k::2. if k = 1 then M\<alpha>' else M\<beta>') (relayout_op outp opI)"
    using wf_NegSinceAtom(13) compstep by auto
  from wf_NegSinceAtom(3)[OF wf_NegSinceAtom(12) s\<alpha>] obtain SS\<alpha>' VV\<alpha>' where
    wf\<alpha>': "wf_rstate \<pi>' M\<alpha>' (Pred r ts) SS\<alpha>' VV\<alpha>'" and
    vo\<alpha>: "rvalid_outputs dn\<alpha> (card (FV_tra (Pred r ts))) o\<alpha>" and
    mon\<alpha>: "ooov\<alpha> \<subseteq> VV\<alpha>'" and
    vd\<alpha>: "{(v, k). routput.Val k v \<in> set o\<alpha>} = VV\<alpha>' - ooov\<alpha>" and
    vc\<alpha>: "rvalid_claims (claims_of o\<alpha>) dn\<alpha> SS\<alpha>'" by blast
  from wf_NegSinceAtom(5)[OF wf_NegSinceAtom(12) s\<beta>] obtain SS\<beta>' VV\<beta>' where
    wf\<beta>': "wf_rstate \<pi>' M\<beta>' \<beta> SS\<beta>' VV\<beta>'" and
    vo\<beta>: "rvalid_outputs dn\<beta> (card (FV_tra \<beta>)) o\<beta>" and
    mon\<beta>: "ooov\<beta> \<subseteq> VV\<beta>'" and
    vd\<beta>: "{(v, k). routput.Val k v \<in> set o\<beta>} = VV\<beta>' - ooov\<beta>" and
    vc\<beta>: "rvalid_claims (claims_of o\<beta>) dn\<beta> SS\<beta>'" by blast
  have vo\<beta>': "rvalid_outputs dn\<beta> n o\<beta>" using vo\<beta> wf_NegSinceAtom(8) by simp
  have SS\<alpha>eq: "dn\<alpha> \<union> claims_of o\<alpha> = SS\<alpha>'" using vc\<alpha> unfolding rvalid_claims_def by auto
  have SS\<beta>eq: "dn\<beta> \<union> claims_of o\<beta> = SS\<beta>'" using vc\<beta> unfolding rvalid_claims_def by auto
  have VV\<alpha>eq: "ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>} = VV\<alpha>'" using vd\<alpha> mon\<alpha> by auto
  have VV\<beta>eq: "ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>} = VV\<beta>'" using vd\<beta> mon\<beta> by auto
  have wfobs: "wf_obs_seq obs" using wf_NegSinceAtom(6) unfolding wf_negi_r_def by blast
  have fveq: "FV_tra (NegSince (Pred r ts) I \<beta>) = FV_tra \<beta>" using wf_NegSinceAtom(11) by auto
  have cardS: "card (FV_tra (NegSince (Pred r ts) I \<beta>)) = n" using wf_NegSinceAtom(8) fveq by simp
  have len\<beta>: "length (fv_tra \<beta>) = n"
    using wf_NegSinceAtom(8) by (metis distinct_card distinct_fv_tra)
  have lenS: "length (fv_tra (NegSince (Pred r ts) I \<beta>)) = n"
    using cardS by (metis distinct_card distinct_fv_tra)
  have lenf: "length (outp u) = n" if "length u = n" for u
    unfolding wf_NegSinceAtom(10) using lenS by simp
  have injn: "u = w" if lu: "length u = n" and lw: "length w = n" and e: "outp u = outp w" for u w
  proof (rule perm_tuple_inj_on[of "fv_tra \<beta>" "fv_tra (NegSince (Pred r ts) I \<beta>)"])
    show "distinct (fv_tra \<beta>)" by (rule distinct_fv_tra)
    show "set (fv_tra (NegSince (Pred r ts) I \<beta>)) = set (fv_tra \<beta>)" using fveq by simp
    show "length u = length (fv_tra \<beta>)" using lu len\<beta> by simp
    show "length w = length (fv_tra \<beta>)" using lw len\<beta> by simp
    show "perm_tuple (fv_tra \<beta>) (fv_tra (NegSince (Pred r ts) I \<beta>)) u
        = perm_tuple (fv_tra \<beta>) (fv_tra (NegSince (Pred r ts) I \<beta>)) w"
      using e unfolding wf_NegSinceAtom(10) .
  qed
  have inj_ap: "inj_on (apfst outp) {p. length (fst p) = n}"
  proof (rule inj_onI)
    fix p q assume p: "p \<in> {p. length (fst p) = n}" and q: "q \<in> {p. length (fst p) = n}"
      and e: "apfst outp p = apfst outp q"
    obtain a i where pp: "p = (a, i)" by fastforce
    obtain b j where qq: "q = (b, j)" by fastforce
    have "outp a = outp b" "i = j" using e unfolding pp qq by auto
    then show "p = q" using injn p q unfolding pp qq by auto
  qed
  have ar\<beta>n: "\<forall>(u, k) \<in> ooov\<beta>. length u = n"
    using wf_rstate_VV_arity[OF wf_NegSinceAtom(4)] wf_NegSinceAtom(8) by auto
  have ar\<beta>'n: "\<forall>(u, k) \<in> VV\<beta>'. length u = n"
    using wf_rstate_VV_arity[OF wf\<beta>'] wf_NegSinceAtom(8) by auto
  have Ear: "negsince_emitted proj I tm dn X Y \<subseteq> {p. length (fst p) = n}"
    if "\<forall>(u, k) \<in> Y. length u = n" for tm dn X Y
    using negsince_emitted_arity[OF that] by fastforce
  have Sar: "nssn proj I tm n X Y Z \<subseteq> {p. length (fst p) = n}" for tm X Y Z
    using nssn_arity by fastforce
  have imdiff: "apfst outp ` (A - B) = apfst outp ` A - apfst outp ` B"
    if As: "A \<subseteq> {p. length (fst p) = n}" and Bs: "B \<subseteq> {p. length (fst p) = n}" for A B
  proof (intro equalityI subsetI)
    fix q assume "q \<in> apfst outp ` (A - B)"
    then obtain p where pA: "p \<in> A" and pB: "p \<notin> B" and q: "q = apfst outp p" by auto
    have "q \<notin> apfst outp ` B"
    proof
      assume "q \<in> apfst outp ` B"
      then obtain p' where p'B: "p' \<in> B" and q': "q = apfst outp p'" by auto
      have "p = p'" by (rule inj_onD[OF inj_ap]) (use q q' As Bs pA p'B in auto)
      then show False using pB p'B by simp
    qed
    then show "q \<in> apfst outp ` A - apfst outp ` B" using pA q by auto
  next
    fix q assume "q \<in> apfst outp ` A - apfst outp ` B"
    then obtain p where pA: "p \<in> A" and q: "q = apfst outp p" and nB: "q \<notin> apfst outp ` B" by auto
    have "p \<notin> B" using nB q by auto
    then show "q \<in> apfst outp ` (A - B)" using pA q by auto
  qed
  have pb\<alpha>: "pbnd dn\<alpha>" by (rule wf_rstate_SS_pbnd[OF wf_NegSinceAtom(2)])
  have adv\<alpha>: "\<forall>A. routput.Adv A \<in> set o\<alpha> \<longrightarrow> pbnd A"
  proof (intro allI impI)
    fix A assume "routput.Adv A \<in> set o\<alpha>"
    then have "A \<subseteq> claims_of o\<alpha>" by (rule Adv_sub_claims_of)
    also have "\<dots> \<subseteq> SS\<alpha>'" using vc\<alpha> unfolding rvalid_claims_def by auto
    finally show "pbnd A" using pbnd_subset wf_rstate_SS_pbnd[OF wf\<alpha>'] by blast
  qed
  have fresh\<alpha>: "\<And>w k. routput.Val k w \<in> set o\<alpha> \<Longrightarrow> (w, k) \<notin> dn\<alpha>"
    using rvalid_outputs_val_fresh[OF vo\<alpha>] by blast
  define obs2 where "obs2 = (case x of rpin.TS i t \<Rightarrow> insert_into_obsseq i t obs | _ \<Rightarrow> obs)"
  from negsince_atom_op_r_steps_full[OF wf_NegSinceAtom(6) wf_NegSinceAtom(7) wf_NegSinceAtom(12) vo\<beta>' vo\<alpha>
      pb\<alpha> adv\<alpha> sI[unfolded insq_def] obs2_def] obtain v\<alpha>2 v\<beta>2 where
    opIeq: "opI = negsince_atom_op_r proj I n obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>2 v\<beta>2" and
    Cwf: "wf_negi_r I obs2 (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
            (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>}) n v\<alpha>2 v\<beta>2" and
    refl': "robs_reflects \<pi>' obs2" and
    Cvo: "rvalid_outputs (nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n outI" and
    Cvd: "{(v, k). routput.Val k v \<in> set outI}
        = negsince_emitted_o proj I obs2 (dn\<alpha> \<union> claims_of o\<alpha>)
            (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
            (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>})
          - negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>" and
    Ccl: "claims_of outI = nssn_o proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
        (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
        - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>" and
    Cpb: "pbnd (dn\<alpha> \<union> claims_of o\<alpha>)" by blast
  have So: "nssn_o proj I obs n X Y Z = nssn proj I (r\<tau> \<pi>) n X Y Z"
    for X Y Z :: "(event_data list \<times> nat) set" by (rule nssn_o_rt[OF wf_NegSinceAtom(7)])
  have So': "nssn_o proj I obs2 n X Y Z = nssn proj I (r\<tau> \<pi>') n X Y Z"
    for X Y Z :: "(event_data list \<times> nat) set" by (rule nssn_o_rt[OF refl'])
  have Eo: "negsince_emitted_o proj I obs dn X Y = negsince_emitted proj I (r\<tau> \<pi>) dn X Y"
    for dn X Y :: "(event_data list \<times> nat) set" by (rule negsince_emitted_o_rt[OF wf_NegSinceAtom(7)])
  have Eo': "negsince_emitted_o proj I obs2 dn X Y = negsince_emitted proj I (r\<tau> \<pi>') dn X Y"
    for dn X Y :: "(event_data list \<times> nat) set" by (rule negsince_emitted_o_rt[OF refl'])
  have qmono: "tp_qualifies I obs2 j k" if q: "tp_qualifies I obs j k" for j k
  proof (cases x)
    case (Val p i v)
    have "obs2 = obs" unfolding obs2_def Val by simp
    then show ?thesis using q by simp
  next
    case (Adv A)
    have "obs2 = obs" unfolding obs2_def Adv by simp
    then show ?thesis using q by simp
  next
    case (TS i t)
    have extTS: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'" using wf_NegSinceAtom(12) TS by simp
    have o2: "obs2 = insert_into_obsseq i t obs" unfolding obs2_def TS by simp
    show ?thesis unfolding o2 using tp_qualifies_TS_mono[OF wf_NegSinceAtom(7) wfobs extTS] q by blast
  qed
  have taumono: "r\<tau> \<pi> \<subseteq>\<^sub>m r\<tau> \<pi>'"
  proof (cases x)
    case (Val p i v)
    have e: "extend_rt (rpin.Val p i v) \<pi> = Some \<pi>'" using wf_NegSinceAtom(12) Val by simp
    show ?thesis by (simp add: extend_rt_Val_facts(2)[OF e] map_le_refl)
  next
    case (Adv A)
    have e: "extend_rt (rpin.Adv A) \<pi> = Some \<pi>'" using wf_NegSinceAtom(12) Adv by simp
    show ?thesis by (simp add: extend_rt_Adv_facts(2)[OF e] map_le_refl)
  next
    case (TS i t)
    have extTS: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'" using wf_NegSinceAtom(12) TS by simp
    show ?thesis by (rule extend_rt_TS_r\<tau>_le[OF extTS])
  qed
  have wfstate: "wf_rstate \<pi>' M' (NegSince (Pred r ts) I \<beta>)
      (apfst outp ` nssn proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>' VV\<alpha>')
      (apfst outp ` negsince_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>')"
  proof (rule wf_rstate.wf_NegSinceAtom)
    show "M' = comp_op_r (\<lambda>k. if k = 1 then M\<alpha>' else M\<beta>')
            (relayout_op outp (negsince_atom_op_r proj I n obs2 SS\<alpha>' SS\<beta>' v\<alpha>2 v\<beta>2))"
      using M'eq opIeq SS\<alpha>eq SS\<beta>eq by simp
    show "wf_rstate \<pi>' M\<alpha>' (Pred r ts) SS\<alpha>' VV\<alpha>'" by (rule wf\<alpha>')
    show "wf_rstate \<pi>' M\<beta>' \<beta> SS\<beta>' VV\<beta>'" by (rule wf\<beta>')
    show "wf_negi_r I obs2 VV\<alpha>' VV\<beta>' n v\<alpha>2 v\<beta>2" using Cwf VV\<alpha>eq VV\<beta>eq by simp
    show "robs_reflects \<pi>' obs2" by (rule refl')
    show "n = card (FV_tra \<beta>)" by (rule wf_NegSinceAtom(8))
    show "proj = perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts))" by (rule wf_NegSinceAtom(9))
    show "outp = perm_tuple (fv_tra \<beta>) (fv_tra (NegSince (Pred r ts) I \<beta>))" by (rule wf_NegSinceAtom(10))
    show "FV_tra (Pred r ts) \<subseteq> FV_tra \<beta>" by (rule wf_NegSinceAtom(11))
  qed
  have Aar: "\<forall>A. routput.Adv A \<in> set outI \<longrightarrow> (\<forall>(u, k) \<in> A. length u = n)"
  proof (intro allI impI)
    fix A assume "routput.Adv A \<in> set outI"
    then have "A \<subseteq> claims_of outI" by (rule Adv_sub_claims_of)
    then have "A \<subseteq> nssn_o proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
        (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})"
      unfolding Ccl by auto
    then show "\<forall>(u, k) \<in> A. length u = n" by (auto simp: nssn_o_def since_settled_o_def nkill_past_o_def)
  qed
  have Dar: "\<forall>(u, k) \<in> nssn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> ooov\<alpha>. length u = n"
    using nssn_arity by fastforce
  have vo: "rvalid_outputs (apfst outp ` nssn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> ooov\<alpha>)
      (card (FV_tra (NegSince (Pred r ts) I \<beta>))) out"
    unfolding outeq cardS
    by (rule rvalid_outputs_rout_map[OF injn lenf Cvo[unfolded So] Dar Aar])
  have embed: "negsince_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>
             \<subseteq> negsince_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'"
  proof -
    have "negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>
        \<subseteq> negsince_emitted_o proj I obs2 (dn\<alpha> \<union> claims_of o\<alpha>) VV\<alpha>' VV\<beta>'"
    proof (rule negsince_emitted_o_embed[OF qmono])
      show "dn\<alpha> \<subseteq> dn\<alpha> \<union> claims_of o\<alpha>" by blast
      show "ooov\<beta> \<subseteq> VV\<beta>'" using mon\<beta> .
      fix p assume pV: "p \<in> VV\<alpha>'" and pn: "p \<notin> ooov\<alpha>"
      have "p \<in> {(v, k). routput.Val k v \<in> set o\<alpha>}" using pV pn VV\<alpha>eq by blast
      then show "p \<notin> dn\<alpha>" using fresh\<alpha> by auto
    qed
    then show ?thesis unfolding Eo Eo' SS\<alpha>eq[symmetric] .
  qed
  have mono: "apfst outp ` negsince_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>
            \<subseteq> apfst outp ` negsince_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'"
    by (rule image_mono[OF embed])
  have vdcore: "{(v, k). routput.Val k v \<in> set outI}
          = negsince_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'
            - negsince_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>"
    using Cvd unfolding Eo Eo' SS\<alpha>eq VV\<alpha>eq VV\<beta>eq by simp
  have vd: "{(w, k). routput.Val k w \<in> set out}
          = apfst outp ` negsince_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'
            - apfst outp ` negsince_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>"
  proof -
    have "{(w, k). routput.Val k w \<in> set out}
        = apfst outp ` {(v, k). routput.Val k v \<in> set outI}"
      unfolding outeq by (rule val_set_rout_map)
    also have "\<dots> = apfst outp ` (negsince_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'
                    - negsince_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>)"
      unfolding vdcore by (rule refl)
    also have "\<dots> = apfst outp ` negsince_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'
                  - apfst outp ` negsince_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>"
      by (rule imdiff[OF Ear[OF ar\<beta>'n] Ear[OF ar\<beta>n]])
    finally show ?thesis .
  qed
  have vc: "rvalid_claims (claims_of out)
      (apfst outp ` nssn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> ooov\<alpha>)
      (apfst outp ` nssn proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>' VV\<alpha>')"
  proof -
    have clcore: "claims_of outI = nssn proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>' VV\<alpha>'
                                 - nssn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> ooov\<alpha>"
      using Ccl unfolding So So' SS\<alpha>eq SS\<beta>eq VV\<alpha>eq by simp
    have cl: "claims_of out = apfst outp ` nssn proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>' VV\<alpha>'
                            - apfst outp ` nssn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> ooov\<alpha>"
    proof -
      have "claims_of out = apfst outp ` claims_of outI"
        unfolding outeq by (rule claims_of_rout_map)
      also have "\<dots> = apfst outp ` (nssn proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>' VV\<alpha>'
                      - nssn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> ooov\<alpha>)"
        unfolding clcore by (rule refl)
      also have "\<dots> = apfst outp ` nssn proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>' VV\<alpha>'
                    - apfst outp ` nssn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> ooov\<alpha>"
        by (rule imdiff[OF Sar Sar])
      finally show ?thesis .
    qed
    have s1: "nssn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> ooov\<alpha> \<subseteq> nssn proj I (r\<tau> \<pi>') n dn\<alpha> dn\<beta> ooov\<alpha>"
      by (rule nssn_rextends[OF extend_rt_rextends[OF wf_NegSinceAtom(12)]])
    have s2: "nssn proj I (r\<tau> \<pi>') n dn\<alpha> dn\<beta> ooov\<alpha> \<subseteq> nssn proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>' VV\<alpha>'"
      using SS\<alpha>eq SS\<beta>eq VV\<alpha>eq by (intro nssn_mono) auto
    have sub: "apfst outp ` nssn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> ooov\<alpha>
             \<subseteq> apfst outp ` nssn proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>' VV\<alpha>'"
      by (rule image_mono) (use s1 s2 in auto)
    show ?thesis unfolding rvalid_claims_def cl using sub by auto
  qed
  show ?case
    by (rule exI[of _ "apfst outp ` nssn proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>' VV\<alpha>'"],
        rule exI[of _ "apfst outp ` negsince_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'"])
       (use wfstate vo mono vd vc in simp)
next
  case (wf_NegUntilAtom M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> r ts ooov\<alpha> \<beta> ooov\<beta>)
  obtain o\<alpha> M\<alpha>' where s\<alpha>: "step M_\<alpha> x = (o\<alpha>, M\<alpha>')" by (metis surj_pair)
  obtain o\<beta> M\<beta>' where s\<beta>: "step M_\<beta> x = (o\<beta>, M\<beta>')" by (metis surj_pair)
  define insq :: "(2, event_data) rinput list" where "insq = rii x @ map (roi 2) o\<beta> @ map (roi 1) o\<alpha>"
  obtain outI opI where sI: "steps (neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) insq = (outI, opI)"
    by (metis surj_pair)
  have sIr: "steps (relayout_op outp (neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)) insq
           = (map (rout_map outp) outI, relayout_op outp opI)"
    by (rule relayout_op_steps[OF sI])
  have s\<alpha>': "step ((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>) 1) x = (o\<alpha>, M\<alpha>')" using s\<alpha> by simp
  have s\<beta>': "step ((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>) 2) x = (o\<beta>, M\<beta>')" using s\<beta> by simp
  have fnup: "((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>)(1 := M\<alpha>', 2 := M\<beta>')) = (\<lambda>k. if k = 1 then M\<alpha>' else M\<beta>')"
    by (rule ext) (auto simp: fun_upd_def dest: not1_2_eq_2)
  have compstep: "step M x = (map (rout_map outp) outI,
      comp_op_r (\<lambda>k::2. if k = 1 then M\<alpha>' else M\<beta>') (relayout_op outp opI))"
    using comp_op_r_step_2[OF s\<alpha>' s\<beta>' sIr[unfolded insq_def]] wf_NegUntilAtom(1) fnup by simp
  have outeq: "out = map (rout_map outp) outI"
    and M'eq: "M' = comp_op_r (\<lambda>k::2. if k = 1 then M\<alpha>' else M\<beta>') (relayout_op outp opI)"
    using wf_NegUntilAtom(13) compstep by auto
  from wf_NegUntilAtom(3)[OF wf_NegUntilAtom(12) s\<alpha>] obtain SS\<alpha>' VV\<alpha>' where
    wf\<alpha>': "wf_rstate \<pi>' M\<alpha>' (Pred r ts) SS\<alpha>' VV\<alpha>'" and
    vo\<alpha>: "rvalid_outputs dn\<alpha> (card (FV_tra (Pred r ts))) o\<alpha>" and
    mon\<alpha>: "ooov\<alpha> \<subseteq> VV\<alpha>'" and
    vd\<alpha>: "{(v, k). routput.Val k v \<in> set o\<alpha>} = VV\<alpha>' - ooov\<alpha>" and
    vc\<alpha>: "rvalid_claims (claims_of o\<alpha>) dn\<alpha> SS\<alpha>'" by blast
  from wf_NegUntilAtom(5)[OF wf_NegUntilAtom(12) s\<beta>] obtain SS\<beta>' VV\<beta>' where
    wf\<beta>': "wf_rstate \<pi>' M\<beta>' \<beta> SS\<beta>' VV\<beta>'" and
    vo\<beta>: "rvalid_outputs dn\<beta> (card (FV_tra \<beta>)) o\<beta>" and
    mon\<beta>: "ooov\<beta> \<subseteq> VV\<beta>'" and
    vd\<beta>: "{(v, k). routput.Val k v \<in> set o\<beta>} = VV\<beta>' - ooov\<beta>" and
    vc\<beta>: "rvalid_claims (claims_of o\<beta>) dn\<beta> SS\<beta>'" by blast
  have vo\<beta>': "rvalid_outputs dn\<beta> n o\<beta>" using vo\<beta> wf_NegUntilAtom(8) by simp
  have SS\<alpha>eq: "dn\<alpha> \<union> claims_of o\<alpha> = SS\<alpha>'" using vc\<alpha> unfolding rvalid_claims_def by auto
  have SS\<beta>eq: "dn\<beta> \<union> claims_of o\<beta> = SS\<beta>'" using vc\<beta> unfolding rvalid_claims_def by auto
  have VV\<alpha>eq: "ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>} = VV\<alpha>'" using vd\<alpha> mon\<alpha> by auto
  have VV\<beta>eq: "ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>} = VV\<beta>'" using vd\<beta> mon\<beta> by auto
  have wfobs: "wf_obs_seq obs" using wf_NegUntilAtom(6) unfolding wf_negi_r_def by blast
  have fveq: "FV_tra (NegUntil (Pred r ts) I \<beta>) = FV_tra \<beta>" using wf_NegUntilAtom(11) by auto
  have cardS: "card (FV_tra (NegUntil (Pred r ts) I \<beta>)) = n" using wf_NegUntilAtom(8) fveq by simp
  have len\<beta>: "length (fv_tra \<beta>) = n"
    using wf_NegUntilAtom(8) by (metis distinct_card distinct_fv_tra)
  have lenS: "length (fv_tra (NegUntil (Pred r ts) I \<beta>)) = n"
    using cardS by (metis distinct_card distinct_fv_tra)
  have lenf: "length (outp u) = n" if "length u = n" for u
    unfolding wf_NegUntilAtom(10) using lenS by simp
  have injn: "u = w" if lu: "length u = n" and lw: "length w = n" and e: "outp u = outp w" for u w
  proof (rule perm_tuple_inj_on[of "fv_tra \<beta>" "fv_tra (NegUntil (Pred r ts) I \<beta>)"])
    show "distinct (fv_tra \<beta>)" by (rule distinct_fv_tra)
    show "set (fv_tra (NegUntil (Pred r ts) I \<beta>)) = set (fv_tra \<beta>)" using fveq by simp
    show "length u = length (fv_tra \<beta>)" using lu len\<beta> by simp
    show "length w = length (fv_tra \<beta>)" using lw len\<beta> by simp
    show "perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil (Pred r ts) I \<beta>)) u
        = perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil (Pred r ts) I \<beta>)) w"
      using e unfolding wf_NegUntilAtom(10) .
  qed
  have inj_ap: "inj_on (apfst outp) {p. length (fst p) = n}"
  proof (rule inj_onI)
    fix p q assume p: "p \<in> {p. length (fst p) = n}" and q: "q \<in> {p. length (fst p) = n}"
      and e: "apfst outp p = apfst outp q"
    obtain a i where pp: "p = (a, i)" by fastforce
    obtain b j where qq: "q = (b, j)" by fastforce
    have "outp a = outp b" "i = j" using e unfolding pp qq by auto
    then show "p = q" using injn p q unfolding pp qq by auto
  qed
  have ar\<beta>n: "\<forall>(u, k) \<in> ooov\<beta>. length u = n"
    using wf_rstate_VV_arity[OF wf_NegUntilAtom(4)] wf_NegUntilAtom(8) by auto
  have ar\<beta>'n: "\<forall>(u, k) \<in> VV\<beta>'. length u = n"
    using wf_rstate_VV_arity[OF wf\<beta>'] wf_NegUntilAtom(8) by auto
  have Ear: "neguntil_emitted proj I tm dn X Y \<subseteq> {p. length (fst p) = n}"
    if "\<forall>(u, k) \<in> Y. length u = n" for tm dn X Y
    using neguntil_emitted_arity[OF that] by fastforce
  have Sar: "nusn proj I tm n X Y Z \<subseteq> {p. length (fst p) = n}" for tm X Y Z
    using nusn_arity by fastforce
  have imdiff: "apfst outp ` (A - B) = apfst outp ` A - apfst outp ` B"
    if As: "A \<subseteq> {p. length (fst p) = n}" and Bs: "B \<subseteq> {p. length (fst p) = n}" for A B
  proof (intro equalityI subsetI)
    fix q assume "q \<in> apfst outp ` (A - B)"
    then obtain p where pA: "p \<in> A" and pB: "p \<notin> B" and q: "q = apfst outp p" by auto
    have "q \<notin> apfst outp ` B"
    proof
      assume "q \<in> apfst outp ` B"
      then obtain p' where p'B: "p' \<in> B" and q': "q = apfst outp p'" by auto
      have "p = p'" by (rule inj_onD[OF inj_ap]) (use q q' As Bs pA p'B in auto)
      then show False using pB p'B by simp
    qed
    then show "q \<in> apfst outp ` A - apfst outp ` B" using pA q by auto
  next
    fix q assume "q \<in> apfst outp ` A - apfst outp ` B"
    then obtain p where pA: "p \<in> A" and q: "q = apfst outp p" and nB: "q \<notin> apfst outp ` B" by auto
    have "p \<notin> B" using nB q by auto
    then show "q \<in> apfst outp ` (A - B)" using pA q by auto
  qed
  have pb\<alpha>: "pbnd dn\<alpha>" by (rule wf_rstate_SS_pbnd[OF wf_NegUntilAtom(2)])
  have adv\<alpha>: "\<forall>A. routput.Adv A \<in> set o\<alpha> \<longrightarrow> pbnd A"
  proof (intro allI impI)
    fix A assume "routput.Adv A \<in> set o\<alpha>"
    then have "A \<subseteq> claims_of o\<alpha>" by (rule Adv_sub_claims_of)
    also have "\<dots> \<subseteq> SS\<alpha>'" using vc\<alpha> unfolding rvalid_claims_def by auto
    finally show "pbnd A" using pbnd_subset wf_rstate_SS_pbnd[OF wf\<alpha>'] by blast
  qed
  have fresh\<alpha>: "\<And>w k. routput.Val k w \<in> set o\<alpha> \<Longrightarrow> (w, k) \<notin> dn\<alpha>"
    using rvalid_outputs_val_fresh[OF vo\<alpha>] by blast
  define obs2 where "obs2 = (case x of rpin.TS i t \<Rightarrow> insert_into_obsseq i t obs | _ \<Rightarrow> obs)"
  from neguntil_atom_op_r_steps_full[OF wf_NegUntilAtom(6) wf_NegUntilAtom(7) wf_NegUntilAtom(12) vo\<beta>' vo\<alpha>
      pb\<alpha> adv\<alpha> sI[unfolded insq_def] obs2_def] obtain v\<alpha>2 v\<beta>2 where
    opIeq: "opI = neguntil_atom_op_r proj I n obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>2 v\<beta>2" and
    Cwf: "wf_negi_r I obs2 (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
            (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>}) n v\<alpha>2 v\<beta>2" and
    refl': "robs_reflects \<pi>' obs2" and
    Cvo: "rvalid_outputs (nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n outI" and
    Cvd: "{(v, k). routput.Val k v \<in> set outI}
        = neguntil_emitted_o proj I obs2 (dn\<alpha> \<union> claims_of o\<alpha>)
            (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
            (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>})
          - neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>" and
    Ccl: "claims_of outI = nusn_o proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
        (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
        - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>" and
    Cpb: "pbnd (dn\<alpha> \<union> claims_of o\<alpha>)" by blast
  have So: "nusn_o proj I obs n X Y Z = nusn proj I (r\<tau> \<pi>) n X Y Z"
    for X Y Z :: "(event_data list \<times> nat) set" by (rule nusn_o_rt[OF wf_NegUntilAtom(7)])
  have So': "nusn_o proj I obs2 n X Y Z = nusn proj I (r\<tau> \<pi>') n X Y Z"
    for X Y Z :: "(event_data list \<times> nat) set" by (rule nusn_o_rt[OF refl'])
  have Eo: "neguntil_emitted_o proj I obs dn X Y = neguntil_emitted proj I (r\<tau> \<pi>) dn X Y"
    for dn X Y :: "(event_data list \<times> nat) set" by (rule neguntil_emitted_o_rt[OF wf_NegUntilAtom(7)])
  have Eo': "neguntil_emitted_o proj I obs2 dn X Y = neguntil_emitted proj I (r\<tau> \<pi>') dn X Y"
    for dn X Y :: "(event_data list \<times> nat) set" by (rule neguntil_emitted_o_rt[OF refl'])
  have qmono: "tp_qualifies I obs2 j k" if q: "tp_qualifies I obs j k" for j k
  proof (cases x)
    case (Val p i v)
    have "obs2 = obs" unfolding obs2_def Val by simp
    then show ?thesis using q by simp
  next
    case (Adv A)
    have "obs2 = obs" unfolding obs2_def Adv by simp
    then show ?thesis using q by simp
  next
    case (TS i t)
    have extTS: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'" using wf_NegUntilAtom(12) TS by simp
    have o2: "obs2 = insert_into_obsseq i t obs" unfolding obs2_def TS by simp
    show ?thesis unfolding o2 using tp_qualifies_TS_mono[OF wf_NegUntilAtom(7) wfobs extTS] q by blast
  qed
  have taumono: "r\<tau> \<pi> \<subseteq>\<^sub>m r\<tau> \<pi>'"
  proof (cases x)
    case (Val p i v)
    have e: "extend_rt (rpin.Val p i v) \<pi> = Some \<pi>'" using wf_NegUntilAtom(12) Val by simp
    show ?thesis by (simp add: extend_rt_Val_facts(2)[OF e] map_le_refl)
  next
    case (Adv A)
    have e: "extend_rt (rpin.Adv A) \<pi> = Some \<pi>'" using wf_NegUntilAtom(12) Adv by simp
    show ?thesis by (simp add: extend_rt_Adv_facts(2)[OF e] map_le_refl)
  next
    case (TS i t)
    have extTS: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'" using wf_NegUntilAtom(12) TS by simp
    show ?thesis by (rule extend_rt_TS_r\<tau>_le[OF extTS])
  qed
  have wfstate: "wf_rstate \<pi>' M' (NegUntil (Pred r ts) I \<beta>)
      (apfst outp ` nusn proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>' VV\<alpha>')
      (apfst outp ` neguntil_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>')"
  proof (rule wf_rstate.wf_NegUntilAtom)
    show "M' = comp_op_r (\<lambda>k. if k = 1 then M\<alpha>' else M\<beta>')
            (relayout_op outp (neguntil_atom_op_r proj I n obs2 SS\<alpha>' SS\<beta>' v\<alpha>2 v\<beta>2))"
      using M'eq opIeq SS\<alpha>eq SS\<beta>eq by simp
    show "wf_rstate \<pi>' M\<alpha>' (Pred r ts) SS\<alpha>' VV\<alpha>'" by (rule wf\<alpha>')
    show "wf_rstate \<pi>' M\<beta>' \<beta> SS\<beta>' VV\<beta>'" by (rule wf\<beta>')
    show "wf_negi_r I obs2 VV\<alpha>' VV\<beta>' n v\<alpha>2 v\<beta>2" using Cwf VV\<alpha>eq VV\<beta>eq by simp
    show "robs_reflects \<pi>' obs2" by (rule refl')
    show "n = card (FV_tra \<beta>)" by (rule wf_NegUntilAtom(8))
    show "proj = perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts))" by (rule wf_NegUntilAtom(9))
    show "outp = perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil (Pred r ts) I \<beta>))" by (rule wf_NegUntilAtom(10))
    show "FV_tra (Pred r ts) \<subseteq> FV_tra \<beta>" by (rule wf_NegUntilAtom(11))
  qed
  have Aar: "\<forall>A. routput.Adv A \<in> set outI \<longrightarrow> (\<forall>(u, k) \<in> A. length u = n)"
  proof (intro allI impI)
    fix A assume "routput.Adv A \<in> set outI"
    then have "A \<subseteq> claims_of outI" by (rule Adv_sub_claims_of)
    then have "A \<subseteq> nusn_o proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
        (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})"
      unfolding Ccl by auto
    then show "\<forall>(u, k) \<in> A. length u = n" by (auto simp: nusn_o_def until_settled_o_def nkill_fut_o_def)
  qed
  have Dar: "\<forall>(u, k) \<in> nusn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> ooov\<alpha>. length u = n"
    using nusn_arity by fastforce
  have vo: "rvalid_outputs (apfst outp ` nusn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> ooov\<alpha>)
      (card (FV_tra (NegUntil (Pred r ts) I \<beta>))) out"
    unfolding outeq cardS
    by (rule rvalid_outputs_rout_map[OF injn lenf Cvo[unfolded So] Dar Aar])
  have embed: "neguntil_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>
             \<subseteq> neguntil_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'"
  proof -
    have "neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>
        \<subseteq> neguntil_emitted_o proj I obs2 (dn\<alpha> \<union> claims_of o\<alpha>) VV\<alpha>' VV\<beta>'"
    proof (rule neguntil_emitted_o_embed[OF qmono])
      show "dn\<alpha> \<subseteq> dn\<alpha> \<union> claims_of o\<alpha>" by blast
      show "ooov\<beta> \<subseteq> VV\<beta>'" using mon\<beta> .
      fix p assume pV: "p \<in> VV\<alpha>'" and pn: "p \<notin> ooov\<alpha>"
      have "p \<in> {(v, k). routput.Val k v \<in> set o\<alpha>}" using pV pn VV\<alpha>eq by blast
      then show "p \<notin> dn\<alpha>" using fresh\<alpha> by auto
    qed
    then show ?thesis unfolding Eo Eo' SS\<alpha>eq[symmetric] .
  qed
  have mono: "apfst outp ` neguntil_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>
            \<subseteq> apfst outp ` neguntil_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'"
    by (rule image_mono[OF embed])
  have vdcore: "{(v, k). routput.Val k v \<in> set outI}
          = neguntil_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'
            - neguntil_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>"
    using Cvd unfolding Eo Eo' SS\<alpha>eq VV\<alpha>eq VV\<beta>eq by simp
  have vd: "{(w, k). routput.Val k w \<in> set out}
          = apfst outp ` neguntil_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'
            - apfst outp ` neguntil_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>"
  proof -
    have "{(w, k). routput.Val k w \<in> set out}
        = apfst outp ` {(v, k). routput.Val k v \<in> set outI}"
      unfolding outeq by (rule val_set_rout_map)
    also have "\<dots> = apfst outp ` (neguntil_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'
                    - neguntil_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>)"
      unfolding vdcore by (rule refl)
    also have "\<dots> = apfst outp ` neguntil_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'
                  - apfst outp ` neguntil_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>"
      by (rule imdiff[OF Ear[OF ar\<beta>'n] Ear[OF ar\<beta>n]])
    finally show ?thesis .
  qed
  have vc: "rvalid_claims (claims_of out)
      (apfst outp ` nusn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> ooov\<alpha>)
      (apfst outp ` nusn proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>' VV\<alpha>')"
  proof -
    have clcore: "claims_of outI = nusn proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>' VV\<alpha>'
                                 - nusn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> ooov\<alpha>"
      using Ccl unfolding So So' SS\<alpha>eq SS\<beta>eq VV\<alpha>eq by simp
    have cl: "claims_of out = apfst outp ` nusn proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>' VV\<alpha>'
                            - apfst outp ` nusn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> ooov\<alpha>"
    proof -
      have "claims_of out = apfst outp ` claims_of outI"
        unfolding outeq by (rule claims_of_rout_map)
      also have "\<dots> = apfst outp ` (nusn proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>' VV\<alpha>'
                      - nusn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> ooov\<alpha>)"
        unfolding clcore by (rule refl)
      also have "\<dots> = apfst outp ` nusn proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>' VV\<alpha>'
                    - apfst outp ` nusn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> ooov\<alpha>"
        by (rule imdiff[OF Sar Sar])
      finally show ?thesis .
    qed
    have s1: "nusn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> ooov\<alpha> \<subseteq> nusn proj I (r\<tau> \<pi>') n dn\<alpha> dn\<beta> ooov\<alpha>"
      by (rule nusn_rextends[OF extend_rt_rextends[OF wf_NegUntilAtom(12)]])
    have s2: "nusn proj I (r\<tau> \<pi>') n dn\<alpha> dn\<beta> ooov\<alpha> \<subseteq> nusn proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>' VV\<alpha>'"
      using SS\<alpha>eq SS\<beta>eq VV\<alpha>eq by (intro nusn_mono) auto
    have sub: "apfst outp ` nusn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> ooov\<alpha>
             \<subseteq> apfst outp ` nusn proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>' VV\<alpha>'"
      by (rule image_mono) (use s1 s2 in auto)
    show ?thesis unfolding rvalid_claims_def cl using sub by auto
  qed
  show ?case
    by (rule exI[of _ "apfst outp ` nusn proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>' VV\<alpha>'"],
        rule exI[of _ "apfst outp ` neguntil_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'"])
       (use wfstate vo mono vd vc in simp)
next
  case (wf_NegSince M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> \<alpha> ooov\<alpha> \<beta> ooov\<beta>)
  obtain o\<alpha> M\<alpha>' where s\<alpha>: "step M_\<alpha> x = (o\<alpha>, M\<alpha>')" by (metis surj_pair)
  obtain o\<beta> M\<beta>' where s\<beta>: "step M_\<beta> x = (o\<beta>, M\<beta>')" by (metis surj_pair)
  define insq :: "(2, event_data) rinput list" where "insq = rii x @ map (roi 2) o\<beta> @ map (roi 1) o\<alpha>"
  obtain outI opI where sI: "steps (negsince_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) insq = (outI, opI)"
    by (metis surj_pair)
  have sIr: "steps (relayout_op outp (negsince_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)) insq
           = (map (rout_map outp) outI, relayout_op outp opI)"
    by (rule relayout_op_steps[OF sI])
  have s\<alpha>': "step ((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>) 1) x = (o\<alpha>, M\<alpha>')" using s\<alpha> by simp
  have s\<beta>': "step ((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>) 2) x = (o\<beta>, M\<beta>')" using s\<beta> by simp
  have fnup: "((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>)(1 := M\<alpha>', 2 := M\<beta>')) = (\<lambda>k. if k = 1 then M\<alpha>' else M\<beta>')"
    by (rule ext) (auto simp: fun_upd_def dest: not1_2_eq_2)
  have compstep: "step M x = (map (rout_map outp) outI,
      comp_op_r (\<lambda>k::2. if k = 1 then M\<alpha>' else M\<beta>') (relayout_op outp opI))"
    using comp_op_r_step_2[OF s\<alpha>' s\<beta>' sIr[unfolded insq_def]] wf_NegSince(1) fnup by simp
  have outeq: "out = map (rout_map outp) outI"
    and M'eq: "M' = comp_op_r (\<lambda>k::2. if k = 1 then M\<alpha>' else M\<beta>') (relayout_op outp opI)"
    using wf_NegSince(14) compstep by auto
  from wf_NegSince(3)[OF wf_NegSince(13) s\<alpha>] obtain SS\<alpha>' VV\<alpha>' where
    wf\<alpha>': "wf_rstate \<pi>' M\<alpha>' \<alpha> SS\<alpha>' VV\<alpha>'" and
    vo\<alpha>: "rvalid_outputs dn\<alpha> (card (FV_tra \<alpha>)) o\<alpha>" and
    mon\<alpha>: "ooov\<alpha> \<subseteq> VV\<alpha>'" and
    vd\<alpha>: "{(v, k). routput.Val k v \<in> set o\<alpha>} = VV\<alpha>' - ooov\<alpha>" and
    vc\<alpha>: "rvalid_claims (claims_of o\<alpha>) dn\<alpha> SS\<alpha>'" by blast
  from wf_NegSince(5)[OF wf_NegSince(13) s\<beta>] obtain SS\<beta>' VV\<beta>' where
    wf\<beta>': "wf_rstate \<pi>' M\<beta>' \<beta> SS\<beta>' VV\<beta>'" and
    vo\<beta>: "rvalid_outputs dn\<beta> (card (FV_tra \<beta>)) o\<beta>" and
    mon\<beta>: "ooov\<beta> \<subseteq> VV\<beta>'" and
    vd\<beta>: "{(v, k). routput.Val k v \<in> set o\<beta>} = VV\<beta>' - ooov\<beta>" and
    vc\<beta>: "rvalid_claims (claims_of o\<beta>) dn\<beta> SS\<beta>'" by blast
  have vo\<beta>': "rvalid_outputs dn\<beta> n o\<beta>" using vo\<beta> wf_NegSince(8) by simp
  have SS\<alpha>eq: "dn\<alpha> \<union> claims_of o\<alpha> = SS\<alpha>'" using vc\<alpha> unfolding rvalid_claims_def by auto
  have SS\<beta>eq: "dn\<beta> \<union> claims_of o\<beta> = SS\<beta>'" using vc\<beta> unfolding rvalid_claims_def by auto
  have VV\<alpha>eq: "ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>} = VV\<alpha>'" using vd\<alpha> mon\<alpha> by auto
  have VV\<beta>eq: "ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>} = VV\<beta>'" using vd\<beta> mon\<beta> by auto
  have wfobs: "wf_obs_seq obs" using wf_NegSince(6) unfolding wf_negi_r_def by blast
  have fveq: "FV_tra (NegSince \<alpha> I \<beta>) = FV_tra \<beta>" using wf_NegSince(11) by auto
  have cardS: "card (FV_tra (NegSince \<alpha> I \<beta>)) = n" using wf_NegSince(8) fveq by simp
  have len\<beta>: "length (fv_tra \<beta>) = n"
    using wf_NegSince(8) by (metis distinct_card distinct_fv_tra)
  have lenS: "length (fv_tra (NegSince \<alpha> I \<beta>)) = n"
    using cardS by (metis distinct_card distinct_fv_tra)
  have lenf: "length (outp u) = n" if "length u = n" for u
    unfolding wf_NegSince(10) using lenS by simp
  have injn: "u = w" if lu: "length u = n" and lw: "length w = n" and e: "outp u = outp w" for u w
  proof (rule perm_tuple_inj_on[of "fv_tra \<beta>" "fv_tra (NegSince \<alpha> I \<beta>)"])
    show "distinct (fv_tra \<beta>)" by (rule distinct_fv_tra)
    show "set (fv_tra (NegSince \<alpha> I \<beta>)) = set (fv_tra \<beta>)" using fveq by simp
    show "length u = length (fv_tra \<beta>)" using lu len\<beta> by simp
    show "length w = length (fv_tra \<beta>)" using lw len\<beta> by simp
    show "perm_tuple (fv_tra \<beta>) (fv_tra (NegSince \<alpha> I \<beta>)) u
        = perm_tuple (fv_tra \<beta>) (fv_tra (NegSince \<alpha> I \<beta>)) w"
      using e unfolding wf_NegSince(10) .
  qed
  have inj_ap: "inj_on (apfst outp) {p. length (fst p) = n}"
  proof (rule inj_onI)
    fix p q assume p: "p \<in> {p. length (fst p) = n}" and q: "q \<in> {p. length (fst p) = n}"
      and e: "apfst outp p = apfst outp q"
    obtain a i where pp: "p = (a, i)" by fastforce
    obtain b j where qq: "q = (b, j)" by fastforce
    have "outp a = outp b" "i = j" using e unfolding pp qq by auto
    then show "p = q" using injn p q unfolding pp qq by auto
  qed
  have ar\<beta>n: "\<forall>(u, k) \<in> ooov\<beta>. length u = n"
    using wf_rstate_VV_arity[OF wf_NegSince(4)] wf_NegSince(8) by auto
  have ar\<beta>'n: "\<forall>(u, k) \<in> VV\<beta>'. length u = n"
    using wf_rstate_VV_arity[OF wf\<beta>'] wf_NegSince(8) by auto
  have Ear: "negsince_emitted proj I tm dn X Y \<subseteq> {p. length (fst p) = n}"
    if "\<forall>(u, k) \<in> Y. length u = n" for tm dn X Y
    using negsince_emitted_arity[OF that] by fastforce
  have Sar: "since_settled proj I tm n X Y \<subseteq> {p. length (fst p) = n}" for tm X Y
    using since_settled_arity by fastforce
  have imdiff: "apfst outp ` (A - B) = apfst outp ` A - apfst outp ` B"
    if As: "A \<subseteq> {p. length (fst p) = n}" and Bs: "B \<subseteq> {p. length (fst p) = n}" for A B
  proof (intro equalityI subsetI)
    fix q assume "q \<in> apfst outp ` (A - B)"
    then obtain p where pA: "p \<in> A" and pB: "p \<notin> B" and q: "q = apfst outp p" by auto
    have "q \<notin> apfst outp ` B"
    proof
      assume "q \<in> apfst outp ` B"
      then obtain p' where p'B: "p' \<in> B" and q': "q = apfst outp p'" by auto
      have "p = p'" by (rule inj_onD[OF inj_ap]) (use q q' As Bs pA p'B in auto)
      then show False using pB p'B by simp
    qed
    then show "q \<in> apfst outp ` A - apfst outp ` B" using pA q by auto
  next
    fix q assume "q \<in> apfst outp ` A - apfst outp ` B"
    then obtain p where pA: "p \<in> A" and q: "q = apfst outp p" and nB: "q \<notin> apfst outp ` B" by auto
    have "p \<notin> B" using nB q by auto
    then show "q \<in> apfst outp ` (A - B)" using pA q by auto
  qed
  have pb\<alpha>: "pbnd dn\<alpha>" by (rule wf_rstate_SS_pbnd[OF wf_NegSince(2)])
  have adv\<alpha>: "\<forall>A. routput.Adv A \<in> set o\<alpha> \<longrightarrow> pbnd A"
  proof (intro allI impI)
    fix A assume "routput.Adv A \<in> set o\<alpha>"
    then have "A \<subseteq> claims_of o\<alpha>" by (rule Adv_sub_claims_of)
    also have "\<dots> \<subseteq> SS\<alpha>'" using vc\<alpha> unfolding rvalid_claims_def by auto
    finally show "pbnd A" using pbnd_subset wf_rstate_SS_pbnd[OF wf\<alpha>'] by blast
  qed
  have fresh\<alpha>: "\<And>w k. routput.Val k w \<in> set o\<alpha> \<Longrightarrow> (w, k) \<notin> dn\<alpha>"
    using rvalid_outputs_val_fresh[OF vo\<alpha>] by blast
  define obs2 where "obs2 = (case x of rpin.TS i t \<Rightarrow> insert_into_obsseq i t obs | _ \<Rightarrow> obs)"
  from negsince_op_r_steps_full[OF wf_NegSince(6) wf_NegSince(7) wf_NegSince(13) vo\<beta>' vo\<alpha>
      pb\<alpha> adv\<alpha> sI[unfolded insq_def] obs2_def] obtain v\<alpha>2 v\<beta>2 where
    opIeq: "opI = negsince_op_r proj I n obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>2 v\<beta>2" and
    Cwf: "wf_negi_r I obs2 (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
            (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>}) n v\<alpha>2 v\<beta>2" and
    refl': "robs_reflects \<pi>' obs2" and
    Cvo: "rvalid_outputs (since_settled_o proj I obs n dn\<alpha> dn\<beta>) n outI" and
    Cvd: "{(v, k). routput.Val k v \<in> set outI}
        = negsince_emitted_o proj I obs2 (dn\<alpha> \<union> claims_of o\<alpha>)
            (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
            (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>})
          - negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>" and
    Ccl: "claims_of outI = since_settled_o proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
        - since_settled_o proj I obs n dn\<alpha> dn\<beta>" and
    Cpb: "pbnd (dn\<alpha> \<union> claims_of o\<alpha>)" by blast
  have So: "since_settled_o proj I obs n X Y = since_settled proj I (r\<tau> \<pi>) n X Y"
    for X Y :: "(event_data list \<times> nat) set" by (rule since_settled_o_rt[OF wf_NegSince(7)])
  have So': "since_settled_o proj I obs2 n X Y = since_settled proj I (r\<tau> \<pi>') n X Y"
    for X Y :: "(event_data list \<times> nat) set" by (rule since_settled_o_rt[OF refl'])
  have Eo: "negsince_emitted_o proj I obs dn X Y = negsince_emitted proj I (r\<tau> \<pi>) dn X Y"
    for dn X Y :: "(event_data list \<times> nat) set" by (rule negsince_emitted_o_rt[OF wf_NegSince(7)])
  have Eo': "negsince_emitted_o proj I obs2 dn X Y = negsince_emitted proj I (r\<tau> \<pi>') dn X Y"
    for dn X Y :: "(event_data list \<times> nat) set" by (rule negsince_emitted_o_rt[OF refl'])
  have qmono: "tp_qualifies I obs2 j k" if q: "tp_qualifies I obs j k" for j k
  proof (cases x)
    case (Val p i v)
    have "obs2 = obs" unfolding obs2_def Val by simp
    then show ?thesis using q by simp
  next
    case (Adv A)
    have "obs2 = obs" unfolding obs2_def Adv by simp
    then show ?thesis using q by simp
  next
    case (TS i t)
    have extTS: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'" using wf_NegSince(13) TS by simp
    have o2: "obs2 = insert_into_obsseq i t obs" unfolding obs2_def TS by simp
    show ?thesis unfolding o2 using tp_qualifies_TS_mono[OF wf_NegSince(7) wfobs extTS] q by blast
  qed
  have taumono: "r\<tau> \<pi> \<subseteq>\<^sub>m r\<tau> \<pi>'"
  proof (cases x)
    case (Val p i v)
    have e: "extend_rt (rpin.Val p i v) \<pi> = Some \<pi>'" using wf_NegSince(13) Val by simp
    show ?thesis by (simp add: extend_rt_Val_facts(2)[OF e] map_le_refl)
  next
    case (Adv A)
    have e: "extend_rt (rpin.Adv A) \<pi> = Some \<pi>'" using wf_NegSince(13) Adv by simp
    show ?thesis by (simp add: extend_rt_Adv_facts(2)[OF e] map_le_refl)
  next
    case (TS i t)
    have extTS: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'" using wf_NegSince(13) TS by simp
    show ?thesis by (rule extend_rt_TS_r\<tau>_le[OF extTS])
  qed
  have wfstate: "wf_rstate \<pi>' M' (NegSince \<alpha> I \<beta>)
      (apfst outp ` since_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>')
      (apfst outp ` negsince_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>')"
  proof (rule wf_rstate.wf_NegSince)
    show "M' = comp_op_r (\<lambda>k. if k = 1 then M\<alpha>' else M\<beta>')
            (relayout_op outp (negsince_op_r proj I n obs2 SS\<alpha>' SS\<beta>' v\<alpha>2 v\<beta>2))"
      using M'eq opIeq SS\<alpha>eq SS\<beta>eq by simp
    show "wf_rstate \<pi>' M\<alpha>' \<alpha> SS\<alpha>' VV\<alpha>'" by (rule wf\<alpha>')
    show "wf_rstate \<pi>' M\<beta>' \<beta> SS\<beta>' VV\<beta>'" by (rule wf\<beta>')
    show "wf_negi_r I obs2 VV\<alpha>' VV\<beta>' n v\<alpha>2 v\<beta>2" using Cwf VV\<alpha>eq VV\<beta>eq by simp
    show "robs_reflects \<pi>' obs2" by (rule refl')
    show "n = card (FV_tra \<beta>)" by (rule wf_NegSince(8))
    show "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" by (rule wf_NegSince(9))
    show "outp = perm_tuple (fv_tra \<beta>) (fv_tra (NegSince \<alpha> I \<beta>))" by (rule wf_NegSince(10))
    show "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" by (rule wf_NegSince(11))
    show "\<not> atomic_tra \<alpha>" by (rule wf_NegSince(12))
  qed
  have Aar: "\<forall>A. routput.Adv A \<in> set outI \<longrightarrow> (\<forall>(u, k) \<in> A. length u = n)"
  proof (intro allI impI)
    fix A assume "routput.Adv A \<in> set outI"
    then have "A \<subseteq> claims_of outI" by (rule Adv_sub_claims_of)
    then have "A \<subseteq> since_settled_o proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)"
      unfolding Ccl by auto
    then show "\<forall>(u, k) \<in> A. length u = n" by (auto simp: since_settled_o_def)
  qed
  have Dar: "\<forall>(u, k) \<in> since_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>. length u = n"
    using since_settled_arity by fastforce
  have vo: "rvalid_outputs (apfst outp ` since_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>)
      (card (FV_tra (NegSince \<alpha> I \<beta>))) out"
    unfolding outeq cardS
    by (rule rvalid_outputs_rout_map[OF injn lenf Cvo[unfolded So] Dar Aar])
  have embed: "negsince_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>
             \<subseteq> negsince_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'"
  proof -
    have "negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>
        \<subseteq> negsince_emitted_o proj I obs2 (dn\<alpha> \<union> claims_of o\<alpha>) VV\<alpha>' VV\<beta>'"
    proof (rule negsince_emitted_o_embed[OF qmono])
      show "dn\<alpha> \<subseteq> dn\<alpha> \<union> claims_of o\<alpha>" by blast
      show "ooov\<beta> \<subseteq> VV\<beta>'" using mon\<beta> .
      fix p assume pV: "p \<in> VV\<alpha>'" and pn: "p \<notin> ooov\<alpha>"
      have "p \<in> {(v, k). routput.Val k v \<in> set o\<alpha>}" using pV pn VV\<alpha>eq by blast
      then show "p \<notin> dn\<alpha>" using fresh\<alpha> by auto
    qed
    then show ?thesis unfolding Eo Eo' SS\<alpha>eq[symmetric] .
  qed
  have mono: "apfst outp ` negsince_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>
            \<subseteq> apfst outp ` negsince_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'"
    by (rule image_mono[OF embed])
  have vdcore: "{(v, k). routput.Val k v \<in> set outI}
          = negsince_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'
            - negsince_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>"
    using Cvd unfolding Eo Eo' SS\<alpha>eq VV\<alpha>eq VV\<beta>eq by simp
  have vd: "{(w, k). routput.Val k w \<in> set out}
          = apfst outp ` negsince_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'
            - apfst outp ` negsince_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>"
  proof -
    have "{(w, k). routput.Val k w \<in> set out}
        = apfst outp ` {(v, k). routput.Val k v \<in> set outI}"
      unfolding outeq by (rule val_set_rout_map)
    also have "\<dots> = apfst outp ` (negsince_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'
                    - negsince_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>)"
      unfolding vdcore by (rule refl)
    also have "\<dots> = apfst outp ` negsince_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'
                  - apfst outp ` negsince_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>"
      by (rule imdiff[OF Ear[OF ar\<beta>'n] Ear[OF ar\<beta>n]])
    finally show ?thesis .
  qed
  have vc: "rvalid_claims (claims_of out)
      (apfst outp ` since_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>)
      (apfst outp ` since_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>')"
  proof -
    have clcore: "claims_of outI = since_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'
                                 - since_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>"
      using Ccl unfolding So So' SS\<alpha>eq SS\<beta>eq by simp
    have cl: "claims_of out = apfst outp ` since_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'
                            - apfst outp ` since_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>"
    proof -
      have "claims_of out = apfst outp ` claims_of outI"
        unfolding outeq by (rule claims_of_rout_map)
      also have "\<dots> = apfst outp ` (since_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'
                      - since_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>)"
        unfolding clcore by (rule refl)
      also have "\<dots> = apfst outp ` since_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'
                    - apfst outp ` since_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>"
        by (rule imdiff[OF Sar Sar])
      finally show ?thesis .
    qed
    have s1: "since_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> \<subseteq> since_settled proj I (r\<tau> \<pi>') n dn\<alpha> dn\<beta>"
      by (rule since_settled_rextends[OF extend_rt_rextends[OF wf_NegSince(13)]])
    have s2: "since_settled proj I (r\<tau> \<pi>') n dn\<alpha> dn\<beta> \<subseteq> since_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'"
      using SS\<alpha>eq SS\<beta>eq by (intro since_settled_mono_dn) auto
    have sub: "apfst outp ` since_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>
             \<subseteq> apfst outp ` since_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'"
      by (rule image_mono) (use s1 s2 in auto)
    show ?thesis unfolding rvalid_claims_def cl using sub by auto
  qed
  show ?case
    by (rule exI[of _ "apfst outp ` since_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'"],
        rule exI[of _ "apfst outp ` negsince_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'"])
       (use wfstate vo mono vd vc in simp)
next
  case (wf_NegUntil M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> \<alpha> ooov\<alpha> \<beta> ooov\<beta>)
  obtain o\<alpha> M\<alpha>' where s\<alpha>: "step M_\<alpha> x = (o\<alpha>, M\<alpha>')" by (metis surj_pair)
  obtain o\<beta> M\<beta>' where s\<beta>: "step M_\<beta> x = (o\<beta>, M\<beta>')" by (metis surj_pair)
  define insq :: "(2, event_data) rinput list" where "insq = rii x @ map (roi 2) o\<beta> @ map (roi 1) o\<alpha>"
  obtain outI opI where sI: "steps (neguntil_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) insq = (outI, opI)"
    by (metis surj_pair)
  have sIr: "steps (relayout_op outp (neguntil_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)) insq
           = (map (rout_map outp) outI, relayout_op outp opI)"
    by (rule relayout_op_steps[OF sI])
  have s\<alpha>': "step ((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>) 1) x = (o\<alpha>, M\<alpha>')" using s\<alpha> by simp
  have s\<beta>': "step ((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>) 2) x = (o\<beta>, M\<beta>')" using s\<beta> by simp
  have fnup: "((\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>)(1 := M\<alpha>', 2 := M\<beta>')) = (\<lambda>k. if k = 1 then M\<alpha>' else M\<beta>')"
    by (rule ext) (auto simp: fun_upd_def dest: not1_2_eq_2)
  have compstep: "step M x = (map (rout_map outp) outI,
      comp_op_r (\<lambda>k::2. if k = 1 then M\<alpha>' else M\<beta>') (relayout_op outp opI))"
    using comp_op_r_step_2[OF s\<alpha>' s\<beta>' sIr[unfolded insq_def]] wf_NegUntil(1) fnup by simp
  have outeq: "out = map (rout_map outp) outI"
    and M'eq: "M' = comp_op_r (\<lambda>k::2. if k = 1 then M\<alpha>' else M\<beta>') (relayout_op outp opI)"
    using wf_NegUntil(14) compstep by auto
  from wf_NegUntil(3)[OF wf_NegUntil(13) s\<alpha>] obtain SS\<alpha>' VV\<alpha>' where
    wf\<alpha>': "wf_rstate \<pi>' M\<alpha>' \<alpha> SS\<alpha>' VV\<alpha>'" and
    vo\<alpha>: "rvalid_outputs dn\<alpha> (card (FV_tra \<alpha>)) o\<alpha>" and
    mon\<alpha>: "ooov\<alpha> \<subseteq> VV\<alpha>'" and
    vd\<alpha>: "{(v, k). routput.Val k v \<in> set o\<alpha>} = VV\<alpha>' - ooov\<alpha>" and
    vc\<alpha>: "rvalid_claims (claims_of o\<alpha>) dn\<alpha> SS\<alpha>'" by blast
  from wf_NegUntil(5)[OF wf_NegUntil(13) s\<beta>] obtain SS\<beta>' VV\<beta>' where
    wf\<beta>': "wf_rstate \<pi>' M\<beta>' \<beta> SS\<beta>' VV\<beta>'" and
    vo\<beta>: "rvalid_outputs dn\<beta> (card (FV_tra \<beta>)) o\<beta>" and
    mon\<beta>: "ooov\<beta> \<subseteq> VV\<beta>'" and
    vd\<beta>: "{(v, k). routput.Val k v \<in> set o\<beta>} = VV\<beta>' - ooov\<beta>" and
    vc\<beta>: "rvalid_claims (claims_of o\<beta>) dn\<beta> SS\<beta>'" by blast
  have vo\<beta>': "rvalid_outputs dn\<beta> n o\<beta>" using vo\<beta> wf_NegUntil(8) by simp
  have SS\<alpha>eq: "dn\<alpha> \<union> claims_of o\<alpha> = SS\<alpha>'" using vc\<alpha> unfolding rvalid_claims_def by auto
  have SS\<beta>eq: "dn\<beta> \<union> claims_of o\<beta> = SS\<beta>'" using vc\<beta> unfolding rvalid_claims_def by auto
  have VV\<alpha>eq: "ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>} = VV\<alpha>'" using vd\<alpha> mon\<alpha> by auto
  have VV\<beta>eq: "ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>} = VV\<beta>'" using vd\<beta> mon\<beta> by auto
  have wfobs: "wf_obs_seq obs" using wf_NegUntil(6) unfolding wf_negi_r_def by blast
  have fveq: "FV_tra (NegUntil \<alpha> I \<beta>) = FV_tra \<beta>" using wf_NegUntil(11) by auto
  have cardS: "card (FV_tra (NegUntil \<alpha> I \<beta>)) = n" using wf_NegUntil(8) fveq by simp
  have len\<beta>: "length (fv_tra \<beta>) = n"
    using wf_NegUntil(8) by (metis distinct_card distinct_fv_tra)
  have lenS: "length (fv_tra (NegUntil \<alpha> I \<beta>)) = n"
    using cardS by (metis distinct_card distinct_fv_tra)
  have lenf: "length (outp u) = n" if "length u = n" for u
    unfolding wf_NegUntil(10) using lenS by simp
  have injn: "u = w" if lu: "length u = n" and lw: "length w = n" and e: "outp u = outp w" for u w
  proof (rule perm_tuple_inj_on[of "fv_tra \<beta>" "fv_tra (NegUntil \<alpha> I \<beta>)"])
    show "distinct (fv_tra \<beta>)" by (rule distinct_fv_tra)
    show "set (fv_tra (NegUntil \<alpha> I \<beta>)) = set (fv_tra \<beta>)" using fveq by simp
    show "length u = length (fv_tra \<beta>)" using lu len\<beta> by simp
    show "length w = length (fv_tra \<beta>)" using lw len\<beta> by simp
    show "perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil \<alpha> I \<beta>)) u
        = perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil \<alpha> I \<beta>)) w"
      using e unfolding wf_NegUntil(10) .
  qed
  have inj_ap: "inj_on (apfst outp) {p. length (fst p) = n}"
  proof (rule inj_onI)
    fix p q assume p: "p \<in> {p. length (fst p) = n}" and q: "q \<in> {p. length (fst p) = n}"
      and e: "apfst outp p = apfst outp q"
    obtain a i where pp: "p = (a, i)" by fastforce
    obtain b j where qq: "q = (b, j)" by fastforce
    have "outp a = outp b" "i = j" using e unfolding pp qq by auto
    then show "p = q" using injn p q unfolding pp qq by auto
  qed
  have ar\<beta>n: "\<forall>(u, k) \<in> ooov\<beta>. length u = n"
    using wf_rstate_VV_arity[OF wf_NegUntil(4)] wf_NegUntil(8) by auto
  have ar\<beta>'n: "\<forall>(u, k) \<in> VV\<beta>'. length u = n"
    using wf_rstate_VV_arity[OF wf\<beta>'] wf_NegUntil(8) by auto
  have Ear: "neguntil_emitted proj I tm dn X Y \<subseteq> {p. length (fst p) = n}"
    if "\<forall>(u, k) \<in> Y. length u = n" for tm dn X Y
    using neguntil_emitted_arity[OF that] by fastforce
  have Sar: "until_settled proj I tm n X Y \<subseteq> {p. length (fst p) = n}" for tm X Y
    using until_settled_arity by fastforce
  have imdiff: "apfst outp ` (A - B) = apfst outp ` A - apfst outp ` B"
    if As: "A \<subseteq> {p. length (fst p) = n}" and Bs: "B \<subseteq> {p. length (fst p) = n}" for A B
  proof (intro equalityI subsetI)
    fix q assume "q \<in> apfst outp ` (A - B)"
    then obtain p where pA: "p \<in> A" and pB: "p \<notin> B" and q: "q = apfst outp p" by auto
    have "q \<notin> apfst outp ` B"
    proof
      assume "q \<in> apfst outp ` B"
      then obtain p' where p'B: "p' \<in> B" and q': "q = apfst outp p'" by auto
      have "p = p'" by (rule inj_onD[OF inj_ap]) (use q q' As Bs pA p'B in auto)
      then show False using pB p'B by simp
    qed
    then show "q \<in> apfst outp ` A - apfst outp ` B" using pA q by auto
  next
    fix q assume "q \<in> apfst outp ` A - apfst outp ` B"
    then obtain p where pA: "p \<in> A" and q: "q = apfst outp p" and nB: "q \<notin> apfst outp ` B" by auto
    have "p \<notin> B" using nB q by auto
    then show "q \<in> apfst outp ` (A - B)" using pA q by auto
  qed
  have pb\<alpha>: "pbnd dn\<alpha>" by (rule wf_rstate_SS_pbnd[OF wf_NegUntil(2)])
  have adv\<alpha>: "\<forall>A. routput.Adv A \<in> set o\<alpha> \<longrightarrow> pbnd A"
  proof (intro allI impI)
    fix A assume "routput.Adv A \<in> set o\<alpha>"
    then have "A \<subseteq> claims_of o\<alpha>" by (rule Adv_sub_claims_of)
    also have "\<dots> \<subseteq> SS\<alpha>'" using vc\<alpha> unfolding rvalid_claims_def by auto
    finally show "pbnd A" using pbnd_subset wf_rstate_SS_pbnd[OF wf\<alpha>'] by blast
  qed
  have fresh\<alpha>: "\<And>w k. routput.Val k w \<in> set o\<alpha> \<Longrightarrow> (w, k) \<notin> dn\<alpha>"
    using rvalid_outputs_val_fresh[OF vo\<alpha>] by blast
  define obs2 where "obs2 = (case x of rpin.TS i t \<Rightarrow> insert_into_obsseq i t obs | _ \<Rightarrow> obs)"
  from neguntil_op_r_steps_full[OF wf_NegUntil(6) wf_NegUntil(7) wf_NegUntil(13) vo\<beta>' vo\<alpha>
      pb\<alpha> adv\<alpha> sI[unfolded insq_def] obs2_def] obtain v\<alpha>2 v\<beta>2 where
    opIeq: "opI = neguntil_op_r proj I n obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>2 v\<beta>2" and
    Cwf: "wf_negi_r I obs2 (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
            (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>}) n v\<alpha>2 v\<beta>2" and
    refl': "robs_reflects \<pi>' obs2" and
    Cvo: "rvalid_outputs (until_settled_o proj I obs n dn\<alpha> dn\<beta>) n outI" and
    Cvd: "{(v, k). routput.Val k v \<in> set outI}
        = neguntil_emitted_o proj I obs2 (dn\<alpha> \<union> claims_of o\<alpha>)
            (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
            (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>})
          - neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>" and
    Ccl: "claims_of outI = until_settled_o proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
        - until_settled_o proj I obs n dn\<alpha> dn\<beta>" and
    Cpb: "pbnd (dn\<alpha> \<union> claims_of o\<alpha>)" by blast
  have So: "until_settled_o proj I obs n X Y = until_settled proj I (r\<tau> \<pi>) n X Y"
    for X Y :: "(event_data list \<times> nat) set" by (rule until_settled_o_rt[OF wf_NegUntil(7)])
  have So': "until_settled_o proj I obs2 n X Y = until_settled proj I (r\<tau> \<pi>') n X Y"
    for X Y :: "(event_data list \<times> nat) set" by (rule until_settled_o_rt[OF refl'])
  have Eo: "neguntil_emitted_o proj I obs dn X Y = neguntil_emitted proj I (r\<tau> \<pi>) dn X Y"
    for dn X Y :: "(event_data list \<times> nat) set" by (rule neguntil_emitted_o_rt[OF wf_NegUntil(7)])
  have Eo': "neguntil_emitted_o proj I obs2 dn X Y = neguntil_emitted proj I (r\<tau> \<pi>') dn X Y"
    for dn X Y :: "(event_data list \<times> nat) set" by (rule neguntil_emitted_o_rt[OF refl'])
  have qmono: "tp_qualifies I obs2 j k" if q: "tp_qualifies I obs j k" for j k
  proof (cases x)
    case (Val p i v)
    have "obs2 = obs" unfolding obs2_def Val by simp
    then show ?thesis using q by simp
  next
    case (Adv A)
    have "obs2 = obs" unfolding obs2_def Adv by simp
    then show ?thesis using q by simp
  next
    case (TS i t)
    have extTS: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'" using wf_NegUntil(13) TS by simp
    have o2: "obs2 = insert_into_obsseq i t obs" unfolding obs2_def TS by simp
    show ?thesis unfolding o2 using tp_qualifies_TS_mono[OF wf_NegUntil(7) wfobs extTS] q by blast
  qed
  have taumono: "r\<tau> \<pi> \<subseteq>\<^sub>m r\<tau> \<pi>'"
  proof (cases x)
    case (Val p i v)
    have e: "extend_rt (rpin.Val p i v) \<pi> = Some \<pi>'" using wf_NegUntil(13) Val by simp
    show ?thesis by (simp add: extend_rt_Val_facts(2)[OF e] map_le_refl)
  next
    case (Adv A)
    have e: "extend_rt (rpin.Adv A) \<pi> = Some \<pi>'" using wf_NegUntil(13) Adv by simp
    show ?thesis by (simp add: extend_rt_Adv_facts(2)[OF e] map_le_refl)
  next
    case (TS i t)
    have extTS: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'" using wf_NegUntil(13) TS by simp
    show ?thesis by (rule extend_rt_TS_r\<tau>_le[OF extTS])
  qed
  have wfstate: "wf_rstate \<pi>' M' (NegUntil \<alpha> I \<beta>)
      (apfst outp ` until_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>')
      (apfst outp ` neguntil_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>')"
  proof (rule wf_rstate.wf_NegUntil)
    show "M' = comp_op_r (\<lambda>k. if k = 1 then M\<alpha>' else M\<beta>')
            (relayout_op outp (neguntil_op_r proj I n obs2 SS\<alpha>' SS\<beta>' v\<alpha>2 v\<beta>2))"
      using M'eq opIeq SS\<alpha>eq SS\<beta>eq by simp
    show "wf_rstate \<pi>' M\<alpha>' \<alpha> SS\<alpha>' VV\<alpha>'" by (rule wf\<alpha>')
    show "wf_rstate \<pi>' M\<beta>' \<beta> SS\<beta>' VV\<beta>'" by (rule wf\<beta>')
    show "wf_negi_r I obs2 VV\<alpha>' VV\<beta>' n v\<alpha>2 v\<beta>2" using Cwf VV\<alpha>eq VV\<beta>eq by simp
    show "robs_reflects \<pi>' obs2" by (rule refl')
    show "n = card (FV_tra \<beta>)" by (rule wf_NegUntil(8))
    show "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" by (rule wf_NegUntil(9))
    show "outp = perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil \<alpha> I \<beta>))" by (rule wf_NegUntil(10))
    show "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" by (rule wf_NegUntil(11))
    show "\<not> atomic_tra \<alpha>" by (rule wf_NegUntil(12))
  qed
  have Aar: "\<forall>A. routput.Adv A \<in> set outI \<longrightarrow> (\<forall>(u, k) \<in> A. length u = n)"
  proof (intro allI impI)
    fix A assume "routput.Adv A \<in> set outI"
    then have "A \<subseteq> claims_of outI" by (rule Adv_sub_claims_of)
    then have "A \<subseteq> until_settled_o proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)"
      unfolding Ccl by auto
    then show "\<forall>(u, k) \<in> A. length u = n" by (auto simp: until_settled_o_def)
  qed
  have Dar: "\<forall>(u, k) \<in> until_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>. length u = n"
    using until_settled_arity by fastforce
  have vo: "rvalid_outputs (apfst outp ` until_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>)
      (card (FV_tra (NegUntil \<alpha> I \<beta>))) out"
    unfolding outeq cardS
    by (rule rvalid_outputs_rout_map[OF injn lenf Cvo[unfolded So] Dar Aar])
  have embed: "neguntil_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>
             \<subseteq> neguntil_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'"
  proof -
    have "neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>
        \<subseteq> neguntil_emitted_o proj I obs2 (dn\<alpha> \<union> claims_of o\<alpha>) VV\<alpha>' VV\<beta>'"
    proof (rule neguntil_emitted_o_embed[OF qmono])
      show "dn\<alpha> \<subseteq> dn\<alpha> \<union> claims_of o\<alpha>" by blast
      show "ooov\<beta> \<subseteq> VV\<beta>'" using mon\<beta> .
      fix p assume pV: "p \<in> VV\<alpha>'" and pn: "p \<notin> ooov\<alpha>"
      have "p \<in> {(v, k). routput.Val k v \<in> set o\<alpha>}" using pV pn VV\<alpha>eq by blast
      then show "p \<notin> dn\<alpha>" using fresh\<alpha> by auto
    qed
    then show ?thesis unfolding Eo Eo' SS\<alpha>eq[symmetric] .
  qed
  have mono: "apfst outp ` neguntil_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>
            \<subseteq> apfst outp ` neguntil_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'"
    by (rule image_mono[OF embed])
  have vdcore: "{(v, k). routput.Val k v \<in> set outI}
          = neguntil_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'
            - neguntil_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>"
    using Cvd unfolding Eo Eo' SS\<alpha>eq VV\<alpha>eq VV\<beta>eq by simp
  have vd: "{(w, k). routput.Val k w \<in> set out}
          = apfst outp ` neguntil_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'
            - apfst outp ` neguntil_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>"
  proof -
    have "{(w, k). routput.Val k w \<in> set out}
        = apfst outp ` {(v, k). routput.Val k v \<in> set outI}"
      unfolding outeq by (rule val_set_rout_map)
    also have "\<dots> = apfst outp ` (neguntil_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'
                    - neguntil_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>)"
      unfolding vdcore by (rule refl)
    also have "\<dots> = apfst outp ` neguntil_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'
                  - apfst outp ` neguntil_emitted proj I (r\<tau> \<pi>) dn\<alpha> ooov\<alpha> ooov\<beta>"
      by (rule imdiff[OF Ear[OF ar\<beta>'n] Ear[OF ar\<beta>n]])
    finally show ?thesis .
  qed
  have vc: "rvalid_claims (claims_of out)
      (apfst outp ` until_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>)
      (apfst outp ` until_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>')"
  proof -
    have clcore: "claims_of outI = until_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'
                                 - until_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>"
      using Ccl unfolding So So' SS\<alpha>eq SS\<beta>eq by simp
    have cl: "claims_of out = apfst outp ` until_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'
                            - apfst outp ` until_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>"
    proof -
      have "claims_of out = apfst outp ` claims_of outI"
        unfolding outeq by (rule claims_of_rout_map)
      also have "\<dots> = apfst outp ` (until_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'
                      - until_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>)"
        unfolding clcore by (rule refl)
      also have "\<dots> = apfst outp ` until_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'
                    - apfst outp ` until_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>"
        by (rule imdiff[OF Sar Sar])
      finally show ?thesis .
    qed
    have s1: "until_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> \<subseteq> until_settled proj I (r\<tau> \<pi>') n dn\<alpha> dn\<beta>"
      by (rule until_settled_rextends[OF extend_rt_rextends[OF wf_NegUntil(13)]])
    have s2: "until_settled proj I (r\<tau> \<pi>') n dn\<alpha> dn\<beta> \<subseteq> until_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'"
      using SS\<alpha>eq SS\<beta>eq by (intro until_settled_mono_dn) auto
    have sub: "apfst outp ` until_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>
             \<subseteq> apfst outp ` until_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'"
      by (rule image_mono) (use s1 s2 in auto)
    show ?thesis unfolding rvalid_claims_def cl using sub by auto
  qed
  show ?case
    by (rule exI[of _ "apfst outp ` until_settled proj I (r\<tau> \<pi>') n SS\<alpha>' SS\<beta>'"],
        rule exI[of _ "apfst outp ` neguntil_emitted proj I (r\<tau> \<pi>') SS\<alpha>' VV\<alpha>' VV\<beta>'"])
       (use wfstate vo mono vd vc in simp)
qed

theorem steps_correct_r:
  "wf_rstate \<pi> M \<phi> SS VV \<Longrightarrow> extend_rts xs \<pi> = Some \<pi>' \<Longrightarrow> steps M xs = (out, M') \<Longrightarrow>
   \<exists>SS' VV'. wf_rstate \<pi>' M' \<phi> SS' VV' \<and>
   rvalid_outputs SS (card (FV_tra \<phi>)) out \<and>
   VV \<subseteq> VV' \<and>
   {(v, i). routput.Val i v \<in> set out} = VV' - VV \<and>
   rvalid_claims (claims_of out) SS SS'"
proof (induct xs arbitrary: \<pi> M SS VV out M')
  case Nil
  then have pp: "\<pi>' = \<pi>" and oo: "out = []" and MM: "M' = M" by auto
  show ?case unfolding oo MM pp
    using Nil(1) by (intro exI[of _ SS] exI[of _ VV]) (auto simp: rvalid_claims_empty)
next
  case (Cons y ys)
  from Cons(3) obtain \<pi>1 where y: "extend_rt y \<pi> = Some \<pi>1"
    and rest: "extend_rts ys \<pi>1 = Some \<pi>'"
    by (auto split: option.splits)
  obtain o1 M1 where s1: "step M y = (o1, M1)" by (cases "step M y") auto
  obtain o2 M2 where s2: "steps M1 ys = (o2, M2)" by (cases "steps M1 ys") auto
  have out: "out = o1 @ o2" and M'eq: "M' = M2"
    using Cons(4) by (auto simp: steps_Cons s1 s2)
  from step_correct_r[OF Cons(2) y s1] obtain SS1 VV1 where
    wf1: "wf_rstate \<pi>1 M1 \<phi> SS1 VV1" and
    vo1: "rvalid_outputs SS (card (FV_tra \<phi>)) o1" and
    mo1: "VV \<subseteq> VV1" and
    vd1: "{(v, i). routput.Val i v \<in> set o1} = VV1 - VV" and
    vC1: "rvalid_claims (claims_of o1) SS SS1" by blast
  from Cons(1)[OF wf1 rest s2] obtain SS2 VV2 where
    wf2: "wf_rstate \<pi>' M2 \<phi> SS2 VV2" and
    vo2: "rvalid_outputs SS1 (card (FV_tra \<phi>)) o2" and
    mo2: "VV1 \<subseteq> VV2" and
    vd2: "{(v, i). routput.Val i v \<in> set o2} = VV2 - VV1" and
    vC2: "rvalid_claims (claims_of o2) SS1 SS2" by blast
  have vo: "rvalid_outputs SS (card (FV_tra \<phi>)) out"
    unfolding out rvalid_outputs_append_iff rout_D_rvalid_claims[OF vC1]
    using vo1 vo2 by blast
  have mono: "VV \<subseteq> VV2" using mo1 mo2 by blast
  have vd: "{(v, i). routput.Val i v \<in> set out} = VV2 - VV"
    unfolding out using vd1 vd2 mo1 mo2 by auto
  have vC: "rvalid_claims (claims_of out) SS SS2"
    unfolding out claims_of_append by (rule rvalid_claims_trans[OF vC1 vC2])
  from wf2 vo mono vd vC show ?case unfolding M'eq by blast
qed

end
