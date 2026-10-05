theory RefinedExamples
  imports RefinedTruth EndToEndRefined
begin

text \<open>Standalone illustrations of per-key progress, carved from the progress development.
  Each builds a concrete refined trace with a coherent settledness family and shows the refined
  monitor delivers a correct verdict where a prefix watermark could not.  The lemmas that
  compared the refined family against the prefix model were dropped with the frozen development
  they referred to.\<close>

section \<open>Per-key progress licenses a correct verdict\<close>

theorem antijoin_verdict_pointwise:
  assumes present: "(r, map (eval_trm m) ts) \<in> r\<Gamma> \<pi> i"
      and absent:  "(r', map (eval_trm m) ts') \<notin> r\<Gamma> \<pi> i"
      and settled: "(m, i) \<in> S (Pred r' ts')"
  shows "ooomon_rt S \<pi> m i (AntiJoin (Pred r ts) (Pred r' ts'))"
  using present absent settled by simp

corollary antijoin_verdict_true:
  assumes coh: "coherent_rt \<pi> S" and emb: "rembed \<pi> \<sigma>"
      and ag: "env_agree (FV_tra (AntiJoin (Pred r ts) (Pred r' ts'))) m v"
      and present: "(r, map (eval_trm m) ts) \<in> r\<Gamma> \<pi> i"
      and absent:  "(r', map (eval_trm m) ts') \<notin> r\<Gamma> \<pi> i"
      and settled: "(m, i) \<in> S (Pred r' ts')"
  shows "ooosat \<sigma> v i (AntiJoin (Pred r ts) (Pred r' ts'))"
proof -
  have "ooomon_rt S \<pi> m i (AntiJoin (Pred r ts) (Pred r' ts'))"
    using present absent settled by (rule antijoin_verdict_pointwise)
  thus ?thesis using emb coh ag by (rule ooomon_rt_sound)
qed

text \<open>The examples that follow all instantiate this theorem at one formula, the motivating
  example of the introduction: a user for whom no server is recorded.  Fixing it here keeps the
  traces and the settledness families as the only things that vary between them.\<close>

abbreviation wit_present :: tra where
  "wit_present \<equiv> Pred (STR ''user'') [Formula.Var 0]"

abbreviation wit_absent :: tra where
  "wit_absent \<equiv> Pred (STR ''server'') [Formula.Var 0]"

abbreviation wit_fml :: tra where
  "wit_fml \<equiv> AntiJoin wit_present wit_absent"


text \<open>The three granularities, as a chain of shapes.  A family is TIME-POINT SHAPED when it does
  not distinguish valuations, which is the same as being induced by some @{term D}.\<close>

definition tp_shaped :: "event_data settled \<Rightarrow> bool" where
  "tp_shaped S \<longleftrightarrow> (\<exists>D. S = tp_settled D)"

lemma tp_shaped_iff: "tp_shaped S \<longleftrightarrow> (\<forall>\<alpha> v v' i. (v, i) \<in> S \<alpha> \<longrightarrow> (v', i) \<in> S \<alpha>)"
proof
  assume "tp_shaped S"
  then obtain D where "S = tp_settled D" unfolding tp_shaped_def by blast
  thus "\<forall>\<alpha> v v' i. (v, i) \<in> S \<alpha> \<longrightarrow> (v', i) \<in> S \<alpha>" by (simp add: tp_settled_def)
next
  assume ind: "\<forall>\<alpha> v v' i. (v, i) \<in> S \<alpha> \<longrightarrow> (v', i) \<in> S \<alpha>"
  have "S = tp_settled (\<lambda>\<alpha>. {i. \<exists>v. (v, i) \<in> S \<alpha>})"
    unfolding tp_settled_def using ind by (auto simp: fun_eq_iff set_eq_iff)
  thus "tp_shaped S" unfolding tp_shaped_def by blast
qed

text \<open>A family is PREFIX SHAPED when each formula's settled set is a full lower set of
  time-points: every valuation, every time-point below some bound.  This is the shape the
  watermark of the prefix development induces, and it is blind twice over: to the valuation,
  like any time-point shaped family, and to gaps.  Every prefix-shaped family is time-point
  shaped, so the watermark is an instance of the notion this chapter refines, and nothing
  it could express is lost.\<close>

definition prefix_shaped :: "event_data settled \<Rightarrow> bool" where
  "prefix_shaped S \<longleftrightarrow> (\<forall>\<alpha>. \<exists>n. S \<alpha> = {(v, i). i < n})"

lemma prefix_shaped_tp_shaped:
  assumes "prefix_shaped S"
  shows "tp_shaped S"
  unfolding tp_shaped_iff
proof (intro allI impI)
  fix \<alpha> v v' i assume vi: "(v, i) \<in> S \<alpha>"
  from assms obtain n where n: "S \<alpha> = {(v, i). i < n}"
    unfolding prefix_shaped_def by blast
  from vi have "i < n" unfolding n by simp
  thus "(v', i) \<in> S \<alpha>" unfolding n by simp
qed


section \<open>Example: complete time-points, with a gap\<close>

text \<open>The base case of the refinement, and the one a system is most likely to be able to supply.
  Suppose the instrumentation can certify individual time-points but cannot certify a prefix,
  because its sources are partitioned and one of them is late.  It signals that time-points
  @{term 0}, @{term 1} and @{term 3} are complete, and says nothing about @{term 2}.

  A watermark cannot use the third of those signals.  Its value here is @{term 2}, since that is
  how far the completed points run without a gap, so every verdict at time-point @{term 3} is
  withheld even though the system has explicitly certified that time-point.  A settled SET loses
  nothing: it records all three, and the monitor answers at @{term 3} immediately.

  The trace below is that situation.  Time-point @{term 3} carries the fact
  @{text "user(0)"}; no @{text "server(0)"} occurs anywhere; and everything at time-points
  @{term 0}, @{term 1} and @{term 3} is settled.\<close>

lift_definition gap_trace :: "(Formula.name \<times> event_data list) rtrace" is
  "([({}, Some 0), ({}, Some 1), ({}, Some 2), ({(STR ''user'', [EInt 0])}, Some 3)],
    {q. snd q = 0 \<or> snd q = 1 \<or> snd q = (3 :: nat)})"
  by auto

lemma rsettled_gap_trace:
  "rsettled gap_trace = {q. snd q = 0 \<or> snd q = 1 \<or> snd q = 3}"
  by transfer simp

lemma r\<Gamma>_gap_trace_0 [simp]: "r\<Gamma> gap_trace 0 = {}"
  by transfer (simp add: nth_Cons')
lemma r\<Gamma>_gap_trace_1 [simp]: "r\<Gamma> gap_trace 1 = {}"
  by transfer (simp add: nth_Cons')
lemma r\<Gamma>_gap_trace_2 [simp]: "r\<Gamma> gap_trace 2 = {}"
  by transfer (simp add: nth_Cons')
lemma r\<Gamma>_gap_trace_3: "r\<Gamma> gap_trace 3 = {(STR ''user'', [EInt 0])}"
  by transfer (simp add: nth_Cons')

lemma tp_complete_gap_trace: "tp_complete gap_trace i \<longleftrightarrow> (i = 0 \<or> i = 1 \<or> i = 3)"
  unfolding tp_complete_def rsettled_gap_trace by simp

text \<open>The progress notion is the set of certified time-points, carried through the formula by the
  conditions of @{const tp_coherent}.  Nothing here mentions a valuation: this is progress at its
  coarsest useful granularity, one step finer than a watermark and no finer.\<close>

primrec D_gap :: "tra \<Rightarrow> nat set" where
  "D_gap (Pred r ts) = {0, 1, 3}"
| "D_gap (ExtendEq \<alpha> x t) = {}"
| "D_gap (FilterEq \<alpha> n t1 t2) = {}"
| "D_gap (Equality t1 t2) = {}"
| "D_gap (tra.Union \<alpha> \<beta>) = {}"
| "D_gap (Join \<alpha> \<beta>) = {}"
| "D_gap (AntiJoin \<alpha> \<beta>) = D_gap \<alpha> \<inter> D_gap \<beta>"
| "D_gap (Exists \<alpha>) = {}"
| "D_gap (Next I \<beta>) = {}"
| "D_gap (Prev I \<beta>) = {}"
| "D_gap (Since \<alpha> I \<beta>) = {}"
| "D_gap (Until \<alpha> I \<beta>) = {}"
| "D_gap (NegSince \<alpha> I \<beta>) = {}"
| "D_gap (NegUntil \<alpha> I \<beta>) = {}"

lemma tp_coherent_gap: "tp_coherent gap_trace D_gap"
  by (simp add: tp_coherent_def tp_complete_gap_trace)

theorem coherent_rt_gap: "coherent_rt gap_trace (tp_settled D_gap)"
  using tp_coherent_gap by (rule tp_coherent_coherent_rt)

text \<open>The verdict at the gapped time-point.  An @{const AntiJoin} consults the settled set only at
  the point it is reporting, so a certified time-point is exactly what it needs, and the gap at
  @{term 2} is irrelevant to it.\<close>

theorem gap_antijoin_verdict:
  assumes key: "the (m 0) = EInt 0"
  shows "ooomon_rt (tp_settled D_gap) gap_trace m 3 wit_fml"
proof (rule antijoin_verdict_pointwise)
  show "(STR ''user'', map (eval_trm m) [Formula.Var 0]) \<in> r\<Gamma> gap_trace 3"
    using key by (simp add: r\<Gamma>_gap_trace_3)
  show "(STR ''server'', map (eval_trm m) [Formula.Var 0]) \<notin> r\<Gamma> gap_trace 3"
    using key by (simp add: r\<Gamma>_gap_trace_3)
  show "(m, 3) \<in> tp_settled D_gap (Pred (STR ''server'') [Formula.Var 0])"
    by (simp add: tp_settled_def)
qed

text \<open>And the sense in which this is ahead of a watermark, stated as a theorem rather than as an
  observation about one number.  No prefix-shaped family that is coherent for this trace can
  settle anything at time-point @{term 3}: being downward closed, it would have to settle
  time-point @{term 2} as well, and the trace has not certified @{term 2}.  The verdict above is
  therefore unavailable to any watermark whatsoever, not merely to the one this trace induces.\<close>

theorem gap_tp_shaped: "tp_shaped (tp_settled D_gap)"
  unfolding tp_shaped_def by blast

text \<open>The containment of shapes is strict: the gap family is time-point shaped and not
  prefix shaped, because a prefix that reaches the certified time-point \<open>3\<close> would have to
  cover the uncertified time-point \<open>2\<close> on the way.\<close>

theorem gap_not_prefix_shaped: "\<not> prefix_shaped (tp_settled D_gap)"
proof
  assume "prefix_shaped (tp_settled D_gap)"
  then obtain n where n: "tp_settled D_gap (Pred (STR ''user'') [Formula.Var 0]) = {(v, i). i < n}"
    unfolding prefix_shaped_def by blast
  have "(Map.empty, 3) \<in> tp_settled D_gap (Pred (STR ''user'') [Formula.Var 0])"
    by (simp add: tp_settled_def)
  hence "3 < n" unfolding n by simp
  hence "(Map.empty, 2) \<in> tp_settled D_gap (Pred (STR ''user'') [Formula.Var 0])"
    unfolding n by simp
  thus False by (simp add: tp_settled_def)
qed

text \<open>And the strictness is not an artefact of the shape predicate: no prefix-shaped family
  whatsoever, coherent for this trace, settles ANY predicate verdict at the certified
  time-point \<open>3\<close>.  Downward closure would force a claim at time-point \<open>2\<close>, and the trace has
  not certified \<open>2\<close>.  The verdict of @{thm [source] gap_antijoin_verdict} is therefore
  unavailable to every watermark, not merely to the one this trace induces.\<close>

theorem prefix_blocked_at_gap:
  assumes coh: "coherent_rt gap_trace S"
      and pre: "prefix_shaped S"
  shows "(v, 3) \<notin> S (Pred r ts)"
proof
  assume el: "(v, 3) \<in> S (Pred r ts)"
  from pre obtain n where n: "S (Pred r ts) = {(v, i). i < n}"
    unfolding prefix_shaped_def by blast
  from el have "3 < n" unfolding n by simp
  hence m2: "(v, 2) \<in> S (Pred r ts)" unfolding n by simp
  have "((r, map (eval_trm v) ts), 2) \<in> rsettled gap_trace"
    by (rule coh_Pred_absent[OF coh m2]) simp
  thus False by (simp add: rsettled_gap_trace)
qed

theorem gap_since_blocked:
  assumes coh: "coherent_rt gap_trace S"
      and reach: "2 \<in> nreach_past gap_trace I 3"
      and mem: "(v, 3) \<in> S (Since \<alpha> I (Pred r ts))"
      and nr: "\<not> rdec gap_trace v 3 (Since \<alpha> I (Pred r ts))"
  shows False
proof -
  have "r\<tau> gap_trace 3 \<noteq> None \<and> r\<tau> gap_trace 2 \<noteq> None \<and>
        (v, 2) \<in> S (Pred r ts) \<and> (\<forall>k \<in> {2 <.. 3}. (v, k) \<in> S \<alpha>)"
    using coh mem reach nr by (rule coh_Since_absent)
  hence m2: "(v, 2) \<in> S (Pred r ts)" by simp
  have "((r, map (eval_trm v) ts), 2) \<in> rsettled gap_trace"
    by (rule coh_Pred_absent[OF coh m2]) simp
  thus False by (simp add: rsettled_gap_trace)
qed

text \<open>The gapped verdict is about something.  A completion of the gapped trace is constructed
  as for the per-key witness: the one fact at its one time-point, timestamps running as the
  indices, nothing else anywhere.  Soundness at the gapped trace therefore quantifies over a
  non-empty set of completions, and the verdict of @{thm [source] gap_antijoin_verdict} is true
  in all of them.\<close>

lemma r\<tau>_gap_trace_0 [simp]: "r\<tau> gap_trace 0 = Some 0"
  by transfer (simp add: nth_Cons')
lemma r\<tau>_gap_trace_1 [simp]: "r\<tau> gap_trace 1 = Some 1"
  by transfer (simp add: nth_Cons')
lemma r\<tau>_gap_trace_2 [simp]: "r\<tau> gap_trace 2 = Some 2"
  by transfer (simp add: nth_Cons')
lemma r\<tau>_gap_trace_3 [simp]: "r\<tau> gap_trace 3 = Some 3"
  by transfer (simp add: nth_Cons')
lemma r\<tau>_gap_trace_ge [simp]: "4 \<le> i \<Longrightarrow> r\<tau> gap_trace i = None"
  by transfer simp
lemma r\<Gamma>_gap_trace_ge [simp]: "4 \<le> i \<Longrightarrow> r\<Gamma> gap_trace i = {}"
  by transfer simp

lift_definition gap_sigma :: "(Formula.name \<times> event_data list) trace" is
  "smap (\<lambda>i. (if i = 3 then {(STR ''user'', [EInt 0])} else {}, i)) nats"
  by (auto simp: stream.map_comp stream.map_ident cong: stream.map_cong)

lemma \<Gamma>_gap_sigma: "\<Gamma> gap_sigma i = (if i = 3 then {(STR ''user'', [EInt 0])} else {})"
  by transfer simp

lemma \<tau>_gap_sigma: "\<tau> gap_sigma i = i"
  by transfer simp

theorem rembed_gap_sigma: "rembed gap_trace gap_sigma"
  unfolding rembed_def
proof (rule allI)
  fix i :: nat
  have "i = 0 \<or> i = 1 \<or> i = 2 \<or> i = 3 \<or> 4 \<le> i" by presburger
  thus "(case r\<tau> gap_trace i of None \<Rightarrow> True | Some t \<Rightarrow> t = \<tau> gap_sigma i) \<and>
        r\<Gamma> gap_trace i \<subseteq> \<Gamma> gap_sigma i \<and>
        (\<forall>x. (x, i) \<in> rsettled gap_trace \<longrightarrow> x \<in> \<Gamma> gap_sigma i \<longrightarrow> x \<in> r\<Gamma> gap_trace i)"
    by (elim disjE)
       (auto simp: \<tau>_gap_sigma \<Gamma>_gap_sigma rsettled_gap_trace r\<Gamma>_gap_trace_3
             simp del: One_nat_def)
qed

corollary gap_verdict_true:
  assumes key: "the (m 0) = EInt 0" and ag: "env_agree (FV_tra wit_fml) m v"
  shows "ooosat gap_sigma v 3 wit_fml"
proof -
  have "ooomon_rt (tp_settled D_gap) gap_trace m 3 wit_fml"
    using key by (rule gap_antijoin_verdict)
  thus ?thesis using rembed_gap_sigma coherent_rt_gap ag by (rule ooomon_rt_sound)
qed



section \<open>Example: a per-key witness\<close>
text \<open>The witness trace, and the motivating example made concrete.  One time-point with a known
  timestamp holds a single fact, @{text "user(0)"}.  Its settled set contains that fact AND
  @{text "server(0)"}, which is NOT present: the trace declares that no server for user
  @{text 0} will arrive.  It declares nothing about @{text "server(1)"}, and the time-point is
  not complete.

  This is the claim the preceding development cannot make.  A watermark settles a time-point
  wholesale, so to license the same conclusion it would have to declare @{text "server(1)"},
  @{text "server(2)"} and every other instance settled as well.\<close>

lift_definition wit_trace :: "(Formula.name \<times> event_data list) rtrace" is
  "([({(STR ''user'', [EInt 0])}, Some 0)],
    {((STR ''user'', [EInt 0]), 0), ((STR ''server'', [EInt 0]), 0)})"
  by auto

lemma rsettled_wit_trace:
  "rsettled wit_trace = {((STR ''user'', [EInt 0]), 0), ((STR ''server'', [EInt 0]), 0)}"
  by transfer simp

lemma r\<Gamma>_wit_trace: "r\<Gamma> wit_trace i = (if i = 0 then {(STR ''user'', [EInt 0])} else {})"
  by transfer auto

text \<open>Settledness is per-key here, and that is the whole point: one instance of
  @{text server} is decided while another at the same time-point is not.\<close>

lemma wit_trace_settles_one_key:
  "((STR ''server'', [EInt 0]), 0) \<in> rsettled wit_trace \<and>
   ((STR ''server'', [EInt 1]), 0) \<notin> rsettled wit_trace"
  by (simp add: rsettled_wit_trace)

text \<open>The witness family.  An atom is settled at time-point @{term 0} for exactly those
  valuations under which its argument evaluates to the one decided key, and an @{const AntiJoin}
  is settled where both its arguments are, which is what coherence asks of it.  Everywhere else
  the family claims nothing.\<close>

primrec wit_S :: "tra \<Rightarrow> ((nat \<rightharpoonup> event_data) \<times> nat) set" where
  "wit_S (Pred r ts) =
     {(v, i). i = 0 \<and> (r = STR ''user'' \<or> r = STR ''server'') \<and> map (eval_trm v) ts = [EInt 0]}"
| "wit_S (ExtendEq \<alpha> x t) = {}"
| "wit_S (FilterEq \<alpha> n t1 t2) = {}"
| "wit_S (Equality t1 t2) = {}"
| "wit_S (tra.Union \<alpha> \<beta>) = {}"
| "wit_S (Join \<alpha> \<beta>) = {}"
| "wit_S (AntiJoin \<alpha> \<beta>) = wit_S \<alpha> \<inter> wit_S \<beta>"
| "wit_S (Exists \<alpha>) = {}"
| "wit_S (Next I \<beta>) = {}"
| "wit_S (Prev I \<beta>) = {}"
| "wit_S (Since \<alpha> I \<beta>) = {}"
| "wit_S (Until \<alpha> I \<beta>) = {}"
| "wit_S (NegSince \<alpha> I \<beta>) = {}"
| "wit_S (NegUntil \<alpha> I \<beta>) = {}"

lemma coherent_rt_wit: "coherent_rt wit_trace wit_S"
  unfolding coherent_rt_def rsettled_wit_trace by auto

lemma wit_S_fml: "wit_S wit_fml = {(v, i). i = 0 \<and> the (v 0) = EInt 0}"
  by auto

text \<open>The verdict.  At the one decided key the monitor reports the @{const AntiJoin}: the
  positive conjunct holds because @{text "user(0)"} is present, the negative one because
  @{text "server(0)"} is absent, and the guard because @{text "server(0)"} is settled.  This is
  a verdict at a time-point no watermark has reached, licensed by a claim about a single key.\<close>

theorem wit_antijoin_verdict:
  assumes key: "the (m 0) = EInt 0"
  shows "ooomon_rt wit_S wit_trace m 0 wit_fml"
proof (rule antijoin_verdict_pointwise)
  show "(STR ''user'', map (eval_trm m) [Formula.Var 0]) \<in> r\<Gamma> wit_trace 0"
    using key by (simp add: r\<Gamma>_wit_trace)
  show "(STR ''server'', map (eval_trm m) [Formula.Var 0]) \<notin> r\<Gamma> wit_trace 0"
    using key by (simp add: r\<Gamma>_wit_trace)
  show "(m, 0) \<in> wit_S (Pred (STR ''server'') [Formula.Var 0])" using key by simp
qed

text \<open>And the separation, stated at that same formula.  The family holds some valuations at
  time-point @{term 0} and not others, which no set of the form @{term "{(v, i). i < n}"} does:
  such a set holds either every valuation at a time-point or none.  The argument is the
  two-case one, @{term "n = 0"} refuted by a valuation the family does hold and @{term "n > 0"}
  by one it does not.\<close>

theorem wit_S_not_tp_shaped: "\<not> tp_shaped wit_S"
proof
  assume "tp_shaped wit_S"
  hence ind: "\<forall>\<alpha> v v' i. (v, i) \<in> wit_S \<alpha> \<longrightarrow> (v', i) \<in> wit_S \<alpha>"
    by (simp add: tp_shaped_iff)
  have "((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 0) \<in> wit_S wit_fml"
    by (simp add: wit_S_fml)
  hence "((\<lambda>_. Some (EInt 1)) :: nat \<rightharpoonup> event_data, 0) \<in> wit_S wit_fml"
    using ind by blast
  thus False by (simp add: wit_S_fml)
qed

section \<open>Example: completions of the per-key witness\<close>
text \<open>Both legs of the correctness theorem are stated against an arbitrary completion
  @{term \<sigma>}, and neither says that a completion exists.  Nothing in the preceding development
  ever builds one either: every statement about a trace is universally quantified over the
  complete traces embedding it.  For the monitor that is reasonable, since its input comes from
  a system that is producing some real behaviour.  For the witness above it is not, because a
  refined trace with NO completion would satisfy the soundness statement vacuously and the
  verdict would mean nothing.

  So the witness is completed here, explicitly.  Note which direction of @{const rembed} does
  the work: presence is only @{term "r\<Gamma> \<pi> i \<subseteq> \<Gamma> \<sigma> i"}, so a completion may hold facts the
  trace does not; but @{text "server(0)"} is SETTLED, so no completion may hold it.  The
  completion is forced to omit it, which is precisely the negative information the verdict
  rests on.\<close>

lemma r\<tau>_wit_trace: "r\<tau> wit_trace i = (if i = 0 then Some 0 else None)"
  by transfer auto

lift_definition wit_sigma :: "(Formula.name \<times> event_data list) trace" is
  "smap (\<lambda>i. ({(STR ''user'', [EInt 0])}, i)) nats"
  by (auto simp: stream.map_comp stream.map_ident cong: stream.map_cong)

lemma \<Gamma>_wit_sigma: "\<Gamma> wit_sigma i = {(STR ''user'', [EInt 0])}"
  by transfer simp

lemma \<tau>_wit_sigma_0: "\<tau> wit_sigma 0 = 0"
  by transfer simp

theorem rembed_wit_sigma: "rembed wit_trace wit_sigma"
  unfolding rembed_def
  by (auto simp: r\<tau>_wit_trace r\<Gamma>_wit_trace rsettled_wit_trace \<Gamma>_wit_sigma \<tau>_wit_sigma_0
           split: option.splits if_splits)

text \<open>The payoff.  Soundness applies to the witness, so the verdict licensed by a claim about a
  single key is true in EVERY completion of the trace, and the previous theorem exhibits one, so
  the statement is not vacuous.  This is the whole argument of the section in two lines: per-key
  progress licensed a verdict, at a time-point no watermark had reached, and the verdict is
  correct.\<close>

corollary wit_verdict_true:
  assumes emb: "rembed wit_trace \<sigma>" and key: "the (m 0) = EInt 0"
      and ag: "env_agree (FV_tra wit_fml) m v"
  shows "ooosat \<sigma> v 0 wit_fml"
proof -
  have "ooomon_rt wit_S wit_trace m 0 wit_fml" using key by (rule wit_antijoin_verdict)
  thus ?thesis using emb coherent_rt_wit ag by (rule ooomon_rt_sound)
qed

corollary wit_verdict_true_somewhere:
  assumes key: "the (m 0) = EInt 0" and ag: "env_agree (FV_tra wit_fml) m v"
  shows "ooosat wit_sigma v 0 wit_fml"
  using rembed_wit_sigma key ag by (rule wit_verdict_true)

text \<open>Completeness is conditional on @{term "(m, i) \<in> S \<alpha>"}, and so far nothing shows that the
  condition is needed.  It is.  A second completion of the SAME trace holds a second user, which
  @{const rembed} permits because presence is one-directional: a trace never invents a fact, but
  a completion may carry facts the trace has not heard of.  At that second user the formula is
  satisfied, every other hypothesis of the completeness theorem holds, and the monitor is
  silent.

  This is the sharp form of the claim, and it is the chapter's thesis rather than a caveat.  The
  monitor is silent exactly where progress has not been claimed, and its silence there is
  correct: for all the trace knows, @{text "server(1)"} is still coming.\<close>



section \<open>Example: the prefix rung, inhabited\<close>

text \<open>The coarsest corner of the lattice, exhibited as an instance rather than recalled as
  history: a trace whose single time-point is COMPLETE, and a prefix-shaped coherent family
  earning a verdict on it.  The family's bound is per formula, as
  @{const prefix_shaped} permits: one at the atoms, zero everywhere else, which is also the
  only choice available, since a right-unbounded @{const Until} admits no settled verdicts
  under any coherent family.\<close>

lift_definition prefix_trace :: "(Formula.name \<times> event_data list) rtrace" is
  "([({(STR ''user'', [EInt 0])}, Some 0)], {q. snd q = 0})"
  by auto

lemma rsettled_prefix_trace: "rsettled prefix_trace = {q. snd q = 0}"
  by transfer simp

lemma r\<Gamma>_prefix_trace_0: "r\<Gamma> prefix_trace 0 = {(STR ''user'', [EInt 0])}"
  by transfer simp

lemma r\<Gamma>_prefix_trace_ge: "1 \<le> i \<Longrightarrow> r\<Gamma> prefix_trace i = {}"
  by transfer simp

lemma r\<tau>_prefix_trace_0: "r\<tau> prefix_trace 0 = Some 0"
  by transfer simp

lemma r\<tau>_prefix_trace_ge: "1 \<le> i \<Longrightarrow> r\<tau> prefix_trace i = None"
  by transfer simp

text \<open>Every event at the one time-point is settled, so the time-point is complete in the sense
  of Chapter 2, which is exactly the situation the prefix notion describes.\<close>

lemma tp_complete_prefix_trace: "tp_complete prefix_trace 0"
  unfolding tp_complete_def by (simp add: rsettled_prefix_trace)

primrec prefix_S :: "tra \<Rightarrow> ((nat \<rightharpoonup> event_data) \<times> nat) set" where
  "prefix_S (Pred r ts) = {(v, i). i < 1}"
| "prefix_S (ExtendEq \<alpha> x t) = {}"
| "prefix_S (FilterEq \<alpha> n t1 t2) = {}"
| "prefix_S (Equality t1 t2) = {}"
| "prefix_S (tra.Union \<alpha> \<beta>) = {}"
| "prefix_S (Join \<alpha> \<beta>) = {}"
| "prefix_S (AntiJoin \<alpha> \<beta>) = {}"
| "prefix_S (Exists \<alpha>) = {}"
| "prefix_S (Next I \<beta>) = {}"
| "prefix_S (Prev I \<beta>) = {}"
| "prefix_S (Since \<alpha> I \<beta>) = {}"
| "prefix_S (Until \<alpha> I \<beta>) = {}"
| "prefix_S (NegSince \<alpha> I \<beta>) = {}"
| "prefix_S (NegUntil \<alpha> I \<beta>) = {}"

theorem prefix_S_prefix_shaped: "prefix_shaped prefix_S"
  unfolding prefix_shaped_def
proof (rule allI)
  fix \<alpha> show "\<exists>n. prefix_S \<alpha> = {(v, i). i < n}"
  proof (cases \<alpha>)
    case (Pred r ts) thus ?thesis by (intro exI[of _ 1]) simp
  qed (auto intro!: exI[of _ 0])
qed

theorem coherent_rt_prefixS: "coherent_rt prefix_trace prefix_S"
  unfolding coherent_rt_def rsettled_prefix_trace by auto

text \<open>The verdict the corner earns: at the complete time-point the anti-join fires, exactly as
  the traditional model promises below its bound.\<close>

theorem prefix_verdict:
  assumes key: "the (m 0) = EInt 0"
  shows "ooomon_rt prefix_S prefix_trace m 0 wit_fml"
proof (rule antijoin_verdict_pointwise)
  show "(STR ''user'', map (eval_trm m) [Formula.Var 0]) \<in> r\<Gamma> prefix_trace 0"
    using key by (simp add: r\<Gamma>_prefix_trace_0)
  show "(STR ''server'', map (eval_trm m) [Formula.Var 0]) \<notin> r\<Gamma> prefix_trace 0"
    using key by (simp add: r\<Gamma>_prefix_trace_0)
  show "(m, 0) \<in> prefix_S (Pred (STR ''server'') [Formula.Var 0])" by simp
qed

text \<open>And the corner is realisable: the completion of the per-key witness completes this trace
  too, so the verdict is true in a constructed completion and nothing here is vacuous.\<close>

theorem rembed_prefix_sigma: "rembed prefix_trace wit_sigma"
  unfolding rembed_def
proof (rule allI)
  fix i :: nat
  have "i = 0 \<or> 1 \<le> i" by arith
  thus "(case r\<tau> prefix_trace i of None \<Rightarrow> True | Some t \<Rightarrow> t = \<tau> wit_sigma i) \<and>
        r\<Gamma> prefix_trace i \<subseteq> \<Gamma> wit_sigma i \<and>
        (\<forall>x. (x, i) \<in> rsettled prefix_trace \<longrightarrow> x \<in> \<Gamma> wit_sigma i \<longrightarrow> x \<in> r\<Gamma> prefix_trace i)"
    by (elim disjE)
       (auto simp: r\<tau>_prefix_trace_0 r\<tau>_prefix_trace_ge r\<Gamma>_prefix_trace_0 r\<Gamma>_prefix_trace_ge
                   rsettled_prefix_trace \<Gamma>_wit_sigma \<tau>_wit_sigma_0
             simp del: One_nat_def)
qed

corollary prefix_verdict_true:
  assumes key: "the (m 0) = EInt 0" and ag: "env_agree (FV_tra wit_fml) m v"
  shows "ooosat wit_sigma v 0 wit_fml"
proof -
  have "ooomon_rt prefix_S prefix_trace m 0 wit_fml"
    using key by (rule prefix_verdict)
  thus ?thesis using rembed_prefix_sigma coherent_rt_prefixS ag by (rule ooomon_rt_sound)
qed


section \<open>Example: the per-predicate rung\<close>

text \<open>Between the time-point granule and the per-key witness sits a granule that splits the
  alphabet: a family may settle one predicate at a time-point while leaving another open there,
  without yet distinguishing keys.  A family is ATOM UNIFORM when it cannot do this, settling
  every atom of the alphabet at a time-point together or none, and the example of this section
  is a trace whose progress lives exactly one step below that corner.\<close>

definition atom_uniform :: "event_data settled \<Rightarrow> bool" where
  "atom_uniform S \<longleftrightarrow>
     (\<forall>p ts q us v w i. ((v, i) \<in> S (Pred p ts)) = ((w, i) \<in> S (Pred q us)))"

text \<open>A single time-point holding @{text "user(0)"}, whose settled set is the FULL server
  cylinder at that point: every instance of @{text server} is decided outright, while the
  @{text user} atom, present but never settled, remains open, so the trace separates
  predicates rather than time-points or keys.\<close>

lift_definition pred_trace :: "(Formula.name \<times> event_data list) rtrace" is
  "([({(STR ''user'', [EInt 0])}, Some 0)],
    {q. \<exists>vs. q = ((STR ''server'', vs), 0)})"
  by auto

text \<open>The accessors, read off the representation one index at a time.\<close>

lemma rsettled_pred_trace:
  "rsettled pred_trace = {q. \<exists>vs. q = ((STR ''server'', vs), 0)}"
  by transfer simp

lemma r\<Gamma>_pred_trace_0: "r\<Gamma> pred_trace 0 = {(STR ''user'', [EInt 0])}"
  by transfer simp

lemma r\<Gamma>_pred_trace_ge: "1 \<le> i \<Longrightarrow> r\<Gamma> pred_trace i = {}"
  by transfer simp

lemma r\<tau>_pred_trace_0: "r\<tau> pred_trace 0 = Some 0"
  by transfer simp

lemma known_pred_trace_0 [simp]: "known pred_trace 0"
  unfolding known_def using r\<tau>_pred_trace_0 by blast

lemma r\<tau>_pred_trace_ge: "1 \<le> i \<Longrightarrow> r\<tau> pred_trace i = None"
  by transfer simp

text \<open>Settledness is per-predicate here, and that is the whole point: every instance of
  @{text server} at the one time-point is decided, and the one @{text user} instance that
  actually occurred is not.\<close>

lemma pred_trace_settles_the_atom:
  "(\<forall>vs. ((STR ''server'', vs), 0) \<in> rsettled pred_trace) \<and>
   ((STR ''user'', [EInt 0]), 0) \<notin> rsettled pred_trace"
  by (simp add: rsettled_pred_trace)

text \<open>The per-predicate progress notion: the @{text server} atom is settled at time-point
  @{term 0} whatever its arguments, and no other constructor claims anything.  Coherence must
  be established directly, because the bridging route through @{const tp_coherent} is NOT
  available here: its @{const Pred} clause asks for a complete time-point, and the
  @{text user} atom is deliberately left unsettled; the direct @{const Pred} obligation holds
  because the full server cylinder is settled in the trace.\<close>

primrec D_pred :: "tra \<Rightarrow> nat set" where
  "D_pred (Pred r ts) = (if r = STR ''server'' then {0} else {})"
| "D_pred (ExtendEq \<alpha> x t) = {}"
| "D_pred (FilterEq \<alpha> n t1 t2) = {}"
| "D_pred (Equality t1 t2) = {}"
| "D_pred (tra.Union \<alpha> \<beta>) = {}"
| "D_pred (Join \<alpha> \<beta>) = {}"
| "D_pred (AntiJoin \<alpha> \<beta>) = {}"
| "D_pred (Exists \<alpha>) = {}"
| "D_pred (Next I \<beta>) = {}"
| "D_pred (Prev I \<beta>) = {}"
| "D_pred (Since \<alpha> I \<beta>) = {}"
| "D_pred (Until \<alpha> I \<beta>) = {}"
| "D_pred (NegSince \<alpha> I \<beta>) = {}"
| "D_pred (NegUntil \<alpha> I \<beta>) = {}"

theorem coherent_rt_pred: "coherent_rt pred_trace (tp_settled D_pred)"
  unfolding coherent_rt_def tp_settled_def rsettled_pred_trace
  by (auto split: if_splits)

text \<open>The verdict at the alphabet-split time-point: the positive conjunct holds because
  @{text "user(0)"} is present, the negative one because @{text "server(0)"} is absent, and
  the guard because the whole @{text server} atom is settled, so no watermark and no complete
  time-point was ever needed.\<close>

theorem pred_verdict:
  assumes key: "the (m 0) = EInt 0"
  shows "ooomon_rt (tp_settled D_pred) pred_trace m 0 wit_fml"
proof (rule antijoin_verdict_pointwise)
  show "(STR ''user'', map (eval_trm m) [Formula.Var 0]) \<in> r\<Gamma> pred_trace 0"
    using key by (simp add: r\<Gamma>_pred_trace_0)
  show "(STR ''server'', map (eval_trm m) [Formula.Var 0]) \<notin> r\<Gamma> pred_trace 0"
    using key by (simp add: r\<Gamma>_pred_trace_0)
  show "(m, 0) \<in> tp_settled D_pred (Pred (STR ''server'') [Formula.Var 0])"
    by (simp add: tp_settled_def)
qed

text \<open>The family is time-point shaped, since it is induced by @{const D_pred} and mentions no
  valuation.\<close>

theorem pred_tp_shaped: "tp_shaped (tp_settled D_pred)"
  unfolding tp_shaped_def by blast

text \<open>But it is not atom uniform: the @{text server} atom is settled at time-point @{term 0}
  and the @{text user} atom is not, so the per-predicate granule sits strictly below the
  alphabet-uniform corner.\<close>

theorem pred_not_atom_uniform: "\<not> atom_uniform (tp_settled D_pred)"
proof
  assume "atom_uniform (tp_settled D_pred)"
  hence "((Map.empty :: nat \<rightharpoonup> event_data, 0)
            \<in> tp_settled D_pred (Pred (STR ''server'') [Formula.Var 0]))
       = ((Map.empty :: nat \<rightharpoonup> event_data, 0)
            \<in> tp_settled D_pred (Pred (STR ''user'') [Formula.Var 0]))"
    unfolding atom_uniform_def by blast
  thus False by (simp add: tp_settled_def)
qed

text \<open>The general form of the block, for an arbitrary trace and family: a single unsettled
  instance ANYWHERE in the alphabet at a time-point empties every atom there for an
  atom-uniform coherent family, because uniformity carries any claim across to the atom with
  the gap and @{thm [source] coh_Pred} cashes it against the trace.\<close>

lemma atom_uniform_one_gap_blocks:
  assumes coh: "coherent_rt \<pi> S"
      and uni: "atom_uniform S"
      and gap: "((q, map (eval_trm w) us), i) \<notin> rsettled \<pi>"
      and ab: "(q, map (eval_trm w) us) \<notin> r\<Gamma> \<pi> i"
  shows "(v, i) \<notin> S (Pred r ts)"
proof
  assume "(v, i) \<in> S (Pred r ts)"
  hence "(w, i) \<in> S (Pred q us)" using uni unfolding atom_uniform_def by blast
  hence "((q, map (eval_trm w) us), i) \<in> rsettled \<pi>"
    by (rule coh_Pred_absent[OF coh _ ab])
  with gap show False by simp
qed

text \<open>So the strictness is not an artefact of one family: on this trace no coherent
  atom-uniform family settles ANYTHING at the @{text server} atom, since the trace has settled
  no @{text user} instance at all.\<close>

theorem atom_uniform_blocked:
  assumes coh: "coherent_rt pred_trace S"
      and uni: "atom_uniform S"
  shows "(v, 0) \<notin> S (Pred (STR ''server'') [Formula.Var 0])"
  by (rule atom_uniform_one_gap_blocks[OF coh uni,
        where q = "STR ''user''" and us = "[Formula.Var 0]"
          and w = "(\<lambda>_. Some (EInt 1)) :: nat \<rightharpoonup> event_data"])
     (simp_all add: rsettled_pred_trace r\<Gamma>_pred_trace_0)

text \<open>Hence the verdict above is unreachable for every coherent atom-uniform family: the
  @{const AntiJoin} clause of @{const ooomon_rt} demands the settledness of its negative
  argument as its gate conjunct, and that is exactly the membership just refuted.\<close>

corollary atom_uniform_no_verdict:
  assumes coh: "coherent_rt pred_trace S"
      and uni: "atom_uniform S"
  shows "\<not> ooomon_rt S pred_trace m 0 wit_fml"
proof
  assume "ooomon_rt S pred_trace m 0 wit_fml"
  hence "(m, 0) \<in> S (Pred (STR ''server'') [Formula.Var 0])" by simp
  thus False using atom_uniform_blocked[OF coh uni] by blast
qed

text \<open>The completion of the per-key witness also completes this trace: presence asks only for
  the @{text user} fact, which every time-point of @{const wit_sigma} holds, and the
  settledness conjunct is vacuous because no @{text server} fact ever occurs in
  @{const wit_sigma}, so the per-predicate verdict is about a non-empty set of completions.\<close>

theorem rembed_pred_sigma: "rembed pred_trace wit_sigma"
  unfolding rembed_def
proof (rule allI)
  fix i :: nat
  have "i = 0 \<or> 1 \<le> i" by arith
  thus "(case r\<tau> pred_trace i of None \<Rightarrow> True | Some t \<Rightarrow> t = \<tau> wit_sigma i) \<and>
        r\<Gamma> pred_trace i \<subseteq> \<Gamma> wit_sigma i \<and>
        (\<forall>x. (x, i) \<in> rsettled pred_trace \<longrightarrow> x \<in> \<Gamma> wit_sigma i \<longrightarrow> x \<in> r\<Gamma> pred_trace i)"
    by (elim disjE)
       (auto simp: r\<tau>_pred_trace_0 r\<tau>_pred_trace_ge r\<Gamma>_pred_trace_0 r\<Gamma>_pred_trace_ge
                   rsettled_pred_trace \<Gamma>_wit_sigma \<tau>_wit_sigma_0
             simp del: One_nat_def)
qed

text \<open>The payoff, as before: soundness applies to the per-predicate family, so the verdict
  licensed by settling one atom of the alphabet is true in the exhibited completion.\<close>

corollary pred_verdict_true:
  assumes key: "the (m 0) = EInt 0" and ag: "env_agree (FV_tra wit_fml) m v"
  shows "ooosat wit_sigma v 0 wit_fml"
proof -
  have "ooomon_rt (tp_settled D_pred) pred_trace m 0 wit_fml"
    using key by (rule pred_verdict)
  thus ?thesis using rembed_pred_sigma coherent_rt_pred ag by (rule ooomon_rt_sound)
qed

section \<open>Why the witness range cannot be relativised\<close>

text \<open>@{const Until} and @{const Since} were relativised: their coherence conditions quantify not
  over every candidate witness but over the ones the trace cannot rule out, @{const nreach} and
  @{const nreach_past}, each justified by a witness lemma.  @{const Exists} was not, and it is
  worth being precise about why, because the obvious reason is wrong.

  The obvious reason would be that a trace cannot exclude a value at all, since presence in
  @{const rembed} is only an inclusion and a completion may carry facts the trace has never heard
  of.  That is false, and the whole preceding section depends on its being false: settledness is
  two-directional by @{thm [source] rsettled_iff}, so a fact that is settled and absent from the
  trace is absent from EVERY completion, which is exactly what licenses
  @{thm [source] wit_antijoin_verdict}.  A trace can rule out values, and the relativised set
  @{term "{z. ((P, [z]), i) \<notin> rsettled \<pi>} \<union> {z. (P, [z]) \<in> r\<Gamma> \<pi> i}"} really is smaller than
  everything.

  The real reason is that any such set collapses.  Whatever candidate family is chosen, if it has
  the witness property that makes it sound, then relativising to it demands exactly what
  quantifying over all values demanded.  The mechanism is that the two requirements pull in
  opposite directions: soundness forces the candidate set to contain every value the trace has
  NOT settled, while the coherence condition demands settledness at every value in it.  The only
  values a sound candidate set may omit are the ones already settled, at which the obligation was
  free.  Relativisation removes exactly the obligations that cost nothing.\<close>

text \<open>The collapse.  @{term Z} is an arbitrary candidate set; @{term wit} is the witness property
  that any sound relativisation must have, in the shape of @{thm [source] nreach_witness}; and
  @{term rel} is the relativised coherence condition at one point.  The conclusion is the
  unrelativised demand.  Note that no property of @{term Z} beyond soundness is used, so this
  applies in particular to the semantically optimal choice.\<close>

theorem exists_relativisation_collapses:
  fixes Z :: "event_data set" and vs :: "event_data list"
  assumes coh: "coherent_rt \<pi> S"
      and emb: "rembed \<pi> \<sigma>"
      and wit: "\<And>\<sigma>' z. rembed \<pi> \<sigma>' \<Longrightarrow> ooosat \<sigma>' (z # vs) i (Pred P [Formula.Var 0]) \<Longrightarrow> z \<in> Z"
      and rel: "\<And>z. z \<in> Z \<Longrightarrow> (case_nat (Some z) m, i) \<in> S (Pred P [Formula.Var 0])"
      and ab: "(P, [z]) \<notin> r\<Gamma> \<pi> i"
  shows "((P, [z]), i) \<in> rsettled \<pi>"
proof (rule ccontr)
  assume ns: "((P, [z]), i) \<notin> rsettled \<pi>"
  have emb': "rembed \<pi> (add_fact (P, [z]) i \<sigma>)" using emb ns by (rule rembed_add_fact)
  have sat: "ooosat (add_fact (P, [z]) i \<sigma>) (z # vs) i (Pred P [Formula.Var 0])"
    unfolding ooosat_def by (simp add: \<Gamma>_add_fact)
  have "z \<in> Z" using emb' sat by (rule wit)
  hence mem2: "(case_nat (Some z) m, i) \<in> S (Pred P [Formula.Var 0])" by (rule rel)
  have "((P, map (eval_trm (case_nat (Some z) m)) [Formula.Var 0]), i) \<in> rsettled \<pi>"
    by (rule coh_Pred_absent[OF coh mem2]) (simp add: ab)
  hence "((P, [z]), i) \<in> rsettled \<pi>" by simp
  with ns show False by simp
qed

section \<open>What a quantifier demands, in general\<close>

text \<open>The witnesses below and above are existence claims, and a witness is the right form for
  those: to show that a granularity is attainable one exhibits a trace attaining it.  The claims
  ABOUT quantification are not existence claims, and they are stated here for an arbitrary trace,
  an arbitrary coherent family, an arbitrary predicate and an arbitrary argument list, so that
  nothing in the argument depends on the particular example.

  The first says what settling an existential costs.  It is not the relation, and it is not the
  time-point: it is the IMAGE of the argument list under the quantified variable.  For a unary
  atom whose argument is the bound variable that image is the whole relation, which is the worst
  case; for a binary atom with one free argument it is a slice; and if the bound variable does not
  reach the argument list at all it is a single fact.\<close>

lemma exists_demands_image:
  assumes coh: "coherent_rt \<pi> S" and mem: "(v, i) \<in> S (Exists (Pred r ts))"
      and ab: "(r, map (eval_trm (case_nat (Some z) v)) ts) \<notin> r\<Gamma> \<pi> i"
      and nr: "\<not> rdec \<pi> v i (Exists (Pred r ts))"
  shows "((r, map (eval_trm (case_nat (Some z) v)) ts), i) \<in> rsettled \<pi>"
proof -
  have m2: "(case_nat (Some z) v, i) \<in> S (Pred r ts)"
    by (rule coh_Exists_absent[OF coh mem nr])
  show ?thesis by (rule coh_Pred_absent[OF coh m2 ab])
qed

text \<open>Contrapositively, one gap in that image is enough to block the existential outright.  This
  is the general form of the observation that a per-key family settles an open formula and
  nothing under its closure: a family that has decided one instantiation and not the others
  cannot settle the quantified formula, whatever else it settles.\<close>

theorem exists_needs_full_range:
  assumes coh: "coherent_rt \<pi> S"
      and miss: "((r, map (eval_trm (case_nat (Some z) v)) ts), i) \<notin> rsettled \<pi>"
      and ab: "(r, map (eval_trm (case_nat (Some z) v)) ts) \<notin> r\<Gamma> \<pi> i"
      and nr: "\<not> rdec \<pi> v i (Exists (Pred r ts))"
  shows "(v, i) \<notin> S (Exists (Pred r ts))"
proof
  assume m: "(v, i) \<in> S (Exists (Pred r ts))"
  have "((r, map (eval_trm (case_nat (Some z) v)) ts), i) \<in> rsettled \<pi>"
    by (rule exists_demands_image[OF coh m ab nr])
  with miss show False by simp
qed

text \<open>And the general form of the necessity result.  Earlier this was shown by exhibiting a second
  completion of one particular trace; with @{const add_fact} available it holds of every trace at
  once.  If a fact is neither held nor settled, then some completion satisfies the corresponding
  atom there while the monitor does not report it, so no strengthening of the family alone could
  make the monitor complete at that point.  Note the third conclusion holds for EVERY family,
  since the atom case of @{const ooomon_rt} does not consult one.\<close>

theorem unsettled_absent_blocks_completeness:
  assumes emb: "rembed \<pi> \<sigma>"
      and ns: "((r, [z]), i) \<notin> rsettled \<pi>"
      and ab: "(r, [z]) \<notin> r\<Gamma> \<pi> i"
  shows "rembed \<pi> (add_fact (r, [z]) i \<sigma>)"
    and "ooosat (add_fact (r, [z]) i \<sigma>) (z # vs) i (Pred r [Formula.Var 0])"
    and "\<not> ooomon_rt S \<pi> (case_nat (Some z) m) i (Pred r [Formula.Var 0])"
proof -
  show "rembed \<pi> (add_fact (r, [z]) i \<sigma>)" using emb ns by (rule rembed_add_fact)
  show "ooosat (add_fact (r, [z]) i \<sigma>) (z # vs) i (Pred r [Formula.Var 0])"
    unfolding ooosat_def by (simp add: \<Gamma>_add_fact)
  show "\<not> ooomon_rt S \<pi> (case_nat (Some z) m) i (Pred r [Formula.Var 0])"
    using ab by simp
qed

text \<open>The same, one constructor further out, which is the shape the motivating example takes.
  Settling an existentially closed anti-join requires the guard relation settled across the whole
  range of the quantified variable; a family that has decided one instantiation cannot settle it.\<close>

theorem exists_antijoin_needs_full_range:
  assumes coh: "coherent_rt \<pi> S"
      and miss: "((r', map (eval_trm (case_nat (Some z) v)) ts'), i) \<notin> rsettled \<pi>"
      and ab: "(r', map (eval_trm (case_nat (Some z) v)) ts') \<notin> r\<Gamma> \<pi> i"
  shows "(v, i) \<notin> S (Exists (AntiJoin (Pred r ts) (Pred r' ts')))"
proof
  assume m: "(v, i) \<in> S (Exists (AntiJoin (Pred r ts) (Pred r' ts')))"
  have nr: "\<not> rdec \<pi> v i (Exists (AntiJoin (Pred r ts) (Pred r' ts')))"
    by (simp add: rdec_def)
  have m1: "(case_nat (Some z) v, i) \<in> S (AntiJoin (Pred r ts) (Pred r' ts'))"
    by (rule coh_Exists_absent[OF coh m nr])
  have m2: "(case_nat (Some z) v, i) \<in> S (Pred r' ts')"
  proof -
    have "(case_nat (Some z) v, i) \<in> S (Pred r ts) \<and>
          (case_nat (Some z) v, i) \<in> S (Pred r' ts')"
      by (rule coh_AntiJoin_absent[OF coh m1]) (simp add: ab)
    thus ?thesis by simp
  qed
  have "((r', map (eval_trm (case_nat (Some z) v)) ts'), i) \<in> rsettled \<pi>"
    by (rule coh_Pred_absent[OF coh m2 ab])
  with miss show False by simp
qed

section \<open>Example: a witness under a quantifier\<close>
text \<open>The per-key witness of the earlier section settles a single fact, and
  thm [source] wit_exists_closure_unsettled shows that this is not enough to settle anything
  under a quantifier.  What is enough is a SLICE: all the facts a quantified variable can range
  over, at one time-point, for one value of the free variable.  That is strictly more than one
  key and strictly less than one relation, and it is what the coherence condition for
  @{const Exists} actually asks for.

  The formula is the motivating example with the second argument existentially closed: a user
  with no server, where the server relation is binary and the port, or session, or whatever the
  second field holds, is quantified away.\<close>

abbreviation slice_present :: tra where
  "slice_present \<equiv> Pred (STR ''user'') [Formula.Var 0]"

abbreviation slice_absent :: tra where
  "slice_absent \<equiv> Exists (Pred (STR ''server'') [Formula.Var (Suc 0), Formula.Var 0])"

abbreviation slice_fml :: tra where
  "slice_fml \<equiv> AntiJoin slice_present slice_absent"

text \<open>The trace holds @{text "user(0)"} and settles two things: that fact, and the whole slice
  @{text "server(0, _)"}.  It settles nothing about @{text "server(1, _)"}, so it has not settled
  the server relation, and nothing about any other predicate, so it has not settled the
  time-point.\<close>

lift_definition slice_trace :: "(Formula.name \<times> event_data list) rtrace" is
  "([({(STR ''user'', [EInt 0])}, Some 0)],
    {((STR ''user'', [EInt 0]), 0)} \<union>
    {q. snd q = 0 \<and> (\<exists>z. fst q = (STR ''server'', [EInt 0, z]))})"
  by auto

lemma rsettled_slice_trace:
  "rsettled slice_trace =
     {((STR ''user'', [EInt 0]), 0)} \<union>
     {q. snd q = 0 \<and> (\<exists>z. fst q = (STR ''server'', [EInt 0, z]))}"
  by transfer simp

lemma r\<Gamma>_slice_trace:
  "r\<Gamma> slice_trace i = (if i = 0 then {(STR ''user'', [EInt 0])} else {})"
  by transfer auto

text \<open>The slice really is a slice.  One value of the free variable is decided across the whole
  range of the quantified one; the next value of the free variable is not decided at all.\<close>

lemma slice_trace_settles_a_slice:
  "((STR ''server'', [EInt 0, EInt 7]), 0) \<in> rsettled slice_trace \<and>
   ((STR ''server'', [EInt 1, EInt 7]), 0) \<notin> rsettled slice_trace"
  by (simp add: rsettled_slice_trace)

text \<open>The family.  Only three cases carry anything: an atom is settled where the trace has
  decided it, an @{const Exists} where the body is settled at every witness, and an
  @{const AntiJoin} where both sides are.  The last two are the coherence conditions read as
  definitions, so those conjuncts hold by construction.\<close>

primrec slice_S :: "tra \<Rightarrow> ((nat \<rightharpoonup> event_data) \<times> nat) set" where
  "slice_S (Pred r ts) =
     {(v, i). i = 0 \<and> ((r = STR ''user'' \<and> map (eval_trm v) ts = [EInt 0]) \<or>
                       (r = STR ''server'' \<and> (\<exists>z. map (eval_trm v) ts = [EInt 0, z])))}"
| "slice_S (ExtendEq \<alpha> x t) = {}"
| "slice_S (FilterEq \<alpha> n t1 t2) = {}"
| "slice_S (Equality t1 t2) = {}"
| "slice_S (tra.Union \<alpha> \<beta>) = {}"
| "slice_S (Join \<alpha> \<beta>) = {}"
| "slice_S (AntiJoin \<alpha> \<beta>) = slice_S \<alpha> \<inter> slice_S \<beta>"
| "slice_S (Exists \<alpha>) = {(v, i). \<forall>z. (case_nat (Some z) v, i) \<in> slice_S \<alpha>}"
| "slice_S (Next I \<beta>) = {}"
| "slice_S (Prev I \<beta>) = {}"
| "slice_S (Since \<alpha> I \<beta>) = {}"
| "slice_S (Until \<alpha> I \<beta>) = {}"
| "slice_S (NegSince \<alpha> I \<beta>) = {}"
| "slice_S (NegUntil \<alpha> I \<beta>) = {}"

lemma coherent_rt_slice: "coherent_rt slice_trace slice_S"
  unfolding coherent_rt_def rsettled_slice_trace by auto

text \<open>The verdict, and this time the settled slice is what buys it.  The positive conjunct holds
  because @{text "user(0)"} is present; the negative one because no @{text "server(0, _)"} is;
  and the guard because the whole slice is settled, which is exactly the quantified claim
  @{const Exists} needs and a single settled key could not supply.\<close>

theorem slice_verdict:
  assumes key: "the (m 0) = EInt 0"
  shows "ooomon_rt slice_S slice_trace m 0 slice_fml"
proof -
  have pos: "ooomon_rt slice_S slice_trace m 0 slice_present"
    using key by (simp add: r\<Gamma>_slice_trace)
  have neg: "\<not> ooomon_rt slice_S slice_trace m 0 slice_absent"
    using key by (simp add: r\<Gamma>_slice_trace)
  have gua: "(m, 0) \<in> slice_S slice_absent" using key by simp
  show ?thesis using pos neg gua by simp
qed

text \<open>And the separation.  The family holds one valuation at time-point @{term 0} and rejects
  another, so by @{thm [source] tp_shaped_iff} it is not induced by any set of complete
  time-points, and by @{thm [source] prefix_shaped_tp_shaped} not by any watermark either.  A
  quantifier therefore does NOT force progress up to the coarser granularities: it forces a
  slice, and a slice is still valuation-sensitive.\<close>

theorem slice_S_not_tp_shaped: "\<not> tp_shaped slice_S"
proof
  assume "tp_shaped slice_S"
  hence ind: "\<forall>\<alpha> v v' i. (v, i) \<in> slice_S \<alpha> \<longrightarrow> (v', i) \<in> slice_S \<alpha>"
    by (simp add: tp_shaped_iff)
  have "((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 0) \<in> slice_S slice_fml" by simp
  hence "((\<lambda>_. Some (EInt 1)) :: nat \<rightharpoonup> event_data, 0) \<in> slice_S slice_fml"
    using ind by blast
  thus False by simp
qed

corollary slice_S_not_prefix_shaped: "\<not> prefix_shaped slice_S"
  using slice_S_not_tp_shaped prefix_shaped_tp_shaped by blast

text \<open>The class the slice sits strictly below.  A family is PREDICATE UNIFORM when it cannot
  distinguish valuations within an atom: whatever it settles of a predicate at a time-point, it
  settles for every argument.  Uniformity across the alphabet implies uniformity within each
  atom, and a time-point induced family is uniform within each atom by construction, so the
  class sits between the two coarser rungs and the slice.\<close>

definition pred_uniform :: "event_data settled \<Rightarrow> bool" where
  "pred_uniform S \<longleftrightarrow>
     (\<forall>r ts v w i. ((v, i) \<in> S (Pred r ts)) = ((w, i) \<in> S (Pred r ts)))"

lemma atom_uniform_pred_uniform: "atom_uniform S \<Longrightarrow> pred_uniform S"
  unfolding atom_uniform_def pred_uniform_def by blast

lemma tp_shaped_pred_uniform: "tp_shaped S \<Longrightarrow> pred_uniform S"
  unfolding tp_shaped_def tp_settled_def pred_uniform_def by auto

text \<open>The slice family distinguishes the settled key from the open one at the server atom
  itself, so it lies strictly below the predicate granule.\<close>

theorem slice_S_not_pred_uniform: "\<not> pred_uniform slice_S"
proof
  assume "pred_uniform slice_S"
  hence "(((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 0)
            \<in> slice_S (Pred (STR ''server'') [Formula.Var (Suc 0), Formula.Var 0]))
       = (((\<lambda>_. Some (EInt 1)) :: nat \<rightharpoonup> event_data, 0)
            \<in> slice_S (Pred (STR ''server'') [Formula.Var (Suc 0), Formula.Var 0]))"
    unfolding pred_uniform_def by blast
  thus False by simp
qed

text \<open>The general form one rung down: for a predicate-uniform coherent family, one unsettled
  point in the atom's own image at a time-point empties that atom there, since uniformity
  within the atom reaches the valuation exhibiting the gap.\<close>

lemma pred_uniform_one_gap_blocks:
  assumes coh: "coherent_rt \<pi> S"
      and uni: "pred_uniform S"
      and gap: "((r, map (eval_trm w) ts), i) \<notin> rsettled \<pi>"
      and ab: "(r, map (eval_trm w) ts) \<notin> r\<Gamma> \<pi> i"
  shows "(v, i) \<notin> S (Pred r ts)"
proof
  assume "(v, i) \<in> S (Pred r ts)"
  hence "(w, i) \<in> S (Pred r ts)" using uni unfolding pred_uniform_def by blast
  hence "((r, map (eval_trm w) ts), i) \<in> rsettled \<pi>"
    by (rule coh_Pred_absent[OF coh _ ab])
  with gap show False by simp
qed

text \<open>And the strictness is again not an artefact of one family: on this trace a coherent
  predicate-uniform family settles nothing at the server atom, because uniformity would extend
  the claim to the open key, whose facts the trace has not settled.\<close>

theorem pred_uniform_blocked:
  assumes coh: "coherent_rt slice_trace S"
      and uni: "pred_uniform S"
  shows "(v, 0) \<notin> S (Pred (STR ''server'') [Formula.Var (Suc 0), Formula.Var 0])"
  by (rule pred_uniform_one_gap_blocks[OF coh uni,
        where w = "(\<lambda>_. Some (EInt 1)) :: nat \<rightharpoonup> event_data"])
     (simp_all add: rsettled_slice_trace r\<Gamma>_slice_trace)

corollary pred_uniform_no_slice_verdict:
  assumes coh: "coherent_rt slice_trace S"
      and uni: "pred_uniform S"
  shows "\<not> ooomon_rt S slice_trace m 0 slice_fml"
proof
  assume "ooomon_rt S slice_trace m 0 slice_fml"
  hence "(m, 0) \<in> S slice_absent" by simp
  moreover have "\<not> rdec slice_trace m 0 slice_absent"
    by (simp add: rdec_def r\<Gamma>_slice_trace)
  ultimately have "(case_nat (Some (EInt 0)) m, 0)
           \<in> S (Pred (STR ''server'') [Formula.Var (Suc 0), Formula.Var 0])"
    by (rule coh_Exists_absent[OF coh])
  thus False using pred_uniform_blocked[OF coh uni] by blast
qed

text \<open>Taken with thm [source] wit_exists_closure_unsettled, this fixes the position of the
  quantifier precisely.  Settling one key settles the open formula and nothing under the
  quantifier; settling the slice the quantifier ranges over settles the closed formula; and
  neither requires settling the relation, the time-point, or the prefix.  The valuation axis is
  therefore not a two-valued choice between per-key and uniform, and @{const Exists} moves a
  family along it by exactly one step.\<close>

text \<open>The price, now as an instance.  Per-key settledness buys a settled verdict for the open
  formula and none at all for its existential closure: to settle @{term "\<exists>x. \<alpha> x"} the trace must
  have decided @{term \<alpha>} at every value, and the witness has decided it at one.  The verdict of
  @{thm [source] wit_antijoin_verdict} is still SOUND under the closure, since soundness asks
  nothing of the family; what is lost is the completeness guarantee.\<close>

corollary wit_exists_closure_unsettled:
  assumes coh: "coherent_rt wit_trace S"
  shows "S (Exists wit_fml) = {}"
proof -
  have "(v, i) \<notin> S (Exists wit_fml)" for v i
  proof (rule exists_antijoin_needs_full_range[OF coh, where z = "EInt 1"])
    show "((STR ''server'', map (eval_trm (case_nat (Some (EInt 1)) v)) [Formula.Var 0]), i)
            \<notin> rsettled wit_trace"
      by (simp add: rsettled_wit_trace)
  next
    show "(STR ''server'', map (eval_trm (case_nat (Some (EInt 1)) v)) [Formula.Var 0])
            \<notin> r\<Gamma> wit_trace i"
      by (simp add: r\<Gamma>_wit_trace)
  qed
  thus ?thesis by auto
qed

text \<open>The slice trace, too, has a completion, and it is the same one that completes the per-key
  witness: the trace holding exactly @{text "user(0)"} at every time-point.  It contains no
  @{text server} fact at all, so the settled slice is absent from it throughout, and the slice
  verdict is true there.\<close>

lemma r\<tau>_slice_trace: "r\<tau> slice_trace i = (if i = 0 then Some 0 else None)"
  by transfer auto

theorem rembed_slice_wit_sigma: "rembed slice_trace wit_sigma"
  unfolding rembed_def
  by (auto simp: r\<tau>_slice_trace r\<Gamma>_slice_trace rsettled_slice_trace \<Gamma>_wit_sigma
                 \<tau>_wit_sigma_0
           split: option.splits if_splits)

corollary slice_verdict_true:
  assumes key: "the (m 0) = EInt 0" and ag: "env_agree (FV_tra slice_fml) m v"
  shows "ooosat wit_sigma v 0 slice_fml"
proof -
  have "ooomon_rt slice_S slice_trace m 0 slice_fml" using key by (rule slice_verdict)
  thus ?thesis using rembed_slice_wit_sigma coherent_rt_slice ag by (rule ooomon_rt_sound)
qed

section \<open>The shape classes do not form a chain\<close>

text \<open>Three of the four shape classes are separated by the examples above.  Two links are
  still missing, and one family supplies both.  The conditions on atoms say nothing about what a
  family claims at a compound node, so a family may be perfectly uniform on the alphabet and
  still distinguish valuations higher up.  The witness settles one equality at one time-point,
  for the valuations that send the first variable to a fixed value, and claims nothing anywhere
  else.  It is coherent because every condition is an upper bound and the family sits far below
  all of them.\<close>

definition eq_S :: "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data settled" where
  "eq_S \<pi> = (\<lambda>\<phi>. case \<phi> of Equality t1 t2 \<Rightarrow> {(v, i). known \<pi> i \<and> the (v 0) = EInt 0}
                          | _ \<Rightarrow> {})"

lemma coherent_rt_eq_S: "coherent_rt \<pi> (eq_S \<pi>)"
  unfolding coherent_rt_def eq_S_def by auto

lemma eq_S_atom_uniform: "atom_uniform (eq_S \<pi>)"
  unfolding atom_uniform_def eq_S_def by simp

corollary eq_S_pred_uniform: "pred_uniform (eq_S \<pi>)"
  using eq_S_atom_uniform by (rule atom_uniform_pred_uniform)

theorem eq_S_not_tp_shaped: "\<not> tp_shaped (eq_S pred_trace)"
proof
  assume "tp_shaped (eq_S pred_trace)"
  hence step: "\<And>\<alpha> v v' i. (v, i) \<in> eq_S pred_trace \<alpha> \<Longrightarrow> (v', i) \<in> eq_S pred_trace \<alpha>"
    unfolding tp_shaped_iff by blast
  have "((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 0)
          \<in> eq_S pred_trace (Equality (Formula.Var 0) (Formula.Var 0))"
    by (simp add: eq_S_def r\<tau>_pred_trace_0)
  hence "((\<lambda>_. Some (EInt 1)) :: nat \<rightharpoonup> event_data, 0)
          \<in> eq_S pred_trace (Equality (Formula.Var 0) (Formula.Var 0))" by (rule step)
  thus False by (simp add: eq_S_def)
qed

text \<open>So the two middle rungs are incomparable.  Uniformity on the alphabet does not force
  blindness to valuations, by the family above, and blindness to valuations does not force
  uniformity on the alphabet, by @{thm [source] pred_not_atom_uniform}.  The classes are a
  partial order and not a chain, and both middle rungs sit strictly inside the predicate
  granule.\<close>

corollary atom_uniform_not_tp_shaped: "\<exists>S. atom_uniform S \<and> \<not> tp_shaped S"
  using eq_S_atom_uniform eq_S_not_tp_shaped by blast

corollary tp_shaped_not_atom_uniform: "\<exists>S. tp_shaped S \<and> \<not> atom_uniform S"
  using pred_tp_shaped pred_not_atom_uniform by blast

corollary pred_uniform_not_tp_shaped: "\<exists>S. pred_uniform S \<and> \<not> tp_shaped S"
  using eq_S_pred_uniform eq_S_not_tp_shaped by blast

text \<open>The top of the licence is itself off the coarse rungs as soon as the trace settles one key
  and not another, which is the formal content of the claim that the refinement is not
  cosmetic.  No time-point notion whatsoever reaches it.\<close>

theorem finest_rt_not_tp_shaped: "\<not> tp_shaped (finest_rt wit_trace)"
proof
  assume "tp_shaped (finest_rt wit_trace)"
  hence step: "\<And>\<alpha> v v' i. (v, i) \<in> finest_rt wit_trace \<alpha> \<Longrightarrow> (v', i) \<in> finest_rt wit_trace \<alpha>"
    unfolding tp_shaped_iff by blast
  have "((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 0) \<in> finest_rt wit_trace wit_absent"
    by (simp add: rsettled_wit_trace)
  hence "((\<lambda>_. Some (EInt 1)) :: nat \<rightharpoonup> event_data, 0) \<in> finest_rt wit_trace wit_absent"
    by (rule step)
  thus False by (simp add: rsettled_wit_trace r\<Gamma>_wit_trace)
qed

corollary finest_rt_not_prefix_shaped: "\<not> prefix_shaped (finest_rt wit_trace)"
  using finest_rt_not_tp_shaped prefix_shaped_tp_shaped by blast


section \<open>The implemented monitor does not exhaust the licence\<close>

text \<open>@{thm [source] RSS_le_finest} places the family the operator network threads inside the
  licence.  The containment is strict, and the witnesses below show where.  The @{const ExtendEq}
  filter, once a source of the gap, is closed: the operator emits the full cylinder over its new
  column, so the constructor is a congruence.  The past window operators are closed too: their
  release is keyed to the reach of the interval, the same question the licence asks, so a gap
  outside the window blocks neither of them.  The gapped trace below, once the separating
  witness, now witnesses the closure.  The future window operators release the same way, on
  @{const nreach}, so no window shape separates the artefacts any more.  What is left strict is
  the derived channel at negation guards with COMPOUND children; at an atomic guard the
  anti-join now claims it, and the remaining shortfall is the provenance ceiling of the verdict
  tokens, which explains the design rather than embarrassing it.\<close>

theorem RSS_finest_ExtendEq:
  "RSS \<pi> \<alpha> = finest_rt \<pi> \<alpha> \<Longrightarrow> RSS \<pi> (ExtendEq \<alpha> x t) = finest_rt \<pi> (ExtendEq \<alpha> x t)"
  by simp

text \<open>For the past window operators the trace of record is the gapped one of the earlier
  section.  Its four time-points are all dated, so nothing here is about timestamps.  Time-point
  @{term 2} is simply never certified, and a tight interval puts it outside the reach of a query
  at time-point @{term 3}.  The licence therefore never looks at it, and with the release keyed
  to @{const nreach_past} neither does the network: the pair the old prefix test withheld is now
  a member.\<close>

lemma rlength_gap_trace [simp]: "rlength gap_trace = 4"
  by transfer simp

lemma r\<tau>_gap_trace_lt: "j < 4 \<Longrightarrow> r\<tau> gap_trace j = Some j"
proof -
  assume "j < 4"
  then consider "j = 0" | "j = 1" | "j = 2" | "j = 3" by linarith
  thus ?thesis by cases (simp_all del: One_nat_def)
qed

lemma rupper_gap_trace_le:
  assumes j: "j < 4"
  shows "rupper gap_trace j \<le> enat j"
  by (rule rupper_le_ge_r[where i = j and k = j and \<pi> = gap_trace and s = j])
     (simp_all add: j r\<tau>_gap_trace_lt)

lemma rlower_gap_trace_3: "3 \<le> rlower gap_trace 3"
  by (rule rlower_ge_le_r[where k = 3 and i = 3 and \<pi> = gap_trace and s = 3]) simp_all

lemma rreach_past_gap_tight:
  assumes I: "right I = 0"
  shows "rreach_past gap_trace I 3 \<subseteq> {3}"
proof
  fix j assume "j \<in> rreach_past gap_trace I 3"
  hence j3: "j \<le> 3" and le: "enat (rlower gap_trace 3) \<le> rupper gap_trace j + right I"
    unfolding rreach_past_def by auto
  show "j \<in> {3}"
  proof (rule ccontr)
    assume "j \<notin> {3}"
    with j3 have jlt: "j < 3" by auto
    hence "rupper gap_trace j \<le> enat j" by (simp add: rupper_gap_trace_le)
    hence up: "rupper gap_trace j + right I \<le> enat j" using I by simp
    have "enat 3 \<le> enat (rlower gap_trace 3)" using rlower_gap_trace_3 by simp
    also have "\<dots> \<le> rupper gap_trace j + right I" using le .
    also have "\<dots> \<le> enat j" using up .
    finally have "enat 3 \<le> enat j" .
    thus False using jlt by simp
  qed
qed

lemma nreach_past_gap_tight:
  assumes I: "right I = 0"
  shows "nreach_past gap_trace I 3 \<subseteq> {3}"
  using nreach_past_subset rreach_past_gap_tight[OF I] by blast

abbreviation gap_since :: "Interval.\<I> \<Rightarrow> tra" where
  "gap_since I \<equiv> Since wit_absent I wit_absent"

theorem RSS_Since_window_closed:
  assumes I: "right I = 0"
  shows "((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 3) \<in> RSS gap_trace (gap_since I)"
proof -
  have sub: "nreach_past gap_trace I 3 \<subseteq> {3}" by (rule nreach_past_gap_tight[OF I])
  have s3: "((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 3) \<in> RSS gap_trace wit_absent"
    by (simp add: rsettled_gap_trace)
  show ?thesis using sub s3 by fastforce
qed

text \<open>And the tight interval exists, so the closure is not conditional.\<close>

corollary RSS_Since_window_closed_point:
  "((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 3) \<in> RSS gap_trace (gap_since (point 0))"
  by (rule RSS_Since_window_closed) (simp add: zero_enat_def)

section \<open>Every coherence condition is needed\<close>

text \<open>Coherence is a licence, so the natural doubt is whether it licenses too much, and the
  answer so far has been that it does not license anything a monitor could not have been given.
  The complementary question is whether it licenses too LITTLE, and that is settled by showing
  that dropping any one condition breaks soundness.  The family occurs in the monitor semantics
  only under a negation, at the guard of an @{const AntiJoin} and inside the two negated window
  clauses, so a condition is exercised exactly when the formula it constrains sits beneath one of
  those.  That gives one recipe for all four witnesses below.  Over-claim at one node, put that
  node under an @{const AntiJoin}, and the monitor reports a verdict that the completion refutes.

  The weakened predicates are the full definition with a single conjunct removed.  Each is
  implied by @{const coherent_rt}, which is the check that nothing was strengthened by accident
  while transcribing.\<close>

definition coherent_rt_drop_Pred ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data settled \<Rightarrow> bool" where
  "coherent_rt_drop_Pred \<pi> S \<longleftrightarrow>
     (\<forall>t1 t2. S (Equality t1 t2) \<subseteq> {(v, i). known \<pi> i}) \<and>
     (\<forall>\<alpha> x t. S (ExtendEq \<alpha> x t) \<subseteq> S \<alpha>) \<and>
     (\<forall>\<alpha> n a b. S (FilterEq \<alpha> n a b) \<subseteq> S \<alpha>) \<and>
     (\<forall>\<alpha> \<beta>. S (tra.Union \<alpha> \<beta>) \<subseteq> (S \<alpha> \<inter> S \<beta>) \<union> {(v, i). rdec \<pi> v i (tra.Union \<alpha> \<beta>)}) \<and>
     (\<forall>\<alpha> \<beta>. S (Join \<alpha> \<beta>) \<subseteq> S \<alpha> \<inter> S \<beta>) \<and>
     (\<forall>\<alpha> \<beta>. S (AntiJoin \<alpha> \<beta>) \<subseteq>
        (S \<alpha> \<inter> S \<beta>) \<union> {(v, i). rdec \<pi> v i \<beta>}) \<and>
     (\<forall>\<alpha>. S (Exists \<alpha>) \<subseteq> {(v, i). \<forall>z. (case_nat (Some z) v, i) \<in> S \<alpha>} \<union> {(v, i). rdec \<pi> v i (Exists \<alpha>)}) \<and>
     (\<forall>I \<beta>. S (Prev I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta>)} \<union> {(v, i). rdec \<pi> v i (Prev I \<beta>)}) \<and>
     (\<forall>I \<beta>. S (Next I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S \<beta>} \<union> {(v, i). rdec \<pi> v i (Next I \<beta>)}) \<and>
     (\<forall>\<alpha> I \<beta>. S (Since \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Since \<alpha> I \<beta>)}) \<and>
     (\<forall>\<alpha> I \<beta>. S (NegSince \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))} \<union>
        {(v, i). killed_past \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegSince \<alpha> I \<beta>)}) \<and>
     (\<forall>\<alpha> I \<beta>. S (Until \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Until \<alpha> I \<beta>)}) \<and>
     (\<forall>\<alpha> I \<beta>. S (NegUntil \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union>
        {(v, i). killed_fut \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegUntil \<alpha> I \<beta>)})"

lemma coherent_rt_drop_PredI: "coherent_rt \<pi> S \<Longrightarrow> coherent_rt_drop_Pred \<pi> S"
  unfolding coherent_rt_def coherent_rt_drop_Pred_def by (elim conjE) (intro conjI; assumption)

definition coherent_rt_drop_AntiJoin ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data settled \<Rightarrow> bool" where
  "coherent_rt_drop_AntiJoin \<pi> S \<longleftrightarrow>
     (\<forall>r ts. S (Pred r ts) \<subseteq> {(v, i). ((r, map (eval_trm v) ts), i) \<in> rsettled \<pi> \<or>
                                             (r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> i}) \<and>
     (\<forall>t1 t2. S (Equality t1 t2) \<subseteq> {(v, i). known \<pi> i}) \<and>
     (\<forall>\<alpha> x t. S (ExtendEq \<alpha> x t) \<subseteq> S \<alpha>) \<and>
     (\<forall>\<alpha> n a b. S (FilterEq \<alpha> n a b) \<subseteq> S \<alpha>) \<and>
     (\<forall>\<alpha> \<beta>. S (tra.Union \<alpha> \<beta>) \<subseteq> (S \<alpha> \<inter> S \<beta>) \<union> {(v, i). rdec \<pi> v i (tra.Union \<alpha> \<beta>)}) \<and>
     (\<forall>\<alpha> \<beta>. S (Join \<alpha> \<beta>) \<subseteq> S \<alpha> \<inter> S \<beta>) \<and>
     (\<forall>\<alpha>. S (Exists \<alpha>) \<subseteq> {(v, i). \<forall>z. (case_nat (Some z) v, i) \<in> S \<alpha>} \<union> {(v, i). rdec \<pi> v i (Exists \<alpha>)}) \<and>
     (\<forall>I \<beta>. S (Prev I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta>)} \<union> {(v, i). rdec \<pi> v i (Prev I \<beta>)}) \<and>
     (\<forall>I \<beta>. S (Next I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S \<beta>} \<union> {(v, i). rdec \<pi> v i (Next I \<beta>)}) \<and>
     (\<forall>\<alpha> I \<beta>. S (Since \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Since \<alpha> I \<beta>)}) \<and>
     (\<forall>\<alpha> I \<beta>. S (NegSince \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))} \<union>
        {(v, i). killed_past \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegSince \<alpha> I \<beta>)}) \<and>
     (\<forall>\<alpha> I \<beta>. S (Until \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Until \<alpha> I \<beta>)}) \<and>
     (\<forall>\<alpha> I \<beta>. S (NegUntil \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union>
        {(v, i). killed_fut \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegUntil \<alpha> I \<beta>)})"

lemma coherent_rt_drop_AntiJoinI: "coherent_rt \<pi> S \<Longrightarrow> coherent_rt_drop_AntiJoin \<pi> S"
  unfolding coherent_rt_def coherent_rt_drop_AntiJoin_def by (elim conjE) (intro conjI; assumption)

definition coherent_rt_drop_Exists ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data settled \<Rightarrow> bool" where
  "coherent_rt_drop_Exists \<pi> S \<longleftrightarrow>
     (\<forall>r ts. S (Pred r ts) \<subseteq> {(v, i). ((r, map (eval_trm v) ts), i) \<in> rsettled \<pi> \<or>
                                             (r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> i}) \<and>
     (\<forall>t1 t2. S (Equality t1 t2) \<subseteq> {(v, i). known \<pi> i}) \<and>
     (\<forall>\<alpha> x t. S (ExtendEq \<alpha> x t) \<subseteq> S \<alpha>) \<and>
     (\<forall>\<alpha> n a b. S (FilterEq \<alpha> n a b) \<subseteq> S \<alpha>) \<and>
     (\<forall>\<alpha> \<beta>. S (tra.Union \<alpha> \<beta>) \<subseteq> (S \<alpha> \<inter> S \<beta>) \<union> {(v, i). rdec \<pi> v i (tra.Union \<alpha> \<beta>)}) \<and>
     (\<forall>\<alpha> \<beta>. S (Join \<alpha> \<beta>) \<subseteq> S \<alpha> \<inter> S \<beta>) \<and>
     (\<forall>\<alpha> \<beta>. S (AntiJoin \<alpha> \<beta>) \<subseteq>
        (S \<alpha> \<inter> S \<beta>) \<union> {(v, i). rdec \<pi> v i \<beta>}) \<and>
     (\<forall>I \<beta>. S (Prev I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta>)} \<union> {(v, i). rdec \<pi> v i (Prev I \<beta>)}) \<and>
     (\<forall>I \<beta>. S (Next I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S \<beta>} \<union> {(v, i). rdec \<pi> v i (Next I \<beta>)}) \<and>
     (\<forall>\<alpha> I \<beta>. S (Since \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Since \<alpha> I \<beta>)}) \<and>
     (\<forall>\<alpha> I \<beta>. S (NegSince \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))} \<union>
        {(v, i). killed_past \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegSince \<alpha> I \<beta>)}) \<and>
     (\<forall>\<alpha> I \<beta>. S (Until \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Until \<alpha> I \<beta>)}) \<and>
     (\<forall>\<alpha> I \<beta>. S (NegUntil \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union>
        {(v, i). killed_fut \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegUntil \<alpha> I \<beta>)})"

lemma coherent_rt_drop_ExistsI: "coherent_rt \<pi> S \<Longrightarrow> coherent_rt_drop_Exists \<pi> S"
  unfolding coherent_rt_def coherent_rt_drop_Exists_def by (elim conjE) (intro conjI; assumption)

definition coherent_rt_drop_Since ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data settled \<Rightarrow> bool" where
  "coherent_rt_drop_Since \<pi> S \<longleftrightarrow>
     (\<forall>r ts. S (Pred r ts) \<subseteq> {(v, i). ((r, map (eval_trm v) ts), i) \<in> rsettled \<pi> \<or>
                                             (r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> i}) \<and>
     (\<forall>t1 t2. S (Equality t1 t2) \<subseteq> {(v, i). known \<pi> i}) \<and>
     (\<forall>\<alpha> x t. S (ExtendEq \<alpha> x t) \<subseteq> S \<alpha>) \<and>
     (\<forall>\<alpha> n a b. S (FilterEq \<alpha> n a b) \<subseteq> S \<alpha>) \<and>
     (\<forall>\<alpha> \<beta>. S (tra.Union \<alpha> \<beta>) \<subseteq> (S \<alpha> \<inter> S \<beta>) \<union> {(v, i). rdec \<pi> v i (tra.Union \<alpha> \<beta>)}) \<and>
     (\<forall>\<alpha> \<beta>. S (Join \<alpha> \<beta>) \<subseteq> S \<alpha> \<inter> S \<beta>) \<and>
     (\<forall>\<alpha> \<beta>. S (AntiJoin \<alpha> \<beta>) \<subseteq>
        (S \<alpha> \<inter> S \<beta>) \<union> {(v, i). rdec \<pi> v i \<beta>}) \<and>
     (\<forall>\<alpha>. S (Exists \<alpha>) \<subseteq> {(v, i). \<forall>z. (case_nat (Some z) v, i) \<in> S \<alpha>} \<union> {(v, i). rdec \<pi> v i (Exists \<alpha>)}) \<and>
     (\<forall>I \<beta>. S (Prev I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta>)} \<union> {(v, i). rdec \<pi> v i (Prev I \<beta>)}) \<and>
     (\<forall>I \<beta>. S (Next I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S \<beta>} \<union> {(v, i). rdec \<pi> v i (Next I \<beta>)}) \<and>
     (\<forall>\<alpha> I \<beta>. S (NegSince \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))} \<union>
        {(v, i). killed_past \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegSince \<alpha> I \<beta>)}) \<and>
     (\<forall>\<alpha> I \<beta>. S (Until \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Until \<alpha> I \<beta>)}) \<and>
     (\<forall>\<alpha> I \<beta>. S (NegUntil \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union>
        {(v, i). killed_fut \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegUntil \<alpha> I \<beta>)})"

lemma coherent_rt_drop_SinceI: "coherent_rt \<pi> S \<Longrightarrow> coherent_rt_drop_Since \<pi> S"
  unfolding coherent_rt_def coherent_rt_drop_Since_def by (elim conjE) (intro conjI; assumption)

text \<open>One trace serves all four.  A single time-point holding one fact, settling nothing at
  all, so that every over-claim below is an over-claim against a trace that has certified
  nothing.  Two completions of it are needed, one that carries the absent fact and one that does
  not, and the second is the completion of the per-key witness reused.\<close>

lift_definition nec_trace :: "(Formula.name \<times> event_data list) rtrace" is
  "([({(STR ''user'', [EInt 0])}, Some 0)], {})"
  by auto

lemma r\<Gamma>_nec_trace: "r\<Gamma> nec_trace i = (if i = 0 then {(STR ''user'', [EInt 0])} else {})"
  by transfer auto

lemma r\<tau>_nec_trace: "r\<tau> nec_trace i = (if i = 0 then Some 0 else None)"
  by transfer auto

lemma rsettled_nec_trace [simp]: "rsettled nec_trace = {}"
  by transfer simp

lift_definition nec_sigma :: "(Formula.name \<times> event_data list) trace" is
  "smap (\<lambda>i. ({(STR ''user'', [EInt 0]), (STR ''server'', [EInt 0])}, i)) nats"
  by (auto simp: stream.map_comp stream.map_ident cong: stream.map_cong)

lemma \<Gamma>_nec_sigma: "\<Gamma> nec_sigma i = {(STR ''user'', [EInt 0]), (STR ''server'', [EInt 0])}"
  by transfer simp

lemma \<tau>_nec_sigma: "\<tau> nec_sigma i = i"
  by transfer simp

theorem rembed_nec_sigma: "rembed nec_trace nec_sigma"
  unfolding rembed_def
  by (auto simp: r\<tau>_nec_trace r\<Gamma>_nec_trace \<Gamma>_nec_sigma \<tau>_nec_sigma
           split: option.splits if_splits)

theorem rembed_nec_wit_sigma: "rembed nec_trace wit_sigma"
  unfolding rembed_def
  by (auto simp: r\<tau>_nec_trace r\<Gamma>_nec_trace \<Gamma>_wit_sigma \<tau>_wit_sigma_0
           split: option.splits if_splits)

text \<open>The over-claiming family, parameterised by the one node it lies about.  It claims
  everything at that node and nothing anywhere else, which makes every condition whose left-hand
  side is a different constructor hold trivially.\<close>

definition point_S :: "tra \<Rightarrow> event_data settled" where
  "point_S \<phi>0 = (\<lambda>\<phi>. if \<phi> = \<phi>0 then UNIV else {})"

lemma FV_wit_fml [simp]: "FV_tra wit_fml = {0}"
  by (auto simp: sane_union_def sane_remdups_def List.maps_eq fv_trm_list_def)

lemma env_agree_nec [simp]:
  "env_agree {0} ((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data) [EInt 0]"
  unfolding env_agree_def by simp

text \<open>Condition one.  A family that calls an atom settled when the trace has not decided it
  licenses an absence verdict that a completion refutes, which is the failure the condition is
  there to prevent.\<close>

theorem coherence_Pred_necessary:
  "\<exists>\<pi> \<sigma> S \<alpha> m v i. coherent_rt_drop_Pred \<pi> S \<and> rembed \<pi> \<sigma> \<and>
      env_agree (FV_tra \<alpha>) m v \<and> ooomon_rt S \<pi> m i \<alpha> \<and> \<not> ooosat \<sigma> v i \<alpha>"
proof (intro exI conjI)
  show "coherent_rt_drop_Pred nec_trace (point_S wit_absent)"
    unfolding coherent_rt_drop_Pred_def point_S_def by auto
next
  show "rembed nec_trace nec_sigma" by (rule rembed_nec_sigma)
next
  show "env_agree (FV_tra wit_fml) ((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data) [EInt 0]"
    by simp
next
  show "ooomon_rt (point_S wit_absent) nec_trace
          ((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data) 0 wit_fml"
    by (simp add: point_S_def r\<Gamma>_nec_trace)
next
  show "\<not> ooosat nec_sigma [EInt 0] 0 wit_fml"
    by (simp add: ooosat_def \<Gamma>_nec_sigma)
qed

text \<open>Condition seven.  An @{const AntiJoin} whose settled set is not contained in those of its
  arguments lets a parent read a claim the child could never have made.  Here the completion
  carries no server at all, so the inner formula is satisfied in it and the outer one is not,
  while the monitor reports the outer one.\<close>

theorem coherence_AntiJoin_necessary:
  "\<exists>\<pi> \<sigma> S \<alpha> m v i. coherent_rt_drop_AntiJoin \<pi> S \<and> rembed \<pi> \<sigma> \<and>
      env_agree (FV_tra \<alpha>) m v \<and> ooomon_rt S \<pi> m i \<alpha> \<and> \<not> ooosat \<sigma> v i \<alpha>"
proof (intro exI conjI)
  show "coherent_rt_drop_AntiJoin nec_trace (point_S wit_fml)"
    unfolding coherent_rt_drop_AntiJoin_def point_S_def by auto
next
  show "rembed nec_trace wit_sigma" by (rule rembed_nec_wit_sigma)
next
  show "env_agree (FV_tra (AntiJoin wit_present wit_fml))
          ((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data) [EInt 0]"
    by (auto simp: env_agree_def sane_union_def sane_remdups_def List.maps_eq fv_trm_list_def)
next
  show "ooomon_rt (point_S wit_fml) nec_trace
          ((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data) 0 (AntiJoin wit_present wit_fml)"
    by (simp add: point_S_def r\<Gamma>_nec_trace)
next
  show "\<not> ooosat wit_sigma [EInt 0] 0 (AntiJoin wit_present wit_fml)"
    by (simp add: ooosat_def \<Gamma>_wit_sigma)
qed

text \<open>Condition eight.  Settling an existential without settling its body at every witness is
  the failure the quantifier boundary of the chapter is about, and it breaks soundness in one
  step.\<close>

theorem coherence_Exists_necessary:
  "\<exists>\<pi> \<sigma> S \<alpha> m v i. coherent_rt_drop_Exists \<pi> S \<and> rembed \<pi> \<sigma> \<and>
      env_agree (FV_tra \<alpha>) m v \<and> ooomon_rt S \<pi> m i \<alpha> \<and> \<not> ooosat \<sigma> v i \<alpha>"
proof (intro exI conjI)
  show "coherent_rt_drop_Exists nec_trace (point_S (Exists wit_absent))"
    unfolding coherent_rt_drop_Exists_def point_S_def by auto
next
  show "rembed nec_trace nec_sigma" by (rule rembed_nec_sigma)
next
  show "env_agree (FV_tra (AntiJoin wit_present (Exists wit_absent)))
          ((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data) [EInt 0]"
    by (auto simp: env_agree_def sane_union_def sane_remdups_def List.maps_eq fv_trm_list_def
                   fv_tra_def)
next
  show "ooomon_rt (point_S (Exists wit_absent)) nec_trace
          ((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data) 0 (AntiJoin wit_present (Exists wit_absent))"
    by (simp add: point_S_def r\<Gamma>_nec_trace)
next
  show "\<not> ooosat nec_sigma [EInt 0] 0 (AntiJoin wit_present (Exists wit_absent))"
    by (simp add: ooosat_def \<Gamma>_nec_sigma)
qed

text \<open>Condition eleven, the representative of the four window conditions.  A settled
  @{const Since} whose window is not settled beneath it licenses the same absence verdict, and
  the interval is the tightest one so that the window is a single time-point.\<close>

theorem coherence_Since_necessary:
  "\<exists>\<pi> \<sigma> S \<alpha> m v i. coherent_rt_drop_Since \<pi> S \<and> rembed \<pi> \<sigma> \<and>
      env_agree (FV_tra \<alpha>) m v \<and> ooomon_rt S \<pi> m i \<alpha> \<and> \<not> ooosat \<sigma> v i \<alpha>"
proof (intro exI conjI)
  show "coherent_rt_drop_Since nec_trace
          (point_S (Since wit_absent (point 0) wit_absent))"
    unfolding coherent_rt_drop_Since_def point_S_def by auto
next
  show "rembed nec_trace nec_sigma" by (rule rembed_nec_sigma)
next
  show "env_agree (FV_tra (AntiJoin wit_present (Since wit_absent (point 0) wit_absent)))
          ((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data) [EInt 0]"
    by (auto simp: env_agree_def sane_union_def sane_remdups_def List.maps_eq fv_trm_list_def)
next
  show "ooomon_rt (point_S (Since wit_absent (point 0) wit_absent)) nec_trace
          ((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data) 0
          (AntiJoin wit_present (Since wit_absent (point 0) wit_absent))"
    by (simp add: point_S_def r\<Gamma>_nec_trace)
next
  show "\<not> ooosat nec_sigma [EInt 0] 0
          (AntiJoin wit_present (Since wit_absent (point 0) wit_absent))"
    by (simp add: ooosat_def \<Gamma>_nec_sigma \<tau>_nec_sigma)
qed



section \<open>The frontier between the network and the licence\<close>

text \<open>@{thm [source] RSS_le_finest} places the implemented monitor inside the licence, and the
  witnesses above show the containment strict.  This section closes the account, disclosing
  where the gap is generated.  Since the licence acquired the positive record channel at every
  constructor where it is not absorbed, only five constructors remain congruences, so that any
  shortfall there is inherited from the children and never created: @{const Pred}, whose licence the leaf exhausts on arrival and settlement
  alike, @{const Equality}, whose
  licence the network already exhausts, @{const FilterEq} and @{const Join}, whose record
  decisions are absorbed by their children's, and @{const ExtendEq}, whose settled side the
  operator now emits as the full cylinder over its new column.  Everywhere else the network
  falls short for one reason: the record channels the licence admits at the escape-carrying
  constructors are untaken when the relevant child is compound, because verdict tokens carry
  no provenance.  At an atomic child every negation guard takes its channel, the anti-join by
  claiming the guard-verdict cylinders and the negated windows by claiming their killed pairs,
  and the release tests at all four windows are keyed to the reach of the interval, so neither
  of the older sources remains.\<close>

lemma RSS_finest_Equality: "RSS \<pi> (Equality t1 t2) = finest_rt \<pi> (Equality t1 t2)"
  by simp

lemma RSS_finest_FilterEq:
  "RSS \<pi> \<alpha> = finest_rt \<pi> \<alpha> \<Longrightarrow>
   RSS \<pi> (FilterEq \<alpha> n t1 t2) = finest_rt \<pi> (FilterEq \<alpha> n t1 t2)"
  by simp

lemma RSS_finest_Join:
  "RSS \<pi> \<alpha> = finest_rt \<pi> \<alpha> \<Longrightarrow> RSS \<pi> \<beta> = finest_rt \<pi> \<beta> \<Longrightarrow>
   RSS \<pi> (Join \<alpha> \<beta>) = finest_rt \<pi> (Join \<alpha> \<beta>)"
  by simp

text \<open>The atoms are closed.  The leaf claims a fact's verdicts on arrival as well as on
  settlement, so its family coincides with the licence outright, and the earlier presence
  witness has become a congruence.\<close>

theorem RSS_finest_Pred: "RSS \<pi> (Pred r ts) = finest_rt \<pi> (Pred r ts)"
  by simp

text \<open>The anti-join over an ATOMIC guard is closed.  The licence settles the pair because the
  record already satisfies the negated side, and the network now agrees: the guard is a leaf,
  its verdict is a record decision, and the operator claims the derived channel on arrival.\<close>

theorem RSS_AntiJoin_atom_closed:
  "((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 0) \<in> finest_rt nec_trace (AntiJoin wit_absent wit_present)"
  "((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 0) \<in> RSS nec_trace (AntiJoin wit_absent wit_present)"
  by (simp_all add: r\<Gamma>_nec_trace)

text \<open>What survives is the COMPOUND guard.  The record decides a conjunction of present atoms
  just as well, but a compound child's verdict tokens carry no provenance, so the network
  cannot tell a record-backed verdict from a family-assisted one and must not claim; the same
  pair under a compound guard remains the separating witness.\<close>

lemma RSS_strict_AntiJoin_compound:
  "((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 0) \<in> finest_rt nec_trace (AntiJoin wit_absent (Join wit_present wit_present))"
  "((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 0) \<notin> RSS nec_trace (AntiJoin wit_absent (Join wit_present wit_present))"
  by (simp_all add: r\<Gamma>_nec_trace rdec_def)

text \<open>And the claim the emission makes is not a pair but a SLICE.  The escape reads only the
  guard's variables, so one arrival decides the verdict for every extension of the remaining
  ones at once: on the necessity trace the single event @{text "user(0)"} settles the anti-join
  with a binary head at every valuation sending @{term "0 :: nat"} to @{term "EInt 0"}, the
  second variable ranging freely.  One event, infinitely many settled pairs, and with the
  atomic-guard operator the network claims the whole cylinder in one token.\<close>

lemma derived_claim_is_a_slice:
  assumes "the (v 0) = EInt 0"
  shows "(v, 0) \<in> finest_rt nec_trace
           (AntiJoin (Pred (STR ''server'') [Formula.Var (Suc 0), Formula.Var 0]) wit_present)"
    and "(v, 0) \<in> RSS nec_trace
           (AntiJoin (Pred (STR ''server'') [Formula.Var (Suc 0), Formula.Var 0]) wit_present)"
  using assms by (simp_all add: r\<Gamma>_nec_trace)

text \<open>The negated windows.  On the gapped trace the arrival of @{text "user(0)"} at time-point
  @{term 3} kills every window a tight interval still lists there, so the licence settles the
  @{const NegSince} verdict at @{term 3} on the record alone.  With an ATOMIC killer the network
  now follows: the killer's verdicts are record decisions, the operator evaluates the kill test
  against its verdict log, and the killed pair is claimed.  The former separating witness is a
  membership.\<close>

lemma killed_past_gap:
  "killed_past gap_trace ((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data) 3 wit_present (point (Suc 0))"
  unfolding killed_past_def
proof (intro ballI)
  fix j assume "j \<in> nreach_past gap_trace (point (Suc 0)) 3"
  hence j3: "j \<le> 3" and nf: "\<not> all_gaps gap_trace 3 j (\<lambda>d. \<not> mem d (point (Suc 0)))"
    unfolding nreach_past_def by auto
  have "j \<noteq> 3"
  proof
    assume "j = 3"
    moreover have "all_gaps gap_trace 3 3 (\<lambda>d. \<not> mem d (point (Suc 0)))" by (rule all_gaps_self) simp
    ultimately show False using nf by simp
  qed
  hence k: "3 \<in> {j <.. 3}" using j3 by auto
  have "rdec gap_trace ((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data) 3 wit_present"
    by (simp add: r\<Gamma>_gap_trace_3)
  thus "\<exists>k \<in> {j <.. 3}. rdec gap_trace ((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data) k wit_present"
    using k by blast
qed

lemma rlower_gap_trace_2: "2 \<le> rlower gap_trace 2"
  by (rule rlower_ge_le_r[where k = 2 and i = 2 and \<pi> = gap_trace and s = 2]) simp_all

lemma gap_two_reaches: "2 \<in> nreach_past gap_trace (point (Suc 0)) 3"
proof -
  have r3: "rupper gap_trace 3 \<le> enat 3" by (rule rupper_gap_trace_le) simp
  have r2: "rupper gap_trace 2 \<le> enat 2" by (rule rupper_gap_trace_le) simp
  have l3: "rlower gap_trace 3 \<le> 3"
    using rlower_le_rupper[of gap_trace 3] r3 by (metis enat_ord_simps(1) order_trans)
  have l2: "rlower gap_trace 2 \<le> 2"
    using rlower_le_rupper[of gap_trace 2] r2 by (metis enat_ord_simps(1) order_trans)
  have u3: "enat 3 \<le> rupper gap_trace 3"
    using rlower_gap_trace_3 rlower_le_rupper[of gap_trace 3]
    by (metis enat_ord_simps(1) order_trans)
  have u2: "enat 2 \<le> rupper gap_trace 2"
    using rlower_gap_trace_2 rlower_le_rupper[of gap_trace 2]
    by (metis enat_ord_simps(1) order_trans)
  have mem1: "mem (3 - 2 :: nat) (point (Suc 0))" by (simp add: one_enat_def)
  have "\<not> all_gaps gap_trace 3 2 (\<lambda>d. \<not> mem d (point (Suc 0)))"
  proof
    assume "all_gaps gap_trace 3 2 (\<lambda>d. \<not> mem d (point (Suc 0)))"
    moreover have "(3 :: nat) \<noteq> 2" by simp
    ultimately have "\<not> mem (3 - 2 :: nat) (point (Suc 0))"
      unfolding all_gaps_def using l3 u3 l2 u2 by blast
    then show False using mem1 by simp
  qed
  then show ?thesis unfolding nreach_past_def by simp
qed

theorem RSS_NegSince_atom_closed:
  "((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 3) \<in> finest_rt gap_trace (NegSince wit_present (point (Suc 0)) wit_present)"
  "((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 3) \<in> RSS gap_trace (NegSince wit_present (point (Suc 0)) wit_present)"
proof -
  show "((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 3) \<in> finest_rt gap_trace (NegSince wit_present (point (Suc 0)) wit_present)"
    using killed_past_gap by simp
  show "((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 3) \<in> RSS gap_trace (NegSince wit_present (point (Suc 0)) wit_present)"
    using killed_past_gap by (simp add: killed_past_def)
qed

text \<open>The COMPOUND killer keeps the separation.  The record decides a conjunction of present
  atoms at the killing point just as well, but compound verdict tokens carry no provenance, so
  the network must not claim the kill, and the uncertified candidate keeps blocking its
  window test.\<close>

lemma killed_past_gap_compound:
  "killed_past gap_trace ((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data) 3
     (Join wit_present wit_present) (point (Suc 0))"
  unfolding killed_past_def
proof (intro ballI)
  fix j assume "j \<in> nreach_past gap_trace (point (Suc 0)) 3"
  hence j3: "j \<le> 3" and nf: "\<not> all_gaps gap_trace 3 j (\<lambda>d. \<not> mem d (point (Suc 0)))"
    unfolding nreach_past_def by auto
  have "j \<noteq> 3"
  proof
    assume "j = 3"
    moreover have "all_gaps gap_trace 3 3 (\<lambda>d. \<not> mem d (point (Suc 0)))" by (rule all_gaps_self) simp
    ultimately show False using nf by simp
  qed
  hence k: "3 \<in> {j <.. 3}" using j3 by auto
  have "rdec gap_trace ((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data) 3 (Join wit_present wit_present)"
    by (simp add: rdec_def r\<Gamma>_gap_trace_3)
  thus "\<exists>k \<in> {j <.. 3}. rdec gap_trace ((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data) k
      (Join wit_present wit_present)"
    using k by blast
qed

lemma RSS_strict_NegSince_compound:
  "((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 3) \<in> finest_rt gap_trace (NegSince (Join wit_present wit_present) (point (Suc 0)) wit_present)"
  "((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 3) \<notin> RSS gap_trace (NegSince (Join wit_present wit_present) (point (Suc 0)) wit_present)"
proof -
  show "((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 3) \<in> finest_rt gap_trace (NegSince (Join wit_present wit_present) (point (Suc 0)) wit_present)"
    using killed_past_gap_compound by simp
  show "((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 3) \<notin> RSS gap_trace (NegSince (Join wit_present wit_present) (point (Suc 0)) wit_present)"
  proof
    assume "((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 3) \<in> RSS gap_trace (NegSince (Join wit_present wit_present) (point (Suc 0)) wit_present)"
    then have "((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 2) \<in> RSS gap_trace wit_present"
      using gap_two_reaches by auto
    then show False by (simp add: rsettled_gap_trace)
  qed
qed

text \<open>Finally, the witness promised in RefinedTruth.  The derived channels carry the maximal
  record fragment @{const rdec}, and they open at every constructor where they are not
  absorbed, nine escape disjuncts in all.  By @{thm [source] rdec_le_finest} every positive
  record decision lies inside @{const finest_rt}, so what the record decides is settleable and
  not merely reportable, and @{const finest_rt} is the top of the record-inclusive licence.
  The gap the network leaves against that top is generated by compound-child provenance alone,
  as @{thm [source] RSS_strict_AntiJoin_compound} and
  @{thm [source] RSS_strict_NegSince_compound} witness.  What the @{const Since} below
  separates is therefore not the licence from its top but the readable core @{const rpos} from
  @{const rdec} itself.  The verdict holds under the EMPTY family, coherent by
  @{thm [source] coherent_rt_bot}, and hence under every notion, while @{const rpos} declines
  the temporal constructor outright, so the record decides strictly beyond its non-temporal
  core.\<close>

lemma record_decides_beyond_rpos:
  "ooomon_rt (\<lambda>_. {}) nec_trace ((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data) 0 (Since wit_present (point 0) wit_present)"
  "\<not> rpos nec_trace ((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data) 0 (Since wit_present (point 0) wit_present)"
proof -
  have len: "0 < rlength nec_trace"
    using r\<tau>_rlength[of nec_trace 0] by (simp add: r\<tau>_nec_trace)
  have up: "rupper nec_trace 0 \<le> enat 0"
    by (rule rupper_le_ge_r[where k = 0 and s = 0]) (simp_all add: len r\<tau>_nec_trace)
  have itest: "\<forall>\<tau> \<tau>'. rlower nec_trace 0 \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper nec_trace 0 \<longrightarrow>
                 rlower nec_trace 0 \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper nec_trace 0 \<longrightarrow>
                 mem (\<tau> - \<tau>') (point 0)"
  proof (intro allI impI)
    fix \<tau> \<tau>' assume a: "enat \<tau> \<le> rupper nec_trace 0" and b: "enat \<tau>' \<le> rupper nec_trace 0"
    have "enat \<tau> \<le> enat 0" using a up by (rule order_trans)
    moreover have "enat \<tau>' \<le> enat 0" using b up by (rule order_trans)
    ultimately have "\<tau> = 0" "\<tau>' = 0" by simp_all
    thus "mem (\<tau> - \<tau>') (point 0)" by (simp add: zero_enat_def)
  qed
  show "ooomon_rt (\<lambda>_. {}) nec_trace ((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data) 0 (Since wit_present (point 0) wit_present)"
    using itest by (auto simp: r\<Gamma>_nec_trace intro!: exI[of _ 0])
  show "\<not> rpos nec_trace ((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data) 0 (Since wit_present (point 0) wit_present)"
    by simp
qed
section \<open>The semantic frontier, witnessed\<close>

text \<open>Two witnesses place the frontier of RefinedTruth against the licence.  The first shows
  that the frontier is not compositional: excluded middle over the server predicate is decided
  at the node by every completion while both children stay disputed, so no bound stated one
  constructor at a time can generate the frontier, and the licence's local shape is not a
  stylistic choice.  The second shows that the frontier alone is not a sufficient discipline:
  a family bounded pointwise by the frontier can claim a pair whose verdict the monitor cannot
  deliver, because delivery runs through the guards beneath, and the guards read the children's
  claims.  The frontier bounds the soundness of claims; the child-shaped conditions carry the
  delivery half of the theorem.\<close>

lemma FV_frontier_fmls [simp]:
  "FV_tra wit_absent = {0}"
  "FV_tra (AntiJoin (Equality (Formula.Var 0) (Formula.Var 0)) wit_absent) = {0}"
  by (auto simp: sane_union_def sane_remdups_def List.maps_eq fv_trm_list_def)

text \<open>Excluded middle over the server atom, in the fragment: the disjunction of the predicate
  and its negation through an anti-join with a reflexive guard.  On the necessity trace the
  server fact is neither present nor settled at time-point 0, so the two exhibited completions
  disagree on both children, yet no completion can disagree on the node.\<close>

theorem frontier_lem_node:
  "(m, i) \<in> frontier_rt nec_trace
     (tra.Union wit_absent (AntiJoin (Equality (Formula.Var 0) (Formula.Var 0)) wit_absent))"
  unfolding frontier_rt_def by (auto simp: ooosat_def)

theorem frontier_lem_left:
  assumes key: "the (m 0) = EInt 0"
  shows "(m, 0) \<notin> frontier_rt nec_trace wit_absent"
proof
  assume mem: "(m, 0) \<in> frontier_rt nec_trace wit_absent"
  have ag: "env_agree (FV_tra wit_absent) m [EInt 0]"
    unfolding env_agree_def by (simp add: key)
  have "ooosat nec_sigma [EInt 0] 0 wit_absent \<longleftrightarrow> ooosat wit_sigma [EInt 0] 0 wit_absent"
    using mem rembed_nec_sigma rembed_nec_wit_sigma ag
    unfolding frontier_rt_def by blast
  thus False by (simp add: ooosat_def \<Gamma>_nec_sigma \<Gamma>_wit_sigma)
qed

theorem frontier_lem_right:
  assumes key: "the (m 0) = EInt 0"
  shows "(m, 0) \<notin> frontier_rt nec_trace
           (AntiJoin (Equality (Formula.Var 0) (Formula.Var 0)) wit_absent)"
proof
  assume mem: "(m, 0) \<in> frontier_rt nec_trace
                  (AntiJoin (Equality (Formula.Var 0) (Formula.Var 0)) wit_absent)"
  have ag: "env_agree (FV_tra (AntiJoin (Equality (Formula.Var 0) (Formula.Var 0)) wit_absent))
              m [EInt 0]"
    unfolding env_agree_def by (simp add: key)
  have "ooosat nec_sigma [EInt 0] 0
          (AntiJoin (Equality (Formula.Var 0) (Formula.Var 0)) wit_absent) \<longleftrightarrow>
        ooosat wit_sigma [EInt 0] 0
          (AntiJoin (Equality (Formula.Var 0) (Formula.Var 0)) wit_absent)"
    using mem rembed_nec_sigma rembed_nec_wit_sigma ag
    unfolding frontier_rt_def by blast
  thus False by (simp add: ooosat_def \<Gamma>_nec_sigma \<Gamma>_wit_sigma)
qed

text \<open>The delivery witness.  On the witness trace the server fact is settled and absent, so
  the anti-join with the reflexive guard is true in every completion, and the pair sits in the
  frontier.  The family that claims exactly this pair and nothing else is therefore bounded by
  the frontier, and the claimed verdict is true; the monitor is nonetheless silent, because the
  guard reads the family at the negated child and finds nothing.  Coherence correctly rejects
  the family, and the rejection is the content of the child-shaped conditions.\<close>

definition delivery_S :: "event_data settled" where
  "delivery_S \<psi> =
     (if \<psi> = AntiJoin (Equality (Formula.Var 0) (Formula.Var 0)) wit_absent
      then {((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 0)} else {})"

lemma delivery_verdict_true:
  assumes emb: "rembed wit_trace \<sigma>" and v0: "v ! 0 = EInt 0"
  shows "ooosat \<sigma> v 0 (AntiJoin (Equality (Formula.Var 0) (Formula.Var 0)) wit_absent)"
proof -
  have "(STR ''server'', [EInt 0]) \<notin> \<Gamma> \<sigma> 0"
  proof
    assume "(STR ''server'', [EInt 0]) \<in> \<Gamma> \<sigma> 0"
    moreover have "((STR ''server'', [EInt 0]), 0) \<in> rsettled wit_trace"
      by (simp add: rsettled_wit_trace)
    ultimately have "(STR ''server'', [EInt 0]) \<in> r\<Gamma> wit_trace 0"
      using emb unfolding rembed_def by blast
    thus False by (simp add: r\<Gamma>_wit_trace)
  qed
  thus ?thesis using v0 by (simp add: ooosat_def)
qed

theorem delivery_S_le_frontier: "delivery_S \<psi> \<subseteq> frontier_rt wit_trace \<psi>"
proof (rule subsetI)
  fix p assume "p \<in> delivery_S \<psi>"
  then have psi: "\<psi> = AntiJoin (Equality (Formula.Var 0) (Formula.Var 0)) wit_absent"
    and p: "p = ((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 0)"
    by (auto simp: delivery_S_def split: if_splits)
  have agree: "ooosat \<sigma> v 0 \<psi> \<longleftrightarrow> ooosat \<sigma>' v' 0 \<psi>"
    if e: "rembed wit_trace \<sigma>" and e': "rembed wit_trace \<sigma>'"
      and a: "env_agree (FV_tra \<psi>) (\<lambda>_. Some (EInt 0)) v"
      and a': "env_agree (FV_tra \<psi>) (\<lambda>_. Some (EInt 0)) v'"
    for \<sigma> \<sigma>' v v'
  proof -
    from a have "v ! 0 = EInt 0" by (simp add: psi env_agree_def)
    moreover from a' have "v' ! 0 = EInt 0" by (simp add: psi env_agree_def)
    ultimately show ?thesis
      using delivery_verdict_true[OF e] delivery_verdict_true[OF e'] by (simp add: psi)
  qed
  show "p \<in> frontier_rt wit_trace \<psi>"
    unfolding p frontier_rt_def using agree by blast
qed

theorem delivery_undeliverable:
  "\<not> ooomon_rt delivery_S wit_trace ((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data) 0
       (AntiJoin (Equality (Formula.Var 0) (Formula.Var 0)) wit_absent)"
  by (simp add: delivery_S_def)

theorem delivery_S_incoherent: "\<not> coherent_rt wit_trace delivery_S"
proof
  assume coh: "coherent_rt wit_trace delivery_S"
  have mem: "((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 0)
       \<in> delivery_S (AntiJoin (Equality (Formula.Var 0) (Formula.Var 0)) wit_absent)"
    by (simp add: delivery_S_def)
  show False
    using coh_AntiJoin[OF coh mem] by (auto simp: delivery_S_def r\<Gamma>_wit_trace)
qed

corollary frontier_bound_not_sufficient:
  "delivery_S \<psi> \<subseteq> frontier_rt wit_trace \<psi>"
  "((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 0)
     \<in> delivery_S (AntiJoin (Equality (Formula.Var 0) (Formula.Var 0)) wit_absent)"
  "ooosat wit_sigma [EInt 0] 0 (AntiJoin (Equality (Formula.Var 0) (Formula.Var 0)) wit_absent)"
  "\<not> ooomon_rt delivery_S wit_trace ((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data) 0
       (AntiJoin (Equality (Formula.Var 0) (Formula.Var 0)) wit_absent)"
proof -
  show "delivery_S \<psi> \<subseteq> frontier_rt wit_trace \<psi>" by (rule delivery_S_le_frontier)
  show "((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 0)
     \<in> delivery_S (AntiJoin (Equality (Formula.Var 0) (Formula.Var 0)) wit_absent)"
    by (simp add: delivery_S_def)
  show "ooosat wit_sigma [EInt 0] 0
          (AntiJoin (Equality (Formula.Var 0) (Formula.Var 0)) wit_absent)"
    by (rule delivery_verdict_true[OF rembed_wit_sigma]) simp
  show "\<not> ooomon_rt delivery_S wit_trace ((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data) 0
       (AntiJoin (Equality (Formula.Var 0) (Formula.Var 0)) wit_absent)"
    by (rule delivery_undeliverable)
qed

end
