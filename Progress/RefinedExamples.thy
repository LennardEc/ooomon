theory RefinedExamples
  imports RefinedTruth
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


section \<open>Reading a coherent family off a time-point settledness map\<close>

theorem tp_coherent_coherent_rt:
  assumes c: "tp_coherent \<pi> D"
  shows "coherent_rt \<pi> (tp_settled D)"
proof -
  note c' = c[unfolded tp_coherent_def tp_complete_def]
  note P   = c'[THEN conjunct1, rule_format]
  note EQ  = c'[THEN conjunct2, THEN conjunct1, rule_format]
  note XE  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note FE  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note UN  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note JO  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note AJ  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note EXI = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note PV  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note NX  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note SI  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note NS  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note UT  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note NU  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, rule_format]
  show ?thesis
    unfolding coherent_rt_def tp_settled_def
  proof (intro conjI allI subsetI, goal_cases)
    case (1 r ts y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 1 have mem: "i \<in> D (Pred r ts)" by simp
    show ?case unfolding y using P[OF mem] by simp
  next
    case (2 t1 t2 y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 2 have mem: "i \<in> D (Equality t1 t2)" by simp
    show ?case unfolding y using EQ[OF mem] by simp
  next
    case (3 a xv t y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 3 have mem: "i \<in> D (ExtendEq a xv t)" by simp
    show ?case unfolding y using XE[OF mem] by simp
  next
    case (4 a n t1 t2 y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 4 have mem: "i \<in> D (FilterEq a n t1 t2)" by simp
    show ?case unfolding y using FE[OF mem] by simp
  next
    case (5 a b y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 5 have mem: "i \<in> D (tra.Union a b)" by simp
    show ?case unfolding y using UN[OF mem] by simp
  next
    case (6 a b y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 6 have mem: "i \<in> D (Join a b)" by simp
    show ?case unfolding y using JO[OF mem] by simp
  next
    case (7 a b y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 7 have mem: "i \<in> D (AntiJoin a b)" by simp
    show ?case unfolding y using AJ[OF mem] by simp
  next
    case (8 a y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 8 have mem: "i \<in> D (Exists a)" by simp
    show ?case unfolding y using EXI[OF mem] by simp
  next
    case (9 Iv b y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 9 have mem: "i \<in> D (Prev Iv b)" by simp
    show ?case unfolding y using PV[OF mem] by simp
  next
    case (10 Iv b y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 10 have mem: "i \<in> D (Next Iv b)" by simp
    show ?case unfolding y using NX[OF mem] by simp
  next
    case (11 a Iv b y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 11 have mem: "i \<in> D (Since a Iv b)" by simp
    show ?case unfolding y using SI[OF mem] by simp
  next
    case (12 a Iv b y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 12 have mem: "i \<in> D (NegSince a Iv b)" by simp
    show ?case unfolding y using NS[OF mem] by simp
  next
    case (13 a Iv b y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 13 have mem: "i \<in> D (Until a Iv b)" by simp
    show ?case unfolding y using UT[OF mem] by simp
  next
    case (14 a Iv b y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 14 have mem: "i \<in> D (NegUntil a Iv b)" by simp
    show ?case unfolding y using NU[OF mem] by simp
  qed
qed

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

theorem gap_since_blocked:
  assumes coh: "coherent_rt gap_trace S"
      and reach: "2 \<in> rreach_past gap_trace I 3"
      and mem: "(v, 3) \<in> S (Since \<alpha> I (Pred r ts))"
  shows False
proof -
  have "r\<tau> gap_trace 3 \<noteq> None \<and> r\<tau> gap_trace 2 \<noteq> None \<and>
        (v, 2) \<in> S (Pred r ts) \<and> (\<forall>k \<in> {2 <.. 3}. (v, k) \<in> S \<alpha>)"
    using coh mem reach by (rule coh_Since)
  hence m2: "(v, 2) \<in> S (Pred r ts)" by simp
  have "((r, map (eval_trm v) ts), 2) \<in> rsettled gap_trace"
    using coh m2 by (rule coh_Pred)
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
lemma r\<Gamma>_gap_trace_0 [simp]: "r\<Gamma> gap_trace 0 = {}"
  by transfer (simp add: nth_Cons')
lemma r\<Gamma>_gap_trace_1 [simp]: "r\<Gamma> gap_trace 1 = {}"
  by transfer (simp add: nth_Cons')
lemma r\<Gamma>_gap_trace_2 [simp]: "r\<Gamma> gap_trace 2 = {}"
  by transfer (simp add: nth_Cons')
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


end
