theory Correct
  imports
    FilterEq
    ExtendEq
    Equality
    Exists
    Union
    Join
    AntiJoin
    Since
    Until
    TemporalSpecial
    NegativeSince
    NegativeUntil
begin
fun build :: "tra \<Rightarrow> event_data poperator" where
  "build (Pred p ts) = pred_op p ts"
| "build (Exists \<alpha>) = comp_op (\<lambda>k. build \<alpha>) (exists_op (fv_tra \<alpha>) Map.empty)"
| "build (FilterEq \<alpha> neg t1 t2) = comp_op (\<lambda>k. build \<alpha>) (filtereq_op (fv_tra \<alpha>) neg t1 t2)"
| "build (ExtendEq \<alpha> x t) = comp_op (\<lambda>k. build \<alpha>) (extendeq_op (fv_tra \<alpha>) (fv_tra (ExtendEq \<alpha> x t)) x t)"
| "build (Union \<alpha> \<beta>) = comp_op (\<lambda>k. if k = 1 then build \<alpha> else build \<beta>) (union_op (\<lambda>_. 0) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) Map.empty)"
| "build (Equality t1 t2) = equality_op t1 t2" 
| "build (Prev I \<beta>) = comp_op (\<lambda>k. build \<beta>) (prev_op 0 I [InfInterval 0 0] [])"
| "build (Next I \<beta>) = comp_op (\<lambda>k. build \<beta>) (next_op 0 I [InfInterval 0 0] [])"
| "build (Join \<alpha> \<beta>) = comp_op (\<lambda>k. if k = 1 then build \<alpha> else build \<beta>) (join_op (\<lambda>_. 0) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) (\<lambda>_. Map.empty))"
| "build (AntiJoin \<alpha> \<beta>) = comp_op (\<lambda>k. if k = 1 then build \<alpha> else build \<beta>) (antijoin_op (\<lambda>_. 0) (perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)) (\<lambda>_. Map.empty))"
| "build (Since \<alpha> I \<beta>) = comp_op (\<lambda>k. if k = 1 then build \<alpha> else build \<beta>) (since_op (\<lambda>_. 0) (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I 
              [InfInterval 0 0] (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty)"
| "build (Until \<alpha> I \<beta>) = comp_op (\<lambda>k. if k = 1 then build \<alpha> else build \<beta>) (until_op (\<lambda>_. 0) (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I 
              [InfInterval 0 0] (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty)"
| "build (NegSince \<alpha> I \<beta>) = comp_op (\<lambda>k. if k = 1 then build \<alpha> else build \<beta>) (neg_since_op (\<lambda>_. 0) (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I 
              [InfInterval 0 0] (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty)"
| "build (NegUntil \<alpha> I \<beta>) = comp_op (\<lambda>k. if k = 1 then build \<alpha> else build \<beta>) (neg_until_op (\<lambda>_. 0) (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I 
              [InfInterval 0 0] (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty)"

inductive wf_state where
  wf_Pred: "M_Pred = pred_op p ts \<Longrightarrow> (\<forall>t \<in> set ts. Formula.is_Const t \<or> Formula.is_Var t) \<Longrightarrow> wf_state \<pi> M_Pred (Pred p ts)"
| wf_Join: "M_Join = comp_op (\<lambda>k. if k = 1 then M_\<alpha> else M_\<beta>) (join_op f attrs bufs) \<Longrightarrow>
    wf_state \<pi> M_\<alpha> \<alpha> \<Longrightarrow>
    wf_state \<pi> M_\<beta> \<beta> \<Longrightarrow>
    wf_join \<pi> \<alpha> \<beta> f attrs bufs \<Longrightarrow>
    wf_state \<pi> M_Join (Join \<alpha> \<beta>)"
| wf_AntiJoin: "M_AntiJoin = comp_op (\<lambda>k. if k = 1 then M_\<alpha> else M_\<beta>) (antijoin_op f proj bufs) \<Longrightarrow>
    wf_state \<pi> M_\<alpha> \<alpha> \<Longrightarrow>
    wf_state \<pi> M_\<beta> \<beta> \<Longrightarrow>
    wf_antijoin \<pi> \<alpha> \<beta> f proj attrs bufs \<Longrightarrow>
    wf_state \<pi> M_AntiJoin (AntiJoin \<alpha> \<beta>)"
| wf_Union: "M_Union = comp_op (\<lambda>k. if k = 1 then M_\<alpha> else M_\<beta>) (union_op f attrs X) \<Longrightarrow>
    wf_state \<pi> M_\<alpha> \<alpha> \<Longrightarrow>
    wf_state \<pi> M_\<beta> \<beta> \<Longrightarrow>
    wf_union \<pi> \<alpha> \<beta> f attrs X \<Longrightarrow>
   wf_state \<pi> M_Union (Union \<alpha> \<beta>)"
| wf_Since: "M_Since = comp_op (\<lambda>k. if k = 1 then M_\<alpha> else M_\<beta>) (since_op f proj I obs attrs back_index sats_seqs) \<Longrightarrow>
  wf_state \<pi> M_\<alpha> \<alpha> \<Longrightarrow>
   wf_state \<pi> M_\<beta> \<beta> \<Longrightarrow>
   wf_since_gc \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<Longrightarrow>
   wf_state \<pi> M_Since (Since \<alpha> I \<beta>)"
| wf_Until: "M_Until = comp_op (\<lambda>k. if k = 1 then M_\<alpha> else M_\<beta>) (until_op f proj I obs attrs back_index sats_seqs) \<Longrightarrow>
  wf_state \<pi> M_\<alpha> \<alpha> \<Longrightarrow>
   wf_state \<pi> M_\<beta> \<beta> \<Longrightarrow>
   wf_until_gc \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<Longrightarrow>
   wf_state \<pi> M_Until (Until \<alpha> I \<beta>)"
| wf_Exists: "M_Exists = comp_op (\<lambda>k. M_\<alpha>) (exists_op attrs bufs) \<Longrightarrow>
    wf_state \<pi> M_\<alpha> \<alpha> \<Longrightarrow>
    wf_exists \<pi> \<alpha> attrs bufs \<Longrightarrow>
   wf_state \<pi> M_Exists (Exists \<alpha>)"
| wf_FilterEq: "M_FilterEq = comp_op (\<lambda>k. M_\<alpha>) (filtereq_op attrs neg t1 t2) \<Longrightarrow>
    wf_state \<pi> M_\<alpha> \<alpha> \<Longrightarrow>
    attrs = fv_tra \<alpha> \<Longrightarrow>
    Formula.fv_trm t1 \<subseteq> FV_tra \<alpha> \<Longrightarrow>
    Formula.fv_trm t2 \<subseteq> FV_tra \<alpha> \<Longrightarrow>
   wf_state \<pi> M_FilterEq (FilterEq \<alpha> neg t1 t2)"
| wf_ExtendEq: "M_ExtendEq = comp_op (\<lambda>k. M_\<alpha>) (extendeq_op attrs out_attrs x t) \<Longrightarrow>
    wf_state \<pi> M_\<alpha> \<alpha> \<Longrightarrow>
    attrs = fv_tra \<alpha> \<Longrightarrow>
    out_attrs = fv_tra (ExtendEq \<alpha> x t) \<Longrightarrow>
    Formula.fv_trm t \<subseteq> FV_tra \<alpha> \<Longrightarrow>
   wf_state \<pi> M_ExtendEq (ExtendEq \<alpha> x t)"
| wf_Equality: "M_Equality = equality_op t1 t2 \<Longrightarrow>   
    wf_tra (Equality t1 t2) \<Longrightarrow>
    wf_state \<pi> M_Equality (Equality t1 t2)"
| wf_NegSince: "M_NegSince = comp_op (\<lambda>k. if k = 1 then M_\<alpha> else M_\<beta>) (neg_since_op f proj I obs attrs back_index sats_seqs) \<Longrightarrow>
  wf_state \<pi> M_\<alpha> \<alpha> \<Longrightarrow>
   wf_state \<pi> M_\<beta> \<beta> \<Longrightarrow>
   wf_negsince_gc \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<Longrightarrow>
   wf_state \<pi> M_NegSince (NegSince \<alpha> I \<beta>)"
| wf_NegUntil: "M_NegUntil = comp_op (\<lambda>k. if k = 1 then M_\<alpha> else M_\<beta>) (neg_until_op f proj I obs attrs back_index sats_seqs) \<Longrightarrow>
  wf_state \<pi> M_\<alpha> \<alpha> \<Longrightarrow>
   wf_state \<pi> M_\<beta> \<beta> \<Longrightarrow>
   wf_neguntil_gc \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<Longrightarrow>
   wf_state \<pi> M_NegUntil (NegUntil \<alpha> I \<beta>)"
| wf_Prev: "M_Prev = comp_op (\<lambda>k. M_\<beta>) (prev_op f I obs pend) \<Longrightarrow>
    wf_state \<pi> M_\<beta> \<beta> \<Longrightarrow>
    wf_special \<pi> Temporal.Past \<beta> I f obs pend \<Longrightarrow>
   wf_state \<pi> M_Prev (Prev I \<beta>)"
| wf_Next: "M_Next = comp_op (\<lambda>k. M_\<beta>) (next_op f I obs pend) \<Longrightarrow>
    wf_state \<pi> M_\<beta> \<beta> \<Longrightarrow>
    wf_special \<pi> Temporal.Future \<beta> I f obs pend \<Longrightarrow>
   wf_state \<pi> M_Next (Next I \<beta>)"

lemma extend_pinput_oooverdicts:
  assumes "extend_pinput input \<pi> = Some \<pi>'"
  shows "oooverdicts \<pi> \<alpha> \<subseteq> oooverdicts \<pi>' \<alpha>"
  using assms by (auto simp: oooverdicts_def dest: extend_pinput_ooomon)

lemma wm_until_op_eq_wm_neguntil:
  assumes refl: "obs_reflects_trace \<pi> obs"
  shows "wm_until_op I obs (min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)) = wm \<pi> (NegUntil \<alpha> I \<beta>)"
proof -
  have ats: "\<And>k. approximate_ts k obs = oooTsInterval \<pi> k" using refl unfolding obs_reflects_trace_def by blast
  have up: "\<And>j. snd (approximate_ts j obs) = oooupper \<pi> j" using ats by (simp add: oooTsInterval_def)
  have rng: "\<And>k. k < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>) \<Longrightarrow> k < wm_pred \<pi>"
    by (meson less_le_trans min.cobounded1 wm_wm_pred)
  have low: "\<And>l. l < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>) \<Longrightarrow> enat (fst (approximate_ts l obs)) = enat (the (ooo\<tau> \<pi> l))"
  proof -
    fix l assume l: "l < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)"
    from rng[OF l] obtain t where "ooo\<tau> \<pi> l = Some t" using nonzero_wm_pred_ooo\<tau> by blast
    thus "enat (fst (approximate_ts l obs)) = enat (the (ooo\<tau> \<pi> l))"
      using ats by (simp add: oooTsInterval_def ooo\<tau>_Some_eq_ooolower)
  qed
  have seteq: "{i. \<forall>l < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>). enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts i obs) + right I}
             = {i. \<forall>k. k < wm_pred \<pi> \<and> k < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>) \<longrightarrow> oooupper \<pi> i + right I \<ge> the (ooo\<tau> \<pi> k)}"
  proof (intro Collect_cong iffI allI impI)
    fix i k
    assume L: "\<forall>l < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>). enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts i obs) + right I"
      and k: "k < wm_pred \<pi> \<and> k < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)"
    from L k have "enat (fst (approximate_ts k obs)) \<le> snd (approximate_ts i obs) + right I" by blast
    thus "the (ooo\<tau> \<pi> k) \<le> oooupper \<pi> i + right I" using low[OF conjunct2[OF k]] up by simp
  next
    fix i l
    assume R: "\<forall>k. k < wm_pred \<pi> \<and> k < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>) \<longrightarrow> oooupper \<pi> i + right I \<ge> the (ooo\<tau> \<pi> k)"
      and l: "l < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)"
    from R l rng[OF l] have "the (ooo\<tau> \<pi> l) \<le> oooupper \<pi> i + right I" by blast
    thus "enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts i obs) + right I" using low[OF l] up by simp
  qed
  show ?thesis unfolding wm.simps wm_until_op_def by (rule arg_cong[where f=Inf, OF seteq])
qed

lemma special_step_correct_core:
  assumes wfs:  "wf_special \<pi> mode \<beta> I f obs pend"
      and ext:  "extend_pinput input \<pi> = Some \<pi>'"
      and val\<beta>: "valid_outputs (wm \<pi> \<beta>) (length (fv_tra \<beta>)) out_\<beta>"
      and out\<beta>: "{(v, i). output.Val i v \<in> set out_\<beta>} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
      and adv\<beta>: "valid_Adv {i. output.Adv i \<in> set out_\<beta>} (wm \<pi> \<beta>) (wm \<pi>' \<beta>)"
      and sTS:  "steps (special_op mode f I obs pend) (ii input) = (vsi, P1)"
      and sV:   "steps P1 (map (oi (0::1)) out_\<beta>) = (vs2, P2)"
  shows "(\<exists>obs1 pend2. P2 = special_op mode (wm \<pi>' \<beta>) I obs1 pend2 \<and> wf_special \<pi>' mode \<beta> I (wm \<pi>' \<beta>) obs1 pend2) \<and>
     valid_outputs (special_W mode (wm \<pi> \<beta>)) (length (fv_tra \<beta>)) (vsi @ vs2) \<and>
     {(v, i). output.Val i v \<in> set (vsi @ vs2)} = oooverdicts \<pi>' (special_form mode I \<beta>) - oooverdicts \<pi> (special_form mode I \<beta>) \<and>
     valid_Adv {i. output.Adv i \<in> set (vsi @ vs2)} (special_W mode (wm \<pi> \<beta>)) (special_W mode (wm \<pi>' \<beta>))"
proof -
  from wfs have feq: "f = wm \<pi> \<beta>"
    and wfsi: "wf_speciali mode (wm \<pi> \<beta>) (oooverdicts \<pi> \<beta>) I obs pend"
    by (auto simp: wf_special_def)
  have refl: "obs_reflects_trace \<pi> obs" by (rule wf_special_imp_obs_reflects[OF wfs])
  have wfobs: "wf_obs_seq obs" using wfsi by (simp add: wf_speciali_def)
  have A: "\<exists>obs1 pend1. P1 = special_op mode (wm \<pi> \<beta>) I obs1 pend1 \<and>
      wf_speciali mode (wm \<pi> \<beta>) (oooverdicts \<pi> \<beta>) I obs1 pend1 \<and>
      obs_reflects_trace \<pi>' obs1 \<and>
      {(v, i). output.Val i v \<in> set vsi} = special_emitted mode I obs1 (oooverdicts \<pi> \<beta>) - special_emitted mode I obs (oooverdicts \<pi> \<beta>) \<and>
      (\<forall>x \<in> set vsi. \<exists>i w. x = output.Val i w \<and> special_W mode (wm \<pi> \<beta>) \<le> i \<and> length w = length (fv_tra \<beta>)) \<and>
      special_emitted mode I obs (oooverdicts \<pi> \<beta>) \<subseteq> special_emitted mode I obs1 (oooverdicts \<pi> \<beta>)"
  proof (cases input)
    case (Val p i v)
    have e: "vsi = []" "P1 = special_op mode f I obs pend" using sTS Val by (auto simp: steps_def)
    have refl': "obs_reflects_trace \<pi>' obs" using obs_reflects_Val[OF refl] ext Val by blast
    show ?thesis using e feq wfsi refl' by auto
  next
    case (Adv i)
    have e: "vsi = []" "P1 = special_op mode f I obs pend" using sTS Adv by (auto simp: steps_def)
    have refl': "obs_reflects_trace \<pi>' obs" using obs_reflects_Adv[OF refl] ext Adv by blast
    show ?thesis using e feq wfsi refl' by auto
  next
    case (TS tp t)
    have ext': "extend_pinput (pinput.TS tp t) \<pi> = Some \<pi>'" using ext TS by simp
    have conds: "(\<forall>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u)
       \<and> fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> t
       \<and> enat t \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      by (rule obs_reflects_TS_conditions[OF refl wfobs ext'])
    have notlit: "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
      and tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> t"
      and tshi: "enat t \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      using conds by blast+
    have ats: "\<And>k. approximate_ts k obs = oooTsInterval \<pi> k"
      using refl unfolding obs_reflects_trace_def by blast
    have exb: "\<And>p. p < wm \<pi> \<beta> \<Longrightarrow> snd (approximate_ts p obs) = enat (fst (approximate_ts p obs))"
    proof -
      fix p assume "p < wm \<pi> \<beta>"
      hence "p < wm_pred \<pi>" using wm_wm_pred[of \<pi> \<beta>] by (meson order_less_le_trans)
      then obtain y where "ooo\<tau> \<pi> p = Some y" using nonzero_wm_pred_ooo\<tau> by auto
      hence "oooTsInterval \<pi> p = (y, enat y)"
        by (simp add: oooTsInterval_def ooo\<tau>_Some_eq_ooolower ooo\<tau>_Some_eq_oooupper)
      thus "snd (approximate_ts p obs) = enat (fst (approximate_ts p obs))" by (simp add: ats)
    qed
    have sTS': "step (special_op mode f I obs pend) (input.TS tp t) = (vsi, P1)"
      using sTS TS by (simp add: steps_One)
    from special_op_step_TS[OF wfsi[folded feq] notlit tslo tshi exb[folded feq] sTS']
    obtain pend1 where P1eq: "P1 = special_op mode f I (insert_into_obsseq tp t obs) pend1"
      and wf1: "wf_speciali mode f (oooverdicts \<pi> \<beta>) I (insert_into_obsseq tp t obs) pend1"
      and vsiV: "{(w, i). output.Val i w \<in> set vsi}
        = special_emitted mode I (insert_into_obsseq tp t obs) (oooverdicts \<pi> \<beta>) - special_emitted mode I obs (oooverdicts \<pi> \<beta>)"
      and vsiS: "\<forall>x \<in> set vsi. \<exists>i w. x = output.Val i w"
      and vsiB: "\<forall>i w. output.Val i w \<in> set vsi \<longrightarrow> special_W mode f \<le> i \<and> (\<exists>j. (w, j) \<in> oooverdicts \<pi> \<beta>)"
      unfolding feq[symmetric] by blast
    have refl': "obs_reflects_trace \<pi>' (insert_into_obsseq tp t obs)"
      by (rule obs_reflects_TS[OF refl wfobs ext'])
    have mono: "special_emitted mode I obs (oooverdicts \<pi> \<beta>) \<subseteq> special_emitted mode I (insert_into_obsseq tp t obs) (oooverdicts \<pi> \<beta>)"
      by (rule special_emitted_obs_mono[OF wfobs notlit tslo tshi])
    have vsiSB: "\<forall>x \<in> set vsi. \<exists>i w. x = output.Val i w \<and> special_W mode (wm \<pi> \<beta>) \<le> i \<and> length w = length (fv_tra \<beta>)"
    proof
      fix x assume x: "x \<in> set vsi"
      then obtain i w where xe: "x = output.Val i w" using vsiS by blast
      hence "output.Val i w \<in> set vsi" using x by simp
      hence "special_W mode f \<le> i" and "\<exists>j. (w, j) \<in> oooverdicts \<pi> \<beta>" using vsiB by blast+
      thus "\<exists>i w. x = output.Val i w \<and> special_W mode (wm \<pi> \<beta>) \<le> i \<and> length w = length (fv_tra \<beta>)"
        using xe feq oooverdicts_length by blast
    qed
    show ?thesis using P1eq wf1 vsiV vsiSB mono feq refl' by blast
  qed
  then obtain obs1 pend1 where P1eq: "P1 = special_op mode (wm \<pi> \<beta>) I obs1 pend1"
    and wf1: "wf_speciali mode (wm \<pi> \<beta>) (oooverdicts \<pi> \<beta>) I obs1 pend1"
    and refl1: "obs_reflects_trace \<pi>' obs1"
    and vsiV: "{(v, i). output.Val i v \<in> set vsi}
        = special_emitted mode I obs1 (oooverdicts \<pi> \<beta>) - special_emitted mode I obs (oooverdicts \<pi> \<beta>)"
    and vsiSB: "\<forall>x \<in> set vsi. \<exists>i w. x = output.Val i w \<and> special_W mode (wm \<pi> \<beta>) \<le> i \<and> length w = length (fv_tra \<beta>)"
    and monoE: "special_emitted mode I obs (oooverdicts \<pi> \<beta>) \<subseteq> special_emitted mode I obs1 (oooverdicts \<pi> \<beta>)"
    by blast
  from special_op_steps[OF wf1 val\<beta> sV[unfolded P1eq]]
  obtain pend2 where
      vo2: "valid_outputs (special_W mode (wm \<pi> \<beta>)) (length (fv_tra \<beta>)) vs2"
      and P2eq: "P2 = special_op mode (Max (insert (wm \<pi> \<beta>) {i. output.Adv i \<in> set out_\<beta>})) I obs1 pend2"
      and wf2: "wf_speciali mode (Max (insert (wm \<pi> \<beta>) {i. output.Adv i \<in> set out_\<beta>}))
                  (oooverdicts \<pi> \<beta> \<union> {(w, i). output.Val i w \<in> set out_\<beta>}) I obs1 pend2"
      and un2: "{(w, i). output.Val i w \<in> set vs2} \<union> special_emitted mode I obs1 (oooverdicts \<pi> \<beta>)
        = special_emitted mode I obs1 (oooverdicts \<pi> \<beta> \<union> {(w, i). output.Val i w \<in> set out_\<beta>})"
      and sub2: "{(w, i). output.Val i w \<in> set vs2} \<subseteq> special_emitted mode I obs1 {(w, i). output.Val i w \<in> set out_\<beta>}"
      and adv2: "valid_Adv {i. output.Adv i \<in> set vs2} (special_W mode (wm \<pi> \<beta>))
                  (special_W mode (Max (insert (wm \<pi> \<beta>) {i. output.Adv i \<in> set out_\<beta>})))"
    by blast
  have wm_le: "wm \<pi> \<beta> \<le> wm \<pi>' \<beta>" using ext by (rule extend_pinput_wm)
  have Max_eq: "Max (insert (wm \<pi> \<beta>) {i. output.Adv i \<in> set out_\<beta>}) = wm \<pi>' \<beta>"
    using Max_insert_Adv_eq[OF adv\<beta> wm_le] by simp
  have exact: "oooverdicts \<pi> \<beta> \<union> {(v, i). output.Val i v \<in> set out_\<beta>} = oooverdicts \<pi>' \<beta>"
    using out\<beta> ext by (auto dest: extend_pinput_oooverdicts)
  define E where "E = special_emitted mode I obs (oooverdicts \<pi> \<beta>)"
  define E1 where "E1 = special_emitted mode I obs1 (oooverdicts \<pi> \<beta>)"
  define E' where "E' = special_emitted mode I obs1 (oooverdicts \<pi>' \<beta>)"
  have EO: "E = oooverdicts \<pi> (special_form mode I \<beta>)"
    unfolding E_def by (simp add: oooverdicts_special_qualifies[OF refl])
  have EO': "E' = oooverdicts \<pi>' (special_form mode I \<beta>)"
    unfolding E'_def by (simp add: oooverdicts_special_qualifies[OF refl1])
  have EE1: "E \<subseteq> E1" using monoE unfolding E_def E1_def .
  have E1E': "E1 \<subseteq> E'" unfolding E1_def E'_def
    by (rule special_emitted_mono) (use exact in blast)
  have unE: "{(w, i). output.Val i w \<in> set vs2} \<union> E1 = E'"
    using un2 unfolding E1_def E'_def exact .
  have C1: "\<exists>obs1 pend2. P2 = special_op mode (wm \<pi>' \<beta>) I obs1 pend2 \<and> wf_special \<pi>' mode \<beta> I (wm \<pi>' \<beta>) obs1 pend2"
  proof (intro exI conjI)
    show "P2 = special_op mode (wm \<pi>' \<beta>) I obs1 pend2" using P2eq Max_eq by simp
    show "wf_special \<pi>' mode \<beta> I (wm \<pi>' \<beta>) obs1 pend2"
      unfolding wf_special_def
      using wf2 Max_eq exact refl1 unfolding obs_reflects_trace_def by fastforce
  qed
  have C2: "valid_outputs (special_W mode (wm \<pi> \<beta>)) (length (fv_tra \<beta>)) (vsi @ vs2)"
    by (rule valid_outputs_Val_prefix[OF vsiSB vo2])
  have C3: "{(v, i). output.Val i v \<in> set (vsi @ vs2)} = oooverdicts \<pi>' (special_form mode I \<beta>) - oooverdicts \<pi> (special_form mode I \<beta>)"
  proof -
    have outsplit: "{(v, i). output.Val i v \<in> set (vsi @ vs2)}
      = {(v, i). output.Val i v \<in> set vsi} \<union> {(v, i). output.Val i v \<in> set vs2}" by auto
    have unA: "{(v, i). output.Val i v \<in> set (vsi @ vs2)} \<union> E = E'"
      unfolding outsplit using vsiV[folded E_def E1_def] unE EE1 E1E' by auto
    have d1: "{(v, i). output.Val i v \<in> set vsi} \<inter> E = {}"
      using vsiV[folded E_def E1_def] by auto
    have dfresh: "{(w, i). output.Val i w \<in> set out_\<beta>} \<inter> oooverdicts \<pi> \<beta> = {}"
      using out\<beta> by auto
    have d2: "{(v, i). output.Val i v \<in> set vs2} \<inter> E = {}"
      using sub2 special_emitted_disjoint[OF dfresh, of mode I obs1 obs] unfolding E_def by blast
    have dis: "{(v, i). output.Val i v \<in> set (vsi @ vs2)} \<inter> E = {}"
      unfolding outsplit using d1 d2 by blast
    show ?thesis using unA dis unfolding EO[symmetric] EO'[symmetric] by blast
  qed
  have C4: "valid_Adv {i. output.Adv i \<in> set (vsi @ vs2)} (special_W mode (wm \<pi> \<beta>)) (special_W mode (wm \<pi>' \<beta>))"
  proof -
    have noadv: "{i. output.Adv i \<in> set vsi} = {}" using vsiSB by fastforce
    have "{i. output.Adv i \<in> set (vsi @ vs2)} = {i. output.Adv i \<in> set vs2}" using noadv by auto
    thus ?thesis using adv2 Max_eq by simp
  qed
  show ?thesis using C1 C2 C3 C4 by blast
qed

lemma oi_append_sets:
  "{i. input.Adv (1::2) i \<in> set (map (oi 2) bs @ map (oi 1) as)} = {i. output.Adv i \<in> set as}"
  "{i. input.Adv (2::2) i \<in> set (map (oi 2) bs @ map (oi 1) as)} = {i. output.Adv i \<in> set bs}"
  "{(v, i). input.Val (1::2) i v \<in> set (map (oi 2) bs @ map (oi 1) as)} = {(v, i). output.Val i v \<in> set as}"
  "{(v, i). input.Val (2::2) i v \<in> set (map (oi 2) bs @ map (oi 1) as)} = {(v, i). output.Val i v \<in> set bs}"
  by auto

lemma oi_append_mem:
  "(input.Adv (1::2) i \<in> set (map (oi 2) bs @ map (oi 1) as)) = (output.Adv i \<in> set as)"
  "(input.Adv (2::2) i \<in> set (map (oi 2) bs @ map (oi 1) as)) = (output.Adv i \<in> set bs)"
  "(input.Val (1::2) i v \<in> set (map (oi 2) bs @ map (oi 1) as)) = (output.Val i v \<in> set as)"
  "(input.Val (2::2) i v \<in> set (map (oi 2) bs @ map (oi 1) as)) = (output.Val i v \<in> set bs)"
  by auto

lemma wf_antijoiniD:
  "wf_antijoini (wm \<pi> \<alpha>) (wm \<pi> \<beta>)
      {(v, tp) \<in> ANTIJOIN proj (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>). tp \<ge> wm \<pi> \<beta>} (oooverdicts \<pi> \<beta>)
      \<alpha> \<beta> f proj attrs bufs
   \<Longrightarrow> wf_antijoin \<pi> \<alpha> \<beta> f proj attrs bufs"
  by (auto simp: wf_antijoin_def wf_antijoini_def ANTIJOIN_alt)

lemma antijoin_buf1_bridge:
  fixes wm_\<beta> wm_\<beta>' :: "'a :: preorder"
  assumes wmle: "wm_\<beta> \<le> wm_\<beta>'" and A\<beta>': "A\<beta>' = A\<beta> \<union> X\<beta>" and A\<alpha>': "A\<alpha>' = A\<alpha> \<union> X\<alpha>"
  shows "{(v, tp) \<in> ANTIJOIN proj
            ({(v, tp) \<in> ANTIJOIN proj A\<alpha> A\<beta>. wm_\<beta> \<le> tp} \<union> {(v, i) \<in> X\<alpha>. wm_\<beta>' \<le> i}) A\<beta>'.
          wm_\<beta>' \<le> tp \<and> (proj v, tp) \<notin> A\<beta>'}
       = {(v, tp) \<in> ANTIJOIN proj A\<alpha>' A\<beta>'. wm_\<beta>' \<le> tp}"
  using assms by (auto simp: ANTIJOIN_alt intro: order_trans[OF wmle])

(* distinct out *)
lemma step_correct: "wf_state \<pi> M \<phi> \<Longrightarrow> extend_pinput input \<pi> = Some \<pi>' \<Longrightarrow> step M input = (out, M') \<Longrightarrow> 
  wf_state \<pi>' M' \<phi> \<and>
  valid_outputs (wm \<pi> \<phi>) (card (FV_tra \<phi>)) out \<and>
  {(v, i). Val i v \<in> set out} = oooverdicts \<pi>' \<phi> - oooverdicts \<pi> \<phi> \<and>
  valid_Adv {i. Adv i \<in> set out} (wm \<pi> \<phi>) (wm \<pi>' \<phi>)"
proof (induct \<pi> M \<phi> arbitrary: input \<pi>' out M' rule: wf_state.induct)
  case (wf_Pred M_Pred pred terms \<pi>)
  show ?case
  proof (cases input)
    case (Val q i v)
    have step: "step M_Pred input = (if pred = q then map (output.Val i) (match terms v) else [], pred_op pred terms)"
      using wf_Pred(1) Val by simp
    with wf_Pred(4) have out: "out = (if pred = q then map (output.Val i) (match terms v) else [])"
      and m': "M' = pred_op pred terms" by auto
    have wf: "wf_state \<pi>' M' (Pred pred terms)"
      unfolding m' by (rule wf_state.wf_Pred[OF refl wf_Pred(2)])
    have le: "wm_pred \<pi> \<le> i" using wf_Pred(3) Val by (simp add: extend_pinput_Val_wm_pred_le)
    have wm': "wm \<pi>' (Pred pred terms) = wm \<pi> (Pred pred terms)"
      using wf_Pred(3) Val by (simp add: extend_pinput_Val_wm_pred)
    have fvname: "fv_tra (Pred STR '''' terms) = fv_tra (Pred pred terms)" by simp
    have vals: "\<And>w. output.Val i w \<in> set out \<Longrightarrow> length w = card (FV_tra (Pred pred terms))"
      unfolding out by (auto simp del: fv_tra_simps simp: fvname distinct_card[OF distinct_fv_tra] split: option.splits if_splits)
    have vo: "valid_outputs (wm \<pi> (Pred pred terms)) (card (FV_tra (Pred pred terms))) out"
      unfolding out using le vals[unfolded out]
      by (auto split: option.splits if_splits intro!: valid_outputs_all_Val)
    have va: "valid_Adv {j. output.Adv j \<in> set out} (wm \<pi> (Pred pred terms)) (wm \<pi>' (Pred pred terms))"
      unfolding out wm' by (auto split: option.splits if_splits)
    have gam: "ooo\<Gamma> \<pi>' j = (if i = j then ooo\<Gamma> \<pi> j \<union> {(q, v)} else ooo\<Gamma> \<pi> j)" for j
      by (rule extend_pinput_Val_ooo\<Gamma>[OF wf_Pred(3)[unfolded Val]])
    have gnew: "(q, v) \<notin> ooo\<Gamma> \<pi> i"
      by (rule extend_pinput_Val_ooo\<Gamma>_new[OF wf_Pred(3)[unfolded Val]])
    have oe: "{(w, j). output.Val j w \<in> set out} = oooverdicts \<pi>' (Pred pred terms) - oooverdicts \<pi> (Pred pred terms)"
    proof (cases "pred = q")
      case False
      then have "out = []" unfolding out by simp
      moreover have "oooverdicts \<pi>' (Pred pred terms) = oooverdicts \<pi> (Pred pred terms)"
        using False by (auto simp: oooverdicts_def gam)
      ultimately show ?thesis by simp
    next
      case True
      show ?thesis
      proof (cases "Monitor.match terms v")
        case None
        have o: "out = []" unfolding out using True None by simp
        have vc': "\<forall>t\<in>set terms. trm.is_Var t \<or> trm.is_Const t" using wf_Pred(2) by blast
        have nomatch: "map (eval_trm u) terms \<noteq> v" if "FV_tra (Pred pred terms) \<subseteq> dom u" for u
          using match_NoneD[OF None vc'] that
          by (auto simp: fvname[symmetric] dest: map_eq_imp_length_eq)
        have "oooverdicts \<pi>' (Pred pred terms) = oooverdicts \<pi> (Pred pred terms)"
          using gam gnew True nomatch by (auto simp: oooverdicts_def)
        then show ?thesis unfolding o by simp
      next
        case (Some f)
        have vc': "\<forall>t\<in>set terms. trm.is_Var t \<or> trm.is_Const t" using wf_Pred(2) by blast
        have sd: "dom f = FV_tra (Pred pred terms)" "map (eval_trm f) terms = v"
          using match_SomeD[OF Some vc'] by (auto simp: fvname[symmetric])
        have o: "out = [output.Val i (map (the o f) (fv_tra (Pred pred terms)))]"
          unfolding out using True Some by (simp add: fvname)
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
        have diff: "oooverdicts \<pi>' (Pred pred terms) - oooverdicts \<pi> (Pred pred terms)
            = {(map (the o f) (fv_tra (Pred pred terms)), i)}"
        proof (intro equalityI subsetI)
          fix x assume "x \<in> oooverdicts \<pi>' (Pred pred terms) - oooverdicts \<pi> (Pred pred terms)"
          then obtain u j where u: "x = (map (the o u) (fv_tra (Pred pred terms)), j)"
              "(pred, map (eval_trm u) terms) \<in> ooo\<Gamma> \<pi>' j" "FV_tra (Pred pred terms) \<subseteq> dom u"
              and ni: "(map (the o u) (fv_tra (Pred pred terms)), j) \<notin> oooverdicts \<pi> (Pred pred terms)"
            by (auto simp: oooverdicts_def) metis
          have "(pred, map (eval_trm u) terms) \<notin> ooo\<Gamma> \<pi> j"
            using u(3) ni by (auto simp: oooverdicts_def)
          with u(2) gam True have "j = i" "map (eval_trm u) terms = v" by (auto split: if_splits)
          then show "x \<in> {(map (the o f) (fv_tra (Pred pred terms)), i)}" using u(1) vw by simp
        next
          fix x assume "x \<in> {(map (the o f) (fv_tra (Pred pred terms)), i)}"
          then have x: "x = (map (the o f) (fv_tra (Pred pred terms)), i)" by simp
          have in': "x \<in> oooverdicts \<pi>' (Pred pred terms)"
            unfolding x using sd gam True by (auto simp: oooverdicts_def) blast
          have "x \<notin> oooverdicts \<pi> (Pred pred terms)"
          proof
            assume "x \<in> oooverdicts \<pi> (Pred pred terms)"
            then obtain u where "map (the o u) (fv_tra (Pred pred terms)) = map (the o f) (fv_tra (Pred pred terms))"
                "(pred, map (eval_trm u) terms) \<in> ooo\<Gamma> \<pi> i" "FV_tra (Pred pred terms) \<subseteq> dom u"
              unfolding x by (auto simp: oooverdicts_def) blast
            then have "(q, v) \<in> ooo\<Gamma> \<pi> i" using veval True by simp
            with gnew show False by simp
          qed
          with in' show "x \<in> oooverdicts \<pi>' (Pred pred terms) - oooverdicts \<pi> (Pred pred terms)" by simp
        qed
        show ?thesis unfolding o using diff by auto
      qed
    qed
    from wf vo oe va show ?thesis by blast
  next
    case (Adv i)
    have step: "step M_Pred input = ([output.Adv i], pred_op pred terms)"
      using wf_Pred(1) Adv by simp
    with wf_Pred(4) have out: "out = [output.Adv i]" and m': "M' = pred_op pred terms" by auto
    have wf: "wf_state \<pi>' M' (Pred pred terms)"
      unfolding m' by (rule wf_state.wf_Pred[OF refl wf_Pred(2)])
    have lt: "wm_pred \<pi> < i" using wf_Pred(3) Adv by (simp add: extend_pinput_Adv_wm_pred_le)
    have wm': "wm \<pi>' (Pred pred terms) = i" using wf_Pred(3) Adv by (simp add: extend_pinput_Adv_wm_pred)
    have vo: "valid_outputs (wm \<pi> (Pred pred terms)) (card (FV_tra (Pred pred terms))) out"
      unfolding out using lt by simp
    have oe: "{(w, j). output.Val j w \<in> set out} = oooverdicts \<pi>' (Pred pred terms) - oooverdicts \<pi> (Pred pred terms)"
      unfolding out using wf_Pred(3) Adv by (auto simp: oooverdicts_def extend_pinput_Adv_ooo\<Gamma>)
    have va: "valid_Adv {j. output.Adv j \<in> set out} (wm \<pi> (Pred pred terms)) (wm \<pi>' (Pred pred terms))"
      unfolding out wm' using lt by simp
    from wf vo oe va show ?thesis by blast
  next
    case (TS i t)
    have step: "step M_Pred input = ([], pred_op pred terms)"
      using wf_Pred(1) TS by simp
    with wf_Pred(4) have out: "out = []" and m': "M' = pred_op pred terms" by auto
    have wf: "wf_state \<pi>' M' (Pred pred terms)"
      unfolding m' by (rule wf_state.wf_Pred[OF refl wf_Pred(2)])
    have wm': "wm \<pi>' (Pred pred terms) = wm \<pi> (Pred pred terms)"
      using wf_Pred(3) TS by (simp add: extend_pinput_TS_wm_pred)
    have oe: "{(w, j). output.Val j w \<in> set out} = oooverdicts \<pi>' (Pred pred terms) - oooverdicts \<pi> (Pred pred terms)"
      unfolding out using wf_Pred(3) TS by (auto simp: oooverdicts_def extend_pinput_TS_ooo\<Gamma>)
    from wf oe show ?thesis unfolding out wm' by (simp)
  qed
next
  case (wf_Join M_Join M_\<alpha> M_\<beta> f attrs bufs \<pi> \<alpha> \<beta> input \<pi>' out M_Join')
  define out_\<alpha> where "out_\<alpha> = fst (step M_\<alpha> input)"
  define M_\<alpha>' where "M_\<alpha>' = snd (step M_\<alpha> input)"
  define out_\<beta> where "out_\<beta> = fst (step M_\<beta> input)"
  define M_\<beta>' where "M_\<beta>' = snd (step M_\<beta> input)"
  from wf_Join(3)[OF wf_Join(7), of out_\<alpha> M_\<alpha>']
       wf_Join(5)[OF wf_Join(7), of out_\<beta> M_\<beta>']
  have wf: "wf_state \<pi>' M_\<alpha>' \<alpha>" "wf_state \<pi>' M_\<beta>' \<beta>" and
    valid: "valid_outputs (wm \<pi> \<alpha>) (card (FV_tra \<alpha>)) out_\<alpha>"
           "valid_outputs (wm \<pi> \<beta>) (card (FV_tra \<beta>)) out_\<beta>" and
    out: "{(v, i). Val i v \<in> set out_\<beta>} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
         "{(v, i). Val i v \<in> set out_\<alpha>} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>" and
    adv: "valid_Adv {i. Adv i \<in> set out_\<alpha>} (wm \<pi> \<alpha>) (wm \<pi>' \<alpha>)"
         "valid_Adv {i. Adv i \<in> set out_\<beta>} (wm \<pi> \<beta>) (wm \<pi>' \<beta>)"
    by (auto simp: out_\<alpha>_def out_\<beta>_def M_\<alpha>'_def M_\<beta>'_def)
  from valid wf_Join(6) have inp: "valid_inputs f attrs (map (oi 2) out_\<beta>)" "valid_inputs f attrs (map (oi 1) out_\<alpha>)"
    by (elim valid_outputs_valid_inputs; simp add: wf_join_def)+
  from wf_Join(6) have attrs_alt: "(\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) = attrs"
    unfolding wf_join_def by (auto simp: fun_eq_iff dest!: not1_2_eq_2)
  define out_M' where "out_M' = steps (join_op f attrs bufs) (map (oi 2) out_\<beta>)"
  define out_M'' where "out_M'' = steps (snd out_M') (map (oi 1) out_\<alpha>)"
  have out_alt: "out = fst out_M' @ fst out_M''"
    using wf_Join(8)  unfolding out_M'_def out_M''_def wf_Join(1)
    by (cases input) (auto simp add: steps_Cons steps_append enum_2' out_\<beta>_def out_\<alpha>_def)
  have *: "oooverdicts \<pi> \<alpha> \<union> {(v, i). output.Val i v \<in> set out_\<alpha>} = oooverdicts \<pi>' \<alpha>"
    "oooverdicts \<pi> \<beta> \<union> {(v, i). output.Val i v \<in> set out_\<beta>} = oooverdicts \<pi>' \<beta>"
    using out wf_Join(7) by (auto dest: extend_pinput_oooverdicts)
  have vinp: "valid_inputs f attrs (map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>)"
    using inp by (intro valid_inputs_append) auto
  have combined: "steps (join_op f attrs bufs) (map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>) = (out, snd out_M'')"
    unfolding out_alt out_M'_def out_M''_def by (simp add: steps_append split_beta)
  note jos = join_op_steps[OF wf_Join(6)[THEN wf_joini_init] vinp combined]
  note setAdv1 = oi_append_sets(1)[of out_\<beta> out_\<alpha>]
  note setAdv2 = oi_append_sets(2)[of out_\<beta> out_\<alpha>]
  note setVal1 = oi_append_sets(3)[of out_\<beta> out_\<alpha>]
  note setVal2 = oi_append_sets(4)[of out_\<beta> out_\<alpha>]
  have wm\<alpha>': "Max (insert (wm \<pi> \<alpha>) {i. output.Adv i \<in> set out_\<alpha>}) = wm \<pi>' \<alpha>"
    by (rule Max_insert_Adv_eq[OF adv(1) extend_pinput_wm[OF wf_Join(7)]])
  have wm\<beta>': "Max (insert (wm \<pi> \<beta>) {i. output.Adv i \<in> set out_\<beta>}) = wm \<pi>' \<beta>"
    by (rule Max_insert_Adv_eq[OF adv(2) extend_pinput_wm[OF wf_Join(7)]])
  have "\<exists>f'' bufs''. snd out_M'' = join_op f'' attrs bufs'' \<and>
      wf_join \<pi>' \<alpha> \<beta> f'' attrs bufs''"
  proof -
    have "\<exists>f' bufs'. snd out_M'' = join_op f' attrs bufs' \<and>
        wf_joini (wm \<pi>' \<alpha>) (wm \<pi>' \<beta>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) \<alpha> \<beta> f' attrs bufs'"
      using jos[THEN conjunct2, THEN conjunct1]
      unfolding setAdv1 setAdv2 setVal1 setVal2 wm\<alpha>' wm\<beta>' * .
    then obtain f'' bufs'' where
      fb: "snd out_M'' = join_op f'' attrs bufs''" and
      wfj: "wf_joini (wm \<pi>' \<alpha>) (wm \<pi>' \<beta>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) \<alpha> \<beta> f'' attrs bufs''"
      by blast
    have "wf_join \<pi>' \<alpha> \<beta> f'' attrs bufs''"
      using wfj by (rule wf_joinI)
    with fb show ?thesis by blast
  qed
  then obtain f'' bufs'' where
    join_op: "snd out_M'' = join_op f'' attrs bufs''" and
    wf_join: "wf_join \<pi>' \<alpha> \<beta> f'' attrs bufs''" by blast
  have "wf_state \<pi>' M_Join' (Join \<alpha> \<beta>)"
  proof (rule wf_state.wf_Join[OF _ wf wf_join])
    have M_raw: "M_Join' = comp_op ((\<lambda>k. if k = 1 then M_\<alpha> else M_\<beta>)(2 := M_\<beta>', 1 := M_\<alpha>'))
        (snd (steps (snd (steps (snd (steps (join_op f attrs bufs) (ii input))) (map (oi 2) out_\<beta>))) (map (oi 1) out_\<alpha>)))"
      using wf_Join(8) unfolding wf_Join(1) comp_op.sel
      by (simp add: enum_2' out_\<alpha>_def[symmetric] M_\<alpha>'_def[symmetric] out_\<beta>_def[symmetric] M_\<beta>'_def[symmetric])
    have fn_eq: "(\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>)(2 := M_\<beta>', 1 := M_\<alpha>') = (\<lambda>k. if k = 1 then M_\<alpha>' else M_\<beta>')"
      using exhaust_2' by force
    have join_eq: "snd (steps (snd (steps (snd (steps (join_op f attrs bufs) (ii input))) (map (oi 2) out_\<beta>))) (map (oi 1) out_\<alpha>)) = join_op f'' attrs bufs''"
      using join_op by (cases input) (simp_all add: out_M''_def out_M'_def steps_Cons)
    show "M_Join' = comp_op (\<lambda>k. if k = 1 then M_\<alpha>' else M_\<beta>') (join_op f'' attrs bufs'')"
      unfolding M_raw fn_eq join_eq by (rule refl)
  qed
  moreover
  have "distinct (attrs 1)" "set (attrs 1) = FV_tra \<alpha>" "set (attrs 2) = FV_tra \<beta>"
    using attrs_alt by auto
  then have "valid_outputs (wm \<pi> (Join \<alpha> \<beta>)) (card (FV_tra (Join \<alpha> \<beta>))) out"
    using wf_Join(6)[THEN wf_joini_init, THEN join_op_steps[where ?is="map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>"], of out "snd out_M''", THEN conjunct1]
    unfolding out_alt out_M'_def out_M''_def
    by (auto simp: valid_inputs_append[OF inp] steps_append split_beta
      length_sane_union)
  moreover
  have vset: "{(v, i). output.Val i v \<in> set out} =
      JOIN attrs {(v, i). Val i v  \<in> set out_\<alpha>} (oooverdicts \<pi> \<beta>) \<union>
      JOIN attrs (oooverdicts \<pi> \<alpha>) {(v, i). Val i v \<in> set out_\<beta>} \<union>
      JOIN attrs {(v, i). Val i v  \<in> set out_\<alpha>} {(v, i). Val i v  \<in> set out_\<beta>}"
    using jos[THEN conjunct2, THEN conjunct2, THEN conjunct1]
    unfolding setVal1 setVal2 .
  have "{(v, i). Val i v \<in> set out} = oooverdicts \<pi>' (Join \<alpha> \<beta>) - oooverdicts \<pi> (Join \<alpha> \<beta>)"
  proof -
    have lA: "\<forall>(v, i)\<in>oooverdicts \<pi>' \<alpha>. length v = length (attrs 1)"
      and lA0: "\<forall>(v, i)\<in>oooverdicts \<pi> \<alpha>. length v = length (attrs 1)"
      using attrs_alt by (auto simp: oooverdicts_def)
    have lB: "\<forall>(v, i)\<in>oooverdicts \<pi>' \<beta>. length v = length (attrs 2)"
      and lB0: "\<forall>(v, i)\<in>oooverdicts \<pi> \<beta>. length v = length (attrs 2)"
      using attrs_alt by (auto simp: oooverdicts_def)
    have d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      using attrs_alt by auto
    from vset show ?thesis
      unfolding out out_alt oooverdicts_Join attrs_alt
      by (elim trans)
         (subst (1 2) JOIN_DiffL[where attrs = attrs and A = "oooverdicts \<pi>' \<alpha>" and B = "oooverdicts \<pi> \<alpha>", OF lA lA0 d1],
          subst (1 2 3) JOIN_DiffR[where attrs = attrs and A = "oooverdicts \<pi>' \<beta>" and B = "oooverdicts \<pi> \<beta>", OF lB lB0 d2],
          auto simp: *[symmetric])
  qed
  moreover
  have "valid_Adv {i. Adv i \<in> set out} (wm \<pi> (Join \<alpha> \<beta>)) (wm \<pi>' (Join \<alpha> \<beta>))"
    using jos[THEN conjunct2, THEN conjunct2, THEN conjunct2]
    unfolding setAdv1 setAdv2 wm\<alpha>' wm\<beta>' by (simp only: wm.simps)
  ultimately show "?case"
    by blast
next
  case (wf_AntiJoin M_AntiJoin M_\<alpha> M_\<beta> f proj bufs \<pi> \<alpha> \<beta> attrs input \<pi>' out M_AntiJoin')
  define out_\<alpha> where "out_\<alpha> = fst (step M_\<alpha> input)"
  define M_\<alpha>' where "M_\<alpha>' = snd (step M_\<alpha> input)"
  define out_\<beta> where "out_\<beta> = fst (step M_\<beta> input)"
  define M_\<beta>' where "M_\<beta>' = snd (step M_\<beta> input)"
  from wf_AntiJoin(3)[OF wf_AntiJoin(7), of out_\<alpha> M_\<alpha>']
       wf_AntiJoin(5)[OF wf_AntiJoin(7), of out_\<beta> M_\<beta>']
  have wf: "wf_state \<pi>' M_\<alpha>' \<alpha>" "wf_state \<pi>' M_\<beta>' \<beta>" and
    valid: "valid_outputs (wm \<pi> \<alpha>) (card (FV_tra \<alpha>)) out_\<alpha>"
           "valid_outputs (wm \<pi> \<beta>) (card (FV_tra \<beta>)) out_\<beta>" and
    out: "{(v, i). Val i v \<in> set out_\<beta>} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
         "{(v, i). Val i v \<in> set out_\<alpha>} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>" and
    adv: "valid_Adv {i. Adv i \<in> set out_\<alpha>} (wm \<pi> \<alpha>) (wm \<pi>' \<alpha>)"
         "valid_Adv {i. Adv i \<in> set out_\<beta>} (wm \<pi> \<beta>) (wm \<pi>' \<beta>)"
    by (auto simp: out_\<alpha>_def out_\<beta>_def M_\<alpha>'_def M_\<beta>'_def)
  from valid wf_AntiJoin(6) have inp: "valid_inputs f attrs (map (oi 2) out_\<beta>)" "valid_inputs f attrs (map (oi 1) out_\<alpha>)"
  by (elim valid_outputs_valid_inputs; simp add: wf_antijoin_def)+
  from wf_AntiJoin(6) have attrs_alt: "(\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) = attrs"
  unfolding wf_antijoin_def by (auto simp: fun_eq_iff dest!: not1_2_eq_2)
  define out_M' where "out_M' = steps (antijoin_op f proj bufs) (map (oi 2) out_\<beta>)"
  define out_M'' where "out_M'' = steps (snd out_M') (map (oi 1) out_\<alpha>)"
  have out_alt: "out = fst out_M' @ fst out_M''"
    using wf_AntiJoin(8)
    unfolding out_M'_def out_M''_def wf_AntiJoin(1)
    by (cases input) (auto simp add: steps_Cons steps_append enum_2' out_\<beta>_def out_\<alpha>_def)
   have *: "oooverdicts \<pi> \<alpha> \<union> {(v, i). output.Val i v \<in> set out_\<alpha>} = oooverdicts \<pi>' \<alpha>"
    "oooverdicts \<pi> \<beta> \<union> {(v, i). output.Val i v \<in> set out_\<beta>} = oooverdicts \<pi>' \<beta>"
     using out wf_AntiJoin(7) by (auto dest: extend_pinput_oooverdicts)
  have vinp: "valid_inputs f attrs (map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>)"
    using inp by (intro valid_inputs_append) auto
  have combined: "steps (antijoin_op f proj bufs) (map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>) = (out, snd out_M'')"
    unfolding out_alt out_M'_def out_M''_def by (simp add: steps_append split_beta)
  note jos = antijoin_op_steps[OF wf_AntiJoin(6)[THEN wf_antijoin_init] vinp combined]
  note setAdv1 = oi_append_sets(1)[of out_\<beta> out_\<alpha>]
  note setAdv2 = oi_append_sets(2)[of out_\<beta> out_\<alpha>]
  note setVal1 = oi_append_sets(3)[of out_\<beta> out_\<alpha>]
  note setVal2 = oi_append_sets(4)[of out_\<beta> out_\<alpha>]
  have wm\<alpha>': "Max (insert (wm \<pi> \<alpha>) {i. output.Adv i \<in> set out_\<alpha>}) = wm \<pi>' \<alpha>"
    by (rule Max_insert_Adv_eq[OF adv(1) extend_pinput_wm[OF wf_AntiJoin(7)]])
  have wm\<beta>': "Max (insert (wm \<pi> \<beta>) {i. output.Adv i \<in> set out_\<beta>}) = wm \<pi>' \<beta>"
    by (rule Max_insert_Adv_eq[OF adv(2) extend_pinput_wm[OF wf_AntiJoin(7)]])
   have notin_iff: "\<And>x i S. (\<forall>w. (w,i) \<in> S \<longrightarrow> w \<noteq> x) = ((x,i) \<notin> S)" by auto
   have wm\<beta>_le: "\<And>tp. wm \<pi>' \<beta> \<le> tp \<Longrightarrow> wm \<pi> \<beta> \<le> tp"
    by (meson extend_pinput_wm[OF wf_AntiJoin(7)] order_trans)
  have "\<exists>f'' bufs''. snd out_M'' = antijoin_op f'' proj bufs'' \<and>
      wf_antijoin \<pi>' \<alpha> \<beta> f'' proj attrs bufs''"
  proof -
    have bridge: "wf_antijoin \<pi>' \<alpha> \<beta> f' proj attrs bufs'"
      if "wf_antijoini
              (Max (insert (wm \<pi> \<alpha>) {i. input.Adv (1::2) i \<in> set (map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>)}))
              (Max (insert (wm \<pi> \<beta>) {i. input.Adv (2::2) i \<in> set (map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>)}))
              (ANTIJOIN proj
                ({(v, tp). (v, tp) \<in> ANTIJOIN proj (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<and> wm \<pi> \<beta> \<le> tp}
                   \<union> {(v, i). input.Val (1::2) i v \<in> set (map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>)
                        \<and> Max (insert (wm \<pi> \<beta>) {i. input.Adv (2::2) i \<in> set (map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>)}) \<le> i})
                (oooverdicts \<pi> \<beta> \<union> {(v', i). input.Val (2::2) i v' \<in> set (map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>)}))
              (oooverdicts \<pi> \<beta> \<union> {(v, i). input.Val (2::2) i v \<in> set (map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>)})
              \<alpha> \<beta> f' proj attrs bufs'" for f' bufs'
    proof (rule wf_antijoiniD)
      have WAeq: "Max (insert (wm \<pi> \<alpha>) {i. input.Adv (1::2) i \<in> set (map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>)}) = wm \<pi>' \<alpha>"
        by (simp only: oi_append_mem wm\<alpha>')
      have WBeq: "Max (insert (wm \<pi> \<beta>) {i. input.Adv (2::2) i \<in> set (map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>)}) = wm \<pi>' \<beta>"
        by (simp only: oi_append_mem wm\<beta>')
      have OBeq: "oooverdicts \<pi> \<beta> \<union> {(v, i). input.Val (2::2) i v \<in> set (map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>)} = oooverdicts \<pi>' \<beta>"
        by (simp only: oi_append_mem *(2))
      note that' = that[simplified WAeq WBeq OBeq]
      show "wf_antijoini (wm \<pi>' \<alpha>) (wm \<pi>' \<beta>)
              {(v, tp) \<in> ANTIJOIN proj (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>). tp \<ge> wm \<pi>' \<beta>}
              (oooverdicts \<pi>' \<beta>) \<alpha> \<beta> f' proj attrs bufs'"
      proof (rule wf_antijoini_cong_ooov\<alpha>[OF that'], goal_cases seteq len)
        case seteq
        have mem\<alpha>: "((a, b) \<in> oooverdicts \<pi>' \<alpha>) = ((a, b) \<in> oooverdicts \<pi> \<alpha> \<or> output.Val b a \<in> set out_\<alpha>)" for a b
          by (auto simp: *(1)[symmetric])
        have mem\<beta>: "((a, b) \<in> oooverdicts \<pi>' \<beta>) = ((a, b) \<in> oooverdicts \<pi> \<beta> \<or> output.Val b a \<in> set out_\<beta>)" for a b
          by (auto simp: *(2)[symmetric])
        show ?case
          by (auto simp: ANTIJOIN_alt oi_append_mem mem\<alpha> mem\<beta> dest: order_trans[OF extend_pinput_wm[OF wf_AntiJoin(7)]])
      next
        case len show ?case using attrs_alt by (auto simp: ANTIJOIN_alt oooverdicts_def)
      qed
    qed
    from jos[THEN conjunct2, THEN conjunct1] show ?thesis
      by (blast intro: bridge)
  qed
  then obtain f'' bufs'' where
    antijoin_op_eq: "snd out_M'' = antijoin_op f'' proj bufs''" and
    wf_antijoin: "wf_antijoin \<pi>' \<alpha> \<beta> f'' proj attrs bufs''"
    by blast
  have "wf_state \<pi>' M_AntiJoin' (AntiJoin \<alpha> \<beta>)"
  proof (rule wf_state.wf_AntiJoin[OF _ wf wf_antijoin])
    have M_raw: "M_AntiJoin' = comp_op ((\<lambda>k. if k = 1 then M_\<alpha> else M_\<beta>)(2 := M_\<beta>', 1 := M_\<alpha>'))
        (snd (steps (snd (steps (snd (steps (antijoin_op f proj bufs) (ii input))) (map (oi 2) out_\<beta>))) (map (oi 1) out_\<alpha>)))"
      using wf_AntiJoin(8) unfolding wf_AntiJoin(1) comp_op.sel
      by (simp add: enum_2' out_\<alpha>_def[symmetric] M_\<alpha>'_def[symmetric] out_\<beta>_def[symmetric] M_\<beta>'_def[symmetric])
    have fn_eq: "(\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>)(2 := M_\<beta>', 1 := M_\<alpha>') = (\<lambda>k. if k = 1 then M_\<alpha>' else M_\<beta>')"
      using exhaust_2' by force
    have aj_eq: "snd (steps (snd (steps (snd (steps (antijoin_op f proj bufs) (ii input))) (map (oi 2) out_\<beta>))) (map (oi 1) out_\<alpha>)) = antijoin_op f'' proj bufs''"
      using antijoin_op_eq by (cases input) (simp_all add: out_M''_def out_M'_def steps_Cons)
    show "M_AntiJoin' = comp_op (\<lambda>k. if k = 1 then M_\<alpha>' else M_\<beta>') (antijoin_op f'' proj bufs'')"
      unfolding M_raw fn_eq aj_eq by (rule refl)
  qed
  moreover
  have fv_sub: "FV_tra \<beta> \<subseteq> FV_tra \<alpha>" and attrs1: "attrs (1::2) = fv_tra \<alpha>"
    using wf_AntiJoin(6) by (simp_all add: wf_antijoin_def)
  have "valid_outputs (wm \<pi> (AntiJoin \<alpha> \<beta>)) (card (FV_tra (AntiJoin \<alpha> \<beta>))) out"
    using wf_AntiJoin(6)[THEN wf_antijoini_init,
            THEN antijoin_op_steps[where ?is="map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>"],
            of out "snd out_M''", THEN conjunct1]
    unfolding out_alt out_M'_def out_M''_def
    by (auto simp: valid_inputs_append[OF inp] steps_append split_beta
        sane_union_absorb[OF fv_sub distinct_fv_tra] distinct_card[OF distinct_fv_tra] attrs1)
  moreover
  have proj_eq: "proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)"
    using wf_AntiJoin(6) by (simp add: wf_antijoin_def)
  have mono\<beta>: "oooverdicts \<pi> \<beta> \<subseteq> oooverdicts \<pi>' \<beta>" by (rule extend_pinput_oooverdicts[OF wf_AntiJoin(7)])
  have wm\<beta>: "wm \<pi> \<beta> \<le> wm \<pi>' \<beta>" by (rule extend_pinput_wm[OF wf_AntiJoin(7)])
    have wm\<beta>_le: "\<And>tp. wm \<pi>' \<beta> \<le> tp \<Longrightarrow> wm \<pi> \<beta> \<le> tp"
    by (meson extend_pinput_wm[OF wf_AntiJoin(7)] order_trans)
  have notin_iff: "\<And>x i S. (\<forall>w. (w,i) \<in> S \<longrightarrow> w \<noteq> x) = ((x,i) \<notin> S)" by auto
  have "{(v, i). Val i v \<in> set out} = oooverdicts \<pi>' (AntiJoin \<alpha> \<beta>) - oooverdicts \<pi> (AntiJoin \<alpha> \<beta>)"
  proof -
    have mem\<alpha>: "((a, b) \<in> oooverdicts \<pi>' \<alpha>) = ((a, b) \<in> oooverdicts \<pi> \<alpha> \<or> output.Val b a \<in> set out_\<alpha>)" for a b
      by (auto simp: *(1)[symmetric])
    have mem\<beta>: "((a, b) \<in> oooverdicts \<pi>' \<beta>) = ((a, b) \<in> oooverdicts \<pi> \<beta> \<or> output.Val b a \<in> set out_\<beta>)" for a b
      by (auto simp: *(2)[symmetric])
    have disj\<alpha>: "output.Val b a \<in> set out_\<alpha> \<Longrightarrow> (a, b) \<notin> oooverdicts \<pi> \<alpha>" for a b
      using out(2) by auto
    have disj\<beta>: "output.Val b a \<in> set out_\<beta> \<Longrightarrow> (a, b) \<notin> oooverdicts \<pi> \<beta>" for a b
      using out(1) by auto
    have A2: "ANTIJOIN proj {(v, i). (v, i) \<in> {(v, tp). (v, tp) \<in> ANTIJOIN proj (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<and> wm \<pi> \<beta> \<le> tp} - {(x, j). input.Val 1 j x \<in> set (map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>)} \<and> i < wm \<pi> \<beta>} (oooverdicts \<pi> \<beta>) = {}"
      by (auto simp: ANTIJOIN_alt)
    show ?thesis
      using jos[THEN conjunct2, THEN conjunct2, THEN conjunct1]
      unfolding A2 Diff_empty oooverdicts_AntiJoin[OF fv_sub] proj_eq[symmetric]
      by (auto simp: ANTIJOIN_alt oi_append_mem mem\<alpha> mem\<beta> wm\<beta>'
            dest: disj\<alpha> disj\<beta> order_trans[OF extend_pinput_wm[OF wf_AntiJoin(7)]])
  qed
  moreover
  have "valid_Adv {i. Adv i \<in> set out} (wm \<pi> (AntiJoin \<alpha> \<beta>)) (wm \<pi>' (AntiJoin \<alpha> \<beta>))"
    using jos[THEN conjunct2, THEN conjunct2, THEN conjunct2]
    unfolding setAdv1 setAdv2 wm\<alpha>' wm\<beta>' by (simp only: wm.simps)
  ultimately show "?case"
    by blast
next
  case (wf_Union M_Union M_\<alpha> M_\<beta> f attrs X \<pi> \<alpha> \<beta> input \<pi>' out M_Union')
  define out_\<alpha> where "out_\<alpha> = fst (step M_\<alpha> input)"
  define M_\<alpha>' where "M_\<alpha>' = snd (step M_\<alpha> input)"
  define out_\<beta> where "out_\<beta> = fst (step M_\<beta> input)"
  define M_\<beta>' where "M_\<beta>' = snd (step M_\<beta> input)"
  from wf_Union(3)[OF wf_Union(7), of out_\<alpha> M_\<alpha>']
       wf_Union(5)[OF wf_Union(7), of out_\<beta> M_\<beta>']
  have wf: "wf_state \<pi>' M_\<alpha>' \<alpha>" "wf_state \<pi>' M_\<beta>' \<beta>" and
    valid: "valid_outputs (wm \<pi> \<alpha>) (card (FV_tra \<alpha>)) out_\<alpha>"
           "valid_outputs (wm \<pi> \<beta>) (card (FV_tra \<beta>)) out_\<beta>" and
    out: "{(v, i). Val i v \<in> set out_\<beta>} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
         "{(v, i). Val i v \<in> set out_\<alpha>} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>" and
    adv: "valid_Adv {i. Adv i \<in> set out_\<alpha>} (wm \<pi> \<alpha>) (wm \<pi>' \<alpha>)"
         "valid_Adv {i. Adv i \<in> set out_\<beta>} (wm \<pi> \<beta>) (wm \<pi>' \<beta>)"
    by (auto simp: out_\<alpha>_def out_\<beta>_def M_\<alpha>'_def M_\<beta>'_def)
  from valid wf_Union(6,7) have inp: "valid_inputs f attrs (map (oi 2) out_\<beta>)" "valid_inputs f attrs (map (oi 1) out_\<alpha>)"
    by (elim valid_outputs_valid_inputs; simp add: wf_union_def)+
  from wf_Union(6) have attrs_alt: "(\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) = attrs"
    unfolding wf_union_def by (auto simp: fun_eq_iff dest!: not1_2_eq_2)
  have FV_tra: "FV_tra \<alpha> = FV_tra \<beta>"
    by (metis wf_Union(6) wf_union_def)
  define out_M' where "out_M' = steps (union_op f attrs X) (map (oi 2) out_\<beta>)"
  define out_M'' where "out_M'' = steps (snd out_M') (map (oi 1) out_\<alpha>)"
  have out_alt: "out = fst out_M' @ fst out_M''"
      using wf_Union(8)
      unfolding out_M'_def out_M''_def wf_Union(1)
      by (cases input) (auto simp add: steps_Cons steps_append enum_2' out_\<beta>_def out_\<alpha>_def)
  have *: "oooverdicts \<pi> \<alpha> \<union> {(v, i). output.Val i v \<in> set out_\<alpha>} = oooverdicts \<pi>' \<alpha>"
    "oooverdicts \<pi> \<beta> \<union> {(v, i). output.Val i v \<in> set out_\<beta>} = oooverdicts \<pi>' \<beta>"
    using out wf_Union(7) by (auto dest: extend_pinput_oooverdicts)
    have vinp: "valid_inputs f attrs (map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>)"
    using inp by (intro valid_inputs_append) auto
  have combined: "steps (union_op f attrs X) (map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>) = (out, snd out_M'')"
    unfolding out_alt out_M'_def out_M''_def by (simp add: steps_append split_beta)
  note uos = union_op_steps[OF wf_Union(6)[THEN wf_unioni_init] vinp combined]
  note setAdv1 = oi_append_sets(1)[of out_\<beta> out_\<alpha>]
  note setAdv2 = oi_append_sets(2)[of out_\<beta> out_\<alpha>]
  note setVal1 = oi_append_sets(3)[of out_\<beta> out_\<alpha>]
  note setVal2 = oi_append_sets(4)[of out_\<beta> out_\<alpha>]
  have wm\<alpha>': "Max (insert (wm \<pi> \<alpha>) {i. output.Adv i \<in> set out_\<alpha>}) = wm \<pi>' \<alpha>"
    by (rule Max_insert_Adv_eq[OF adv(1) extend_pinput_wm[OF wf_Union(7)]])
  have wm\<beta>': "Max (insert (wm \<pi> \<beta>) {i. output.Adv i \<in> set out_\<beta>}) = wm \<pi>' \<beta>"
    by (rule Max_insert_Adv_eq[OF adv(2) extend_pinput_wm[OF wf_Union(7)]])
  have "\<exists>f'' X''. snd out_M'' = union_op f'' attrs X'' \<and> wf_union \<pi>' \<alpha> \<beta> f'' attrs X''"
  proof -
    have ooov': "UNION attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)
               \<union> UNION attrs {(v, i). output.Val i v \<in> set out_\<alpha>} {(v, i). output.Val i v \<in> set out_\<beta>}
               = UNION attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)"
      using *(1,2) by (auto simp: UNION_def)
    have "\<exists>f' X'. snd out_M'' = union_op f' attrs X' \<and>
        wf_unioni (wm \<pi>' \<alpha>) (wm \<pi>' \<beta>) (UNION attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)) \<alpha> \<beta> f' attrs X'"
      using uos[THEN conjunct2, THEN conjunct1]
      unfolding setAdv1 setAdv2 setVal1 setVal2 wm\<alpha>' wm\<beta>' ooov' .
    then obtain f'' X'' where
      fb: "snd out_M'' = union_op f'' attrs X''" and
      wfu: "wf_unioni (wm \<pi>' \<alpha>) (wm \<pi>' \<beta>) (UNION attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)) \<alpha> \<beta> f'' attrs X''"
      by blast
    have "wf_union \<pi>' \<alpha> \<beta> f'' attrs X''"
      using wfu by (simp add: wf_union_def wf_unioni_def)
    with fb show ?thesis by blast
  qed
  then obtain f'' X'' where
    union_op: "snd out_M'' = union_op f'' attrs X''" and
    wf_union: "wf_union \<pi>' \<alpha> \<beta> f'' attrs X''" by blast
  have "wf_state \<pi>' M_Union' (Union \<alpha> \<beta>)"
    proof (rule wf_state.wf_Union[OF _ wf wf_union])
      have M_raw: "M_Union' = comp_op ((\<lambda>k. if k = 1 then M_\<alpha> else M_\<beta>)(2 := M_\<beta>', 1 := M_\<alpha>'))
        (snd (steps (snd (steps (snd (steps (union_op f attrs X) (ii input))) (map (oi 2) out_\<beta>))) (map (oi 1) out_\<alpha>)))"
        using wf_Union(8) unfolding wf_Union(1) comp_op.sel
        by (simp add: enum_2' out_\<alpha>_def[symmetric] M_\<alpha>'_def[symmetric] out_\<beta>_def[symmetric] M_\<beta>'_def[symmetric])
      have fn_eq: "(\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>)(2 := M_\<beta>', 1 := M_\<alpha>') = (\<lambda>k. if k = 1 then M_\<alpha>' else M_\<beta>')"
        using exhaust_2' by force
       have union_eq: "snd (steps (snd (steps (snd (steps (union_op f attrs X) (ii input))) (map (oi 2) out_\<beta>))) (map (oi 1) out_\<alpha>)) = union_op f'' attrs X''"
         using union_op by (cases input) (simp_all add: out_M''_def out_M'_def steps_Cons)
      show "M_Union' = comp_op (\<lambda>k. if k = 1 then M_\<alpha>' else M_\<beta>') (union_op f'' attrs X'')"
        unfolding M_raw fn_eq union_eq by (rule refl)
    qed
  moreover
  have "distinct (attrs 1)" "FV_tra \<alpha> = set (attrs 1)" "FV_tra \<beta> = set (attrs 2)"
    using attrs_alt by auto
  then have "valid_outputs (wm \<pi> (Union \<alpha> \<beta>)) (card (FV_tra (Union \<alpha> \<beta>))) out"
    using wf_Union(6)[THEN wf_unioni_init, THEN union_op_steps[where ?is="map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>"], of out "snd out_M''", THEN conjunct1]
    FV_tra[symmetric] unfolding out_alt out_M'_def out_M''_def
    by (auto simp: valid_inputs_append[OF inp] steps_append split_beta
      distinct_card)
  moreover
    have da: "distinct (attrs 1)" "FV_tra \<alpha> = set (attrs 1)" "FV_tra \<beta> = set (attrs 2)"
      using attrs_alt by auto
    have "valid_outputs (wm \<pi> (Union \<alpha> \<beta>)) (card (FV_tra (Union \<alpha> \<beta>))) out"
      using uos[THEN conjunct1] da FV_tra[symmetric] by (auto simp: distinct_card)
  moreover
    have "{(v, i). Val i v \<in> set out} = oooverdicts \<pi>' (Union \<alpha> \<beta>) - oooverdicts \<pi> (Union \<alpha> \<beta>)"
    proof -
      have step3: "{(v, i). output.Val i v \<in> set out}
        = UNION attrs {(v, i). output.Val i v \<in> set out_\<alpha>} {(v, i). output.Val i v \<in> set out_\<beta>}
          - UNION attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
      using uos[THEN conjunct2, THEN conjunct2, THEN conjunct1] unfolding setVal1 setVal2 .
    show ?thesis
      unfolding oooverdicts_Union[OF FV_tra] attrs_alt
      using *(1,2) step3 by (auto simp: UNION_def)
  qed
    moreover
  have "valid_Adv {i. Adv i \<in> set out} (wm \<pi> (Union \<alpha> \<beta>)) (wm \<pi>' (Union \<alpha> \<beta>))"
    using uos[THEN conjunct2, THEN conjunct2, THEN conjunct2]
    unfolding setAdv1 setAdv2 wm\<alpha>' wm\<beta>' by simp
  ultimately show ?case by blast
next
  case (wf_Since M_Since M_\<alpha> M_\<beta> f proj I obs attrs back_index sats_seqs \<pi> \<alpha> \<beta> input \<pi>' out M_Since')
  define out_\<alpha> where "out_\<alpha> = fst (step M_\<alpha> input)"
  define M_\<alpha>' where "M_\<alpha>' = snd (step M_\<alpha> input)"
  define out_\<beta> where "out_\<beta> = fst (step M_\<beta> input)"
  define M_\<beta>' where "M_\<beta>' = snd (step M_\<beta> input)"
  from wf_Since(3)[OF wf_Since(7), of out_\<alpha> M_\<alpha>']
         wf_Since(5)[OF wf_Since(7), of out_\<beta> M_\<beta>']
    have wf: "wf_state \<pi>' M_\<alpha>' \<alpha>" "wf_state \<pi>' M_\<beta>' \<beta>" and
      valid: "valid_outputs (wm \<pi> \<alpha>) (card (FV_tra \<alpha>)) out_\<alpha>"
             "valid_outputs (wm \<pi> \<beta>) (card (FV_tra \<beta>)) out_\<beta>" and
      out: "{(v, i). Val i v \<in> set out_\<beta>} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
           "{(v, i). Val i v \<in> set out_\<alpha>} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>" and
      adv: "valid_Adv {i. Adv i \<in> set out_\<alpha>} (wm \<pi> \<alpha>) (wm \<pi>' \<alpha>)"
           "valid_Adv {i. Adv i \<in> set out_\<beta>} (wm \<pi> \<beta>) (wm \<pi>' \<beta>)"
      by (auto simp: out_\<alpha>_def out_\<beta>_def M_\<alpha>'_def M_\<beta>'_def)
    define out_M' where "out_M' = steps (since_op f proj I obs attrs back_index sats_seqs) (ii input)"
    define out_M'' where "out_M'' = steps (snd out_M') (map (oi 2) out_\<beta>)"
    define out_M''' where "out_M''' = steps (snd out_M'') (map (oi 1) out_\<alpha>)"
    from wf_Since(6) have attrs_alt: "(\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) = attrs"
    unfolding wf_since_gc_def wf_sincei'_def by (auto simp: fun_eq_iff dest!: not1_2_eq_2)
    have a1: "attrs 1 = fv_tra \<alpha>" and a2: "attrs 2 = fv_tra \<beta>"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and dist2: "distinct (attrs 2)"
      and f1: "f 1 = wm \<pi> \<alpha>" and f2: "f 2 = wm \<pi> \<beta>"
      and wfobs: "wf_obs_seq obs"
      using wf_Since(6) by (simp_all add: wf_since_gc_def wf_sincei'_def)
    have refl: "obs_reflects_trace \<pi> obs" by (rule wf_since_gc_imp_obs_reflects[OF wf_Since(6)])
    let ?ins = "ii input @ map (oi (2 :: 2)) out_\<beta> @ map (oi 1) out_\<alpha>"
    have out_alt: "out = fst out_M' @ fst out_M'' @ fst out_M'''"
      using wf_Since(8)
      unfolding out_M'_def out_M''_def out_M'''_def wf_Since(1)
      by (cases input) (auto simp add: steps_Cons steps_append enum_2' out_\<beta>_def out_\<alpha>_def split_beta)
    have *: "oooverdicts \<pi> \<alpha> \<union> {(v, i). output.Val i v \<in> set out_\<alpha>} = oooverdicts \<pi>' \<alpha>"
        "oooverdicts \<pi> \<beta> \<union> {(v, i). output.Val i v \<in> set out_\<beta>} = oooverdicts \<pi>' \<beta>"
      using out wf_Since(7) by (auto dest: extend_pinput_oooverdicts)
    have inp: "valid_inputs f attrs (map (oi 2) out_\<beta>)" "valid_inputs f attrs (map (oi 1) out_\<alpha>)"
      using valid wf_Since(6) 
      by (auto simp add: wf_since_gc_def wf_sincei'_def valid_outputs_valid_inputs)
    have vin: "valid_inputs f attrs ?ins"
      unfolding valid_inputs_TS_front by (rule valid_inputs_append[OF inp]) simp
    have advb: "\<And>k i. input.Adv k i \<in> set (map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>) \<Longrightarrow> i \<le> wm_pred \<pi>'"
      by (rule batch_adv_bound[OF adv(1) adv(2)])
    have nots: "\<And>tp ts. input.TS tp ts \<notin> set (map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>)"
      by (metis Un_iff set_append in_oi_TS)
    have fwm: "min (f 1) (f 2) \<le> wm_pred \<pi>"
      by (simp add: f1 f2 min.coboundedI1 wm_wm_pred)
    have vts: "valid_ts f obs ?ins"
      by (rule since_valid_ts_discharge[OF refl wfobs wf_Since(7) advb nots fwm])
    have okl: "obs_known_lit \<pi> obs"
      using refl unfolding obs_known_lit_def obs_reflects_trace_def by blast
    have compl: "\<forall>p < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>). \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
      using obs_known_lit_compl[OF okl] wm_wm_pred[of \<pi> \<alpha>] by fastforce
    have D2: "\<forall>(va, j)\<in>oooverdicts \<pi> \<beta>. length va = length (attrs 2)"
      using a2 by (auto simp: oooverdicts_def)
    have steps_eq: "steps (since_op f proj I obs attrs back_index sats_seqs) ?ins
        = (fst out_M' @ fst out_M'' @ fst out_M''', snd out_M''')"
      unfolding out_M'_def out_M''_def out_M'''_def by (simp add: steps_append split_beta)
    note SOS = since_op_steps[OF conjI[OF wf_sincei'_gc_init[OF wf_Since(6)] wf_since_gc_imp_sats_maximal[OF wf_Since(6)]] vin vts steps_eq compl D2]
    have onetwo: "(1 :: 2) \<noteq> 2" using enum_distinct[where 'a = 2] unfolding enum_2' by auto
    have val1: "{(v, i). input.Val 1 i v \<in> set ?ins} = {(v, i). output.Val i v \<in> set out_\<alpha>}"
      by (auto simp: ii_no_Val elim!: oi.elims[OF sym] intro: rev_image_eqI)
    have val2: "{(v, i). input.Val 2 i v \<in> set ?ins} = {(v, i). output.Val i v \<in> set out_\<beta>}"
      by (auto simp: ii_no_Val elim!: oi.elims[OF sym] intro: rev_image_eqI)
    have adv1: "{i. input.Adv 1 i \<in> set ?ins} = {i. output.Adv i \<in> set out_\<alpha>}"
      by (auto simp: ii_no_Adv elim!: oi.elims[OF sym] intro: rev_image_eqI)
    have adv2: "{i. input.Adv 2 i \<in> set ?ins} = {i. output.Adv i \<in> set out_\<beta>}"
      by (auto simp: ii_no_Adv elim!: oi.elims[OF sym] intro: rev_image_eqI)
    have wmle: "wm \<pi> \<alpha> \<le> wm \<pi>' \<alpha>" "wm \<pi> \<beta> \<le> wm \<pi>' \<beta>"
      by (rule extend_pinput_wm[OF wf_Since(7)])+
    have Mx\<alpha>: "Max (insert (wm \<pi> \<alpha>) {i. input.Adv 1 i \<in> set ?ins}) = wm \<pi>' \<alpha>"
      unfolding adv1 by (rule Max_insert_Adv_eq[OF adv(1) wmle(1)])
    have Mx\<beta>: "Max (insert (wm \<pi> \<beta>) {i. input.Adv 2 i \<in> set ?ins}) = wm \<pi>' \<beta>"
      unfolding adv2 by (rule Max_insert_Adv_eq[OF adv(2) wmle(2)])
    have U\<alpha>: "oooverdicts \<pi> \<alpha> \<union> {(v, i). input.Val 1 i v \<in> set ?ins} = oooverdicts \<pi>' \<alpha>"
      unfolding val1 by (rule *(1))
    have U\<beta>: "oooverdicts \<pi> \<beta> \<union> {(v, i). input.Val 2 i v \<in> set ?ins} = oooverdicts \<pi>' \<beta>"
      unfolding val2 by (rule *(2))
    from SOS[THEN conjunct2, THEN conjunct1] obtain f3 bi3 ss3 obs3 where
      Meq: "snd out_M''' = since_op f3 proj I obs3 attrs bi3 ss3" and
      wfi3: "wf_sincei' (min (wm \<pi>' \<alpha>) (wm \<pi>' \<beta>) - 1) (wm \<pi>' \<alpha>) (wm \<pi>' \<beta>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) \<alpha> \<beta> f3 proj I obs3 obs3 attrs bi3 ss3" and
      delta3: "{(v, i). output.Val i v \<in> set (fst out_M' @ fst out_M'' @ fst out_M''')}
             = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) `
               (SINCE I obs3 attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) - SINCE I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>))" and
      obs3eq: "obs3 = obs_after obs ?ins" and
      sm3: "sats_maximal proj (oooverdicts \<pi>' \<alpha>) ss3"
      unfolding Mx\<alpha> Mx\<beta> U\<alpha> U\<beta> by blast
    have obnoTS: "obs_after obs ?ins = obs_after obs (ii input)"
      by (simp add: obs_after_append obs_after_no_TS[OF nots])
         (metis ii.elims ii.simps(1) in_oi_TS obs_after_Cons(3) obs_after_Nil obs_after_no_TS)
    have refl3: "obs_reflects_trace \<pi>' obs3"
    proof (cases input)
      case (Val p i v)
      thus ?thesis using obs_reflects_Val[OF refl] wf_Since(7) unfolding obs3eq obnoTS
        by (metis ii.simps(2) obnoTS obs_after_Nil)
    next
      case (Adv i)
      thus ?thesis using obs_reflects_Adv[OF refl] wf_Since(7) unfolding obs3eq obnoTS
        by (metis ii.simps(3) obnoTS obs_after_Nil)
    next
      case (TS tp t)
      thus ?thesis using obs_reflects_TS[OF refl wfobs] wf_Since(7) unfolding obs3eq obnoTS
        by (metis ii.simps(1) obnoTS obs_after_Cons(3) obs_after_Nil)
    qed
    have fvS: "fv_tra (Since \<alpha> I \<beta>) = sane_union (attrs 1) (attrs 2)"
      unfolding a1 a2 by (simp add: fv_tra_def)
    have cardS: "card (FV_tra (Since \<alpha> I \<beta>)) = length (sane_union (attrs 1) (attrs 2))"
      by (metis distinct_card distinct_fv_tra fvS)
    have "\<exists>f'' obs'' back_index'' sats_seqs''. 
      snd out_M''' = since_op f'' proj I obs'' attrs back_index'' sats_seqs'' \<and>
      wf_since_gc \<pi>' \<alpha> \<beta> f'' proj I obs'' attrs back_index'' sats_seqs''"
      using Meq wf_since_gc_repack[OF wfi3 sm3 refl3] by blast
    then obtain f'' obs'' back_index'' sats_seqs'' where
    since_op: "snd out_M''' = since_op f'' proj I obs'' attrs back_index'' sats_seqs''" and
    wf_since: "wf_since_gc \<pi>' \<alpha> \<beta> f'' proj I obs'' attrs back_index'' sats_seqs''"
      by blast
        have "wf_state \<pi>' M_Since' (Since \<alpha> I \<beta>)"
    proof (rule wf_state.wf_Since[OF _ wf wf_since])
      have M_raw: "M_Since' = comp_op ((\<lambda>k. if k = 1 then M_\<alpha> else M_\<beta>)(2 := M_\<beta>', 1 := M_\<alpha>'))
          (snd (steps (snd (steps (snd (steps (since_op f proj I obs attrs back_index sats_seqs) (ii input))) (map (oi 2) out_\<beta>))) (map (oi 1) out_\<alpha>)))"
        using wf_Since(8) unfolding wf_Since(1) comp_op.sel
        by (simp add: enum_2' out_\<alpha>_def[symmetric] M_\<alpha>'_def[symmetric] out_\<beta>_def[symmetric] M_\<beta>'_def[symmetric])
      have fn_eq: "(\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>)(2 := M_\<beta>', 1 := M_\<alpha>') = (\<lambda>k. if k = 1 then M_\<alpha>' else M_\<beta>')"
        using exhaust_2' by force
      have since_eq: "snd (steps (snd (steps (snd (steps (since_op f proj I obs attrs back_index sats_seqs) (ii input))) (map (oi 2) out_\<beta>))) (map (oi 1) out_\<alpha>)) = since_op f'' proj I obs'' attrs back_index'' sats_seqs''"
        using since_op by (cases input) (simp_all add: out_M'''_def out_M''_def out_M'_def steps_Cons)
      show "M_Since' = comp_op (\<lambda>k. if k = 1 then M_\<alpha>' else M_\<beta>') (since_op f'' proj I obs'' attrs back_index'' sats_seqs'')"
        unfolding M_raw fn_eq since_eq by simp
    qed
    moreover have "valid_outputs (wm \<pi> (Since \<alpha> I \<beta>)) (card (FV_tra (Since \<alpha> I \<beta>))) out"
      using SOS cardS out_alt by auto
    moreover have "{(v, i). output.Val i v \<in> set out} =
       oooverdicts \<pi>' (Since \<alpha> I \<beta>) - oooverdicts \<pi> (Since \<alpha> I \<beta>)"
    proof -
      have sb: "set (attrs 2) \<subseteq> set (sane_union (attrs 1) (attrs 2))"
        by (simp)
      have lenB: "\<And>v j. (v, j) \<in> oooverdicts \<pi> \<beta> \<Longrightarrow> length v = length (attrs 2)"
        using D2 by auto
      have lenB': "\<And>v j. (v, j) \<in> oooverdicts \<pi>' \<beta> \<Longrightarrow> length v = length (attrs 2)"
        unfolding a2 by (auto simp: oooverdicts_def)
      have lenA: "\<And>v i. (v, i) \<in> SINCE I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<Longrightarrow> length v = length (attrs 2)"
        by (auto simp: SINCE_def dest: lenB)
      have lenA': "\<And>v i. (v, i) \<in> SINCE I obs3 attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) \<Longrightarrow> length v = length (attrs 2)"
        by (auto simp: SINCE_def dest: lenB')
      have inj: "\<And>v w. length v = length (attrs 2) \<Longrightarrow> length w = length (attrs 2) \<Longrightarrow>
          perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v = perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w \<Longrightarrow> v = w"
        by (metis perm_tuple_cancel[OF dist2 sb])
      have imgdiff: "(\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` (SINCE I obs3 attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) - SINCE I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>))
                   = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` SINCE I obs3 attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)
                   - (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` SINCE I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
      proof (intro equalityI subsetI)
        fix x assume "x \<in> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` (SINCE I obs3 attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) - SINCE I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>))"
        then obtain v i where xeq: "x = (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)"
          and vA': "(v, i) \<in> SINCE I obs3 attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)"
          and vnA: "(v, i) \<notin> SINCE I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)" by auto
        have "x \<notin> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` SINCE I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
        proof
          assume "x \<in> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` SINCE I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
          then obtain w j where weq: "x = (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, j)"
            and wA: "(w, j) \<in> SINCE I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)" by auto
          have ij: "i = j" using xeq weq by simp
          have pe: "perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v = perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w"
            using xeq weq by simp
          have "v = w" by (rule inj[OF lenA'[OF vA'] lenA[OF wA] pe])
          thus False using vnA wA ij by simp
        qed
        thus "x \<in> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` SINCE I obs3 attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) - (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` SINCE I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
          using xeq vA' by auto
      next
        fix x assume "x \<in> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` SINCE I obs3 attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) - (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` SINCE I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
        then obtain v i where xeq: "x = (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)"
          and vA': "(v, i) \<in> SINCE I obs3 attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)"
          and xn: "x \<notin> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` SINCE I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)" by auto
        have "(v, i) \<notin> SINCE I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)" using xn xeq by auto
        thus "x \<in> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` (SINCE I obs3 attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) - SINCE I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>))"
          using vA' xeq by auto
      qed
      have ovd: "oooverdicts \<pi> (Since \<alpha> I \<beta>) = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` SINCE I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
        by (rule oooverdicts_Since_SINCE[OF refl fv a1 a2])
      have ovd': "oooverdicts \<pi>' (Since \<alpha> I \<beta>) = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` SINCE I obs3 attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)"
        by (rule oooverdicts_Since_SINCE[OF refl3 fv a1 a2])
      show ?thesis unfolding out_alt delta3 imgdiff ovd ovd' ..
    qed
    moreover have "valid_Adv {i. output.Adv i \<in> set out} (wm \<pi> (Since \<alpha> I \<beta>)) (wm \<pi>' (Since \<alpha> I \<beta>))" 
      using Mx\<alpha> Mx\<beta> SOS out_alt by auto
    ultimately show ?case by blast
next
  case (wf_Until M_Until M_\<alpha> M_\<beta> f proj I obs attrs back_index sats_seqs \<pi> \<alpha> \<beta> input \<pi>' out M_Until')
  define out_\<alpha> where "out_\<alpha> = fst (step M_\<alpha> input)"
  define M_\<alpha>' where "M_\<alpha>' = snd (step M_\<alpha> input)"
  define out_\<beta> where "out_\<beta> = fst (step M_\<beta> input)"
  define M_\<beta>' where "M_\<beta>' = snd (step M_\<beta> input)"
  from wf_Until(3)[OF wf_Until(7), of out_\<alpha> M_\<alpha>']
         wf_Until(5)[OF wf_Until(7), of out_\<beta> M_\<beta>']
    have wf: "wf_state \<pi>' M_\<alpha>' \<alpha>" "wf_state \<pi>' M_\<beta>' \<beta>" and
      valid: "valid_outputs (wm \<pi> \<alpha>) (card (FV_tra \<alpha>)) out_\<alpha>"
             "valid_outputs (wm \<pi> \<beta>) (card (FV_tra \<beta>)) out_\<beta>" and
      out: "{(v, i). Val i v \<in> set out_\<beta>} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
           "{(v, i). Val i v \<in> set out_\<alpha>} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>" and
      adv: "valid_Adv {i. Adv i \<in> set out_\<alpha>} (wm \<pi> \<alpha>) (wm \<pi>' \<alpha>)"
           "valid_Adv {i. Adv i \<in> set out_\<beta>} (wm \<pi> \<beta>) (wm \<pi>' \<beta>)"
      by (auto simp: out_\<alpha>_def out_\<beta>_def M_\<alpha>'_def M_\<beta>'_def)
    define out_M' where "out_M' = steps (until_op f proj I obs attrs back_index sats_seqs) (ii input)"
    define out_M'' where "out_M'' = steps (snd out_M') (map (oi 2) out_\<beta>)"
    define out_M''' where "out_M''' = steps (snd out_M'') (map (oi 1) out_\<alpha>)"
    from wf_Until(6) have attrs_alt: "(\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) = attrs"
    unfolding wf_until_gc_def wf_untili_gc_def by (auto simp: fun_eq_iff dest!: not1_2_eq_2)
    have a1: "attrs 1 = fv_tra \<alpha>" and a2: "attrs 2 = fv_tra \<beta>"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and dist2: "distinct (attrs 2)"
      and f1: "f 1 = wm \<pi> \<alpha>" and f2: "f 2 = wm \<pi> \<beta>"
      and wfobs: "wf_obs_seq obs"
      using wf_Until(6) by (simp_all add: wf_until_gc_def wf_untili_gc_def)
    have refl: "obs_reflects_trace \<pi> obs" by (rule wf_until_gc_imp_obs_reflects[OF wf_Until(6)])
    let ?ins = "ii input @ map (oi (2 :: 2)) out_\<beta> @ map (oi 1) out_\<alpha>"
    have out_alt: "out = fst out_M' @ fst out_M'' @ fst out_M'''"
      using wf_Until(8)
      unfolding out_M'_def out_M''_def out_M'''_def wf_Until(1)
      by (cases input) (auto simp add: steps_Cons steps_append enum_2' out_\<beta>_def out_\<alpha>_def split_beta)
    have *: "oooverdicts \<pi> \<alpha> \<union> {(v, i). output.Val i v \<in> set out_\<alpha>} = oooverdicts \<pi>' \<alpha>"
        "oooverdicts \<pi> \<beta> \<union> {(v, i). output.Val i v \<in> set out_\<beta>} = oooverdicts \<pi>' \<beta>"
      using out wf_Until(7) by (auto dest: extend_pinput_oooverdicts)
    have inp: "valid_inputs f attrs (map (oi 2) out_\<beta>)" "valid_inputs f attrs (map (oi 1) out_\<alpha>)"
      using valid wf_Until(6) 
      by (auto simp add: wf_until_gc_def wf_untili_gc_def valid_outputs_valid_inputs)
    have vin: "valid_inputs f attrs ?ins"
      unfolding valid_inputs_TS_front by (rule valid_inputs_append[OF inp]) simp
    have advb: "\<And>k i. input.Adv k i \<in> set (map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>) \<Longrightarrow> i \<le> wm_pred \<pi>'"
      by (rule batch_adv_bound[OF adv(1) adv(2)])
    have nots: "\<And>tp ts. input.TS tp ts \<notin> set (map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>)"
      by (metis Un_iff set_append in_oi_TS)
    have fwm: "min (f 1) (f 2) \<le> wm_pred \<pi>"
      by (simp add: f1 f2 min.coboundedI1 wm_wm_pred)
    have vts: "valid_ts f obs ?ins"
      by (rule since_valid_ts_discharge[OF refl wfobs wf_Until(7) advb nots fwm])
    have okl: "obs_known_lit \<pi> obs"
      using refl unfolding obs_known_lit_def obs_reflects_trace_def by blast
    have compl: "\<forall>p < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>). \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
      using obs_known_lit_compl[OF okl] wm_wm_pred[of \<pi> \<alpha>] by fastforce
    have D2: "\<forall>(va, j)\<in>oooverdicts \<pi> \<beta>. length va = length (attrs 2)"
      using a2 by (auto simp: oooverdicts_def)
    have steps_eq: "steps (until_op f proj I obs attrs back_index sats_seqs) ?ins
        = (fst out_M' @ fst out_M'' @ fst out_M''', snd out_M''')"
      unfolding out_M'_def out_M''_def out_M'''_def by (simp add: steps_append split_beta)
    have fin\<pi>: "finite (oooverdicts \<pi> \<alpha>)" by (rule wf_until_gc_imp_fin[OF wf_Until(6)])
    note SOS = until_op_steps[OF conjI[OF wf_untili_gc_init[OF wf_Until(6)] wf_until_gc_imp_sats_maximal[OF wf_Until(6)]] vin vts steps_eq compl D2 fin\<pi>]
    have onetwo: "(1 :: 2) \<noteq> 2" using enum_distinct[where 'a = 2] unfolding enum_2' by auto
    have val1: "{(v, i). input.Val 1 i v \<in> set ?ins} = {(v, i). output.Val i v \<in> set out_\<alpha>}"
      by (auto simp: ii_no_Val elim!: oi.elims[OF sym] intro: rev_image_eqI)
    have val2: "{(v, i). input.Val 2 i v \<in> set ?ins} = {(v, i). output.Val i v \<in> set out_\<beta>}"
      by (auto simp: ii_no_Val elim!: oi.elims[OF sym] intro: rev_image_eqI)
    have adv1: "{i. input.Adv 1 i \<in> set ?ins} = {i. output.Adv i \<in> set out_\<alpha>}"
      by (auto simp: ii_no_Adv elim!: oi.elims[OF sym] intro: rev_image_eqI)
    have adv2: "{i. input.Adv 2 i \<in> set ?ins} = {i. output.Adv i \<in> set out_\<beta>}"
      by (auto simp: ii_no_Adv elim!: oi.elims[OF sym] intro: rev_image_eqI)
    have wmle: "wm \<pi> \<alpha> \<le> wm \<pi>' \<alpha>" "wm \<pi> \<beta> \<le> wm \<pi>' \<beta>"
      by (rule extend_pinput_wm[OF wf_Until(7)])+
    have Mx\<alpha>: "Max (insert (wm \<pi> \<alpha>) {i. input.Adv 1 i \<in> set ?ins}) = wm \<pi>' \<alpha>"
      unfolding adv1 by (rule Max_insert_Adv_eq[OF adv(1) wmle(1)])
    have Mx\<beta>: "Max (insert (wm \<pi> \<beta>) {i. input.Adv 2 i \<in> set ?ins}) = wm \<pi>' \<beta>"
      unfolding adv2 by (rule Max_insert_Adv_eq[OF adv(2) wmle(2)])
    have U\<alpha>: "oooverdicts \<pi> \<alpha> \<union> {(v, i). input.Val 1 i v \<in> set ?ins} = oooverdicts \<pi>' \<alpha>"
      unfolding val1 by (rule *(1))
    have U\<beta>: "oooverdicts \<pi> \<beta> \<union> {(v, i). input.Val 2 i v \<in> set ?ins} = oooverdicts \<pi>' \<beta>"
      unfolding val2 by (rule *(2))
    from SOS[THEN conjunct2, THEN conjunct1] obtain f3 bi3 ss3 obs3 where
      Meq: "snd out_M''' = until_op f3 proj I obs3 attrs bi3 ss3" and
      wfi3: "wf_untili_gc (wm_until_op I obs3 (min (wm \<pi>' \<alpha>) (wm \<pi>' \<beta>)) - 1) (wm \<pi>' \<alpha>) (wm \<pi>' \<beta>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) \<alpha> \<beta> f3 proj I obs3 attrs bi3 ss3" and
      delta3: "{(v, i). output.Val i v \<in> set (fst out_M' @ fst out_M'' @ fst out_M''')}
             = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) `
               (UNTIL I obs3 attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) - UNTIL I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>))" and
      obs3eq: "obs3 = obs_after obs ?ins" and
      sm3: "sats_maximal_fut proj (oooverdicts \<pi>' \<alpha>) ss3"
      unfolding Mx\<alpha> Mx\<beta> U\<alpha> U\<beta> by blast
    have obnoTS: "obs_after obs ?ins = obs_after obs (ii input)"
      by (simp add: obs_after_append obs_after_no_TS[OF nots])
         (metis ii.elims ii.simps(1) in_oi_TS obs_after_Cons(3) obs_after_Nil obs_after_no_TS)
    have refl3: "obs_reflects_trace \<pi>' obs3"
    proof (cases input)
      case (Val p i v)
      thus ?thesis using obs_reflects_Val[OF refl] wf_Until(7) unfolding obs3eq obnoTS
        by (metis ii.simps(2) obnoTS obs_after_Nil)
    next
      case (Adv i)
      thus ?thesis using obs_reflects_Adv[OF refl] wf_Until(7) unfolding obs3eq obnoTS
        by (metis ii.simps(3) obnoTS obs_after_Nil)
    next
      case (TS tp t)
      thus ?thesis using obs_reflects_TS[OF refl wfobs] wf_Until(7) unfolding obs3eq obnoTS
        by (metis ii.simps(1) obnoTS obs_after_Cons(3) obs_after_Nil)
    qed
    have wmEQ: "wm_until_op I obs (min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)) = wm \<pi> (Until \<alpha> I \<beta>)"
      by (rule wm_until_op_eq_wm_until[OF refl])
    have wmEQ3: "wm_until_op I obs3 (min (wm \<pi>' \<alpha>) (wm \<pi>' \<beta>)) = wm \<pi>' (Until \<alpha> I \<beta>)"
      by (rule wm_until_op_eq_wm_until[OF refl3])
    have fvS: "fv_tra (Until \<alpha> I \<beta>) = sane_union (attrs 1) (attrs 2)"
      unfolding a1 a2 by (simp add: fv_tra_def)
    have cardS: "card (FV_tra (Until \<alpha> I \<beta>)) = length (sane_union (attrs 1) (attrs 2))"
      by (metis distinct_card distinct_fv_tra fvS)
    have fin\<pi>': "finite (oooverdicts \<pi>' \<alpha>)" by (rule finite_oooverdicts_upd[OF fin\<pi> *(1)])
    have "\<exists>f'' obs'' back_index'' sats_seqs''. 
      snd out_M''' = until_op f'' proj I obs'' attrs back_index'' sats_seqs'' \<and> 
      wf_until_gc \<pi>' \<alpha> \<beta> f'' proj I obs'' attrs back_index'' sats_seqs''"
      using Meq wf_until_gc_repack[OF wfi3 sm3 refl3 fin\<pi>'] by blast
    then obtain f'' obs'' back_index'' sats_seqs'' where
    until_opg: "snd out_M''' = until_op f'' proj I obs'' attrs back_index'' sats_seqs''" and
    wfug: "wf_until_gc \<pi>' \<alpha> \<beta> f'' proj I obs'' attrs back_index'' sats_seqs''"
      by blast
    have "wf_state \<pi>' M_Until' (Until \<alpha> I \<beta>)"
    proof (rule wf_state.wf_Until[OF _ wf wfug])
      have M_raw: "M_Until' = comp_op ((\<lambda>k. if k = 1 then M_\<alpha> else M_\<beta>)(2 := M_\<beta>', 1 := M_\<alpha>'))
          (snd (steps (snd (steps (snd (steps (until_op f proj I obs attrs back_index sats_seqs) (ii input))) (map (oi 2) out_\<beta>))) (map (oi 1) out_\<alpha>)))"
        using wf_Until(8) unfolding wf_Until(1) comp_op.sel
        by (simp add: enum_2' out_\<alpha>_def[symmetric] M_\<alpha>'_def[symmetric] out_\<beta>_def[symmetric] M_\<beta>'_def[symmetric])
      have fn_eq: "(\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>)(2 := M_\<beta>', 1 := M_\<alpha>') = (\<lambda>k. if k = 1 then M_\<alpha>' else M_\<beta>')"
        using exhaust_2' by force
      have until_eq: "snd (steps (snd (steps (snd (steps (until_op f proj I obs attrs back_index sats_seqs) (ii input))) (map (oi 2) out_\<beta>))) (map (oi 1) out_\<alpha>)) = until_op f'' proj I obs'' attrs back_index'' sats_seqs''"
        using until_opg by (cases input) (simp_all add: out_M'''_def out_M''_def out_M'_def steps_Cons)
      show "M_Until' = comp_op (\<lambda>k. if k = 1 then M_\<alpha>' else M_\<beta>') (until_op f'' proj I obs'' attrs back_index'' sats_seqs'')"
        unfolding M_raw fn_eq until_eq by simp
    qed
    moreover have "valid_outputs (wm \<pi> (Until \<alpha> I \<beta>)) (card (FV_tra (Until \<alpha> I \<beta>))) out"
      using SOS cardS out_alt wmEQ by auto
    moreover have "{(v, i). output.Val i v \<in> set out} =
       oooverdicts \<pi>' (Until \<alpha> I \<beta>) - oooverdicts \<pi> (Until \<alpha> I \<beta>)"
    proof -
      have sb: "set (attrs 2) \<subseteq> set (sane_union (attrs 1) (attrs 2))"
        by (simp)
      have lenB: "\<And>v j. (v, j) \<in> oooverdicts \<pi> \<beta> \<Longrightarrow> length v = length (attrs 2)"
        using D2 by auto
      have lenB': "\<And>v j. (v, j) \<in> oooverdicts \<pi>' \<beta> \<Longrightarrow> length v = length (attrs 2)"
        unfolding a2 by (auto simp: oooverdicts_def)
      have lenA: "\<And>v i. (v, i) \<in> UNTIL I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<Longrightarrow> length v = length (attrs 2)"
        by (auto simp: UNTIL_def dest: lenB)
      have lenA': "\<And>v i. (v, i) \<in> UNTIL I obs3 attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) \<Longrightarrow> length v = length (attrs 2)"
        by (auto simp: UNTIL_def dest: lenB')
      have inj: "\<And>v w. length v = length (attrs 2) \<Longrightarrow> length w = length (attrs 2) \<Longrightarrow>
          perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v = perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w \<Longrightarrow> v = w"
        by (metis perm_tuple_cancel[OF dist2 sb])
      have imgdiff: "(\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` (UNTIL I obs3 attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) - UNTIL I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>))
                   = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` UNTIL I obs3 attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)
                   - (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` UNTIL I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
      proof (intro equalityI subsetI)
        fix x assume "x \<in> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` (UNTIL I obs3 attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) - UNTIL I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>))"
        then obtain v i where xeq: "x = (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)"
          and vA': "(v, i) \<in> UNTIL I obs3 attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)"
          and vnA: "(v, i) \<notin> UNTIL I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)" by auto
        have "x \<notin> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` UNTIL I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
        proof
          assume "x \<in> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` UNTIL I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
          then obtain w j where weq: "x = (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, j)"
            and wA: "(w, j) \<in> UNTIL I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)" by auto
          have ij: "i = j" using xeq weq by simp
          have pe: "perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v = perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w"
            using xeq weq by simp
          have "v = w" by (rule inj[OF lenA'[OF vA'] lenA[OF wA] pe])
          thus False using vnA wA ij by simp
        qed
        thus "x \<in> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` UNTIL I obs3 attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) - (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` UNTIL I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
          using xeq vA' by auto
      next
        fix x assume "x \<in> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` UNTIL I obs3 attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) - (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` UNTIL I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
        then obtain v i where xeq: "x = (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)"
          and vA': "(v, i) \<in> UNTIL I obs3 attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)"
          and xn: "x \<notin> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` UNTIL I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)" by auto
        have "(v, i) \<notin> UNTIL I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)" using xn xeq by auto
        thus "x \<in> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` (UNTIL I obs3 attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) - UNTIL I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>))"
          using vA' xeq by auto
      qed
      have ovd: "oooverdicts \<pi> (Until \<alpha> I \<beta>) = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` UNTIL I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
        by (rule oooverdicts_Until_UNTIL[OF refl fv a1 a2])
      have ovd': "oooverdicts \<pi>' (Until \<alpha> I \<beta>) = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` UNTIL I obs3 attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)"
        by (rule oooverdicts_Until_UNTIL[OF refl3 fv a1 a2])
      show ?thesis unfolding out_alt delta3 imgdiff ovd ovd' ..
    qed
    moreover have "valid_Adv {i. output.Adv i \<in> set out} (wm \<pi> (Until \<alpha> I \<beta>)) (wm \<pi>' (Until \<alpha> I \<beta>))"
      using SOS[THEN conjunct2, THEN conjunct2] out_alt
      unfolding Mx\<alpha> Mx\<beta> obs3eq[symmetric] wmEQ wmEQ3 by simp
    ultimately show ?case by blast
next
  case (wf_Exists M_Exists M_\<alpha> attrs bufs \<pi> \<alpha> input \<pi>' out M')
  define out_\<alpha> where "out_\<alpha> = fst (step M_\<alpha> input)"
  define M_\<alpha>'  where "M_\<alpha>' = snd (step M_\<alpha> input)"
  from wf_Exists(3)[OF wf_Exists(5), of out_\<alpha> M_\<alpha>']
  have wf\<alpha>: "wf_state \<pi>' M_\<alpha>' \<alpha>"
    and val\<alpha>: "valid_outputs (wm \<pi> \<alpha>) (card (FV_tra \<alpha>)) out_\<alpha>"
    and out\<alpha>: "{(v, i). Val i v \<in> set out_\<alpha>} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>"
    and adv\<alpha>: "valid_Adv {i. Adv i \<in> set out_\<alpha>} (wm \<pi> \<alpha>) (wm \<pi>' \<alpha>)"
    by (auto simp: out_\<alpha>_def M_\<alpha>'_def)
  have attrs: "attrs = fv_tra \<alpha>" using wf_Exists(4) by (simp add: wf_exists_def)
  have len\<alpha>: "valid_outputs (wm \<pi> \<alpha>) (length attrs) out_\<alpha>"
    using val\<alpha> attrs by (simp add: distinct_card)
  define osM where "osM = steps (exists_op attrs bufs) (map (oi (0::1)) out_\<alpha>)"
  have out_eq: "out = fst osM" and M'_eq: "M' = comp_op (\<lambda>k. M_\<alpha>') (snd osM)"
    using wf_Exists(6) unfolding wf_Exists(1) osM_def out_\<alpha>_def M_\<alpha>'_def
    using step_comp_op_1 by auto
  from exists_op_steps[OF wf_exists_existsi[THEN iffD1, OF wf_Exists(4)] len\<alpha>, of "0::1" "fst osM" "snd osM"]
  obtain bufs' where
    val_out: "valid_outputs (wm \<pi> \<alpha>) (length (filter (\<lambda>x. x \<noteq> 0) attrs)) (fst osM)"
    and snd_osM: "snd osM = exists_op attrs bufs'"
    and wf': "wf_existsi (Max (insert (wm \<pi> \<alpha>) {i. output.Adv i \<in> set out_\<alpha>}))
                (oooverdicts \<pi> (Exists \<alpha>) \<union> EXISTS attrs {(v, i). output.Val i v \<in> set out_\<alpha>}) \<alpha> attrs bufs'"
    and val_set: "{(v, i). output.Val i v \<in> set (fst osM)}
                = EXISTS attrs {(v, i). output.Val i v \<in> set out_\<alpha>} - oooverdicts \<pi> (Exists \<alpha>)"
    and adv_out: "valid_Adv {i. output.Adv i \<in> set (fst osM)} (wm \<pi> \<alpha>)
                    (Max (insert (wm \<pi> \<alpha>) {i. output.Adv i \<in> set out_\<alpha>}))"
    by (auto simp: osM_def)
  have wm_le: "wm \<pi> \<alpha> \<le> wm \<pi>' \<alpha>" using wf_Exists(5) by (rule extend_pinput_wm)
  have Max_eq: "Max (insert (wm \<pi> \<alpha>) {i. output.Adv i \<in> set out_\<alpha>}) = wm \<pi>' \<alpha>"
    using Max_insert_Adv_eq[OF adv\<alpha> wm_le] by simp
  have exact: "oooverdicts \<pi> \<alpha> \<union> {(v, i). output.Val i v \<in> set out_\<alpha>} = oooverdicts \<pi>' \<alpha>"
    using out\<alpha> wf_Exists(5) by (auto dest: extend_pinput_oooverdicts)
  have union_eq: "oooverdicts \<pi> (Exists \<alpha>) \<union> EXISTS attrs {(v, i). output.Val i v \<in> set out_\<alpha>}
                = oooverdicts \<pi>' (Exists \<alpha>)"
    using exact by (simp add: attrs oooverdicts_Exists flip: EXISTS_Un)
  have wfe': "wf_exists \<pi>' \<alpha> attrs bufs'"
    using wf' Max_eq union_eq by (simp add: wf_exists_existsi)
  show ?case
  proof (intro conjI)
    show "wf_state \<pi>' M' (Exists \<alpha>)"
      using M'_eq snd_osM wf\<alpha> wfe' by (auto intro!: wf_state.wf_Exists)
    show "valid_outputs (wm \<pi> (Exists \<alpha>)) (card (FV_tra (Exists \<alpha>))) out"
      using val_out 
      by (simp add: out_eq card_FV_tra_Exists attrs)
         (metis fv_tra_Exists_shift fv_tra_def fvi_tra_Suc length_fv_tra
          length_map set_fvi_tra shift_fvs_def)
    show "{(v, i). Val i v \<in> set out} = oooverdicts \<pi>' (Exists \<alpha>) - oooverdicts \<pi> (Exists \<alpha>)"
      using val_set union_eq by (auto simp: out_eq)
    show "valid_Adv {i. Adv i \<in> set out} (wm \<pi> (Exists \<alpha>)) (wm \<pi>' (Exists \<alpha>))"
      using adv_out Max_eq by (simp add: out_eq)
  qed
next
  case (wf_FilterEq M_FilterEq M_\<alpha> attrs neg t1 t2 \<pi> \<alpha> input \<pi>' out M')
  define out_\<alpha> where "out_\<alpha> = fst (step M_\<alpha> input)"
  define M_\<alpha>'  where "M_\<alpha>' = snd (step M_\<alpha> input)"
  from wf_FilterEq(3)[OF wf_FilterEq(7), of out_\<alpha> M_\<alpha>']
  have wf\<alpha>: "wf_state \<pi>' M_\<alpha>' \<alpha>"
    and val\<alpha>: "valid_outputs (wm \<pi> \<alpha>) (card (FV_tra \<alpha>)) out_\<alpha>"
    and out\<alpha>: "{(v, i). Val i v \<in> set out_\<alpha>} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>"
    and adv\<alpha>: "valid_Adv {i. Adv i \<in> set out_\<alpha>} (wm \<pi> \<alpha>) (wm \<pi>' \<alpha>)"
    by (auto simp: out_\<alpha>_def M_\<alpha>'_def)
  have attrs: "attrs = fv_tra \<alpha>" by (rule wf_FilterEq(4))
  have fvt1: "Formula.fv_trm t1 \<subseteq> FV_tra \<alpha>" by (rule wf_FilterEq(5))
  have fvt2: "Formula.fv_trm t2 \<subseteq> FV_tra \<alpha>" by (rule wf_FilterEq(6))
  have len\<alpha>: "valid_outputs (wm \<pi> \<alpha>) (length attrs) out_\<alpha>"
    using val\<alpha> attrs by (simp add: distinct_card)
  define osM where "osM = steps (filtereq_op attrs neg t1 t2) (map (oi (0::1)) out_\<alpha>)"
  have step_eq: "step M_FilterEq input = (fst osM, comp_op (\<lambda>k. M_\<alpha>') (snd osM))"
    unfolding wf_FilterEq(1) osM_def out_\<alpha>_def M_\<alpha>'_def
    by (rule step_comp_op_1_filtereq)
  have out_eq: "out = fst osM" and M'_eq: "M' = comp_op (\<lambda>k. M_\<alpha>') (snd osM)"
    using wf_FilterEq(8) step_eq by auto
  have steps_osM: "steps (filtereq_op attrs neg t1 t2) (map (oi (0::1)) out_\<alpha>) = (fst osM, snd osM)"
    by (simp add: osM_def)
  note FS = filtereq_op_steps[OF len\<alpha> steps_osM]
  have val_out: "valid_outputs (wm \<pi> \<alpha>) (length attrs) (fst osM)" using FS by blast
  have snd_osM: "snd osM = filtereq_op attrs neg t1 t2" using FS by blast
  have val_set: "{(v, i). output.Val i v \<in> set (fst osM)} = FILTER neg t1 t2 attrs {(v, i). output.Val i v \<in> set out_\<alpha>}" using FS by blast
  have adv_out: "valid_Adv {i. output.Adv i \<in> set (fst osM)} (wm \<pi> \<alpha>) (Max (insert (wm \<pi> \<alpha>) {i. output.Adv i \<in> set out_\<alpha>}))" using FS by blast
  have wm_le: "wm \<pi> \<alpha> \<le> wm \<pi>' \<alpha>" using wf_FilterEq(7) by (rule extend_pinput_wm)
  have Max_eq: "Max (insert (wm \<pi> \<alpha>) {i. output.Adv i \<in> set out_\<alpha>}) = wm \<pi>' \<alpha>"
    using Max_insert_Adv_eq[OF adv\<alpha> wm_le] by simp
  have M'F: "M' = comp_op (\<lambda>k. M_\<alpha>') (filtereq_op attrs neg t1 t2)"
    using M'_eq snd_osM by simp
  show ?case
  proof (intro conjI)
    show "wf_state \<pi>' M' (FilterEq \<alpha> neg t1 t2)"
      using M'F wf\<alpha> attrs fvt1 fvt2 by (auto intro!: wf_state.wf_FilterEq)
    show "valid_outputs (wm \<pi> (FilterEq \<alpha> neg t1 t2)) (card (FV_tra (FilterEq \<alpha> neg t1 t2))) out"
    proof -
      have "card (FV_tra (FilterEq \<alpha> neg t1 t2)) = length attrs"
        unfolding attrs using fv_tra_FilterEq[OF fvt1 fvt2]
        by (metis distinct_card distinct_fv_tra)
      then show ?thesis using val_out by (simp add: out_eq del: set_fv_tra)
    qed
    show "{(v, i). Val i v \<in> set out} = oooverdicts \<pi>' (FilterEq \<alpha> neg t1 t2) - oooverdicts \<pi> (FilterEq \<alpha> neg t1 t2)"
      using val_set out\<alpha> by (simp add: out_eq attrs oooverdicts_FilterEq[OF fvt1 fvt2] FILTER_Diff)
    show "valid_Adv {i. Adv i \<in> set out} (wm \<pi> (FilterEq \<alpha> neg t1 t2)) (wm \<pi>' (FilterEq \<alpha> neg t1 t2))"
      using adv_out Max_eq by (simp add: out_eq)
  qed
next
  case (wf_ExtendEq M_ExtendEq M_\<alpha> attrs out_attrs x t \<pi> \<alpha> input \<pi>' out M')
  define out_\<alpha> where "out_\<alpha> = fst (step M_\<alpha> input)"
  define M_\<alpha>'  where "M_\<alpha>' = snd (step M_\<alpha> input)"
  from wf_ExtendEq(3)[OF wf_ExtendEq(7), of out_\<alpha> M_\<alpha>']
  have wf\<alpha>: "wf_state \<pi>' M_\<alpha>' \<alpha>"
    and val\<alpha>: "valid_outputs (wm \<pi> \<alpha>) (card (FV_tra \<alpha>)) out_\<alpha>"
    and out\<alpha>: "{(v, i). Val i v \<in> set out_\<alpha>} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>"
    and adv\<alpha>: "valid_Adv {i. Adv i \<in> set out_\<alpha>} (wm \<pi> \<alpha>) (wm \<pi>' \<alpha>)"
    by (auto simp: out_\<alpha>_def M_\<alpha>'_def)
  have attrs: "attrs = fv_tra \<alpha>" by (rule wf_ExtendEq(4))
  have outa: "out_attrs = fv_tra (ExtendEq \<alpha> x t)" by (rule wf_ExtendEq(5))
  have fvt: "Formula.fv_trm t \<subseteq> FV_tra \<alpha>" by (rule wf_ExtendEq(6))
  have dattrs: "distinct attrs" using attrs by simp
  have len\<alpha>: "valid_outputs (wm \<pi> \<alpha>) (length attrs) out_\<alpha>"
    using val\<alpha> attrs by (simp add: distinct_card)
  define osM where "osM = steps (extendeq_op attrs out_attrs x t) (map (oi (0::1)) out_\<alpha>)"
  have step_eq: "step M_ExtendEq input = (fst osM, comp_op (\<lambda>k. M_\<alpha>') (snd osM))"
    unfolding wf_ExtendEq(1) osM_def out_\<alpha>_def M_\<alpha>'_def
    by (rule step_comp_op_1_extendeq)
  have out_eq: "out = fst osM" and M'_eq: "M' = comp_op (\<lambda>k. M_\<alpha>') (snd osM)"
    using wf_ExtendEq(8) step_eq by auto
  have steps_osM: "steps (extendeq_op attrs out_attrs x t) (map (oi (0::1)) out_\<alpha>) = (fst osM, snd osM)"
    by (simp add: osM_def)
  note ES = extendeq_op_steps[OF len\<alpha> steps_osM]
  have val_out: "valid_outputs (wm \<pi> \<alpha>) (length out_attrs) (fst osM)" using ES by blast
  have snd_osM: "snd osM = extendeq_op attrs out_attrs x t" using ES by blast
  have val_set: "{(v, i). output.Val i v \<in> set (fst osM)} = EXTEND out_attrs attrs x t {(v, i). output.Val i v \<in> set out_\<alpha>}" using ES by blast
  have adv_out: "valid_Adv {i. output.Adv i \<in> set (fst osM)} (wm \<pi> \<alpha>) (Max (insert (wm \<pi> \<alpha>) {i. output.Adv i \<in> set out_\<alpha>}))" using ES by blast
  have wm_le: "wm \<pi> \<alpha> \<le> wm \<pi>' \<alpha>" using wf_ExtendEq(7) by (rule extend_pinput_wm)
  have Max_eq: "Max (insert (wm \<pi> \<alpha>) {i. output.Adv i \<in> set out_\<alpha>}) = wm \<pi>' \<alpha>"
    using Max_insert_Adv_eq[OF adv\<alpha> wm_le] by simp
  have M'F: "M' = comp_op (\<lambda>k. M_\<alpha>') (extendeq_op attrs out_attrs x t)"
    using M'_eq snd_osM by simp
  have lenoo: "\<And>w j. (w, j) \<in> oooverdicts \<pi> \<alpha> \<Longrightarrow> length w = length attrs"
    using attrs by (auto simp: oooverdicts_def)
  have lenoo': "\<And>w j. (w, j) \<in> oooverdicts \<pi>' \<alpha> \<Longrightarrow> length w = length attrs"
    using attrs by (auto simp: oooverdicts_def)
  have sub: "set attrs \<subseteq> set out_attrs"
    using attrs outa fvt by (auto simp: fv_tra_ExtendEq_set)
  show ?case
  proof (intro conjI)
    show "wf_state \<pi>' M' (ExtendEq \<alpha> x t)"
      using M'F wf\<alpha> attrs outa fvt by (auto intro!: wf_state.wf_ExtendEq)
    show "valid_outputs (wm \<pi> (ExtendEq \<alpha> x t)) (card (FV_tra (ExtendEq \<alpha> x t))) out"
      using val_out by (simp add: out_eq outa)
    show "{(v, i). Val i v \<in> set out} = oooverdicts \<pi>' (ExtendEq \<alpha> x t) - oooverdicts \<pi> (ExtendEq \<alpha> x t)"
      using val_set out\<alpha>
      by (simp add: out_eq oooverdicts_ExtendEq[OF fvt]
          EXTEND_Diff[OF lenoo' lenoo dattrs sub, unfolded attrs outa] attrs outa)
    show "valid_Adv {i. Adv i \<in> set out} (wm \<pi> (ExtendEq \<alpha> x t)) (wm \<pi>' (ExtendEq \<alpha> x t))"
      using adv_out Max_eq by (simp add: out_eq)
  qed
next 
    case (wf_Equality M_Equality t1 t2 \<pi> input \<pi>' out M')
  show ?case
  proof (cases "Formula.is_Const t1 \<and> Formula.is_Const t2")
    case True
    hence c1: "Formula.is_Const t1" and c2: "Formula.is_Const t2" by simp_all
    show ?thesis
    proof (cases input)
      case (Val p i v)
      have out_eq: "out = []" and M'_eq: "M' = equality_op t1 t2"
        using Val wf_Equality.hyps(1) wf_Equality.prems(2) by force+
      have ext: "extend_pinput (pinput.Val p i v) \<pi> = Some \<pi>'"
        using wf_Equality(3) Val by simp
      have tau': "\<And>k. ooo\<tau> \<pi>' k = ooo\<tau> \<pi> k"
        by (rule extend_pinput_Val_ooo\<tau>'[OF ext])
      have wmeq: "wm_pred \<pi>' = wm_pred \<pi>"
        by (rule extend_pinput_Val_wm_pred[OF ext])
      have ov_eq: "oooverdicts \<pi>' (Equality t1 t2) = oooverdicts \<pi> (Equality t1 t2)"
        by (simp add: oooverdicts_def tau')
      show ?thesis
      proof (intro conjI)
        show "wf_state \<pi>' M' (Equality t1 t2)"
          unfolding M'_eq by (rule wf_state.wf_Equality[OF refl wf_Equality(2)])
        show "valid_outputs (wm \<pi> (Equality t1 t2)) (card (FV_tra (Equality t1 t2))) out"
          by (simp add: out_eq)
        show "{(v, j). Val j v \<in> set out} = oooverdicts \<pi>' (Equality t1 t2) - oooverdicts \<pi> (Equality t1 t2)"
          by (simp add: out_eq ov_eq)
        show "valid_Adv {j. Adv j \<in> set out} (wm \<pi> (Equality t1 t2)) (wm \<pi>' (Equality t1 t2))"
          by (simp add: out_eq wmeq)
      qed
    next
      case (Adv i)
      have out_eq: "out = [output.Adv i]" and M'_eq: "M' = equality_op t1 t2"
        using wf_Equality(4) unfolding wf_Equality(1) Adv
        using Adv wf_Equality.hyps(1) wf_Equality.prems(2) by force+
      have ext: "extend_pinput (pinput.Adv i) \<pi> = Some \<pi>'"
        using wf_Equality(3) Adv by simp
      have tau': "\<And>k. ooo\<tau> \<pi>' k = ooo\<tau> \<pi> k"
        by (rule extend_pinput_Adv_ooo\<tau>'[OF ext])
      have wmpi': "wm_pred \<pi>' = i" by (rule extend_pinput_Adv_wm_pred[OF ext])
      have wmlt: "wm_pred \<pi> < i" by (rule extend_pinput_Adv_wm_pred_le[OF ext])
      have ov_eq: "oooverdicts \<pi>' (Equality t1 t2) = oooverdicts \<pi> (Equality t1 t2)"
        by (simp add: oooverdicts_def tau')
      show ?thesis
      proof (intro conjI)
        show "wf_state \<pi>' M' (Equality t1 t2)"
          unfolding M'_eq by (rule wf_state.wf_Equality[OF refl wf_Equality(2)])
        show "valid_outputs (wm \<pi> (Equality t1 t2)) (card (FV_tra (Equality t1 t2))) out"
          using wmlt by (simp add: out_eq)
        show "{(v, j). Val j v \<in> set out} = oooverdicts \<pi>' (Equality t1 t2) - oooverdicts \<pi> (Equality t1 t2)"
          by (simp add: out_eq ov_eq)
        show "valid_Adv {j. Adv j \<in> set out} (wm \<pi> (Equality t1 t2)) (wm \<pi>' (Equality t1 t2))"
          using wmlt by (simp add: out_eq wmpi')
      qed
    next
      case (TS i t)
      have out_eq: "out = (if eq_ok t1 t2 then [output.Val i []] else [])"
        and M'_eq: "M' = equality_op t1 t2"
        using wf_Equality(4) unfolding wf_Equality(1) TS
        by (auto simp add: c1 c2) (metis snd_conv)
      have ext: "extend_pinput (pinput.TS i t) \<pi> = Some \<pi>'"
        using wf_Equality(3) TS by simp
      have tau': "\<And>k. ooo\<tau> \<pi>' k = (if k = i then Some t else ooo\<tau> \<pi> k)"
        by (rule extend_pinput_TS_ooo\<tau>'[OF ext])
      have inone: "ooo\<tau> \<pi> i = None" and wmle: "wm_pred \<pi> \<le> i"
        using extend_pinput_TS_validD[OF ext] by auto
      have wmeq: "wm_pred \<pi>' = wm_pred \<pi>"
        by (rule extend_pinput_TS_wm_pred[OF ext])
      have ovE: "\<And>\<rho>. oooverdicts \<rho> (Equality t1 t2)
                    = (if eq_ok t1 t2 then {([], j) |j. ooo\<tau> \<rho> j \<noteq> None} else {})"
        using True eq_ok_eval by (auto simp: oooverdicts_def fv_tra_Equality[OF c1 c2] eq_ok_eval[OF c1 c2])
      show ?thesis
      proof (intro conjI)
        show "wf_state \<pi>' M' (Equality t1 t2)"
          unfolding M'_eq by (rule wf_state.wf_Equality[OF refl wf_Equality(2)])
        show "valid_outputs (wm \<pi> (Equality t1 t2)) (card (FV_tra (Equality t1 t2))) out"
          using wmle by (simp add: out_eq fv_tra_Equality[OF c1 c2] split: if_splits)
        show "{(v, j). Val j v \<in> set out} = oooverdicts \<pi>' (Equality t1 t2) - oooverdicts \<pi> (Equality t1 t2)"
          using inone by (auto simp: out_eq ovE tau')
        show "valid_Adv {j. Adv j \<in> set out} (wm \<pi> (Equality t1 t2)) (wm \<pi>' (Equality t1 t2))"
          by (simp add: out_eq wmeq split: if_splits)
      qed
    qed
  next
    case False
    note wf = wf_Equality(2)
    have ov: "\<And>\<rho>. oooverdicts \<rho> (Equality t1 t2) = {([get_val t1 t2], j) |j. ooo\<tau> \<rho> j \<noteq> None}"
      using oooverdicts_Equality_vc[OF wf False] by blast
    have fvc: "card (Formula.fv_trm t1 \<union> Formula.fv_trm t2) = Suc 0"
      using wf False by (cases t1; cases t2) auto
    show ?thesis
    proof (cases input)
      case (Val p i v)
      have out_eq: "out = []" and M'_eq: "M' = equality_op t1 t2"
        using Val wf_Equality.hyps(1) wf_Equality.prems(2) by force+
      have ext: "extend_pinput (pinput.Val p i v) \<pi> = Some \<pi>'"
        using wf_Equality(3) Val by simp
      have tau': "\<And>k. ooo\<tau> \<pi>' k = ooo\<tau> \<pi> k"
        by (rule extend_pinput_Val_ooo\<tau>'[OF ext])
      have wmeq: "wm_pred \<pi>' = wm_pred \<pi>"
        by (rule extend_pinput_Val_wm_pred[OF ext])
      have ov_eq: "oooverdicts \<pi>' (Equality t1 t2) = oooverdicts \<pi> (Equality t1 t2)"
        by (simp add: oooverdicts_def tau')
      show ?thesis
      proof (intro conjI)
        show "wf_state \<pi>' M' (Equality t1 t2)"
          unfolding M'_eq by (rule wf_state.wf_Equality[OF refl wf_Equality(2)])
        show "valid_outputs (wm \<pi> (Equality t1 t2)) (card (FV_tra (Equality t1 t2))) out"
          by (simp add: out_eq)
        show "{(v, j). Val j v \<in> set out} = oooverdicts \<pi>' (Equality t1 t2) - oooverdicts \<pi> (Equality t1 t2)"
          by (simp add: out_eq ov_eq)
        show "valid_Adv {j. Adv j \<in> set out} (wm \<pi> (Equality t1 t2)) (wm \<pi>' (Equality t1 t2))"
          by (simp add: out_eq wmeq)
      qed
    next
      case (Adv i)
      have out_eq: "out = [output.Adv i]" and M'_eq: "M' = equality_op t1 t2"
        using wf_Equality(4) unfolding wf_Equality(1) Adv
        using Adv wf_Equality.hyps(1) wf_Equality.prems(2) by force+
      have ext: "extend_pinput (pinput.Adv i) \<pi> = Some \<pi>'"
        using wf_Equality(3) Adv by simp
      have tau': "\<And>k. ooo\<tau> \<pi>' k = ooo\<tau> \<pi> k"
        by (rule extend_pinput_Adv_ooo\<tau>'[OF ext])
      have wmpi': "wm_pred \<pi>' = i" by (rule extend_pinput_Adv_wm_pred[OF ext])
      have wmlt: "wm_pred \<pi> < i" by (rule extend_pinput_Adv_wm_pred_le[OF ext])
      have ov_eq: "oooverdicts \<pi>' (Equality t1 t2) = oooverdicts \<pi> (Equality t1 t2)"
        by (simp add: oooverdicts_def tau')
      show ?thesis
      proof (intro conjI)
        show "wf_state \<pi>' M' (Equality t1 t2)"
          unfolding M'_eq by (rule wf_state.wf_Equality[OF refl wf_Equality(2)])
        show "valid_outputs (wm \<pi> (Equality t1 t2)) (card (FV_tra (Equality t1 t2))) out"
          using wmlt by (simp add: out_eq)
        show "{(v, j). Val j v \<in> set out} = oooverdicts \<pi>' (Equality t1 t2) - oooverdicts \<pi> (Equality t1 t2)"
          by (simp add: out_eq ov_eq)
        show "valid_Adv {j. Adv j \<in> set out} (wm \<pi> (Equality t1 t2)) (wm \<pi>' (Equality t1 t2))"
          using wmlt by (simp add: out_eq wmpi')
      qed
    next
      case (TS i t)
      have out_eq: "out = [output.Val i [get_val t1 t2]]" and M'_eq: "M' = equality_op t1 t2"
        using False TS wf_Equality.hyps(1) wf_Equality.prems(2) by force+
      have ext: "extend_pinput (pinput.TS i t) \<pi> = Some \<pi>'"
        using wf_Equality(3) TS by simp
      have tau': "\<And>k. ooo\<tau> \<pi>' k = (if k = i then Some t else ooo\<tau> \<pi> k)"
        by (rule extend_pinput_TS_ooo\<tau>'[OF ext])
      have inone: "ooo\<tau> \<pi> i = None" and wmle: "wm_pred \<pi> \<le> i"
        using extend_pinput_TS_validD[OF ext] by auto
      have wmeq: "wm_pred \<pi>' = wm_pred \<pi>" by (rule extend_pinput_TS_wm_pred[OF ext])
      have cardE: "card (FV_tra (Equality t1 t2)) = Suc 0"
        using fv_len_Equality_vc[OF wf False] by (metis distinct_card distinct_fv_tra)
      show ?thesis
      proof (intro conjI)
        show "wf_state \<pi>' M' (Equality t1 t2)"
          unfolding M'_eq by (rule wf_state.wf_Equality[OF refl wf_Equality(2)])
        show "valid_outputs (wm \<pi> (Equality t1 t2)) (card (FV_tra (Equality t1 t2))) out"
          using cardE out_eq wmle by force
        show "{(v, j). Val j v \<in> set out} = oooverdicts \<pi>' (Equality t1 t2) - oooverdicts \<pi> (Equality t1 t2)"
          using inone by (auto simp: out_eq ov tau')
        show "valid_Adv {j. Adv j \<in> set out} (wm \<pi> (Equality t1 t2)) (wm \<pi>' (Equality t1 t2))"
          by (simp add: out_eq wmeq)
      qed
    qed
  qed
next
  case (wf_NegSince M_NegSince M_\<alpha> M_\<beta> f proj I obs attrs back_index sats_seqs \<pi> \<alpha> \<beta> input \<pi>' out M_NegSince')
  define out_\<alpha> where "out_\<alpha> = fst (step M_\<alpha> input)"
  define M_\<alpha>' where "M_\<alpha>' = snd (step M_\<alpha> input)"
  define out_\<beta> where "out_\<beta> = fst (step M_\<beta> input)"
  define M_\<beta>' where "M_\<beta>' = snd (step M_\<beta> input)"
  from wf_NegSince(3)[OF wf_NegSince(7), of out_\<alpha> M_\<alpha>']
         wf_NegSince(5)[OF wf_NegSince(7), of out_\<beta> M_\<beta>']
    have wf: "wf_state \<pi>' M_\<alpha>' \<alpha>" "wf_state \<pi>' M_\<beta>' \<beta>" and
      valid: "valid_outputs (wm \<pi> \<alpha>) (card (FV_tra \<alpha>)) out_\<alpha>"
             "valid_outputs (wm \<pi> \<beta>) (card (FV_tra \<beta>)) out_\<beta>" and
      out: "{(v, i). Val i v \<in> set out_\<beta>} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
           "{(v, i). Val i v \<in> set out_\<alpha>} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>" and
      adv: "valid_Adv {i. Adv i \<in> set out_\<alpha>} (wm \<pi> \<alpha>) (wm \<pi>' \<alpha>)"
           "valid_Adv {i. Adv i \<in> set out_\<beta>} (wm \<pi> \<beta>) (wm \<pi>' \<beta>)"
      by (auto simp: out_\<alpha>_def out_\<beta>_def M_\<alpha>'_def M_\<beta>'_def)
    define out_M' where "out_M' = steps (neg_since_op f proj I obs attrs back_index sats_seqs) (ii input)"
    define out_M'' where "out_M'' = steps (snd out_M') (map (oi 2) out_\<beta>)"
    define out_M''' where "out_M''' = steps (snd out_M'') (map (oi 1) out_\<alpha>)"
    from wf_NegSince(6) have attrs_alt: "(\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) = attrs"
    unfolding wf_negsince_gc_def wf_negi_gc_def by (auto simp: fun_eq_iff dest!: not1_2_eq_2)
    have a1: "attrs 1 = fv_tra \<alpha>" and a2: "attrs 2 = fv_tra \<beta>"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and dist2: "distinct (attrs 2)"
      and f1: "f 1 = wm \<pi> \<alpha>" and f2: "f 2 = wm \<pi> \<beta>"
      and wfobs: "wf_obs_seq obs"
      using wf_NegSince(6) by (simp_all add: wf_negsince_gc_def wf_negi_gc_def)
    have refl: "obs_reflects_trace \<pi> obs" by (rule wf_negsince_gc_imp_obs_reflects[OF wf_NegSince(6)])
    let ?ins = "ii input @ map (oi (2 :: 2)) out_\<beta> @ map (oi 1) out_\<alpha>"
    have out_alt: "out = fst out_M' @ fst out_M'' @ fst out_M'''"
      using wf_NegSince(8)
      unfolding out_M'_def out_M''_def out_M'''_def wf_NegSince(1)
      by (cases input) (auto simp add: steps_Cons steps_append enum_2' out_\<beta>_def out_\<alpha>_def split_beta)
    have *: "oooverdicts \<pi> \<alpha> \<union> {(v, i). output.Val i v \<in> set out_\<alpha>} = oooverdicts \<pi>' \<alpha>"
        "oooverdicts \<pi> \<beta> \<union> {(v, i). output.Val i v \<in> set out_\<beta>} = oooverdicts \<pi>' \<beta>"
      using out wf_NegSince(7) by (auto dest: extend_pinput_oooverdicts)
    have inp: "valid_inputs f attrs (map (oi 2) out_\<beta>)" "valid_inputs f attrs (map (oi 1) out_\<alpha>)"
      using valid wf_NegSince(6) 
      by (auto simp add: wf_negsince_gc_def wf_negi_gc_def valid_outputs_valid_inputs)    
    have vin: "valid_inputs f attrs ?ins"
      unfolding valid_inputs_TS_front by (rule valid_inputs_append[OF inp]) simp
    have advb: "\<And>k i. input.Adv k i \<in> set (map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>) \<Longrightarrow> i \<le> wm_pred \<pi>'"
      by (rule batch_adv_bound[OF adv(1) adv(2)])
    have nots: "\<And>tp ts. input.TS tp ts \<notin> set (map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>)"
      by (metis Un_iff set_append in_oi_TS)
    have fwm: "min (f 1) (f 2) \<le> wm_pred \<pi>"
      by (simp add: f1 f2 min.coboundedI1 wm_wm_pred)
    have vts: "valid_ts f obs ?ins"
      by (rule since_valid_ts_discharge[OF refl wfobs wf_NegSince(7) advb nots fwm])
    have okl: "obs_known_lit \<pi> obs"
      using refl unfolding obs_known_lit_def obs_reflects_trace_def by blast
    have compl: "\<forall>p < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>). \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
      using obs_known_lit_compl[OF okl] wm_wm_pred[of \<pi> \<alpha>] by fastforce
    have D2: "\<forall>(va, j)\<in>oooverdicts \<pi> \<beta>. length va = length (attrs 2)"
      using a2 by (auto simp: oooverdicts_def)
    have steps_eq: "steps (neg_since_op f proj I obs attrs back_index sats_seqs) ?ins
        = (fst out_M' @ fst out_M'' @ fst out_M''', snd out_M''')"
      unfolding out_M'_def out_M''_def out_M'''_def by (simp add: steps_append split_beta)
    note SOS = neg_since_op_steps_gc[OF conjI[OF wf_negi_gc_init[OF wf_NegSince(6)] wf_negsince_gc_imp_sats_maximal[OF wf_NegSince(6)]] vin vts steps_eq compl D2]
    have onetwo: "(1 :: 2) \<noteq> 2" using enum_distinct[where 'a = 2] unfolding enum_2' by auto
    have val1: "{(v, i). input.Val 1 i v \<in> set ?ins} = {(v, i). output.Val i v \<in> set out_\<alpha>}"
      by (auto simp: ii_no_Val elim!: oi.elims[OF sym] intro: rev_image_eqI)
    have val2: "{(v, i). input.Val 2 i v \<in> set ?ins} = {(v, i). output.Val i v \<in> set out_\<beta>}"
      by (auto simp: ii_no_Val elim!: oi.elims[OF sym] intro: rev_image_eqI)
    have adv1: "{i. input.Adv 1 i \<in> set ?ins} = {i. output.Adv i \<in> set out_\<alpha>}"
      by (auto simp: ii_no_Adv elim!: oi.elims[OF sym] intro: rev_image_eqI)
    have adv2: "{i. input.Adv 2 i \<in> set ?ins} = {i. output.Adv i \<in> set out_\<beta>}"
      by (auto simp: ii_no_Adv elim!: oi.elims[OF sym] intro: rev_image_eqI)
    have wmle: "wm \<pi> \<alpha> \<le> wm \<pi>' \<alpha>" "wm \<pi> \<beta> \<le> wm \<pi>' \<beta>"
      by (rule extend_pinput_wm[OF wf_NegSince(7)])+
    have Mx\<alpha>: "Max (insert (wm \<pi> \<alpha>) {i. input.Adv 1 i \<in> set ?ins}) = wm \<pi>' \<alpha>"
      unfolding adv1 by (rule Max_insert_Adv_eq[OF adv(1) wmle(1)])
    have Mx\<beta>: "Max (insert (wm \<pi> \<beta>) {i. input.Adv 2 i \<in> set ?ins}) = wm \<pi>' \<beta>"
      unfolding adv2 by (rule Max_insert_Adv_eq[OF adv(2) wmle(2)])
    have U\<alpha>: "oooverdicts \<pi> \<alpha> \<union> {(v, i). input.Val 1 i v \<in> set ?ins} = oooverdicts \<pi>' \<alpha>"
      unfolding val1 by (rule *(1))
    have U\<beta>: "oooverdicts \<pi> \<beta> \<union> {(v, i). input.Val 2 i v \<in> set ?ins} = oooverdicts \<pi>' \<beta>"
      unfolding val2 by (rule *(2))
    from SOS[THEN conjunct2, THEN conjunct1] obtain f3 bi3 ss3 obs3 where
      Meq: "snd out_M''' = neg_since_op f3 proj I obs3 attrs bi3 ss3" and
      wfi3: "wf_negi_gc Temporal.Past (min (wm \<pi>' \<alpha>) (wm \<pi>' \<beta>) - 1) (wm \<pi>' \<alpha>) (wm \<pi>' \<beta>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) \<alpha> \<beta> f3 proj I obs3 attrs bi3 ss3" and
      delta3: "{(v, i). output.Val i v \<in> set (fst out_M' @ fst out_M'' @ fst out_M''')}
             = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) `
               (NEGSINCE I obs3 attrs (wm \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) - NEGSINCE I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>))" and
      obs3eq: "obs3 = obs_after obs ?ins" and
      sm3: "sats_maximal proj (absent_below (wm \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>)) ss3"
      unfolding Mx\<alpha> Mx\<beta> U\<alpha> U\<beta> by blast
    have obnoTS: "obs_after obs ?ins = obs_after obs (ii input)"
      by (simp add: obs_after_append obs_after_no_TS[OF nots])
         (metis ii.elims ii.simps(1) in_oi_TS obs_after_Cons(3) obs_after_Nil obs_after_no_TS)
    have refl3: "obs_reflects_trace \<pi>' obs3"
    proof (cases input)
      case (Val p i v)
      thus ?thesis using obs_reflects_Val[OF refl] wf_NegSince(7) unfolding obs3eq obnoTS
        by (metis ii.simps(2) obnoTS obs_after_Nil)
    next
      case (Adv i)
      thus ?thesis using obs_reflects_Adv[OF refl] wf_NegSince(7) unfolding obs3eq obnoTS
        by (metis ii.simps(3) obnoTS obs_after_Nil)
    next
      case (TS tp t)
      thus ?thesis using obs_reflects_TS[OF refl wfobs] wf_NegSince(7) unfolding obs3eq obnoTS
        by (metis ii.simps(1) obnoTS obs_after_Cons(3) obs_after_Nil)
    qed
    have fvS: "fv_tra (NegSince \<alpha> I \<beta>) = sane_union (attrs 1) (attrs 2)"
      unfolding a1 a2 by (simp add: fv_tra_def)
    have cardS: "card (FV_tra (NegSince \<alpha> I \<beta>)) = length (sane_union (attrs 1) (attrs 2))"
      by (metis distinct_card distinct_fv_tra fvS)
    have "\<exists>f'' obs'' back_index'' sats_seqs''. 
      snd out_M''' = neg_since_op f'' proj I obs'' attrs back_index'' sats_seqs'' \<and> 
      wf_negsince_gc \<pi>' \<alpha> \<beta> f'' proj I obs'' attrs back_index'' sats_seqs''"
      using Meq wf_negsince_gc_repack[OF wfi3 sm3 refl3] by blast
    then obtain f'' obs'' back_index'' sats_seqs'' where
    since_op: "snd out_M''' = neg_since_op f'' proj I obs'' attrs back_index'' sats_seqs''" and
    wf_since: "wf_negsince_gc \<pi>' \<alpha> \<beta> f'' proj I obs'' attrs back_index'' sats_seqs''"
      by blast
       have "wf_state \<pi>' M_NegSince' (NegSince \<alpha> I \<beta>)"
    proof (rule wf_state.wf_NegSince[OF _ wf wf_since])
      have M_raw: "M_NegSince' = comp_op ((\<lambda>k. if k = 1 then M_\<alpha> else M_\<beta>)(2 := M_\<beta>', 1 := M_\<alpha>'))
          (snd (steps (snd (steps (snd (steps (neg_since_op f proj I obs attrs back_index sats_seqs) (ii input))) (map (oi 2) out_\<beta>))) (map (oi 1) out_\<alpha>)))"
        using wf_NegSince(8) unfolding wf_NegSince(1) comp_op.sel
        by (simp add: enum_2' out_\<alpha>_def[symmetric] M_\<alpha>'_def[symmetric] out_\<beta>_def[symmetric] M_\<beta>'_def[symmetric])
      have fn_eq: "(\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>)(2 := M_\<beta>', 1 := M_\<alpha>') = (\<lambda>k. if k = 1 then M_\<alpha>' else M_\<beta>')"
        using exhaust_2' by force
      have since_eq: "snd (steps (snd (steps (snd (steps (neg_since_op f proj I obs attrs back_index sats_seqs) (ii input))) (map (oi 2) out_\<beta>))) (map (oi 1) out_\<alpha>)) = neg_since_op f'' proj I obs'' attrs back_index'' sats_seqs''"
        using since_op by (cases input) (simp_all add: out_M'''_def out_M''_def out_M'_def steps_Cons)
      show "M_NegSince' = comp_op (\<lambda>k. if k = 1 then M_\<alpha>' else M_\<beta>') (neg_since_op f'' proj I obs'' attrs back_index'' sats_seqs'')"
        unfolding M_raw fn_eq since_eq by simp
    qed
    moreover have "valid_outputs (wm \<pi> (NegSince \<alpha> I \<beta>)) (card (FV_tra (NegSince \<alpha> I \<beta>))) out"
      using SOS cardS out_alt by auto
    moreover have "{(v, i). output.Val i v \<in> set out} =
       oooverdicts \<pi>' (NegSince \<alpha> I \<beta>) - oooverdicts \<pi> (NegSince \<alpha> I \<beta>)"
    proof -
      have sb: "set (attrs 2) \<subseteq> set (sane_union (attrs 1) (attrs 2))"
        by (simp)
      have lenB: "\<And>v j. (v, j) \<in> oooverdicts \<pi> \<beta> \<Longrightarrow> length v = length (attrs 2)"
        using D2 by auto
      have lenB': "\<And>v j. (v, j) \<in> oooverdicts \<pi>' \<beta> \<Longrightarrow> length v = length (attrs 2)"
        unfolding a2 by (auto simp: oooverdicts_def)
      have lenA: "\<And>v i. (v, i) \<in> NEGSINCE I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<Longrightarrow> length v = length (attrs 2)"
        by (auto simp: NEGSINCE_def dest: lenB)
      have lenA': "\<And>v i. (v, i) \<in> NEGSINCE I obs3 attrs (wm \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) \<Longrightarrow> length v = length (attrs 2)"
        by (auto simp: NEGSINCE_def dest: lenB')
      have inj: "\<And>v w. length v = length (attrs 2) \<Longrightarrow> length w = length (attrs 2) \<Longrightarrow>
          perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v = perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w \<Longrightarrow> v = w"
        by (metis perm_tuple_cancel[OF dist2 sb])
      have imgdiff: "(\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` (NEGSINCE I obs3 attrs (wm \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) - NEGSINCE I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>))
                   = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` NEGSINCE I obs3 attrs (wm \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)
                   - (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` NEGSINCE I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
      proof (intro equalityI subsetI)
        fix x assume "x \<in> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` (NEGSINCE I obs3 attrs (wm \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) - NEGSINCE I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>))"
        then obtain v i where xeq: "x = (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)"
          and vA': "(v, i) \<in> NEGSINCE I obs3 attrs (wm \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)"
          and vnA: "(v, i) \<notin> NEGSINCE I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)" by auto
        have "x \<notin> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` NEGSINCE I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
        proof
          assume "x \<in> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` NEGSINCE I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
          then obtain w j where weq: "x = (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, j)"
            and wA: "(w, j) \<in> NEGSINCE I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)" by auto
          have ij: "i = j" using xeq weq by simp
          have pe: "perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v = perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w"
            using xeq weq by simp
          have "v = w" by (rule inj[OF lenA'[OF vA'] lenA[OF wA] pe])
          thus False using vnA wA ij by simp
        qed
        thus "x \<in> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` NEGSINCE I obs3 attrs (wm \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) - (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` NEGSINCE I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
          using xeq vA' by auto
      next
        fix x assume "x \<in> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` NEGSINCE I obs3 attrs (wm \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) - (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` NEGSINCE I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
        then obtain v i where xeq: "x = (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)"
          and vA': "(v, i) \<in> NEGSINCE I obs3 attrs (wm \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)"
          and xn: "x \<notin> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` NEGSINCE I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)" by auto
        have "(v, i) \<notin> NEGSINCE I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)" using xn xeq by auto
        thus "x \<in> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` (NEGSINCE I obs3 attrs (wm \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) - NEGSINCE I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>))"
          using vA' xeq by auto
      qed
      have ovd: "oooverdicts \<pi> (NegSince \<alpha> I \<beta>) = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` NEGSINCE I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
        by (rule oooverdicts_NegSince_NEGSINCE[OF refl fv a1 a2])
      have ovd': "oooverdicts \<pi>' (NegSince \<alpha> I \<beta>) = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` NEGSINCE I obs3 attrs (wm \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)"
        by (rule oooverdicts_NegSince_NEGSINCE[OF refl3 fv a1 a2])
      show ?thesis unfolding out_alt delta3 imgdiff ovd ovd' ..
    qed
    moreover have "valid_Adv {i. output.Adv i \<in> set out} (wm \<pi> (NegSince \<alpha> I \<beta>)) (wm \<pi>' (NegSince \<alpha> I \<beta>))" 
      using Mx\<alpha> Mx\<beta> SOS out_alt by auto
    ultimately show ?case by blast
next
  case (wf_NegUntil M_NegUntil M_\<alpha> M_\<beta> f proj I obs attrs back_index sats_seqs \<pi> \<alpha> \<beta> input \<pi>' out M_NegUntil')
  define out_\<alpha> where "out_\<alpha> = fst (step M_\<alpha> input)"
  define M_\<alpha>' where "M_\<alpha>' = snd (step M_\<alpha> input)"
  define out_\<beta> where "out_\<beta> = fst (step M_\<beta> input)"
  define M_\<beta>' where "M_\<beta>' = snd (step M_\<beta> input)"
  from wf_NegUntil(3)[OF wf_NegUntil(7), of out_\<alpha> M_\<alpha>']
         wf_NegUntil(5)[OF wf_NegUntil(7), of out_\<beta> M_\<beta>']
    have wf: "wf_state \<pi>' M_\<alpha>' \<alpha>" "wf_state \<pi>' M_\<beta>' \<beta>" and
      valid: "valid_outputs (wm \<pi> \<alpha>) (card (FV_tra \<alpha>)) out_\<alpha>"
             "valid_outputs (wm \<pi> \<beta>) (card (FV_tra \<beta>)) out_\<beta>" and
      out: "{(v, i). Val i v \<in> set out_\<beta>} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
           "{(v, i). Val i v \<in> set out_\<alpha>} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>" and
      adv: "valid_Adv {i. Adv i \<in> set out_\<alpha>} (wm \<pi> \<alpha>) (wm \<pi>' \<alpha>)"
           "valid_Adv {i. Adv i \<in> set out_\<beta>} (wm \<pi> \<beta>) (wm \<pi>' \<beta>)"
      by (auto simp: out_\<alpha>_def out_\<beta>_def M_\<alpha>'_def M_\<beta>'_def)
    define out_M' where "out_M' = steps (neg_until_op f proj I obs attrs back_index sats_seqs) (ii input)"
    define out_M'' where "out_M'' = steps (snd out_M') (map (oi 2) out_\<beta>)"
    define out_M''' where "out_M''' = steps (snd out_M'') (map (oi 1) out_\<alpha>)"
    from wf_NegUntil(6) have attrs_alt: "(\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) = attrs"
    unfolding wf_neguntil_gc_def wf_negi_gc_def by (auto simp: fun_eq_iff dest!: not1_2_eq_2)
    have a1: "attrs 1 = fv_tra \<alpha>" and a2: "attrs 2 = fv_tra \<beta>"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and dist2: "distinct (attrs 2)"
      and f1: "f 1 = wm \<pi> \<alpha>" and f2: "f 2 = wm \<pi> \<beta>"
      and wfobs: "wf_obs_seq obs"
      using wf_NegUntil(6) by (simp_all add: wf_neguntil_gc_def wf_negi_gc_def)
    have refl: "obs_reflects_trace \<pi> obs" by (rule wf_neguntil_gc_imp_obs_reflects[OF wf_NegUntil(6)])
    let ?ins = "ii input @ map (oi (2 :: 2)) out_\<beta> @ map (oi 1) out_\<alpha>"
    have out_alt: "out = fst out_M' @ fst out_M'' @ fst out_M'''"
      using wf_NegUntil(8)
      unfolding out_M'_def out_M''_def out_M'''_def wf_NegUntil(1)
      by (cases input) (auto simp add: steps_Cons steps_append enum_2' out_\<beta>_def out_\<alpha>_def split_beta)  
    have *: "oooverdicts \<pi> \<alpha> \<union> {(v, i). output.Val i v \<in> set out_\<alpha>} = oooverdicts \<pi>' \<alpha>"
        "oooverdicts \<pi> \<beta> \<union> {(v, i). output.Val i v \<in> set out_\<beta>} = oooverdicts \<pi>' \<beta>"
      using out wf_NegUntil(7) by (auto dest: extend_pinput_oooverdicts)
    have inp: "valid_inputs f attrs (map (oi 2) out_\<beta>)" "valid_inputs f attrs (map (oi 1) out_\<alpha>)"
      using valid wf_NegUntil(6) 
      by (auto simp add: wf_neguntil_gc_def wf_negi_gc_def valid_outputs_valid_inputs) 
    have vin: "valid_inputs f attrs ?ins"
      unfolding valid_inputs_TS_front by (rule valid_inputs_append[OF inp]) simp
    have advb: "\<And>k i. input.Adv k i \<in> set (map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>) \<Longrightarrow> i \<le> wm_pred \<pi>'"
      by (rule batch_adv_bound[OF adv(1) adv(2)])
    have nots: "\<And>tp ts. input.TS tp ts \<notin> set (map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>)"
      by (metis Un_iff set_append in_oi_TS)
    have fwm: "min (f 1) (f 2) \<le> wm_pred \<pi>"
      by (simp add: f1 f2 min.coboundedI1 wm_wm_pred)
    have vts: "valid_ts f obs ?ins"
      by (rule since_valid_ts_discharge[OF refl wfobs wf_NegUntil(7) advb nots fwm])
    have okl: "obs_known_lit \<pi> obs"
      using refl unfolding obs_known_lit_def obs_reflects_trace_def by blast
    have compl: "\<forall>p < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>). \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
      using obs_known_lit_compl[OF okl] wm_wm_pred[of \<pi> \<alpha>] by fastforce
    have D2: "\<forall>(va, j)\<in>oooverdicts \<pi> \<beta>. length va = length (attrs 2)"
      using a2 by (auto simp: oooverdicts_def)
    have steps_eq: "steps (neg_until_op f proj I obs attrs back_index sats_seqs) ?ins
        = (fst out_M' @ fst out_M'' @ fst out_M''', snd out_M''')"
      unfolding out_M'_def out_M''_def out_M'''_def by (simp add: steps_append split_beta)
    note SOS = neg_until_op_steps_gc[OF conjI[OF wf_negi_gc_init_fut[OF wf_NegUntil(6)] wf_neguntil_gc_imp_sats_maximal[OF wf_NegUntil(6)]] vin vts steps_eq compl D2]
    have onetwo: "(1 :: 2) \<noteq> 2" using enum_distinct[where 'a = 2] unfolding enum_2' by auto
    have val1: "{(v, i). input.Val 1 i v \<in> set ?ins} = {(v, i). output.Val i v \<in> set out_\<alpha>}"
      by (auto simp: ii_no_Val elim!: oi.elims[OF sym] intro: rev_image_eqI)
    have val2: "{(v, i). input.Val 2 i v \<in> set ?ins} = {(v, i). output.Val i v \<in> set out_\<beta>}"
      by (auto simp: ii_no_Val elim!: oi.elims[OF sym] intro: rev_image_eqI)
    have adv1: "{i. input.Adv 1 i \<in> set ?ins} = {i. output.Adv i \<in> set out_\<alpha>}"
      by (auto simp: ii_no_Adv elim!: oi.elims[OF sym] intro: rev_image_eqI)
    have adv2: "{i. input.Adv 2 i \<in> set ?ins} = {i. output.Adv i \<in> set out_\<beta>}"
      by (auto simp: ii_no_Adv elim!: oi.elims[OF sym] intro: rev_image_eqI)
    have wmle: "wm \<pi> \<alpha> \<le> wm \<pi>' \<alpha>" "wm \<pi> \<beta> \<le> wm \<pi>' \<beta>"
      by (rule extend_pinput_wm[OF wf_NegUntil(7)])+
    have Mx\<alpha>: "Max (insert (wm \<pi> \<alpha>) {i. input.Adv 1 i \<in> set ?ins}) = wm \<pi>' \<alpha>"
      unfolding adv1 by (rule Max_insert_Adv_eq[OF adv(1) wmle(1)])
    have Mx\<beta>: "Max (insert (wm \<pi> \<beta>) {i. input.Adv 2 i \<in> set ?ins}) = wm \<pi>' \<beta>"
      unfolding adv2 by (rule Max_insert_Adv_eq[OF adv(2) wmle(2)])
    have U\<alpha>: "oooverdicts \<pi> \<alpha> \<union> {(v, i). input.Val 1 i v \<in> set ?ins} = oooverdicts \<pi>' \<alpha>"
      unfolding val1 by (rule *(1))
    have U\<beta>: "oooverdicts \<pi> \<beta> \<union> {(v, i). input.Val 2 i v \<in> set ?ins} = oooverdicts \<pi>' \<beta>"
      unfolding val2 by (rule *(2))
    from SOS[THEN conjunct2, THEN conjunct1] obtain f3 bi3 ss3 obs3 where
      Meq: "snd out_M''' = neg_until_op f3 proj I obs3 attrs bi3 ss3" and
      wfi3: "wf_negi_gc Temporal.Future (wm_until_op I obs3 (min (wm \<pi>' \<alpha>) (wm \<pi>' \<beta>)) - 1) (wm \<pi>' \<alpha>) (wm \<pi>' \<beta>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) \<alpha> \<beta> f3 proj I obs3 attrs bi3 ss3" and
      delta3: "{(v, i). output.Val i v \<in> set (fst out_M' @ fst out_M'' @ fst out_M''')}
             = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) `
               (NEGUNTIL I obs3 attrs (wm \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) - NEGUNTIL I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>))" and
      obs3eq: "obs3 = obs_after obs ?ins" and
      sm3: "sats_maximal_fut proj (absent_below (wm \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>)) ss3"
      unfolding Mx\<alpha> Mx\<beta> U\<alpha> U\<beta> by blast
    have obnoTS: "obs_after obs ?ins = obs_after obs (ii input)"
      by (simp add: obs_after_append obs_after_no_TS[OF nots])
         (metis ii.elims ii.simps(1) in_oi_TS obs_after_Cons(3) obs_after_Nil obs_after_no_TS)
    have refl3: "obs_reflects_trace \<pi>' obs3"
    proof (cases input)
      case (Val p i v)
      thus ?thesis using obs_reflects_Val[OF refl] wf_NegUntil(7) unfolding obs3eq obnoTS
        by (metis ii.simps(2) obnoTS obs_after_Nil)
    next
      case (Adv i)
      thus ?thesis using obs_reflects_Adv[OF refl] wf_NegUntil(7) unfolding obs3eq obnoTS
        by (metis ii.simps(3) obnoTS obs_after_Nil)
    next
      case (TS tp t)
      thus ?thesis using obs_reflects_TS[OF refl wfobs] wf_NegUntil(7) unfolding obs3eq obnoTS
        by (metis ii.simps(1) obnoTS obs_after_Cons(3) obs_after_Nil)
    qed
    have wmEQ: "wm_until_op I obs (min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)) = wm \<pi> (NegUntil \<alpha> I \<beta>)"
      by (rule wm_until_op_eq_wm_neguntil[OF refl])
    have wmEQ3: "wm_until_op I obs3 (min (wm \<pi>' \<alpha>) (wm \<pi>' \<beta>)) = wm \<pi>' (NegUntil \<alpha> I \<beta>)"
      by (rule wm_until_op_eq_wm_neguntil[OF refl3])
    have fvS: "fv_tra (NegUntil \<alpha> I \<beta>) = sane_union (attrs 1) (attrs 2)"
      unfolding a1 a2 by (simp add: fv_tra_def)
    have cardS: "card (FV_tra (NegUntil \<alpha> I \<beta>)) = length (sane_union (attrs 1) (attrs 2))"
      by (metis distinct_card distinct_fv_tra fvS)
    have "\<exists>f'' obs'' back_index'' sats_seqs''. 
      snd out_M''' = neg_until_op f'' proj I obs'' attrs back_index'' sats_seqs'' \<and> 
      wf_neguntil_gc \<pi>' \<alpha> \<beta> f'' proj I obs'' attrs back_index'' sats_seqs''"
      using Meq wf_neguntil_gc_repack[OF wfi3 sm3 refl3] by blast
    then obtain f'' obs'' back_index'' sats_seqs'' where
    until_opf: "snd out_M''' = neg_until_op f'' proj I obs'' attrs back_index'' sats_seqs''" and
    wfng: "wf_neguntil_gc \<pi>' \<alpha> \<beta> f'' proj I obs'' attrs back_index'' sats_seqs''"
      by blast
    have "wf_state \<pi>' M_NegUntil' (NegUntil \<alpha> I \<beta>)"
    proof (rule wf_state.wf_NegUntil[OF _ wf wfng])
      have M_raw: "M_NegUntil' = comp_op ((\<lambda>k. if k = 1 then M_\<alpha> else M_\<beta>)(2 := M_\<beta>', 1 := M_\<alpha>'))
          (snd (steps (snd (steps (snd (steps (neg_until_op f proj I obs attrs back_index sats_seqs) (ii input))) (map (oi 2) out_\<beta>))) (map (oi 1) out_\<alpha>)))"
        using wf_NegUntil(8) unfolding wf_NegUntil(1) comp_op.sel
        by (simp add: enum_2' out_\<alpha>_def[symmetric] M_\<alpha>'_def[symmetric] out_\<beta>_def[symmetric] M_\<beta>'_def[symmetric])
      have fn_eq: "(\<lambda>k::2. if k = 1 then M_\<alpha> else M_\<beta>)(2 := M_\<beta>', 1 := M_\<alpha>') = (\<lambda>k. if k = 1 then M_\<alpha>' else M_\<beta>')"
        using exhaust_2' by force
      have until_eq: "snd (steps (snd (steps (snd (steps (neg_until_op f proj I obs attrs back_index sats_seqs) (ii input))) (map (oi 2) out_\<beta>))) (map (oi 1) out_\<alpha>)) = neg_until_op f'' proj I obs'' attrs back_index'' sats_seqs''"
        using until_opf by (cases input) (simp_all add: out_M'''_def out_M''_def out_M'_def steps_Cons)
      show "M_NegUntil' = comp_op (\<lambda>k. if k = 1 then M_\<alpha>' else M_\<beta>') (neg_until_op f'' proj I obs'' attrs back_index'' sats_seqs'')"
        unfolding M_raw fn_eq until_eq by simp
    qed
    moreover have "valid_outputs (wm \<pi> (NegUntil \<alpha> I \<beta>)) (card (FV_tra (NegUntil \<alpha> I \<beta>))) out"
      using SOS cardS out_alt wmEQ by auto
    moreover have "{(v, i). output.Val i v \<in> set out} =
       oooverdicts \<pi>' (NegUntil \<alpha> I \<beta>) - oooverdicts \<pi> (NegUntil \<alpha> I \<beta>)"
    proof -
      have sb: "set (attrs 2) \<subseteq> set (sane_union (attrs 1) (attrs 2))"
        by (simp)
      have lenB: "\<And>v j. (v, j) \<in> oooverdicts \<pi> \<beta> \<Longrightarrow> length v = length (attrs 2)"
        using D2 by auto
      have lenB': "\<And>v j. (v, j) \<in> oooverdicts \<pi>' \<beta> \<Longrightarrow> length v = length (attrs 2)"
        unfolding a2 by (auto simp: oooverdicts_def)
      have lenA: "\<And>v i. (v, i) \<in> NEGUNTIL I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<Longrightarrow> length v = length (attrs 2)"
        by (auto simp: NEGUNTIL_def dest: lenB)
      have lenA': "\<And>v i. (v, i) \<in> NEGUNTIL I obs3 attrs (wm \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) \<Longrightarrow> length v = length (attrs 2)"
        by (auto simp: NEGUNTIL_def dest: lenB')
      have inj: "\<And>v w. length v = length (attrs 2) \<Longrightarrow> length w = length (attrs 2) \<Longrightarrow>
          perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v = perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w \<Longrightarrow> v = w"
        by (metis perm_tuple_cancel[OF dist2 sb])
      have imgdiff: "(\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` (NEGUNTIL I obs3 attrs (wm \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) - NEGUNTIL I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>))
                   = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` NEGUNTIL I obs3 attrs (wm \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)
                   - (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` NEGUNTIL I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
      proof (intro equalityI subsetI)
        fix x assume "x \<in> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` (NEGUNTIL I obs3 attrs (wm \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) - NEGUNTIL I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>))"
        then obtain v i where xeq: "x = (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)"
          and vA': "(v, i) \<in> NEGUNTIL I obs3 attrs (wm \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)"
          and vnA: "(v, i) \<notin> NEGUNTIL I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)" by auto
        have "x \<notin> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` NEGUNTIL I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
        proof
          assume "x \<in> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` NEGUNTIL I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
          then obtain w j where weq: "x = (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, j)"
            and wA: "(w, j) \<in> NEGUNTIL I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)" by auto
          have ij: "i = j" using xeq weq by simp
          have pe: "perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v = perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w"
            using xeq weq by simp
          have "v = w" by (rule inj[OF lenA'[OF vA'] lenA[OF wA] pe])
          thus False using vnA wA ij by simp
        qed
        thus "x \<in> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` NEGUNTIL I obs3 attrs (wm \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) - (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` NEGUNTIL I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
          using xeq vA' by auto
      next
        fix x assume "x \<in> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` NEGUNTIL I obs3 attrs (wm \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) - (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` NEGUNTIL I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
        then obtain v i where xeq: "x = (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)"
          and vA': "(v, i) \<in> NEGUNTIL I obs3 attrs (wm \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)"
          and xn: "x \<notin> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` NEGUNTIL I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)" by auto
        have "(v, i) \<notin> NEGUNTIL I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)" using xn xeq by auto
        thus "x \<in> (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` (NEGUNTIL I obs3 attrs (wm \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>) - NEGUNTIL I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>))"
          using vA' xeq by auto
      qed
      have ovd: "oooverdicts \<pi> (NegUntil \<alpha> I \<beta>) = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` NEGUNTIL I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
        by (rule oooverdicts_NegUntil_NEGUNTIL[OF refl fv a1 a2])
      have ovd': "oooverdicts \<pi>' (NegUntil \<alpha> I \<beta>) = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` NEGUNTIL I obs3 attrs (wm \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)"
        by (rule oooverdicts_NegUntil_NEGUNTIL[OF refl3 fv a1 a2])
      show ?thesis unfolding out_alt delta3 imgdiff ovd ovd' ..
    qed
    moreover have "valid_Adv {i. output.Adv i \<in> set out} (wm \<pi> (NegUntil \<alpha> I \<beta>)) (wm \<pi>' (NegUntil \<alpha> I \<beta>))"
      using SOS[THEN conjunct2, THEN conjunct2] out_alt
      unfolding Mx\<alpha> Mx\<beta> obs3eq[symmetric] wmEQ wmEQ3 by simp
    ultimately show ?case by blast
next
  case (wf_Prev M_Prev M_\<beta> f I obs pend \<pi> \<beta> input \<pi>' out M')
  define out_\<beta> where "out_\<beta> = fst (step M_\<beta> input)"
  define M_\<beta>' where "M_\<beta>' = snd (step M_\<beta> input)"
  from wf_Prev(3)[OF wf_Prev(5), of out_\<beta> M_\<beta>']
  have wf\<beta>: "wf_state \<pi>' M_\<beta>' \<beta>"
    and val\<beta>: "valid_outputs (wm \<pi> \<beta>) (card (FV_tra \<beta>)) out_\<beta>"
    and out\<beta>: "{(v, i). Val i v \<in> set out_\<beta>} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
    and adv\<beta>: "valid_Adv {i. Adv i \<in> set out_\<beta>} (wm \<pi> \<beta>) (wm \<pi>' \<beta>)"
    by (auto simp: out_\<beta>_def M_\<beta>'_def)
  have len\<beta>: "valid_outputs (wm \<pi> \<beta>) (length (fv_tra \<beta>)) out_\<beta>"
    using val\<beta> by (simp add: distinct_card)
  obtain vsi P1 where sTS: "steps (special_op Temporal.Past f I obs pend) (ii input) = (vsi, P1)" by fastforce
  obtain vs2 P2 where sV: "steps P1 (map (oi (0::1)) out_\<beta>) = (vs2, P2)" by fastforce
  have stepM: "step M_Prev input = (vsi @ vs2, comp_op (\<lambda>k. M_\<beta>') P2)"
    unfolding wf_Prev(1) step_comp_op_1_gen
    by (simp add: sTS sV[unfolded out_\<beta>_def] M_\<beta>'_def split_beta)
  have out_eq: "out = vsi @ vs2" and M'_eq: "M' = comp_op (\<lambda>k. M_\<beta>') P2"
    using wf_Prev(6) stepM by auto
  from special_step_correct_core[OF wf_Prev(4) wf_Prev(5) len\<beta> out\<beta> adv\<beta> sTS sV]
  obtain obs1 pend2 where P2eq: "P2 = special_op Temporal.Past (wm \<pi>' \<beta>) I obs1 pend2"
    and wfs': "wf_special \<pi>' Temporal.Past \<beta> I (wm \<pi>' \<beta>) obs1 pend2"
    and vo: "valid_outputs (special_W Temporal.Past (wm \<pi> \<beta>)) (length (fv_tra \<beta>)) (vsi @ vs2)"
    and dl: "{(v, i). Val i v \<in> set (vsi @ vs2)} = oooverdicts \<pi>' (special_form Temporal.Past I \<beta>) - oooverdicts \<pi> (special_form Temporal.Past I \<beta>)"
    and av: "valid_Adv {i. Adv i \<in> set (vsi @ vs2)} (special_W Temporal.Past (wm \<pi> \<beta>)) (special_W Temporal.Past (wm \<pi>' \<beta>))"
    by blast
  show ?case
  proof (intro conjI)
    show "wf_state \<pi>' M' (Prev I \<beta>)"
      using M'_eq P2eq wf\<beta> wfs' by (auto intro!: wf_state.wf_Prev)
    show "valid_outputs (wm \<pi> (Prev I \<beta>)) (card (FV_tra (Prev I \<beta>))) out"
    proof -
      have "card (FV_tra (Prev I \<beta>)) = length (fv_tra \<beta>)"
        by (metis fv_tra_Prev distinct_card distinct_fv_tra)
      thus ?thesis using vo by (simp add: out_eq special_W_def del: set_fv_tra)
    qed
    show "{(v, i). Val i v \<in> set out} = oooverdicts \<pi>' (Prev I \<beta>) - oooverdicts \<pi> (Prev I \<beta>)"
      using dl by (simp add: out_eq)
    show "valid_Adv {i. Adv i \<in> set out} (wm \<pi> (Prev I \<beta>)) (wm \<pi>' (Prev I \<beta>))"
      using av by (simp add: out_eq special_W_def)
  qed
next
  case (wf_Next M_Next M_\<beta> f I obs pend \<pi> \<beta> input \<pi>' out M')
  define out_\<beta> where "out_\<beta> = fst (step M_\<beta> input)"
  define M_\<beta>' where "M_\<beta>' = snd (step M_\<beta> input)"
  from wf_Next(3)[OF wf_Next(5), of out_\<beta> M_\<beta>']
  have wf\<beta>: "wf_state \<pi>' M_\<beta>' \<beta>"
    and val\<beta>: "valid_outputs (wm \<pi> \<beta>) (card (FV_tra \<beta>)) out_\<beta>"
    and out\<beta>: "{(v, i). Val i v \<in> set out_\<beta>} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
    and adv\<beta>: "valid_Adv {i. Adv i \<in> set out_\<beta>} (wm \<pi> \<beta>) (wm \<pi>' \<beta>)"
    by (auto simp: out_\<beta>_def M_\<beta>'_def)
  have len\<beta>: "valid_outputs (wm \<pi> \<beta>) (length (fv_tra \<beta>)) out_\<beta>"
    using val\<beta> by (simp add: distinct_card)
  obtain vsi P1 where sTS: "steps (special_op Temporal.Future f I obs pend) (ii input) = (vsi, P1)" by fastforce
  obtain vs2 P2 where sV: "steps P1 (map (oi (0::1)) out_\<beta>) = (vs2, P2)" by fastforce
  have stepM: "step M_Next input = (vsi @ vs2, comp_op (\<lambda>k. M_\<beta>') P2)"
    unfolding wf_Next(1) step_comp_op_1_gen
    by (simp add: sTS sV[unfolded out_\<beta>_def] M_\<beta>'_def split_beta)
  have out_eq: "out = vsi @ vs2" and M'_eq: "M' = comp_op (\<lambda>k. M_\<beta>') P2"
    using wf_Next(6) stepM by auto
  from special_step_correct_core[OF wf_Next(4) wf_Next(5) len\<beta> out\<beta> adv\<beta> sTS sV]
  obtain obs1 pend2 where P2eq: "P2 = special_op Temporal.Future (wm \<pi>' \<beta>) I obs1 pend2"
    and wfs': "wf_special \<pi>' Temporal.Future \<beta> I (wm \<pi>' \<beta>) obs1 pend2"
    and vo: "valid_outputs (special_W Temporal.Future (wm \<pi> \<beta>)) (length (fv_tra \<beta>)) (vsi @ vs2)"
    and dl: "{(v, i). Val i v \<in> set (vsi @ vs2)} = oooverdicts \<pi>' (special_form Temporal.Future I \<beta>) - oooverdicts \<pi> (special_form Temporal.Future I \<beta>)"
    and av: "valid_Adv {i. Adv i \<in> set (vsi @ vs2)} (special_W Temporal.Future (wm \<pi> \<beta>)) (special_W Temporal.Future (wm \<pi>' \<beta>))"
    by blast
  show ?case
  proof (intro conjI)
    show "wf_state \<pi>' M' (Next I \<beta>)"
      using M'_eq P2eq wf\<beta> wfs' by (auto intro!: wf_state.wf_Next)
    show "valid_outputs (wm \<pi> (Next I \<beta>)) (card (FV_tra (Next I \<beta>))) out"
    proof -
      have "card (FV_tra (Next I \<beta>)) = length (fv_tra \<beta>)"
        by (metis fv_tra_Next distinct_card distinct_fv_tra)
      thus ?thesis using vo by (simp add: out_eq special_W_def del: set_fv_tra)
    qed
    show "{(v, i). Val i v \<in> set out} = oooverdicts \<pi>' (Next I \<beta>) - oooverdicts \<pi> (Next I \<beta>)"
      using dl by (simp add: out_eq)
    show "valid_Adv {i. Adv i \<in> set out} (wm \<pi> (Next I \<beta>)) (wm \<pi>' (Next I \<beta>))"
      using av by (simp add: out_eq special_W_def)
  qed
qed

lemma wf_state_build: "wf_tra \<alpha> \<Longrightarrow> wf_state oooempty (build \<alpha>) \<alpha>"
proof (induct \<alpha> rule: wf_tra.induct)
  case (1 r ts)
  then show ?case by (auto intro!: wf_state.wf_Pred)
next
  case (2 \<alpha> x t)
  then show ?case by (auto intro!: wf_state.wf_ExtendEq)
next
  case (3 \<alpha> neg t1 t2)
  then show ?case by (auto intro!: wf_state.wf_FilterEq)
next
  case (4 t1 t2)
  then show ?case by (auto intro!: wf_state.wf_Equality)
next
  case (5 \<alpha> \<beta>)
  then show ?case by (auto intro!: wf_state.wf_Union simp: wf_union_def)
next
  case (6 \<alpha> \<beta>)
  then show ?case by (auto intro!: wf_state.wf_Join simp: wf_join_def)
next
    case (7 \<alpha> \<beta>)
  then have IH\<alpha>: "wf_state oooempty (build \<alpha>) \<alpha>" and IH\<beta>: "wf_state oooempty (build \<beta>) \<beta>"
    and sub: "FV_tra \<beta> \<subseteq> FV_tra \<alpha>"
    by auto
  show ?case
  proof (rule wf_state.wf_AntiJoin[where attrs = "\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>"])
    show "build (AntiJoin \<alpha> \<beta>) = comp_op (\<lambda>k. if k = 1 then build \<alpha> else build \<beta>)
             (antijoin_op (\<lambda>_. 0) (perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)) (\<lambda>_. Map.empty))"
      by simp
    show "wf_state oooempty (build \<alpha>) \<alpha>" by (rule IH\<alpha>)
    show "wf_state oooempty (build \<beta>) \<beta>" by (rule IH\<beta>)
    show "wf_antijoin oooempty \<alpha> \<beta> (\<lambda>_. 0) (perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>))
             (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) (\<lambda>_. Map.empty)"
      using sub by (auto simp: wf_antijoin_def ANTIJOIN_def)
  qed
next
  case (8 \<alpha>)
  then show ?case by (auto intro!: wf_state.wf_Exists simp: wf_exists_def EXISTS_def)
next
  case (9 I \<beta>)
  then show ?case
    using wf_special_init by (auto intro!: wf_state.wf_Next)
next
  case (10 I \<beta>)
  then show ?case
    using wf_special_init by (auto intro!: wf_state.wf_Prev)
next
  case (11 \<alpha> I \<beta>)
  have sub: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" using 11 by simp
  have IH\<alpha>: "wf_state oooempty (build \<alpha>) \<alpha>" and IH\<beta>: "wf_state oooempty (build \<beta>) \<beta>" using 11 by simp_all
  have wfs: "wf_since_gc oooempty \<alpha> \<beta> (\<lambda>_. 0) (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I [InfInterval 0 0] (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty"
    by (rule wf_since_gc_init_state[OF sub])
  show ?case unfolding build.simps
    by (rule wf_state.wf_Since[OF refl IH\<alpha> IH\<beta> wfs])
next
  case (12 \<alpha> I \<beta>)
  have sub: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" using 12 by simp
  have IH\<alpha>: "wf_state oooempty (build \<alpha>) \<alpha>" and IH\<beta>: "wf_state oooempty (build \<beta>) \<beta>" using 12 by simp_all
  have wfs: "wf_until_gc oooempty \<alpha> \<beta> (\<lambda>_. 0) (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I [InfInterval 0 0] (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty"
    by (rule wf_until_gc_init_state[OF sub])
  show ?case unfolding build.simps
    by (rule wf_state.wf_Until[OF refl IH\<alpha> IH\<beta> wfs])
next
  case (13 \<alpha> I \<beta>)
   have w\<alpha>: "wf_tra \<alpha>" and w\<beta>: "wf_tra \<beta>" and sub: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" using 13 by simp_all
  have IH\<alpha>: "wf_state oooempty (build \<alpha>) \<alpha>" and IH\<beta>: "wf_state oooempty (build \<beta>) \<beta>" using 13 by simp_all
  have lenle: "length (fv_tra \<alpha>) \<le> length (fv_tra \<beta>)" using sub by (simp add: card_mono)
  have wfobs0: "wf_obs_seq [InfInterval 0 0]" unfolding wf_obs_seq_def by auto
  have len0: "ooolength oooempty = 0" by transfer simp
  have low0: "ooolower oooempty k = 0" for k
  proof -
    have "ooo\<tau> oooempty ` {x. x \<le> k} = {None}" by (auto simp: image_iff)
    hence e: "Option.these (ooo\<tau> oooempty ` {x. x \<le> k}) = {}" by (auto simp: Option.these_def)
    show ?thesis unfolding ooolower_def e by simp
  qed
  have up0: "oooupper oooempty k = \<infinity>" for k
    by (auto simp: oooupper_def len0 Option.these_def)
  have tsint: "approximate_ts k [InfInterval 0 0] = oooTsInterval oooempty k" for k
    by (simp add: approximate_ts_def oooTsInterval_def low0 up0)
  have wfs: "wf_negsince_gc oooempty \<alpha> \<beta> (\<lambda>_. 0) (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I [InfInterval 0 0] (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty"
    unfolding wf_negsince_gc_def wf_negi_gc_def
    using sub lenle
    by (auto simp: wfobs0 tsint back_index_all_\<alpha>_def back_index_all_\<beta>_def)
  show ?case unfolding build.simps
    by (rule wf_state.wf_NegSince[OF refl IH\<alpha> IH\<beta> wfs])
next
  case (14 \<alpha> I \<beta>)
   have w\<alpha>: "wf_tra \<alpha>" and w\<beta>: "wf_tra \<beta>" and sub: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" using 14 by simp_all
  have IH\<alpha>: "wf_state oooempty (build \<alpha>) \<alpha>" and IH\<beta>: "wf_state oooempty (build \<beta>) \<beta>" using 14 by simp_all
  have lenle: "length (fv_tra \<alpha>) \<le> length (fv_tra \<beta>)" using sub by (simp add: card_mono)
  have wfobs0: "wf_obs_seq [InfInterval 0 0]" unfolding wf_obs_seq_def by auto
  have len0: "ooolength oooempty = 0" by transfer simp
  have low0: "ooolower oooempty k = 0" for k
  proof -
    have "ooo\<tau> oooempty ` {x. x \<le> k} = {None}" by (auto simp: image_iff)
    hence e: "Option.these (ooo\<tau> oooempty ` {x. x \<le> k}) = {}" by (auto simp: Option.these_def)
    show ?thesis unfolding ooolower_def e by simp
  qed
  have up0: "oooupper oooempty k = \<infinity>" for k
    by (auto simp: oooupper_def len0 Option.these_def)
  have tsint: "approximate_ts k [InfInterval 0 0] = oooTsInterval oooempty k" for k
    by (simp add: approximate_ts_def oooTsInterval_def low0 up0)
  have wfs: "wf_neguntil_gc oooempty \<alpha> \<beta> (\<lambda>_. 0) (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I [InfInterval 0 0] (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty"
    unfolding wf_neguntil_gc_def wf_negi_gc_Future_unfold
    using sub lenle
    by (auto simp: wfobs0 tsint back_index_all_\<alpha>_def back_index_all_\<beta>_def)
  show ?case unfolding build.simps
    by (rule wf_state.wf_NegUntil[OF refl IH\<alpha> IH\<beta> wfs])
qed

subsection \<open>From a single step to a run\<close>

text \<open>The frontier a batch of outputs leaves behind: every \<open>Adv\<close> moves it, every \<open>Val\<close> leaves it.\<close>

fun out_wm :: "tp \<Rightarrow> 'a output list \<Rightarrow> tp" where
  "out_wm j [] = j"
| "out_wm j (output.Val _ _ # os) = out_wm j os"
| "out_wm j (output.Adv i # os) = out_wm i os"

lemma valid_outputs_append_iff:
  "valid_outputs j n (xs @ ys) \<longleftrightarrow> valid_outputs j n xs \<and> valid_outputs (out_wm j xs) n ys"
  by (induct j n xs rule: valid_outputs.induct) auto

lemma valid_outputs_Adv_above:
  "valid_outputs j n os \<Longrightarrow> output.Adv i \<in> set os \<Longrightarrow> j < i"
  by (induct j n os rule: valid_outputs.induct) auto

text \<open>The frontier a well-formed batch leaves behind is exactly the watermark it announces.\<close>

lemma out_wm_eq_wm:
  "valid_outputs j n out \<Longrightarrow> valid_Adv {i. output.Adv i \<in> set out} j j' \<Longrightarrow> out_wm j out = j'"
proof (induct j n out rule: valid_outputs.induct)
  case (3 j n i os)
  have ji: "j < i" and vo: "valid_outputs i n os" using 3(2) by auto
  have vA: "valid_Adv (insert i {i'. output.Adv i' \<in> set os}) j j'"
    using 3(3) by (simp add: insert_Collect_compr)
  have ij': "i \<le> j'" using vA by (auto simp: valid_Adv_def)
  have "valid_Adv {i'. output.Adv i' \<in> set os} i j'"
    unfolding valid_Adv_def
  proof (intro conjI)
    show "{j'} - {i} \<subseteq> {i'. output.Adv i' \<in> set os}"
    proof
      fix x assume x: "x \<in> {j'} - {i}"
      hence xj': "x = j'" and xi: "x \<noteq> i" by auto
      have "j' \<noteq> j" using ji ij' by simp
      hence "j' \<in> insert i {i'. output.Adv i' \<in> set os}" using vA by (auto simp: valid_Adv_def)
      thus "x \<in> {i'. output.Adv i' \<in> set os}" using xj' xi by auto
    qed
  next
    show "{i'. output.Adv i' \<in> set os} \<subseteq> {i<..j'}"
    proof
      fix x assume x: "x \<in> {i'. output.Adv i' \<in> set os}"
      hence "i < x" using vo valid_outputs_Adv_above by auto
      moreover have "x \<le> j'" using x vA by (auto simp: valid_Adv_def)
      ultimately show "x \<in> {i<..j'}" by simp
    qed
  qed
  with 3(1) vo have "out_wm i os = j'" by blast
  thus ?case by simp
qed (auto simp: valid_Adv_def)

text \<open>Watermark announcements compose along a chain of steps.\<close>

lemma valid_Adv_le: "valid_Adv A m m' \<Longrightarrow> m \<le> m'"
  unfolding valid_Adv_def by (cases "m' = m") auto

lemma valid_Adv_trans:
  assumes A: "valid_Adv A m m'" and B: "valid_Adv B m' m''"
  shows "valid_Adv (A \<union> B) m m''"
proof -
  have mm': "m \<le> m'" using A by (rule valid_Adv_le)
  have m'm'': "m' \<le> m''" using B by (rule valid_Adv_le)
  from A have A1: "{m'} - {m} \<subseteq> A" and A2: "A \<subseteq> {m<..m'}" by (auto simp: valid_Adv_def)
  from B have B1: "{m''} - {m'} \<subseteq> B" and B2: "B \<subseteq> {m'<..m''}" by (auto simp: valid_Adv_def)
  show ?thesis
    unfolding valid_Adv_def
  proof (intro conjI)
    show "{m''} - {m} \<subseteq> A \<union> B"
    proof
      fix x assume "x \<in> {m''} - {m}"
      hence xm'': "x = m''" and xm: "x \<noteq> m" by auto
      show "x \<in> A \<union> B"
      proof (cases "m'' = m'")
        case True
        with xm xm'' have "m' \<noteq> m" by simp
        hence "m' \<in> A" using A1 by auto
        thus ?thesis using True xm'' by auto
      next
        case False
        hence "m'' \<in> B" using B1 by auto
        thus ?thesis using xm'' by auto
      qed
    qed
  next
    show "A \<union> B \<subseteq> {m<..m''}"
      using A2 B2 mm' m'm'' by auto
  qed
qed

text \<open>Legality of a whole input sequence: each input must be legal at the prefix its
  predecessors have built up. As for a single input, \<open>Some\<close> doubles as the legality
  test and as the resulting prefix.\<close>

fun extend_pinputs where
  "extend_pinputs [] \<pi> = Some \<pi>"
| "extend_pinputs (x # xs) \<pi> =
     (case extend_pinput x \<pi> of None \<Rightarrow> None | Some \<pi>' \<Rightarrow> extend_pinputs xs \<pi>')"

lemma extend_pinputs_oooverdicts:
  "extend_pinputs xs \<pi> = Some \<pi>' \<Longrightarrow> oooverdicts \<pi> \<alpha> \<subseteq> oooverdicts \<pi>' \<alpha>"
proof (induct xs arbitrary: \<pi>)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  from Cons(2) obtain \<pi>1 where x: "extend_pinput x \<pi> = Some \<pi>1"
    and rest: "extend_pinputs xs \<pi>1 = Some \<pi>'"
    by (auto split: option.splits)
  have "oooverdicts \<pi> \<alpha> \<subseteq> oooverdicts \<pi>1 \<alpha>" using x by (rule extend_pinput_oooverdicts)
  also have "\<dots> \<subseteq> oooverdicts \<pi>' \<alpha>" using rest by (rule Cons(1))
  finally show ?case .
qed

text \<open>\<open>step_correct\<close> lifted from a single input to a whole run. The four conclusions
  compose respectively by the induction hypothesis, by threading the batch frontier
  through the append (\<open>valid_outputs_append_iff\<close> and \<open>out_wm_eq_wm\<close>), by telescoping
  the verdict sets along prefix monotonicity, and by \<open>valid_Adv_trans\<close>.\<close>

lemma steps_correct:
  "wf_state \<pi> M \<phi> \<Longrightarrow> extend_pinputs xs \<pi> = Some \<pi>' \<Longrightarrow> steps M xs = (out, M') \<Longrightarrow>
   wf_state \<pi>' M' \<phi> \<and>
   valid_outputs (wm \<pi> \<phi>) (card (FV_tra \<phi>)) out \<and>
   {(v, i). output.Val i v \<in> set out} = oooverdicts \<pi>' \<phi> - oooverdicts \<pi> \<phi> \<and>
   valid_Adv {i. output.Adv i \<in> set out} (wm \<pi> \<phi>) (wm \<pi>' \<phi>)"
proof (induct xs arbitrary: \<pi> M out M')
  case Nil
  thus ?case by (auto simp: valid_Adv_def)
next
  case (Cons x xs)
  from Cons(3) obtain \<pi>1 where x: "extend_pinput x \<pi> = Some \<pi>1"
    and rest: "extend_pinputs xs \<pi>1 = Some \<pi>'"
    by (auto split: option.splits)
  obtain o1 M1 where s1: "step M x = (o1, M1)" by (cases "step M x") auto
  obtain o2 M2 where s2: "steps M1 xs = (o2, M2)" by (cases "steps M1 xs") auto
  have out: "out = o1 @ o2" and M'eq: "M' = M2"
    using Cons(4) by (auto simp: steps_Cons s1 s2)
  from step_correct[OF Cons(2) x s1] have
    wf1: "wf_state \<pi>1 M1 \<phi>" and
    vo1: "valid_outputs (wm \<pi> \<phi>) (card (FV_tra \<phi>)) o1" and
    vd1: "{(v, i). output.Val i v \<in> set o1} = oooverdicts \<pi>1 \<phi> - oooverdicts \<pi> \<phi>" and
    vA1: "valid_Adv {i. output.Adv i \<in> set o1} (wm \<pi> \<phi>) (wm \<pi>1 \<phi>)" by auto
  from Cons(1)[OF wf1 rest s2] have
    wf2: "wf_state \<pi>' M2 \<phi>" and
    vo2: "valid_outputs (wm \<pi>1 \<phi>) (card (FV_tra \<phi>)) o2" and
    vd2: "{(v, i). output.Val i v \<in> set o2} = oooverdicts \<pi>' \<phi> - oooverdicts \<pi>1 \<phi>" and
    vA2: "valid_Adv {i. output.Adv i \<in> set o2} (wm \<pi>1 \<phi>) (wm \<pi>' \<phi>)" by auto
  have owm: "out_wm (wm \<pi> \<phi>) o1 = wm \<pi>1 \<phi>" using vo1 vA1 by (rule out_wm_eq_wm)
  have sub1: "oooverdicts \<pi> \<phi> \<subseteq> oooverdicts \<pi>1 \<phi>" using x by (rule extend_pinput_oooverdicts)
  have sub2: "oooverdicts \<pi>1 \<phi> \<subseteq> oooverdicts \<pi>' \<phi>" using rest by (rule extend_pinputs_oooverdicts)
  have setAdv: "{i. output.Adv i \<in> set (o1 @ o2)} =
      {i. output.Adv i \<in> set o1} \<union> {i. output.Adv i \<in> set o2}" by auto
  show ?case
    unfolding out M'eq
  proof (intro conjI)
    show "wf_state \<pi>' M2 \<phi>" by (rule wf2)
  next
    show "valid_outputs (wm \<pi> \<phi>) (card (FV_tra \<phi>)) (o1 @ o2)"
      using vo1 vo2 owm by (simp add: valid_outputs_append_iff)
  next
    show "{(v, i). output.Val i v \<in> set (o1 @ o2)} = oooverdicts \<pi>' \<phi> - oooverdicts \<pi> \<phi>"
      using vd1 vd2 sub1 sub2 by auto
  next
    show "valid_Adv {i. output.Adv i \<in> set (o1 @ o2)} (wm \<pi> \<phi>) (wm \<pi>' \<phi>)"
      unfolding setAdv using vA1 vA2 by (rule valid_Adv_trans)
  qed
qed

text \<open>End-to-end correctness. The network compiled from a well-formed formula, driven by
  any legal input sequence, emits exactly the verdicts the reference semantics determines
  at the resulting prefix --- the equation is soundness read left-to-right and completeness
  read right-to-left --- with well-formed outputs and honest watermark announcements.
  It is \<open>steps_correct\<close> at the empty prefix, where the base case evaporates because
  \<open>wm oooempty \<phi> = 0\<close> and \<open>oooverdicts oooempty \<phi> = {}\<close>.\<close>

theorem monitor_correct:
  assumes wf:  "wf_tra \<phi>"
      and leg: "extend_pinputs xs oooempty = Some \<pi>"
      and run: "steps (build \<phi>) xs = (out, M)"
  shows "{(v, i). output.Val i v \<in> set out} = oooverdicts \<pi> \<phi> \<and>
         valid_outputs 0 (card (FV_tra \<phi>)) out \<and>
         valid_Adv {i. output.Adv i \<in> set out} 0 (wm \<pi> \<phi>) \<and>
         wf_state \<pi> M \<phi>"
  using steps_correct[OF wf_state_build[OF wf] leg run] by simp

text \<open>Prefix monotonicity: feeding more input only ever extends the output, never revises it.
  This is what makes the run on an unbounded stream a well-defined limit of its finite
  approximations, so that \<open>monitor_correct\<close>, quantified over all finite inputs, is already
  the streaming statement: at every point of the stream the output so far is exactly the
  set of verdicts determined so far.\<close>

lemma steps_mono:
  "steps M xs = (out, M') \<Longrightarrow> steps M (xs @ ys) = (out'', M'') \<Longrightarrow> \<exists>w. out'' = out @ w"
  by (auto simp: steps_append Let_def split: prod.splits)

corollary monitor_never_retracts:
  assumes "steps (build \<phi>) xs = (out, M)"
      and "steps (build \<phi>) (xs @ ys) = (out', M')"
  shows "\<exists>w. out' = out @ w"
  using assms by (rule steps_mono)

subsection \<open>Soundness against the actual trace\<close>

text \<open>Everything above is stated relative to \<open>ooomon\<close>, the out-of-order reference semantics
  on a finite prefix. This section connects \<open>ooomon\<close> to \<open>ooosat\<close>, i.e. to genuine MFODL
  satisfaction on the complete trace \<open>\<sigma>\<close> that the prefix is an observation of.

  The two timestamp bounds below are the workhorses for the temporal cases: \<open>ooomon\<close>
  quantifies over every timestamp assignment consistent with the prefix, and \<open>oooembed\<close>
  guarantees the real timestamp \<open>\<tau> \<sigma> i\<close> is one of them.\<close>

lemma oooembed_ooolower_le:
  assumes emb: "oooembed \<pi> \<sigma>"
  shows "ooolower \<pi> i \<le> \<tau> \<sigma> i"
proof -
  have fin: "finite (Option.these (ooo\<tau> \<pi> ` {x. x \<le> i}))"
    by (simp add: Option.these_def)
  have bound: "t \<le> \<tau> \<sigma> i" if "t \<in> Option.these (ooo\<tau> \<pi> ` {x. x \<le> i})" for t
  proof -
    from that obtain k where k: "k \<le> i" and kt: "ooo\<tau> \<pi> k = Some t"
      by (auto simp: Option.these_def)
    have tk: "\<tau> \<sigma> k = t" using kt emb by (rule ooo\<tau>_oooembed)
    have "\<tau> \<sigma> k \<le> \<tau> \<sigma> i" using k by simp
    thus ?thesis using tk by simp
  qed
  show ?thesis
    unfolding ooolower_def using fin bound by (subst Max_le_iff) auto
qed

lemma oooembed_le_oooupper:
  assumes emb: "oooembed \<pi> \<sigma>"
  shows "enat (\<tau> \<sigma> i) \<le> oooupper \<pi> i"
proof -
  have "{x. i \<le> x \<and> x < ooolength \<pi>} = {i ..< ooolength \<pi>}" by auto
  hence fin: "finite (enat ` (Option.these (ooo\<tau> \<pi> ` {x. x \<ge> i \<and> x < ooolength \<pi>})))"
    by (simp add: Option.these_def)
  have bound: "enat (\<tau> \<sigma> i) \<le> t"
    if "t \<in> enat ` (Option.these (ooo\<tau> \<pi> ` {x. x \<ge> i \<and> x < ooolength \<pi>}))" for t
  proof -
    from that obtain k s where k: "i \<le> k" and ks: "ooo\<tau> \<pi> k = Some s" and ts: "t = enat s"
      by (auto simp: Option.these_def)
    have sk: "\<tau> \<sigma> k = s" using ks emb by (rule ooo\<tau>_oooembed)
    have "\<tau> \<sigma> i \<le> \<tau> \<sigma> k" using k by simp
    thus ?thesis using sk ts by simp
  qed
  show ?thesis
    unfolding oooupper_def using fin bound by (subst Min_ge_iff) auto
qed

text \<open>\<open>ooomon\<close> and \<open>ooosat\<close> do not share an environment type: \<open>ooomon\<close> carries a partial map
  \<open>nat \<rightharpoonup> event_data\<close> (with its own \<open>eval_trm m (Var x) = the (m x)\<close> and a \<open>case_nat\<close> shift under
  \<open>Exists\<close>), whereas \<open>Formula.sat\<close> carries a de Bruijn list \<open>Formula.env = event_data list\<close>
  (with \<open>Formula.eval_trm v (Var x) = v ! x\<close> and a \<open>Cons\<close> shift). \<open>env_agree\<close> is the bridge;
  crucially it is preserved by the two shifts.\<close>

definition env_agree :: "nat set \<Rightarrow> (nat \<rightharpoonup> event_data) \<Rightarrow> event_data list \<Rightarrow> bool" where
  "env_agree X m v \<longleftrightarrow> (\<forall>x \<in> X. v ! x = the (m x))"

lemma env_agree_mono: "env_agree Y m v \<Longrightarrow> X \<subseteq> Y \<Longrightarrow> env_agree X m v"
  unfolding env_agree_def by auto

lemma eval_trm_env_agree:
  "env_agree (Formula.fv_trm t) m v \<Longrightarrow> eval_trm m t = Formula.eval_trm v t"
  unfolding env_agree_def by (induct t) auto

lemma env_agree_Exists:
  "env_agree (FV_tra (Exists \<alpha>)) m v \<Longrightarrow> env_agree (FV_tra \<alpha>) (case_nat (Some z) m) (z # v)"
  unfolding env_agree_def by (auto simp: fvi_Suc split: nat.splits)

text \<open>Soundness of \<open>ooomon\<close> against the actual trace, for the negation-free fragment.
  No completeness leg is needed here: only the negative constructors (\<open>AntiJoin\<close>, \<open>NegSince\<close>,
  \<open>NegUntil\<close>) would force a mutual induction. The temporal cases discharge by instantiating
  \<open>ooomon\<close>'s \<open>\<forall>\<tau> \<tau>'\<close> at the real timestamps, which is exactly what the two bounds above license.\<close>

lemma ooomon_sound_pos:
  "pos_formula \<alpha> \<Longrightarrow> ooomon \<pi> m i \<alpha> \<Longrightarrow> oooembed \<pi> \<sigma> \<Longrightarrow> env_agree (FV_tra \<alpha>) m v \<Longrightarrow> ooosat \<sigma> v i \<alpha>"
proof (induct \<alpha> arbitrary: m v i rule: pos_formula.induct)
  case (1 r ts)
  have eq: "map (eval_trm m) ts = map (Formula.eval_trm v) ts"
    using 1(3) by (intro map_cong[OF refl] eval_trm_env_agree) (force simp: env_agree_def)
  have "(r, map (eval_trm m) ts) \<in> \<Gamma> \<sigma> i" using 1(1,2) by (auto dest: ooo\<Gamma>_oooembed)
  thus ?case unfolding ooosat_def by (simp add: eq)
next
  case (2 a x t)
  have mon: "ooomon \<pi> m i a" and mx: "the (m x) = eval_trm m t" using 2(3) by auto
  have ag: "env_agree (FV_tra a) m v" using 2(5) by (auto simp: env_agree_def)
  have eq: "eval_trm m t = Formula.eval_trm v t"
    using 2(5) by (intro eval_trm_env_agree) (auto simp: env_agree_def)
  have vx: "v ! x = the (m x)" using 2(5) by (auto simp: env_agree_def)
  show ?case using 2(2)[OF mon 2(4) ag] mx eq vx by (auto simp: ooosat_def)
next
  case (3 a neg t1 t2)
  have mon: "ooomon \<pi> m i a" using 3(3) by (auto split: if_splits)
  have ag: "env_agree (FV_tra a) m v" using 3(5) by (auto simp: env_agree_def)
  have e1: "eval_trm m t1 = Formula.eval_trm v t1"
    using 3(5) by (intro eval_trm_env_agree) (auto simp: env_agree_def)
  have e2: "eval_trm m t2 = Formula.eval_trm v t2"
    using 3(5) by (intro eval_trm_env_agree) (auto simp: env_agree_def)
  show ?case using 3(2)[OF mon 3(4) ag] 3(3) e1 e2
    by (auto simp: ooosat_def split: if_splits)
next
  case (4 \<alpha> \<beta>)
  then show ?case unfolding ooosat_def by (auto simp: env_agree_def)
next
  case (5 \<alpha> \<beta>)
  then show ?case unfolding ooosat_def by (auto simp: env_agree_def)
next
  case (6 a)
  from 6(3) obtain z where z: "ooomon \<pi> (case_nat (Some z) m) i a" by auto
  have ag: "env_agree (FV_tra a) (case_nat (Some z) m) (z # v)"
    using 6(5) by (rule env_agree_Exists)
  have "ooosat \<sigma> (z # v) i a" using 6(2)[OF z 6(4) ag] .
  thus ?case by (auto simp: ooosat_def)
next
  case (7 a b Iv)
  from 7(5) obtain j where ji: "j \<le> i"
    and ts: "\<forall>t t'. ooolower \<pi> i \<le> t \<longrightarrow> enat t \<le> oooupper \<pi> i \<longrightarrow>
                    ooolower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> oooupper \<pi> j \<longrightarrow> mem (t - t') Iv"
    and mb: "ooomon \<pi> m j b"
    and ma: "\<forall>k \<in> {j<..i}. ooomon \<pi> m k a"
    by auto
  have mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv"
    using ts oooembed_ooolower_le[OF 7(6)] oooembed_le_oooupper[OF 7(6)] by blast
  have aga: "env_agree (FV_tra a) m v" using 7(7) by (auto simp: env_agree_def)
  have agb: "env_agree (FV_tra b) m v" using 7(7) by (auto simp: env_agree_def)
  have sb: "ooosat \<sigma> v j b" using 7(4)[OF mb 7(6) agb] .
  have sa: "\<And>k. k \<in> {j<..i} \<Longrightarrow> ooosat \<sigma> v k a" using ma 7(2)[OF _ 7(6) aga] by auto
  show ?case using ji mem sb sa by (auto simp: ooosat_def)
next
  case (8 a b Iv)
  from 8(5) obtain j where ij: "i \<le> j"
    and ts: "\<forall>t t'. ooolower \<pi> i \<le> t \<longrightarrow> enat t \<le> oooupper \<pi> i \<longrightarrow>
                    ooolower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> oooupper \<pi> j \<longrightarrow> mem (t' - t) Iv"
    and mb: "ooomon \<pi> m j b"
    and ma: "\<forall>k \<in> {i..<j}. ooomon \<pi> m k a"
    by auto
  have mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) Iv"
    using ts oooembed_ooolower_le[OF 8(6)] oooembed_le_oooupper[OF 8(6)] by blast
  have aga: "env_agree (FV_tra a) m v" using 8(7) by (auto simp: env_agree_def)
  have agb: "env_agree (FV_tra b) m v" using 8(7) by (auto simp: env_agree_def)
  have sb: "ooosat \<sigma> v j b" using 8(4)[OF mb 8(6) agb] .
  have sa: "\<And>k. k \<in> {i..<j} \<Longrightarrow> ooosat \<sigma> v k a" using ma 8(2)[OF _ 8(6) aga] by auto
  show ?case using ij mem sb sa by (auto simp: ooosat_def)
next
  case (9 I a)
  then show ?case
    unfolding ooosat_def
    by (auto simp: env_agree_def oooembed_ooolower_le oooembed_le_oooupper)
next
  case (10 \<alpha> I)
  then show ?case
    unfolding ooosat_def
    by (auto simp: env_agree_def oooembed_ooolower_le oooembed_le_oooupper split: nat.splits)
qed

subsection \<open>The watermark never runs ahead of the predicate watermark\<close>

text \<open>Needed to extend the truth bridge to the negative fragment: the completeness leg has to
  collapse \<open>ooomon\<close>'s \<open>\<forall>\<tau> \<tau>'\<close> to the real timestamps, which requires the time-point to lie below
  \<open>wm_pred \<pi>\<close> (there \<open>ooo\<tau>\<close> is known and \<open>ooolower\<close>/\<open>oooupper\<close> pin it exactly). Every case of
  \<open>wm\<close> is trivially bounded by \<open>wm_pred \<pi>\<close> except \<open>Until\<close>/\<open>NegUntil\<close>, whose watermark is an \<open>Inf\<close>.
  The \<open>Inf\<close> is bounded because \<open>wm_pred \<pi>\<close> is itself a member of the set: every time-point below
  \<open>wm_pred \<pi>\<close> has a known timestamp, which by sortedness of the trace is at most
  \<open>ooolower \<pi> (wm_pred \<pi>) \<le> oooupper \<pi> (wm_pred \<pi>)\<close>.\<close>

lemma wm_until_Inf_mem:
  "wm_pred \<pi> \<in> {i. \<forall>k. k < wm_pred \<pi> \<and> k < mn \<longrightarrow> oooupper \<pi> i + right I \<ge> the (ooo\<tau> \<pi> k)}"
proof -
  have "enat (the (ooo\<tau> \<pi> k)) \<le> oooupper \<pi> (wm_pred \<pi>) + right I" if k: "k < wm_pred \<pi>" for k
  proof -
    have "enat (the (ooo\<tau> \<pi> k)) \<le> enat (ooolower \<pi> (wm_pred \<pi>))"
      using wm_pred_ooolower[OF k] by simp
    also have "\<dots> \<le> oooupper \<pi> (wm_pred \<pi>)" by (rule ooolower_le_oooupper)
    also have "\<dots> \<le> oooupper \<pi> (wm_pred \<pi>) + right I" by simp
    finally show ?thesis .
  qed
  thus ?thesis by auto
qed

lemma wm_le_wm_pred: "wm \<pi> \<alpha> \<le> wm_pred \<pi>"
proof (induct \<alpha>)
  case (Until a Iv b)
  show ?case unfolding wm.simps
    by (rule cInf_lower[OF wm_until_Inf_mem]) simp
next
  case (NegUntil a Iv b)
  show ?case unfolding wm.simps
    by (rule cInf_lower[OF wm_until_Inf_mem]) simp
qed auto

text \<open>Below \<open>wm_pred \<pi>\<close> the timestamp is known, so \<open>ooolower\<close>/\<open>oooupper\<close> pin it exactly and
  \<open>ooomon\<close>'s \<open>\<forall>\<tau> \<tau>'\<close> collapses to the single real assignment. This is the dual of
  \<open>oooembed_ooolower_le\<close>/\<open>oooembed_le_oooupper\<close> and drives the completeness leg.\<close>

lemma oooembed_ooolower_eq:
  assumes i: "i < wm_pred \<pi>" and emb: "oooembed \<pi> \<sigma>"
  shows "ooolower \<pi> i = \<tau> \<sigma> i"
proof -
  obtain t where t: "ooo\<tau> \<pi> i = Some t" using i nonzero_wm_pred_ooo\<tau> by blast
  have "ooolower \<pi> i = t" using t by (rule ooo\<tau>_Some_eq_ooolower)
  moreover have "\<tau> \<sigma> i = t" using t emb by (rule ooo\<tau>_oooembed)
  ultimately show ?thesis by simp
qed

lemma oooembed_oooupper_eq:
  assumes i: "i < wm_pred \<pi>" and emb: "oooembed \<pi> \<sigma>"
  shows "oooupper \<pi> i = enat (\<tau> \<sigma> i)"
proof -
  obtain t where t: "ooo\<tau> \<pi> i = Some t" using i nonzero_wm_pred_ooo\<tau> by blast
  have "oooupper \<pi> i = enat t" using t by (rule ooo\<tau>_Some_eq_oooupper)
  moreover have "\<tau> \<sigma> i = t" using t emb by (rule ooo\<tau>_oooembed)
  ultimately show ?thesis by simp
qed

lemma ts_cond_collapse:
  assumes i: "i < wm_pred \<pi>" and j: "j < wm_pred \<pi>" and emb: "oooembed \<pi> \<sigma>"
      and mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I"
  shows "\<forall>t t'. ooolower \<pi> i \<le> t \<longrightarrow> enat t \<le> oooupper \<pi> i \<longrightarrow>
                ooolower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> oooupper \<pi> j \<longrightarrow> mem (t - t') I"
proof (intro allI impI)
  fix t t'
  assume "ooolower \<pi> i \<le> t" and "enat t \<le> oooupper \<pi> i"
     and "ooolower \<pi> j \<le> t'" and "enat t' \<le> oooupper \<pi> j"
  hence "\<tau> \<sigma> i \<le> t" and "enat t \<le> enat (\<tau> \<sigma> i)" and "\<tau> \<sigma> j \<le> t'" and "enat t' \<le> enat (\<tau> \<sigma> j)"
    using oooembed_ooolower_eq[OF i emb] oooembed_oooupper_eq[OF i emb]
          oooembed_ooolower_eq[OF j emb] oooembed_oooupper_eq[OF j emb] by simp_all
  hence "t = \<tau> \<sigma> i" and "t' = \<tau> \<sigma> j" by simp_all
  thus "mem (t - t') I" using mem by simp
qed

lemma ts_cond_collapse_fut:
  assumes i: "i < wm_pred \<pi>" and j: "j < wm_pred \<pi>" and emb: "oooembed \<pi> \<sigma>"
      and mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I"
  shows "\<forall>t t'. ooolower \<pi> i \<le> t \<longrightarrow> enat t \<le> oooupper \<pi> i \<longrightarrow>
                ooolower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> oooupper \<pi> j \<longrightarrow> mem (t' - t) I"
proof (intro allI impI)
  fix t t'
  assume "ooolower \<pi> i \<le> t" and "enat t \<le> oooupper \<pi> i"
     and "ooolower \<pi> j \<le> t'" and "enat t' \<le> oooupper \<pi> j"
  hence "\<tau> \<sigma> i \<le> t" and "enat t \<le> enat (\<tau> \<sigma> i)" and "\<tau> \<sigma> j \<le> t'" and "enat t' \<le> enat (\<tau> \<sigma> j)"
    using oooembed_ooolower_eq[OF i emb] oooembed_oooupper_eq[OF i emb]
          oooembed_ooolower_eq[OF j emb] oooembed_oooupper_eq[OF j emb] by simp_all
  hence "t = \<tau> \<sigma> i" and "t' = \<tau> \<sigma> j" by simp_all
  thus "mem (t' - t) I" using mem by simp
qed

text \<open>The bound that makes the \<open>Until\<close> completeness leg go through. \<open>i < Inf S\<close> forces \<open>i \<notin> S\<close>,
  which hands us a settled time-point \<open>k\<close> whose timestamp overshoots \<open>i\<close>'s whole window. Any \<open>j\<close>
  witnessing the \<open>Until\<close> at \<open>i\<close> has \<open>\<tau> \<sigma> j \<le> \<tau> \<sigma> i + right I < \<tau> \<sigma> k\<close>, so monotonicity of \<open>\<tau>\<close>
  puts \<open>j\<close> strictly below \<open>k\<close>, hence below both subformula watermarks.\<close>

lemma until_Inf_bound:
  fixes mn :: nat
  assumes i: "i < Inf {p. \<forall>k. k < wm_pred \<pi> \<and> k < mn \<longrightarrow> oooupper \<pi> p + right Iv \<ge> the (ooo\<tau> \<pi> k)}"
      and emb: "oooembed \<pi> \<sigma>" and ij: "i \<le> j" and mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) Iv"
  shows "j < mn"
proof -
  let ?S = "{p. \<forall>k. k < wm_pred \<pi> \<and> k < mn \<longrightarrow> enat (the (ooo\<tau> \<pi> k)) \<le> oooupper \<pi> p + right Iv}"
  have "i \<notin> ?S" using i cInf_lower[of i ?S] by auto
  then obtain k where k1: "k < wm_pred \<pi>" and k2: "k < mn"
    and k3: "\<not> (enat (the (ooo\<tau> \<pi> k)) \<le> oooupper \<pi> i + right Iv)" by auto
  have tij: "\<tau> \<sigma> i \<le> \<tau> \<sigma> j" using ij by simp
  have d: "enat (\<tau> \<sigma> j - \<tau> \<sigma> i) \<le> right Iv" using mem by simp
  have "enat (\<tau> \<sigma> j) = enat (\<tau> \<sigma> i) + enat (\<tau> \<sigma> j - \<tau> \<sigma> i)" using tij by simp
  also have "\<dots> \<le> enat (\<tau> \<sigma> i) + right Iv" using d by (rule add_left_mono)
  also have "\<dots> \<le> oooupper \<pi> i + right Iv"
    using oooembed_le_oooupper[OF emb] by (rule add_right_mono)
  finally have jle: "enat (\<tau> \<sigma> j) \<le> oooupper \<pi> i + right Iv" .
  obtain t where t: "ooo\<tau> \<pi> k = Some t" using k1 nonzero_wm_pred_ooo\<tau> by blast
  have tk: "\<tau> \<sigma> k = t" using t emb by (rule ooo\<tau>_oooembed)
  have "oooupper \<pi> i + right Iv < enat (the (ooo\<tau> \<pi> k))" using k3 by (simp add: not_le)
  with jle have "enat (\<tau> \<sigma> j) < enat (the (ooo\<tau> \<pi> k))" by (rule order.strict_trans1)
  hence jk: "\<tau> \<sigma> j < \<tau> \<sigma> k" using t tk by simp
  have "\<not> (k \<le> j)"
  proof
    assume "k \<le> j"
    hence "\<tau> \<sigma> k \<le> \<tau> \<sigma> j" by simp
    with jk show False by simp
  qed
  thus ?thesis using k2 by simp
qed

subsection \<open>The full truth bridge\<close>

text \<open>Soundness and completeness must be proved together: the negative constructors
  (\<open>AntiJoin\<close>, \<open>NegSince\<close>, \<open>NegUntil\<close>) assert the ABSENCE of a subformula verdict, so their
  soundness leg consumes the completeness leg of the subformula, and vice versa. Completeness
  is only claimed below \<open>wm \<pi> \<alpha>\<close> — above the watermark \<open>ooomon\<close> is deliberately silent.\<close>

lemma ooomon_sound_complete:
  assumes emb: "oooembed \<pi> \<sigma>"
  shows "(\<forall>m v i. env_agree (FV_tra \<alpha>) m v \<longrightarrow> ooomon \<pi> m i \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha>) \<and>
         (\<forall>m v i. env_agree (FV_tra \<alpha>) m v \<longrightarrow> i < wm \<pi> \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha> \<longrightarrow> ooomon \<pi> m i \<alpha>)"
proof (induct \<alpha>)
  case (Pred r ts)
  have eq: "map (eval_trm m) ts = map (Formula.eval_trm v) ts"
    if "env_agree (FV_tra (Pred r ts)) m v" for m v
    using that by (intro map_cong[OF refl] eval_trm_env_agree) (force simp: env_agree_def)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Pred r ts)) m v" and mon: "ooomon \<pi> m i (Pred r ts)"
    have "(r, map (eval_trm m) ts) \<in> \<Gamma> \<sigma> i" using mon emb by (auto dest: ooo\<Gamma>_oooembed)
    thus "ooosat \<sigma> v i (Pred r ts)" unfolding ooosat_def by (simp add: eq[OF ag])
  next
    fix m v i assume ag: "env_agree (FV_tra (Pred r ts)) m v" and i: "i < wm \<pi> (Pred r ts)"
      and sat: "ooosat \<sigma> v i (Pred r ts)"
    have "(r, map (eval_trm m) ts) \<in> \<Gamma> \<sigma> i"
      using sat unfolding ooosat_def by (simp add: eq[OF ag])
    thus "ooomon \<pi> m i (Pred r ts)" using i emb by (auto intro: wm_pred_oooembed_ooo\<Gamma>)
  qed
next
  case (ExtendEq a x t)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (ExtendEq a x t)) m v"
      and mon: "ooomon \<pi> m i (ExtendEq a x t)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have et: "eval_trm m t = Formula.eval_trm v t"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have vx: "v ! x = the (m x)" using ag by (auto simp: env_agree_def)
    show "ooosat \<sigma> v i (ExtendEq a x t)"
      using ExtendEq mon aga et vx by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (ExtendEq a x t)) m v"
      and i: "i < wm \<pi> (ExtendEq a x t)" and sat: "ooosat \<sigma> v i (ExtendEq a x t)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have et: "eval_trm m t = Formula.eval_trm v t"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have vx: "v ! x = the (m x)" using ag by (auto simp: env_agree_def)
    show "ooomon \<pi> m i (ExtendEq a x t)"
      using ExtendEq sat i aga et vx by (auto simp: ooosat_def)
  qed
next
  case (FilterEq a neg t1 t2)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (FilterEq a neg t1 t2)) m v"
      and mon: "ooomon \<pi> m i (FilterEq a neg t1 t2)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have e1: "eval_trm m t1 = Formula.eval_trm v t1"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have e2: "eval_trm m t2 = Formula.eval_trm v t2"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    show "ooosat \<sigma> v i (FilterEq a neg t1 t2)"
      using FilterEq mon aga e1 e2 by (auto simp: ooosat_def split: if_splits)
  next
    fix m v i assume ag: "env_agree (FV_tra (FilterEq a neg t1 t2)) m v"
      and i: "i < wm \<pi> (FilterEq a neg t1 t2)" and sat: "ooosat \<sigma> v i (FilterEq a neg t1 t2)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have e1: "eval_trm m t1 = Formula.eval_trm v t1"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have e2: "eval_trm m t2 = Formula.eval_trm v t2"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    show "ooomon \<pi> m i (FilterEq a neg t1 t2)"
      using FilterEq sat i aga e1 e2 by (auto simp: ooosat_def split: if_splits)
  qed
next
  case (Equality t1 t2)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Equality t1 t2)) m v"
      and mon: "ooomon \<pi> m i (Equality t1 t2)"
    have e1: "eval_trm m t1 = Formula.eval_trm v t1"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have e2: "eval_trm m t2 = Formula.eval_trm v t2"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    show "ooosat \<sigma> v i (Equality t1 t2)" using mon e1 e2 by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Equality t1 t2)) m v"
      and i: "i < wm \<pi> (Equality t1 t2)" and sat: "ooosat \<sigma> v i (Equality t1 t2)"
    have e1: "eval_trm m t1 = Formula.eval_trm v t1"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have e2: "eval_trm m t2 = Formula.eval_trm v t2"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have "ooo\<tau> \<pi> i \<noteq> None" using i nonzero_wm_pred_ooo\<tau> by simp
    thus "ooomon \<pi> m i (Equality t1 t2)" using sat e1 e2 by (auto simp: ooosat_def)
  qed
next
  case (Union a b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (tra.Union a b)) m v"
      and mon: "ooomon \<pi> m i (tra.Union a b)"
    have "env_agree (FV_tra a) m v" and "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    thus "ooosat \<sigma> v i (tra.Union a b)" using Union mon by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (tra.Union a b)) m v"
      and i: "i < wm \<pi> (tra.Union a b)" and sat: "ooosat \<sigma> v i (tra.Union a b)"
    have "env_agree (FV_tra a) m v" and "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    thus "ooomon \<pi> m i (tra.Union a b)" using Union sat i by (auto simp: ooosat_def)
  qed
next
  case (Join a b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Join a b)) m v" and mon: "ooomon \<pi> m i (Join a b)"
    have "env_agree (FV_tra a) m v" and "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    thus "ooosat \<sigma> v i (Join a b)" using Join mon by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Join a b)) m v"
      and i: "i < wm \<pi> (Join a b)" and sat: "ooosat \<sigma> v i (Join a b)"
    have "env_agree (FV_tra a) m v" and "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    thus "ooomon \<pi> m i (Join a b)" using Join sat i by (auto simp: ooosat_def)
  qed
next
  case (AntiJoin a b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (AntiJoin a b)) m v"
      and mon: "ooomon \<pi> m i (AntiJoin a b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    have "ooosat \<sigma> v i a" using AntiJoin mon aga by (auto simp: ooosat_def)
    moreover have "\<not> ooosat \<sigma> v i b" using AntiJoin mon agb by auto
    ultimately show "ooosat \<sigma> v i (AntiJoin a b)" by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (AntiJoin a b)) m v"
      and i: "i < wm \<pi> (AntiJoin a b)" and sat: "ooosat \<sigma> v i (AntiJoin a b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    have "ooomon \<pi> m i a" using AntiJoin sat i aga by (auto simp: ooosat_def)
    moreover have "\<not> ooomon \<pi> m i b" using AntiJoin sat agb by (auto simp: ooosat_def)
    ultimately show "ooomon \<pi> m i (AntiJoin a b)" using i by auto
  qed
next
  case (Exists a)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Exists a)) m v" and mon: "ooomon \<pi> m i (Exists a)"
    from mon obtain z where z: "ooomon \<pi> (case_nat (Some z) m) i a" by auto
    have "env_agree (FV_tra a) (case_nat (Some z) m) (z # v)" using ag by (rule env_agree_Exists)
    with Exists z have "ooosat \<sigma> (z # v) i a" by auto
    thus "ooosat \<sigma> v i (Exists a)" by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Exists a)) m v"
      and i: "i < wm \<pi> (Exists a)" and sat: "ooosat \<sigma> v i (Exists a)"
    from sat obtain z where z: "ooosat \<sigma> (z # v) i a" by (auto simp: ooosat_def)
    have "env_agree (FV_tra a) (case_nat (Some z) m) (z # v)" using ag by (rule env_agree_Exists)
    with Exists z i have "ooomon \<pi> (case_nat (Some z) m) i a" by auto
    thus "ooomon \<pi> m i (Exists a)" by auto
  qed
next
  case (Next Iv a)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Next Iv a)) m v" and mon: "ooomon \<pi> m i (Next Iv a)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have "mem (\<tau> \<sigma> (Suc i) - \<tau> \<sigma> i) Iv"
      using mon oooembed_ooolower_le[OF emb] oooembed_le_oooupper[OF emb] by auto
    moreover have "ooosat \<sigma> v (Suc i) a" using Next mon aga by auto
    ultimately show "ooosat \<sigma> v i (Next Iv a)" by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Next Iv a)) m v"
      and i: "i < wm \<pi> (Next Iv a)" and sat: "ooosat \<sigma> v i (Next Iv a)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have si: "Suc i < wm \<pi> a" using i by simp
    have iw: "i < wm_pred \<pi>" using si wm_le_wm_pred[of \<pi> a] by simp
    have sw: "Suc i < wm_pred \<pi>" using si wm_le_wm_pred[of \<pi> a] by simp
    have mem: "mem (\<tau> \<sigma> (Suc i) - \<tau> \<sigma> i) Iv" using sat by (auto simp: ooosat_def)
    have "ooomon \<pi> m (Suc i) a" using Next sat si aga by (auto simp: ooosat_def)
    thus "ooomon \<pi> m i (Next Iv a)"
      using ts_cond_collapse_fut[OF iw sw emb mem] by auto
  qed
next
  case (Prev Iv a)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Prev Iv a)) m v" and mon: "ooomon \<pi> m i (Prev Iv a)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    show "ooosat \<sigma> v i (Prev Iv a)"
      using Prev mon aga oooembed_ooolower_le[OF emb] oooembed_le_oooupper[OF emb]
      by (auto simp: ooosat_def split: nat.splits)
  next
    fix m v i assume ag: "env_agree (FV_tra (Prev Iv a)) m v"
      and i: "i < wm \<pi> (Prev Iv a)" and sat: "ooosat \<sigma> v i (Prev Iv a)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    from sat obtain j where ij: "i = Suc j" by (auto simp: ooosat_def split: nat.splits)
    have ia: "i < wm \<pi> a" using i by simp
    have iw: "i < wm_pred \<pi>" using ia wm_le_wm_pred[of \<pi> a] by simp
    have jw: "j < wm_pred \<pi>" using iw ij by simp
    have mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv" using sat ij by (auto simp: ooosat_def)
    have "ooomon \<pi> m j a" using Prev sat ij ia aga by (auto simp: ooosat_def)
    thus "ooomon \<pi> m i (Prev Iv a)"
      using ij ts_cond_collapse[OF iw jw emb mem] by auto
  qed
next
  case (Since a Iv b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Since a Iv b)) m v"
      and mon: "ooomon \<pi> m i (Since a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from mon obtain j where ji: "j \<le> i"
      and ts: "\<forall>t t'. ooolower \<pi> i \<le> t \<longrightarrow> enat t \<le> oooupper \<pi> i \<longrightarrow>
                      ooolower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> oooupper \<pi> j \<longrightarrow> mem (t - t') Iv"
      and mb: "ooomon \<pi> m j b" and ma: "\<forall>k \<in> {j<..i}. ooomon \<pi> m k a" by auto
    have mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv"
      using ts oooembed_ooolower_le[OF emb] oooembed_le_oooupper[OF emb] by blast
    have "ooosat \<sigma> v j b" using Since mb agb by auto
    moreover have "\<And>k. k \<in> {j<..i} \<Longrightarrow> ooosat \<sigma> v k a" using Since ma aga by auto
    ultimately show "ooosat \<sigma> v i (Since a Iv b)" using ji mem by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Since a Iv b)) m v"
      and i: "i < wm \<pi> (Since a Iv b)" and sat: "ooosat \<sigma> v i (Since a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    have ia: "i < wm \<pi> a" and ib: "i < wm \<pi> b" using i by auto
    have iw: "i < wm_pred \<pi>" using ia wm_le_wm_pred[of \<pi> a] by simp
    from sat obtain j where ji: "j \<le> i" and mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {j<..i}. ooosat \<sigma> v k a"
      by (auto simp: ooosat_def)
    have jw: "j < wm_pred \<pi>" using ji iw by simp
    have "ooomon \<pi> m j b" using Since sb agb ji ib by auto
    moreover have "\<And>k. k \<in> {j<..i} \<Longrightarrow> ooomon \<pi> m k a" using Since sa aga ia by auto
    ultimately show "ooomon \<pi> m i (Since a Iv b)"
      using ji ts_cond_collapse[OF iw jw emb mem] by auto
  qed
next
  case (Until a Iv b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Until a Iv b)) m v"
      and mon: "ooomon \<pi> m i (Until a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from mon obtain j where ij: "i \<le> j"
      and ts: "\<forall>t t'. ooolower \<pi> i \<le> t \<longrightarrow> enat t \<le> oooupper \<pi> i \<longrightarrow>
                      ooolower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> oooupper \<pi> j \<longrightarrow> mem (t' - t) Iv"
      and mb: "ooomon \<pi> m j b" and ma: "\<forall>k \<in> {i..<j}. ooomon \<pi> m k a" by auto
    have mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) Iv"
      using ts oooembed_ooolower_le[OF emb] oooembed_le_oooupper[OF emb] by blast
    have "ooosat \<sigma> v j b" using Until mb agb by auto
    moreover have "\<And>k. k \<in> {i..<j} \<Longrightarrow> ooosat \<sigma> v k a" using Until ma aga by auto
    ultimately show "ooosat \<sigma> v i (Until a Iv b)" using ij mem by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Until a Iv b)) m v"
      and i: "i < wm \<pi> (Until a Iv b)" and sat: "ooosat \<sigma> v i (Until a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from sat obtain j where ij: "i \<le> j" and mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) Iv"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {i..<j}. ooosat \<sigma> v k a"
      by (auto simp: ooosat_def)
    have jmn: "j < min (wm \<pi> a) (wm \<pi> b)"
      using until_Inf_bound[OF i[unfolded wm.simps] emb ij mem] .
    have iw: "i < wm_pred \<pi>" using i wm_le_wm_pred[of \<pi> "Until a Iv b"] by simp
    have jw: "j < wm_pred \<pi>" using jmn wm_le_wm_pred[of \<pi> b] by simp
    have "ooomon \<pi> m j b" using Until sb agb jmn by auto
    moreover have "\<And>k. k \<in> {i..<j} \<Longrightarrow> ooomon \<pi> m k a" using Until sa aga jmn by auto
    ultimately show "ooomon \<pi> m i (Until a Iv b)"
      using ij ts_cond_collapse_fut[OF iw jw emb mem] by auto
  qed
next
  case (NegSince a Iv b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (NegSince a Iv b)) m v"
      and mon: "ooomon \<pi> m i (NegSince a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from mon obtain j where ji: "j \<le> i"
      and ts: "\<forall>t t'. ooolower \<pi> i \<le> t \<longrightarrow> enat t \<le> oooupper \<pi> i \<longrightarrow>
                      ooolower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> oooupper \<pi> j \<longrightarrow> mem (t - t') Iv"
      and mb: "ooomon \<pi> m j b" and ma: "\<forall>k \<in> {j<..i}. k < wm \<pi> a \<and> \<not> ooomon \<pi> m k a" by auto
    have mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv"
      using ts oooembed_ooolower_le[OF emb] oooembed_le_oooupper[OF emb] by blast
    have "ooosat \<sigma> v j b" using NegSince mb agb by auto
    moreover have "\<And>k. k \<in> {j<..i} \<Longrightarrow> \<not> ooosat \<sigma> v k a" using NegSince ma aga by blast
    ultimately show "ooosat \<sigma> v i (NegSince a Iv b)" using ji mem by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (NegSince a Iv b)) m v"
      and i: "i < wm \<pi> (NegSince a Iv b)" and sat: "ooosat \<sigma> v i (NegSince a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    have ia: "i < wm \<pi> a" and ib: "i < wm \<pi> b" using i by auto
    have iw: "i < wm_pred \<pi>" using ia wm_le_wm_pred[of \<pi> a] by simp
    from sat obtain j where ji: "j \<le> i" and mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {j<..i}. \<not> ooosat \<sigma> v k a"
      by (auto simp: ooosat_def)
    have jw: "j < wm_pred \<pi>" using ji iw by simp
    have "ooomon \<pi> m j b" using NegSince sb agb ji ib by auto
    moreover have "\<And>k. k \<in> {j<..i} \<Longrightarrow> k < wm \<pi> a \<and> \<not> ooomon \<pi> m k a"
    proof -
      fix k assume k: "k \<in> {j<..i}"
      have kwa: "k < wm \<pi> a" using k ia by auto
      have nsa: "\<not> ooosat \<sigma> v k a" using sa k by auto
      have "ooomon \<pi> m k a \<Longrightarrow> ooosat \<sigma> v k a" using NegSince(1) aga by blast
      thus "k < wm \<pi> a \<and> \<not> ooomon \<pi> m k a" using kwa nsa by auto
    qed
    ultimately show "ooomon \<pi> m i (NegSince a Iv b)"
      using ji ts_cond_collapse[OF iw jw emb mem] by auto
  qed
next
  case (NegUntil a Iv b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (NegUntil a Iv b)) m v"
      and mon: "ooomon \<pi> m i (NegUntil a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from mon obtain j where ij: "i \<le> j"
      and ts: "\<forall>t t'. ooolower \<pi> i \<le> t \<longrightarrow> enat t \<le> oooupper \<pi> i \<longrightarrow>
                      ooolower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> oooupper \<pi> j \<longrightarrow> mem (t' - t) Iv"
      and mb: "ooomon \<pi> m j b" and ma: "\<forall>k \<in> {i..<j}. k < wm \<pi> a \<and> \<not> ooomon \<pi> m k a" by auto
    have mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) Iv"
      using ts oooembed_ooolower_le[OF emb] oooembed_le_oooupper[OF emb] by blast
    have "ooosat \<sigma> v j b" using NegUntil mb agb by auto
    moreover have "\<And>k. k \<in> {i..<j} \<Longrightarrow> \<not> ooosat \<sigma> v k a" using NegUntil ma aga by blast
    ultimately show "ooosat \<sigma> v i (NegUntil a Iv b)" using ij mem by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (NegUntil a Iv b)) m v"
      and i: "i < wm \<pi> (NegUntil a Iv b)" and sat: "ooosat \<sigma> v i (NegUntil a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from sat obtain j where ij: "i \<le> j" and mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) Iv"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {i..<j}. \<not> ooosat \<sigma> v k a"
      by (auto simp: ooosat_def)
    have jmn: "j < min (wm \<pi> a) (wm \<pi> b)"
      using until_Inf_bound[OF i[unfolded wm.simps] emb ij mem] .
    have iw: "i < wm_pred \<pi>" using i wm_le_wm_pred[of \<pi> "NegUntil a Iv b"] by simp
    have jw: "j < wm_pred \<pi>" using jmn wm_le_wm_pred[of \<pi> b] by simp
    have "ooomon \<pi> m j b" using NegUntil sb agb jmn by auto
    moreover have "\<And>k. k \<in> {i..<j} \<Longrightarrow> k < wm \<pi> a \<and> \<not> ooomon \<pi> m k a"
    proof -
      fix k assume k: "k \<in> {i..<j}"
      have kwa: "k < wm \<pi> a" using k jmn by auto
      have nsa: "\<not> ooosat \<sigma> v k a" using sa k by auto
      have "ooomon \<pi> m k a \<Longrightarrow> ooosat \<sigma> v k a" using NegUntil(1) aga by blast
      thus "k < wm \<pi> a \<and> \<not> ooomon \<pi> m k a" using kwa nsa by auto
    qed
    ultimately show "ooomon \<pi> m i (NegUntil a Iv b)"
      using ij ts_cond_collapse_fut[OF iw jw emb mem] by auto
  qed
qed

theorem ooomon_sound:
  "ooomon \<pi> m i \<alpha> \<Longrightarrow> oooembed \<pi> \<sigma> \<Longrightarrow> env_agree (FV_tra \<alpha>) m v \<Longrightarrow> ooosat \<sigma> v i \<alpha>"
  using ooomon_sound_complete by blast

theorem ooomon_complete:
  "i < wm \<pi> \<alpha> \<Longrightarrow> oooembed \<pi> \<sigma> \<Longrightarrow> env_agree (FV_tra \<alpha>) m v \<Longrightarrow> ooosat \<sigma> v i \<alpha> \<Longrightarrow> ooomon \<pi> m i \<alpha>"
  using ooomon_sound_complete by blast

subsection \<open>End-to-end correctness against the actual trace\<close>

text \<open>Composing \<open>monitor_correct\<close> with the truth bridge. A monitor output is a tuple listing the
  values of the free variables in \<open>fv_tra \<phi>\<close> order, whereas \<open>ooosat\<close> expects a de Bruijn
  environment, so the two are related by scattering the tuple back over the variable positions.
  Together these say: the compiled network emits a verdict exactly when that verdict is TRUE of
  the real, complete trace --- soundness unconditionally, completeness below the watermark.\<close>

theorem monitor_sound_wrt_trace:
  assumes wf:  "wf_tra \<phi>"
      and leg: "extend_pinputs xs oooempty = Some \<pi>"
      and run: "steps (build \<phi>) xs = (out, M)"
      and emb: "oooembed \<pi> \<sigma>"
      and o:   "output.Val i t \<in> set out"
      and v:   "\<forall>p < length (fv_tra \<phi>). v ! (fv_tra \<phi> ! p) = t ! p"
  shows "ooosat \<sigma> v i \<phi>"
proof -
  have "(t, i) \<in> oooverdicts \<pi> \<phi>" using monitor_correct[OF wf leg run] o by blast
  then obtain m where tm: "t = map (the o m) (fv_tra \<phi>)"
    and mon: "ooomon \<pi> m i \<phi>" and dm: "FV_tra \<phi> \<subseteq> dom m"
    unfolding oooverdicts_def by blast
  have ag: "env_agree (FV_tra \<phi>) m v"
    unfolding env_agree_def
  proof
    fix x assume "x \<in> FV_tra \<phi>"
    then obtain p where p: "p < length (fv_tra \<phi>)" and px: "fv_tra \<phi> ! p = x"
      by (metis in_set_conv_nth)
    have "v ! x = t ! p" using v p px by auto
    also have "\<dots> = the (m x)" using tm p px by simp
    finally show "v ! x = the (m x)" .
  qed
  show ?thesis using ooomon_sound[OF mon emb ag] .
qed

theorem monitor_complete_wrt_trace:
  assumes wf:  "wf_tra \<phi>"
      and leg: "extend_pinputs xs oooempty = Some \<pi>"
      and run: "steps (build \<phi>) xs = (out, M)"
      and emb: "oooembed \<pi> \<sigma>"
      and i:   "i < wm \<pi> \<phi>"
      and sat: "ooosat \<sigma> v i \<phi>"
  shows "output.Val i (map (\<lambda>x. v ! x) (fv_tra \<phi>)) \<in> set out"
proof -
  let ?m = "\<lambda>x. Some (v ! x)"
  have ag: "env_agree (FV_tra \<phi>) ?m v" by (simp add: env_agree_def)
  have dm: "FV_tra \<phi> \<subseteq> dom ?m" by auto
  have mon: "ooomon \<pi> ?m i \<phi>" using ooomon_complete[OF i emb ag sat] .
  have "(map (the o ?m) (fv_tra \<phi>), i) \<in> oooverdicts \<pi> \<phi>"
    unfolding oooverdicts_def using mon dm by blast
  hence "(map (\<lambda>x. v ! x) (fv_tra \<phi>), i) \<in> oooverdicts \<pi> \<phi>" by (simp add: comp_def)
  thus ?thesis using monitor_correct[OF wf leg run] by blast
qed

text \<open>The completeness bound \<open>i < wm \<pi> \<phi>\<close> is a coverage FLOOR, not a ceiling on what the monitor
  emits: \<open>ooomon\<close> carries its watermark guards internally (inside \<open>AntiJoin\<close>/\<open>NegSince\<close>/\<open>NegUntil\<close>),
  so the positive constructors fire as soon as a witness exists and the monitor legitimately emits
  above \<open>wm \<pi> \<phi>\<close> — those emissions are covered by \<open>monitor_sound_wrt_trace\<close>, which has no watermark
  hypothesis at all.

  For the past-only fragment the bound collapses to something sharper and formula-independent.
  Every \<open>wm\<close> case is either \<open>wm_pred \<pi>\<close> outright (\<open>Pred\<close>, \<open>Equality\<close>), a pass-through, or a \<open>min\<close>
  of two copies; only \<open>Next\<close> (\<open>wm \<pi> \<beta> - 1\<close>) and \<open>Until\<close>/\<open>NegUntil\<close> (an \<open>Inf\<close>) drop below. Note this
  fragment is NOT the positive one: \<open>AntiJoin\<close> and \<open>NegSince\<close> take \<open>min\<close> and so are included.\<close>

fun past_only :: "tra \<Rightarrow> bool" where
  "past_only (Pred _ _) = True"
| "past_only (ExtendEq \<alpha> _ _) = past_only \<alpha>"
| "past_only (FilterEq \<alpha> _ _ _) = past_only \<alpha>"
| "past_only (Equality _ _) = True"
| "past_only (tra.Union \<alpha> \<beta>) = (past_only \<alpha> \<and> past_only \<beta>)"
| "past_only (Join \<alpha> \<beta>) = (past_only \<alpha> \<and> past_only \<beta>)"
| "past_only (AntiJoin \<alpha> \<beta>) = (past_only \<alpha> \<and> past_only \<beta>)"
| "past_only (Exists \<alpha>) = past_only \<alpha>"
| "past_only (Next _ _) = False"
| "past_only (Prev _ \<beta>) = past_only \<beta>"
| "past_only (Since \<alpha> _ \<beta>) = (past_only \<alpha> \<and> past_only \<beta>)"
| "past_only (Until _ _ _) = False"
| "past_only (NegSince \<alpha> _ \<beta>) = (past_only \<alpha> \<and> past_only \<beta>)"
| "past_only (NegUntil _ _ _) = False"

lemma past_only_wm: "past_only \<alpha> \<Longrightarrow> wm \<pi> \<alpha> = wm_pred \<pi>"
  by (induct \<alpha>) auto

text \<open>Hence, on the past-only fragment, completeness holds under the tightest condition anyone
  could ask for: the facts at \<open>i\<close> have arrived. No formula-specific watermark appears.\<close>

theorem monitor_complete_wrt_trace_past:
  assumes wf:  "wf_tra \<phi>"
      and leg: "extend_pinputs xs oooempty = Some \<pi>"
      and run: "steps (build \<phi>) xs = (out, M)"
      and emb: "oooembed \<pi> \<sigma>"
      and po:  "past_only \<phi>"
      and i:   "i < wm_pred \<pi>"
      and sat: "ooosat \<sigma> v i \<phi>"
  shows "output.Val i (map (\<lambda>x. v ! x) (fv_tra \<phi>)) \<in> set out"
proof -
  have "i < wm \<pi> \<phi>" using i by (simp add: past_only_wm[OF po])
  thus ?thesis using monitor_complete_wrt_trace[OF wf leg run emb _ sat] by blast
qed

text \<open>The verdicts are a function of the prefix alone. Any two legal input sequences that build the
  same prefix emit the same set of verdicts, however they were ordered and whatever they interleaved.
  This is immediate: @{thm [source] monitor_correct} pins the verdict set to @{term "oooverdicts \<pi> \<phi>"},
  an expression naming only the prefix and the formula, so two runs reaching the same prefix cannot
  disagree. Note the hypothesis is not that @{term xs} and @{term ys} are permutations of one another,
  which is both stronger than needed and not sufficient (a permutation of a legal sequence need not be
  legal, since an @{term "pinput.Adv i"} requires every earlier time-stamp to have arrived), but only
  that they reach the same prefix.

  What is \emph{not} claimed: the emission order, the multiplicity of verdicts, and the intermediate
  progress notifications may all differ between the two runs. @{term valid_Adv} pins the final
  watermark but permits the announcements leading to it to vary, and the specification constrains
  @{term "set out"}, so it is insensitive to how often a verdict is emitted.\<close>

corollary monitor_order_insensitive:
  assumes wf:   "wf_tra \<phi>"
      and leg:  "extend_pinputs xs oooempty = Some \<pi>"
      and leg': "extend_pinputs ys oooempty = Some \<pi>"
      and run:  "steps (build \<phi>) xs = (out, M)"
      and run': "steps (build \<phi>) ys = (out', M')"
  shows "{(v, i). output.Val i v \<in> set out} = {(v, i). output.Val i v \<in> set out'}"
proof -
  have "{(v, i). output.Val i v \<in> set out} = oooverdicts \<pi> \<phi>"
    using monitor_correct[OF wf leg run] by blast
  moreover have "{(v, i). output.Val i v \<in> set out'} = oooverdicts \<pi> \<phi>"
    using monitor_correct[OF wf leg' run'] by blast
  ultimately show ?thesis by simp
qed



end