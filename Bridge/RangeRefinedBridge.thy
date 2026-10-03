theory RangeRefinedBridge
  imports "Progress.Ch2Probe" "Progress.EndToEndRefined" "OOOMonitor.Spec"
begin

section \<open>OOOMon's completion notion is the one Progress transcribes\<close>

text \<open>Progress's @{theory Progress.Ch2Probe} proves that a per-time-point completion notion is a
  coherent settledness family.  That notion was transcribed from OOOMon, and this theory shows the
  transcription is faithful.  Formulas, traces and completions of the two developments correspond
  one to one, and under the correspondence the two completion sets are equal, satisfaction is the
  same, and at completed pairs the two monitors return the same verdicts.

  Names that both developments declare are written in full here: @{text "RangeBase."} and
  @{text "Spec."} for OOOMon, @{text "Base."}, @{text "RefinedCore."} and @{text "Ch2Probe."} for
  Progress.\<close>

subsection \<open>Formulas\<close>

text \<open>The two formula datatypes are declared identically, so the correspondence is the identity
  on constructors, in both directions.\<close>

primrec tra_of_range :: "RangeBase.tra \<Rightarrow> Base.tra" where
  "tra_of_range (RangeBase.tra.Pred r ts) = Base.tra.Pred r ts"
| "tra_of_range (RangeBase.tra.ExtendEq \<alpha> x t) = Base.tra.ExtendEq (tra_of_range \<alpha>) x t"
| "tra_of_range (RangeBase.tra.FilterEq \<alpha> n t1 t2) = Base.tra.FilterEq (tra_of_range \<alpha>) n t1 t2"
| "tra_of_range (RangeBase.tra.Equality t1 t2) = Base.tra.Equality t1 t2"
| "tra_of_range (RangeBase.tra.Union \<alpha> \<beta>) = Base.tra.Union (tra_of_range \<alpha>) (tra_of_range \<beta>)"
| "tra_of_range (RangeBase.tra.Join \<alpha> \<beta>) = Base.tra.Join (tra_of_range \<alpha>) (tra_of_range \<beta>)"
| "tra_of_range (RangeBase.tra.AntiJoin \<alpha> \<beta>) =
     Base.tra.AntiJoin (tra_of_range \<alpha>) (tra_of_range \<beta>)"
| "tra_of_range (RangeBase.tra.Exists \<alpha>) = Base.tra.Exists (tra_of_range \<alpha>)"
| "tra_of_range (RangeBase.tra.Next I \<alpha>) = Base.tra.Next I (tra_of_range \<alpha>)"
| "tra_of_range (RangeBase.tra.Prev I \<alpha>) = Base.tra.Prev I (tra_of_range \<alpha>)"
| "tra_of_range (RangeBase.tra.Since \<alpha> I \<beta>) = Base.tra.Since (tra_of_range \<alpha>) I (tra_of_range \<beta>)"
| "tra_of_range (RangeBase.tra.Until \<alpha> I \<beta>) = Base.tra.Until (tra_of_range \<alpha>) I (tra_of_range \<beta>)"
| "tra_of_range (RangeBase.tra.NegSince \<alpha> I \<beta>) =
     Base.tra.NegSince (tra_of_range \<alpha>) I (tra_of_range \<beta>)"
| "tra_of_range (RangeBase.tra.NegUntil \<alpha> I \<beta>) =
     Base.tra.NegUntil (tra_of_range \<alpha>) I (tra_of_range \<beta>)"

primrec tra_to_range :: "Base.tra \<Rightarrow> RangeBase.tra" where
  "tra_to_range (Base.tra.Pred r ts) = RangeBase.tra.Pred r ts"
| "tra_to_range (Base.tra.ExtendEq \<alpha> x t) = RangeBase.tra.ExtendEq (tra_to_range \<alpha>) x t"
| "tra_to_range (Base.tra.FilterEq \<alpha> n t1 t2) = RangeBase.tra.FilterEq (tra_to_range \<alpha>) n t1 t2"
| "tra_to_range (Base.tra.Equality t1 t2) = RangeBase.tra.Equality t1 t2"
| "tra_to_range (Base.tra.Union \<alpha> \<beta>) = RangeBase.tra.Union (tra_to_range \<alpha>) (tra_to_range \<beta>)"
| "tra_to_range (Base.tra.Join \<alpha> \<beta>) = RangeBase.tra.Join (tra_to_range \<alpha>) (tra_to_range \<beta>)"
| "tra_to_range (Base.tra.AntiJoin \<alpha> \<beta>) =
     RangeBase.tra.AntiJoin (tra_to_range \<alpha>) (tra_to_range \<beta>)"
| "tra_to_range (Base.tra.Exists \<alpha>) = RangeBase.tra.Exists (tra_to_range \<alpha>)"
| "tra_to_range (Base.tra.Next I \<alpha>) = RangeBase.tra.Next I (tra_to_range \<alpha>)"
| "tra_to_range (Base.tra.Prev I \<alpha>) = RangeBase.tra.Prev I (tra_to_range \<alpha>)"
| "tra_to_range (Base.tra.Since \<alpha> I \<beta>) = RangeBase.tra.Since (tra_to_range \<alpha>) I (tra_to_range \<beta>)"
| "tra_to_range (Base.tra.Until \<alpha> I \<beta>) = RangeBase.tra.Until (tra_to_range \<alpha>) I (tra_to_range \<beta>)"
| "tra_to_range (Base.tra.NegSince \<alpha> I \<beta>) =
     RangeBase.tra.NegSince (tra_to_range \<alpha>) I (tra_to_range \<beta>)"
| "tra_to_range (Base.tra.NegUntil \<alpha> I \<beta>) =
     RangeBase.tra.NegUntil (tra_to_range \<alpha>) I (tra_to_range \<beta>)"

lemma tra_to_of_range [simp]: "tra_to_range (tra_of_range \<phi>) = \<phi>"
  by (induction \<phi>) simp_all

lemma tra_of_to_range [simp]: "tra_of_range (tra_to_range \<phi>) = \<phi>"
  by (induction \<phi>) simp_all

subsection \<open>Traces\<close>

text \<open>OOOMon's range trace and Progress's per-time-point trace are typedefs over the same set, so
  the correspondence is the identity on representations, in both directions.\<close>

lift_definition ctrace_of_range :: "'a RangeBase.rtrace \<Rightarrow> 'a ctrace" is "\<lambda>x. x"
  by auto

lift_definition range_of_ctrace :: "'a ctrace \<Rightarrow> 'a RangeBase.rtrace" is "\<lambda>x. x"
  by auto

lemma range_of_ctrace_of_range [simp]: "range_of_ctrace (ctrace_of_range \<pi>) = \<pi>"
  by transfer simp

lemma ctrace_of_range_of_ctrace [simp]: "ctrace_of_range (range_of_ctrace c) = c"
  by transfer simp

lemma cdset_ctrace_of_range [simp]: "cdset (ctrace_of_range \<pi>) = RangeBase.dset \<pi>"
  by transfer auto

lemma clength_ctrace_of_range [simp]: "clength (ctrace_of_range \<pi>) = RangeBase.rlength \<pi>"
  by transfer auto

lemma c\<tau>_ctrace_of_range [simp]: "c\<tau> (ctrace_of_range \<pi>) i = RangeBase.r\<tau> \<pi> i"
  by transfer auto

lemma c\<Gamma>_ctrace_of_range [simp]: "c\<Gamma> (ctrace_of_range \<pi>) i = RangeBase.r\<Gamma> \<pi> i"
  by transfer auto

text \<open>Read through @{const rt_of_ctrace}, the timestamp observers, and with them the bounds and the
  two window tests, are OOOMon's.\<close>

lemma r\<tau>_bridge: "RefinedCore.r\<tau> (rt_of_ctrace (ctrace_of_range \<pi>)) = RangeBase.r\<tau> \<pi>"
  by (rule ext) (simp add: r\<tau>_rt_of_ctrace)

lemma rlength_bridge: "RefinedCore.rlength (rt_of_ctrace (ctrace_of_range \<pi>)) = RangeBase.rlength \<pi>"
  by (simp add: rlength_rt_of_ctrace)

lemma rlower_bridge: "rlower (rt_of_ctrace (ctrace_of_range \<pi>)) = RangeBase.lower \<pi>"
  by (rule ext) (simp only: rlower_def RangeBase.lower_def r\<tau>_bridge)

lemma rupper_bridge: "rupper (rt_of_ctrace (ctrace_of_range \<pi>)) = RangeBase.upper \<pi>"
  by (rule ext) (simp only: rupper_def RangeBase.upper_def r\<tau>_bridge rlength_bridge)

lemma ifail_bridge [simp]:
  "RefinedCore.ifail (rt_of_ctrace (ctrace_of_range \<pi>)) i j I = Spec.ifail \<pi> i j I"
  by (simp only: RefinedCore.ifail_def Spec.ifail_def rlower_bridge rupper_bridge)

lemma ufail_bridge [simp]:
  "RefinedCore.ufail (rt_of_ctrace (ctrace_of_range \<pi>)) i j I = Spec.ufail \<pi> i j I"
  by (simp only: RefinedCore.ufail_def Spec.ufail_def rlower_bridge rupper_bridge)

subsection \<open>Completions\<close>

text \<open>Both developments call a total trace a completion of a partial one under the same three
  conditions, phrased per settled pair in Progress and per completed time-point in OOOMon.\<close>

lemma rembed_bridge:
  "RefinedCore.rembed (rt_of_ctrace (ctrace_of_range \<pi>)) \<sigma> \<longleftrightarrow> Spec.rembed \<pi> \<sigma>"
  unfolding RefinedCore.rembed_def Spec.rembed_def
  by (auto simp: r\<tau>_rt_of_ctrace r\<Gamma>_rt_of_ctrace rsettled_rt_of_ctrace)

subsection \<open>The completion sets\<close>

theorem compl_set_bridge:
  "Ch2Probe.compl_set (ctrace_of_range \<pi>) (tra_of_range \<phi>) = Spec.compl_set \<pi> \<phi>"
  by (induction \<phi>) simp_all

text \<open>So OOOMon's own completion set, indexed by Progress's formulas, is the family that
  @{theory Progress.Ch2Probe} studies.  It is therefore coherent, and the refined network settles
  every pair it settles.\<close>

lemma range_compl_set_family:
  "(\<lambda>\<psi>. Spec.compl_set \<pi> (tra_to_range \<psi>)) = Ch2Probe.compl_set (ctrace_of_range \<pi>)"
  by (rule ext) (simp only: compl_set_bridge[symmetric] tra_of_to_range)

corollary range_compl_set_coherent:
  "coherent_rt (rt_of_ctrace (ctrace_of_range \<pi>))
     (tp_settled (\<lambda>\<psi>. Spec.compl_set \<pi> (tra_to_range \<psi>)))"
  unfolding range_compl_set_family by (rule ch2_coherent_rt)

corollary range_compl_set_le_RSS:
  "tp_settled (\<lambda>\<psi>. Spec.compl_set \<pi> (tra_to_range \<psi>)) \<phi>
     \<subseteq> RSS (rt_of_ctrace (ctrace_of_range \<pi>)) \<phi>"
  unfolding range_compl_set_family by (rule compl_set_le_RSS)


subsection \<open>Satisfaction\<close>

text \<open>Both developments define satisfaction as MFODL satisfaction of the translated formula, and
  the two translations are declared identically, as are the free-variable functions and the
  environment agreement relation.\<close>

lemma mfotl_of_tra_bridge: "Base.mfotl_of_tra (tra_of_range \<phi>) = RangeBase.mfotl_of_tra \<phi>"
  by (induction \<phi>) simp_all

theorem ooosat_bridge: "Base.ooosat \<sigma> v i (tra_of_range \<phi>) \<longleftrightarrow> RangeBase.ooosat \<sigma> v i \<phi>"
  by (simp add: Base.ooosat_def RangeBase.ooosat_def mfotl_of_tra_bridge)

lemma fv_tra_bridge: "Base.fv_tra (tra_of_range \<phi>) = RangeBase.fv_tra \<phi>"
proof -
  have u: "Base.sane_union = RangeBase.sane_union"
    by (intro ext) (simp add: Base.sane_union_def RangeBase.sane_union_def)
  have r: "Base.sane_remdups = RangeBase.sane_remdups"
    by (simp add: Base.sane_remdups_def RangeBase.sane_remdups_def)
  have t: "Base.fvi_trm b s = RangeBase.fvi_trm b s" for b s
    by (induction s) (simp_all add: u)
  have "Base.fvi_tra b (tra_of_range \<phi>) = RangeBase.fvi_tra b \<phi>" for b
    by (induction \<phi> arbitrary: b) (simp_all add: u r t[abs_def])
  thus ?thesis by (simp add: Base.fv_tra_def RangeBase.fv_tra_def)
qed

lemma env_agree_bridge: "RefinedTruth.env_agree X m v \<longleftrightarrow> Spec.env_agree X m v"
  by (simp add: RefinedTruth.env_agree_def Spec.env_agree_def)

text \<open>A partial valuation agrees with some list environment on any finite set of variables.\<close>

lemma env_agree_witness: "\<exists>v. Spec.env_agree (set xs) m v"
proof
  let ?n = "Suc (Max (insert 0 (set xs)))"
  show "Spec.env_agree (set xs) m (map (\<lambda>x. the (m x)) [0..<?n])"
    unfolding Spec.env_agree_def
  proof
    fix x assume "x \<in> set xs"
    hence "x \<le> Max (insert 0 (set xs))" by (intro Max_ge) auto
    hence "x < ?n" by simp
    thus "map (\<lambda>x. the (m x)) [0..<?n] ! x = the (m x)" by (simp del: upt_Suc)
  qed
qed

subsection \<open>Verdicts\<close>

text \<open>The verdict-level bridge.  OOOMon's monitor is sound everywhere and complete on its
  completion set.  The refined monitor at the network's family is sound everywhere and complete on
  that family, which contains the completion set.  The two developments mean the same completions
  and the same satisfaction, and a completion always exists.  So at a completed pair the two
  monitors return the same verdict, for every partial valuation.  Outside the completion set they
  can differ in both directions, which is why the bridge is stated on it and nowhere else.\<close>

abbreviation rt_of_range :: "'a RangeBase.rtrace \<Rightarrow> 'a RefinedCore.rtrace" where
  "rt_of_range \<pi> \<equiv> rt_of_ctrace (ctrace_of_range \<pi>)"

theorem ooomon_bridge:
  assumes c: "i \<in> Spec.compl_set \<pi> \<phi>"
  shows "Spec.ooomon \<pi> m i \<phi> \<longleftrightarrow>
         ooomon_rt (RSS (rt_of_range \<pi>)) (rt_of_range \<pi>) m i (tra_of_range \<phi>)"
proof -
  obtain \<sigma> where e: "Spec.rembed \<pi> \<sigma>" using Spec.rembed_exists by blast
  have e': "RefinedCore.rembed (rt_of_range \<pi>) \<sigma>" using e by (simp add: rembed_bridge)
  obtain v where ag: "Spec.env_agree (RangeBase.FV_tra \<phi>) m v" using env_agree_witness by blast
  have ag': "RefinedTruth.env_agree (Base.FV_tra (tra_of_range \<phi>)) m v"
    using ag by (simp add: env_agree_bridge fv_tra_bridge)
  have rss: "(m, i) \<in> RSS (rt_of_range \<pi>) (tra_of_range \<phi>)"
    using range_compl_set_le_RSS[of \<pi> "tra_of_range \<phi>"] c by (auto simp: tp_settled_def)
  show ?thesis
  proof
    assume "Spec.ooomon \<pi> m i \<phi>"
    hence "RangeBase.ooosat \<sigma> v i \<phi>" using e ag by (rule Spec.ooomon_sound)
    hence "Base.ooosat \<sigma> v i (tra_of_range \<phi>)" by (simp add: ooosat_bridge)
    thus "ooomon_rt (RSS (rt_of_range \<pi>)) (rt_of_range \<pi>) m i (tra_of_range \<phi>)"
      using rss e' coherent_rt_RSS ag' by (rule ooomon_rt_complete)
  next
    assume "ooomon_rt (RSS (rt_of_range \<pi>)) (rt_of_range \<pi>) m i (tra_of_range \<phi>)"
    hence "Base.ooosat \<sigma> v i (tra_of_range \<phi>)" using e' coherent_rt_RSS ag' by (rule ooomon_rt_sound)
    hence "RangeBase.ooosat \<sigma> v i \<phi>" by (simp add: ooosat_bridge)
    thus "Spec.ooomon \<pi> m i \<phi>" using c e ag by (rule Spec.ooomon_complete)
  qed
qed

text \<open>The same statement for the emitted verdict tuples: restricted to completed time-points,
  OOOMon's verdict set and the refined network's verdict set are equal.\<close>

theorem verdict_bridge:
  "Spec.oooverdicts \<pi> \<phi> \<inter> {(w, i). i \<in> Spec.compl_set \<pi> \<phi>}
   = rverdicts (RSS (rt_of_range \<pi>)) (rt_of_range \<pi>) (tra_of_range \<phi>)
       \<inter> {(w, i). i \<in> Spec.compl_set \<pi> \<phi>}"
  by (auto simp: Spec.oooverdicts_def rverdicts_def fv_tra_bridge ooomon_bridge)


subsection \<open>Outside the completion set\<close>

text \<open>The bridge is stated on completed pairs and cannot be stated on anything larger.  Off the
  completion set the two monitors disagree in both directions, for well-formed formulas, and each
  direction has its own cause.  Both witnesses use one time-point that nothing has completed.\<close>

text \<open>OOOMon reports more.  Its window clauses pass the interval test on the diagonal
  @{text "j = i"} whenever @{text "mem 0 I"}, without consulting the timestamp box.  That is sound,
  since a point's distance from itself is zero.  Progress tests the box even there, and at an
  undated time-point with no dated successor the box is unbounded, so a point interval fails it.
  The witness is one undated time-point carrying @{text p}, and the formula
  @{text "q S\<^sub>[\<^sub>0\<^sub>,\<^sub>0\<^sub>] p"}.\<close>

lift_definition diag_trace :: "(Formula.name \<times> event_data list) RangeBase.rtrace" is
  "([({(STR ''p'', [])}, None)], {})"
  by auto

lemma diag_trace_obs [simp]:
  "RangeBase.r\<Gamma> diag_trace i = (if i = 0 then {(STR ''p'', [])} else {})"
  "RangeBase.r\<tau> diag_trace i = None"
  "RangeBase.dset diag_trace = {}"
  by (transfer; simp)+

lemma diag_trace_bounds [simp]:
  "RangeBase.lower diag_trace i = 0"
  "RangeBase.upper diag_trace i = \<infinity>"
proof -
  have none: "Option.these ((\<lambda>_. None) ` A) = {}" for A :: "'b set"
    by (auto simp: Option.these_def)
  show "RangeBase.lower diag_trace i = 0" "RangeBase.upper diag_trace i = \<infinity>"
    by (simp_all add: RangeBase.lower_def RangeBase.upper_def none)
qed

definition diag_fml :: RangeBase.tra where
  "diag_fml = RangeBase.tra.Since (RangeBase.tra.Pred (STR ''q'') []) (point 0)
                                  (RangeBase.tra.Pred (STR ''p'') [])"

theorem diagonal_gap:
  "RangeBase.wf_tra diag_fml" "Base.wf_tra (tra_of_range diag_fml)"
  "0 \<notin> Spec.compl_set diag_trace diag_fml"
  "Spec.ooomon diag_trace m 0 diag_fml"
  "\<not> ooomon_rt (RSS (rt_of_range diag_trace)) (rt_of_range diag_trace) m 0
       (tra_of_range diag_fml)"
proof -
  show "RangeBase.wf_tra diag_fml" "Base.wf_tra (tra_of_range diag_fml)"
    by (simp_all add: diag_fml_def RangeBase.fv_tra_def Base.fv_tra_def
          RangeBase.sane_remdups_def Base.sane_remdups_def
          RangeBase.sane_union_def Base.sane_union_def)
  show "0 \<notin> Spec.compl_set diag_trace diag_fml" "Spec.ooomon diag_trace m 0 diag_fml"
    by (simp_all add: diag_fml_def)
  show "\<not> ooomon_rt (RSS (rt_of_range diag_trace)) (rt_of_range diag_trace) m 0
          (tra_of_range diag_fml)"
  proof
    assume "ooomon_rt (RSS (rt_of_range diag_trace)) (rt_of_range diag_trace) m 0
              (tra_of_range diag_fml)"
    hence box: "\<forall>\<tau> \<tau>'. rlower (rt_of_range diag_trace) 0 \<le> \<tau> \<longrightarrow>
                  enat \<tau> \<le> rupper (rt_of_range diag_trace) 0 \<longrightarrow>
                  rlower (rt_of_range diag_trace) 0 \<le> \<tau>' \<longrightarrow>
                  enat \<tau>' \<le> rupper (rt_of_range diag_trace) 0 \<longrightarrow> mem (\<tau> - \<tau>') (point 0)"
      by (simp add: diag_fml_def)
    from box[rule_format, of 1 0] show False by (simp add: rlower_bridge rupper_bridge)
  qed
qed

text \<open>Progress reports more.  Its anti-join settles a guard that is a single atom as soon as the
  guard's fact is present, since presence alone decides it.  OOOMon asks for the guard's
  time-point to be completed.  The witness is one time-point carrying @{text "r(0)"} and
  @{text "q(0)"}, and the formula @{text "r(x) \<and> \<not> (q(x) \<and> \<not> q(x))"}, whose
  guard is unsatisfiable and is decided as soon as @{text "q(0)"} has arrived.\<close>

lift_definition escape_trace :: "(Formula.name \<times> event_data list) RangeBase.rtrace" is
  "([({(STR ''r'', [EInt 0]), (STR ''q'', [EInt 0])}, None)], {})"
  by auto

lemma escape_trace_obs [simp]:
  "RangeBase.r\<Gamma> escape_trace i =
     (if i = 0 then {(STR ''r'', [EInt 0]), (STR ''q'', [EInt 0])} else {})"
  "RangeBase.dset escape_trace = {}"
  by (transfer; simp)+

definition escape_fml :: RangeBase.tra where
  "escape_fml = RangeBase.tra.AntiJoin (RangeBase.tra.Pred (STR ''r'') [Formula.Var 0])
     (RangeBase.tra.AntiJoin (RangeBase.tra.Pred (STR ''q'') [Formula.Var 0])
                             (RangeBase.tra.Pred (STR ''q'') [Formula.Var 0]))"

theorem escape_gap:
  "RangeBase.wf_tra escape_fml" "Base.wf_tra (tra_of_range escape_fml)"
  "0 \<notin> Spec.compl_set escape_trace escape_fml"
  "\<not> Spec.ooomon escape_trace m 0 escape_fml"
  "ooomon_rt (RSS (rt_of_range escape_trace)) (rt_of_range escape_trace) [0 \<mapsto> EInt 0] 0
     (tra_of_range escape_fml)"
proof -
  show "RangeBase.wf_tra escape_fml" "Base.wf_tra (tra_of_range escape_fml)"
    by (simp_all add: escape_fml_def RangeBase.fv_tra_def Base.fv_tra_def
          RangeBase.sane_remdups_def Base.sane_remdups_def
          RangeBase.sane_union_def Base.sane_union_def)
  show "0 \<notin> Spec.compl_set escape_trace escape_fml" "\<not> Spec.ooomon escape_trace m 0 escape_fml"
    by (simp_all add: escape_fml_def)
  show "ooomon_rt (RSS (rt_of_range escape_trace)) (rt_of_range escape_trace) [0 \<mapsto> EInt 0] 0
          (tra_of_range escape_fml)"
    by (simp add: escape_fml_def r\<Gamma>_rt_of_ctrace)
qed

text \<open>The same two disagreements in the emitted verdict tuples, and the conclusion they force:
  neither direction of @{thm [source] ooomon_bridge} survives without its hypothesis.\<close>

corollary gap_verdicts:
  "([], 0) \<in> Spec.oooverdicts diag_trace diag_fml"
  "([], 0) \<notin> rverdicts (RSS (rt_of_range diag_trace)) (rt_of_range diag_trace)
                  (tra_of_range diag_fml)"
  "([EInt 0], 0) \<in> rverdicts (RSS (rt_of_range escape_trace)) (rt_of_range escape_trace)
                        (tra_of_range escape_fml)"
  "([EInt 0], 0) \<notin> Spec.oooverdicts escape_trace escape_fml"
proof -
  have fd: "RangeBase.fv_tra diag_fml = []"
    by (simp add: diag_fml_def RangeBase.fv_tra_def RangeBase.sane_remdups_def
          RangeBase.sane_union_def List.union_def)
  have fe: "RangeBase.fv_tra escape_fml = [0]"
    by (simp add: escape_fml_def RangeBase.fv_tra_def RangeBase.sane_remdups_def
          RangeBase.sane_union_def List.union_def)
  show "([], 0) \<in> Spec.oooverdicts diag_trace diag_fml"
    using diagonal_gap(4)[of Map.empty] by (force simp: Spec.oooverdicts_def fd)
  show "([], 0) \<notin> rverdicts (RSS (rt_of_range diag_trace)) (rt_of_range diag_trace)
                     (tra_of_range diag_fml)"
    using diagonal_gap(5) by (auto simp: rverdicts_def)
  show "([EInt 0], 0) \<in> rverdicts (RSS (rt_of_range escape_trace)) (rt_of_range escape_trace)
                          (tra_of_range escape_fml)"
    using escape_gap(5) by (force simp: rverdicts_def fv_tra_bridge fe)
  show "([EInt 0], 0) \<notin> Spec.oooverdicts escape_trace escape_fml"
    using escape_gap(4) by (auto simp: Spec.oooverdicts_def)
qed

corollary ooomon_bridge_needs_compl_set:
  "\<not> (\<forall>\<pi> m i \<phi>. Spec.ooomon \<pi> m i \<phi> \<longrightarrow>
        ooomon_rt (RSS (rt_of_range \<pi>)) (rt_of_range \<pi>) m i (tra_of_range \<phi>))"
  "\<not> (\<forall>\<pi> m i \<phi>. ooomon_rt (RSS (rt_of_range \<pi>)) (rt_of_range \<pi>) m i (tra_of_range \<phi>)
        \<longrightarrow> Spec.ooomon \<pi> m i \<phi>)"
  using diagonal_gap(4,5) escape_gap(4,5) by blast+

end
