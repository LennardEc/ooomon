theory RangeRefinedBridge
  imports "Progress.Ch2Probe" "OOOMonitor.Spec"
begin

section \<open>OOOMon's completion notion is the one Progress transcribes\<close>

text \<open>Progress's @{theory Progress.Ch2Probe} proves that a per-time-point completion notion is a
  coherent settledness family.  That notion was transcribed from OOOMon, and this theory shows the
  transcription is faithful.  Formulas, traces and completions of the two developments correspond
  one to one, and under the correspondence the two completion sets are equal.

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

end
