
chapter \<open>Out-of-Order Monitor\<close>

theory OOOMonitor
  imports "MFODL_Monitor_Optimized.Monitor"
    "List-Index.List_Index"
    "ObservationSequence"
    "HOL-Library.Numeral_Type"
    "HOL-Library.Code_Cardinality"
    "HOL-Library.Debug"
    "HOL-ex.Sketch_and_Explore"
begin

(*Eval setup for double: stolen from VeriMon devel*)
ML \<open>
if Real.precision <> 53 then
  error "SML real type must be double precision for Eval code adaptation"
else ();

signature REALUTIL = sig
  val nan : real
  val iszero : real -> bool
  val isinfinite : real -> bool
  val copysign : real -> real -> real
  val compare : real -> real -> int
  val toInt : real -> int
  val toTerm : real -> term
end
structure RealUtil : REALUTIL = struct
  val nan = 1.0 / 0.0;
  fun iszero x = (Real.class x = IEEEReal.ZERO);
  fun isinfinite x = (Real.class x = IEEEReal.INF);
  fun copysign x y = if Real.isNan y then nan else Real.copySign (x, y);

  fun compare x y = (case Real.compare (x, y) of
      LESS => ~1
    | EQUAL => 0
    | GREATER => 1);

  fun toInt x = Real.toInt IEEEReal.TO_ZERO x;

  fun toTerm x =
    (case Real.class x of
      IEEEReal.NAN => @{const nan}
    | IEEEReal.INF => if Real.signBit x then @{term "- infinity"} else @{term "infinity"}
    | IEEEReal.ZERO => if Real.signBit x then @{term "-0 :: double"} else @{term "0 :: double"}
    | _ => case Real.toManExp x of {man = m, exp = e} =>
      let
        val i = Real.floor (m * Math.pow (2.0, 53.0));
        val e = e - 53;
      in
        @{term abs_double} $ (@{term "of_finite_Float :: Float.float \<Rightarrow> (11, 52) float"} $
          (@{term Float} $ HOLogic.mk_number @{typ int} i $ HOLogic.mk_number @{typ int} e))
      end);
end\<close>

code_printing
  type_constructor double \<rightharpoonup> (Eval) "real"
  | constant "uminus :: double \<Rightarrow> double" \<rightharpoonup> (Eval) "Real.~"
  | constant "(+) :: double \<Rightarrow> double \<Rightarrow> double" \<rightharpoonup> (Eval) "Real.+ ((_), (_))"
  | constant "(*) :: double \<Rightarrow> double \<Rightarrow> double" \<rightharpoonup> (Eval) "Real.* ((_), (_))"
  | constant "(/) :: double \<Rightarrow> double \<Rightarrow> double" \<rightharpoonup> (Eval) "Real.'/ ((_), (_))"
  | constant "(-) :: double \<Rightarrow> double \<Rightarrow> double" \<rightharpoonup> (Eval) "Real.- ((_), (_))"
  | constant "0 :: double" \<rightharpoonup> (Eval) "0.0"
  | constant "1 :: double" \<rightharpoonup> (Eval) "1.0"
  | constant "(\<le>) :: double \<Rightarrow> double \<Rightarrow> bool" \<rightharpoonup> (Eval) "Real.<= ((_), (_))"
  | constant "(<) :: double \<Rightarrow> double \<Rightarrow> bool" \<rightharpoonup> (Eval) "Real.< ((_), (_))"
  | constant "sqrt_double :: double \<Rightarrow> double" \<rightharpoonup> (Eval) "Math.sqrt"
  | constant "Code_Double.infinity :: double" \<rightharpoonup> (Eval) "Real.posInf"
  | constant "nan :: double" \<rightharpoonup> (Eval) "RealUtil.nan"
  | constant "is_zero :: double \<Rightarrow> bool" \<rightharpoonup> (Eval) "RealUtil.iszero"
  | constant "is_infinite :: double \<Rightarrow> bool" \<rightharpoonup> (Eval) "RealUtil.isinfinite"
  | constant "is_nan :: double \<Rightarrow> bool" \<rightharpoonup> (Eval) "Real.isNan"
  | constant "copysign_double :: double \<Rightarrow> double \<Rightarrow> double" \<rightharpoonup> (Eval) "RealUtil.copysign"
  | constant "compare_double :: double \<Rightarrow> double \<Rightarrow> integer" \<rightharpoonup> (Eval) "RealUtil.compare"
  | constant "double_of_integer :: integer \<Rightarrow> double" \<rightharpoonup> (Eval) "Real.fromInt"
  | constant "integer_of_double :: double \<Rightarrow> integer" \<rightharpoonup> (Eval) "RealUtil.toInt"
  | constant "Code_Evaluation.term_of :: double \<Rightarrow> term" \<rightharpoonup> (Eval) "RealUtil.toTerm"

section \<open>Out-of-Order Traces\<close>

typedef 'a oootrace = "{(complete :: ('a set \<times> nat) list, incomplete :: ('a set \<times> nat option) list).
  (incomplete \<noteq> [] \<longrightarrow> last incomplete \<noteq> ({}, None)) \<and>
  sorted (map snd complete @ map (the o snd) (filter (\<lambda>x. snd x \<noteq> None) incomplete))}"
  by (rule exI[of _ "([], [])"]) auto

setup_lifting type_definition_oootrace

(* wm_pred is the length of the complete part of the trace*)
lift_definition wm_pred :: "'a oootrace \<Rightarrow> nat" is "\<lambda>(complete, _). length complete" .
lift_definition ooolength :: "'a oootrace \<Rightarrow> nat" is
  "\<lambda>(complete, incomplete). length complete + length incomplete" .
lift_definition ooocomplete :: "'a oootrace \<Rightarrow> ('a set \<times> nat) list" is "fst" .
lift_definition oooincomplete :: "'a oootrace \<Rightarrow> ('a set \<times> nat option) list" is "snd" .

lift_definition ooo\<Gamma> :: "'a oootrace \<Rightarrow> nat \<Rightarrow> 'a set" is 
   "\<lambda>(complete, incomplete) i.
    let w = length complete in
    if i < w then fst (complete ! i) else
    let j = i - w in
    if j < length incomplete then fst (incomplete ! j)
    else {}".

lift_definition ooo\<tau> :: "'a oootrace \<Rightarrow> nat \<Rightarrow> nat option" is
   "\<lambda>(complete, incomplete) i.
    let w = length complete in
    if i < w then Some (snd (complete ! i)) else
    let j = i - w in
    if j < length incomplete then snd (incomplete ! j)
    else None" .

lemma safe_approximation_past: "\<tau>L \<le> \<tau>H \<Longrightarrow> a = left I \<Longrightarrow> b = right I \<Longrightarrow> (\<forall>i \<in> {\<tau>L..\<tau>H}. ({\<tau>L + a .. \<tau>L + b} \<inter> {\<tau>H + a .. \<tau>H + b}) \<subseteq> {i + a .. i + b})" by auto


definition enat_sub:: "nat \<Rightarrow> enat \<Rightarrow> nat" where "enat_sub n m = (case m of enat m \<Rightarrow> n - m | \<infinity> \<Rightarrow> 0)"
lemma safe_approximation_future: "\<tau>L \<le> \<tau>H \<Longrightarrow> a = left I \<Longrightarrow> b = right I \<Longrightarrow>
(\<forall>i \<in> {\<tau>L..\<tau>H}. {enat_sub \<tau>L b .. \<tau>L - a} \<inter> {enat_sub \<tau>H b .. \<tau>H - a} \<subseteq> {enat_sub i b .. i - a})"
  unfolding enat_sub_def
  apply (cases "b")
  apply auto
  by (metis diff_le_mono enat.simps(4) max.coboundedI2)

definition embed :: "nat \<Rightarrow> 'a trace \<Rightarrow> 'a trace \<Rightarrow> bool" where
"embed wm s1 s2 = (\<forall>i. \<tau> s1 i = \<tau> s2 i \<and> (if i < wm then \<Gamma> s1 i = \<Gamma> s2 i else \<Gamma> s1 i \<subseteq> \<Gamma> s2 i))"

definition oooembed :: "'a oootrace \<Rightarrow> 'a trace \<Rightarrow> bool" where
"oooembed \<pi> \<sigma> = (\<forall>i. (case ooo\<tau> \<pi> i of None \<Rightarrow> True | Some t \<Rightarrow> t = \<tau> \<sigma> i) \<and> (if i < wm_pred \<pi> then ooo\<Gamma> \<pi> i = \<Gamma> \<sigma> i else ooo\<Gamma> \<pi> i \<subseteq> \<Gamma> \<sigma> i))"

definition ooolower :: "'a oootrace \<Rightarrow> nat \<Rightarrow> nat" where
"ooolower trace tp = Max (insert 0 (Option.these (ooo\<tau> trace ` {x. x \<le> tp})))"

definition oooupper :: "'a oootrace \<Rightarrow> nat \<Rightarrow> enat" where
"oooupper trace tp = Min (insert \<infinity> (enat ` (Option.these (ooo\<tau> trace ` {x. x \<ge> tp \<and> x < ooolength trace }))))"

definition oooTsInterval :: "'a oootrace \<Rightarrow> nat \<Rightarrow> (nat \<times> enat)" where
 "oooTsInterval trace tp = (ooolower trace tp, oooupper trace tp)"

datatype (discs_sels) tra = Pred Formula.name "Formula.trm list"
  | ExtendEq tra nat Formula.trm
  | FilterEq tra bool Formula.trm Formula.trm
  | Union tra tra
  | Join tra tra
  | AntiJoin tra tra
  | Exists tra
  | Since tra \<I> tra
  | Until tra \<I> tra
(*  | Rel bool constant relation \<Rightarrow> True and False*)

fun mfotl_of_tra where
  "mfotl_of_tra (Pred r ts) = Formula.Pred r ts"
| "mfotl_of_tra (ExtendEq \<alpha> x t) = Formula.And (mfotl_of_tra \<alpha>) (Formula.Eq (Formula.Var x) t)"
| "mfotl_of_tra (FilterEq \<alpha> neg t1 t2) = Formula.And (mfotl_of_tra \<alpha>) ((if neg then Formula.Neg else id) (Formula.Eq t1 t2))"
| "mfotl_of_tra (Union \<alpha> \<beta>) = Formula.Or (mfotl_of_tra \<alpha>) (mfotl_of_tra \<beta>)"
| "mfotl_of_tra (Join \<alpha> \<beta>) = Formula.And (mfotl_of_tra \<alpha>) (mfotl_of_tra \<beta>)"
| "mfotl_of_tra (AntiJoin \<alpha> \<beta>) = Formula.And (mfotl_of_tra \<alpha>) (Formula.Neg (mfotl_of_tra \<beta>))"
| "mfotl_of_tra (Exists \<alpha>) = Formula.Exists (mfotl_of_tra \<alpha>)"
| "mfotl_of_tra (Since \<alpha> I \<beta>) = Formula.Since (mfotl_of_tra \<alpha>) I (mfotl_of_tra \<beta>)"
| "mfotl_of_tra (Until \<alpha> I \<beta>) = Formula.Until (mfotl_of_tra \<alpha>) I (mfotl_of_tra \<beta>)"

definition "sane_remdups = rev o remdups o rev"
definition "sane_union l r = rev (List.union r (rev l))"

lemma distinct_sane_remdups[simp]: "distinct (sane_remdups xs)"
  unfolding sane_remdups_def by auto

lemma distinct_sane_union[simp]: "distinct xs \<Longrightarrow> distinct (sane_union xs ys)"
  unfolding sane_union_def by auto

primrec fvi_trm :: "nat \<Rightarrow> Formula.trm \<Rightarrow> nat list" where
  "fvi_trm b (Formula.Var x) = (if b \<le> x then [x - b] else [])"
| "fvi_trm b (Formula.Const _) = []"
| "fvi_trm b (Formula.Plus x y) = sane_union (fvi_trm b x) (fvi_trm b y)"
| "fvi_trm b (Formula.Minus x y) = sane_union (fvi_trm b x) (fvi_trm b y)"
| "fvi_trm b (Formula.UMinus x) = fvi_trm b x"
| "fvi_trm b (Formula.Mult x y) = sane_union (fvi_trm b x) (fvi_trm b y)"
| "fvi_trm b (Formula.Div x y) = sane_union (fvi_trm b x) (fvi_trm b y)"
| "fvi_trm b (Formula.Mod x y) = sane_union (fvi_trm b x) (fvi_trm b y)"
| "fvi_trm b (Formula.F2i x) = fvi_trm b x"
| "fvi_trm b (Formula.I2f x) = fvi_trm b x"

fun fvi_tra :: "nat \<Rightarrow> tra \<Rightarrow> nat list" where
  "fvi_tra i (Pred r ts) = sane_remdups (List.maps (fvi_trm i) ts)"
| "fvi_tra i (ExtendEq \<alpha> x t) = sane_union (fvi_tra i \<alpha>) (sane_union (fvi_trm i (Formula.Var x)) (fvi_trm i t))"
| "fvi_tra i (FilterEq \<alpha> neg t1 t2) = sane_union (sane_union (fvi_tra i \<alpha>) (fvi_trm i t1)) (fvi_trm i t2)"
| "fvi_tra i (Union \<alpha> \<beta>) = sane_union (fvi_tra i \<alpha>) (fvi_tra i \<beta>)"
| "fvi_tra i (Join \<alpha> \<beta>) = sane_union (fvi_tra i \<alpha>) (fvi_tra i \<beta>)"
| "fvi_tra i (AntiJoin \<alpha> \<beta>) = sane_union (fvi_tra i \<alpha>) (fvi_tra i \<beta>)"
| "fvi_tra i (Exists \<alpha>) = fvi_tra (i + 1) \<alpha>"
| "fvi_tra i (Since \<alpha> I \<beta>) = sane_union (fvi_tra i \<alpha>) (fvi_tra i \<beta>)"
| "fvi_tra i (Until \<alpha> I \<beta>) = sane_union (fvi_tra i \<alpha>) (fvi_tra i \<beta>)"

lemma distinct_fvi_tra[simp]: "distinct (fvi_tra i \<alpha>)"
  by (induct \<alpha> arbitrary: i) auto

definition "fv_tra \<alpha> = fvi_tra 0 \<alpha>"
abbreviation "FV_tra \<alpha> \<equiv> set (fv_tra \<alpha>)"

lemma distinct_fv_tra[simp]: "distinct (fv_tra \<alpha>)"
  unfolding fv_tra_def by auto

fun wf_tra where
  "wf_tra (Pred r ts) = (\<forall>t \<in> set ts. Formula.is_Const t \<or> Formula.is_Var t)"
| "wf_tra (ExtendEq \<alpha> x t) = (wf_tra \<alpha> \<and> Formula.fv_trm t \<subseteq> FV_tra \<alpha>)"
| "wf_tra (FilterEq \<alpha> neg t1 t2) = (wf_tra \<alpha> \<and> Formula.fv_trm t1 \<subseteq> FV_tra \<alpha> \<and> Formula.fv_trm t2 \<subseteq> FV_tra \<alpha>)"
| "wf_tra (Union \<alpha> \<beta>) = (wf_tra \<alpha> \<and> wf_tra \<beta> \<and> FV_tra \<alpha> = FV_tra \<beta>)"
| "wf_tra (Join \<alpha> \<beta>) = (wf_tra \<alpha> \<and> wf_tra \<beta>)"
| "wf_tra (AntiJoin \<alpha> \<beta>) = (wf_tra \<alpha> \<and> wf_tra \<beta> \<and> FV_tra \<beta> \<subseteq> FV_tra \<alpha>)"
| "wf_tra (Exists \<alpha>) = wf_tra \<alpha>"
| "wf_tra (Since \<alpha> I \<beta>) = (wf_tra \<alpha> \<and> wf_tra \<beta> \<and> FV_tra \<alpha> \<subseteq> FV_tra \<beta>)"
| "wf_tra (Until \<alpha> I \<beta>) = (wf_tra \<alpha> \<and> wf_tra \<beta> \<and> FV_tra \<alpha> \<subseteq> FV_tra \<beta>)"
(*| "wf_tra (Rel b) = True"*)

lemma set_fvi_trm[simp]: "set (fvi_trm i t) = Formula.fvi_trm i t"
  by (induct t) (auto simp: sane_union_def)

lemma set_fvi_tra[simp]: "set (fvi_tra i \<alpha>) = Formula.fvi i (mfotl_of_tra \<alpha>)"
  by (induct \<alpha> arbitrary: i) (auto simp: sane_remdups_def sane_union_def)

lemma set_fv_tra[simp]: "set (fv_tra \<alpha>) = Formula.fv (mfotl_of_tra \<alpha>)"
  unfolding fv_tra_def by simp

lemma wf_tra_safe_formula: "wf_tra \<alpha> \<Longrightarrow> safe_formula (mfotl_of_tra \<alpha>)"
  by (induct \<alpha>) (auto simp: safe_assignment_def split: trm.splits)

definition "ooosat \<sigma> v i \<alpha> = Formula.sat \<sigma> Map.empty v i (mfotl_of_tra \<alpha>)"

primrec wm where
  "wm \<pi> (Pred _ _) = wm_pred \<pi>"
| "wm \<pi> (ExtendEq \<alpha> _ _) = wm \<pi> \<alpha>"
| "wm \<pi> (FilterEq \<alpha> _ _ _) = wm \<pi> \<alpha>"
| "wm \<pi> (Union \<alpha> \<beta>) = min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)"
| "wm \<pi> (Join \<alpha> \<beta>) = min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)"
| "wm \<pi> (AntiJoin \<alpha> \<beta>) = min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)"
| "wm \<pi> (Exists \<alpha>) = wm \<pi> \<alpha>"
| "wm \<pi> (Since \<alpha> I \<beta>) = min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)"
| "wm \<pi> (Until \<alpha> I \<beta>) = (if wm_pred \<pi> = 0 then 0 else
    Inf ({i. \<exists>\<tau>1. ooo\<tau> \<pi> i = Some \<tau>1 \<and> 
  (\<forall>k \<tau>2. k < wm_pred \<pi> \<and> k \<le> min (wm \<pi> \<alpha>) (wm \<pi> \<beta>) \<and>
   ooo\<tau> \<pi> k = Some \<tau>2 \<longrightarrow> \<tau>1 + right I \<ge> \<tau>2)}))"

lemma nonzero_wm_pred_ooo\<tau>: "i < wm_pred \<pi> \<Longrightarrow> ooo\<tau> \<pi> i \<noteq> None"
  by transfer auto

definition "reindex P xs i = find_index (\<lambda>(x, j). i = j) (filter (P o fst) (zip xs [0 ..< length xs]))"

lemma find_index_map[simp]: "find_index P (map f xs) = find_index (P o f) xs"
  by (induct xs) auto

lemma reindex_Cons: "i \<le> length xs \<Longrightarrow> P ((x # xs) ! i) \<Longrightarrow>
  reindex P (x # xs) i = (if i = 0 then 0 else if P x then Suc (reindex P xs (i - 1)) else reindex P xs (i - 1))"
  by (auto simp: reindex_def upt_conv_Cons gr0_conv_Suc zip_map2 filter_map o_def split_beta
    simp del: upt_Suc simp flip: map_Suc_upt intro!: arg_cong2[where f=find_index])

lemma filter_reindex: "i < length xs \<Longrightarrow> P (xs ! i) \<Longrightarrow> filter P xs ! reindex P xs i = xs ! i"
  by (induct xs arbitrary: i) (auto simp: reindex_Cons)

lemma reindex_le_length: "i < length xs \<Longrightarrow> P (xs ! i) \<Longrightarrow> reindex P xs i < length (filter P xs)"
  by (induct xs arbitrary: i) (auto simp: reindex_Cons)

lemma reindex_mono: "j < length xs \<Longrightarrow> P (xs ! i) \<Longrightarrow> P (xs ! j) \<Longrightarrow> i \<le> j \<Longrightarrow> reindex P xs i \<le> reindex P xs j"
  by (induct xs arbitrary: i j) (auto simp: reindex_Cons)

lemma ooo\<tau>_Some_mono: "ooo\<tau> \<pi> i = Some \<tau>1 \<Longrightarrow> ooo\<tau> \<pi> j = Some \<tau>2 \<Longrightarrow> i \<le> j \<Longrightarrow> \<tau>1 \<le> \<tau>2"
  apply transfer
  apply (auto simp: Let_def sorted_append split: if_splits)
  using sorted_nth_mono apply fastforce
  using sorted_nth_mono apply fastforce
  apply (metis (no_types, opaque_lifting) nth_mem option.sel snd_conv surj_pair)
  apply (auto simp: sorted_iff_nth_mono[of "map (the o snd) _"])
  subgoal for complete incomplete i \<tau>1 j \<tau>2
    apply (drule spec2[of _ "reindex (\<lambda>x. snd x \<noteq> None) incomplete (i - length complete)"
                            "reindex (\<lambda>x. snd x \<noteq> None) incomplete (j - length complete)"])
    apply (auto simp: reindex_mono filter_reindex reindex_le_length)
    done
  done

lemma wm_wm_pred: "wm \<pi> \<alpha> \<le> wm_pred \<pi>"
  apply (induct \<alpha>)
         apply (auto simp: Inf_le_iff)
  apply (rule cInf_lower2[of "wm_pred \<pi> - 1"])
  apply (insert nonzero_wm_pred_ooo\<tau>[of "wm_pred \<pi> - 1" \<pi>])
    apply (auto simp: gr0_conv_Suc less_Suc_eq)
  apply (rotate_tac 4)
  apply (drule ooo\<tau>_Some_mono, assumption)
    apply (auto simp: less_Suc_eq)
  apply (simp add: add_increasing2)
  done

primrec eval_trm :: "_ \<Rightarrow> Formula.trm \<Rightarrow> event_data" where
  "eval_trm v (Formula.Var x) = the (v x)"
| "eval_trm v (Formula.Const x) = x"
| "eval_trm v (Formula.Plus x y) = eval_trm v x + eval_trm v y"
| "eval_trm v (Formula.Minus x y) = eval_trm v x - eval_trm v y"
| "eval_trm v (Formula.UMinus x) = - eval_trm v x"
| "eval_trm v (Formula.Mult x y) = eval_trm v x * eval_trm v y"
| "eval_trm v (Formula.Div x y) = eval_trm v x div eval_trm v y"
| "eval_trm v (Formula.Mod x y) = eval_trm v x mod eval_trm v y"
| "eval_trm v (Formula.F2i x) = EInt (integer_of_event_data (eval_trm v x))"
| "eval_trm v (Formula.I2f x) = EFloat (double_of_event_data (eval_trm v x))"

primrec ooomon :: "(Formula.name \<times> event_data list) oootrace \<Rightarrow> (nat \<rightharpoonup> event_data) \<Rightarrow> nat \<Rightarrow> tra \<Rightarrow> bool" where
  "ooomon \<pi> v i (Pred r ts) = ((r, map (eval_trm v) ts) \<in> ooo\<Gamma> \<pi> i)"
| "ooomon \<pi> v i (ExtendEq \<alpha> x t) = (ooomon \<pi> v i \<alpha> \<and> the (v x) = eval_trm v t)"
| "ooomon \<pi> v i (FilterEq \<alpha> neg t1 t2) = (ooomon \<pi> v i \<alpha> \<and> (if neg then Not else id) (eval_trm v t1 = eval_trm v t2))"
| "ooomon \<pi> v i (Union \<alpha> \<beta>) = (ooomon \<pi> v i \<alpha> \<or> ooomon \<pi> v i \<beta>)"
| "ooomon \<pi> v i (Join \<alpha> \<beta>) = (ooomon \<pi> v i \<alpha> \<and> ooomon \<pi> v i \<beta>)"
| "ooomon \<pi> v i (AntiJoin \<alpha> \<beta>) = (ooomon \<pi> v i \<alpha> \<and> \<not> ooomon \<pi> v i \<beta> \<and> wm \<pi> \<beta> > i)"
| "ooomon \<pi> v i (Exists \<alpha>) = (\<exists>z. ooomon \<pi> (case_nat (Some z) v) i \<alpha>)"
| "ooomon \<pi> v i (Since \<alpha> I \<beta>) = (\<exists>j\<le>i. 
(\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow> ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem(\<tau> - \<tau>') I) \<and>
 ooomon \<pi> v j \<beta> \<and> (\<forall>k \<in> {j <.. i}. ooomon \<pi> v k \<alpha>))"
| "ooomon \<pi> v i (Until \<alpha> I \<beta>) = (\<exists>j\<ge>i. 
(\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow> ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem(\<tau>' - \<tau>) I) \<and>
 ooomon \<pi> v j \<beta> \<and> (\<forall>k \<in> {i ..< j}. ooomon \<pi> v k \<alpha>))"

inductive pos_formula where
  "pos_formula (Pred r ts)"
| "pos_formula \<alpha> \<Longrightarrow> pos_formula (ExtendEq \<alpha> x t)"
| "pos_formula \<alpha> \<Longrightarrow> pos_formula (FilterEq \<alpha> neg t1 t2)"
| "pos_formula \<alpha> \<Longrightarrow> pos_formula \<beta> \<Longrightarrow> pos_formula (Union \<alpha> \<beta>)"
| "pos_formula \<alpha> \<Longrightarrow> pos_formula \<beta> \<Longrightarrow> pos_formula (Join \<alpha> \<beta>)"
| "pos_formula \<alpha> \<Longrightarrow> pos_formula (Exists \<alpha>)"
| "pos_formula \<alpha> \<Longrightarrow> pos_formula \<beta> \<Longrightarrow> pos_formula (Since \<alpha> I \<beta>)"
| "pos_formula \<alpha> \<Longrightarrow> pos_formula \<beta> \<Longrightarrow> pos_formula (Until \<alpha> I \<beta>)"

lemma ooo\<Gamma>_ooolength: "i \<ge> ooolength \<pi> \<Longrightarrow> ooo\<Gamma> \<pi> i = {}"
  by (transfer) (auto simp: Let_def split: if_splits)
lemma ooo\<tau>_ooolength: "i \<ge> ooolength \<pi> \<Longrightarrow> ooo\<tau> \<pi> i = None"
  by (transfer) (auto simp: Let_def split: if_splits)
lemma last_nontrivial:
  "ooolength \<pi> = Suc n \<Longrightarrow> ooo\<Gamma> \<pi> n = {} \<Longrightarrow> ooo\<tau> \<pi> n = None \<Longrightarrow> False"
  apply (transfer)
  apply (auto simp: Let_def last_conv_nth split: if_splits)
  apply (metis Suc_diff_diff add_diff_cancel_left' diff_zero
      surjective_pairing)
  apply simp
  done

lemma ooolength_cong: "\<forall>i. ooo\<Gamma> \<pi> i = ooo\<Gamma> \<pi>' i \<Longrightarrow> \<forall>i. ooo\<tau> \<pi> i = ooo\<tau> \<pi>' i \<Longrightarrow> ooolength \<pi> = ooolength \<pi>'"
  apply (rule linorder_cases[rotated], assumption)
   apply (rule FalseE)
   apply (drule spec[of _ "ooolength \<pi> - 1"])+
  apply (cases "ooolength \<pi>")
     apply (auto simp: ooo\<Gamma>_ooolength ooo\<tau>_ooolength dest:last_nontrivial) [2]
   apply (rule FalseE)
   apply (drule spec[of _ "ooolength \<pi>' - 1"])+
  apply (cases "ooolength \<pi>'")
     apply (auto simp: ooo\<Gamma>_ooolength ooo\<tau>_ooolength dest:last_nontrivial) [2]
  done
lemma oooupper_cong: "\<forall>i. ooo\<Gamma> \<pi> i = ooo\<Gamma> \<pi>' i \<Longrightarrow> \<forall>i. ooo\<tau> \<pi> i = ooo\<tau> \<pi>' i \<Longrightarrow> oooupper \<pi> i = oooupper \<pi>' i"
  unfolding oooupper_def
  by (auto simp: ooolength_cong[of \<pi> \<pi>'])
lemma ooolower_cong: "\<forall>i. ooo\<Gamma> \<pi> i = ooo\<Gamma> \<pi>' i \<Longrightarrow> \<forall>i. ooo\<tau> \<pi> i = ooo\<tau> \<pi>' i \<Longrightarrow> ooolower \<pi> i = ooolower \<pi>' i"
  unfolding ooolower_def
  by (auto simp: ooolength_cong[of \<pi> \<pi>'])

lemma ooomon_pos_formula_cong: 
  "pos_formula \<alpha> \<Longrightarrow> \<forall>i. ooo\<Gamma> \<pi> i = ooo\<Gamma> \<pi>' i \<Longrightarrow> \<forall>i. ooo\<tau> \<pi> i = ooo\<tau> \<pi>' i \<Longrightarrow>
  ooomon \<pi> v i \<alpha> = ooomon \<pi>' v i \<alpha>"
  by (induct \<alpha> arbitrary: v i pred: pos_formula)
    (simp_all add: oooupper_cong[of \<pi> \<pi>'] ooolower_cong[of \<pi> \<pi>'])

lift_definition ooono_progress :: "'a oootrace \<Rightarrow> 'a oootrace" is
  "\<lambda>(complete, incomplete). ([], map (apsnd Some) complete @ incomplete)"
  by (auto simp: last_map apsnd_def map_prod_def split_beta comp_def last_append)

lemma ooomon_pos_formula_ooono_progress:
  "pos_formula \<alpha> \<Longrightarrow> ooomon (ooono_progress \<pi>) v i \<alpha> = ooomon \<pi> v i \<alpha>"
  apply (erule ooomon_pos_formula_cong)
  subgoal by transfer (auto simp: Let_def nth_append split: if_splits)
  subgoal by transfer (auto simp: Let_def nth_append split: if_splits)
  done


definition "oooverdicts \<pi> \<alpha> = {(map (the o v) (fv_tra \<alpha>), i) | v i. ooomon \<pi> v i \<alpha> \<and> FV_tra \<alpha> \<subseteq> dom v}"

lemma ooo\<Gamma>_oooembed: "x \<in> ooo\<Gamma> \<pi> i \<Longrightarrow> oooembed \<pi> \<sigma> \<Longrightarrow> x \<in> \<Gamma> \<sigma> i"
  unfolding oooembed_def ooo\<Gamma>_def
  by (auto split: if_splits)

lemma wm_pred_oooembed_ooo\<Gamma>: "i < wm_pred \<pi> \<Longrightarrow> x \<in> \<Gamma> \<sigma> i \<Longrightarrow> oooembed \<pi> \<sigma> \<Longrightarrow> x \<in> ooo\<Gamma> \<pi> i"
  unfolding oooembed_def ooo\<Gamma>_def
  by (auto split: if_splits)

lemma ooo\<tau>_oooembed: "ooo\<tau> \<pi> i = Some t \<Longrightarrow> oooembed \<pi> \<sigma> \<Longrightarrow> \<tau> \<sigma> i = t"
  unfolding oooembed_def
  by (auto split: if_splits option.splits)

lemma enat_flip: "y \<le> x \<Longrightarrow> enat (x - y) \<le> e \<longleftrightarrow> enat x \<le> enat y + e"
  by (metis enat.simps(3) enat_add_left_cancel_le le_add_diff_inverse plus_enat_simps(1))

lemma oooupper_ge_\<tau>:  "oooembed \<pi> \<sigma> \<Longrightarrow> oooupper \<pi> i \<ge> \<tau> \<sigma> i"
  unfolding oooupper_def oooembed_def Option.these_def
  by (fastforce split: option.splits intro!: Min.boundedI)

lemma ooolower_le_\<tau>: "oooembed \<pi> \<sigma> \<Longrightarrow> ooolower \<pi> i \<le> \<tau> \<sigma> i"
  unfolding ooolower_def oooembed_def Option.these_def
  by (fastforce split: option.splits intro!: Max.boundedI)

lemma ooo\<tau>_Some_le_ooolength: "ooo\<tau> \<pi> i = Some y \<Longrightarrow> i < ooolength \<pi>" 
  by(transfer)(auto simp: Let_def split: if_splits)

lemma ooo\<tau>_Some_eq_oooupper: "ooo\<tau> \<pi> i = Some y \<Longrightarrow> oooupper \<pi> i = enat y" 
   unfolding oooupper_def Option.these_def
   by(auto 0 4 simp add: image_image image_iff intro!: ooo\<tau>_Some_le_ooolength
       Min_eq_iff[THEN iffD2] finite_surj[where A="{0 ..< ooolength \<pi>}" and f="ooo\<tau> \<pi>"]
     dest: ooo\<tau>_Some_mono sym)

lemma ooo\<tau>_Some_eq_ooolower : "ooo\<tau> \<pi> i = Some y \<Longrightarrow> ooolower \<pi> i = y" 
  unfolding ooolower_def Option.these_def
  by (auto simp add: Max_eq_iff image_iff dest: ooo\<tau>_Some_mono[OF sym])

lemma eval_trm_alt: 
  "\<forall>x \<in> fv_trm t. v x = Some (w ! x) \<Longrightarrow> eval_trm v t = Formula.eval_trm w t"
  by (induct t) auto

lemma le_wm_ooomon_ooosat:
  "oooembed \<pi> \<sigma> \<Longrightarrow> i < wm \<pi> \<alpha> \<Longrightarrow> \<forall>x \<in> Formula.fv (mfotl_of_tra \<alpha>). v x = Some (w ! x) \<Longrightarrow> ooomon \<pi> v i \<alpha> = ooosat \<sigma> w i \<alpha>"
proof (induct \<alpha> arbitrary: i v w)
  case (Pred p ts)
  then show ?case
    by (auto simp: ooosat_def eval_trm_alt[of _ v w] elim!: ooo\<Gamma>_oooembed[rotated]
      wm_pred_oooembed_ooo\<Gamma>[rotated 2]
      map_cong[THEN arg_cong[where f = "\<lambda>x. (p, x) \<in> _"], THEN iffD1, rotated -1])
next
  case (ExtendEq \<alpha> x t)
  then show ?case
    by (auto simp: ooosat_def eval_trm_alt[of _ v w])
next
  case (FilterEq \<alpha> b t1 t2)
  then show ?case 
    by (auto simp: ooosat_def eval_trm_alt[of _ v w])
next
  case (Exists \<alpha>)
  from Exists(2-) show ?case
    unfolding ooosat_def ooomon.simps Formula.sat.simps mfotl_of_tra.simps
    by (intro ex_cong1 Exists(1)[unfolded ooosat_def])
      (auto simp: Ball_def fvi_Suc split: nat.splits)
next
  case (Since \<alpha> I \<beta>)
  show ?case
    unfolding ooosat_def ooomon.simps wm.simps sat.simps mfotl_of_tra.simps
  proof (intro ex_cong, goal_cases eq)
    case (eq j)
    with Since(4)
    have "i < wm_pred \<pi>" "j < wm_pred \<pi>" "i < wm \<pi> \<alpha>" "i < wm \<pi> \<beta>" "j < wm \<pi> \<alpha>" "j < wm \<pi> \<beta>"
      unfolding wm.simps
      by (auto elim!: order.strict_trans2 order.strict_trans1 intro: wm_wm_pred)
    with Since(1-3,5) show ?case
      apply(auto simp: ooosat_def ooolower_le_\<tau>  oooupper_ge_\<tau> ooo\<tau>_Some_eq_ooolower ooo\<tau>_Some_eq_oooupper ooo\<tau>_oooembed ball_Un dest!: nonzero_wm_pred_ooo\<tau>)
      subgoal by blast
      subgoal
        by (smt (verit, del_insts) greaterThanAtMost_iff le_neq_implies_less nat_le_linear order.asym order.trans)
      subgoal by blast
      subgoal
        by (smt (verit, del_insts) greaterThanAtMost_iff le_neq_implies_less nat_le_linear order.asym order.trans)
      done
  qed
next
  case (Until \<alpha> I \<beta>)
  show ?case
    unfolding ooosat_def ooomon.simps wm.simps sat.simps mfotl_of_tra.simps
  proof (intro ex_cong, goal_cases eq)
    case (eq j)
    with Until(4)
    have "i < wm_pred \<pi>"
      by (auto elim!: order.strict_trans2 intro: wm_wm_pred simp del: wm.simps)
    then obtain \<tau>1 where \<tau>1: "ooo\<tau> \<pi> i = Some \<tau>1"
      using nonzero_wm_pred_ooo\<tau> by auto
    moreover
    { fix k
      assume "\<tau> \<sigma> k \<le> \<tau> \<sigma> i + right I"
      with Until(4) have "k < wm \<pi> \<alpha> \<and> k < wm \<pi> \<beta>"
        apply (simp add: less_eq_Suc_le[of i] split: if_splits)
        apply (subst (asm) le_cInf_iff)
          apply simp
          apply (rule exI[of _ "wm_pred \<pi> - 1"])
        using nonzero_wm_pred_ooo\<tau>[of "wm_pred \<pi> - 1" "\<pi>"]
          apply simp
          apply (erule exE)
          apply (rule exI)
          apply (rule conjI)
           apply assumption
          apply (rule allI impI)+
          apply (cases "wm_pred \<pi>")
           apply (simp_all add: less_Suc_eq_le)
         apply (metis (mono_tags, lifting) add_increasing2 enat_ord_simps(1) ooo\<tau>_Some_mono zero_le)
        apply (drule spec[of _ "i"])
        apply (auto simp: \<tau>1)
         apply (metis (no_types) Until(3) \<tau>_mono calculation enat_ord_simps(1) leI ooo\<tau>_oooembed order.trans)+
        done
    } note * = this
    show ?case
    proof (cases "ooo\<tau> \<pi> j")
      case None
      with *[of j] Until(1-3) \<tau>1 eq show ?thesis
        unfolding ooosat_def
        apply (auto simp add: ooo\<tau>_Some_eq_oooupper ooo\<tau>_Some_eq_ooolower ooo\<tau>_oooembed enat_flip ooo\<tau>_Some_mono ooolower_le_\<tau> oooupper_ge_\<tau>)
        apply (smt (verit, ccfv_SIG) \<tau>_mono enat_flip linorder_not_less nonzero_wm_pred_ooo\<tau> ooo\<tau>_oooembed ooolower_le_\<tau> oooupper_ge_\<tau> order.strict_trans1 wm_wm_pred)
        apply (metis \<tau>_mono enat_flip eq nonzero_wm_pred_ooo\<tau> ooo\<tau>_oooembed ooolower_le_\<tau> oooupper_ge_\<tau> order_less_le_trans wm_wm_pred)
        apply (metis \<tau>_mono enat_flip nonzero_wm_pred_ooo\<tau> ooo\<tau>_oooembed order_less_le_trans wm_wm_pred)
        apply (metis \<tau>_mono enat_flip nonzero_wm_pred_ooo\<tau> ooo\<tau>_oooembed order_less_le_trans wm_wm_pred)
        apply (metis \<tau>_mono enat_flip nonzero_wm_pred_ooo\<tau> ooo\<tau>_oooembed order_less_le_trans wm_wm_pred)
        apply (metis \<tau>_mono enat_flip eq nonzero_wm_pred_ooo\<tau> ooo\<tau>_oooembed order_less_le_trans wm_wm_pred)
       done
    next
      case (Some \<tau>2)
      with * Until(1-3, 5) \<tau>1 eq show ?thesis
        apply(auto simp: ooosat_def ooolower_le_\<tau>  oooupper_ge_\<tau> ooo\<tau>_Some_eq_ooolower ooo\<tau>_Some_eq_oooupper ooo\<tau>_oooembed ball_Un enat_flip ooo\<tau>_Some_mono dest!: nonzero_wm_pred_ooo\<tau>)
        using ooo\<tau>_oooembed apply blast
        apply (smt (verit, best) atLeastLessThan_iff less_or_eq_imp_le ooo\<tau>_oooembed order_less_le_trans)
        using ooo\<tau>_oooembed apply blast
        apply (smt (verit, ccfv_SIG) atLeastLessThan_iff dual_order.strict_trans ooo\<tau>_oooembed)
       done
    qed
  qed
qed (auto 6 0 simp: ooosat_def ooo\<Gamma>_oooembed ooo\<tau>_oooembed ball_Un
  wm_pred_oooembed_ooo\<Gamma> nonzero_wm_pred_ooo\<tau> split: if_splits cong: if_cong)

lemma ooomon_sound: "ooomon \<pi> v i \<alpha> \<Longrightarrow> oooembed \<pi> \<sigma> \<Longrightarrow> \<forall>x \<in> Formula.fv (mfotl_of_tra \<alpha>). v x = Some (w ! x) \<Longrightarrow> ooosat \<sigma> w i \<alpha>"
proof (induct \<alpha> arbitrary: v w i)
  case (Pred p ts)
  then show ?case
    by (auto simp: ooosat_def eval_trm_alt[of _ v w] elim!: ooo\<Gamma>_oooembed[rotated]
      wm_pred_oooembed_ooo\<Gamma>[rotated 2]
      map_cong[THEN arg_cong[where f = "\<lambda>x. (p, x) \<in> _"], THEN iffD1, rotated -1])
next
  case (ExtendEq \<alpha> x t)
  then show ?case
    by (auto simp: ooosat_def eval_trm_alt[of _ v w])
next
  case (FilterEq \<alpha> b t1 t2)
  then show ?case
    by (auto simp: ooosat_def eval_trm_alt[of _ v w])
next
  case (AntiJoin \<alpha> \<beta>)
  from AntiJoin(1,2)[of v i w] AntiJoin(3-) le_wm_ooomon_ooosat[of \<pi> \<sigma> i \<beta> v w] show ?case
    by (auto simp: ball_Un ooosat_def)
next
  case (Exists \<alpha>)
  from Exists(2-) show ?case
    unfolding ooosat_def ooomon.simps Formula.sat.simps mfotl_of_tra.simps
    by (elim ex_forward Exists(1)[unfolded ooosat_def])
      (auto simp: Ball_def fvi_Suc split: nat.splits)
next
  case (Since \<alpha> I \<beta>)
  from Since(1,2)[of v _ w] Since(3-) show ?case
    by (auto simp: ooosat_def ooo\<Gamma>_oooembed ooo\<tau>_oooembed le_wm_ooomon_ooosat ooolower_le_\<tau> oooupper_ge_\<tau> ball_Un)
next
  case (Until \<alpha> I \<beta>)
  from Until(1,2)[of v _ w] Until(3-) show ?case
    by (auto simp: ooosat_def ooo\<Gamma>_oooembed ooo\<tau>_oooembed le_wm_ooomon_ooosat ooolower_le_\<tau> oooupper_ge_\<tau> ball_Un)
qed (auto simp: ooosat_def)

codatatype ('i, 'o) op = Op (step: "'i \<Rightarrow> 'o list \<times> ('i, 'o) op")

definition "steps op is = fold (\<lambda>i (vs, op). let (vs', op') = step op i in (vs @ vs', op')) is ([], op)"

datatype ('k, 'a) input = Val (inp: 'k) (tp_of: tp) "'a list" | Adv (inp: 'k) (tp_of: tp) | is_TS: TS (tp_of: tp) ts
datatype 'a pinput = Val Formula.name (tp_of: tp) "'a list" | Adv (tp_of: tp) | is_TS: TS (tp_of: tp) ts
datatype 'a "output" = Val (tp_of: tp) "'a list" | Adv (tp_of: tp)

fun valid_pinput where
  "valid_pinput (pinput.Val p i v) \<pi> = (i \<ge> wm_pred \<pi> \<and> (p, v) \<notin> ooo\<Gamma> \<pi> i)"
| "valid_pinput (pinput.Adv i) \<pi> = (i > wm_pred \<pi> \<and> i < ooolength \<pi> \<and> (\<forall>k \<in> {wm_pred \<pi> ..< i}. ooo\<tau> \<pi> k \<noteq> None))"
| "valid_pinput (pinput.TS i t) \<pi> = (i \<ge> wm_pred \<pi> \<and> (case ooo\<tau> \<pi> i of None \<Rightarrow> ooolower \<pi> i \<le> t \<and> t \<le> oooupper \<pi> i | Some u \<Rightarrow> t = u))"

definition "safe_list_update xs i f =
  (if i < length xs then xs[i := f (xs ! i)] else (xs @ replicate (i - length xs) ({}, None)) @ [f ({}, None)])"

(*
lift_definition oooadd :: "Formula.name \<Rightarrow> tp \<Rightarrow> 'a list \<Rightarrow> (Formula.name \<times> 'a list) oootrace \<Rightarrow> (Formula.name \<times> 'a list) oootrace" is
  "\<lambda>p i v (complete, incomplete). (complete, safe_list_update incomplete (i - length complete) (map_prod (insert (p, v)) id))"
  apply (auto simp: safe_list_update_def sorted_append map_prod_def split_beta map_filter_alt split: if_splits)
  sledgehammer
   apply (metis (no_types, lifting) ext list_update_id comp_def map_update snd_conv)
  apply (smt (verit, best) Int_Collect List.list_update_id insert_iff
      option.sel set_update_memI set_update_subset_insert snd_conv
      subsetD)
  done
*)

lemma map_filter_list_update: "i < length xs \<Longrightarrow> g x = g (xs ! i) \<Longrightarrow> P x = P (xs ! i) \<Longrightarrow> map g (filter P (list_update xs i x)) = map g (filter P xs)"
  by (induct xs arbitrary: i) (auto simp: nth_Cons' split: if_splits nat.splits)

lift_definition extend_pinput :: "'a pinput \<Rightarrow> (Formula.name \<times> 'a list) oootrace \<Rightarrow> (Formula.name \<times> 'a list) oootrace option" is
  "\<lambda>input (complete, incomplete). if valid_pinput input (Abs_oootrace (complete, incomplete)) then Some (let j = pinput.tp_of input - length complete in case input of
    pinput.Val p i v \<Rightarrow> (complete, safe_list_update incomplete j (map_prod (insert (p, v)) id))
  | pinput.Adv i \<Rightarrow> (complete @ map (map_prod id the) (take j incomplete), drop j incomplete)
  | pinput.TS i t \<Rightarrow> (complete, safe_list_update incomplete j (map_prod id (case_option (Some t) Some)))) else None"
  subgoal for input \<pi>
    apply (cases input; cases \<pi>; hypsubst_thin)
      apply (simp_all add: Let_def)
    subgoal for p i v
      apply (auto simp: Let_def safe_list_update_def map_filter_list_update)
      apply (metis (no_types, lifting) fst_conv insert_not_empty last_list_update map_prod_simp prod.collapse)
      done
    subgoal for i complete incomplete
      apply (auto simp: Let_def eq_onp_def wm_pred.abs_eq ooo\<tau>.abs_eq ooolength.abs_eq)
        apply (subst (asm) append_take_drop_id[symmetric, of incomplete "i - length complete"])
        apply (unfold filter_append)
        apply (subgoal_tac "filter (\<lambda>x. \<exists>y. snd x = Some y) (take (i - length complete) incomplete) = take (i - length complete) incomplete")
         apply simp
        apply (auto simp: filter_id_conv in_set_conv_nth split: if_splits)
        subgoal for _ _ j
          apply (drule bspec[where x = "j + length complete"])
           apply auto
        done
      done
    subgoal for i t complete incomplete
      unfolding ooolower_def oooupper_def
      apply (auto simp: Let_def safe_list_update_def map_filter_list_update eq_onp_def wm_pred.abs_eq ooo\<tau>.abs_eq ooolength.abs_eq split: option.splits)
      subgoal
        apply(auto simp add: Option.these_def sorted_append in_set_conv_nth)
        by (metis (no_types, lifting) Collect_conj_eq dual_order.strict_trans imageI less_le_not_le mem_Collect_eq nat_le_linear option.sel snd_conv)
       subgoal
        apply(auto simp add: Option.these_def sorted_append in_set_conv_nth)
        by (metis (no_types, lifting) Collect_conj_eq dual_order.strict_trans imageI less_le_not_le mem_Collect_eq nat_le_linear option.sel snd_conv)
      subgoal
        by (smt (verit, del_insts) id_apply last_conv_nth last_list_update map_prod_simp prod.collapse snd_conv)
      subgoal 
        apply(auto simp add: sorted_append)
        subgoal
          apply (subst upd_conv_take_nth_drop; simp)
          apply (rotate_tac -2)
          apply (subst (asm) id_take_nth_drop[of "i - length complete" incomplete]; simp)
          apply (auto simp: Option.these_def sorted_append in_set_conv_nth)
          subgoal premises prems for V j u
            using prems(7)[rule_format, of "Some u"] prems(1-5,8-)
            apply (auto simp: image_iff)
            apply (drule meta_mp)
             apply (rule bexI[where x="Suc (i + j)"])
              apply auto
            apply (metis Suc_diff_le leI snd_conv trans_le_add1)
            done
          subgoal premises prems for V j u
            using prems(6)[rule_format, of "Some u"] prems(1-5,8-)
            apply (auto simp: image_iff)
            apply (drule meta_mp)
             apply (rule disjI2)
             apply (rule bexI[where x="j + length complete"])
              apply auto
            done
          subgoal premises prems for V j u V' j' u'
            using prems(11)[rule_format, of V "Some u" V' "Some u'"] prems(1-5,8-10,12-)
            apply (auto simp: image_iff)
            apply (drule meta_mp)
             apply (rule exI[where x=j]; simp)
            apply (erule meta_mp)
            apply (rule exI[where x=j']; simp)
            done
          done
        apply (auto simp: in_set_conv_nth nth_list_update_alt map_prod_def Option.these_def split: if_splits option.splits prod.splits)
        subgoal premises prems for V u V' j
          using prems(6)[rule_format, of "Some u"] prems(1-5,8-)
          apply (auto simp: image_iff)
          apply (metis (no_types, lifting) Int_Collect linorder_not_less mem_Collect_eq nat_le_linear order_le_less_trans split_pairs)
          done
        subgoal premises prems for V u V' u' j' j
          using prems(1-6,9-10,12-13) prems(11)[rule_format, of "(V, u)" V' "Some u'"]
          apply (auto simp: in_set_conv_nth)
          done
        subgoal premises prems for V u V' u' j' j
          using prems(1-6,9-10,12-13) prems(11)[rule_format, of "(V, u)" V' "Some u'"]
          apply (auto simp: in_set_conv_nth)
          done
        done
      subgoal
        apply (auto simp: sorted_append Option.these_def image_iff in_set_conv_nth)
        subgoal premises prems for V j u
          using prems(1-4,7-) prems(5)[rule_format, of "Some u"]
          apply (auto)
          apply (erule meta_mp)
          apply (rule disjI2)
          apply (rule bexI[where x = "j + length complete"])
           apply auto
          done
        subgoal premises prems for V u j
          using prems(1-4,7-) prems(5)[rule_format, of "Some u"]
          apply (auto)
          apply (erule meta_mp)
          apply (rule disjI1)
          apply (rule bexI[where x = "j"])
           apply auto
          done
        subgoal premises prems for V u V' j' u' j
          using prems(1-4,7,8,10-) prems(9)[rule_format, of "(V, u)" V' "Some u'"]
          apply (auto simp: in_set_conv_nth)
          done
        done
      subgoal
        by (metis (no_types, lifting) List.list_update_id id_apply map_prod_simp option.simps(5) prod.collapse)
      subgoal
        apply (auto simp: sorted_append Option.these_def image_iff in_set_conv_nth)
        subgoal premises prems for V j u
          using prems(1-4,7-) prems(5)[rule_format, of "Some u"]
          apply (auto)
          apply (erule meta_mp)
          apply (rule disjI2)
          apply (rule bexI[where x = "j + length complete"])
           apply auto
          done
        subgoal premises prems for V u j
          using prems(1-4,7-) prems(5)[rule_format, of "Some u"]
          apply (auto)
          apply (erule meta_mp)
          apply (rule disjI1)
          apply (rule bexI[where x = "j"])
           apply auto
          done
        subgoal premises prems for V u V' j' u' j
          using prems(1-4,7,8,10-) prems(9)[rule_format, of "(V, u)" V' "Some u'"]
          apply (auto simp: in_set_conv_nth)
          done
        done
      done
    done
  done

fun oi where
  "oi k (output.Val i v) = input.Val k i v"
| "oi k (output.Adv i) = input.Adv k i"

fun ii where
  "ii (pinput.TS i t) = [input.TS i t]"
| "ii _ = []"

type_synonym 'a poperator = "('a pinput, 'a output) op"
type_synonym ('k, 'a) operator = "(('k, 'a) input, 'a output) op"
type_synonym 'a unary_operator = "((1, 'a) input, 'a output) op"
type_synonym 'a binary_operator = "((2, 'a) input, 'a output) op"

primcorec comp_op :: "('k :: enum \<Rightarrow> 'a poperator) \<Rightarrow> ('k, 'a) operator \<Rightarrow> 'a poperator" where
  "comp_op ops op = Op (\<lambda>input. let (vsi, opi) = steps op (ii input);
     (vs, ops', op') = fold (\<lambda>k (vs, ops, op).
     let (vsk, opk) = step (ops k) input;
         (vs', op') = steps op (map (oi k) vsk)
     in (vs @ vs', ops(k := opk), op')) Enum.enum (vsi, ops, opi)
     in (vs, comp_op ops' op'))"

abbreviation match where
  "match ts v \<equiv> (case Monitor.match ts v of None \<Rightarrow> [] | Some f \<Rightarrow> [map (the o f) (fv_tra (Pred STR '''' ts))])"

primcorec pred_op where
  "pred_op p ts = Op (\<lambda>input. case input of
     pinput.Val q i v \<Rightarrow> (if p = q then map (output.Val i) (match ts v) else [], pred_op p ts)
   | pinput.Adv i \<Rightarrow> ([output.Adv i], pred_op p ts)
   | pinput.TS i t \<Rightarrow> ([], pred_op p ts))"

definition binary_frontier :: "(2 \<times> tp) option \<Rightarrow> 2 \<Rightarrow> tp \<Rightarrow> tp option \<times> (2 \<times> tp) option" where
  "binary_frontier f k i = (case f of
       None \<Rightarrow> (None, (Some (k, i)))
     | Some (l, j) \<Rightarrow> if k = l then (None, (Some (k, max i j)))
        else if i < j then (Some i, (Some (l, j)))
        else if j < i then (Some j, (Some (k, i)))
        else (Some i, None))"

definition clean_up_buffer :: "(tp \<rightharpoonup> 'a) \<Rightarrow> tp \<Rightarrow> (tp \<rightharpoonup> 'a)" where 
 "clean_up_buffer buf frontier = fold (\<lambda>k buf. buf(k := None)) [0 ..< frontier] buf"

definition clean_up_buffer2 :: "(2 \<Rightarrow> (tp \<rightharpoonup> 'a list list)) \<Rightarrow> (2 \<Rightarrow> nat) \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> 'a list list))" where
 "clean_up_buffer2 buf frontier k = clean_up_buffer (buf k) (frontier k)"

lemma clean_up_buffer_Some_alt[simp]: "clean_up_buffer buf i j = Some a \<longleftrightarrow> (buf j = Some a \<and> j \<ge> i)"
  unfolding clean_up_buffer_def
  by (induct i) auto

lemma clean_up_buffer_None_alt[simp]: "clean_up_buffer buf i j = None \<longleftrightarrow> (buf j = None \<or> j < i)"
  unfolding clean_up_buffer_def
  by (induct i) auto

lemma clean_up_buffer2_Some_alt[simp]: "clean_up_buffer2 buf i k j = Some a \<longleftrightarrow> (buf k j = Some a \<and> j \<ge> i k)"
  unfolding clean_up_buffer2_def
  by auto

lemma clean_up_buffer2_None_alt[simp]: "clean_up_buffer2 buf i k j = None \<longleftrightarrow> (buf k j = None \<or> j < i k)"
  unfolding clean_up_buffer2_def
  by auto

primcorec union_op :: "(2 \<times> tp) option \<Rightarrow> (tp \<rightharpoonup> 'a list list) \<Rightarrow> 'a binary_operator" where
  "union_op f X = Op (\<lambda>i. case i of
     input.Val _ i v \<Rightarrow> (if v \<in> (case X i of Some X \<Rightarrow> set X | None \<Rightarrow> {})
       then [] else [output.Val i v], union_op f (X(i \<mapsto> (case X i of Some X \<Rightarrow> List.insert v X | None \<Rightarrow> [v]))))
   | input.Adv k i \<Rightarrow> let (adv, f') = binary_frontier f k i in
       (case adv of Some i \<Rightarrow> [output.Adv i] | _ \<Rightarrow> [], union_op f' (clean_up_buffer X i))
   | input.TS i t \<Rightarrow> ([], union_op f X))"

primrec these :: "'a option list \<Rightarrow> 'a list" where
"these [] = []" |
"these (x # xs) = (case x of None \<Rightarrow> these xs | Some y \<Rightarrow> y # these xs)"

lemma set_these[simp]: "set (these xs) = Option.these (set xs)"
  by (induct xs) (auto split: option.splits)

fun join_keys where "join_keys kvs (x, c) s = (case_option None (\<lambda>v.
            case kvs x of None \<Rightarrow> Some (c # v) | Some d \<Rightarrow> if c = d then Some v else None) s)"

definition join_tuple :: "nat list \<Rightarrow> 'a list \<Rightarrow> nat list \<Rightarrow> 'a list \<Rightarrow> 'a list option" where
  "join_tuple a1 v1 a2 v2 =
     (let kvs = map_of (filter (\<lambda>(x, v). x \<in> set a2) (zip a1 v1));
          rhs = fold (join_keys kvs) (zip a2 v2) (Some [])
     in map_option (\<lambda>v. v1 @ rev v) rhs)"
  

value "join_tuple [2,3] [2, 3] ([]::nat list) ([]::nat list) "
value "join_tuple [1,2] [''a'', ''b''] [2,3] [''b'', ''c'']"
value "join_tuple [2,3] [''b'', ''c''] [1,2] [''a'', ''b'']"

(* join with buffer lhs and rhs *)
definition join_with_buffer_lhs :: "nat list \<Rightarrow> 'a list list \<Rightarrow> nat list \<Rightarrow> 'a list \<Rightarrow> 'a list list" where 
  "join_with_buffer_lhs a1 vs a2 v2 = these (map (\<lambda>v1. join_tuple a1 v1 a2 v2) vs)"

definition join_with_buffer_rhs :: "nat list \<Rightarrow> 'a list \<Rightarrow> nat list \<Rightarrow> 'a list list \<Rightarrow> 'a list list" where 
  "join_with_buffer_rhs a1 v1 a2 vs = these (map (\<lambda>v2. join_tuple a1 v1 a2 v2) vs)"

definition add_to_buf :: "2 \<Rightarrow> tp \<Rightarrow> 'a list \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> 'a list list)) \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> 'a list list))" where
 "add_to_buf k i v buf = buf(k := (case buf k i of None \<Rightarrow> (buf k)(i \<mapsto> [v]) | Some y \<Rightarrow> (buf k)(i \<mapsto> List.insert v y)))"

value "let state = add_to_buf 2 1 [(1::nat)] (\<lambda>_. Map.empty); state' = add_to_buf 2 1 [(2::nat)] state;
           state'' = add_to_buf 2 1 [(1::nat)] state' in case (state'' 2) 1  of None \<Rightarrow> [] | Some x \<Rightarrow> x"

definition get_buf_epoch :: "2 \<Rightarrow> tp \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> 'a list list)) \<Rightarrow> 'a list list" where
 "get_buf_epoch k i buf = (case buf k i of None \<Rightarrow> [] | Some y \<Rightarrow> y)"

definition deduplication :: "tp \<Rightarrow> 'a list list \<Rightarrow> (tp \<rightharpoonup> 'a list set) \<Rightarrow> 'a list list \<times> (tp \<rightharpoonup> 'a list set)" where
 "deduplication i vs dedup = 
  (let res = (case dedup i of None \<Rightarrow> vs | Some y \<Rightarrow> filter (\<lambda>x. x \<notin> y) vs)
   in (res, dedup(i \<mapsto> (case dedup i of None \<Rightarrow> set res | Some y \<Rightarrow> set res \<union> y))))"                                          

primcorec join_op :: "(2 \<Rightarrow> tp) \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> 'a list list)) \<Rightarrow> 'a binary_operator" where
  "join_op f attrs bufs = Op (\<lambda>i. case i of 
    input.Val k i v \<Rightarrow> (
     let k' = (if k = 1 then 2 else 1);
         join_res = if k=1
           then join_with_buffer_rhs (attrs k) v (attrs k') (get_buf_epoch k' i bufs)
           else join_with_buffer_lhs (attrs k') (get_buf_epoch k' i bufs) (attrs k) v;
         bufs' = (if i \<ge> f k' then add_to_buf k i v bufs else bufs)
     in
      ((map (\<lambda>val. output.Val i val) join_res), join_op f attrs bufs'))
   | input.Adv k i \<Rightarrow> let f' = f(k := i); m = min (f' 1) (f' 2)
       in (if min (f 1) (f 2) < m then [output.Adv m] else [], join_op f' attrs (clean_up_buffer2 bufs (\<lambda>k'. if k = k' then 0 else i)))
   | input.TS i t \<Rightarrow> ([], join_op f attrs bufs))"

fun proj_tuple where
  "proj_tuple [] ys ds = []"
| "proj_tuple (x # xs) ys ds = ds ! find_index (\<lambda>y. x = y) ys # proj_tuple xs ys ds"

primcorec antijoin_op :: "(2 \<Rightarrow> tp) \<Rightarrow> ('a list \<Rightarrow> 'a list) \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> 'a list list)) \<Rightarrow> 'a binary_operator" where
  "antijoin_op f proj bufs = Op (\<lambda>i. case i of 
    input.Val k i v \<Rightarrow> (if k = 1 \<and> i \<le> f 2
      then if proj v \<in> set (get_buf_epoch 2 i bufs)
        then ([], antijoin_op f proj bufs)
        else ([output.Val i v], antijoin_op f proj bufs)
      else ([], antijoin_op f proj
        (if k = 1 then if proj v \<in> set (get_buf_epoch 2 i bufs) then bufs else add_to_buf k i v bufs
        else (add_to_buf k i v bufs)(1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs. proj v' \<noteq> v])))))
   | input.Adv k i \<Rightarrow> let f' = f(k := i); m = min (f' 1) (f' 2);
       out = if f 2 < f' 2 then concat (map (\<lambda>i. map (output.Val i) (get_buf_epoch 1 i bufs)) [f 2 ..< Suc (f' 2)]) else [];
       adv = if min (f 1) (f 2) < m then [output.Adv m] else []
       in (out @ adv,
         antijoin_op f' proj (clean_up_buffer2 bufs (\<lambda>k. if k = 1 then f' 2 else m)))
   | input.TS i t \<Rightarrow> ([], antijoin_op f proj bufs))"

value "fv_tra (Pred STR ''p'' [Formula.Var 1, Formula.Var 2, Formula.Var 0])"
value "fv_tra (Pred STR ''p'' [Formula.Var 2, Formula.Var 5, Formula.Var 7])"
value "fv_tra (Join (Pred STR ''p'' [Formula.Var 0, Formula.Var 1, Formula.Var 2]) (Pred STR ''p'' [Formula.Var 2, Formula.Var 5, Formula.Var 7]))"




(*  Since and Until logic *)
datatype Sat = Sat (lowest_tp: nat) (highest_tp: nat) (lowest_seq: nat) (highest_seq: nat) (lowest_out: nat) (highest_out: nat) (init: bool)
datatype Sats = Sats (active: "Sat list") (parked: "Sat list") 

type_synonym 'a \<alpha>_\<beta>_mapping = "('a list \<rightharpoonup> (('a list \<rightharpoonup> Sats) \<times> nat list))"
type_synonym update_sat_fn = "(tp \<Rightarrow> nat \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I> \<Rightarrow> (tp \<times> tp) option)"  

definition back_index_add_\<alpha> :: "'a list \<Rightarrow> ('a list \<times> 'a list list) list \<Rightarrow> ('a list \<times> 'a list list) list" where
  "back_index_add_\<alpha> \<alpha> back_index = (case find (\<lambda>(val, _). val = \<alpha>) back_index of None \<Rightarrow> [(\<alpha>, [])]@back_index | Some x \<Rightarrow> back_index)"

definition back_index_add_\<beta> :: "'a list \<Rightarrow> 'a list \<Rightarrow> ('a list \<times> 'a list list) list \<Rightarrow> ('a list \<times> 'a list list) list" where
  "back_index_add_\<beta> \<alpha> \<beta> back_index = (case find (\<lambda>(val, _). val=\<alpha>) back_index of 
      None \<Rightarrow> [(\<alpha>, [\<beta>])]@back_index | Some x \<Rightarrow> map (\<lambda>(val, vals). if val=\<alpha> then (val, List.insert \<beta> vals) else (val, vals)) back_index)"

definition back_index_all_\<alpha> :: "('a list \<times> 'a list list) list \<Rightarrow> 'a list list" where
  "back_index_all_\<alpha> back_index = map (\<lambda>(val, _). val) back_index"

definition back_index_all_\<beta> :: "'a list \<Rightarrow> ('a list \<times> 'a list list) list \<Rightarrow> 'a list list" where
  "back_index_all_\<beta> \<alpha> back_index = (case find (\<lambda>(val, _). val = \<alpha>) back_index of None \<Rightarrow> [] | Some (_, vals) \<Rightarrow> vals)"

type_synonym get_pseq = "tp \<Rightarrow> nat list \<Rightarrow> tp list"
definition get_since_seq :: "tp \<Rightarrow> nat list \<Rightarrow> tp list" where
 "get_since_seq tp sats = (if sats=[] then [tp] else 
  (let all_elems = map nat [(int (tp+1)) .. (int (last (sort sats)))] in
   fst (fold (\<lambda>tp' (res, guard). if guard \<and> tp' \<in> set sats then (res @ [tp'], True) else (res, False)) all_elems ([tp], True))
))"

fun get_until_seq_inner :: "tp \<Rightarrow> nat list \<Rightarrow> tp list" where
  "get_until_seq_inner 0 sats = (if 0 \<in> set sats then [0] else [])"
| "get_until_seq_inner tp sats = (if tp \<in> set sats then get_until_seq_inner (tp-1) sats @ [tp] else [])"

definition get_until_seq :: "tp \<Rightarrow> nat list \<Rightarrow> tp list" where
  "get_until_seq tp pseq = get_until_seq_inner tp (List.insert tp pseq)"

type_synonym compute_sat  = "tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> nat list \<Rightarrow> Sat"
definition compute_sat_until ::  "tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> nat list \<Rightarrow> Sat" where
 "compute_sat_until tp I obs seq = (
  let 
    seqs = sort (get_until_seq tp (List.insert tp seq));
    (low_seq, up_seq) = (last (rev seqs), last seqs);
    default = Sat tp tp low_seq up_seq tp tp False;
    a = left I
  in
   (case right I of
      enat b \<Rightarrow> (case actual_look_up_ts_implementation tp obs of
         Literal _ y \<Rightarrow> (case ts_to_tp (y-b) (y-a) obs of
             Literal _ b \<Rightarrow> (if a \<ge> low_seq
                            then Sat tp tp low_seq up_seq b b True 
                            else default)
           | Interval _ a _ b \<Rightarrow> (if a \<ge> low_seq \<and> b \<ge> low_seq 
                                 then Sat tp tp low_seq up_seq a b True 
                                 else if a < low_seq \<and> b \<ge> low_seq
                                      then Sat tp tp low_seq up_seq low_seq b True 
                                      else default)
           | InfInterval _ b \<Rightarrow> default)
       | Interval x _ y _ \<Rightarrow> (if y-b \<ge> x-a  then default 
           else (case ts_to_tp (y-b) (x-a) obs of
            Literal _ b \<Rightarrow> (if a \<ge> low_seq
                            then Sat tp tp low_seq up_seq b b True 
                            else default)
           | Interval _ a _ b \<Rightarrow> (if a \<ge> low_seq \<and> b \<ge> low_seq 
                                 then Sat tp tp low_seq up_seq a b True 
                                 else if a < low_seq \<and> b \<ge> low_seq
                                      then Sat tp tp low_seq up_seq low_seq b True 
                                      else default)
           | InfInterval _ b \<Rightarrow> default))
       | InfInterval _ _ \<Rightarrow> default)
     | \<infinity> \<Rightarrow> (if a=0 then Sat tp tp low_seq up_seq low_seq tp True else
       case actual_look_up_ts_implementation tp obs of
         Literal _ y \<Rightarrow> (case ts_to_tp (y-a) (y-a) obs of
             Literal a _ \<Rightarrow> (if a \<ge> low_seq
                            then Sat tp tp low_seq up_seq low_seq a True
                            else default)
           | Interval _ _ a _ \<Rightarrow> (if a \<ge> low_seq
                                  then Sat tp tp low_seq up_seq low_seq a True
                                  else default)
           | InfInterval _ _ \<Rightarrow> default)
       | Interval _ x _ _ \<Rightarrow> (case ts_to_tp (x-a) (x-a) obs of
             Literal a _ \<Rightarrow> (if a \<ge> low_seq then Sat tp tp low_seq up_seq low_seq a True else default)
           | Interval  _ _ a _ \<Rightarrow>  (if a \<ge> low_seq then Sat tp tp low_seq up_seq low_seq a True else default)
           | InfInterval _ _ \<Rightarrow> default)
       | InfInterval _ y \<Rightarrow> default)))"

definition compute_sat_since :: "tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> nat list \<Rightarrow> Sat" where
 "compute_sat_since tp I obs seq = (
  let 
    seqs = List.insert tp (get_since_seq tp seq);
    (low_seq, up_seq) = (last (rev seqs), last seqs);
    a = left I
  in
    (case right I of
        enat b \<Rightarrow> (case actual_look_up_ts_implementation tp obs of
          Literal _ y \<Rightarrow> (case ts_to_tp (y+a) (y+b) obs of 
                            Literal x _ \<Rightarrow> (if x \<le> up_seq 
                                           then Sat tp tp low_seq up_seq x x True 
                                           else Sat tp tp low_seq up_seq tp tp (a=0))
                          | Interval a _ x _ \<Rightarrow> (if a \<le> up_seq \<and> x \<le> up_seq 
                                                then Sat tp tp low_seq up_seq a x True
                                                else if a \<le> up_seq \<and> x > up_seq 
                                                     then Sat tp tp low_seq up_seq a up_seq True 
                                                     else Sat tp tp low_seq up_seq tp tp False )
                          | InfInterval _ _ \<Rightarrow> Sat tp tp low_seq up_seq tp tp (a=0)
                         )
          | Interval _ x _ y \<Rightarrow> (case ts_to_tp (x+a) (y+b) obs of 
                            Literal z _ \<Rightarrow> (if z \<le> up_seq 
                                           then Sat tp tp low_seq up_seq z z True 
                                           else Sat tp tp low_seq up_seq tp tp False)
                          | Interval a _ b _ \<Rightarrow> (if a \<le> up_seq \<and> b \<le> up_seq 
                                                then Sat tp tp low_seq up_seq a b True
                                                else if a \<le> up_seq \<and> b > up_seq 
                                                     then Sat tp tp low_seq up_seq a up_seq True 
                                                     else Sat tp tp low_seq up_seq tp tp False )
                          | InfInterval _ _ \<Rightarrow> Sat tp tp low_seq up_seq tp tp False
                         )
          | InfInterval _ _ \<Rightarrow> Sat tp tp low_seq up_seq tp tp (a=0))
      | \<infinity> \<Rightarrow> (if a = 0 then Sat tp tp low_seq up_seq tp up_seq True else 
        (case actual_look_up_ts_implementation tp obs of
          Literal _ x \<Rightarrow> (case ts_to_tp (x+a) (x+a) obs of 
                                Literal b _ \<Rightarrow> (if b \<le> up_seq 
                                                then Sat tp tp low_seq up_seq b up_seq True 
                                                else Sat tp tp low_seq up_seq tp tp False)
                              | Interval b _ _ _ \<Rightarrow> (if b \<le> up_seq 
                                                    then Sat tp tp low_seq up_seq b up_seq True 
                                                    else Sat tp tp low_seq up_seq tp tp False)
                              | InfInterval _ _ \<Rightarrow> Sat tp tp low_seq up_seq tp tp False )
          | Interval _ _ _ y \<Rightarrow> (case ts_to_tp (y+a) (y+a)obs  of 
                                Literal b _ \<Rightarrow> (if b \<le> up_seq 
                                                then Sat tp tp low_seq up_seq b up_seq True 
                                                else Sat tp tp low_seq up_seq tp tp False)
                              | Interval b _ _ _ \<Rightarrow> (if b \<le> up_seq 
                                                    then Sat tp tp low_seq up_seq b up_seq True 
                                                    else Sat tp tp low_seq up_seq tp tp False)
                              | InfInterval _ _ \<Rightarrow> Sat tp tp low_seq up_seq tp tp False )
          | InfInterval _ y \<Rightarrow> Sat tp tp low_seq up_seq tp tp False))))"


definition is_connected :: "Sat \<Rightarrow> Sat \<Rightarrow> bool" where
 "is_connected new old = ((lowest_out new) \<le> (highest_out old) \<or> (highest_out old)+(nat 1) = lowest_out new \<or> highest_out new \<ge> lowest_out old \<or> (highest_out new)+(nat 1) = lowest_out old)"

definition merge_sat :: "Sat \<Rightarrow> Sat \<Rightarrow> Sat" where
 "merge_sat a b = Sat (min (lowest_tp a) (lowest_tp b)) (max (highest_tp a) (highest_tp b)) 
   (min (lowest_seq a) (lowest_seq b)) (max (highest_seq a) (highest_seq b))
   (min (lowest_out a) (lowest_out b)) (max (highest_out a) (highest_out b))
   True"

definition insert_into_parked :: "Sats \<Rightarrow> Sat \<Rightarrow> (Sats \<times> nat list)" where
 "insert_into_parked sats sat = (let parked' = sort_key highest_tp (parked sats @ [sat]) in (Sats (active sats) (parked'), []))"

definition merge_sat_into_active :: "Sat \<Rightarrow> bool list \<Rightarrow> Sat list \<Rightarrow> Sat list" where 
 "merge_sat_into_active sat connects sats = (
  let 
    prefix = takeWhile (\<lambda>(b, sats). b=True) (zip connects sats);
    both'  = dropWhile (\<lambda>(b, sats). b=True) (zip connects sats);
    middle = takeWhile (\<lambda>(b, sats). b=False) both';
    suffix = map (\<lambda>(b, sat). sat) (dropWhile (\<lambda>(b, sats). b=False) middle);
    prefix' = map (\<lambda>(b, sat). sat) prefix;
    middle' = map (\<lambda>(b, sat). sat) middle;
    new_middle = (
      if length middle' > 1 
      then merge_sat sat (merge_sat (last (rev middle')) (last middle'))
      else merge_sat sat (last (rev middle')))
  in
    prefix' @ [new_middle] @ suffix)"

definition insert_into_active :: "Sats \<Rightarrow> Sat \<Rightarrow> (Sats \<times> nat list)" where
 "insert_into_active sats sat = (
   let connecting = map (\<lambda>sa. is_connected sat sa) (active sats);
       no_overlap = Option.is_none (find (\<lambda>f. f=False) connecting);
       active' = (if \<not>no_overlap 
        then merge_sat_into_active sat connecting (active sats) 
        else sort_key highest_tp (active sats @ [sat]))
   in (Sats active' (parked sats), map nat [(lowest_out sat)..(highest_out sat)]))"

definition insert_beta_in_sats :: "Sats \<Rightarrow> Sat \<Rightarrow> (Sats \<times> nat list)" where
 "insert_beta_in_sats sats sat = (if init sat then insert_into_active sats sat else insert_into_parked sats sat)"

definition insert_beta :: "'a list \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> compute_sat 
\<Rightarrow> get_pseq \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a \<alpha>_\<beta>_mapping  \<times> nat list" where
  "insert_beta \<alpha>_key \<beta>_key tp I obs_seq compute_sat get_seq mapping = (
   case  mapping \<alpha>_key of Some (inner_map, pseq) \<Rightarrow> let
     sats = (case inner_map \<beta>_key of Some sats \<Rightarrow> sats | None \<Rightarrow> Sats [] []);
     (sats', output) = insert_beta_in_sats sats (compute_sat tp I obs_seq pseq);
     new_mapping = mapping(\<alpha>_key \<mapsto> (inner_map(\<beta>_key \<mapsto> sats'), pseq))
   in
     (new_mapping, output)
  | None \<Rightarrow> let
     (sats', output) = insert_beta_in_sats (Sats [] []) (compute_sat tp I obs_seq []);
     new_mapping = mapping(\<alpha>_key \<mapsto> ((Map.empty)(\<beta>_key \<mapsto> sats'), []))
   in (new_mapping, output)
)"

type_synonym update_time_sats = "Sat \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I> \<Rightarrow> update_sat_fn \<Rightarrow> Sat option"
fun split_on_opt :: "Sat list \<Rightarrow> Sat list \<Rightarrow> Sat list  \<Rightarrow> update_time_sats \<Rightarrow> update_sat_fn \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I> \<Rightarrow> (Sat list \<times> Sat list)" where 
  "split_on_opt [] x y f fn obs_seq I = (x,y)"
| "split_on_opt (x#xs) old new f fn obs_seq I = (if Option.is_none (f x obs_seq I fn) 
    then split_on_opt xs (x#old) new f fn obs_seq I 
    else split_on_opt xs old ((the (f x obs_seq I fn)) # new) f fn obs_seq I)"

fun apply_updates :: "Sats \<Rightarrow> Sat list \<Rightarrow> nat list \<Rightarrow> (Sats \<times> nat list)" where
  "apply_updates sats [] res = (sats, res)"
| "apply_updates sats (x#xs) res = (let (sats', res') = if init x then  insert_into_active sats x else insert_into_parked sats x in apply_updates sats' xs (res @ res'))"

definition update_time_sats_since :: "Sat \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I> \<Rightarrow> update_sat_fn \<Rightarrow> Sat option"  where 
 "update_time_sats_since sat obs I fn = (
   let 
    new = (if lowest_tp sat = highest_tp sat 
    then fn (highest_tp sat) (highest_seq sat) obs I
    else (let low_opt = fn (lowest_tp sat) (highest_seq sat) obs I; up_opt = fn (highest_tp sat) (highest_seq sat) obs I 
          in case (low_opt, up_opt) of
                (Some (low, _), Some(_, up)) \<Rightarrow> Some (low, up) | (None, Some (low, up)) \<Rightarrow> Some (low, up)
              | (Some (low, up), None) \<Rightarrow> Some (low, up) | (None, None) \<Rightarrow> None))
   in
    ( case new of 
        Some (new_low, new_up) \<Rightarrow> 
          (let
            (b, new_low) = (if new_low < lowest_out sat 
                     then (if new_low \<ge> lowest_seq sat 
                           then (True, new_low) 
                           else (if lowest_seq sat < lowest_out sat 
                                 then (True, lowest_seq sat) 
                                 else (False, new_low))) 
                     else (False, new_low));
            (b', new_up) = (if new_up > highest_out sat 
                            then (if new_up \<le> highest_seq sat 
                                  then (True, new_up)
                                  else (if highest_out sat < highest_seq sat 
                                        then (True, highest_seq sat)
                                        else (False, new_up))) 
                            else (False, new_up))
           in
            if b \<or> b' 
            then Some (Sat (lowest_tp sat) (highest_tp sat) (lowest_seq sat) (highest_seq sat) new_low new_up (init sat \<or> b \<or> b'))
            else Some (Sat (lowest_tp sat) (highest_tp sat) (lowest_seq sat) (highest_seq sat) (lowest_out sat) (highest_out sat) (init sat))
          ) | None \<Rightarrow> None ))"


definition update_time_sats_until :: "Sat \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I>  \<Rightarrow> update_sat_fn \<Rightarrow> Sat option"  where 
 "update_time_sats_until sat obs I fn = (
   let 
    new = (if lowest_tp sat = highest_tp sat 
    then fn (lowest_tp sat) (lowest_seq sat) obs I
    else (let low_opt = fn (lowest_tp sat) (lowest_seq sat) obs I; up_opt = fn (highest_tp sat) (lowest_seq sat) obs I 
          in case (low_opt, up_opt) of
                (Some (low, _), Some(_, up)) \<Rightarrow> Some (low, up) | (None, Some (low, up)) \<Rightarrow> Some (low, up)
              | (Some (low, up), None) \<Rightarrow> Some (low, up) | (None, None) \<Rightarrow> None))
   in
    ( case new of 
        Some (new_low, new_up) \<Rightarrow> 
          (let
            (b, new_low) = (if new_low < lowest_out sat 
                     then (if new_low \<ge> lowest_seq sat 
                           then (True, new_low) 
                           else (if lowest_seq sat < lowest_out sat 
                                 then (True, lowest_seq sat) 
                                 else (False, new_low))) 
                     else (False, new_low));
            (b', new_up) = (if new_up > highest_out sat 
                            then (if new_up \<le> highest_seq sat 
                                  then (True, new_up)
                                  else (if highest_out sat < highest_seq sat 
                                        then (True, highest_seq sat)
                                        else (False, new_up))) 
                            else (False, new_up))
           in
            if b \<or> b' 
            then Some (Sat (lowest_tp sat) (highest_tp sat) (lowest_seq sat) (highest_seq sat) new_low new_up (init sat \<or> b \<or> b'))
            else Some (Sat (lowest_tp sat) (highest_tp sat) (lowest_seq sat) (highest_seq sat) (lowest_out sat) (highest_out sat) (init sat))
          ) | None \<Rightarrow> None ))"


(* since and until update lowest/highest seq*)
definition update_seqs_since :: "Sat \<Rightarrow> nat list \<Rightarrow> Sat" where
 "update_seqs_since sat pseq = (
    let 
      tmp_sats = get_since_seq (lowest_tp sat) pseq; 
      tps = (if tmp_sats = [] then None else Some ((last (rev tmp_sats)), last tmp_sats)) 
    in
     case tps of None \<Rightarrow> sat
     | Some (low, up) \<Rightarrow> (if (lowest_seq sat)+1 = low \<or> (lowest_seq sat) \<ge> low then Sat (lowest_tp sat) (highest_tp sat) (min (lowest_seq sat) low) (max (highest_seq sat) up ) (lowest_out sat) (highest_out sat) (init sat) else sat)
)"

definition update_seqs_until :: "Sat \<Rightarrow> nat list \<Rightarrow> Sat" where
 "update_seqs_until sat pseq = (
  let
    tmp_sats = get_until_seq (lowest_seq sat) pseq; 
    tps = (if tmp_sats = [] then None else Some ((last (rev tmp_sats)), last tmp_sats)) 
  in
    case tps of None \<Rightarrow> sat
     | Some (low, up) \<Rightarrow> (if low = (lowest_seq sat)+1 \<or> low \<le> (lowest_seq sat)
                          then Sat (lowest_tp sat) (highest_tp sat) (min (lowest_seq sat) low) (max (highest_seq sat) up) (lowest_out sat) (highest_out sat) (init sat) 
                          else sat))"

(* use update_time_sats *)
definition update_alpha_sats :: "Sats \<Rightarrow> nat list \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I> \<Rightarrow> 
 (Sat \<Rightarrow> nat list \<Rightarrow> Sat) \<Rightarrow>
 update_time_sats \<Rightarrow>
 update_sat_fn 
 \<Rightarrow> (Sats \<times> nat list)" where
 "update_alpha_sats sats pseq obs_seq I pseq_fn update_time_sats fn  = (
    let 
      parked' = map (\<lambda>sat. pseq_fn sat pseq) (parked sats);
      active' = map (\<lambda>sat. pseq_fn sat pseq) (active sats);
      (parked'', new_parked) = split_on_opt parked' [] [] update_time_sats fn obs_seq I;
      (active'', new_active) = split_on_opt active' [] [] update_time_sats fn obs_seq I
   in                           
      apply_updates (Sats parked'' active'') (new_active @ new_parked) []
  )"

definition insert_alpha :: "'a list \<Rightarrow> tp \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I> \<Rightarrow>
 ('a list \<times> 'a list list) list \<Rightarrow>
 (Sat \<Rightarrow> nat list \<Rightarrow> Sat) \<Rightarrow> 
 update_sat_fn \<Rightarrow> update_time_sats \<Rightarrow> 'a \<alpha>_\<beta>_mapping 
 \<Rightarrow> 'a \<alpha>_\<beta>_mapping  \<times> ('a list \<times> nat list) list" where
  "insert_alpha \<alpha>_key tp obs_seq I back_index pseq_upd single_tp_update update_time mapping = (
    case mapping \<alpha>_key of Some (inner_map, pseq) \<Rightarrow> let
      pseq' = List.insert tp pseq;
      all_\<beta> = back_index_all_\<beta> \<alpha>_key back_index;
      \<beta>_sats_output = map (\<lambda>\<beta>. let sats = case inner_map \<beta> of None \<Rightarrow> (Sats [] []) | Some x \<Rightarrow> x ; 
                                   (sats, output) = update_alpha_sats sats pseq' obs_seq I pseq_upd update_time single_tp_update  
                                in (\<beta>, sats, output)) all_\<beta>;
      output = map (\<lambda>(\<beta>, _, outs). (\<beta>, outs)) \<beta>_sats_output;
      satss = map (\<lambda>(\<beta>, sats, _). (\<beta>, sats)) \<beta>_sats_output
    in
     (mapping(\<alpha>_key \<mapsto> (map_of satss, pseq')), output)
   | None \<Rightarrow> (mapping(\<alpha>_key \<mapsto> (Map.empty , [tp])), [])
)"


(* Insert Time Since/Until  *)
fun split_on_opt_time :: "Sat list \<Rightarrow> Sat list \<Rightarrow> Sat list  \<Rightarrow> update_sat_fn \<Rightarrow> update_time_sats \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I> \<Rightarrow> (Sat list \<times> Sat list)" where 
  "split_on_opt_time [] x y f fn obs_seq I = (x,y)"
| "split_on_opt_time (x#xs) old new f fn obs_seq I = (if Option.is_none (fn x obs_seq I f) 
    then split_on_opt_time xs (x#old) new f fn obs_seq I 
    else split_on_opt_time xs old ((the (fn x obs_seq I f)) # new) f fn obs_seq I)"

(* Also pass highest seq and for a some on \<infinity> pass highest_seq as up*)
definition since_single_tp_update :: "tp \<Rightarrow> nat \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I> \<Rightarrow> (tp \<times> tp) option" where
 "since_single_tp_update tp high_seq obs_seq I = (
   let beta_ts = (case actual_look_up_ts_implementation tp obs_seq of Literal _ y \<Rightarrow> Some (y, y) | Interval _ x _ y \<Rightarrow> Some (x, y) | InfInterval _ _ \<Rightarrow> None);
       tps = (case beta_ts of Some (low, up) \<Rightarrow> (let a = left I in case right I of  enat b \<Rightarrow> ts_to_tp (a + low) (up + b) obs_seq | \<infinity> \<Rightarrow> ts_to_tp (a + low) (a + low) obs_seq) | None \<Rightarrow> InfInterval 0 0)
   in (
    (if right I = \<infinity> then case tps of Literal x _ \<Rightarrow> Some (x, high_seq) | Interval x _ _ _ \<Rightarrow> Some (x,high_seq) | InfInterval _ _ \<Rightarrow> None
    else case tps of Literal x _ \<Rightarrow> Some (x,x) | Interval x _ y _ \<Rightarrow> Some (x,y) | InfInterval _ _ \<Rightarrow> None))
)"

definition until_single_tp_update :: "tp \<Rightarrow> nat \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I> \<Rightarrow> (tp \<times> tp) option" where
 "until_single_tp_update tp low_seq obs_seq I = (
   let 
      tps_opt = (                           
       let a = left I; beta_tss = actual_look_up_ts_implementation tp obs_seq in (case right I of
          enat b \<Rightarrow> (case beta_tss of 
               Literal _ x \<Rightarrow> (if x < a then None else Some (ts_to_tp (x-b) (x-a) obs_seq))
             | Interval _ x _ y \<Rightarrow> (if x-b \<ge> x-a then None else Some (ts_to_tp (x-b) (x-a) obs_seq))
             | InfInterval _ _ \<Rightarrow> None)
          | \<infinity> \<Rightarrow> (case beta_tss of
               Literal _ x \<Rightarrow> (if x < a then None else Some (ts_to_tp (x-a) (x-a) obs_seq))
             | Interval _ x _ _ \<Rightarrow> (if x < a then None else Some (ts_to_tp (x-a) (x-a) obs_seq))
             | InfInterval _ _ \<Rightarrow> None)))
   in (if right I = \<infinity> then case tps_opt of None \<Rightarrow> None | Some tps \<Rightarrow> (case tps of Literal x _ \<Rightarrow> Some (0::nat, x) | Interval _ _ y _ \<Rightarrow> Some (0::nat, y) | InfInterval _ _ \<Rightarrow> None) 
       else case tps_opt of None \<Rightarrow> None | Some tps \<Rightarrow> (case tps of Literal x _ \<Rightarrow> Some (x,x) | Interval x _ y _ \<Rightarrow> Some (x,y) | InfInterval _ _ \<Rightarrow> None)))"

definition update_sats_time :: "Sats \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I>  \<Rightarrow> update_sat_fn \<Rightarrow> update_time_sats \<Rightarrow> (Sats \<times> nat list)" where 
 "update_sats_time sats obs_seq I f fn = (
  let 
    (old_park, new_park) = split_on_opt_time (parked sats) [] [] f fn obs_seq I;
    (old_act, new_act)   = split_on_opt_time (active sats) [] [] f fn obs_seq I
  in
    apply_updates (Sats old_park old_act) (new_park @ new_act) []
)"

(* call update_sats_time for each beta *)
definition insert_time :: "tp \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I> \<Rightarrow> ('a list \<times> 'a list list) list \<Rightarrow> update_sat_fn \<Rightarrow> update_time_sats \<Rightarrow>
  'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a \<alpha>_\<beta>_mapping  \<times> ('a list \<times> nat list) list" where 
  "insert_time tp obs_seq I back_index fn_single_update fn mapping = (
   let
    \<alpha>s = back_index_all_\<alpha> back_index;
    res = map (\<lambda>\<alpha>. case mapping \<alpha> of None \<Rightarrow> undefined | Some (inner, pseq) \<Rightarrow> (let 
          \<beta>s = back_index_all_\<beta> \<alpha> back_index; 
          new_inner = map (\<lambda>\<beta>. (case inner \<beta> of None \<Rightarrow> (Sats [] [], []) | Some x \<Rightarrow> update_sats_time x obs_seq I fn_single_update fn)) \<beta>s;
          new_sats = map fst new_inner;          
          outputs = zip \<beta>s (map snd new_inner);
          mapping' = map_of (zip \<beta>s new_sats)
         in  ((mapping', pseq), outputs))) \<alpha>s;
    new_mappings = map fst res;
    aggr_output  = concat (map snd res)
   in
    ((map_of (zip \<alpha>s new_mappings)), aggr_output))"


definition into_output :: "('a list \<times> tp list) list \<Rightarrow> ('a list \<times> tp) list" where
 "into_output xs = concat (map (\<lambda>x. map (\<lambda>tp. (fst x, tp)) (snd x)) xs)"

(*todo eager clean-up*)
definition clean_up_temporal :: "tp \<Rightarrow> ('a list \<times> 'a list list) list \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a \<alpha>_\<beta>_mapping " where
 "clean_up_temporal f_tp back_index mapping = mapping"

definition temporal_deduplication :: "('a list \<times> tp) list \<Rightarrow> (tp \<rightharpoonup> 'a list set) \<Rightarrow> ('a list \<times> tp) list \<times> (tp \<rightharpoonup> 'a list set) " where
 "temporal_deduplication inputs dedup = fold (\<lambda>(tup, tp) (res, dedup) .
      let 
       (verdict, dedup') = case dedup tp of None \<Rightarrow> (True, dedup(tp \<mapsto> {tup}))
       | Some s \<Rightarrow> (if tup \<in> s then False else True, dedup(tp \<mapsto> Set.insert tup s))
      in (if verdict then res @ [(tup, tp)] else res, dedup')) inputs ([], dedup)"

primcorec since_op :: "(2 \<Rightarrow> tp) \<Rightarrow> ('a list \<Rightarrow> 'a list) \<Rightarrow> Interval.\<I> \<Rightarrow> obs list \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> ('a list \<times> 'a list list) list \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> (tp \<rightharpoonup> 'a list set) \<Rightarrow> 'a binary_operator" where
  "since_op f proj I obs attrs back_index sats_seqs dedup = Op (\<lambda>i. case i of 
     input.Val k i v \<Rightarrow> (if k=1 
      then (let back_index = back_index_add_\<alpha> v back_index;
                (sats_seq', output) = insert_alpha v i obs I back_index update_seqs_since since_single_tp_update update_time_sats_since sats_seqs;
                (output, dedup) = temporal_deduplication (into_output output) dedup 
             in (map (\<lambda>(v, i). output.Val i v) output, since_op f proj I obs attrs back_index sats_seq' dedup)) 
      else (let \<alpha>_key = proj v;
                back_index = back_index_add_\<beta> \<alpha>_key v back_index;
                (sats_seq', output) = insert_beta \<alpha>_key v i I obs compute_sat_since get_since_seq sats_seqs;
                (output, dedup) = temporal_deduplication (map (\<lambda>i. (v, i)) output) dedup 
             in (map (\<lambda>(v, i). output.Val i v) output, since_op f proj I obs attrs back_index sats_seq' dedup)))
   | input.TS i t \<Rightarrow> (let obs' = insert_into_obsseq i t obs;
                         (sats_seq', output) = insert_time i obs' I back_index since_single_tp_update update_time_sats_since  sats_seqs;
                         (output, dedup) = temporal_deduplication (into_output output) dedup 
                      in (map (\<lambda>(v, i). output.Val i v) output, since_op f proj I obs' attrs back_index sats_seq' dedup))
   | input.Adv k i \<Rightarrow> let f' = f(k := i); m = min (f' 1) (f' 2);
       adv = if min (f 1) (f 2) < m then [output.Adv m] else []
      in (adv, since_op f' proj I obs attrs back_index (clean_up_temporal m back_index sats_seqs) dedup))"


primcorec until_op :: "(2 \<Rightarrow> tp) \<Rightarrow> ('a list \<Rightarrow> 'a list) \<Rightarrow> Interval.\<I> \<Rightarrow> obs list \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> ('a list \<times> 'a list list) list \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> (tp \<rightharpoonup> 'a list set) \<Rightarrow> 'a binary_operator" where
  "until_op f proj I obs attrs back_index sats_seqs dedup = Op (\<lambda>i. case i of 
     input.Val k i v \<Rightarrow> (if k=1 
      then (let back_index = back_index_add_\<alpha> v back_index;
                (sats_seqs, output) = insert_alpha v i obs I back_index update_seqs_until until_single_tp_update update_time_sats_until sats_seqs;
                (outputs, dedup) = temporal_deduplication (into_output output) dedup 
             in (map (\<lambda>(v, i). output.Val i v) outputs, until_op f proj I obs attrs back_index sats_seqs dedup)) 
      else (let \<alpha>_key = proj v;
                back_index = back_index_add_\<beta> \<alpha>_key v back_index;
                (sats_seqs, output) = insert_beta \<alpha>_key v i I obs compute_sat_until get_until_seq sats_seqs;
                (output', dedup) = temporal_deduplication (map (\<lambda>i. (v, i)) output) dedup 
             in (map (\<lambda>i. output.Val i v) output, until_op f proj I obs attrs back_index sats_seqs dedup)))
   |  input.TS i t \<Rightarrow> (let obs' = insert_into_obsseq i t obs;
                         (sats_seqs, output) = insert_time i obs' I back_index until_single_tp_update update_time_sats_until sats_seqs;
                         (outputs, dedup) = temporal_deduplication (into_output output) dedup 
                      in (map (\<lambda>(v, i). output.Val i v) outputs, until_op f proj I obs' attrs back_index sats_seqs dedup))
   | input.Adv k i  \<Rightarrow> ([], until_op f proj I obs attrs back_index sats_seqs dedup)
)"

fun build :: "tra \<Rightarrow> event_data poperator" where
  "build (Pred p ts) = pred_op p ts"
| "build (Union \<alpha> \<beta>) = comp_op (\<lambda>k. if k = 1 then build \<alpha> else build \<beta>) (union_op None Map.empty)"
| "build (Join \<alpha> \<beta>) = comp_op (\<lambda>k. if k = 1 then build \<alpha> else build \<beta>) (join_op (\<lambda>_. 0) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) (\<lambda>_. Map.empty))"
| "build (AntiJoin \<alpha> \<beta>) = comp_op (\<lambda>k. if k = 1 then build \<alpha> else build \<beta>) (antijoin_op (\<lambda>_. 0) (proj_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) (\<lambda>_. Map.empty))"
| "build (Since \<alpha> I \<beta>) = comp_op (\<lambda>k. if k = 1 then build \<alpha> else build \<beta>) (since_op (\<lambda>_. 0) (proj_tuple (fv_tra \<alpha>) (fv_tra \<beta>)) I 
              [InfInterval 0 0] (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty Map.empty)"
| "build (Until \<alpha> I \<beta>) = comp_op (\<lambda>k. if k = 1 then build \<alpha> else build \<beta>) (until_op (\<lambda>_. 0) (proj_tuple (fv_tra \<alpha>) (fv_tra \<beta>)) I 
              [InfInterval 0 0] (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty Map.empty)"
| "build _ = undefined"

definition "wf_joini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f attrs bufs \<longleftrightarrow>
  f (1 :: 2) = wm_\<alpha> \<and>
  f (2 :: 2) = wm_\<beta> \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  (\<forall>(v,_) \<in> ooov\<alpha>. length v = length (attrs 1)) \<and>
  (\<forall>(v,_) \<in> ooov\<beta>. length v = length (attrs 2)) \<and>
  {(v, tp). v \<in> case_option {} set (bufs (1 :: 2) tp)} = {(v, tp) \<in> ooov\<alpha>. tp \<ge> wm_\<beta>} \<and>
  {(v, tp). v \<in> case_option {} set (bufs (2 :: 2) tp)} = {(v, tp) \<in> ooov\<beta>. tp \<ge> wm_\<alpha>}"

lemma wf_joini_clean:
   "wf_joini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f attrs bufs \<Longrightarrow>
    wm_\<alpha>' = wm_\<alpha> \<Longrightarrow>
    wm_\<beta>' = wm_\<beta> \<Longrightarrow>
    (length o fst) ` ooov\<alpha>' \<subseteq> {length (fv_tra \<alpha>)} \<Longrightarrow>
    (length o fst) ` ooov\<beta>' \<subseteq> {length (fv_tra \<beta>)} \<Longrightarrow>
    \<forall>tp. tp \<ge> wm_\<alpha> \<longrightarrow> (\<forall>v. (v, tp) \<in> ooov\<beta> \<longleftrightarrow> (v, tp) \<in> ooov\<beta>') \<Longrightarrow>
    \<forall>tp. tp \<ge> wm_\<beta> \<longrightarrow> (\<forall>v. (v, tp) \<in> ooov\<alpha> \<longleftrightarrow> (v, tp) \<in> ooov\<alpha>') \<Longrightarrow>
   wf_joini wm_\<alpha>' wm_\<beta>' ooov\<alpha>' ooov\<beta>' \<alpha> \<beta> f attrs bufs"
  by (auto simp add: wf_joini_def)

definition "wf_join \<pi> \<alpha> \<beta> f attrs bufs \<longleftrightarrow>
  f (1 :: 2) = wm \<pi> \<alpha> \<and>
  f (2 :: 2) = wm \<pi> \<beta> \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  {(v, tp). v \<in> case_option {} set (bufs (1 :: 2) tp)} = {(v, tp) \<in> oooverdicts \<pi> \<alpha>. tp \<ge> wm \<pi> \<beta>} \<and>
  {(v, tp). v \<in> case_option {} set (bufs (2 :: 2) tp)} = {(v, tp) \<in> oooverdicts \<pi> \<beta>. tp \<ge> wm \<pi> \<alpha>}"

inductive wf_state where
  wf_Pred: "M_Pred = pred_op p ts \<Longrightarrow> wf_state \<pi> M_Pred (Pred p ts)"
| wf_Join: "M_Join = comp_op (\<lambda>k. if k = 1 then M_\<alpha> else M_\<beta>) (join_op f attrs bufs) \<Longrightarrow>
   wf_state \<pi> M_\<alpha> \<alpha> \<Longrightarrow>
   wf_state \<pi> M_\<beta> \<beta> \<Longrightarrow>
   wf_join \<pi> \<alpha> \<beta> f attrs bufs \<Longrightarrow>
   wf_state \<pi> M_Join (Join \<alpha> \<beta>)"

lemma extend_pinput_Val_wm_pred: "extend_pinput (pinput.Val p i v) \<pi> = Some \<pi>' \<Longrightarrow> wm_pred \<pi>' = wm_pred \<pi>"
  by transfer (auto simp: Let_def split: if_splits)

lemma extend_pinput_Val_wm_pred_le: "extend_pinput (pinput.Val p i v) \<pi> = Some \<pi>' \<Longrightarrow> wm_pred \<pi> \<le> i"
  by transfer (auto simp: Let_def wm_pred.abs_eq eq_onp_def split: if_splits)

lemma extend_pinput_TS_wm_pred: "extend_pinput (pinput.TS i t) \<pi> = Some \<pi>' \<Longrightarrow> wm_pred \<pi>' = wm_pred \<pi>"
  by transfer (auto simp: Let_def oooupper_def ooolower_def split: if_splits option.splits)

lemma extend_pinput_Adv_wm_pred: "extend_pinput (pinput.Adv i) \<pi> = Some \<pi>' \<Longrightarrow> wm_pred \<pi>' = i"
  by transfer (auto simp: Let_def eq_onp_def wm_pred.abs_eq ooo\<tau>.abs_eq ooolength.abs_eq split: if_splits)

lemma extend_pinput_Adv_wm_pred_le: "extend_pinput (pinput.Adv i) \<pi> = Some \<pi>' \<Longrightarrow> wm_pred \<pi> < i"
  by transfer (auto simp: Let_def wm_pred.abs_eq eq_onp_def split: if_splits)

lemma extend_pinput_Adv_same: "extend_pinput (pinput.Adv (wm_pred \<pi>)) \<pi> = None"
  by (transfer) (auto simp: eq_onp_def wm_pred.abs_eq ooo\<tau>.abs_eq ooolength.abs_eq)

lemma extend_pinput_Val_ooo\<Gamma>_new: "extend_pinput (pinput.Val p i v) \<pi> = Some \<pi>' \<Longrightarrow> (p, v) \<notin> ooo\<Gamma> \<pi> i"
  by (transfer) (auto simp: eq_onp_def wm_pred.abs_eq ooo\<tau>.abs_eq ooolength.abs_eq ooo\<Gamma>.abs_eq)

lemma extend_pinput_Val_ooo\<Gamma>: "extend_pinput (pinput.Val p i v) \<pi> = Some \<pi>' \<Longrightarrow> ooo\<Gamma> \<pi>' j = (if i = j then ooo\<Gamma> \<pi> j \<union> {(p, v)} else ooo\<Gamma> \<pi> j)"
  apply transfer
  apply (auto simp: Let_def oooupper_def ooolower_def eq_onp_def wm_pred.abs_eq ooo\<tau>.abs_eq ooolength.abs_eq ooo\<Gamma>.abs_eq
         split: if_splits option.splits)
  apply (auto simp add: split_beta safe_list_update_def nth_append split: if_splits)
  done

hide_const (open) complete

lemma extend_pinput_Adv_ooo\<Gamma>: "extend_pinput (pinput.Adv i) \<pi> = Some \<pi>' \<Longrightarrow> ooo\<Gamma> \<pi>' j = ooo\<Gamma> \<pi> j"
  apply transfer
  apply (auto simp: Let_def eq_onp_def wm_pred.abs_eq ooo\<tau>.abs_eq ooolength.abs_eq ooo\<Gamma>.abs_eq split: if_splits option.splits)
  apply (smt (verit) fst_map_prod id_apply le_add_diff_inverse length_take less_or_eq_imp_le linorder_not_less min_def nat_add_left_cancel_less nth_append nth_map nth_take order_less_le_trans split_beta)
  apply (smt (verit) fst_map_prod id_apply leI le_add_diff_inverse less_or_eq_imp_le nat_add_left_cancel_less nth_append nth_map nth_take order_less_le_trans take_map)
  apply linarith
  apply linarith
  apply (simp add: nth_append)
  apply (simp add: nth_append)
  apply auto
  done

lemma extend_pinput_TS_ooo\<Gamma>: "extend_pinput (pinput.TS i t) \<pi> = Some \<pi>' \<Longrightarrow> ooo\<Gamma> \<pi>' j = ooo\<Gamma> \<pi> j"
  apply transfer'
  apply (auto simp: Let_def ooo\<Gamma>_def ooolength_def ooocomplete_def oooincomplete_def case_prod_app 
         safe_list_update_def Option.these_def nth_append
         split: if_splits option.splits)
  apply(auto simp: ooolower_def oooupper_def wm_pred_def)
  apply (metis (no_types, lifting) fst_map_prod id_apply nth_list_update_eq nth_list_update_neq)
    apply (metis (no_types, opaque_lifting) eq_id_iff fst_map_prod nth_list_update_eq nth_list_update_neq) 
   apply (simp add: nth_list_update)
  apply (metis (no_types, opaque_lifting) fst_map_prod id_apply nth_list_update_eq nth_list_update_neq)
  done

lemma length_fv_tra[simp]: "length (fv_tra \<alpha>) = card (fv (mfotl_of_tra \<alpha>))"
  by (metis distinct_card distinct_fv_tra set_fv_tra)

lemma fv_tra_Const[simp]: "fv_tra (Pred STR '''' (trm.Const x # ts)) = fv_tra (Pred STR '''' ts)"
  by (auto simp: fv_tra_def)

lemma match_SomeD: "Monitor.match ts v = Some f \<Longrightarrow>
  \<forall>t\<in>set ts. Formula.is_Var t \<or> Formula.is_Const t \<Longrightarrow>
  length ts = length v \<and> dom f = FV_tra (Pred STR '''' ts) \<and> map (eval_trm f) ts = v"
  apply (induction ts v arbitrary: f rule: match.induct)
  apply (auto split: if_splits option.splits trm.splits)
   apply blast
  apply (smt (verit) Formula.fvi_trm.simps(1) OOOMonitor.eval_trm.simps(1,2) bot_least diff_zero
      fun_upd_apply le_neq_implies_less match_fvi_trm_Some singletonI trm.is_Const_def
      trm.is_Var_def zero_order(3))
  done

lemma match_NoneD: "Monitor.match ts v = None \<Longrightarrow>
  \<forall>t\<in>set ts. Formula.is_Var t \<or> Formula.is_Const t \<Longrightarrow>
  length ts \<noteq> length v \<or> (\<forall>f. FV_tra (Pred STR '''' ts) \<subseteq> dom f \<longrightarrow> map (eval_trm f) ts \<noteq> v)"
  apply (induction ts v rule: match.induct)
  apply (auto split: if_splits option.splits)
  apply (drule match_SomeD)
  apply auto
  subgoal for x ts f y g y'
    apply (rotate_tac -1)
    apply (drule bspec[of _  _ "trm.Var x"])
     apply (auto simp: set_eq_iff dest!: spec[of _ x])
    subgoal for t
      by (cases t; auto)
    done
  done

lemma eval_trm_cong: "(\<forall>x \<in> fv_trm t. v x = v' x) \<Longrightarrow> eval_trm v t = eval_trm v' t"
  by (induct t) auto

lemma enum_2: "(enum :: 2 list) = [0, 1]"
  by (auto simp: enum_bit0_def list_eq_iff_nth_eq numeral_eq_Suc less_Suc_eq one_bit0_def zero_bit0_def Abs_bit0'_def)

lemma enum_2': "(enum :: 2 list) = [2, 1]"
  apply (auto simp: enum_bit0_def list_eq_iff_nth_eq numeral_eq_Suc less_Suc_eq one_bit0_def zero_bit0_def Abs_bit0'_def)
  by (metis bit0.of_nat_eq card_bit0 card_num1 mod_self mult.commute
      nat_mult_1 of_nat_numeral)

lemma exhaust_2: "x = 0 \<or> (x :: 2) = 1"
  apply (cases x)
  apply auto
  apply (smt (verit, best) of_int_0 of_int_1)
  done

lemma exhaust_2': "x = 1 \<or> (x :: 2) = 2"
  using exhaust_2 by force

lemma steps_Nil[simp,code]: "steps op [] = ([], op)" by (auto simp: steps_def)

lemma steps_One: "steps op (x#[]) = step op x" by (auto simp: steps_def)

lemma fold_step_prefix:
  \<open>fold (\<lambda>i (vs, op). case step op i of (vs', x) \<Rightarrow> (vs @ vs', x)) xs (vs, op') = (out', op'') \<Longrightarrow>
   fold (\<lambda>i (vs, op). case step op i of (vs', x) \<Rightarrow> (vs @ vs', x)) xs (out @ vs, op') = (out @ out', op'')\<close>
  by (induction xs arbitrary: op' vs) (auto split: prod.splits)

lemma steps_Cons[code]: 
  "steps op (x # xs) = (let (out, op') = step op x; (out', op'') = steps op' xs in (out @ out', op''))"
  using fold_step_prefix by (simp add: steps_def split: prod.splits) fastforce

lemma steps_append: 
  "steps op (xs @ ys) = (let (out, op') = steps op xs; (out', op'') = steps op' ys in (out @ out', op''))"
  by (induct xs arbitrary: op) (auto simp: steps_Cons split_beta Let_def)

lemma wf_joini_init: "wf_join \<pi> \<alpha> \<beta> f attrs bufs \<Longrightarrow>
  wf_joini (wm \<pi> \<alpha>) (wm \<pi> \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta> f attrs bufs"
  unfolding wf_joini_def wf_join_def by (auto simp: oooverdicts_def)

lemma add_to_buf_alt: 
  "add_to_buf k i v bufs k' j = (if k = k' \<and> i = j then Some (List.insert v (case_option [] id (bufs k i))) else bufs k' j)"
  by (auto simp: add_to_buf_def split: option.splits)

lemma join_with_buffer_Nil[simp]:
  "join_with_buffer_rhs a v b [] = []" "join_with_buffer_lhs a [] b v = []"
  by (auto simp: join_with_buffer_rhs_def join_with_buffer_lhs_def)

lemma get_buf_epoch_unchanged: "k \<noteq> k' \<Longrightarrow> (get_buf_epoch k i (add_to_buf k' i v bufs)) = get_buf_epoch k i bufs"
  unfolding get_buf_epoch_def add_to_buf_def by auto

lemma unpack_epoch: "k \<noteq> k' \<Longrightarrow> (get_buf_epoch k i (add_to_buf k' i v bufs)) = (case bufs k i of None \<Rightarrow> [] | Some x \<Rightarrow> x)"
  using get_buf_epoch_unchanged[of "k" "k'"] unfolding get_buf_epoch_def by (simp add: add_to_buf_alt)

lemma not1_2_eq_2: "a \<noteq> 1 \<Longrightarrow> (a :: 2) = 2"
  using exhaust_2' by auto

lemma not2_2_eq_1: "a \<noteq> 2 \<Longrightarrow> (a :: 2) = 1"
  using exhaust_2' by auto

lemma join_tuple_id: "length a = length b \<Longrightarrow> distinct a \<Longrightarrow> 
  join_tuple a b [] [] = Some b" 
  by (induction a b rule: list_induct2) (auto simp: join_tuple_def)

lemma sane_union_alt:
  assumes "distinct ys"
  shows "sane_union xs ys = xs @ filter (\<lambda>x. x \<notin> set xs) ys"
  using assms
proof (induct ys arbitrary: xs)
  case (Cons a ys)
  from Cons(2) Cons(1)[of "if a \<in> set xs then xs else xs @ [a]"] show ?case 
    by (auto simp: sane_union_def List.union_def intro!: filter_cong)
qed (auto simp: sane_union_def List.union_def)

lemma sane_union_empty[simp]: "distinct xs \<Longrightarrow> sane_union [] xs = xs" "sane_union xs [] = xs"
  by (simp_all add: sane_union_alt)

lemma sane_union_Cons: "y \<notin> set ys \<Longrightarrow> distinct ys \<Longrightarrow>
  sane_union xs (y # ys) = sane_union (if y \<in> set xs then xs else xs @ [y]) ys"
  by (auto simp add: sane_union_alt intro!: filter_cong)

lemma map_upds_eqD:
  "length a = length v \<Longrightarrow> length v = length u \<Longrightarrow> distinct a \<Longrightarrow> [a [\<mapsto>] v] = [a [\<mapsto>] u] \<Longrightarrow> v = u"
  apply (induct a v u rule: list_induct3)
   apply (auto dest: map_upd_eqD1 simp: )
  by (metis fun_upd_triv fun_upd_upd map_upds_apply_nontin)

lemma join_keys_None[simp]:  "fold (join_keys kvs) xys None = None"
  by (induct xys) auto

lemma contains_y: "length a = length v \<Longrightarrow> x \<in> set a \<Longrightarrow>
  map_of (filter (\<lambda>(xa, v). xa = x \<or> xa \<in> set xs) (zip a v)) x = Some y \<Longrightarrow> y \<in> set v"
  by (metis (mono_tags, lifting) in_set_zipE map_of_SomeD map_of_filter_in map_of_zip_is_Some)

lemma fold_join_keys_cong: "xys = xys' \<Longrightarrow> acc = acc' \<Longrightarrow> \<forall>x \<in> fst ` set xys. m x = m' x \<Longrightarrow>
 fold (join_keys m) xys acc = fold (join_keys m') xys' acc'"
  by (induction xys arbitrary: xys' acc acc') (auto split: option.splits)

lemma map_of_NoneI: "x \<notin> fst ` set m \<Longrightarrow> map_of m x = None"
  by (induct m) auto

lemma map_of_cong: "distinct (map fst m) \<Longrightarrow> distinct (map fst m') \<Longrightarrow>
   \<forall>y. (x, y) \<in> set m \<longleftrightarrow> (x, y) \<in> set m' \<Longrightarrow> map_of m x = map_of m' x"
  by (metis Some_eq_map_of_iff not_Some_eq)

lemma not_in_map_of: "x \<notin> set xs \<Longrightarrow> x \<notin> set a \<Longrightarrow>
 map_of (filter (\<lambda>(xa, v). xa = x \<or> xa \<in> set xs) (zip a v)) x = Some y \<Longrightarrow> False"
  by (metis (no_types, lifting) in_set_zipE map_of_SomeD mem_Collect_eq set_filter)



lemma not_in_either: "x \<notin> set xs \<Longrightarrow> x \<notin> set a \<Longrightarrow> 
   (map_of (filter (\<lambda>(x, v). x \<in> set xs) (zip a v))) x 
   = (map_of (filter (\<lambda>(xa, v). xa = x \<or> xa \<in> set xs) (zip a v)) x)"
  by (smt (verit, del_insts) filter_cong set_zip_leftD split_cong)

lemma with_some_acc: "distinct a \<Longrightarrow>  x \<notin> set xs \<Longrightarrow> distinct xs \<Longrightarrow> x \<notin> set a \<Longrightarrow>
fold (join_keys (map_of (filter (\<lambda>(xa, v). xa = x \<or> xa \<in> set xs) (zip a v)))) (zip xs ys) (Some [y])
= fold (join_keys (map_of (filter (\<lambda>(xa, v). xa \<in> set xs) (zip a v)))) (zip xs ys) (Some [y])"
  by (smt (verit, ccfv_threshold) filter_cong in_set_zip nth_mem split_beta)

lemma without_some_acc:  "distinct a \<Longrightarrow>  x \<notin> set xs \<Longrightarrow> distinct xs \<Longrightarrow> x \<notin> set a \<Longrightarrow>
fold (join_keys (map_of (filter (\<lambda>(xa, v). xa = x \<or> xa \<in> set xs) (zip a v)))) (zip xs ys) (Some [])
= fold (join_keys (map_of (filter (\<lambda>(xa, v). xa \<in> set xs) (zip a v)))) (zip xs ys) (Some [])"
  by (smt (verit, ccfv_threshold) filter_cong in_set_zip nth_mem split_beta)

lemma fold_dangling_same_acc:  "distinct a \<Longrightarrow> x \<notin> set xs \<Longrightarrow> distinct xs \<Longrightarrow> x \<notin> set a \<Longrightarrow>
fold (join_keys (map_of (filter (\<lambda>(xa, v). xa = x \<or> xa \<in> set xs) (zip a v)))) (zip xs ys) acc
= fold (join_keys (map_of (filter (\<lambda>(xa, v). xa \<in> set xs) (zip a v)))) (zip xs ys) acc"
  by (smt (verit, best) filter_cong in_set_zip nth_mem split_beta)

lemma fold_join_keys_some_acc: "fold (join_keys m) xys (Some (zs @ zs')) = Some z \<Longrightarrow> 
  \<exists>z'. fold (join_keys m) xys (Some zs) = Some z' \<and> z = z' @ zs'"
  by (induction xys arbitrary: zs z) (auto split: option.splits)

lemma fold_join_keys_some_acc_rev: "fold (join_keys m) xys (Some zs) = Some z \<Longrightarrow> 
  \<exists>z'. fold (join_keys m) xys (Some (zs @ zs')) = Some z' \<and> z @ zs' = z'" 
  apply (induction xys arbitrary: zs z) 
   apply (auto split: option.splits)
  by fastforce

lemma join_tuple_Cons: "length a = length v \<Longrightarrow> length xs = length ys \<Longrightarrow>
  distinct a \<Longrightarrow> distinct (x # xs) \<Longrightarrow>
  join_tuple a v (x # xs) (y # ys) = Some u \<longleftrightarrow>
  (x \<in> set a \<longrightarrow> [a [\<mapsto>] v] x = Some y) \<and>
  join_tuple (if x \<in> set a then a else a @ [x]) (if x \<in> set a then v else v @ [y]) xs ys = Some u"
  apply auto
  subgoal
    apply (auto simp: join_tuple_def map_of_eq_None_iff Let_def image_iff distinct_map_filter
     map_upds_def distinct_map_of_rev
    elim: in_set_impl_in_set_zip1[of a v x]
    split: option.splits if_splits prod.splits)
  done
  subgoal
    apply (auto 0 3 simp: join_tuple_def Let_def map_of_eq_None_iff image_iff
    elim!: trans[rotated]
    elim: in_set_impl_in_set_zip1[of a v x]
    dest: set_zip_leftD
    intro!: fold_join_keys_cong map_of_cong distinct_map_filter
    split: option.splits if_splits prod.splits)
    done
  subgoal 
    apply (auto simp: join_tuple_def Let_def map_of_filter map_upds_def
    elim!: trans[rotated]
    dest: set_zip_leftD
    intro!: fold_join_keys_cong map_of_cong distinct_map_filter
    split: option.splits if_splits prod.splits)
    apply (metis (mono_tags, lifting) map_of_filter_in map_of_zip_is_Some option.distinct(1))
    apply (meson in_set_zipE)
    apply (meson set_zip_leftD)
    apply (smt (verit, best) map_fst_zip map_of_SomeD map_of_eq_Some_iff map_of_filter_in option.sel set_rev)
    done
  subgoal 
    apply (auto simp: join_tuple_def Let_def map_of_filter map_upds_def fold_Cons_rev
    dest: set_zip_leftD
    intro!: fold_join_keys_cong map_of_cong distinct_map_filter
    split: option.splits if_splits prod.splits)
    subgoal for z
      apply (auto 0 3 simp: Cons_eq_rev_iff
            elim!: trans[rotated]
            dest!: fold_join_keys_some_acc[where zs="[]" and zs'="[y]" and z="z", simplified]
            intro!: fold_join_keys_cong map_of_cong distinct_map_filter
            dest: set_zip_leftD)
      done
    subgoal   
      apply (metis (mono_tags, lifting) not_in_map_of)+
      done
    done
  subgoal 
    apply (auto simp: join_tuple_def Let_def map_of_filter map_upds_def fold_Cons_rev
    dest: set_zip_leftD
    elim!: trans[rotated]
    intro!: fold_join_keys_cong map_of_cong distinct_map_filter
    split: option.splits if_splits prod.splits)
    apply (metis (mono_tags, lifting) fold_dangling_same_acc
          fold_join_keys_some_acc_rev self_append_conv2)
     apply (metis (mono_tags, lifting) not_in_map_of)
    apply (metis (mono_tags, lifting) not_in_map_of)
    done
  done

lemma join_tuple_Some: "length a = length v
   \<Longrightarrow> length b = length w
   \<Longrightarrow> distinct a \<Longrightarrow> distinct b \<Longrightarrow>
  join_tuple a v b w = Some u \<longleftrightarrow>
  length u = length (sane_union a b) \<and>
  Map.empty(a [\<mapsto>] v) = (Map.empty(sane_union a b [\<mapsto>] u) |` set a) \<and>
  Map.empty(b [\<mapsto>] w) = (Map.empty(sane_union a b [\<mapsto>] u) |` set b)"
  apply (rotate_tac 1)
  apply (induction b w arbitrary: a v u rule: list_induct2)
   apply (simp_all add: join_tuple_id sane_union_Cons)
  subgoal
    by (auto simp: map_upds_eqD)
  subgoal premises prems for x xs y ys a v u
    using prems(1,3-)
      prems(2)[of "if x \<in> set a then a else a @ [x]" "if x \<in> set a then v else v @ [y]" u]
    apply (auto simp: join_tuple_Cons restrict_map_insert)
    apply (metis fun_upd_same)
    apply (metis fun_upd_same)
    subgoal 
      by (metis fun_upd_triv fun_upd_upd map_upds_apply_nontin restrict_out)
    subgoal
      by (metis fun_upd_triv fun_upd_upd map_upds_apply_nontin restrict_out)
    subgoal 
      by (metis fun_upd_eqD)
    subgoal
      by (metis fun_upd_eqD)
    subgoal
      by (metis fun_upd_triv fun_upd_upd map_upds_apply_nontin restrict_out)
    subgoal
      by (metis fun_upd_triv fun_upd_upd map_upds_apply_nontin restrict_out)
    subgoal
      by (metis (lifting) ext
          fun_upd_other[of _ x "[sane_union (a @ [x]) xs [\<mapsto>] u] |` set xs"
            "[sane_union (a @ [x]) xs [\<mapsto>] u] x"]
          fun_upd_other[of _ x "[xs [\<mapsto>] ys]" "Some y"]
          map_upds_apply_nontin[of _ xs "\<lambda>uu. None" ys]
          restrict_out[of _ "set xs" "[sane_union (a @ [x]) xs [\<mapsto>] u]"])
    done
  done

lemma join_op_step_Val:
  "wf_joini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f attrs bufs \<Longrightarrow> if k = 1 then wm_\<alpha> \<le> i else wm_\<beta> \<le> i \<Longrightarrow> length v = length (attrs k) \<Longrightarrow>
   step (join_op f attrs bufs) (input.Val k i v) = (out, M) \<Longrightarrow>
   \<exists>bufs'. M = join_op f attrs bufs' \<and>
     wf_joini wm_\<alpha> wm_\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
       (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> f attrs bufs' \<and>
     set out = {output.Val i u | u. \<exists>w. (w, i) \<in> (if k = 1 then ooov\<beta> else ooov\<alpha>) \<and>
       (let k' = (if k = 1 then 2 else 1) in
       length u = length (sane_union (attrs 1) (attrs 2)) \<and>
       Map.empty(attrs k [\<mapsto>] v) = (Map.empty(sane_union (attrs 1) (attrs 2) [\<mapsto>] u) |` set (attrs k)) \<and>
       Map.empty(attrs k' [\<mapsto>] w) = (Map.empty(sane_union (attrs 1) (attrs 2) [\<mapsto>] u) |` set (attrs k')))}"
  unfolding join_op.simps input.case if_True simp_thms prod.inject
  apply (erule conjE)
  apply hypsubst_thin
  apply (rule exI conjI refl)+
  apply (unfold wf_joini_def)
  apply (erule conjE)+
   apply (intro conjI)
          apply simp
         apply blast
        apply blast
       apply blast
      apply simp
     apply simp
  subgoal
    by (metis exhaust_2' length_fv_tra)
  subgoal premises prems
    using prems(1,2,4,8,9)
    unfolding add_to_buf_alt
    apply simp
    apply (intro conjI impI)
    apply (rule set_eqI)
    subgoal for vi
      apply (cases vi; cases "snd vi = i")
       apply (auto simp: set_eq_iff)
         apply (metis (lifting) option.simps(5))
      apply (metis (lifting) empty_iff option.collapse option.split_sels(1))
      done
    apply force
    done
  subgoal premises prems
    using prems(1,2,3,9,10)
    unfolding add_to_buf_alt
    apply simp
    apply (intro conjI impI)
    apply (rule set_eqI)
    subgoal for vi
      apply (cases vi; cases "snd vi = i")
       apply (auto simp: set_eq_iff intro: exhaust_2'[THEN disjE, of k])
       apply (metis (lifting) option.simps(5))
      apply (metis (lifting) empty_iff option.collapse option.split_sels(1))
      done
    apply force
    done
  subgoal premises prems
    using prems(1,2,3)
    apply (auto simp: join_with_buffer_rhs_def join_with_buffer_lhs_def get_buf_epoch_def add_to_buf_def Option.these_def
        dest!: not1_2_eq_2 not2_2_eq_1 join_tuple_Some[THEN iffD1, rotated -1])
             apply (metis (mono_tags, lifting) mem_Collect_eq option.simps(5) prod.case_eq_if prod.sel(1,2))
            apply (metis (mono_tags, lifting) mem_Collect_eq option.simps(5) prod.case_eq_if prod.sel(1,2))
           apply (metis (mono_tags, lifting) mem_Collect_eq option.simps(5) prod.case_eq_if prod.sel(1,2))
    subgoal for w u ws
      apply (rule exI[of _ w])
      apply (intro conjI)
         apply (metis (mono_tags, lifting) mem_Collect_eq prod.case option.simps(5))
        apply (smt (verit, ccfv_threshold) distinct_fv_tra join_tuple_Some mem_Collect_eq prod.case option.sel option.simps(5) prems(1,3) set_fv_tra)
       apply (smt (verit, ccfv_threshold) distinct_fv_tra join_tuple_Some mem_Collect_eq prod.case option.sel option.simps(5) prems(1,3) set_fv_tra)
      apply (smt (verit, ccfv_threshold) distinct_fv_tra join_tuple_Some mem_Collect_eq prod.case option.sel option.simps(5) prems(1,3) set_fv_tra)
      done
    subgoal for u w
      apply (rule imageI)
      apply (rule image_eqI[of _ _ "Some u"]; simp)
      apply (rule image_eqI[of _ _ "w"])
       apply (rule join_tuple_Some[THEN iffD2, symmetric]; simp)
       apply fastforce
      apply (smt (verit, best) empty_iff mem_Collect_eq not_None_eq prod.case option.simps(4,5))
      done
        apply (metis (mono_tags, lifting) mem_Collect_eq option.simps(5) prod.case_eq_if prod.sel(1,2))
       apply (metis (mono_tags, lifting) mem_Collect_eq option.simps(5) prod.case_eq_if prod.sel(1,2))
      apply (metis (mono_tags, lifting) mem_Collect_eq option.simps(5) prod.case_eq_if prod.sel(1,2))
    subgoal for w u ws
      apply (rule exI[of _ w])
      apply (intro conjI)
         apply (metis (mono_tags, lifting) mem_Collect_eq prod.case option.simps(5))
        apply (smt (verit, ccfv_threshold) distinct_fv_tra join_tuple_Some mem_Collect_eq prod.case option.sel option.simps(5) prems(1,3) set_fv_tra)
       apply (smt (verit, ccfv_threshold) distinct_fv_tra join_tuple_Some mem_Collect_eq prod.case option.sel option.simps(5) prems(1,3) set_fv_tra)
      apply (smt (verit, ccfv_threshold) distinct_fv_tra join_tuple_Some mem_Collect_eq prod.case option.sel option.simps(5) prems(1,3) set_fv_tra)
      done
    subgoal for u w
      apply (rule imageI)
      apply (rule image_eqI[of _ _ "Some u"]; simp)
      apply (rule image_eqI[of _ _ "w"])
       apply (rule join_tuple_Some[THEN iffD2, symmetric]; simp)
        apply fastforce
      apply (smt (verit, best) empty_iff mem_Collect_eq not_None_eq prod.case option.simps(4,5))
     done
    done
  done

lemma join_op_step_TS:
  "wf_joini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f attrs bufs \<Longrightarrow>
   step (join_op f attrs bufs) (input.TS i ts) = (out, M) \<Longrightarrow>
   M = join_op f attrs bufs \<and> wf_joini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f attrs bufs \<and> out = []"
  unfolding join_op.simps input.case by blast

lemma join_op_step_Adv:
  "wf_joini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f attrs bufs \<Longrightarrow> if k = 1 then wm_\<alpha> < i else wm_\<beta> < i \<Longrightarrow>
   step (join_op f attrs bufs) (input.Adv k i) = (out, M) \<Longrightarrow>
   \<exists>f' bufs'. M = join_op f' attrs bufs' \<and>
     (let wm_\<alpha>' = (if k = 1 then i else wm_\<alpha>); wm_\<beta>' = (if k = 2 then i else wm_\<beta>) in
     wf_joini wm_\<alpha>' wm_\<beta>' {(v,j) \<in> ooov\<alpha>. k = 2 \<longrightarrow> j \<ge> i}
       {(v,j) \<in> ooov\<beta>. k = 1 \<longrightarrow> j \<ge> i} \<alpha> \<beta> f' attrs bufs' \<and> out =
       (if min wm_\<alpha>' wm_\<beta>' > min wm_\<alpha> wm_\<beta> then [output.Adv (min wm_\<alpha>' wm_\<beta>')] else [])) \<and>
     f' = f(k := i) \<and>
     bufs' = clean_up_buffer2 bufs (\<lambda>k'. if k = k' then 0 else i)"
  unfolding join_op.simps input.case simp_thms prod.inject Let_def
  apply (erule conjE)
  apply hypsubst_thin
  apply (rule exI conjI refl)+
   apply (unfold wf_joini_def)
   apply (erule conjE)+
   apply (intro conjI)
          apply (auto split: option.splits dest!: not1_2_eq_2 not2_2_eq_1)
     apply (smt (verit, best) case_prodD case_prodI le_trans less_or_eq_imp_le mem_Collect_eq)
    apply (smt (verit, best) case_prodD case_prodI le_trans less_or_eq_imp_le mem_Collect_eq)
   apply (smt (verit, best) case_prodD case_prodI le_trans less_or_eq_imp_le mem_Collect_eq)
  apply (smt (verit, best) case_prodD case_prodI le_trans less_or_eq_imp_le mem_Collect_eq)
  done

fun valid_outputs where
  "valid_outputs j n [] = True"
| "valid_outputs j n (output.Val i v # os) = (j \<le> i \<and> length v = n \<and> valid_outputs j n os)"
| "valid_outputs j n (output.Adv i # os) = (j < i \<and> valid_outputs i n os)"

lemma valid_outputs_antimono: "valid_outputs i n os \<Longrightarrow> i \<ge> j \<Longrightarrow> valid_outputs j n os"
  by (induct i n os rule: valid_outputs.induct) auto

fun valid_inputs where
  "valid_inputs f attrs [] = True"
| "valid_inputs f attrs (input.Val k i v # is) = (f k \<le> i \<and> length v = length (attrs k) \<and> valid_inputs f attrs is)"
| "valid_inputs f attrs (input.Adv k i # is) = (f k < i \<and> valid_inputs (f(k := i)) attrs is)"
| "valid_inputs _ _ _ = False"

lemma valid_outputs_valid_inputs:
  "valid_outputs j n os \<Longrightarrow> j = f k \<Longrightarrow> n = length (attrs k) \<Longrightarrow> valid_inputs f attrs (map (oi k) os)"
  by (induct j n os arbitrary: f rule: valid_outputs.induct) auto

lemma valid_outputs_Vals:
  "\<forall>v \<in> set xs. length v = n \<Longrightarrow> i \<ge> j \<Longrightarrow> valid_outputs j n ys \<Longrightarrow>
  valid_outputs j n (map (output.Val i) xs @ ys)"
  by (induct xs) auto

lemma valid_inputs_Val_length:
  "valid_inputs f attrs is \<Longrightarrow> input.Val k i v \<in> set is \<Longrightarrow> length v = length (attrs k)"
  by (induct f attrs "is" rule: valid_inputs.induct) auto

lemma Max_insert_insert: "finite A \<Longrightarrow> Max (insert m (insert n A)) = Max (insert (max m n) A)"
  by (metis Max_insert Max_insert2 empty_iff empty_not_insert finite.insertI  max.assoc)

lemma join_op_steps:
  "wf_joini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f attrs bufs \<Longrightarrow> valid_inputs f attrs is \<Longrightarrow>
   steps (join_op f attrs bufs) is = (out, M) \<Longrightarrow>
   valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) out \<and>
   (\<exists>f' bufs'. M = join_op f' attrs bufs' \<and>
     wf_joini
     (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is}))
     (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})) 
     (ooov\<alpha> \<union> {(v, i). input.Val 1 i v \<in> set is})
     (ooov\<beta> \<union> {(v, i). input.Val 2 i v \<in> set is}) \<alpha> \<beta> f' attrs bufs')"
proof (induct f attrs "is" arbitrary: bufs out M wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> rule: valid_inputs.induct)
  case (2 f attrs k i v "is")
  then have wm_alt: "wm_\<alpha> = f 1" "wm_\<beta> = f 2"
    by (metis wf_joini_def)+
  then obtain out' M' where out'_M': "step (join_op f attrs bufs) (input.Val k i v) = (out', M')"
    by fastforce
  then obtain bufs' where step1: "M' = join_op f attrs bufs'"
     "wf_joini wm_\<alpha> wm_\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> f attrs bufs'"
     "set out' = {output.Val i u |u.
        \<exists>w. (w, i) \<in> (if k = 1 then ooov\<beta> else ooov\<alpha>) \<and>
        (let k' = if k = 1 then 2 else 1
         in length u = length (sane_union (attrs 1) (attrs 2)) \<and>
            [attrs k [\<mapsto>] v] = [sane_union (attrs 1) (attrs 2) [\<mapsto>] u] |` set (attrs k) \<and>
            [attrs k' [\<mapsto>] w] = [sane_union (attrs 1) (attrs 2) [\<mapsto>] u] |` set (attrs k'))}"
    using 2(3) join_op_step_Val[where k=k and i=i and v=v and out=out' and M=M', OF 2(2)]
    by (auto simp: wm_alt dest!: not1_2_eq_2 split: if_splits)
  from 2(3) 2(1)[OF step1(2) _ prod.collapse[symmetric]] obtain f'' bufs'' where steps:
    "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) (fst (steps (join_op f attrs bufs') is))"
    "snd (steps (join_op f attrs bufs') is) = join_op f'' attrs bufs''"
    "wf_joini (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is}))
         (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is}))
         ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union>
          {a. case a of (v, i) \<Rightarrow> input.Val 1 i v \<in> set is})
         ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union>
          {a. case a of (v, i) \<Rightarrow> input.Val 2 i v \<in> set is})
         \<alpha> \<beta> f'' attrs bufs''"
    by auto
  have *: "insert (v, i) (ooov \<union> {a. input.Val k (snd a) (fst a) \<in> set is}) =
    ooov \<union> {a. snd a = i \<and> fst a = v \<or> input.Val k (snd a) (fst a) \<in> set is}" for ooov k
    by auto
  from 2(3,4) out'_M' step1(1,3) steps show ?case
    by (cases "k = 1")
      (auto simp: * steps_Cons split_beta wm_alt set_eq_iff image_iff dest!: not1_2_eq_2 intro!: valid_outputs_Vals exI[where x=f''] exI[where x=bufs''])
next
  case (3 f attrs k i "is")
  let ?wm_\<alpha> = "if k = 1 then i else wm_\<alpha>"
  let ?wm_\<beta> = "if k = 2 then i else wm_\<beta>"
  let ?m = "min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)"
  from 3 have wm_alt: "wm_\<alpha> = f 1" "wm_\<beta> = f 2"
    by (metis wf_joini_def)+
  then obtain out' M' where out'_M': 
    "step (join_op f attrs bufs) (input.Adv k i) = (out', M')"
    by simp
  then obtain f' bufs' where step1:
    "M' = join_op f' attrs bufs'"
    "wf_joini ?wm_\<alpha> ?wm_\<beta> {(v,j) \<in> ooov\<alpha>. k = 2 \<longrightarrow> j \<ge> i} {(v,j) \<in> ooov\<beta>. k = 1 \<longrightarrow> j \<ge> i} \<alpha> \<beta> f' attrs bufs'"
    "out' = (if ?m > min wm_\<alpha> wm_\<beta> then [output.Adv ?m] else [])"
    and f'_f: "f' = f(k := i)"
    and bufs'_buf: "bufs' = clean_up_buffer2 bufs (\<lambda>k'. if k = k' then 0 else i)"
    using 3(3) join_op_step_Adv[OF 3(2) _ out'_M']
    by (auto simp: wm_alt clean_up_buffer2_def Let_def dest!: not1_2_eq_2 split: if_splits)
  from 3(3) 3(1)[OF step1(2)[unfolded f'_f] _ prod.collapse[symmetric]] obtain f'' bufs'' where steps:
     "valid_outputs ?m (length (sane_union (attrs 1) (attrs 2))) (fst (steps (join_op f' attrs bufs') is))"
     "snd (steps (join_op f' attrs bufs') is) = join_op f'' attrs bufs''"
     "wf_joini
            (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)}))
            (Max (insert (if k = 2 then i else wm_\<beta>) {ia.  input.Adv 2 ia \<in> set (input.Adv k i # is)}))
            ({(v,j) \<in> ooov\<alpha>. k = 2 \<longrightarrow> j \<ge> i} \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)})
            ({(v,j) \<in> ooov\<beta>. k = 1 \<longrightarrow> j \<ge> i} \<union> {(v, ia).  input.Val 2 ia v  \<in> set (input.Adv k i # is)})
            \<alpha> \<beta> f'' attrs bufs''"
    by (auto simp del: fun_upd_apply simp add: f'_f Collect_disj_eq split: if_splits)
  moreover have "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) out"
    using
      steps(1) step1(3) 3(3)
      3(4)[symmetric, THEN arg_cong[where f=fst]]
      out'_M'[symmetric, THEN arg_cong[where f=fst]]
    by (auto simp: steps_Cons split_beta f'_f bufs'_buf wm_alt split: if_splits)
  ultimately show ?case
    using step1(1,3) 3(3)
      3(4)[symmetric, THEN arg_cong[where f=fst]]
      3(4)[symmetric, THEN arg_cong[where f=snd]]
      out'_M'[symmetric, THEN arg_cong[where f=fst]]
      out'_M'[symmetric, THEN arg_cong[where f=snd]]
    using [[simproc add: finite_Collect]]
    apply (auto simp add: steps_Cons Let_def split_beta Collect_disj_eq wm_alt
        split: if_splits
        intro!: exI[where x = f''] exI[where x = bufs''])
        apply (erule wf_joini_clean; auto?)
             apply (subst Max_insert_insert; auto simp: finite_vimageI inj_on_def)
            apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_joini_def)
           apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_joini_def)
          apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_joini_def)
         apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_joini_def)
        apply (subst (asm) Max_le_iff; auto simp: finite_vimageI inj_on_def)
       apply (erule wf_joini_clean; auto?)
            apply (subst Max_insert_insert; auto simp: finite_vimageI inj_on_def)
           apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_joini_def)
          apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_joini_def)
         apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_joini_def)
        apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_joini_def)
       apply (subst (asm) Max_le_iff; auto simp: finite_vimageI inj_on_def)
      apply (erule wf_joini_clean; auto?)
           apply (subst Max_insert_insert; auto simp: finite_vimageI inj_on_def)
          apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_joini_def)
         apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_joini_def)
        apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_joini_def)
       apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_joini_def)
      apply (subst (asm) Max_le_iff; auto simp: finite_vimageI inj_on_def)
     apply (erule wf_joini_clean; auto?)
          apply (subst Max_insert_insert; auto simp: finite_vimageI inj_on_def)
         apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_joini_def)
        apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_joini_def)
       apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_joini_def)
      apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_joini_def)
     apply (subst (asm) Max_le_iff; auto simp: finite_vimageI inj_on_def)
    apply (erule wf_joini_clean; auto?)
       apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_joini_def)
      apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_joini_def)
     apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_joini_def)
    apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_joini_def)
    done
qed force+

lemma extend_pinput_wm_pred: "extend_pinput input \<pi> = Some \<pi>' \<Longrightarrow> wm_pred \<pi> \<le> wm_pred \<pi>'"
  apply (transfer fixing: input)
  apply (cases input)
  apply auto []
  apply (metis dual_order.refl fst_conv option.discI option.inject pinput.simps(10))
  apply (metis (lifting) dual_order.refl fst_conv option.discI option.inject pinput.simps(10))
  apply (metis (lifting) dual_order.refl fst_conv option.discI option.inject pinput.simps(10))
  apply (metis (no_types, lifting) dual_order.refl fst_conv option.distinct(1) option.inject pinput.simps(10))
  apply (smt (verit, del_insts) append.right_neutral append_eq_append_conv_if append_is_Nil_conv fst_conv nat_le_linear
      option.discI option.sel pinput.simps(11) split_beta)
  apply (auto simp add: extend_pinput_TS_wm_pred split: if_splits)
  done


lemma finite_ooo\<tau>: "finite {i. ooo\<tau> \<pi> i \<noteq> None}"
  by (rule finite_subset[of _ "{0..< ooolength \<pi>}"])
     (auto simp: ooo\<tau>_Some_le_ooolength)

lemma ooo\<tau>_wm_pred_some: "0 < wm_pred \<pi> \<Longrightarrow> ooo\<tau> \<pi> (Max {i. ooo\<tau> \<pi> i \<noteq> None}) \<noteq> None"
proof - 
  assume somes: "0 < wm_pred \<pi>"
  from somes have has_somes: "\<exists>i. ooo\<tau> \<pi> i \<noteq> None"
    apply (auto simp: wm_pred_def ooo\<tau>_def)
    by (metis nonzero_wm_pred_ooo\<tau> not_None_eq ooo\<tau>.rep_eq wm_pred.rep_eq)
  from has_somes have non_empty: "{i. ooo\<tau> \<pi> i \<noteq> None} \<noteq> {}" by simp
  from non_empty have "\<exists>j. j = (Max {i. ooo\<tau> \<pi> i \<noteq> None})" by simp
  then obtain j where j_def: "j = (Max {i. ooo\<tau> \<pi> i \<noteq> None})"  by force
  then have "ooo\<tau> \<pi> j \<noteq> None" using Max_in[OF finite_ooo\<tau> non_empty] by auto  
  then show "ooo\<tau> \<pi> (Max {i. ooo\<tau> \<pi> i \<noteq> None}) \<noteq> None"
    unfolding j_def .
qed

definition "ooolowertp \<pi> j = Max {i. i \<le> j \<and> ooo\<tau> \<pi> i \<noteq> None}"

lemma ooolowertp_le: "0 < wm_pred \<pi> \<Longrightarrow> ooolowertp \<pi> j \<le> j"
proof - 
  assume somes: "0 < wm_pred \<pi>"
  from somes have has_somes: "ooo\<tau> \<pi> 0 \<noteq> None"
    apply (auto simp: wm_pred_def ooo\<tau>_def)
    by (metis nonzero_wm_pred_ooo\<tau> not_None_eq ooo\<tau>.rep_eq wm_pred.rep_eq) 
  then show ?thesis
    unfolding ooolowertp_def
    by (metis (mono_tags, lifting) Collect_mono_iff Max_in bot_least finite_ooo\<tau> finite_subset le_0_eq mem_Collect_eq)
qed

lemma mono_Max_commute:
  assumes mono: "mono_on A f"
  assumes "finite A" and "A \<noteq> {}"
  shows "f (Max A) = Max (f ` A)"
proof (rule linorder_class.Max_eqI [symmetric])
  from \<open>finite A\<close> show "finite (f ` A)" by simp
  from assms show "f (Max A) \<in> f ` A" by simp
  fix x
  assume "x \<in> f ` A"
  then obtain y where "y \<in> A" and "x = f y" ..
  with assms have "y \<le> Max A" by auto
  with mono have "f y \<le> f (Max A)" unfolding mono_on_def
    by (simp add: \<open>y \<in> A\<close> assms(2,3))
  with \<open>x = f y\<close> show "x \<le> f (Max A)" by simp
qed

lemma mono_Max_commute_postproc:
  assumes mono: "mono_on A (g o f)" and iso: "\<And>x. g (h x) = x" 
  and inj: "\<And>x y. x \<in> f ` A \<Longrightarrow> y \<in> range h \<Longrightarrow> g x = g y \<Longrightarrow> x = y"
  and "finite A" and "A \<noteq> {}"
  shows "f (Max A) = h (Max ((g o f) ` A))"
  by (rule inj) (auto simp: assms mono_Max_commute[OF assms(1,4,5), simplified] intro!: imageI)

lemma ooolowertp_not_None: "0 < wm_pred \<pi> \<Longrightarrow> ooo\<tau> \<pi> (ooolowertp \<pi> j) = Some (ooolower \<pi> j)"
proof - 
  assume somes: "0 < wm_pred \<pi>"
  from somes have has_somes: "ooo\<tau> \<pi> 0 \<noteq> None"
    apply (auto simp: wm_pred_def ooo\<tau>_def)
    by (metis nonzero_wm_pred_ooo\<tau> not_None_eq ooo\<tau>.rep_eq wm_pred.rep_eq) 
  then show ?thesis
    unfolding ooolowertp_def ooolower_def Option.these_def
    apply (subst mono_Max_commute_postproc[where f="ooo\<tau> \<pi>" and g = the and h = Some])
        apply (auto simp: mono_on_def ooo\<tau>_Some_mono intro!: Max_eq_if)
    done
qed

lemma ooo\<tau>_wm_pred_leq: "0 < wm_pred \<pi>' \<Longrightarrow> k < wm_pred \<pi>' \<Longrightarrow> ooo\<tau> \<pi>' k = Some \<tau>2
 \<Longrightarrow> enat \<tau>2  \<le> enat (the (ooo\<tau> \<pi>' (Max {i. ooo\<tau> \<pi>' i \<noteq>  None}))) + right x2"
proof -
  assume as1: "0 < wm_pred \<pi>'" and as2: "k < wm_pred \<pi>'" and as3: "ooo\<tau> \<pi>' k = Some \<tau>2"
  then have I_pos: "right x2 \<ge> 0" by simp
  from as1 as2 as3 have k_in: "k \<in> {i. ooo\<tau> \<pi>' i \<noteq>  None}" by simp
  then have k_leq_max: "k \<le> (Max {i. ooo\<tau> \<pi>' i \<noteq>  None})" using Max_ge[OF finite_ooo\<tau> k_in] by auto
  from as3 k_leq_max have r2_leq: "enat \<tau>2 \<le> enat (the (ooo\<tau> \<pi>' (Max {i. ooo\<tau> \<pi>' i \<noteq>  None})))" 
    by (metis (no_types, lifting) Collect_cong as1 enat_ord_simps(1) ooo\<tau>_Some_mono ooo\<tau>_wm_pred_some option.collapse)
  from I_pos r2_leq show "enat \<tau>2 \<le> enat (the (ooo\<tau> \<pi>' (Max {i. ooo\<tau> \<pi>' i \<noteq>  None}))) + right x2"
    by auto (simp add: add.commute add_increasing)
qed

(*
lemma extend_pinput_TS_wm: "extend_pinput (TS i t) \<pi> = Some \<pi>' \<Longrightarrow> wm \<pi>' \<alpha> = wm \<pi> \<alpha>"
proof (induct \<alpha>)
  case (Pred p ts)
  then show ?case
    by (simp add: extend_pinput_TS_wm_pred)
next
  case (Until \<alpha> I \<beta>)
  then have wm_pred: "wm_pred \<pi>' = wm_pred \<pi>"
    by (simp add: extend_pinput_TS_wm_pred)
  define wm_\<alpha> and wm_\<beta>  where "wm_\<alpha> = wm \<pi> \<alpha>" "wm_\<beta> = wm \<pi> \<beta>"
  with Until have *: "wm \<pi>' \<alpha> = wm_\<alpha>" "wm \<pi>' \<beta> = wm_\<beta>" "wm \<pi> \<alpha> = wm_\<alpha>" "wm \<pi> \<beta> = wm_\<beta>"
    by auto
  have **: "ooo\<tau> \<pi>' j = Some u \<longleftrightarrow> (ooo\<tau> \<pi> j = Some u \<or> j = i \<and> t = u)" for j u
    sorry
  show ?case
    unfolding * wm.simps wm_pred
    apply (intro if_cong; simp add: ** )+
    sorry
qed auto
*)
(*
lemma "extend_pinput input \<pi> = Some \<pi>' \<Longrightarrow> wm \<pi>' \<alpha> = wm \<pi> \<alpha>"
proof (induct \<alpha>)
  case (Until \<alpha> I \<beta>)
  define wm_\<alpha> and wm_\<beta>  where "wm_\<alpha> = wm \<pi> \<alpha>" "wm_\<beta> = wm \<pi> \<beta>"
  with Until have *: "wm \<pi>' \<alpha> = wm_\<alpha>" "wm \<pi>' \<beta> = wm_\<beta>" "wm \<pi> \<alpha> = wm_\<alpha>" "wm \<pi> \<beta> = wm_\<beta>"
    by auto
  from Until.prems show ?case
    unfolding * wm.simps
    apply (intro if_cong arg_cong[where f = "\<lambda>X. \<Sqinter> X"] set_eqI; simp)+
    apply transfer
    apply (auto 0 0 simp: Let_def eq_onp_def wm_pred.abs_eq ooo\<tau>.abs_eq ooolength.abs_eq ooo\<Gamma>.abs_eq
      split: if_splits pinput.splits)
    sorry
qed auto
          apply auto
  subgoal premises prems for \<alpha> I \<beta>
    apply (auto intro!: arg_cong[where f="\<lambda>X. \<Sqinter> X"])
*)

lemma extend_pinput_ooo\<tau>_Some: "extend_pinput input \<pi> = Some \<pi>' \<Longrightarrow> ooo\<tau> \<pi> k = Some \<tau>' \<Longrightarrow> ooo\<tau> \<pi>' k = Some \<tau>'"
  by (transfer fixing: input k \<tau>')
    (auto split: if_splits pinput.splits simp: Let_def wm_pred.abs_eq ooolength.abs_eq ooo\<tau>.abs_eq eq_onp_def nth_append
    safe_list_update_def nth_list_update_alt)

lemma ooolower_ge: "k < j \<Longrightarrow> ooo\<tau> \<pi> k = Some \<tau>' \<Longrightarrow> \<tau>' \<le> ooolower \<pi> j"
  unfolding ooolower_def using nat_less_le
  by (subst Max_ge_iff) (fastforce simp: Option.these_def)+

lemma extend_pinput_wm: "extend_pinput input \<pi> = Some \<pi>' \<Longrightarrow> wm \<pi> \<alpha> \<le> wm \<pi>' \<alpha>"
  apply (induct \<alpha>)
  apply (auto simp: extend_pinput_wm_pred)
  apply (metis extend_pinput_wm_pred linorder_not_less)
  apply (rule cInf_mono)
  apply auto
  apply (rule exI[of _ "Max {i. ooo\<tau> \<pi>' i \<noteq> None}"])
  apply (rule exI[of _ "the (ooo\<tau> \<pi>' (Max {i. ooo\<tau> \<pi>' i \<noteq> None}))"])
   apply (intro conjI allI impI)

  subgoal premises prems
    using prems(5)
    by (metis ooo\<tau>_wm_pred_some option.collapse)

  subgoal premises prems
    using prems(5,8,9)
    using ooo\<tau>_wm_pred_leq by blast

  subgoal premises prems for \<alpha> I \<beta> j \<tau>
    using prems
    apply (intro exI[of _ "ooolowertp \<pi> j"])
    apply (rule conjI)
    apply (rule exI[of _ "ooolower \<pi> j"])
     apply (rule conjI)
      apply (erule ooolowertp_not_None)
     apply safe
    subgoal for k \<tau>'
      apply (cases "k < j")
      subgoal
        apply (drule (1) ooolower_ge[of k j])
        apply (meson add_increasing2 enat_ord_simps(1) zero_le)
        done
      apply (drule spec2[of _ k \<tau>'])
      apply (rule order_trans)
       apply (erule mp)
       apply (intro conjI)
      using extend_pinput_wm_pred apply fastforce
         apply simp
        apply simp
       apply (erule (1) extend_pinput_ooo\<tau>_Some)
      apply (unfold not_less)
      apply (metis dual_order.strict_trans2 extend_pinput_ooo\<tau>_Some nonzero_wm_pred_ooo\<tau> ooo\<tau>_Some_eq_ooolower option.collapse order_le_less)
      done
    apply (erule ooolowertp_le)
    done
  done

lemma extend_pinput_ooo\<Gamma>: "extend_pinput input \<pi> = Some \<pi>' \<Longrightarrow> ooo\<Gamma> \<pi> i \<subseteq> ooo\<Gamma> \<pi>' i"
  by transfer (auto simp: Let_def eq_onp_def wm_pred.abs_eq ooo\<tau>.abs_eq ooolength.abs_eq ooo\<Gamma>.abs_eq
    safe_list_update_def nth_append nth_list_update_alt
    split: if_splits pinput.splits)

lemma extend_pinput_ooolower_eq: "extend_pinput input \<pi> = Some \<pi>' \<Longrightarrow> i < wm_pred \<pi>  \<Longrightarrow> ooolower \<pi>' i = ooolower \<pi> i"
  using ooo\<tau>_Some_eq_ooolower
  by (metis extend_pinput_ooo\<tau>_Some nonzero_wm_pred_ooo\<tau> option.exhaust)

lemma extend_pinput_oooupper_eq: "extend_pinput input \<pi> = Some \<pi>' \<Longrightarrow> i < wm_pred \<pi> \<Longrightarrow> oooupper \<pi>' i = oooupper \<pi> i"
  using ooo\<tau>_Some_eq_oooupper
  by (metis extend_pinput_ooo\<tau>_Some nonzero_wm_pred_ooo\<tau> option.exhaust)

lemma extend_ooolower_max: "extend_pinput input \<pi> = Some \<pi>' \<Longrightarrow> x \<le> i \<Longrightarrow>
           Some y = ooo\<tau> \<pi> x \<Longrightarrow> the (ooo\<tau> \<pi> x) \<le> Max (insert 0 (the ` {x. (\<exists>xa\<le>i. x = ooo\<tau> \<pi>' xa) \<and> (\<exists>y. x = Some y)}))"
proof -
  assume y_org: "Some y = ooo\<tau> \<pi> x" and extend: "extend_pinput input \<pi> = Some \<pi>'" and x_leq: "x \<le> i"
  from y_org extend x_leq have contains: "ooo\<tau> \<pi> x \<in> {x. (\<exists>xa\<le>i. x = ooo\<tau> \<pi>' xa) \<and> (\<exists>y. x = Some y)}"
    by (smt (verit, best) extend_pinput_ooo\<tau>_Some mem_Collect_eq)
  then have y_geq_0: "y \<ge> 0" by blast
  from y_org extend x_leq y_geq_0 contains have contains2: 
    "y \<in> (insert 0 (the ` {x. (\<exists>xa\<le>i. x = ooo\<tau> \<pi>' xa) \<and> (\<exists>y. x = Some y)}))"
    by (metis (no_types, lifting) image_eqI insert_iff option.sel)
  from y_org extend x_leq y_geq_0 contains contains2 show ?thesis by auto
qed

lemma extend_pinput_ooolower_leq: "extend_pinput input \<pi> = Some \<pi>' \<Longrightarrow> ooolower \<pi>' i \<ge> ooolower \<pi> i"
  unfolding ooolower_def by (auto simp: Option.these_def image_iff extend_ooolower_max)

lemma extend_pinput_oooupper_leq: "extend_pinput input \<pi> = Some \<pi>' \<Longrightarrow> oooupper \<pi>' i \<le> oooupper \<pi> i"
  unfolding oooupper_def
  apply (auto simp: Option.these_def image_iff intro!: Min_antimono)
  apply (metis extend_pinput_ooo\<tau>_Some ooo\<tau>_Some_le_ooolength option.distinct(1))
  apply (rule finite_surj[where f="enat o the o ooo\<tau> \<pi>'"])
   apply (rule finite_Collect_less_nat[where k="ooolength \<pi>'"])
  by auto


lemma yyy: "0 < wm_pred \<pi> \<Longrightarrow>
    \<forall>a. (\<exists>x\<le>i. a = ooo\<tau> \<pi> x) \<and> (\<exists>y. a = Some y) \<longrightarrow> the a \<le> \<tau>0
\<Longrightarrow> ooo\<tau> \<pi> i = Some \<tau>1 \<Longrightarrow> \<tau>1 \<le> \<tau>0"
  by fastforce


lemma extend_pinput_ooomon:
  assumes "extend_pinput input \<pi> = Some \<pi>'"
  shows "ooomon \<pi> v i \<alpha> \<Longrightarrow> ooomon \<pi>' v i \<alpha>"
    "ooomon \<pi>' v i \<alpha> \<Longrightarrow> \<not> ooomon \<pi> v i \<alpha> \<Longrightarrow> i \<ge> wm \<pi> \<alpha>"
  using assms
proof (induct \<alpha> arbitrary: i v)
  case (Pred p ts)
  {
    case 1
    then show ?case by (auto dest: extend_pinput_ooo\<Gamma>)
  next
    case 2
    then show ?case
      unfolding wm.simps ooomon.simps
      apply transfer
      apply (auto simp: Let_def eq_onp_def wm_pred.abs_eq ooo\<tau>.abs_eq ooolength.abs_eq ooo\<Gamma>.abs_eq
    safe_list_update_def nth_append nth_list_update_alt
    split: if_splits pinput.splits)
      done
  }
next
  case (AntiJoin \<alpha>1 \<alpha>2)
  {
    case 1
    with AntiJoin extend_pinput_wm[of input \<pi> \<pi>'] show ?case
      apply auto
      apply (meson linorder_not_less)
      using order_less_le_trans apply blast
      done
  next
    case 2
    with AntiJoin show ?case by (fastforce simp: min_def)
  }
next
  case (Union \<alpha>1 \<alpha>2)
  {
    case 1
    then show ?case
      using extend_pinput_wm[of input \<pi> \<pi>']
      apply auto
      using Union.hyps(1) apply blast
      using Union.hyps(3) by auto
  next
    case 2
    then show ?case
      by (metis Union.hyps(2,4) min_le_iff_disj ooomon.simps(4) wm.simps(4))
  }
next
  case (Since \<alpha> I \<beta>)
  {
    case 1
    then show ?case
      by (smt (verit) Since.hyps(1,3) dual_order.trans
          extend_pinput_ooolower_leq extend_pinput_oooupper_leq
          ooomon.simps(8))
  next
    case 2 
    with Since[where v="v"] show ?case
      apply (auto)
      subgoal for j
        apply (cases "ooomon \<pi> v j \<beta>")
         apply auto
         apply (drule spec)
         apply (drule mp)
          apply assumption
         apply auto
        subgoal for \<tau> \<tau>'
          apply (rule ccontr)
          apply (simp add: not_le)
          by (smt (verit, del_insts) extend_pinput_ooolower_eq
              extend_pinput_oooupper_eq le_trans linorder_not_less
              wm_wm_pred)
        subgoal
          apply (rule ccontr)
          apply (simp add: not_le)
          apply (smt (verit, del_insts) extend_pinput_ooolower_eq
              extend_pinput_oooupper_eq le_trans linorder_not_less
              wm_wm_pred)
          done
        apply (metis greaterThanAtMost_iff linorder_not_le   min.strict_boundedE min_absorb2)
        apply (meson le_trans min.cobounded2)
        done
      done
  }
next
  case (Until \<alpha> I \<beta>)
  {
    case 1
    then show ?case
      by (smt (verit, ccfv_threshold) Until.hyps(1,3) extend_pinput_ooolower_leq
          extend_pinput_oooupper_leq min_absorb2 min_le_iff_disj ooomon.simps(9))
  next
    case 2 
    with Until[where v="v"] show ?case
      unfolding wm.simps ooomon.simps
      apply auto
       subgoal for j
        apply (cases "ooomon \<pi> v j \<beta>")
         apply auto
         apply (drule spec)
         apply (drule mp)
          apply assumption
          apply auto
         subgoal for \<tau> \<tau>'
          apply (rule ccontr)
           apply (simp add: not_le)
           
           find_theorems "\<Sqinter> _ > _"
           sorry
         subgoal for \<tau>0 \<tau>1
           unfolding ooolower_def oooupper_def
           apply (auto simp: not_le image_iff Option.these_def)
           
          
           thm ooolowertp_le
           
           thm exI[where ?P="ooo\<tau> \<pi>" and ?x="i"]
           find_theorems "\<Sqinter> _ \<le> _"
           find_theorems "0 < wm_pred _"
           find_theorems "ooolower" 
           
           sorry
         subgoal 
           sorry
         subgoal sorry

         sorry
       done
  }
qed fastforce+

lemma Adv_oi_iff[simp]: "input.Adv (k :: 2) i \<in> oi k' ` set out \<longleftrightarrow> (k = k' \<and> output.Adv i \<in> set out)"
  apply safe
  subgoal for x
    by (cases "x") (auto)
  subgoal for x
    by (cases "x") (auto)
  by force

lemma Val_oi_iff[simp]: "input.Val (k :: 2) i v \<in> oi k' ` set out \<longleftrightarrow> (k = k' \<and> output.Val i v \<in> set out)"
  apply safe
  subgoal for x
    by (cases "x") (auto)
  subgoal for x
    by (cases "x") (auto)
  by force

lemma Max_insert_Adv_eq:
  assumes "{i. Adv i \<in> set out} = {m'} - {m}" "\<And>i. i \<in> A \<longleftrightarrow> Adv i \<in> set out" "m \<le> m'"
  shows "Max (insert m A) = m'"
  using assms
  apply (intro Max_eqI)
  apply (metis (lifting) finite_insert finite_nat_set_iff_bounded
      insert_compr mem_Collect_eq set_diff_eq)
   apply fast
  apply auto
  done

lemma extend_pinput_oooverdicts:
  assumes "extend_pinput input \<pi> = Some \<pi>'"
  shows "oooverdicts \<pi> \<alpha> \<subseteq> oooverdicts \<pi>' \<alpha>"
  using assms by (auto simp: oooverdicts_def dest: extend_pinput_ooomon)

(*
lemma
  assumes
    ext: "extend_pinput input \<pi> = Some \<pi>'" and
    out: "{(v, i). Val i v \<in> set out_\<beta>} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
         "{(v, i). Val i v \<in> set out_\<alpha>} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>" and
    adv: "{i. Adv i \<in> set out_\<alpha>} = {wm \<pi>' \<alpha>} - {wm \<pi> \<alpha>}"
         "{i. Adv i \<in> set out_\<beta>} = {wm \<pi>' \<beta>} - {wm \<pi> \<beta>}"
  shows "wf_joini
        (Max (insert (wm \<pi> \<alpha>) {i. input.Adv (1 :: 2) i \<in> oi 2 ` set out_\<beta> \<or> input.Adv (1 :: 2) i \<in> oi 1 ` set out_\<alpha>}))
        (Max (insert (wm \<pi> \<beta>) {i. input.Adv (2 :: 2) i \<in> oi 2 ` set out_\<beta> \<or> input.Adv (2 :: 2) i \<in> oi 1 ` set out_\<alpha>}))
        (oooverdicts \<pi> \<alpha> \<union> {(v, i). input.Val (1 :: 2) i v \<in> oi 2 ` set out_\<beta> \<or> input.Val (1 :: 2) i v \<in> oi 1 ` set out_\<alpha>})
        (oooverdicts \<pi> \<beta> \<union> {(v, i). input.Val (2 :: 2) i v \<in> oi 2 ` set out_\<beta> \<or> input.Val (2 :: 2) i v \<in> oi 1 ` set out_\<alpha>})
        \<alpha> \<beta> f attrs bufs \<Longrightarrow>
       wf_join \<pi>' \<alpha> \<beta> f attrs bufs"
  using assms
  apply (simp add: wf_joini_def wf_join_def)
  apply safe
  subgoal
    apply (rule Max_insert_Adv_eq)
      apply assumption
    apply (auto simp: Adv_oi_iff) []
       apply (metis extend_pinput_wm)
    done
  subgoal
    apply (rule Max_insert_Adv_eq)
      apply assumption
    apply (auto simp: Adv_oi_iff) []
       apply (metis extend_pinput_wm)
    done
  subgoal using extend_pinput_ooomon(1) oooverdicts_def by auto
  oops
*)

lemma wf_joinI: "wf_joini (wm \<pi> \<alpha>) (wm \<pi> \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta> f attrs bufs \<Longrightarrow>
  wf_join \<pi> \<alpha> \<beta> f attrs bufs"
  by (auto simp: wf_joini_def wf_join_def)

lemma valid_inputs_irrelevant_upd:
  "valid_inputs f attrs xs \<Longrightarrow> \<forall>y\<in>set xs. \<not> input.is_TS y \<and> k \<noteq> inp y \<Longrightarrow> valid_inputs (f(k := i)) attrs xs"
  by (induct f attrs xs rule: valid_inputs.induct) (auto simp: fun_upd_twist)

lemma valid_inputs_append:
  "valid_inputs f attrs xs \<Longrightarrow> valid_inputs f attrs ys \<Longrightarrow> (\<forall>x \<in> set xs. \<forall>y \<in> set ys. \<not> input.is_TS x \<and> \<not> input.is_TS y \<and> inp x \<noteq> inp y) \<Longrightarrow>
   valid_inputs f attrs (xs @ ys)"
  by (induct f attrs xs rule: valid_inputs.induct) (auto dest: valid_inputs_irrelevant_upd)

lemma inp_oi[simp]: "inp (oi k x) = k"
  by (cases x) auto

lemma not_is_TS_oi[simp]: "\<not> input.is_TS (oi k x)"
  by (cases x) auto

lemma ooomon_correct: "wf_state \<pi> M \<phi> \<Longrightarrow> wf_tra \<phi> \<Longrightarrow> extend_pinput input \<pi> = Some \<pi>' \<Longrightarrow> step M input = (out, M') \<Longrightarrow> 
  wf_state \<pi>' M' \<phi> \<and>
  valid_outputs (wm \<pi> \<phi>) (card (FV_tra \<phi>)) out \<and>
  {(v, i). Val i v \<in> set out} = oooverdicts \<pi>' \<phi> - oooverdicts \<pi> \<phi> \<and>
  {i. Adv i \<in> set out} = {wm \<pi>' \<phi>} - {wm \<pi> \<phi>}"
proof (induct \<pi> M \<phi> arbitrary: input \<pi>' out M' rule: wf_state.induct)
  case (wf_Pred M_Pred pred terms \<pi>)
  then show ?case
    apply (cases input)
      apply (auto simp: oooverdicts_def extend_pinput_Val_wm_pred extend_pinput_TS_wm_pred extend_pinput_Adv_wm_pred
        extend_pinput_Adv_same extend_pinput_Val_wm_pred_le extend_pinput_Adv_wm_pred_le
        extend_pinput_Val_ooo\<Gamma> extend_pinput_Adv_ooo\<Gamma> extend_pinput_TS_ooo\<Gamma> split: if_splits option.splits intro!: wf_state.wf_Pred)
    subgoal for v i
      apply (drule match_NoneD)
       apply fastforce
      apply auto
      apply metis
      done
    subgoal for i v f
      apply (drule match_SomeD)
       apply (auto intro!: exI[of _ f])
      apply (auto simp: fv_tra_def)
      done
    subgoal for i v f f'
      apply (drule match_SomeD)
      apply auto
      apply (drule extend_pinput_Val_ooo\<Gamma>_new)
      apply (subgoal_tac "map (eval_trm f) terms = map (eval_trm f') terms")
       apply simp
      apply (rule map_cong[OF refl])
      apply (rule eval_trm_cong)
      apply (auto simp add: fv_tra_def sane_remdups_def)
      using trm.is_Const_def trm.is_Var_def apply force
      done
    subgoal for f f' i
      apply (drule spec[of _ f'])
      apply auto
      apply (drule match_SomeD)
       apply auto
      apply (erule notE)
      apply (rule map_cong)
      apply (auto simp add: fv_tra_def sane_remdups_def)
      using trm.is_Const_def trm.is_Var_def apply force
      done
    done  
next
  case (wf_Join M_Join M_\<alpha> M_\<beta> f attrs bufs \<pi> \<alpha> \<beta>)
  define out_\<alpha> where "out_\<alpha> = fst (step M_\<alpha> input)"
  define M_\<alpha>' where "M_\<alpha>' = snd (step M_\<alpha> input)"
  define out_\<beta> where "out_\<beta> = fst (step M_\<beta> input)"
  define M_\<beta>' where "M_\<beta>' = snd (step M_\<beta> input)"
  
  from wf_Join(3)[OF _ wf_Join(8), of out_\<alpha> M_\<alpha>']
       wf_Join(5)[OF _ wf_Join(8), of out_\<beta> M_\<beta>'] wf_Join(7)
  have wf: "wf_state \<pi>' M_\<alpha>' \<alpha>" "wf_state \<pi>' M_\<beta>' \<beta>" and
    valid: "valid_outputs (wm \<pi> \<alpha>) (card (FV_tra \<alpha>)) out_\<alpha>"
           "valid_outputs (wm \<pi> \<beta>) (card (FV_tra \<beta>)) out_\<beta>" and
    out: "{(v, i). Val i v \<in> set out_\<beta>} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
         "{(v, i). Val i v \<in> set out_\<alpha>} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>" and
    adv: "{i. Adv i \<in> set out_\<alpha>} = {wm \<pi>' \<alpha>} - {wm \<pi> \<alpha>}"
         "{i. Adv i \<in> set out_\<beta>} = {wm \<pi>' \<beta>} - {wm \<pi> \<beta>}"
    by (auto simp: out_\<alpha>_def out_\<beta>_def M_\<alpha>'_def M_\<beta>'_def)

  from valid wf_Join(6) have "valid_inputs f attrs (map (oi 2) out_\<beta>)" "valid_inputs f attrs (map (oi 1) out_\<alpha>)"
    by (elim valid_outputs_valid_inputs; simp add: wf_join_def)+

  define out_M' where "out_M' = steps (join_op f attrs bufs) (map (oi 2) out_\<beta>)"
  define out_M'' where "out_M'' = steps (snd out_M') (map (oi 1) out_\<alpha>)"

  have *: "oooverdicts \<pi> \<alpha> \<union> {(v, i). output.Val i v \<in> set out_\<alpha>} = oooverdicts \<pi>' \<alpha>"
    "oooverdicts \<pi> \<beta> \<union> {(v, i). output.Val i v \<in> set out_\<beta>} = oooverdicts \<pi>' \<beta>"
    using out wf_Join(8) by (auto dest: extend_pinput_oooverdicts)

  have "\<exists>f'' bufs''. snd out_M'' = join_op f'' attrs bufs'' \<and>
      wf_join \<pi>' \<alpha> \<beta> f'' attrs bufs''"
    unfolding out_M'_def out_M''_def
    using wf_Join(6)[THEN wf_joini_init, THEN join_op_steps[where ?is="map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>"]]
    apply (simp add: steps_append split_beta *)
    apply (drule meta_spec)
    apply (drule meta_mp)
    subgoal
      using valid wf_Join(6)
      apply (intro valid_inputs_append)
      apply (erule valid_outputs_valid_inputs; simp add: wf_join_def)
       apply (erule valid_outputs_valid_inputs; simp add: wf_join_def)
      apply simp
      done
    apply (drule meta_mp)
     apply (rule refl)
    apply (erule conjE exE)+
    apply (rule exI conjI)+
     apply assumption
    apply (subst (asm) (1 2) Max_insert_Adv_eq)
          apply (rule adv)
         apply simp
        apply (metis extend_pinput_wm wf_Join(8))
       apply (rule adv)
      apply simp
     apply (metis extend_pinput_wm wf_Join(8))
    apply (erule wf_joinI)
    done

  then obtain f'' bufs'' where
    join_op: "snd out_M'' = join_op f'' attrs bufs''" and
    wf_join: "wf_join \<pi>' \<alpha> \<beta> f'' attrs bufs''"
    by blast

  have "wf_state \<pi>' M' (Join \<alpha> \<beta>)"
    using wf_Join(9) unfolding wf_Join(1) comp_op.sel
    apply (simp add: enum_2' out_\<alpha>_def[symmetric] M_\<alpha>'_def[symmetric] out_\<beta>_def[symmetric] M_\<beta>'_def[symmetric])
    apply (drule conjunct2)
    apply hypsubst_thin
    apply (rule wf_state.wf_Join[OF _ wf wf_join])
     apply (rule arg_cong2[where f = comp_op])
     apply (use exhaust_2' in \<open>auto simp: fun_eq_iff\<close>) []
    apply (cases input)
    apply (use join_op in \<open>auto simp: out_M''_def out_M'_def steps_Cons\<close>)
    done

  moreover
  have "valid_outputs (wm \<pi> (Join \<alpha> \<beta>)) (card (FV_tra (Join \<alpha> \<beta>))) out"
    sorry

  moreover
  have "{(v, i). Val i v \<in> set out} = oooverdicts \<pi>' (Join \<alpha> \<beta>) - oooverdicts \<pi> (Join \<alpha> \<beta>)"
    sorry

  moreover
  have "{i. Adv i \<in> set out} = {wm \<pi>' (Join \<alpha> \<beta>)} - {wm \<pi> (Join \<alpha> \<beta>)}"
    sorry
  ultimately show "?case"
    by blast
qed


(* (p(x,y,z) OR q(x,y,x,z,5)) OR (p(x,z,y) OR p(y,x,z))*)
definition ex1 :: "tra" where
  "ex1 = Union (Union (Pred STR ''p'' [Formula.Var 0, Formula.Var 1, Formula.Var 2])
      (Pred STR ''q'' [Formula.Var 0, Formula.Var 1, Formula.Var 0, Formula.Var 2, Formula.Const (EInt 5)]))
    (Union (Pred STR ''p'' [Formula.Var 0, Formula.Var 2, Formula.Var 1])
      (Pred STR ''p'' [Formula.Var 1, Formula.Var 0, Formula.Var 2]))"

value "steps (build ex1)
  [pinput.Val STR ''p'' 11 (map EInt [1,2,3]),
   pinput.Val STR ''p'' 11 (map EInt [2,1,3]),
   pinput.Val STR ''q'' 12 (map EInt [1,2,3,4,5]),
   pinput.Val STR ''p'' 10 (map EInt [1,2,3]),
   pinput.Adv 10,
   pinput.Adv 11,
   pinput.Val STR ''q'' 12 (map EInt [1,2,1,4,5]),
   pinput.Val STR ''q'' 11 (map EInt [1,2,1,4,5]),
   pinput.Adv 12,
   pinput.Adv 13]"

definition ex21 :: "tra" where
  "ex21 = (Join (Pred STR ''p''  [Formula.Var 0, Formula.Var 1]) (Pred STR ''q'' [Formula.Var 1, Formula.Var 2])) "
value "fv_tra ((Pred STR ''p''  [Formula.Var 0, Formula.Var 1]))"
value "fv_tra ((Pred STR ''q''  [Formula.Var 1, Formula.Var 2]))"
value "join_with_buffer_lhs [1,2] [[2,3::nat]] [0,1] [1,2]"
value "join_with_buffer_rhs [1,2] [2,3] [0,1] [[1,2::nat]]"

(* (p(x,y) AND q(y,z)) AND (r(z,y,a) OR r(a,y,z))*)
definition ex2 :: "tra" where
  "ex2 = Join (Join (Pred STR ''p''  [Formula.Var 0, Formula.Var 1] ) (Pred STR ''q'' [Formula.Var 1, Formula.Var 2]))
    (Union (Pred STR ''r'' [Formula.Var 2, Formula.Var 1, Formula.Var 3]) (Pred STR ''r'' [Formula.Var 3, Formula.Var 1, Formula.Var 2])) "

value "steps (build ex21)
[
 pinput.Val STR ''q'' 11 (map EInt [2,3]), 
 pinput.Val STR ''p'' 11 (map EInt [1,2]),
 pinput.Val STR ''p'' 10 (map EInt [2,1]),
 pinput.Val STR ''q'' 10 (map EInt [1,2])
]"

(* (p(x,y,z) AND NOT q(z,x,x)*)
definition ex3 :: "tra" where
  "ex3 = AntiJoin (Pred STR ''p''  [Formula.Var 0, Formula.Var 1, Formula.Var 2] ) (Pred STR ''q'' [Formula.Var 2, Formula.Var 0, Formula.Var 0])"

value "proj_antijoin [Formula.Var 2, Formula.Var 0] [Formula.Var 0, Formula.Var 1, Formula.Var 2] [1,2,3 :: nat]"
value "steps (build ex3)
[
 pinput.Val STR ''p'' 11 (map EInt [1,2,3]),
 pinput.Val STR ''p'' 11 (map EInt [2,2,3]),
 pinput.Val STR ''q'' 11 (map EInt [3,1,1]),
 pinput.Val STR ''q'' 12 (map EInt [3,1,1]),
 pinput.Val STR ''q'' 12 (map EInt [3,2,2]),
 pinput.Adv 11,
 pinput.Val STR ''p'' 12 (map EInt [2,2,3]),
 pinput.Adv 12
]"

definition simple_since :: "tra" where
  "simple_since = Since (Pred STR ''a'' [Formula.Var 0] ) (interval 0 10) (Pred STR ''b'' [Formula.Var 0, Formula.Var 1])"
value "steps (build simple_since)
[
 pinput.TS 0 0,
 pinput.TS 1 1,
 pinput.TS 2 2,
 pinput.TS 3 3,
 pinput.TS 4 4,
 pinput.Val STR ''b'' 0 (map EInt [4,5]),
 pinput.Val STR ''a'' 0 (map EInt [4]),
 pinput.Val STR ''a'' 1 (map EInt [4]),
 pinput.Val STR ''b'' 1 (map EInt [4,5]),
 pinput.Val STR ''a'' 2 (map EInt [4]),
 pinput.Val STR ''b'' 3 (map EInt [4,6]),
 pinput.Val STR ''a'' 3 (map EInt [4]),
 pinput.Val STR ''a'' 4 (map EInt [4])
]"

definition simple_until :: "tra" where
  "simple_until = Until (Pred STR ''a'' [Formula.Var 0] ) (interval 3 10) (Pred STR ''b'' [Formula.Var 0, Formula.Var 1])"
value "steps (build simple_until)
[
 pinput.TS 0 0,
 pinput.TS 1 1,
 pinput.TS 2 2,
 pinput.TS 3 3,
 pinput.TS 4 4,
 pinput.TS 5 5,
 pinput.Val STR ''a'' 0 (map EInt [4]),
 pinput.Val STR ''a'' 1 (map EInt [4]),
 pinput.Val STR ''a'' 2 (map EInt [4]),
 pinput.Val STR ''b'' 5 (map EInt [4,6]),
 pinput.Val STR ''a'' 3 (map EInt [4]),
 pinput.Val STR ''a'' 4 (map EInt [4])
]"


definition simple_since_overlap :: "tra" where
  "simple_since_overlap = Since (Pred STR ''a'' [Formula.Var 0] ) (interval 1 \<infinity>) (Pred STR ''b'' [Formula.Var 0, Formula.Var 1])"
value "steps (build simple_since_overlap)
[
 pinput.TS 0 0,
 pinput.TS 1 1,
 pinput.TS 2 2,
 pinput.TS 3 3,
 pinput.TS 4 4,
 pinput.Val STR ''a'' 2 (map EInt [4]),
 pinput.Val STR ''a'' 0 (map EInt [4]),
 pinput.Val STR ''a'' 1 (map EInt [4]),
 pinput.Val STR ''b'' 1 (map EInt [4,5]),
 pinput.Val STR ''b'' 3 (map EInt [4,6]),
 pinput.Val STR ''a'' 3 (map EInt [4]),
 pinput.Val STR ''a'' 4 (map EInt [4]),
 pinput.Val STR ''b'' 0 (map EInt [4,5])
]"

value "steps (build simple_since_overlap)
[
 pinput.TS 0 0,
 pinput.TS 1 1,
 pinput.TS 2 2,
 pinput.Val STR ''a'' 2 (map EInt [4]),
 pinput.Val STR ''a'' 0 (map EInt [4]),
 pinput.Val STR ''a'' 1 (map EInt [4]),
 pinput.Val STR ''b'' 1 (map EInt [4,5]),
 pinput.Val STR ''b'' 3 (map EInt [4,6]),
 pinput.TS 3 3,
 pinput.TS 4 4,
 pinput.Val STR ''a'' 3 (map EInt [4]),
 pinput.Val STR ''a'' 4 (map EInt [4]),
 pinput.Val STR ''b'' 0 (map EInt [4,5])
]"

value "steps (build simple_since_overlap)
[
 pinput.TS 0 0,
 pinput.Val STR ''a'' 2 (map EInt [4]),
 pinput.Val STR ''a'' 0 (map EInt [4]),
 pinput.Val STR ''b'' 1 (map EInt [4,5]),
 pinput.Val STR ''b'' 3 (map EInt [4,6]),
 pinput.TS 3 3,
 pinput.TS 4 4,
 pinput.Val STR ''a'' 3 (map EInt [4]),
 pinput.Val STR ''a'' 1 (map EInt [4]),
 pinput.Val STR ''a'' 4 (map EInt [4]),
 pinput.TS 1 1,
 pinput.TS 2 2,
 pinput.Val STR ''b'' 0 (map EInt [4,5])
]"


  
(*
type_synonym pred = "Formula.name \<times> nat"
type_synonym 'a verdicts = "('a list \<times> tp) list"

record ('s, 'a) input =
  data :: "tp \<Rightarrow> 'a list \<Rightarrow> 's \<Rightarrow> 'a verdicts \<times> 's"
  frontier :: "tp \<Rightarrow> 's \<Rightarrow> tp option \<times> 'a verdicts \<times> 's"

definition dummy_input where
  "dummy_input = \<lparr>data = (\<lambda>_ _ s. ([], s)), frontier = (\<lambda>_ s. (None, [], s))\<rparr>"

record ('s, 'a) operator =
  inputs :: "(pred, ('s, 'a) input) fmap"
  time :: "(tp \<Rightarrow> ts \<Rightarrow> 's \<Rightarrow> 'a verdicts \<times> 's) option"
  state :: 's

definition step_data :: "Formula.name \<Rightarrow> tp \<Rightarrow> 'a list \<Rightarrow> ('s, 'a) operator \<Rightarrow> 'a verdicts \<times> ('s, 'a) operator" where
  "step_data p tp v op =
    (let (vs, st) = case fmlookup (inputs op) (p, length v) of
         Some i \<Rightarrow> data i tp v (state op)
       | None \<Rightarrow> ([], state op)
     in (vs, op\<lparr>state := st\<rparr>))"

definition steps_data :: "Formula.name \<Rightarrow> 'a verdicts \<Rightarrow> ('s, 'a) operator \<Rightarrow> 'a verdicts \<times> ('s, 'a) operator" where
  "steps_data p vs op = fold (\<lambda>(v, tp) (vs, op). let (vs', op') = step_data p tp v op in (vs @ vs', op)) vs ([], op)"

definition step_time :: "tp \<Rightarrow> ts \<Rightarrow> ('s, 'a) operator \<Rightarrow> 'a verdicts \<times> ('s, 'a) operator" where
  "step_time tp ts op =
    (let (vs, st) = case time op of Some f \<Rightarrow> f tp ts (state op) | None \<Rightarrow> ([], state op) in (vs, op\<lparr>state := st\<rparr>))"

definition advance :: "pred \<Rightarrow> tp \<Rightarrow> ('s, 'a) operator \<Rightarrow> 'a verdicts \<times> ('s, 'a) operator" where
  "advance p tp op = 
    (let (_, vs, st) = case fmlookup (inputs op) p of Some i \<Rightarrow> frontier i tp (state op) | None \<Rightarrow> (None, [], state op) in (vs, op\<lparr>state := st\<rparr>))"

datatype 's state = Comp "(pred, 's state) fmap" 's

abbreviation "Basic s \<equiv> Comp fmempty s"

definition "arity op = card (fmdom' (inputs op))"

context includes fset.lifting and fmap.lifting begin
lift_definition fbulkload :: "'a fset \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> ('a, 'b) fmap" is
  "\<lambda>X f x. if x \<in> X then Some (f x) else None"
  by (auto simp: dom_def)

definition compose :: "(pred, ('s state, 'a) operator) fmap \<Rightarrow> ('s, 'a) operator \<Rightarrow> ('s state, 'a) operator" where
  "compose ops op =
     (\<lparr>inputs = fbulkload (ffUnion (fimage (fmdom o inputs) (fmran ops))) (\<lambda>p.
           ffold (\<lambda>op i. if p \<notin> fmdom' (inputs op) then i else 
             i) dummy_input (fmran ops)),
         time = if time op = None \<and> (\<forall>op \<in> fmran' ops. time op = None) then None
            else Some undefined,
         state = Comp (fmmap state ops) (state op)\<rparr>)"
*)

type_synonym ts = "nat"

lift_definition oootail :: "'a oootrace \<Rightarrow> 'a oootrace" is
  "\<lambda>(complete, incomplete). if length complete > 0 then (tl complete, incomplete) 
                            else if length incomplete > 0 then (complete, tl incomplete) 
                                 else (complete, incomplete)"
  apply(auto simp: sorted_tl map_tl last_tl split: if_splits)
  using sorted_tl apply fastforce
  by (metis (no_types, lifting) filter.simps(2) list.collapse list.sel(3) map_tl sorted_tl)


definition is_empty_obs_seq :: "obs_seq \<Rightarrow> bool" where "is_empty_obs_seq os = (os = [InfInterval 0 0])"
lift_definition is_empty_oootrace :: "'a oootrace \<Rightarrow> bool" is
  "\<lambda>(complete, incomplete). (length complete = 0 \<and> (\<forall>\<tau> \<in> snd ` set incomplete. \<tau> = None))".

lift_definition empty_obs_seq :: "obs_seq" is "[InfInterval 0 0]".
lift_definition empty_oootrace :: "'a oootrace" is "([],[])" by auto

lift_definition ooolast_tp_with_known_ts :: "'a oootrace \<Rightarrow> nat option" is
 "\<lambda>(complete, incomplete). let T = {0 ..< length complete} \<union>
  (\<lambda>i. i + length complete) ` {i \<in> {0 ..< length incomplete}. snd (incomplete ! i) \<noteq> None}
   in (if T={} then None else Some (Max T))".

inductive invar_obs_seq_aux :: "tp \<Rightarrow> ts \<Rightarrow> obs_seq \<Rightarrow> 'a oootrace \<Rightarrow> bool" where
  empty:    "ooolast_tp_with_known_ts \<sigma> = None \<Longrightarrow>
    invar_obs_seq_aux 0 0 [InfInterval 0 0] \<sigma>"
| last:     "ooolast_tp_with_known_ts \<sigma> = Some i \<Longrightarrow> ooo\<tau> \<sigma> i = Some ti \<Longrightarrow>
    invar_obs_seq_aux (Suc i) ti [InfInterval (Suc i) ti] \<sigma>"
| literal:  "t \<le> ti \<Longrightarrow> invar_obs_seq_aux (Suc i) ti obs \<sigma> \<Longrightarrow> ooo\<tau> \<sigma> i = Some ti \<Longrightarrow>
    invar_obs_seq_aux i t (Literal i ti # obs) \<sigma>"
| interval: "i \<le> j \<Longrightarrow> ti < tj \<Longrightarrow> invar_obs_seq_aux (Suc (Suc j)) tj obs \<sigma> \<Longrightarrow>
    (\<forall>k \<in> {i .. j}. ooo\<tau> \<sigma> k = None) \<Longrightarrow> ooo\<tau> \<sigma> (Suc j) = Some tj \<Longrightarrow>
    invar_obs_seq_aux i ti (Interval i ti j tj # Literal (Suc j) tj # obs) \<sigma>"

abbreviation invar_obs_seq :: "obs_seq \<Rightarrow> 'a oootrace \<Rightarrow> bool" where
  "invar_obs_seq obs \<sigma> \<equiv> invar_obs_seq_aux 0 0 obs \<sigma>"

definition decode_obs :: "obs \<Rightarrow> (nat \<times> enat)" where
  "decode_obs x = (case x of InfInterval _ lb \<Rightarrow> (lb, \<infinity>) 
      | Literal _ ts \<Rightarrow> (ts, enat ts)
      | Interval _ a _ b \<Rightarrow> (a, enat b))"


lemma ooolast_None_ooolower_zero: "ooolast_tp_with_known_ts \<sigma> = None \<Longrightarrow> ooolower \<sigma> tp = 0"
  unfolding ooolower_def
  apply(transfer)
  apply(auto simp add: Let_def Option.these_def image_iff split: if_splits)
   apply (smt (verit, del_insts) Collect_empty_eq Max.singleton bot_nat_0.not_eq_extremum image_iff image_is_empty option.discI)
  by (smt (verit) Max_singleton image_subset_iff insert_not_empty mem_Collect_eq singleton_insert_inj_eq' these_empty_eq these_insert_Some)

lemma ooolast_None_oooupper_inf: "ooolast_tp_with_known_ts \<sigma> = None \<Longrightarrow> oooupper \<sigma> tp = \<infinity>"
  unfolding oooupper_def Option.these_def
  apply(transfer)
  apply(auto simp add: Let_def image_iff split: if_splits)
  by (smt (verit, best) Min_singleton empty_Collect_eq image_is_empty option.discI)

lemma ooo\<tau>_with_tp_larger_ooolast: "ooolast_tp_with_known_ts \<sigma> = Some x \<Longrightarrow> Suc x \<le> tp \<Longrightarrow> ooo\<tau> \<sigma> tp = None"
  apply(transfer)
  apply(auto simp add: Suc_le_eq Let_def Option.these_def image_iff sorted_append Ball_def split: if_splits)
  apply blast
  apply auto[1]
  apply (smt (verit, del_insts) UnCI image_iff le_add_diff_inverse2 less_not_refl linorder_not_less mem_Collect_eq option.collapse)
  using atLeast0LessThan apply blast
   apply(subst (asm) linorder_class.Max_less_iff)
     apply simp
    apply auto[1]
  subgoal for a b tp xa y 
    apply(drule bspec[of _ _  "length a + xa"])
     apply(simp)
    by linarith
   apply(subst (asm) linorder_class.Max_less_iff)
     apply simp
   apply auto[1]
  apply(rule ccontr)
  subgoal for a b tp xa y 
    thm bspec apply(drule bspec[of _ _  "tp"])
     apply(auto simp add: image_iff)
    done
  done

lemma sorted_nth_mono_options: "sorted (map (the \<circ> snd) (filter (\<lambda>x. \<exists>y. snd x = Some y) xs)) \<Longrightarrow> i \<le> j \<Longrightarrow> j < length xs 
  \<Longrightarrow> snd (xs ! i) = Some tsa \<Longrightarrow> snd (xs ! j) = Some tsb \<Longrightarrow> tsa \<le> tsb"
  by (smt (verit, ccfv_threshold) comp_def filter_reindex length_map nth_map option.sel order_le_less_trans reindex_le_length reindex_mono sorted_iff_nth_mono)

(* two indices on a sorted data structure*)
lemma ooolower_with_out_of_bounds_tp_is_last_known: "ooolast_tp_with_known_ts \<sigma> = Some x \<Longrightarrow> Suc x \<le> tp
     \<Longrightarrow> ooo\<tau> \<sigma> x = Some ts \<Longrightarrow> ooolower \<sigma> tp = ts"
  unfolding ooolower_def Option.these_def using ooo\<tau>_with_tp_larger_ooolast[of \<sigma> x] ooo\<tau>_Some_mono[of \<sigma> _ _ x ts]
  apply (subst Max_eq_iff)
    apply (auto simp: image_iff)
   apply (metis Suc_leD option.discI option.sel)
  apply (metis not_less_eq_eq option.discI option.sel)
  done

lemma ooolast_some_implies_ooo\<tau>_some: "ooolast_tp_with_known_ts \<sigma> = Some x \<Longrightarrow> \<exists>ts. ooo\<tau> \<sigma> x = Some ts"
  unfolding ooolast_tp_with_known_ts_def ooo\<tau>_def
  apply(transfer)
  apply(auto simp: Let_def split: if_splits)
  subgoal for complete incomplete tp ts
    apply(cases "snd (incomplete ! (Max ({0..<length complete} \<union>  (\<lambda>x. x + length complete) ` {i. i < length incomplete \<and>  (\<exists>y. snd (incomplete ! i) = Some y)}) -  length complete))"; simp)
    using Max_in[where A="({0..<length complete} \<union> (\<lambda>x. x + length complete) `  {i. i < length incomplete \<and>  (\<exists>y. snd (incomplete ! i) = Some y)})"] 
    apply(auto)
    done
  subgoal for complete incomplete tp ts
    using Max_in[where A="({0..<length complete} \<union> (\<lambda>x. x + length complete) `  {i. i < length incomplete \<and>  (\<exists>y. snd (incomplete ! i) = Some y)})"] 
    apply(auto)
    done
  subgoal for complete incomplete tp ts
    apply(cases "snd (incomplete ! (Max ({0..<length complete} \<union>  (\<lambda>x. x + length complete) ` {i. i < length incomplete \<and>  (\<exists>y. snd (incomplete ! i) = Some y)}) -  length complete))"; simp)
    using Max_in[where A="({0..<length complete} \<union> (\<lambda>x. x + length complete) `  {i. i < length incomplete \<and>  (\<exists>y. snd (incomplete ! i) = Some y)})"] 
    apply(auto)
    apply fastforce
    done
  subgoal for complete incomplete tp ts
     using Max_in[where A="({0..<length complete} \<union> (\<lambda>x. x + length complete) `  {i. i < length incomplete \<and>  (\<exists>y. snd (incomplete ! i) = Some y)})"] 
     apply(auto)
     apply (smt (z3) UnCI diff_add_inverse2 image_iff mem_Collect_eq not_add_less2)
     done
   done

lemma last_case_ooolower_out_of_bounds_eq_oooupper_in_bounds: "ooolast_tp_with_known_ts \<sigma> = Some x \<Longrightarrow> Suc x \<le> tp  \<Longrightarrow>
  ooo\<tau> \<sigma> x = Some (ooolower \<sigma> tp)"
  using ooolast_some_implies_ooo\<tau>_some[of \<sigma> x] ooo\<tau>_Some_eq_oooupper[of \<sigma> x] ooolower_with_out_of_bounds_tp_is_last_known[of \<sigma> x]
  by auto

lemma last_case_upper_out_of_bounds: "ooolast_tp_with_known_ts \<sigma> = Some x \<Longrightarrow> Suc x \<le> tp \<Longrightarrow> oooupper \<sigma> tp = \<infinity>"
  unfolding oooupper_def
  by (subst Min_eq_iff) (auto simp add: ooo\<tau>_with_tp_larger_ooolast Option.these_def)

lemma ooolower_bounded_below:
  "ooo\<tau> \<sigma> l = Some x \<or> ooo\<tau> \<sigma> l = None \<and> l = 0 \<and> x = 0 \<Longrightarrow> l \<le> u \<Longrightarrow> (\<And>tp. tp \<in> {l <.. u} \<Longrightarrow> ooo\<tau> \<sigma> tp = None) \<Longrightarrow> ooolower \<sigma> u = x"
  unfolding ooolower_def Option.these_def
  apply (subst Max_eq_iff)
    apply (auto simp: image_iff)
  apply (metis linorder_not_le ooo\<tau>_Some_mono option.distinct(1) option.sel)
  apply (metis le_zero_eq linorder_le_less_linear option.discI)
  done

lemma ooolower_bounded_above:
  "ooo\<tau> \<sigma> u = Some x \<Longrightarrow> l \<le> u \<Longrightarrow> (\<And>tp. tp \<in> {l ..< u} \<Longrightarrow> ooo\<tau> \<sigma> tp = None) \<Longrightarrow> oooupper \<sigma> l = enat x"
  unfolding oooupper_def Option.these_def
  apply (subst Min_eq_iff)
    apply (auto 0 3 simp: image_iff intro!: finite_subset[where B="enat ` the ` ooo\<tau> \<sigma> ` {0 ..< ooolength \<sigma>}", simplified])
   apply (rule exI[of _ "Some x"] exI[of _ "u"] conjI)+
     apply (auto simp: ooo\<tau>_Some_le_ooolength)
  apply (metis linorder_le_less_linear ooo\<tau>_Some_mono option.discI option.sel)
  done

lemma obs_seq_look_up_ts_eqiv_ooolower_oooupper:
  "invar_obs_seq_aux i t os \<sigma> \<Longrightarrow> j \<ge> i \<Longrightarrow> if i = 0 then t = 0 else ooo\<tau> \<sigma> (i - 1) = Some t \<Longrightarrow>
   decode_obs (lookup_obs j os) = (ooolower \<sigma> j, oooupper \<sigma> j)"
  unfolding lookup_obs_def decode_obs_def
proof(induction i t os \<sigma> arbitrary: j rule: invar_obs_seq_aux.induct)
  case (empty \<sigma>)
  then show ?case 
    by (auto simp add: ooolast_None_ooolower_zero ooolast_None_oooupper_inf)
next
  case (last \<sigma> i ti)
  then show ?case
    by (auto simp: last_case_upper_out_of_bounds last_case_ooolower_out_of_bounds_eq_oooupper_in_bounds)
next
  case (literal t ti i obs \<sigma>)
  then show ?case
    by (auto simp add: ooo\<tau>_Some_eq_ooolower ooo\<tau>_Some_eq_oooupper)
next
  case (interval i j ti tj obs \<sigma> l)
  then show ?case
    using ooolower_bounded_below[of \<sigma> "i - 1" ti l]
          ooolower_bounded_above[of \<sigma> "Suc j" tj l]
    by(auto simp add: ooo\<tau>_Some_eq_ooolower ooo\<tau>_Some_eq_oooupper gr0_conv_Suc split: if_splits)
qed


inductive invar_sorted_obs_seq_aux :: "ts \<Rightarrow> obs_seq \<Rightarrow> bool" where
  empty:    "invar_sorted_obs_seq_aux 0 [InfInterval 0 0]"
| last:     "ts \<le> ts_last \<Longrightarrow> invar_sorted_obs_seq_aux ts [InfInterval last_tp ts_last]"
| literal:  "ts \<le> literal_ts \<Longrightarrow> invar_sorted_obs_seq_aux literal_ts os \<Longrightarrow> 
                                 invar_sorted_obs_seq_aux ts (Literal tp literal_ts # os)"
| Interval: "ts \<le> low_ts \<Longrightarrow> low_ts < lit_ts  \<Longrightarrow> invar_sorted_obs_seq_aux lit_ts os \<Longrightarrow>
             invar_sorted_obs_seq_aux ts (Interval l_tp low_ts up_tp lit_ts # Literal (Suc up_tp) lit_ts  # os)"

abbreviation invar_sorted_obs_seq :: "obs_seq \<Rightarrow> bool" where "invar_sorted_obs_seq os \<equiv> invar_sorted_obs_seq_aux 0 os"

lemma "invar_obs_seq_aux x l os \<sigma> \<Longrightarrow> invar_sorted_obs_seq_aux l os"
  by (induct x l os \<sigma> rule: invar_obs_seq_aux.induct) (auto intro: invar_sorted_obs_seq_aux.intros)


definition ltp_of :: "obs_seq \<Rightarrow> nat \<Rightarrow> nat" where 
 "ltp_of os j = (case os ! j of Literal tp _ \<Rightarrow> tp | Interval tp _ _ _ \<Rightarrow> tp | InfInterval tp _ \<Rightarrow> tp)"

definition utp_of :: "obs_seq \<Rightarrow> nat \<Rightarrow> nat option" where
 "utp_of os i = (case os ! i of Literal tp _ \<Rightarrow> Some tp | Interval _ _ tp _ \<Rightarrow> Some tp | InfInterval tp _ \<Rightarrow> None)"

lemma invar_obs_seq_aux_utp_of_None[simp]:
  "invar_obs_seq_aux x l os \<sigma> \<Longrightarrow> i < length os \<Longrightarrow> utp_of os i = None \<longleftrightarrow> i = length os - 1"
  by (induct x l os \<sigma> arbitrary: i pred: invar_obs_seq_aux)
    (auto simp: utp_of_def nth_Cons' elim: invar_obs_seq_aux.cases split: obs.splits)

lemma invar_obs_seq_aux_last:
  assumes "invar_obs_seq_aux x l os \<sigma>"
  obtains y ty where "os ! (length os - Suc 0) = InfInterval y ty"
  using assms
  by (atomize_elim, induct x l os \<sigma> pred: invar_obs_seq_aux)
    (auto simp: nth_Cons' elim: invar_obs_seq_aux.cases)

lemma invar_obs_seq_aux_Interval_less:
  "invar_obs_seq_aux x l os \<sigma> \<Longrightarrow> i < length os \<Longrightarrow> os ! i = Interval i ti j tj \<Longrightarrow> i < j"
  sorry

lemma "invar_obs_seq_aux x l os \<sigma> \<Longrightarrow> i \<le> j \<Longrightarrow> j < length os \<Longrightarrow> tp \<le> ltp_of os j \<Longrightarrow> 
   (case utp_of os i of Some utp \<Rightarrow> utp \<le> tp | None \<Rightarrow> True)  \<Longrightarrow>
    os ! bin_search tp i j os =
    the (find
          (case_obs (\<lambda>tp' x. tp = tp')
            (\<lambda>l x u xa. tp \<in> {l..u}) (\<lambda>l x. l \<le> tp)) (take (j - i) (drop i os)))"
proof (induct tp i j os rule: bin_search.induct)
  case (1 tp i j obs)
  from 1(3-) show ?case
    apply (subst bin_search.simps)


    apply (auto simp: Let_def compare_tp_def
      split: obs.splits order.splits option.splits)
                        apply (erule invar_obs_seq_aux_last)
    find_theorems "_ + (_ - _)"
    apply auto []
    apply (metis (no_types, lifting) obs.distinct(3) Nat.add_0_right Suc_leI Suc_pred add_Suc_right add_is_0 add_self_div_2 bot_nat_0.extremum_unique div_if length_greater_0_conv list.size(3) nat.inject numeral_2_eq_2)
    sorry
qed

end