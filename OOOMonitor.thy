
chapter \<open>Out-of-Order Monitor\<close>

theory OOOMonitor
  imports
    "MFODL_Monitor_Optimized.Monitor"
    "ObservationSequence"
    "List-Index.List_Index"
    "HOL-Library.Numeral_Type"
    "HOL-Library.Cardinality"
begin

(*stolen from Code_Cardinality but without the parts that breaks the rest of the code setup when using Containers*)
context
begin

qualified definition card_UNIV' :: "'a card_UNIV"
where "card_UNIV' = Phantom('a) CARD('a)"

lemma CARD_code [code_unfold]:
  "CARD('a) = of_phantom (card_UNIV' :: 'a card_UNIV)"
  by(simp add: card_UNIV'_def)

lemma card_UNIV'_code [code]:
  "card_UNIV' = card_UNIV"
by(simp add: card_UNIV card_UNIV'_def)

end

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
lift_definition oooempty :: "'a oootrace" is "([], [])"
  by auto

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

lemma ooo\<Gamma>_oooempty[simp]: "ooo\<Gamma> oooempty i = {}"
  by transfer auto
lemma ooo\<tau>_oooempty[simp]: "ooo\<tau> oooempty i = None"
  by transfer auto

lemma safe_approximation_past: "\<tau>L \<le> \<tau>H \<Longrightarrow> a = left I \<Longrightarrow> b = right I \<Longrightarrow> (\<forall>i \<in> {\<tau>L..\<tau>H}. ({\<tau>L + a .. \<tau>L + b} \<inter> {\<tau>H + a .. \<tau>H + b}) \<subseteq> {i + a .. i + b})" by auto


definition enat_sub :: "nat \<Rightarrow> enat \<Rightarrow> nat" where "enat_sub n m = (case m of enat m \<Rightarrow> n - m | \<infinity> \<Rightarrow> 0)"

definition nat_sub :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "nat_sub n m = n - m"

definition nat_add :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "nat_add n m = n + m"

definition nat_mult :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "nat_mult n m = n * m"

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

lemma sane_remdups_Nil[simp]: "sane_remdups [] = []"
  by (simp add: sane_remdups_def)

lemma set_sane_remdups[simp]: "set (sane_remdups xs) = set xs"
  by (induct xs) (auto simp: sane_remdups_def)

lemma set_sane_union[simp]: "set (sane_union xs ys) = set xs \<union> set ys"
  by (induct xs) (auto simp: sane_union_def)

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

definition "fv_trm_list = fvi_trm 0"
definition "fv_tra \<alpha> = fvi_tra 0 \<alpha>"
abbreviation "FV_tra \<alpha> \<equiv> set (fv_tra \<alpha>)"

lemma distinct_fv_tra[simp]: "distinct (fv_tra \<alpha>)"
  unfolding fv_tra_def by auto

lemma fv_tra_simps[simp]:
  "fv_tra (Pred r ts) = sane_remdups (List.maps fv_trm_list ts)"
  "fv_tra (Join \<alpha> \<beta>) = sane_union (fv_tra \<alpha>) (fv_tra \<beta>)"
  "fv_tra (Union \<alpha> \<beta>) = sane_union (fv_tra \<alpha>) (fv_tra \<beta>)"
  "fv_tra (AntiJoin \<alpha> \<beta>) = sane_union (fv_tra \<alpha>) (fv_tra \<beta>)"
  "fv_tra (Since \<alpha> I \<beta>) = sane_union (fv_tra \<alpha>) (fv_tra \<beta>)"
  "fv_tra (Until \<alpha> I \<beta>) = sane_union (fv_tra \<alpha>) (fv_tra \<beta>)"
  by (auto simp: fv_tra_def fv_trm_list_def)

lemma set_fv_trm_list[simp]: "set (fv_trm_list t) = fv_trm t"
  by (induct t) (auto simp: fv_trm_list_def)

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
| "wm \<pi> (Until \<alpha> I \<beta>) = Inf {i. \<forall>k. k < wm_pred \<pi> \<and> k \<le> min (wm \<pi> \<alpha>) (wm \<pi> \<beta>) \<longrightarrow> oooupper \<pi> i + right I \<ge> the (ooo\<tau> \<pi> k)}"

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

lemma ooolower_le_oooupper:
  \<open>ooolower \<pi> i \<le> oooupper \<pi> i\<close>
proof (cases \<open>ooolower \<pi> i = 0\<close>)
  case True
  thus ?thesis by (simp add: enat_0)
next
  case False
  let ?A = \<open>Option.these (ooo\<tau> \<pi> ` {j. j \<le> i})\<close>
  have \<open>finite ?A\<close> unfolding Option.these_def by simp
  hence \<open>ooolower \<pi> i = (if ?A - {0} = {} then 0 else max 0 (Max (?A - {0})))\<close>
    unfolding ooolower_def using Max.insert_remove by blast
  hence \<open>?A - {0} \<noteq> {}\<close> \<open>ooolower \<pi> i = Max (?A - {0})\<close> using False by auto
  hence \<open>ooolower \<pi> i \<in> ?A - {0}\<close> using Max_in \<open>finite ?A\<close> finite_Diff by metis
  then obtain j \<tau> where j_\<tau>: \<open>j \<le> i\<close> \<open>ooo\<tau> \<pi> j = Some \<tau>\<close> \<open>ooolower \<pi> i = \<tau>\<close>
    unfolding Option.these_def by auto
  show ?thesis
  proof (cases \<open>oooupper \<pi> i = \<infinity>\<close>)
    case True
    thus ?thesis by simp
  next
    case False
    let ?B = \<open>enat ` (Option.these (ooo\<tau> \<pi> ` {k. i \<le> k \<and> k < ooolength \<pi>}))\<close>
    have \<open>finite ?B\<close> unfolding Option.these_def by simp
    hence \<open>oooupper \<pi> i = (if ?B - {\<infinity>} = {} then \<infinity> else min \<infinity> (Min (?B - {\<infinity>})))\<close>
      unfolding oooupper_def using Min.insert_remove by blast
    hence \<open>?B - {\<infinity>} \<noteq> {}\<close> \<open>oooupper \<pi> i = Min (?B - {\<infinity>})\<close> using False by auto
    hence \<open>oooupper \<pi> i \<in> ?B - {\<infinity>}\<close> using Min_in \<open>finite ?B\<close> finite_Diff by metis
    then obtain k \<tau>' where \<open>i \<le> k\<close> \<open>ooo\<tau> \<pi> k = Some \<tau>'\<close> \<open>oooupper \<pi> i = \<tau>'\<close>
      unfolding Option.these_def by auto
    thus ?thesis using ooo\<tau>_Some_mono j_\<tau> by fastforce
  qed
qed

lemma wm_pred_ooolower:
  assumes \<open>i < wm_pred \<pi>\<close>
  shows \<open>the (ooo\<tau> \<pi> i) \<le> ooolower \<pi> (wm_pred \<pi>)\<close>
proof -
  obtain \<tau> where \<tau>: \<open>ooo\<tau> \<pi> i = Some \<tau>\<close> using assms nonzero_wm_pred_ooo\<tau> by blast
  hence \<open>\<tau> \<in> Option.these (ooo\<tau> \<pi> ` {x. x \<le> wm_pred \<pi>})\<close>
    using assms \<tau> image_eqI in_these_eq mem_Collect_eq order_less_imp_le by metis
  thus ?thesis by (simp add: \<tau> ooolower_def Option.these_def)
qed

lemma wm_wm_pred: "wm \<pi> \<alpha> \<le> wm_pred \<pi>"
proof (induction \<alpha>)
  case (Until \<alpha> I \<beta>)
  have \<open>\<forall>k. k < wm_pred \<pi> \<longrightarrow> the (ooo\<tau> \<pi> k) \<le> oooupper \<pi> (wm_pred \<pi>) + right I\<close>
    using wm_pred_ooolower ooolower_le_oooupper add_increasing2 enat_ord_simps(1) order_trans
      zero_le by metis
  thus ?case by (simp add: wellorder_Inf_le1)
qed auto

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

lemma eval_trm_cong: "(\<forall>x \<in> fv_trm t. v x = v' x) \<Longrightarrow> eval_trm v t = eval_trm v' t"
  by (induct t) auto

lemma ooomon_cong: 
  "\<forall>x \<in> FV_tra \<alpha>. v x = v' x \<Longrightarrow>
  ooomon \<pi> v i \<alpha> = ooomon \<pi> v' i \<alpha>"
proof (induct \<alpha> arbitrary: v v' i)
  case (Pred x1 x2)
  then show ?case
    apply auto
     apply (metis eval_trm_cong map_eq_conv)
    apply (metis eval_trm_cong map_eq_conv)
    done
next
  case (ExtendEq \<alpha> x2 x3)
  then show ?case
    apply auto
       apply (metis eval_trm_cong Un_iff)
      apply (metis eval_trm_cong Un_iff)
    done
next
  case (FilterEq \<alpha> x2 x3 x4)
  then show ?case
    apply auto
       apply (metis eval_trm_cong Un_iff)
      apply (metis eval_trm_cong Un_iff)
     apply (metis eval_trm_cong Un_iff)
    apply (metis eval_trm_cong Un_iff)
    done
next
  case (Exists \<alpha>)
  then show ?case
    apply (auto simp: Ball_def fvi_Suc)
    apply (smt (verit, best) nat.case_eq_if nat.collapse)
    apply (smt (verit, best) nat.case_eq_if nat.collapse)
    done
qed (auto 19 0)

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
          apply (rule exI[of _ "wm_pred \<pi>"])
          apply (metis wm_pred_ooolower add_increasing2 enat_ord_simps(1) le_iff_add ooolower_le_oooupper zero_le)
         apply simp_all
        apply (drule spec[of _ i])
        apply (cases \<open>wm_pred \<pi>\<close>; auto simp add: \<tau>1)
        subgoal for _ k'
          apply (subgoal_tac \<open>\<exists>y. ooo\<tau> \<pi> k' = Some y\<close>)
           apply auto
           apply (metis (no_types, lifting) ooo\<tau>_Some_eq_oooupper Until(3) \<tau>_mono calculation enat_ord_simps(1) leI ooo\<tau>_oooembed order.trans)
          by (metis nonzero_wm_pred_ooo\<tau> not_None_eq)
        subgoal for _ k'
          apply (subgoal_tac \<open>\<exists>y. ooo\<tau> \<pi> k' = Some y\<close>)
           apply auto
           apply (metis (no_types, lifting) ooo\<tau>_Some_eq_oooupper Until(3) \<tau>_mono calculation enat_ord_simps(1) leI ooo\<tau>_oooembed order.trans)
          by (metis nonzero_wm_pred_ooo\<tau> not_None_eq)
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

definition perm_tuple :: "'a list \<Rightarrow> 'a list \<Rightarrow> 'b list \<Rightarrow> 'b list" where
  "perm_tuple A B X = map (\<lambda>i. X ! i) (map (index A) B)"


primcorec exists_op :: "nat list \<Rightarrow> (tp \<rightharpoonup> 'a list set) \<Rightarrow> 'a unary_operator" where
  "exists_op attrs bufs = Op (\<lambda>i. case i of
      input.Val k i v \<Rightarrow> (let v' = perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) v
      in (if v' \<in> (case bufs i of Some x \<Rightarrow> x | None \<Rightarrow> {})
          then ([], exists_op attrs bufs)
          else ([output.Val i v'], exists_op attrs (bufs(i \<mapsto> (case bufs i of Some x \<Rightarrow> Set.insert v' x | None \<Rightarrow> {v'}))))))
    | input.Adv k i \<Rightarrow> ([output.Adv i], exists_op attrs (clean_up_buffer bufs i))
    | input.TS i t \<Rightarrow> ([], exists_op attrs bufs)
)"


primcorec union_op :: "(2 \<Rightarrow> tp) \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> (tp \<rightharpoonup> 'a list set) \<Rightarrow> 'a binary_operator" where
  "union_op f attrs X = Op (\<lambda>i. case i of
     input.Val k i v \<Rightarrow>
      let v' = if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v in
      (if v' \<in> (case X i of Some X \<Rightarrow> X | None \<Rightarrow> {})
       then [] else [output.Val i v'],
       union_op f attrs (X(i \<mapsto> (case X i of Some X \<Rightarrow> Set.insert v' X | None \<Rightarrow> {v'}))))
   | input.Adv k i \<Rightarrow> let f' = f(k := i); m = min (f' 1) (f' 2)
       in (if min (f 1) (f 2) < m then [output.Adv m] else [], union_op f' attrs (clean_up_buffer X m))
   | input.TS i t \<Rightarrow> ([], union_op f attrs X))"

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

primcorec antijoin_op :: "(2 \<Rightarrow> tp) \<Rightarrow> ('a list \<Rightarrow> 'a list) \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> 'a list list)) \<Rightarrow> 'a binary_operator" where
  "antijoin_op f proj bufs = Op (\<lambda>i. case i of 
    input.Val k i v \<Rightarrow> (if k = 1 \<and> i < f 2
      then if proj v \<in> set (get_buf_epoch 2 i bufs)
        then ([], antijoin_op f proj bufs)
        else ([output.Val i v], antijoin_op f proj bufs)
      else ([], antijoin_op f proj
        (if k = 1 then if proj v \<in> set (get_buf_epoch 2 i bufs) then bufs else add_to_buf k i v bufs
        else (add_to_buf k i v bufs)(1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs. proj v' \<noteq> v])))))
   | input.Adv k i \<Rightarrow> let f' = f(k := i); m = min (f' 1) (f' 2);
       out = if f 2 < f' 2 then concat (map (\<lambda>i. map (output.Val i) (get_buf_epoch 1 i bufs)) [f 2 ..< f' 2]) else [];
       adv = if min (f 1) (f 2) < m then [output.Adv m] else []
       in (out @ adv, antijoin_op f' proj (clean_up_buffer2 bufs (\<lambda>k. if k = 1 then f' 2 else m)))
   | input.TS i t \<Rightarrow> ([], antijoin_op f proj bufs))"

value "fv_tra (Pred STR ''p'' [Formula.Var 1, Formula.Var 2, Formula.Var 0])"
value "fv_tra (Pred STR ''p'' [Formula.Var 2, Formula.Var 5, Formula.Var 7])"
value "fv_tra (Join (Pred STR ''p'' [Formula.Var 0, Formula.Var 1, Formula.Var 2]) (Pred STR ''p'' [Formula.Var 2, Formula.Var 5, Formula.Var 7]))"

(*  Since and Until logic *)
datatype Sat = Sat (lowest_tp: nat) (highest_tp: nat) (seq: nat) (lowest_out: nat) (highest_out: nat)
datatype Seq = Seq (beta_tp: nat) (sequence: nat)
datatype Sats = Sats (active: "Sat list") (parked: "Seq list") 

datatype Temporal = Future | Past

definition wf_overlapping :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "wf_overlapping a b c d \<equiv> min a b \<le> max c d \<and> min c d \<le> max a b"

definition "future_overlap_pair s1 s2 = ((wf_overlapping (seq s1) (highest_tp s1 + 1) (seq s2) (highest_tp s2)) 
\<and> (wf_overlapping (lowest_out s1) (highest_out s1 + 1) (lowest_out s2) (highest_out s2)))"

definition "past_overlap_pair s1 s2 = ((wf_overlapping (lowest_tp s1) (seq s1 + 1) (lowest_tp s2) (seq s2))
\<and> (wf_overlapping (lowest_out s1) (highest_out s1 + 1) (lowest_out s2) (highest_out s2)))"

definition "future_overlap_pair_seqs s1 s2 = (wf_overlapping (sequence s1) (beta_tp s1 + 1) (sequence s2) (beta_tp s2))"

definition "past_overlap_pair_seqs s1 s2 = (wf_overlapping (beta_tp s1) (sequence s1 + 1) (beta_tp s2) (sequence s2))"

definition is_connected :: "Temporal \<Rightarrow> Sat \<Rightarrow> Sat \<Rightarrow> bool" where
 "is_connected mode new old = 
    (if mode = Temporal.Past then past_overlap_pair new old else future_overlap_pair new old)"

definition is_connected_seqs :: "Temporal \<Rightarrow> Seq \<Rightarrow> Seq \<Rightarrow> bool" where
 "is_connected_seqs mode new old = 
    (if mode = Temporal.Past then past_overlap_pair_seqs new old else future_overlap_pair_seqs new old)"

fun overlap where 
  "overlap (s1#s2#s') mode = (is_connected mode s1 s2 \<or> overlap (s2#s') mode)" | 
  "overlap _ mode = False"

fun overlap_seqs where 
  "overlap_seqs (s1#s2#s') mode = (is_connected_seqs mode s1 s2 \<or> overlap_seqs (s2#s') mode)" | 
  "overlap_seqs _ mode = False"

type_synonym 'a \<alpha>_\<beta>_mapping = "('a list \<rightharpoonup> (('a list \<rightharpoonup> Sats) \<times> nat list))"
type_synonym update_sat_fn = "(tp \<Rightarrow> nat \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I> \<Rightarrow> (tp \<times> tp) option)"  

definition back_index_add_\<alpha> :: "'a list \<Rightarrow> ('a list \<times> 'a list list) list \<Rightarrow> ('a list \<times> 'a list list) list" where
  "back_index_add_\<alpha> \<alpha> back_index = (case find (\<lambda>(val, _). val = \<alpha>) back_index of None \<Rightarrow> [(\<alpha>, [])] @ back_index | Some x \<Rightarrow> back_index)"

definition back_index_add_\<beta> :: "'a list \<Rightarrow> 'a list \<Rightarrow> ('a list \<times> 'a list list) list \<Rightarrow> ('a list \<times> 'a list list) list" where
  "back_index_add_\<beta> \<alpha> \<beta> back_index = (case find (\<lambda>(val, _). val=\<alpha>) back_index of 
      None \<Rightarrow> [(\<alpha>, [\<beta>])] @ back_index | Some x \<Rightarrow> map (\<lambda>(val, vals). if val=\<alpha> then (val, List.insert \<beta> vals) else (val, vals)) back_index)"

definition back_index_all_\<alpha> :: "('a list \<times> 'a list list) list \<Rightarrow> 'a list list" where
  "back_index_all_\<alpha> back_index = map (\<lambda>(val, _). val) back_index"

definition back_index_all_\<beta> :: "'a list \<Rightarrow> ('a list \<times> 'a list list) list \<Rightarrow> 'a list list" where
  "back_index_all_\<beta> \<alpha> back_index = (case find (\<lambda>(val, _). val = \<alpha>) back_index of None \<Rightarrow> [] | Some (_, vals) \<Rightarrow> vals)"

datatype Ranges = Empty | Range (low: "nat") (up: "nat")

definition ranges_diff :: "Ranges \<Rightarrow> Ranges \<Rightarrow> Ranges" where
  "ranges_diff r1 r2 = (
    case (r1, r2) of
       (Ranges.Range a b, Ranges.Range c d) \<Rightarrow>
          (if b < c \<or> a > d then r1 
           else if a < c \<and> b \<le> d then Ranges.Range a (c-1) 
           else if c \<le> a \<and> d < b then Ranges.Range (d+1) b 
           else Empty)
     | (Ranges.Range a b, Empty) \<Rightarrow> r1
     | (Empty, Ranges.Range c d) \<Rightarrow> Empty
     | (Empty, Empty) \<Rightarrow> Empty
)"

definition "in_range x r = (case r of Empty \<Rightarrow> False | Range l u \<Rightarrow> l \<le> x \<and> x \<le> u)"

fun collect_seq :: "Temporal \<Rightarrow> tp \<Rightarrow> tp list \<Rightarrow> (tp \<Rightarrow> tp \<Rightarrow> bool) \<Rightarrow> tp list \<Rightarrow> tp list" where
  "collect_seq mode tp [] cmp acc = acc"
| "collect_seq mode tp (x#xs) cmp acc = (if cmp tp x then collect_seq mode (if mode = Temporal.Past then tp+1 else tp-1) xs cmp (acc @ [x]) else acc)"

value "collect_seq Temporal.Past 4 [5,6,7] (\<lambda>i x. i+1 = x) []"

definition get_pseq :: "Temporal \<Rightarrow> tp \<Rightarrow> nat list \<Rightarrow> Ranges" where
  "get_pseq mode tp sequences = (
    if mode = Temporal.Past
    then (let seq' = filter (\<lambda>i. i > tp) (sort sequences);
          seqs = collect_seq mode tp seq' (\<lambda> i x. i+1 = x) []
          in Ranges.Range tp (tp + length seqs))
    else (let seq' = filter (\<lambda>i. i < tp) (sort sequences);
          seqs = collect_seq mode tp seq' (\<lambda> i x. i-1 = x) []
          in Ranges.Range (tp - length seqs) tp))"

value \<open>get_pseq Temporal.Past 5 [0,1,2,3,4,5,6,7,8,9]\<close>

definition pair_to_ranges :: "(nat \<times> nat) option \<Rightarrow> Ranges" where 
 "pair_to_ranges x = (case x of None \<Rightarrow> Empty | Some (x, y) \<Rightarrow> Ranges.Range x y) "

definition approximation :: "Temporal \<Rightarrow> tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> Ranges" where
  "approximation mode tp I obs = (let 
      (low_ts, up_ts) = approximate_ts tp obs;
      (lower, upper) = (if mode = Temporal.Past 
        then (up_ts + left I, enat low_ts + right I)
        else (enat_sub low_ts (right I), up_ts - left I))
    in (if lower \<le> upper then pair_to_ranges (associated_time_points lower upper obs) 
        else Ranges.Empty))"


definition "wf_Sat mode proj I obs ooov\<alpha> ooov\<beta> s \<longleftrightarrow> 
    lowest_tp s \<le> highest_tp s \<and> lowest_out s \<le> highest_out s \<and>
    (if mode = Temporal.Past 
     then seq s \<ge> lowest_tp s \<and> lowest_out s \<ge> lowest_tp s \<and> highest_out s \<ge> highest_tp s \<and> highest_out s \<le> seq s 
     else seq s \<le> highest_tp s \<and> lowest_out s \<le> lowest_tp s \<and> highest_out s \<le> highest_tp s \<and> seq s \<le> lowest_tp s) \<and>
    (\<exists>v. (v, lowest_tp s) \<in> ooov\<beta> \<and> (v, highest_tp s) \<in> ooov\<beta> \<and> 
    (\<forall>i \<in> {lowest_tp s + 1..highest_tp s - 1}. (proj v, i) \<in> ooov\<alpha> \<or> (v, i) \<in> ooov\<beta>) \<and>
    (if mode = Temporal.Past 
      then \<forall>i \<in> {highest_tp s + 1..seq s}. (proj v, i) \<in> ooov\<alpha> \<and> (v, i) \<notin> ooov\<beta>
      else \<forall>i \<in> {seq s..lowest_tp s - 1}. (proj v, i) \<in> ooov\<alpha> \<and> (v, i) \<notin> ooov\<beta>) \<and>
    (\<forall>i \<in> {lowest_out s..highest_out s}. \<exists>j. (v, j) \<in> ooov\<beta> \<and> in_range j (approximation mode i I obs))
)
"

definition SEQ :: "('a list \<Rightarrow> 'a list) \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat \<times> nat) set" where
"SEQ proj A B = 
  {(v, i, j). j \<le> i \<and> (v, j) \<in> B \<and> (\<forall>k \<in> {j + 1 ..< i + 1}. (proj v, k) \<in> A)}"

definition "wf_Sats mode proj I obs ooov\<alpha> ooov\<beta> sats \<longleftrightarrow> 
  (\<forall>s \<in> set (active sats). wf_Sat mode proj I obs ooov\<alpha> ooov\<beta> s) \<and> 
  sorted_wrt (\<lambda>x y. highest_tp x < highest_tp y) (active sats) \<and>
  sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats) \<and> 
  \<not>overlap (active sats) mode \<and> \<not>overlap_seqs (parked sats) mode \<and>
  (\<forall>(v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>.
    if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and>
      in_range i' (approximation Temporal.Past j I obs)
    then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
    else \<exists>s \<in> set (parked sats). beta_tp s = j)"


definition overlapping :: "Ranges \<Rightarrow> Ranges \<Rightarrow> Ranges" where
  "overlapping l r = (case (l, r) of
       (Range left_l left_r, Range right_l right_r) \<Rightarrow> 
              (let inter = {left_l .. left_r} \<inter> {right_l .. right_r} in
              (if Set.is_empty inter then Empty else Ranges.Range (Min inter) (Max inter)))
     | (_, Empty) \<Rightarrow> Empty
     | (Empty, _) \<Rightarrow> Empty)"

definition compute_sat :: "Temporal \<Rightarrow> tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> nat list \<Rightarrow> (Seq + Sat) \<times> Ranges" where
"compute_sat mode tp I obs seqs = (
  let seqs = get_pseq mode tp seqs;
      approx = approximation mode tp I obs;
      overlap = overlapping seqs approx;
      seq' = (if Temporal.Past = mode then up seqs else low seqs)
  in 
    ((if overlap = Empty then Inl (Seq tp seq') 
      else Inr (Sat tp tp seq' (low overlap) (up overlap))), overlap))"

value \<open>
compute_sat Temporal.Past 0 (interval 0 10) [Literal 0 0, Interval 1 0 4 5, Literal 5 5] [1,2,3,4,5]
\<close>

definition insert_into_parked :: "Sats \<Rightarrow> Seq \<Rightarrow> (Sats \<times> nat list)" where
 "insert_into_parked sats sat = (let parked' = sort_key beta_tp (parked sats @ [sat]) in (Sats (active sats) (parked'), []))"


definition merge_sat :: "Temporal \<Rightarrow> Sat \<Rightarrow> Sat \<Rightarrow> Sat \<times> tp list" where
 "merge_sat mode a b = (
   let 
    sat = Sat (min (lowest_tp a) (lowest_tp b)) (max (highest_tp a) (highest_tp b))
    (if Temporal.Past = mode then (max (seq a) (seq b)) else (min (seq a) (seq b)))
    (min (lowest_out a) (lowest_out b)) (max (highest_out a) (highest_out b));
    out = [(lowest_out b) ..< (highest_out b)+1]
   in 
    (sat, out)
)"

value \<open>merge_sat Temporal.Past (Sat 6 6 10 6 10) (Sat 0 0 5 0 5)\<close>
value \<open>merge_sat Temporal.Past (Sat 2 3 3 2 3) (Sat 4 4 4 4 4) \<close>

fun chain_merge :: "Temporal \<Rightarrow> Sat \<Rightarrow> Sat list \<Rightarrow> tp list \<Rightarrow> Sat \<times> tp list" where
  "chain_merge mode sat [] acc = (sat, acc)"
| "chain_merge mode sat (x#xs) acc = (
    let (sat', out') = (merge_sat mode sat x) in chain_merge mode sat' xs (List.union out' acc))"

value \<open>
chain_merge Temporal.Past (Sat 4 4 4 4 4) [(Sat 3 3 3 3 3), (Sat 5 5 5 5 5)] []
\<close>

definition novel_output :: "nat list \<Rightarrow> nat list \<Rightarrow> nat list" where
 "novel_output a b = filter (\<lambda>i. i \<notin> set b) a"

definition merge_sat_into_active :: "Temporal \<Rightarrow> Sat \<Rightarrow> bool list \<Rightarrow> Sat list \<Rightarrow> Sat list \<times> nat list" where 
 "merge_sat_into_active mode sat connects sats = (
  let 
    prefix = takeWhile (\<lambda>(b, sats). \<not> b) (zip connects sats);
    without_prefix = dropWhile (\<lambda>(b, sats). \<not> b) (zip connects sats);
    connects = takeWhile (\<lambda>(b, sats). b) without_prefix;
    postfix = dropWhile (\<lambda>(b, sats). b) without_prefix;

    prefix' = map snd prefix;
    connects' = map snd connects;
    postfix' = map snd postfix;
    new_out = [(lowest_out sat) ..< (highest_out sat)+1];
    (connects'', old_out') = chain_merge mode sat connects' [];
    diff = novel_output new_out old_out'
  in
    (prefix' @ [connects''] @ postfix', diff)
)"

value \<open>
merge_sat_into_active Temporal.Past (Sat 4 4 4 4 4) [False, True, True, False] [(Sat 0 0 0 0 0), (Sat 3 3 3 3 3), (Sat 5 5 5 5 5), (Sat 7 7 7 7 7)]
\<close>

value "is_connected Temporal.Past (Sat 4 4 4 4 4) (Sat 5 7 7 5 7)"

value \<open>
merge_sat_into_active Temporal.Past (Sat 4 4 4 4 4) [False, True, True, False] [(Sat 0 0 0 0 0), (Sat 2 3 3 2 3),  (Sat 5 7 7 5 7), (Sat 9 9 9 9 9)]
\<close>

value \<open>
merge_sat_into_active Temporal.Past (Sat 6 6 6 6 6) [False, False, True, False] [(Sat 0 0 0 0 0), (Sat 2 3 3 2 3),  (Sat 5 7 7 5 7), (Sat 9 9 9 9 9)]
\<close>

definition insert_into_active_inner :: "Temporal \<Rightarrow> Sat list \<Rightarrow> Sat \<Rightarrow> bool \<Rightarrow> (Sat list \<times> nat list)" where
  "insert_into_active_inner mode sats sat init_f  = (
      let connecting = map (\<lambda>sa. is_connected mode sat sa) (sats);
          no_overlap = list_all Not connecting
      in 
        (if no_overlap 
         then (sort_key highest_tp (sats @ [sat]), if init_f then [lowest_out sat ..< highest_out sat + 1] else [])
         else merge_sat_into_active mode sat connecting (sats)))"

value \<open>
  let mode = Temporal.Past;
      sats = [(Sat 0 0 0 0 0), (Sat 2 2 2 2 2), (Sat 5 5 5 5 5), (Sat 7 7 7 7 7)];
      sat = (Sat 4 4 4 4 4);
      connecting = [True, True, False]
  in
   (Option.is_none (find Not connecting))
\<close>

value \<open>
insert_into_active_inner Temporal.Past ([(Sat 0 0 0 0 0), (Sat 2 2 2 2 2), (Sat 5 5 5 5 5), (Sat 7 7 7 7 7)])  (Sat 9 9 9 9 9) 
\<close>

value \<open>
insert_into_active_inner Temporal.Past  [(Sat 0 0 0 0 0), (Sat 2 3 3 2 3), (Sat 5 7 7 5 7), (Sat 9 9 9 9 9)] (Sat 6 6 6 6 6)  True
\<close>

value \<open>
insert_into_active_inner Temporal.Past  [(Sat 0 0 0 0 0), (Sat 2 3 3 2 3), (Sat 6 6 6 6 6), (Sat 5 7 7 5 7), (Sat 9 9 9 9 9)] (Sat 4 4 4 4 4)  True
\<close>

definition insert_into_active :: "Temporal \<Rightarrow> Sats \<Rightarrow> Sat \<Rightarrow> bool \<Rightarrow> (Sats \<times> nat list)" where
 "insert_into_active mode sats sat init_f = (
   let (sats', out') = insert_into_active_inner mode (active sats) sat init_f
   in (Sats sats' (parked sats), out'))"

value \<open>
insert_into_active Temporal.Past (Sats [(Sat 0 0 0 0 0), (Sat 2 2 2 2 2), (Sat 5 5 5 5 5), (Sat 7 7 7 7 7)] [])  (Sat 9 9 9 9 9) 
\<close>


definition insert_beta_in_sats :: "Sats \<Rightarrow> Temporal \<Rightarrow> tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> nat list \<Rightarrow> (Sats \<times> nat list)" where
 "insert_beta_in_sats sats mode tp I obs seqs = (
   let (result, out) = compute_sat mode tp I obs seqs
   in (case result of
         Inl seq_val \<Rightarrow> insert_into_parked sats seq_val
       | Inr sat_val \<Rightarrow> insert_into_active mode sats sat_val True
      ))"

definition insert_beta :: "Temporal \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a \<alpha>_\<beta>_mapping  \<times> nat list" where
  "insert_beta mode \<alpha>_key \<beta>_key tp I obs_seq mapping = (
   case  mapping \<alpha>_key of Some (inner_map, pseq) \<Rightarrow> let
     sats = (case inner_map \<beta>_key of Some sats \<Rightarrow> sats | None \<Rightarrow> Sats [] []);
     (sats', output) = insert_beta_in_sats sats mode tp I obs_seq pseq;
     new_mapping = mapping(\<alpha>_key \<mapsto> (inner_map(\<beta>_key \<mapsto> sats'), pseq))
   in
     (new_mapping, output)
  | None \<Rightarrow> let
     (sats', output) = insert_beta_in_sats (Sats [] []) mode tp I obs_seq [];
     new_mapping = mapping(\<alpha>_key \<mapsto> ((Map.empty)(\<beta>_key \<mapsto> sats'), []))
   in (new_mapping, output)
)"

value \<open>
let 
sats =  (Sats [(Sat 0 0 0 0 0), (Sat 2 2 2 2 2), (Sat 5 5 5 5 5), (Sat 7 7 7 7 7)] []);
mapping = Map.empty([1::nat] \<mapsto> ((Map.empty)([1,2] \<mapsto> sats), [])) in
insert_beta Temporal.Past [1] [1,2] 4 (interval 0 0) [Literal 0 0, Interval 1 0 3 4, Literal 4 4, Literal 5 5] mapping 
\<close>


definition new_output :: "Sat \<Rightarrow> Ranges \<Rightarrow> bool" where
  "new_output sat r = (let
    overlap = overlapping r (Ranges.Range (lowest_tp sat) (seq sat));
    prev_out = Ranges.Range (lowest_out sat) (highest_out sat);
    res = ranges_diff overlap prev_out 
   in res \<noteq> Empty)"

definition update_sat :: "Temporal \<Rightarrow> Sat \<Rightarrow> Ranges \<Rightarrow> Ranges \<Rightarrow> Sat \<times> tp list" where
  "update_sat mode sat prev_r curr_r = 
    (let (new_l, new_u, out) = (case (prev_r, curr_r) of 
        (Ranges.Range a _, Ranges.Range _ d) \<Rightarrow> 
          ((min a (lowest_out sat), 
           (max d (highest_out sat)), 
           [a ..< (lowest_out sat)] @ [(highest_out sat)+1 ..< Suc d]))
      | (Empty, Ranges.Range _ d) \<Rightarrow> (lowest_out sat, (max d (highest_out sat)), [(highest_out sat)+1 ..< Suc d])
      | (Ranges.Range a _, Empty) \<Rightarrow> (min a (lowest_out sat), highest_out sat, [a ..< (lowest_out sat)])
      | (Empty, Empty) \<Rightarrow> (lowest_out sat, highest_out sat, []));
      new_l' = (if mode = Temporal.Past then max new_l (lowest_tp sat) else max new_l (seq sat));
      new_u' = (if mode = Temporal.Past then min new_u (seq sat) else min new_u (highest_tp sat));
      out' = filter (\<lambda>v. v \<ge> new_l' \<and> v \<le> new_u') out
     in
        (Sat (lowest_tp sat) (highest_tp sat) (seq sat) new_l' new_u', out')
)"


fun split_on_opt_time_passive :: "Temporal \<Rightarrow> Seq list \<Rightarrow> Seq list \<Rightarrow> Sat list \<Rightarrow> tp list \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I> \<Rightarrow> (Seq list \<times> Sat list \<times> tp list)" where 
  "split_on_opt_time_passive mode [] old new acc obs_seq I = (old, new, acc)"
| "split_on_opt_time_passive mode (sat#xs) old new acc obs_seq I = 
    (let (seq_sat, out) = compute_sat mode (beta_tp sat) I obs_seq (if mode = Temporal.Past then [(beta_tp sat) ..< (sequence sat)+1] else [(sequence sat) ..< (beta_tp sat)+1]);
        out' = (if out = Empty then [] else [low out ..< (up out)+1]);
        acc' = List.remdups (out' @ acc)      
        in (case seq_sat of
         Inr sat_val \<Rightarrow> split_on_opt_time_passive mode xs old (sat_val # new) acc' obs_seq I
        | Inl seq_val \<Rightarrow> split_on_opt_time_passive mode xs (seq_val#old) new acc obs_seq I)
      )"

fun split_on_opt_time_active :: "Temporal \<Rightarrow> Sat list \<Rightarrow> Sat list \<Rightarrow> Sat list \<Rightarrow> tp list \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I> \<Rightarrow> (Sat list \<times> Sat list \<times> tp list)" where 
  "split_on_opt_time_active mode [] old new acc obs_seq I = (old, new, acc)"
| "split_on_opt_time_active mode (sat#xs) old new acc obs_seq I = 
    (let prev_approx = approximation mode (lowest_tp sat) I obs_seq;
         curr_approx = approximation mode (highest_tp sat) I obs_seq
      in
        if new_output sat prev_approx \<or> new_output sat curr_approx then
          let (sat', out) = update_sat mode sat prev_approx curr_approx; acc' = List.remdups (out @ acc) in
          split_on_opt_time_active mode xs old (sat' # new) acc' obs_seq I
        else 
          split_on_opt_time_active mode xs (sat#old) new acc obs_seq I)"

value \<open>
 let 
  mode = Temporal.Past;
  obs_seq = [Literal 0 0, Literal 1 1, Literal 2 2, Literal 3 3];
  I = (interval 0 2);
  sat = (Sat 2 2 3 0 0);
  prev_approx = approximation mode (lowest_tp sat) I obs_seq;
  curr_approx = approximation mode (highest_tp sat) I obs_seq
 in 
  update_sat mode sat prev_approx curr_approx\<close>


fun append_parked :: "Sat list \<Rightarrow> Sat list \<Rightarrow> Sat list" where
  "append_parked sats [] = sats"
| "append_parked sats (sat#xs) = append_parked (sort_key highest_tp (sats @ [sat])) xs"

fun apply_updates_list :: "Temporal \<Rightarrow> Sat list \<Rightarrow> Sat list \<Rightarrow> nat list \<Rightarrow> (Sat list \<times> nat list)" where
  "apply_updates_list mode sats [] res = (sats, res)"
| "apply_updates_list mode sats (x#xs) res = 
    (let (sats', res') = insert_into_active_inner mode sats x False in apply_updates_list mode sats' xs (res @ res'))"

definition update_sats_time :: "Temporal \<Rightarrow> Sats \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I>  \<Rightarrow> (Sats \<times> nat list)" where 
 "update_sats_time mode sats obs_seq I = (
  let 
    (parked, unparked, out) = split_on_opt_time_passive mode (parked sats) [] [] [] obs_seq I;
    (active, updated, out') = split_on_opt_time_active mode (active sats) [] [] [] obs_seq I;
    (new_active, out'') = apply_updates_list mode active (unparked @ updated) []
  in
    (Sats new_active parked, List.remdups (out @ out' @ out'')))"

value \<open>
  let 
    mode = Temporal.Past;
    sats = (Sats [(Sat 2 2 3 2 2)] []);
    obs_seq = [Literal 0 0, Literal 1 1, Literal 2 2, Literal 3 3];
    I = (interval 0 2)
  in
    update_sats_time mode sats obs_seq I
\<close>

value \<open>
 let 
  mode = Temporal.Past;
  obs_seq = [Literal 0 0, Literal 1 1, Literal 2 2, Literal 3 3];
  I = (interval 0 2);
  sats =  (Sats [] [(Seq 0 3)])
 in 
  split_on_opt_time_passive mode (parked sats) [] [] [] obs_seq I
\<close>


value \<open>
 let 
  mode = Temporal.Past;
  obs_seq = [Literal 0 0, Literal 1 1, Literal 2 2, Literal 3 3];
  I = (interval 0 2);
  sats =  (Sats [] [(Seq 0 3)])
 in 
  update_sats_time mode sats obs_seq I
\<close>


definition insert_time :: "Temporal \<Rightarrow> tp \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I> \<Rightarrow> ('a list \<times> 'a list list) list 
  \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<times> ('a list \<times> nat list) list" where 
  "insert_time mode tp obs_seq I back_index mapping = (
   let
    \<alpha>s = back_index_all_\<alpha> back_index;
    res = map (\<lambda>\<alpha>. case mapping \<alpha> of None \<Rightarrow> undefined | Some (inner, pseq) \<Rightarrow> (let 
          \<beta>s = back_index_all_\<beta> \<alpha> back_index; 
          new_inner = map (\<lambda>\<beta>. (case inner \<beta> of 
                     None \<Rightarrow> (Sats [] [], []) 
                   | Some sats \<Rightarrow> update_sats_time mode sats obs_seq I)) \<beta>s;
          new_sats = map fst new_inner;          
          outputs = zip \<beta>s (map snd new_inner);
          mapping' = map_of (zip \<beta>s new_sats)
         in  ((mapping', pseq), outputs))) \<alpha>s;
    new_mappings = map fst res;
    aggr_output  = concat (map snd res)
   in
    ((map_of (zip \<alpha>s new_mappings)), aggr_output))"


value \<open>
 let 
  mode = Temporal.Past;
  tp = 0;
  obs_seq = [Literal 0 0, Literal 1 1, Literal 2 2];
  interval = (interval 0 2);
  back_index = [([1::nat], [[1::nat,3]])];
  sats =  (Sats [] [(Seq 0 3)]);
  mapping = Map.empty([1::nat] \<mapsto> ((Map.empty)([1,3] \<mapsto> sats), [0,1,2,3]))
 in 
  insert_time mode tp obs_seq interval back_index mapping
\<close>


definition pseq_fn_sat :: "Temporal \<Rightarrow> Sat \<Rightarrow> nat list \<Rightarrow> Sat" where
  "pseq_fn_sat mode sat pseq = (
     let fix = if mode = Temporal.Past then (lowest_tp sat) else (highest_tp sat);
         seq' = get_pseq mode fix pseq;
         seq'' = (if Temporal.Past = mode then max (seq sat) (up seq') else min (seq sat) (low seq'))
     in Sat (lowest_tp sat) (highest_tp sat) seq'' (lowest_out sat) (highest_out sat)
)"

definition pseq_fn_seq :: "Temporal \<Rightarrow> Seq \<Rightarrow> nat list \<Rightarrow> Seq" where
  "pseq_fn_seq mode seq_val pseq = (
     let fix = beta_tp seq_val;
         seq' = get_pseq mode fix pseq;
         seq'' = (if Temporal.Past = mode then max (sequence seq_val) (up seq') else min (sequence seq_val) (low seq'))
     in Seq (beta_tp seq_val) seq''
)"

definition update_alpha_sats :: "Temporal \<Rightarrow> Sats \<Rightarrow> nat list \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I> \<Rightarrow> (Sats \<times> nat list)" where
 "update_alpha_sats mode sats pseq obs_seq I = (
    let 
      parked' = map (\<lambda>sat. pseq_fn_seq mode sat pseq) (parked sats);
      active' = map (\<lambda>sat. pseq_fn_sat mode sat pseq) (active sats);
      sats' = Sats active' parked'
   in   
      update_sats_time mode sats' obs_seq I
  )"


value \<open>
  let 
    mode = Temporal.Past;
    \<alpha>_key = [4::nat];
    tp = 3;
    obs_seq = [Literal 0 0, Literal 1 1, Literal 2 2, Literal 3 3, Literal 4 4];
    I = (interval 0 5);
    back_index = [([4::nat], [[4::nat, 5::nat]])];
    sats = (Sats [(Sat 1 1 2 1 2)] []);
    pseq = [0::nat,1,2];
    mapping = Map.empty([4::nat] \<mapsto> ((Map.empty)([4::nat,5] \<mapsto> sats), pseq));
    pseq' = List.insert tp pseq;
    all_\<beta> = back_index_all_\<beta> \<alpha>_key back_index;
    inner_map =  ((Map.empty)([4::nat,5] \<mapsto> sats))
  in
   map (\<lambda>\<beta>. let sats = case inner_map \<beta> of None \<Rightarrow> (Sats [] []) | Some x \<Rightarrow> x ; 
           (sats, output) = update_alpha_sats mode sats pseq' obs_seq I  
    in (\<beta>, sats, output)) all_\<beta>
\<close>



value \<open>
  let 
    mode = Temporal.Past;
    sats = (Sats [] [(Seq 2 2)]);
    pseq = [3,4,5,6,7];
    obs_seq = [Literal 0 0, Literal 1 1, Literal 2 2, Literal 3 3];
    I = (interval 0 2)
  in
    update_alpha_sats mode sats pseq obs_seq I
\<close>

definition insert_alpha :: "Temporal \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I> \<Rightarrow>
 ('a list \<times> 'a list list) list \<Rightarrow> 'a \<alpha>_\<beta>_mapping 
 \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<times> ('a list \<times> tp list) list" where
  "insert_alpha mode \<alpha>_key tp obs_seq I back_index mapping = (
    case mapping \<alpha>_key of Some (inner_map, pseq) \<Rightarrow> let
      pseq' = List.insert tp pseq;
      all_\<beta> = back_index_all_\<beta> \<alpha>_key back_index;
      \<beta>_sats_output = map (\<lambda>\<beta>. let sats = case inner_map \<beta> of None \<Rightarrow> (Sats [] []) | Some x \<Rightarrow> x ; 
                                   (sats, output) = update_alpha_sats mode sats pseq' obs_seq I  
                               in (\<beta>, sats, output)) all_\<beta>;
      output = map (\<lambda>(\<beta>, _, outs). (\<beta>, outs)) \<beta>_sats_output;
      satss = map (\<lambda>(\<beta>, sats, _). (\<beta>, sats)) \<beta>_sats_output
    in
     (mapping(\<alpha>_key \<mapsto> (map_of satss, pseq')), output)
   | None \<Rightarrow> (mapping(\<alpha>_key \<mapsto> (Map.empty , [tp])), []))"


value \<open>
  let 
    mode = Temporal.Past;
    \<alpha>_key = [4::nat];
    tp = 3;
    obs_seq = [Literal 0 0, Literal 1 1, Literal 2 2, Literal 3 3, Literal 4 4];
    I = (interval 0 5);
    back_index = [([4::nat], [[4::nat, 5::nat]])];
    sats = (Sats [] [(Seq 1 2)]);
    pseq = [0,1,2];
    mapping = Map.empty([4::nat] \<mapsto> ((Map.empty)([4::nat,5] \<mapsto> sats), pseq))
  in
    insert_alpha mode \<alpha>_key tp obs_seq I back_index mapping
\<close>


value \<open>
  let 
    mode = Temporal.Past;
    \<alpha>_key = [1::nat];
    tp = 3;
    obs_seq = [Literal 0 0, Literal 1 1, Literal 2 2, Literal 3 3, Literal 4 4];
    I = (interval 0 2);
    back_index = [([1::nat], [[1::nat, 3::nat]])];
    sats = (Sats [] [(Seq 2 2)]);
    pseq = [0,1,2,3];
    mapping = Map.empty([1::nat] \<mapsto> ((Map.empty)([1::nat,3] \<mapsto> sats), pseq))
  in
    insert_alpha mode \<alpha>_key tp obs_seq I back_index mapping
\<close>

definition into_output :: "('a list \<times> tp list) list \<Rightarrow> ('a list \<times> tp) list" where
 "into_output xs = concat (map (\<lambda>x. map (\<lambda>tp. (fst x, tp)) (snd x)) xs)"

(* In the condition we will only consider tps below the frontier that are guaranteed to be defined *)
definition clean_up_sats :: "Temporal \<Rightarrow> tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> 'a list \<Rightarrow> Sats \<Rightarrow> ('a list \<times> Sats) option" where
  "clean_up_sats mode f_tp I obs_seq \<beta> sats = (
    let 
      cond_active = (if mode = Temporal.Future then (\<lambda>sat. \<not>((highest_tp sat) < f_tp))
              else (\<lambda>sat. let 
                      tp = (highest_tp sat);
                      (tp_ts, _) = approximate_ts tp obs_seq;
                      (f_ts, _) = approximate_ts f_tp obs_seq
                    in \<not>(tp < f_tp \<and> enat tp_ts + right I < enat f_ts)));
       cond_passive = (if mode = Temporal.Future then (\<lambda>sat. \<not>((beta_tp sat) < f_tp))
              else (\<lambda>sat. let 
                      tp = (beta_tp sat);
                      (tp_ts, _) = approximate_ts tp obs_seq;
                      (f_ts, _) = approximate_ts f_tp obs_seq
                    in \<not>(tp < f_tp \<and> enat tp_ts + right I < enat f_ts)));
        active' = filter cond_active (active sats);
        parked' = filter cond_passive (parked sats)
      in
       if active' = [] \<and> parked' = [] then None else Some (\<beta>, Sats active' parked'))"

value \<open>
 let 
  mode = Temporal.Past;
  I = interval 0 2;
  obs_seq = [Literal 0 0, Literal 1 1, Literal 2 2, Literal 3 3, Literal 4 4, Literal 5 5, Literal 6 6];
  f_tp = 3;
  \<beta> = [0::nat];
  sats =  (Sats [(Sat 0 0 2 0 2)] [])
 in  
   clean_up_sats mode f_tp I obs_seq \<beta> sats  
\<close>

definition clean_up_pseq :: "tp \<Rightarrow> tp list \<Rightarrow> tp list" where
 "clean_up_pseq f_tp pseq = filter (\<lambda>n. f_tp \<le> n) pseq"

definition clean_up_inner_mapping :: "Temporal \<Rightarrow> tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> 'a list list \<Rightarrow> ('a list \<rightharpoonup> Sats) \<Rightarrow> ('a list list \<times> ('a list \<rightharpoonup> Sats))" where
 "clean_up_inner_mapping mode f_tp I obs_seq \<beta>s mapping = (
    let 
      flat_mapping = map (\<lambda>\<beta>. case mapping \<beta> of 
                 None \<Rightarrow> None 
               | Some sats \<Rightarrow> clean_up_sats mode f_tp I obs_seq \<beta> sats
          ) \<beta>s;
      flat_mapping' = filter (\<lambda>i.  i \<noteq> None) flat_mapping;
      flat_mapping'' = map the flat_mapping';
      \<beta>s' = map (\<lambda>(\<beta>, _). \<beta>) flat_mapping''
    in
      (\<beta>s', map_of flat_mapping'')
)"

definition clean_up_temporal :: "Temporal \<Rightarrow> tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> 'a list list) list \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> (('a list \<times> 'a list list) list \<times> 'a \<alpha>_\<beta>_mapping)" where
 "clean_up_temporal mode f_tp I obs_seq back_index mapping = (
   let
      \<alpha>s = back_index_all_\<alpha> back_index;
      mapping' = map (
       \<lambda>\<alpha>. case mapping \<alpha> of 
           None \<Rightarrow> None 
         | Some (inner, pseq) \<Rightarrow> 
            (let 
               pseq' = clean_up_pseq f_tp pseq;
               (\<beta>s', inner') = clean_up_inner_mapping mode f_tp I obs_seq (back_index_all_\<beta> \<alpha> back_index) inner   
             in
               if \<beta>s' = [] \<and> pseq' = [] then
                  None
               else
                  Some ((\<alpha>, \<beta>s'), (inner', pseq')) 
            )    
      ) \<alpha>s;
      mapping'' = filter (\<lambda>entry. entry \<noteq> None) mapping';
      mapping''' = map the mapping'';
      back_index' = map fst mapping''';
      new_map = map (\<lambda>((\<alpha>, _), x). (\<alpha>, x)) mapping'''
   in (back_index', map_of new_map))"


value \<open>
let 
 I = interval 0 1;
 obs_seq = [Literal 0 0, Literal 1 1, Literal 2 2, Literal 3 3, Literal 4 4, Literal 5 5, Literal 6 6];
 f_tp = 4;
 mode = Temporal.Past;
 back_index = [([0::nat], [[0::nat, 1::nat], [0::nat, 2::nat]]), ([2::nat],[[2::nat, 4::nat]])];
 pseq = [0::nat,1,2,3];
 mapping = map_of [
   ([0::nat], ( 
     map_of [
             ([0::nat, 1::nat], (Sats [(Sat 0 0 2 0 2)] [])),
             ([0::nat, 2::nat], (Sats [(Sat 5 5 5 5 5)] []))
            ], pseq)),
    ([2::nat], ( 
     map_of [
             ([2::nat, 4::nat], (Sats [(Sat 2 2 2 2 2)] [(Seq 1 1)]))
            ], pseq))
  ];
 (back_index', sats_seq') = clean_up_temporal mode f_tp I obs_seq back_index mapping
in
 case (sats_seq' [2::nat]) of None \<Rightarrow> [10::nat] | Some (x, y) \<Rightarrow> y
\<close>


value \<open>
let 
 s = merge_sat_into_active Temporal.Past (Sat 6 6 6 6 6) [False, True, False, True, False] [(Sat 0 0 0 0 0), (Sat 2 3 3 2 3), (Sat 5 7 7 5 7), (Sat 9 9 9 9 9)]
in 
merge_sat_into_active Temporal.Past (Sat 4 4 4 4 4) [False, True, True, False] [(Sat 0 0 0 0 0), (Sat 2 3 3 2 3), (Sat 5 7 7 5 7), (Sat 9 9 9 9 9)]
\<close>


primcorec since_op :: "(2 \<Rightarrow> tp) \<Rightarrow> ('a list \<Rightarrow> 'a list) \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> ('a list \<times> 'a list list) list \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a binary_operator" where
  "since_op f proj I obs attrs back_index sats_seqs = Op (\<lambda>i. case i of 
     input.Val k i v \<Rightarrow> (if k=1 
      then (let back_index = back_index_add_\<alpha> v back_index;
                (sats_seq', output) = insert_alpha Temporal.Past v i obs I back_index sats_seqs
             in (List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i v) is) output, since_op f proj I obs attrs back_index sats_seq')) 
      else (let \<alpha>_key = proj v;
                back_index = back_index_add_\<beta> \<alpha>_key v back_index;
                (sats_seq', output) = insert_beta Temporal.Past \<alpha>_key v i I obs sats_seqs
             in (map (\<lambda>i. output.Val i v) output, since_op f proj I obs attrs back_index sats_seq')))
   | input.TS i t \<Rightarrow> (let obs' = insert_into_obsseq i t obs;
                         (sats_seq', output) = insert_time Temporal.Past i obs' I back_index  sats_seqs
                      in (List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i v) is) output, since_op f proj I obs' attrs back_index sats_seq'))
   | input.Adv k i \<Rightarrow> let f' = f(k := i); m = min (f' 1) (f' 2);
       adv = if min (f 1) (f 2) < m then [output.Adv m] else []\<comment> \<open>;
       (back_index', sats_seqs') = clean_up_temporal Temporal.Past m I obs back_index sats_seqs\<close>
      in (adv, since_op f' proj I obs attrs back_index\<comment> \<open>'\<close> sats_seqs\<comment> \<open>'\<close>))"


primcorec until_op :: "(2 \<Rightarrow> tp) \<Rightarrow> ('a list \<Rightarrow> 'a list) \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> ('a list \<times> 'a list list) list \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a binary_operator" where
  "until_op f proj I obs attrs back_index sats_seqs = Op (\<lambda>i. case i of 
     input.Val k i v \<Rightarrow> (if k=1 
      then (let back_index = back_index_add_\<alpha> v back_index;
                (sats_seqs, output) = insert_alpha Temporal.Future v i obs I back_index sats_seqs
             in (List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i v) is) output, until_op f proj I obs attrs back_index sats_seqs)) 
      else (let \<alpha>_key = proj v;
                back_index = back_index_add_\<beta> \<alpha>_key v back_index;
                (sats_seqs, output) = insert_beta Temporal.Future \<alpha>_key v i I obs sats_seqs
             in (map (\<lambda>i. output.Val i v) output, until_op f proj I obs attrs back_index sats_seqs)))
   |  input.TS i t \<Rightarrow> (let obs' = insert_into_obsseq i t obs;
                         (sats_seqs, output) = insert_time Temporal.Future i obs' I back_index  sats_seqs
                      in (List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i v) is) output, until_op f proj I obs' attrs back_index sats_seqs))
   | input.Adv k i  \<Rightarrow> ([], until_op f proj I obs attrs back_index sats_seqs)
)"

fun build :: "tra \<Rightarrow> event_data poperator" where
  "build (Pred p ts) = pred_op p ts"
| "build (Exists \<alpha>) = comp_op (\<lambda>k. build \<alpha>) (exists_op (fv_tra \<alpha>) Map.empty)"
| "build (Union \<alpha> \<beta>) = comp_op (\<lambda>k. if k = 1 then build \<alpha> else build \<beta>) (union_op (\<lambda>_. 0) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) Map.empty)"
| "build (Join \<alpha> \<beta>) = comp_op (\<lambda>k. if k = 1 then build \<alpha> else build \<beta>) (join_op (\<lambda>_. 0) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) (\<lambda>_. Map.empty))"
| "build (AntiJoin \<alpha> \<beta>) = comp_op (\<lambda>k. if k = 1 then build \<alpha> else build \<beta>) (antijoin_op (\<lambda>_. 0) (perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)) (\<lambda>_. Map.empty))"
| "build (Since \<alpha> I \<beta>) = comp_op (\<lambda>k. if k = 1 then build \<alpha> else build \<beta>) (since_op (\<lambda>_. 0) (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I 
              [InfInterval 0 0] (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty)"
| "build (Until \<alpha> I \<beta>) = comp_op (\<lambda>k. if k = 1 then build \<alpha> else build \<beta>) (until_op (\<lambda>_. 0) (perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)) I 
              [InfInterval 0 0] (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty)"
| "build _ = undefined"

definition "ANTIJOIN proj A B = {(v,i). (v,i) \<in> A \<and> (\<forall>w. (w,i) \<in> B \<longrightarrow> w \<noteq> proj v)}"

definition "wf_antijoini (wm_\<alpha> :: 'a :: preorder) (wm_\<beta> :: 'a) ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs \<longleftrightarrow>
  f (1 :: 2) = wm_\<alpha> \<and>
  f (2 :: 2) = wm_\<beta> \<and>
  proj = perm_tuple (fv_tra \<alpha>)  (fv_tra \<beta>) \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  FV_tra \<beta> \<subseteq> FV_tra \<alpha> \<and>
  (\<forall>(v,_) \<in> ooov\<alpha>. length v = length (attrs 1)) \<and>
  (\<forall>(v,_) \<in> ooov\<beta>. length v = length (attrs 2)) \<and>
  {(v, tp). v \<in> case_option {} set (bufs (1 :: 2) tp)} = {(v, tp) \<in> ooov\<alpha>. tp \<ge> wm_\<beta> \<and> (proj v, tp) \<notin> ooov\<beta>} \<and>
  {(v, tp). v \<in> case_option {} set (bufs (2 :: 2) tp)} = {(v, tp) \<in> ooov\<beta>. tp \<ge> min wm_\<alpha> wm_\<beta>}"


lemma wf_antijoini_cong_ooov\<alpha>:
  assumes "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs"
  assumes "{(v, tp) \<in> ooov\<alpha>'. tp \<ge> wm_\<beta>  \<and> (proj v, tp) \<notin> ooov\<beta>} = {(v, tp) \<in> ooov\<alpha>. tp \<ge> wm_\<beta>  \<and> (proj v, tp) \<notin> ooov\<beta>}"
  assumes "\<forall>(v,_) \<in> ooov\<alpha>'. length v = length (attrs 1)"
  shows "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha>' ooov\<beta> \<alpha> \<beta> f proj attrs bufs"
  using assms unfolding wf_antijoini_def by auto

lemma wf_antijoini_cong_ooov\<beta>:
  assumes "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs"
  assumes "{(v, tp) \<in> ooov\<beta>'. tp \<ge> min wm_\<alpha> wm_\<beta>} = {(v, tp) \<in> ooov\<beta>. tp \<ge> min wm_\<alpha> wm_\<beta>}"
  assumes "\<forall>(v,_) \<in> ooov\<beta>'. length v = length (attrs 2)"
  shows "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta>' \<alpha> \<beta> f proj attrs bufs"
proof -
  have H: "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs" using assms(1) .
  have H_conjs: "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>" "proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)"
    "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>" "FV_tra \<beta> \<subseteq> FV_tra \<alpha>"
    "\<forall>(v,_)\<in>ooov\<alpha>. length v = length (attrs 1)"
    using H unfolding wf_antijoini_def by auto
  have buf1: "{(v, tp). v \<in> case_option {} set (bufs (1 :: 2) tp)} =
    {(v, tp) \<in> ooov\<alpha>. tp \<ge> wm_\<beta> \<and> (proj v, tp) \<notin> ooov\<beta>}"
    using H unfolding wf_antijoini_def by auto
  have buf2: "{(v, tp). v \<in> case_option {} set (bufs (2 :: 2) tp)} =
    {(v, tp) \<in> ooov\<beta>. tp \<ge> min wm_\<alpha> wm_\<beta>}"
    using H unfolding wf_antijoini_def by auto
  have \<beta>cong: "\<And>v tp. tp \<ge> min wm_\<alpha> wm_\<beta> \<Longrightarrow> (v, tp) \<in> ooov\<beta>' \<longleftrightarrow> (v, tp) \<in> ooov\<beta>"
    using assms(2) by (auto simp: set_eq_iff)
  have aux: "\<And>v tp. wm_\<beta> \<le> tp \<Longrightarrow> (proj v, tp) \<notin> ooov\<beta>' \<longleftrightarrow> (proj v, tp) \<notin> ooov\<beta>"
    by (metis \<beta>cong dual_order.trans min_def)
  show ?thesis
    unfolding wf_antijoini_def
  proof (intro conjI)
    show "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>" "proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)"
      "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>" "FV_tra \<beta> \<subseteq> FV_tra \<alpha>"
      "\<forall>(v,_)\<in>ooov\<alpha>. length v = length (attrs 1)"
      using H_conjs by auto
    show "\<forall>(v,_)\<in>ooov\<beta>'. length v = length (attrs 2)"
      using assms(3) .
    show "{(v, tp). v \<in> case_option {} set (bufs (1 :: 2) tp)} =
      {(v, tp) \<in> ooov\<alpha>. tp \<ge> wm_\<beta> \<and> (proj v, tp) \<notin> ooov\<beta>'}"
      using buf1 aux by (simp add: set_eq_iff, auto)
    show "{(v, tp). v \<in> case_option {} set (bufs (2 :: 2) tp)} =
      {(v, tp) \<in> ooov\<beta>'. tp \<ge> min wm_\<alpha> wm_\<beta>}"
      using buf2 assms(2) by auto
  qed
qed

definition "wf_antijoin \<pi> \<alpha> \<beta> f proj attrs bufs \<longleftrightarrow>
  f (1 :: 2) = wm \<pi> \<alpha> \<and>
  f (2 :: 2) = wm \<pi> \<beta> \<and>
  proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>) \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  FV_tra \<beta> \<subseteq> FV_tra \<alpha> \<and>
  {(v, tp). v \<in> case_option {} set (bufs (1 :: 2) tp)} = {(v, tp) \<in> ANTIJOIN proj (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>). tp \<ge> wm \<pi> \<beta>} \<and>
  {(v, tp). v \<in> case_option {} set (bufs (2 :: 2) tp)} = {(v, tp) \<in> oooverdicts \<pi> \<beta>. tp \<ge> min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)}"


lemma wf_antijoini_clean:
   "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs \<Longrightarrow>
    wm_\<alpha>' = wm_\<alpha> \<Longrightarrow>
    wm_\<beta>' = wm_\<beta> \<Longrightarrow>
    (length o fst) ` ooov\<alpha>' \<subseteq> {length (fv_tra \<alpha>)} \<Longrightarrow>
    (length o fst) ` ooov\<beta>' \<subseteq> {length (fv_tra \<beta>)} \<Longrightarrow>
    \<forall>tp. tp \<ge> min wm_\<alpha> wm_\<beta> \<longrightarrow> (\<forall>v. (v, tp) \<in> ooov\<beta> \<longleftrightarrow> (v, tp) \<in> ooov\<beta>') \<Longrightarrow>
    \<forall>tp. tp \<ge> wm_\<beta> \<longrightarrow> (\<forall>v. (v, tp) \<in> ooov\<alpha> \<longleftrightarrow> (v, tp) \<in> ooov\<alpha>') \<Longrightarrow>
   wf_antijoini wm_\<alpha>' wm_\<beta>' ooov\<alpha>' ooov\<beta>' \<alpha> \<beta> f proj attrs bufs"
  unfolding wf_antijoini_def
  apply auto
  subgoal for a b
    apply (erule_tac x=b in allE)
    apply (erule impE)
     apply (rule order_trans[where ?y="f 2"])
      apply (simp add: min_def)
     apply assumption
    apply (erule_tac x="proj a" in allE)
    apply blast
    done
  subgoal for a b
    apply (erule_tac x=b in allE)
    apply (erule impE)
     apply (rule order_trans[where ?y="f 2"])
      apply (simp add: min_def)
     apply assumption
    apply (erule_tac x="proj a" in allE)
    apply blast
    done
  done

lemma wf_antijoin_init: "wf_antijoin \<pi> \<alpha> \<beta> f proj attrs bufs \<Longrightarrow>
  wf_antijoini (wm \<pi> \<alpha>) (wm \<pi> \<beta>) {(v, tp) \<in> ANTIJOIN proj (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>). tp \<ge> wm \<pi> \<beta>} (oooverdicts \<pi> \<beta>) \<alpha> \<beta> f proj attrs bufs"
  unfolding wf_antijoini_def wf_antijoin_def ANTIJOIN_def
  by (auto simp: oooverdicts_def)

lemmas wf_antijoini_init = wf_antijoin_init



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

definition JOIN :: "(2 \<Rightarrow> nat list) \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "JOIN attrs A B = {(u, i). length u = length (sane_union (attrs 1) (attrs 2)) \<and>
    (\<exists>v w. (v, i) \<in> A \<and> (w, i) \<in> B \<and>
    Map.empty(attrs 1 [\<mapsto>] v) = (Map.empty(sane_union (attrs 1) (attrs 2) [\<mapsto>] u) |` set (attrs 1)) \<and>
    Map.empty(attrs 2 [\<mapsto>] w) = (Map.empty(sane_union (attrs 1) (attrs 2) [\<mapsto>] u) |` set (attrs 2)))}"



definition "wf_unioni wm_\<alpha> wm_\<beta> ooov \<alpha> \<beta> f attrs X \<longleftrightarrow>
  f (1 :: 2) = wm_\<alpha> \<and>
  f (2 :: 2) = wm_\<beta> \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  FV_tra \<alpha> = FV_tra \<beta> \<and>
  length (attrs 1) = length (attrs 2) \<and>
  distinct (attrs 1) \<and> distinct (attrs 2) \<and>
  (\<forall>v u. (v,u) \<in> ooov \<longrightarrow> length v = length (attrs 1)) \<and>
  {(v, tp). v \<in> case_option {} id (X tp)} = {(v, tp) \<in> ooov. tp \<ge> min wm_\<alpha> wm_\<beta>}"

lemma wf_unioni_clean:
   "wf_unioni wm_\<alpha> wm_\<beta> ooov \<alpha> \<beta> f attrs bufs \<Longrightarrow>
    wm_\<alpha>' = wm_\<alpha> \<Longrightarrow>
    wm_\<beta>' = wm_\<beta> \<Longrightarrow>
    (length o fst) ` ooov' \<subseteq> {length (fv_tra \<alpha>)} \<Longrightarrow>
    \<forall>tp. tp \<ge> min wm_\<alpha> wm_\<beta> \<longrightarrow> (\<forall>v. (v, tp) \<in> ooov \<longleftrightarrow> (v, tp) \<in> ooov') \<Longrightarrow>
   wf_unioni wm_\<alpha>' wm_\<beta>' ooov' \<alpha> \<beta> f attrs bufs"
  by (auto simp add: wf_unioni_def)

definition "UNION attrs A B = A \<union> map_prod (perm_tuple (attrs 2) (attrs 1)) id ` B"

definition "wf_union \<pi> \<alpha> \<beta> f attrs X \<longleftrightarrow>
  f (1 :: 2) = wm \<pi> \<alpha> \<and>
  f (2 :: 2) = wm \<pi> \<beta> \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  FV_tra \<alpha> = FV_tra \<beta> \<and>
  length (attrs 1) = length (attrs 2) \<and> 
  distinct (attrs 1) \<and> distinct (attrs 2) \<and>
  {(v, tp). v \<in> case_option {} id (X tp)} = 
    {(v, tp) \<in> UNION attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>). 
    tp \<ge> min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)}"


definition "EXISTS attrs A = map_prod (perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs)) id ` A"

definition "wf_existsi wmi ooov \<alpha> attrs bufs \<longleftrightarrow>
  attrs = fv_tra \<alpha> \<and>
  {(v, tp). v \<in> case_option {} id (bufs tp)} = {(v, tp) \<in> ooov. tp \<ge> wmi}"

definition "wf_exists \<pi> \<alpha> attrs bufs \<longleftrightarrow>
  attrs = fv_tra \<alpha> \<and>
  {(v, tp). v \<in> case_option {} id (bufs tp)} =
    {(v, tp) \<in> EXISTS attrs (oooverdicts \<pi> \<alpha>). tp \<ge> wm \<pi> \<alpha>}"



definition obs_as_interval :: "obs \<Rightarrow> \<I>" where
  "obs_as_interval ob = (case ob of 
    Literal _ x \<Rightarrow> interval x x | 
    Interval _ x _ y \<Rightarrow> interval x y | 
    InfInterval _ x \<Rightarrow> interval x \<infinity>)"

lift_definition interval_add :: "\<I> \<Rightarrow> \<I> \<Rightarrow> \<I>" is
  "\<lambda>(l1, r1) (l2, r2). (l1 + l2, r1 + r2)"
  by (auto simp: plus_enat_def split: enat.splits) 

definition interval_contains :: "\<I> \<Rightarrow> \<I> \<Rightarrow> bool" where
  "interval_contains i1 i2 = (left i1 \<le> left i2 \<and> right i2 \<le> right i1)" 


definition SINCE :: "Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow>  ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
"SINCE I obs attrs A B = 
  {(v, i). 
    \<exists>j \<le> i. (v, j) \<in> B \<and> 
    (\<forall>k \<in> {j + 1 ..< i + 1}. (perm_tuple (attrs 1) (attrs 2) v, k) \<in> A) \<and> 
    in_range i (approximation Temporal.Past j I obs)}"

definition obs_lt :: "obs \<Rightarrow> obs \<Rightarrow> bool" where
"obs_lt o1 o2 = (
  let (a,x) = (case o1 of Literal a x \<Rightarrow> (a,x) | Interval _ _ b y \<Rightarrow> (b,y) | InfInterval a x \<Rightarrow> (a,\<infinity>)) in 
  let (b,y) = (case o1 of Literal a x \<Rightarrow> (a,x) | Interval a x _ _ \<Rightarrow> (a,x) | InfInterval a x \<Rightarrow> (a,x)) in 
  a < b \<and> x < y
)"

fun obs_sorted where
  "obs_sorted (o1#o2#os) = (obs_lt o1 o2 \<and> obs_sorted (o2#os))" |
  "obs_sorted _ = True"

definition "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<longleftrightarrow>
  f (1 :: 2) = wm_\<alpha> \<and>
  f (2 :: 2) = wm_\<beta> \<and>
  proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>) \<and>
  obs_sorted obs \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  FV_tra \<alpha> \<subseteq> FV_tra \<beta> \<and>
  length (attrs 1) \<le> length (attrs 2) \<and>
  distinct (attrs 1) \<and> distinct (attrs 2) \<and>
  (\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b) \<and>
  (fst ` ooov\<alpha> \<union> proj ` fst ` ooov\<beta> = fst ` set back_index) \<and>
  (fst ` ooov\<beta> = {b. b \<in> set (back_index_all_\<beta> (proj b) back_index)}) \<and>
  distinct (back_index_all_\<alpha> back_index) \<and>
  (\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
  Some ((inner, pseq)) \<Rightarrow> (case inner \<beta>_key of
  Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> sats
  | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta>) \<and> \<alpha>_key \<in> fst ` set back_index \<and> (if \<alpha>_key \<in> fst ` ooov\<alpha> then set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>} else True)
  | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index)"

definition "wf_since \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<longleftrightarrow>
  f (1 :: 2) = wm \<pi> \<alpha> \<and>
  f (2 :: 2) = wm \<pi> \<beta> \<and>
  proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>) \<and>
  obs_sorted obs \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  FV_tra \<alpha> \<subseteq> FV_tra \<beta> \<and>
  length (attrs 1) \<le> length (attrs 2) \<and>
  distinct (attrs 1) \<and> distinct (attrs 2) \<and>
  (\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b) \<and>
  (fst ` (oooverdicts \<pi> \<alpha>) \<union> proj ` fst ` (oooverdicts \<pi> \<beta>) = fst ` set back_index) \<and>
  (fst ` (oooverdicts \<pi> \<beta>) = {b. b \<in> set (back_index_all_\<beta> (proj b) back_index)}) \<and>
  distinct (back_index_all_\<alpha> back_index) \<and>
  (\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
    Some ((inner, pseq)) \<Rightarrow> (case inner \<beta>_key of
        Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` (oooverdicts \<pi> \<beta>) \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) sats
  | None \<Rightarrow> \<beta>_key \<notin> fst ` (oooverdicts \<pi> \<beta>)) \<and> \<alpha>_key \<in> fst ` set back_index \<and> (if \<alpha>_key \<in> fst ` (oooverdicts \<pi> \<alpha>) then set pseq = {i. (\<alpha>_key, i) \<in> (oooverdicts \<pi> \<alpha>)} else True)
  | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index)"

lemma wf_sincei_init: "wf_since \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<Longrightarrow>
  wf_sincei (wm \<pi> \<alpha>) (wm \<pi> \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
  unfolding wf_sincei_def wf_since_def 
  apply (auto simp: oooverdicts_def split: option.splits)
  done
  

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
   wf_since \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<Longrightarrow>
   wf_state \<pi> M_Since (Since \<alpha> I \<beta>)"
| wf_Exists: "M_Exists = comp_op (\<lambda>k. M_\<alpha>) (exists_op attrs bufs) \<Longrightarrow>
    wf_state \<pi> M_\<alpha> \<alpha> \<Longrightarrow>
    wf_exists \<pi> \<alpha> attrs bufs \<Longrightarrow>
   wf_state \<pi> M_Exists (Exists \<alpha>)"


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

lemma wf_unioni_init: "wf_union \<pi> \<alpha> \<beta> f attrs X \<Longrightarrow>
  wf_unioni (wm \<pi> \<alpha>) (wm \<pi> \<beta>) (UNION attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)) \<alpha> \<beta> f attrs X"
  unfolding wf_unioni_def wf_union_def oooverdicts_def UNION_def perm_tuple_def
  by auto
      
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
     set out = (\<lambda>(v, i). output.Val i v) ` (if k = 1 then JOIN attrs {(v, i)} ooov\<beta> else JOIN attrs ooov\<alpha> {(v, i)})"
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
    using prems(1,2,3) unfolding JOIN_def
    apply (auto simp: join_with_buffer_rhs_def join_with_buffer_lhs_def get_buf_epoch_def add_to_buf_def Option.these_def split_beta
        dest!: not1_2_eq_2 not2_2_eq_1 join_tuple_Some[THEN iffD1, rotated -1])
         apply (metis (mono_tags, lifting) mem_Collect_eq option.simps(5) prod.case_eq_if prod.sel(1,2))
    subgoal for w u ws
      apply (rule image_eqI)
      apply (rule arg_cong[OF fst_conv[symmetric]])
      apply (rule CollectI)
      apply simp
      apply (intro conjI)
        apply (smt (verit, ccfv_threshold) distinct_fv_tra join_tuple_Some mem_Collect_eq prod.case option.sel option.simps(5) prems(1,3) set_fv_tra)
       apply (rule refl)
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
    subgoal for w u ws
      apply (rule image_eqI)
      apply (rule arg_cong2[OF snd_conv[symmetric] fst_conv[symmetric]])
      apply (rule CollectI)
      apply simp
      apply (intro conjI)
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

lemma set_inc: "v \<in> set([v])"
  by auto

lemma set_inc2: "v \<in> set (if v \<in> set xs then xs else List.insert v xs)"
  by auto

lemma set_inc3: "v \<in> set (case X i of None \<Rightarrow> [v]
              | Some xs \<Rightarrow> List.insert v xs)"
  by (smt (verit, del_insts) Set_Impl.is_empty_code(4) Set_Monad_def in_set_insert insert_Nil
      is_empty_set option.case_distrib option.simps(4,5) option.split_sel set_inc2)

lemma not_imp_not: "a \<notin> b \<longrightarrow> c \<notin> d \<equiv> c \<in> d \<longrightarrow> a \<in> b"
  by argo

lemma length_perm_tuple[simp]: "length (perm_tuple A B X) = length B"
  unfolding perm_tuple_def by simp

lemma union_op_step_Val:
  "wf_unioni wm_\<alpha> wm_\<beta> ooov \<alpha> \<beta> f attrs X \<Longrightarrow> if k = 1 then wm_\<alpha> \<le> i else wm_\<beta> \<le> i \<Longrightarrow>
   length v = length (fv_tra \<alpha>) \<Longrightarrow>
   v' = (if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v) \<Longrightarrow>
   step (union_op f attrs X) (input.Val k i v) = (out, M) \<Longrightarrow>
   \<exists>X'. M = union_op f attrs X' \<and>
     wf_unioni wm_\<alpha> wm_\<beta> (insert (v', i) ooov) \<alpha> \<beta> f attrs X' \<and>
     set out = (if (v', i) \<in> ooov then {} else {output.Val i v'})"
  unfolding union_op.simps input.case if_True simp_thms prod.inject
  apply (erule conjE)
  apply hypsubst_thin
  apply (rule exI conjI refl)+
  apply (unfold wf_unioni_def)
  apply (erule conjE)+
   apply (intro conjI)
          apply simp
         apply blast
    apply blast
   apply (clarsimp split: if_splits option.splits;
     intro impI conjI set_eqI iffI allI; (elim CollectE case_prodE conjE)?; hypsubst_thin)
  subgoal by fastforce
  subgoal by fastforce
  subgoal 
    by (auto simp: set_eq_iff)
  subgoal
    by simp
  subgoal
    by auto
  subgoal
    apply (auto simp: set_eq_iff min_le_iff_disj split: option.splits)
    subgoal by fastforce
    subgoal by fastforce
    done
  subgoal
    apply (auto simp: min_le_iff_disj split: option.splits)
    subgoal
      by (smt (verit, best) Collect_mono_iff not_None_eq prod.case)
    subgoal
      by (smt (verit, best) Collect_mono_iff not_None_eq prod.case)
    subgoal
      by (smt (verit, best) Collect_mono_iff not_None_eq prod.case)
    subgoal
      by (smt (verit, best) Collect_mono_iff not_None_eq prod.case)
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
       {(v,j) \<in> ooov\<beta>. k = 1 \<longrightarrow> j \<ge> i} \<alpha> \<beta> f' attrs bufs' \<and>
     out = (if min wm_\<alpha>' wm_\<beta>' > min wm_\<alpha> wm_\<beta> then [output.Adv (min wm_\<alpha>' wm_\<beta>')] else [])) \<and>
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

lemma valid_inputs_Val_above:
  "valid_inputs f attrs is \<Longrightarrow> input.Val k i v \<in> set is \<Longrightarrow> i \<ge> f k"
  by (induct f attrs "is" rule: valid_inputs.induct) (auto split: if_splits)

lemma Max_insert_insert: "finite A \<Longrightarrow> Max (insert m (insert n A)) = Max (insert (max m n) A)"
  by (metis Max_insert Max_insert2 empty_iff empty_not_insert finite.insertI  max.assoc)

lemma JOIN_empty[simp]: "JOIN attrs A {} = {}" "JOIN attrs {} B = {}"
  by (auto simp: JOIN_def)

lemma JOIN_insert[simp]:
  "NO_MATCH {} A \<Longrightarrow> JOIN attrs (insert x A) B = JOIN attrs {x} B \<union> JOIN attrs A B"
  "NO_MATCH {} B \<Longrightarrow> JOIN attrs A (insert x B) = JOIN attrs A {x} \<union> JOIN attrs A B"
  by (auto simp: JOIN_def)

lemma JOIN_union[simp]:
  "JOIN attrs (A \<union> B) C = JOIN attrs A C \<union> JOIN attrs B C"
  "JOIN attrs A (B \<union> C) = JOIN attrs A B \<union> JOIN attrs A C"
  by (auto simp: JOIN_def)   

definition valid_Adv :: "nat set \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "valid_Adv A m m' = ({m'} - {m} \<subseteq> A \<and> A \<subseteq> {m <.. m'})"

lemma insert_Collect_compr: "{i. i = x \<or> P i} = insert x (Collect P)"
  by auto

lemma valid_Adv_same[simp]: "valid_Adv A m m \<longleftrightarrow> A = {}"
  by (auto simp: valid_Adv_def)

lemma valid_Adv_singleton[simp]: "valid_Adv {m''} m m' \<longleftrightarrow> (m < m' \<and> m'' = m')"
  unfolding valid_Adv_def
  by safe simp_all

lemma valid_Adv_mono:
  "valid_Adv A m m' \<Longrightarrow>
    m = min i j \<Longrightarrow>
    m' = min (Max (insert i B)) (Max (insert j C)) \<Longrightarrow>
    finite A \<Longrightarrow> finite B \<Longrightarrow> finite C \<Longrightarrow>
    min wm_\<alpha> wm_\<beta> < min i j \<Longrightarrow>
    wm_\<alpha> \<le> i \<Longrightarrow> wm_\<beta> \<le> j \<Longrightarrow>
    A' = insert m A \<Longrightarrow>
    n = min wm_\<alpha> wm_\<beta> \<Longrightarrow>
    n' = (min (Max (insert wm_\<alpha> (insert i B))) (Max (insert wm_\<beta> (insert j C)))) \<Longrightarrow>
    valid_Adv A' n n'"
  apply hypsubst_thin
  apply (clarsimp simp: valid_Adv_def)
  apply safe
  subgoal
    by (smt (verit, ccfv_threshold) DiffI Max.semilattice_set_axioms Max_def
        Max_insert_insert finite.insertI in_mono insert_not_empty
        max.absorb_iff2 semilattice_set.insert singleton_iff)
  subgoal by fastforce
  subgoal by fastforce
  subgoal by fastforce
  done

lemma Max_insert_Adv_eq:
  assumes "valid_Adv A m m'" "m \<le> m'"
  shows "Max (insert m A) = m'"
  using assms unfolding valid_Adv_def
  apply (intro Max_eqI)
    apply (metis finite_greaterThanAtMost finite_insert rev_finite_subset)
  apply fastforce+
  done

lemma join_op_steps:
  "wf_joini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f attrs bufs \<Longrightarrow> valid_inputs f attrs is \<Longrightarrow>
   steps (join_op f attrs bufs) is = (out, M) \<Longrightarrow>
   valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) out \<and>
   (\<exists>f' bufs'. M = join_op f' attrs bufs' \<and>
     wf_joini
     (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is}))
     (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})) 
     (ooov\<alpha> \<union> {(v, i). input.Val 1 i v \<in> set is})
     (ooov\<beta> \<union> {(v, i). input.Val 2 i v \<in> set is}) \<alpha> \<beta> f' attrs bufs') \<and>
   {(v, i). output.Val i v \<in> set out} = JOIN attrs {(v,i). input.Val 1 i v \<in> set is} ooov\<beta> \<union>
      JOIN attrs ooov\<alpha> {(v,i). input.Val 2 i v \<in> set is} \<union>
      JOIN attrs {(v,i). input.Val 1 i v \<in> set is} {(v,i). input.Val 2 i v \<in> set is} \<and>
   valid_Adv {i. output.Adv i \<in> set out} (min wm_\<alpha> wm_\<beta>)
     (min (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})) )"
proof (induct f attrs "is" arbitrary: bufs out M wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> rule: valid_inputs.induct)
  case (2 f attrs k i v "is")
  then have wm_alt: "wm_\<alpha> = f 1" "wm_\<beta> = f 2"
    by (metis wf_joini_def)+
  then obtain out' M' where out'_M': "step (join_op f attrs bufs) (input.Val k i v) = (out', M')"
    by fastforce
  then obtain bufs' where step1: "M' = join_op f attrs bufs'"
     "wf_joini wm_\<alpha> wm_\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> f attrs bufs'"
     "set out' = (\<lambda>(v,i). output.Val i v) ` (if k = 1 then JOIN attrs {(v, i)} ooov\<beta> else JOIN attrs ooov\<alpha> {(v, i)})"
    using 2(3) join_op_step_Val[where k=k and i=i and v=v and out=out' and M=M', OF 2(2)]
    by (auto simp: wm_alt dest!: not1_2_eq_2 split: if_splits)
  then have len_out': "Val i u \<in> set out' \<Longrightarrow> length u = length (sane_union (attrs 1) (attrs 2))" for i u unfolding JOIN_def
    by (auto split: if_splits)
  from 2(3) 2(1)[OF step1(2) _ prod.collapse[symmetric]] obtain f'' bufs'' where steps:
    "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) (fst (steps (join_op f attrs bufs') is))"
    "snd (steps (join_op f attrs bufs') is) = join_op f'' attrs bufs''"
    "wf_joini (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is}))
       ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(v, i). input.Val 1 i v \<in> set is})
       ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(v, i). input.Val 2 i v \<in> set is})
       \<alpha> \<beta> f'' attrs bufs''"
    "{(v, i). output.Val i v \<in> set (fst (steps (join_op f attrs bufs') is))} =
        JOIN attrs {(v, i). input.Val 1 i v \<in> set is} (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union>
        JOIN attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) {(v, i). input.Val 2 i v \<in> set is} \<union>
        JOIN attrs {(v,i). input.Val 1 i v \<in> set is} {(v,i). input.Val 2 i v \<in> set is}"
    "valid_Adv
     {i. output.Adv i \<in> set (fst (steps (join_op f attrs bufs') is))}
     (min wm_\<alpha> wm_\<beta>)
     (min (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is}))
       (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})))"
    by auto
  have *: "ooov \<union> {(v, i). input.Val k i v \<in> set is} =
    ooov \<union> {a. input.Val k (snd a) (fst a) \<in> set is}" for ooov k 
    by auto
  have **: "{(v',i'). input.Val k' i' v' \<in> set (input.Val k i v # is)} = 
    (if k = k' then insert (v, i) {a. input.Val k' (snd a) (fst a) \<in> set is} else {a. input.Val k' (snd a) (fst a) \<in> set is})" for k' :: 2
    by auto
  from 2(3,4) out'_M' step1(1,3) steps show ?case
    unfolding **
    apply (cases "k = 1")
     apply (auto 0 0 simp: * steps_Cons wm_alt set_eq_iff image_iff split_beta len_out' dest!: not1_2_eq_2 intro!: valid_outputs_Vals exI[where x=f''] exI[where x=bufs'']
        simp del: fv_tra_simps)
                        apply (simp_all add: JOIN_def)
               apply (metis (lifting) output.inject(1))
              apply (metis (lifting))
             apply (metis (lifting))
            apply (metis (lifting))
           apply (metis (lifting) output.inject(1))
          apply (metis (lifting))
         apply (metis (lifting) output.inject(1))
        apply (metis (lifting))
       apply (metis (lifting))
      apply (metis (lifting))
     apply (metis (lifting))
    apply (metis (lifting) output.inject(1))
    done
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
    "wf_joini ?wm_\<alpha> ?wm_\<beta> {(v,j) \<in> ooov\<alpha>. k = 2 \<longrightarrow> i \<le> j} {(v,j) \<in> ooov\<beta>. k = 1 \<longrightarrow> i \<le> j} \<alpha> \<beta> f' attrs bufs'"
    "out' = (if ?m > min wm_\<alpha> wm_\<beta> then [output.Adv ?m] else [])"
    and f'_f: "f' = f(k := i)"
    and bufs'_buf: "bufs' = clean_up_buffer2 bufs (\<lambda>k'. if k = k' then 0 else i)"
    using 3(3) join_op_step_Adv[OF 3(2) _ out'_M']
    by (auto simp: wm_alt clean_up_buffer2_def Let_def dest!: not1_2_eq_2 split: if_splits)
  have set_out: "set out = (if ?m > min wm_\<alpha> wm_\<beta> then {output.Adv ?m} else {}) \<union> set (fst (steps (join_op f' attrs bufs') is))"
    using 3(4) out'_M' step1(3)
    unfolding steps_Cons
    by (auto simp add: Let_def split_beta f'_f bufs'_buf)
  from 3(3) 3(1)[OF step1(2)[unfolded f'_f] _ prod.collapse[symmetric]] obtain f'' bufs'' where steps:
     "valid_outputs ?m (length (sane_union (attrs 1) (attrs 2))) (fst (steps (join_op f' attrs bufs') is))"
     "snd (steps (join_op f' attrs bufs') is) = join_op f'' attrs bufs''"
     "wf_joini
            (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)}))
            (Max (insert (if k = 2 then i else wm_\<beta>) {ia.  input.Adv 2 ia \<in> set (input.Adv k i # is)}))
            ({(v,j) \<in> ooov\<alpha>. k = 2 \<longrightarrow> i \<le> j} \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)})
            ({(v,j) \<in> ooov\<beta>. k = 1 \<longrightarrow> i \<le> j} \<union> {(v, ia).  input.Val 2 ia v  \<in> set (input.Adv k i # is)})
            \<alpha> \<beta> f'' attrs bufs''"
    "{(v, i). output.Val i v \<in> set (fst (steps (join_op f' attrs bufs') is))} =
        JOIN attrs {(v, i). input.Val 1 i v \<in> set is} {(v,j) \<in> ooov\<beta>. k = 1 \<longrightarrow> i \<le> j} \<union>
        JOIN attrs {(v,j) \<in> ooov\<alpha>. k = 2 \<longrightarrow> i \<le> j} {(v, i). input.Val 2 i v \<in> set is} \<union>
        JOIN attrs {(v, i). input.Val 1 i v \<in> set is} {(v, i). input.Val 2 i v \<in> set is}"
    "valid_Adv {ia. output.Adv ia \<in> set (fst (steps (join_op f' attrs bufs') is))}
     (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))
     (min (Max (insert (if k = 1 then i else wm_\<alpha>) {i. input.Adv 1 i \<in> set is}))
       (Max (insert (if k = 2 then i else wm_\<beta>) {i. input.Adv 2 i \<in> set is})))"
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
    apply (intro conjI)
    subgoal
      by auto
    subgoal premises prems
      using prems(1-4,6-)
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
    subgoal premises prems
      using prems(4) unfolding set_out
      apply (elim box_equals)
       apply simp
      apply (rule arg_cong2[where f="(\<union>)"])+
      subgoal
        using 3(3) valid_inputs_Val_above[of "f(k := i)" attrs "is" k]
        by (cases "k = 1") (auto simp: JOIN_def)
      subgoal
        using 3(3) valid_inputs_Val_above[of "f(k := i)" attrs "is" k]
        by (cases "k = 1") (auto simp: JOIN_def)
      subgoal
        by auto
      done
    subgoal premises prems
      using prems(5) unfolding set_out f'_f
      apply (split if_splits)
      apply (intro conjI impI)
      apply (elim valid_Adv_mono)
                apply (rule refl)
               apply (rule refl)
              apply (simp add: finite_vimageI inj_on_def)
              apply (simp add: finite_vimageI inj_on_def)
             apply (simp add: finite_vimageI inj_on_def)
            apply assumption
           apply fastforce
          apply fastforce
         apply fast
        apply (rule refl)
       apply (cases "k = 1"; auto simp: insert_Collect_compr)
      using prems(9)
      apply (cases "k = 1"; auto simp: insert_Collect_compr min_less_iff_disj wm_alt not_less split: if_splits)
       apply (subst Max_insert_insert)
        apply (simp add: finite_vimageI inj_on_def)
       apply simp
      apply (subst Max_insert_insert)
       apply (simp add: finite_vimageI inj_on_def)
      apply simp
      done
    done
qed auto

lemma UNION_insert_left[simp]: "UNION attrs (insert x A) B = insert x (UNION attrs A B)"
  by (auto simp: UNION_def)
lemma UNION_insert_right[simp]: "UNION attrs A (insert x B) = insert (map_prod (perm_tuple (attrs 2) (attrs 1)) id x) (UNION attrs A B)"
  by (auto simp: UNION_def)

lemma union_op_step_Adv:
  "wf_unioni wm_\<alpha> wm_\<beta> ooov \<alpha> \<beta> f attrs X \<Longrightarrow> if k = 1 then wm_\<alpha> < i else wm_\<beta> < i \<Longrightarrow>
   step (union_op f attrs X) (input.Adv k i) = (out, M) \<Longrightarrow>
   \<exists>f' X'.      
     M = union_op f' attrs X' \<and>
     (let wm_\<alpha>' = (if k = 1 then i else wm_\<alpha>); wm_\<beta>' = (if k = 2 then i else wm_\<beta>) in
     wf_unioni wm_\<alpha>' wm_\<beta>' {(v,j) \<in> ooov. j \<ge> min (f' 1) (f' 2)} \<alpha> \<beta> f' attrs X' \<and>
     out = (if min wm_\<alpha>' wm_\<beta>' > min wm_\<alpha> wm_\<beta> then [output.Adv (min wm_\<alpha>' wm_\<beta>')] else [])) \<and>
     f' = f(k:=i)  \<and> X' = clean_up_buffer X (min (f' 1) (f' 2))"
  unfolding union_op.simps input.case simp_thms prod.inject Let_def
  apply (erule conjE)
  apply hypsubst_thin
  apply (rule exI conjI refl)+
   apply (unfold wf_unioni_def)
   apply (erule conjE)+
   apply (intro conjI)
             apply (auto split: option.splits dest!: not1_2_eq_2 not2_2_eq_1)
     apply (smt (verit) order.trans mem_Collect_eq min_le_iff_disj prod.case order_less_imp_le)
    apply (smt (verit) order.trans mem_Collect_eq min_le_iff_disj prod.case order_less_imp_le)
   apply (smt (verit) order.trans mem_Collect_eq min_le_iff_disj prod.case order_less_imp_le)
  apply (smt (verit) order.trans mem_Collect_eq min_le_iff_disj prod.case order_less_imp_le)
  done

lemma Max_insert:
  assumes "finite B"
  shows "Max (insert A B) = A \<or> Max (insert A B) \<in> B"
proof -
  have "Max (insert A B) \<in> insert A B"
    by (metis assms insertCI finite.insertI Max_in Collect_empty_eq Collect_mem_eq)
  then show ?thesis
    by blast
qed

lemma min_Max: 
  assumes "finite B" "finite D"
"min (Max (insert A B)) (Max (insert C D)) \<le> k"
  shows "min A C \<le> k"
proof -
  from Max_insert[where ?A="A" and ?B="B", OF assms(1)] 
    Max_insert[where ?A="C" and ?B="D", OF assms(2)]
    assms(3)
  show ?thesis
    by (metis Max.boundedE assms(1,2) empty_not_insert finite.insertI insertCI
        min_le_iff_disj)
qed

lemma finite_adv: 
  "finite {ia. input.Adv k ia \<in> set is}"
proof -
  obtain I where I_def: "I = {ia. input.Adv k ia \<in> set is}"
    by simp
  have image_I_subset: "input.Adv k ` I \<subseteq> set is"
    using I_def by blast
  from rev_finite_subset[where ?B="set is" and ?A = "input.Adv k ` I", OF finite_set this] 
  have finite_adv_I: "finite (input.Adv 1 ` I)"
  by (metis \<open>finite (input.Adv k ` I)\<close> input.inject(2) finite_imageI inj_onI finite_imageD)
  from input.inject(2) have inj_adv: "inj_on (input.Adv 1) I"
    by (metis input.inject(2) inj_onI)
  from finite_imageD[where ?f="input.Adv 1" and ?A="I", OF finite_adv_I inj_adv] show ?thesis
    using I_def by fastforce
qed

lemma min_lt_a[simp]: "min (a::int) b < a \<Longrightarrow> b < a" by linarith
lemma min_lt_b[simp]: "min (a::int) b < b \<Longrightarrow> a < b" by linarith

lemma UNION_empty[simp]: "UNION attrs A {} = A" "UNION attrs {} B = map_prod (perm_tuple (attrs 2) (attrs 1)) id ` B"
  by (auto simp: UNION_def)
lemma UNION_union[simp]:
  "UNION attrs (A \<union> B) C = UNION attrs A C \<union> UNION attrs B C"
  "UNION attrs A (B \<union> C) = UNION attrs A B \<union> UNION attrs A C"
  by (auto simp: UNION_def)

lemma union_op_steps:
  "wf_unioni wm_\<alpha> wm_\<beta> ooov \<alpha> \<beta> f attrs X \<Longrightarrow> valid_inputs f attrs is \<Longrightarrow>
   steps (union_op f attrs X) is = (out, M) \<Longrightarrow>
   valid_outputs (min wm_\<alpha> wm_\<beta>) (length (attrs 1)) out \<and>
   (\<exists>f' X'. M = union_op f' attrs X' \<and>
     wf_unioni
     (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is}))
     (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})) 
     (ooov \<union> (UNION attrs {(v, i). input.Val 1 i v \<in> set is} {(v, i). input.Val 2 i v \<in> set is})) \<alpha> \<beta> f' attrs X') \<and>
   {(v, i). output.Val i v \<in> set out} = UNION attrs {(v,i). input.Val 1 i v \<in> set is} {(v,i). input.Val 2 i v \<in> set is} - ooov \<and>
   valid_Adv {i. output.Adv i \<in> set out} (min wm_\<alpha> wm_\<beta>)
     (min (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})) )"
proof (induct f attrs "is" arbitrary: X out M wm_\<alpha> wm_\<beta> ooov rule: valid_inputs.induct)
  case (1 f attrs)
  then show ?case 
    unfolding UNION_def by auto
next
  case (2 f attrs k i v "is" X out M wm_\<alpha> wm_\<beta> ooov)
  let ?v = "if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v"
  from 2 have wm_alt: "wm_\<alpha> = f 1" "wm_\<beta> = f 2"
    by (metis wf_unioni_def)+
  moreover have wm_lt: "if k = 1 then wm_\<alpha> \<le> i else wm_\<beta> \<le> i"
    using "2.prems"(2) exhaust_2' wm_alt(1,2) by auto
  moreover have lengths:"length v = length (fv_tra \<alpha>)"
    by (smt (verit) "2.prems"(1,2) exhaust_2' valid_inputs.simps(2) wf_unioni_def)
  then obtain out' M' where out'_M': "step (union_op f attrs X) (input.Val k i v) = (out', M')"
    by fastforce
  then obtain X' where step1: "M' = union_op f attrs X'"
     "wf_unioni wm_\<alpha> wm_\<beta> (insert (?v, i) ooov) \<alpha> \<beta> f attrs X'"
     "set out' = (if (?v, i) \<in> ooov then {} else {output.Val i ?v})"
    using wm_lt lengths 2(3) union_op_step_Val[where k=k and i=i and v=v and out=out' and M=M', OF 2(2)]
    by (auto simp: wm_alt dest!: not1_2_eq_2 split: if_splits)
  from 2(3) 2(1)[OF step1(2) _ prod.collapse[symmetric]] obtain f'' X'' where steps:
    "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (attrs 1)) (fst (steps (union_op f attrs X') is))"
    "snd (steps (union_op f attrs X') is) = union_op f'' attrs X''"
    "wf_unioni (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is}))
       ((insert (?v, i) ooov) \<union>
        UNION attrs {(v, i). input.Val 1 i v \<in> set is} {(v, i). input.Val 2 i v \<in> set is})
       \<alpha> \<beta> f'' attrs X''"
    "{(v, i). output.Val i v \<in> set (fst (steps (union_op f attrs X') is))} =
      UNION attrs {(v, i). input.Val 1 i v \<in> set is} {(v, i). input.Val 2 i v \<in> set is} -
      insert (?v, i) ooov"
    "valid_Adv
     {i. output.Adv i \<in> set (fst (steps (union_op f attrs X') is))}
     (min wm_\<alpha> wm_\<beta>)
     (min (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is}))
       (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})))"
    by auto
  have *: "ooov \<union> {(v, i). input.Val k i v \<in> set is} =
    ooov \<union> {(v, i). input.Val k i v \<in> set is}" for ooov k
    by auto
  have **: "{(v',i'). input.Val k' i' v' \<in> set (input.Val k i v # is)} = 
    (if k = k' then insert (v, i) {(v, i). input.Val k' i v \<in> set is} else {(v, i). input.Val k' i v \<in> set is})" for k' :: 2
    by auto
  from 2(3,4) out'_M' step1(1,3) steps show ?case
    unfolding **
    by (cases "k = 1")
      (auto simp: * steps_Cons wm_alt set_eq_iff image_iff split_beta
          if_distrib[where f = "\<lambda>X. output.Val _ _ \<in> X"] verit_ite_simplify(11)
        dest!: not1_2_eq_2 intro!: valid_outputs_Vals exI[where x=f''] exI[where x=X'']
        simp del: fv_tra_simps cong: if_cong)
next
  case (3 f attrs k i "is" X out M wm_\<alpha> wm_\<beta> ooov)
  let ?wm_\<alpha> = "if k = 1 then i else wm_\<alpha>"
  let ?wm_\<beta> = "if k = 2 then i else wm_\<beta>"
  let ?m = "min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)"
  from 3 have wm_alt: "wm_\<alpha> = f 1" "wm_\<beta> = f 2"
    by (metis wf_unioni_def)+
  then obtain out' M' where out'_M': 
    "step (union_op f attrs X) (input.Adv k i) = (out', M')"
    by simp
  then obtain f' X' where step1:
    "M' = union_op f' attrs X'"
    "wf_unioni ?wm_\<alpha> ?wm_\<beta> {(v,j) \<in> ooov. min (f' 1) (f' 2) \<le> j} \<alpha> \<beta> f' attrs X'"
    "out' = (if ?m > min wm_\<alpha> wm_\<beta> then [output.Adv ?m] else [])"
    and f'_f: "f' = f(k := i)"
    and X'_buf: "X' = clean_up_buffer X (min (f' 1) (f' 2))"
    using 3(3) union_op_step_Adv[OF 3(2) _ out'_M']
    by (auto simp: wm_alt clean_up_buffer2_def Let_def dest!: not1_2_eq_2 split: if_splits)
  have set_out: "set out = (if ?m > min wm_\<alpha> wm_\<beta> then {output.Adv ?m} else {}) \<union> set (fst (steps (union_op f' attrs X') is))"
    using 3(4) out'_M' step1(3)
    unfolding steps_Cons
    by (auto simp add: Let_def split_beta f'_f X'_buf)
  from 3(3) 3(1)[OF step1(2)[unfolded f'_f] _ prod.collapse[symmetric]] obtain f'' X'' where steps:
     "valid_outputs ?m (length (attrs 1)) (fst (steps (union_op f' attrs X') is))"
     "snd (steps (union_op f' attrs X') is) = union_op f'' attrs X''"
     "wf_unioni
            (Max (insert ?wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)}))
            (Max (insert ?wm_\<beta> {ia.  input.Adv 2 ia \<in> set (input.Adv k i # is)}))
            ({(v,j) \<in> ooov. min (f' 1) (f' 2) \<le> j} \<union> UNION attrs {(v, i). input.Val 1 i v \<in> set is} {(v, i). input.Val 2 i v \<in> set is})
            \<alpha> \<beta> f'' attrs X''"
    "{(v, i). output.Val i v \<in> set (fst (steps (union_op f' attrs X') is))} =
        UNION attrs {(v, i). input.Val 1 i v \<in> set is} {(v, i). input.Val 2 i v \<in> set is} -
      {(v, j). (v, j) \<in> ooov \<and> min (f' 1) (f' 2) \<le> j}"
    "valid_Adv {ia. output.Adv ia \<in> set (fst (steps (union_op f' attrs X') is))}
     (min ?wm_\<alpha> ?wm_\<beta>)
     (min (Max (insert ?wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (Max (insert ?wm_\<beta> {i. input.Adv 2 i \<in> set is})))"
    by (auto simp del: fun_upd_apply simp add: f'_f Collect_disj_eq split: if_splits)

    moreover have "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (attrs 1)) out"
    using
      steps(1) step1(3) 3(3)
      3(4)[symmetric, THEN arg_cong[where f=fst]]
      out'_M'[symmetric, THEN arg_cong[where f=fst]]
    by (auto simp: steps_Cons split_beta f'_f X'_buf wm_alt split: if_splits)
  ultimately show ?case
    using step1(1,3) 3(3)
      3(4)[symmetric, THEN arg_cong[where f=fst]]
      3(4)[symmetric, THEN arg_cong[where f=snd]]
      out'_M'[symmetric, THEN arg_cong[where f=fst]]
      out'_M'[symmetric, THEN arg_cong[where f=snd]]
    using [[simproc add: finite_Collect]]
    apply (intro conjI)
    subgoal
      by auto
    subgoal premises prems
      using prems(1-4,6-)
      apply (auto simp add: steps_Cons Let_def Collect_disj_eq wm_alt
          split: if_splits prod.splits
          intro!: exI[where x = f''] exI[where x = X''])
          apply (erule wf_unioni_clean; auto?)
               apply (subst Max_insert_insert; auto simp: finite_vimageI inj_on_def)
               apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_unioni_def)
      subgoal
        apply (auto simp: UNION_def dest: valid_inputs_Val_length)
         apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_unioni_def)
        apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_unioni_def)
        done
      subgoal
        by (auto simp: f'_f finite_adv Max_ge_iff elim!: order_trans[rotated])
         apply (erule wf_unioni_clean; auto?)
              apply (subst Max_insert_insert; auto simp: finite_vimageI inj_on_def)
           apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_unioni_def)
      subgoal
        apply (auto simp: UNION_def dest: valid_inputs_Val_length)
         apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_unioni_def)
        apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_unioni_def)
        done
      subgoal
        by (auto simp: f'_f finite_adv Max_ge_iff elim!: order_trans[rotated])
         apply (erule wf_unioni_clean; auto?)
              apply (subst Max_insert_insert; auto simp: finite_vimageI inj_on_def)
           apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_unioni_def)
      subgoal
        apply (auto simp: UNION_def dest: valid_inputs_Val_length)
         apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_unioni_def)
        apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_unioni_def)
        done
      subgoal
        by (auto simp: f'_f finite_adv Max_ge_iff elim!: order_trans[rotated])
        apply (erule wf_unioni_clean; auto?)
              apply (subst Max_insert_insert; auto simp: finite_vimageI inj_on_def)
           apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_unioni_def)
      subgoal
        apply (auto simp: UNION_def dest: valid_inputs_Val_length)
         apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_unioni_def)
        apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_unioni_def)
        done
      subgoal
        by (auto simp: f'_f finite_adv Max_ge_iff elim!: order_trans[rotated])
         apply (erule wf_unioni_clean; auto?)
           apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_unioni_def)
      subgoal
        apply (auto simp: UNION_def dest: valid_inputs_Val_length)
         apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_unioni_def)
        apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_unioni_def)
        done
      subgoal
        by (auto simp: f'_f finite_adv Max_ge_iff elim!: order_trans[rotated])
      done
    subgoal premises prems
      using prems(4) unfolding set_out
      apply (elim box_equals)
       apply simp
      subgoal
        using 3(3) valid_inputs_Val_above[of f' attrs "is"]
        by (fastforce simp: UNION_def f'_f)
      done
    subgoal premises prems
      using prems(5) unfolding set_out f'_f
      apply (split if_splits)
      apply (intro conjI impI)
      apply (elim valid_Adv_mono)
                apply (rule refl)
               apply (rule refl)
              apply (simp add: finite_vimageI inj_on_def)
              apply (simp add: finite_vimageI inj_on_def)
             apply (simp add: finite_vimageI inj_on_def)
            apply assumption
           apply fastforce
          apply fastforce
         apply fast
        apply (rule refl)
       apply (cases "k = 1"; auto simp: insert_Collect_compr)
      using prems(9)
      apply (cases "k = 1"; auto simp: insert_Collect_compr min_less_iff_disj wm_alt not_less split: if_splits)
       apply (subst Max_insert_insert)
        apply (simp add: finite_vimageI inj_on_def)
       apply simp
      apply (subst Max_insert_insert)
       apply (simp add: finite_vimageI inj_on_def)
      apply simp
      done
    done
next 
  case (4 f attrs i t e)
  then show ?case 
    by auto
qed


lemma valid_outputs_append:
  "valid_outputs j n xs \<Longrightarrow> valid_outputs j n ys \<Longrightarrow>
   (\<forall>x \<in> set xs. \<exists>v e. x = output.Val e v) \<Longrightarrow> valid_outputs j n (xs @ ys)"
  by (induct j n xs rule: valid_outputs.induct) auto

lemma antijoin_op_step_Val:
  assumes wfi: "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs"
  assumes wm_ge: "if k = 1 then wm_\<alpha> \<le> i else wm_\<beta> \<le> i"
  assumes len_v: "length v = length (attrs k)"
  assumes step: "step (antijoin_op f proj bufs) (input.Val k i v) = (out, M)"
  shows "\<exists>bufs'. M = antijoin_op f proj bufs' \<and>
     wf_antijoini wm_\<alpha> wm_\<beta>
       (if k = 1 then
          if i \<ge> wm_\<beta> \<and> (v, i) \<in> ANTIJOIN proj {(v, i)} ooov\<beta>
          then insert (v, i) ooov\<alpha>
          else ooov\<alpha>
        else ANTIJOIN proj ooov\<alpha> {(v, i)})
       (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> f proj attrs bufs' \<and>
     set out = (\<lambda>(v, i). output.Val i v) ` (if k = 1 \<and> i < wm_\<beta> then ANTIJOIN proj {(v, i)} ooov\<beta> else {})"
proof -
  have wf: "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>"
    "proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)"
    "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>"
    "(\<forall>(v,_) \<in> ooov\<alpha>. length v = length (attrs 1))"
    "(\<forall>(v,_) \<in> ooov\<beta>. length v = length (attrs 2))"
    "{(v, tp). v \<in> case_option {} set (bufs 1 tp)} = {(v, tp) \<in> ooov\<alpha>. tp \<ge> wm_\<beta> \<and> (proj v, tp) \<notin>  {(v, tp) \<in> ooov\<beta>. tp \<ge> min wm_\<alpha> wm_\<beta>}}"
    "{(v, tp). v \<in> case_option {} set (bufs 2 tp)} = {(v, tp) \<in> ooov\<beta>. tp \<ge> min wm_\<alpha> wm_\<beta>}"
    using wfi unfolding wf_antijoini_def by auto
  have wf_FV: "FV_tra \<beta> \<subseteq> FV_tra \<alpha>"
    using wfi unfolding wf_antijoini_def by auto
  have buf2_iff: "\<And>w. w \<in> set (get_buf_epoch 2 i bufs) \<longleftrightarrow> (w, i) \<in> ooov\<beta> \<and> i \<ge> min wm_\<alpha> wm_\<beta>"
    using wf(9) unfolding get_buf_epoch_def
    apply (auto split: option.splits)
    by (smt (verit) case_prod_conv mem_Collect_eq)
  have buf1_iff: "\<And>w. w \<in> set (get_buf_epoch 1 i bufs) \<longleftrightarrow> (w, i) \<in> ooov\<alpha> \<and> i \<ge> wm_\<beta> \<and> (proj w, i) \<notin> ooov\<beta>"
    using wf(8) unfolding get_buf_epoch_def
    apply (auto split: option.splits)
    by (smt (verit, best) mem_Collect_eq old.prod.case)
  have step_unfolded: "(if k = 1 \<and> i < f 2
       then if proj v \<in> set (get_buf_epoch 2 i bufs)
         then ([], antijoin_op f proj bufs)
         else ([output.Val i v], antijoin_op f proj bufs)
       else ([], antijoin_op f proj
         (if k = 1 then if proj v \<in> set (get_buf_epoch 2 i bufs) then bufs else add_to_buf k i v bufs
         else (add_to_buf k i v bufs)(1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs. proj v' \<noteq> v]))))) = (out, M)"
    using step by simp
  show ?thesis
  proof (cases "k = 1")
    case k1: True
    show ?thesis
    proof (cases "i < f 2")
      case ile: True
      show ?thesis
      proof (cases "proj v \<in> set (get_buf_epoch 2 i bufs)")
        case proj_in: True
        from step_unfolded k1 ile proj_in wf(2)
        have outs: "out = []" "M = antijoin_op f proj bufs" by auto
        have antijoin_false: "(v, i) \<notin> ANTIJOIN proj {(v, i)} ooov\<beta>"
          using proj_in buf2_iff ile wf(2) wm_ge k1
          unfolding ANTIJOIN_def 
          by (auto simp: not_le)
        show ?thesis
          apply (rule exI[of _ bufs])
          apply (intro conjI)
            apply (simp add: outs)
           apply (unfold wf_antijoini_def; intro conjI)
                    apply (simp add: wf)+
               apply (simp only: set_fv_tra[symmetric]; rule wf_FV)
          subgoal
            using antijoin_false k1 local.wf(3,4,6) by auto
           apply (simp add: wf(9))
          using outs k1 ile wf(2) antijoin_false
          using local.wf(7) apply blast
          using antijoin_false k1 local.wf(8) apply auto[1]
          apply (simp add: wf(9))
          using antijoin_false k1 local.wf(8) apply presburger
          by (smt (verit, best) ANTIJOIN_def Collect_empty_eq antijoin_false fst_conv
              image_is_empty list.set(1) local.wf(1,3) mem_Collect_eq outs(1) singletonD snd_conv
              split_beta)
       next
         case proj_out: False
         from step_unfolded k1 ile proj_out wf(2)
         have outs: "out = [output.Val i v]" "M = antijoin_op f proj bufs" by auto
         have antijoin_true: "(v, i) \<in> ANTIJOIN proj {(v, i)} ooov\<beta>"
           using proj_out buf2_iff ile wf(2) wm_ge k1
           unfolding ANTIJOIN_def
           by (auto simp: not_le)
         show ?thesis
           apply (rule exI[of _ bufs])
           apply (intro conjI)
             apply (simp add: outs)
            apply (unfold wf_antijoini_def; intro conjI)
                     apply (simp add: wf)+
           apply (metis set_fv_tra wfi wf_antijoini_def)
           using ile k1 local.wf(2,4,6) apply force
              apply (metis k1 local.wf(7))
           using ile k1 local.wf(2,8) apply auto[1]
           using k1 local.wf(9) apply presburger
           using ile k1 local.wf(2,8) apply auto[1]
           using antijoin_true outs(1) apply auto[1]
           by (smt (verit, ccfv_SIG) ANTIJOIN_def Collect_cong antijoin_true case_prodE empty_set
               fst_conv ile image_insert image_is_empty k1 list.simps(15) local.wf(2)
               mem_Collect_eq outs(1) singleton_conv2 snd_conv split_beta)
      qed
    next
      case igt: False
      show ?thesis
      proof (cases "proj v \<in> set (get_buf_epoch 2 i bufs)")
        case proj_in: True
        from step_unfolded k1 igt proj_in wf(2)
        have outs: "out = []" "M = antijoin_op f proj bufs" by auto
        have antijoin_false: "\<not> (i \<ge> wm_\<beta> \<and> (v, i) \<in> ANTIJOIN proj {(v, i)} ooov\<beta>)"
          using proj_in buf2_iff igt wf(1,2) wm_ge k1
          unfolding ANTIJOIN_def 
          by (auto simp: not_less)
        show ?thesis
          apply (rule exI[of _ bufs])
          apply (intro conjI)
            apply (simp add: outs)
           apply (unfold wf_antijoini_def; intro conjI)
                    apply (simp add: wf)+
          apply (simp only: set_fv_tra[symmetric]; rule wf_FV)
          using antijoin_false k1 local.wf(3,4,6) apply force
             apply (metis k1 local.wf(7))
            apply (simp add: antijoin_false k1 local.wf(8))
          using k1 local.wf(9) igt local.wf(2) outs(1) by auto
      next
        case proj_out: False
        from step_unfolded k1 igt proj_out wf(2)
        have outs: "out = []" "M = antijoin_op f proj (add_to_buf 1 i v bufs)" by (auto simp: k1)
        have antijoin_true: "i \<ge> wm_\<beta> \<and> (v, i) \<in> ANTIJOIN proj {(v, i)} ooov\<beta>"
          using proj_out buf2_iff igt wf(1,2) wm_ge k1
          unfolding ANTIJOIN_def 
          by (auto simp: not_less)
        show ?thesis
          apply (rule exI[of _ "add_to_buf 1 i v bufs"])
          apply (intro conjI)
            apply (simp add: outs)
           apply (unfold wf_antijoini_def; intro conjI)
                   apply (simp add: wf)+
          subgoal
             by (metis set_fv_tra wf_antijoini_def wfi)
           apply (simp add: k1 len_v local.wf(6)) 
           subgoal using wf(7) by (metis local.wf(7) k1)
          subgoal
            using wf(8) igt wf(2) antijoin_true
            unfolding add_to_buf_alt get_buf_epoch_def ANTIJOIN_def
            apply (auto split: option.splits simp: not_less List.insert_def)
            apply auto[10]
            apply (metis (lifting) buf1_iff emptyE empty_set get_buf_epoch_def option.simps(4))
            apply (smt (verit, best) case_prod_conv mem_Collect_eq option.distinct(1))
            apply auto
            apply (metis k1)+
            done
          subgoal using wf(9) unfolding add_to_buf_alt
            apply (auto split: option.splits)
            by (metis k1)
          using outs k1 igt wf(2) antijoin_true
          by (auto simp: not_less)
      qed
    qed
  next
    case k2: False \<comment> \<open>k = 2\<close>
    have k_eq: "k = 2" using k2 not1_2_eq_2 by blast
    let ?bufs' = "(add_to_buf k i v bufs)(1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs. proj v' \<noteq> v]))"
    from step_unfolded k2 have outs: "out = []" "M = antijoin_op f proj ?bufs'" by (auto simp: k_eq)
    show ?thesis
      apply (rule exI[of _ ?bufs'])
      apply (intro conjI)
        apply (simp add: outs)
       apply (unfold wf_antijoini_def; intro conjI)
                apply (simp add: wf)+
      apply (simp only: set_fv_tra[symmetric]; rule wf_FV)
      using ANTIJOIN_def k2 local.wf(4,6) apply fastforce
      subgoal
        using wf(5,7) len_v k_eq
        by (auto simp: add_to_buf_alt split: option.splits)
      subgoal
        using wf(8) buf1_iff k_eq
        unfolding ANTIJOIN_def add_to_buf_alt get_buf_epoch_def
        apply (auto split: option.splits simp: List.insert_def)
             apply fastforce
        apply fastforce
        apply (smt (verit, del_insts) case_prodD case_prodI mem_Collect_eq
            option.distinct(1))
apply (smt (verit, del_insts) case_prodD case_prodI mem_Collect_eq
            option.distinct(1))
        apply (smt (verit, ccfv_threshold) case_prod_conv mem_Collect_eq
            not_None_eq)
        by (smt (verit, best) case_prod_conv mem_Collect_eq option.distinct(1))
      subgoal
        using wf(9) k_eq
        unfolding add_to_buf_alt get_buf_epoch_def
        apply (auto split: option.splits simp: List.insert_def)
        using wm_ge apply auto
         apply (metis (mono_tags, lifting) case_prod_conv empty_iff local.wf(9) mem_Collect_eq
            option.simps(4))
        by (metis (mono_tags, lifting) case_prod_conv empty_iff local.wf(9) mem_Collect_eq
            option.simps(4))
      using outs k2 k_eq
      by auto
  qed
qed



lemma antijoin_op_step_Adv:
  assumes wfi: "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs"
  assumes wm_gt: "if k = 1 then wm_\<alpha> < i else wm_\<beta> < i"
  assumes step: "step (antijoin_op f proj bufs) (input.Adv k i) = (out, M)"
  shows "\<exists>f' bufs'. M = antijoin_op f' proj bufs' \<and>
     f' = f(k := i) \<and>
     bufs' = clean_up_buffer2 bufs (\<lambda>k'. if k' = 1 then f' 2 else min (f' 1) (f' 2)) \<and>
     (let wm_\<alpha>' = f' 1; wm_\<beta>' = f' 2; m = min (f' 1) (f' 2) in
      wf_antijoini wm_\<alpha>' wm_\<beta>'
        {(v, j) \<in> ooov\<alpha>. j \<ge> wm_\<beta>' \<and> (proj v, j) \<notin> ooov\<beta>}
        {(v, j) \<in> ooov\<beta>. j \<ge> m}
        \<alpha> \<beta> f' proj attrs bufs' \<and>
      out = (if f 2 < f' 2
               then concat (map (\<lambda>j. map (output.Val j) (get_buf_epoch 1 j bufs)) [f 2 ..< f' 2])
               else []) @ (if min (f 1) (f 2) < m then [output.Adv m] else []))"
proof -
  have wf: "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>"
    "proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>) "
    "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>"
    "(\<forall>(v,_) \<in> ooov\<alpha>. length v = length (attrs 1))"
    "(\<forall>(v,_) \<in> ooov\<beta>. length v = length (attrs 2))"
    "{(v, tp). v \<in> case_option {} set (bufs 1 tp)} = {(v, tp) \<in> ooov\<alpha>. tp \<ge> wm_\<beta> \<and> (proj v, tp) \<notin> {(v, tp) \<in> ooov\<beta>. tp \<ge> min wm_\<alpha> wm_\<beta>}}"
    "{(v, tp). v \<in> case_option {} set (bufs 2 tp)} = {(v, tp) \<in> ooov\<beta>. tp \<ge> min wm_\<alpha> wm_\<beta>}"
    using wfi unfolding wf_antijoini_def by auto
  \<comment> \<open>Set up the witnesses\<close>
  define f' where "f' \<equiv> f(k := i)"
  define m where "m \<equiv> min (f' 1) (f' 2)"
  define bufs' where "bufs' \<equiv> clean_up_buffer2 bufs (\<lambda>k'. if k' = 1 then f' 2 else m)"
  \<comment> \<open>Key facts about the new frontiers\<close>
  have f'1: "f' 1 = (if k = 1 then i else wm_\<alpha>)" by (simp add: f'_def wf(1))
  have f'2: "f' 2 = (if k = 2 then i else wm_\<beta>)" by (simp add: f'_def wf(2))
  have m_ge: "m \<ge> min wm_\<alpha> wm_\<beta>"
    using wm_gt
    unfolding m_def f'1 f'2 by (auto dest!: not1_2_eq_2 not2_2_eq_1)
  \<comment> \<open>The step unfolds directly\<close>
  have step_eq: "out = (if f 2 < f' 2 then concat (map (\<lambda>j. map (output.Val j) (get_buf_epoch 1 j bufs)) [f 2..<f' 2]) else []) @
                       (if min (f 1) (f 2) < m then [output.Adv m] else [])"
       "M = antijoin_op f' proj bufs'"
    using step
    unfolding antijoin_op.simps input.case Let_def f'_def m_def bufs'_def
    by (auto simp: clean_up_buffer2_def)
  have new_wf: "wf_antijoini (f' 1) (f' 2)
      {(v, j) \<in> ooov\<alpha>. j \<ge> f' 2 \<and> (proj v, j) \<notin> ooov\<beta>}
      {(v, j) \<in> ooov\<beta>. j \<ge> m}
      \<alpha> \<beta> f' proj attrs bufs'"
    unfolding wf_antijoini_def
  proof (intro conjI)
    show "f' 1 = f' 1" by simp
    show "f' 2 = f' 2" by simp
    show "proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)" by (simp add: wf(3))
    show "attrs 1 = fv_tra \<alpha>" by (simp add: wf(4))
    show "attrs 2 = fv_tra \<beta>" by (simp add: wf(5))
    show "FV_tra \<beta> \<subseteq> FV_tra \<alpha>"
      using wfi unfolding wf_antijoini_def by auto
    show "\<forall>(v,_) \<in> {(v,j) \<in> ooov\<alpha>. j \<ge> f' 2 \<and>
        (proj v, j) \<notin> ooov\<beta>}. length v = length (attrs 1)"
      using wf(6) by auto
    show "\<forall>(v,_) \<in> {(v,j) \<in> ooov\<beta>. j \<ge> m}. length v = length (attrs 2)"
      using wf(7) by auto
    show "{(v, tp). v \<in> (case bufs' 1 tp of None \<Rightarrow> {} | Some x \<Rightarrow> set x)} =
    {(v, tp). (v, tp) \<in> {(v, j). (v, j) \<in> ooov\<alpha> \<and> f' 2 \<le> j \<and> (proj v, j) \<notin> ooov\<beta>} \<and> f' 2 \<le> tp \<and>
     (proj v, tp) \<notin> {(v, j). (v, j) \<in> ooov\<beta> \<and> m \<le> j}}"
    proof -
      have f'2_ge: "f' 2 \<ge> wm_\<beta>"
        using wm_gt unfolding f'2 by (auto dest!: not1_2_eq_2 not2_2_eq_1)
      have buf1_cleanup: "bufs' 1 = clean_up_buffer (bufs 1) (f' 2)"
        unfolding bufs'_def clean_up_buffer2_def by simp
      hence "case_option {} set (bufs' 1 tp) =
             (if tp \<ge> f' 2 then case_option {} set (bufs 1 tp) else {})" for tp
        by (simp split: option.splits)
      thus ?thesis
        using wf(8) f'2_ge by force
    qed
    show "{(v, tp). v \<in> case_option {} set (bufs' 2 tp)} =
          {(v, tp) \<in> {(v, j) \<in> ooov\<beta>. j \<ge> m}. tp \<ge> min (f' 1) (f' 2)}"
    proof -
      have buf2_cleanup: "bufs' 2 = clean_up_buffer (bufs 2) m"
        unfolding bufs'_def clean_up_buffer2_def m_def by simp
      hence "case_option {} set (bufs' 2 tp) =
             (if tp \<ge> m then case_option {} set (bufs 2 tp) else {})" for tp
        by (simp split: option.splits)
      thus ?thesis
        using wf(9) m_ge
        apply (auto split: if_splits)
          apply blast
        using m_def apply blast
        by force  
    qed
  qed
  show ?thesis
    apply (rule exI[of _ f'])
    apply (rule exI[of _ bufs'])
    apply (intro conjI)
       apply (simp add: step_eq(2))
      apply (simp add: f'_def)
     apply (simp add: bufs'_def m_def)
     apply (simp only: Let_def m_def[symmetric])
    by (metis m_def step_eq(1) new_wf)
qed



lemma antijoin_op_step_TS:
  "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs \<Longrightarrow>
   step (antijoin_op f proj bufs) (input.TS i ts) = (out, M) \<Longrightarrow>
   M = antijoin_op f proj bufs \<and> wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs \<and> out = []"
  unfolding antijoin_op.simps input.case by blast



lemma finite_adv_pre:
  "finite {ia. input.Adv k ia \<in> set is}"
proof -
  have "input.Adv k ` {ia. input.Adv k ia \<in> set is} \<subseteq> set is"
    by blast
  from rev_finite_subset[OF finite_set this]
  show ?thesis
    by (metis finite_imageD inj_onI input.inject(2))
qed


lemma length_zero_one: "ANTIJOIN proj {(v,i)} ooov\<beta> = out \<Longrightarrow> card out = 0 \<or> card out = 1"
  unfolding ANTIJOIN_def
  by (smt (verit, best) Collect_cong Collect_conv_if2 card.empty
      card_eq_1_iff case_prodE insertE mem_Collect_eq)

lemma either_or: "distinct out_val' \<Longrightarrow> set out_val' \<subseteq> {output.Val i v} \<Longrightarrow> out_val' \<noteq> [] \<Longrightarrow> out_val' = [output.Val i v]"
  by (metis (no_types, opaque_lifting) distinct.simps(2) empty_subsetI
      insert_mono insert_subset list.exhaust list.simps(15)
      singletonD)

lemma ANTIJOIN_Un1[simp]: "ANTIJOIN proj (A \<union> B) C = ANTIJOIN proj A C \<union> ANTIJOIN proj B C"
  unfolding ANTIJOIN_def by auto
lemma ANTIJOIN_Un2[simp]: "ANTIJOIN proj A (B \<union> C) = ANTIJOIN proj A B - {a. (proj (fst a), snd a) \<in> C}"
  unfolding ANTIJOIN_def by auto
lemma ANTIJOIN_compr: "ANTIJOIN proj (ANTIJOIN proj A B) C = ANTIJOIN proj A (B \<union> C)"
  unfolding ANTIJOIN_def by auto


lemma valid_outputs_all_Vals:
  "valid_outputs j n xs"
  if "\<forall>x\<in>set xs. \<exists>i v. x = output.Val i v \<and> j \<le> i \<and> length v = n"
  using that
proof (induct xs)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  then obtain i v where "x = output.Val i v" "j \<le> i" "length v = n" by auto
  then show ?case using Cons by (auto)
qed


lemma ANTIJOIN_alt: "ANTIJOIN proj A B = {(v,i). (v,i) \<in> A \<and> (proj v, i) \<notin> B}"
  unfolding ANTIJOIN_def by auto

lemma flush_Val_set:
  "(output.Val j' v' \<in> set (concat (map (\<lambda>j. map (output.Val j) (g j)) [a..<c])))
     \<longleftrightarrow> (a \<le> j' \<and> j' < c \<and> v' \<in> set (g j'))"
  by auto

lemma valid_outputs_flush:
  "(\<And>j v. a \<le> j \<Longrightarrow> j < c \<Longrightarrow> v \<in> set (g j) \<Longrightarrow> length v = n) \<Longrightarrow> thr \<le> a \<Longrightarrow>
   valid_outputs thr n (concat (map (\<lambda>j. map (output.Val j) (g j)) [a..<c]))"
  by (intro valid_outputs_all_Vals) auto

lemma adv_k2:
  fixes proj :: "'a list \<Rightarrow> 'a list" and ooov\<alpha> ooov\<beta> S1 S2 :: "('a list \<times> nat) set"
    and wm_\<alpha> wm_\<beta> i Madv :: nat
  assumes "wm_\<beta> < i" and "i \<le> Madv"
    and S1v: "\<And>x j. (x,j) \<in> S1 \<Longrightarrow> wm_\<alpha> \<le> j"   and S2v: "\<And>x j. (x,j) \<in> S2 \<Longrightarrow> i \<le> j"
  defines "a\<alpha> \<equiv> {(v,j). (v,j) \<in> ooov\<alpha> \<and> i \<le> j \<and> (proj v,j) \<notin> ooov\<beta>}"
      and "a\<beta> \<equiv> {(v,j). (v,j) \<in> ooov\<beta> \<and> min wm_\<alpha> i \<le> j}"
  shows
   "ANTIJOIN proj {(v,j). (v,j) \<in> (ooov\<alpha> \<union> S1) \<and> j < Madv} (ooov\<beta> \<union> S2)
      - ANTIJOIN proj {(v,j). (v,j) \<in> ooov\<alpha> - S1 \<and> j < wm_\<beta>} ooov\<beta>
    = ANTIJOIN proj {(v,j). (v,j) \<in> ooov\<alpha> \<and> wm_\<beta> \<le> j \<and> j < i} ooov\<beta>
      \<union> (ANTIJOIN proj {(v,j). (v,j) \<in> (a\<alpha> \<union> S1) \<and> j < Madv} (a\<beta> \<union> S2)
         - ANTIJOIN proj {(v,j). (v,j) \<in> a\<alpha> - S1 \<and> j < i} a\<beta>)"
proof (rule set_eqI)
  fix x :: "'a list \<times> nat"
  obtain a b where x: "x = (a, b)" by (cases x)
  consider "b < wm_\<beta>" | "wm_\<beta> \<le> b \<and> b < i" | "i \<le> b" using assms by linarith
  then show
    "(x \<in> ANTIJOIN proj {(v,j). (v,j) \<in> (ooov\<alpha> \<union> S1) \<and> j < Madv} (ooov\<beta> \<union> S2)
            - ANTIJOIN proj {(v,j). (v,j) \<in> ooov\<alpha> - S1 \<and> j < wm_\<beta>} ooov\<beta>)
       = (x \<in> ANTIJOIN proj {(v,j). (v,j) \<in> ooov\<alpha> \<and> wm_\<beta> \<le> j \<and> j < i} ooov\<beta>
            \<union> (ANTIJOIN proj {(v,j). (v,j) \<in> (a\<alpha> \<union> S1) \<and> j < Madv} (a\<beta> \<union> S2)
               - ANTIJOIN proj {(v,j). (v,j) \<in> a\<alpha> - S1 \<and> j < i} a\<beta>))"
    unfolding ANTIJOIN_def a\<alpha>_def a\<beta>_def
    apply cases
      apply (use assms in \<open>auto simp: x dest: S1v S2v\<close>)
    using min_le_iff_disj apply blast
    by fastforce
qed


lemma adv_k1:
  fixes proj :: "'a list \<Rightarrow> 'a list" and ooov\<alpha> ooov\<beta> S1 S2 :: "('a list \<times> nat) set"
  assumes "wm_\<alpha> < i" and "wm_\<beta> \<le> Mb"
    and S1v: "\<And>x j. (x,j) \<in> S1 \<Longrightarrow> i \<le> j"   and S2v: "\<And>x j. (x,j) \<in> S2 \<Longrightarrow> wm_\<beta> \<le> j"
  defines "a\<alpha> \<equiv> {(v,j). (v,j) \<in> ooov\<alpha> \<and> wm_\<beta> \<le> j \<and> (proj v,j) \<notin> ooov\<beta>}"
      and "a\<beta> \<equiv> {(v,j). (v,j) \<in> ooov\<beta> \<and> min i wm_\<beta> \<le> j}"
  shows
   "ANTIJOIN proj {(v,j). (v,j) \<in> (ooov\<alpha> \<union> S1) \<and> j < Mb} (ooov\<beta> \<union> S2)
      - ANTIJOIN proj {(v,j). (v,j) \<in> ooov\<alpha> - S1 \<and> j < wm_\<beta>} ooov\<beta>
    = ANTIJOIN proj {(v,j). (v,j) \<in> (a\<alpha> \<union> S1) \<and> j < Mb} (a\<beta> \<union> S2)
      - ANTIJOIN proj {(v,j). (v,j) \<in> a\<alpha> - S1 \<and> j < wm_\<beta>} a\<beta>"
proof (rule set_eqI)
  fix x :: "'a list \<times> nat"
  obtain a b where x: "x = (a, b)" by (cases x)
  consider "b < wm_\<beta>" | "wm_\<beta> \<le> b \<and> b < i" | "i \<le> b" using assms by linarith
  then show
    "(x \<in> ANTIJOIN proj {(v,j). (v,j) \<in> (ooov\<alpha> \<union> S1) \<and> j < Mb} (ooov\<beta> \<union> S2)
            - ANTIJOIN proj {(v,j). (v,j) \<in> ooov\<alpha> - S1 \<and> j < wm_\<beta>} ooov\<beta>)
       = (x \<in> ANTIJOIN proj {(v,j). (v,j) \<in> (a\<alpha> \<union> S1) \<and> j < Mb} (a\<beta> \<union> S2)
            - ANTIJOIN proj {(v,j). (v,j) \<in> a\<alpha> - S1 \<and> j < wm_\<beta>} a\<beta>)"
    by cases (use assms in \<open>auto simp: x ANTIJOIN_alt a\<alpha>_def a\<beta>_def dest: S1v S2v\<close>)
qed

lemma Max_insert_low:
  assumes "finite A" "m < n" shows "Max (insert m (insert n A)) = Max (insert n A)"
proof -
  have "n \<le> Max (insert n A)" using assms(1) by simp
  hence m_le: "m \<le> Max (insert n A)" using assms(2) by simp
  have "Max (insert m (insert n A)) = max m (Max (insert n A))" using assms(1) by (simp add: Max_insert)
  also have "\<dots> = Max (insert n A)" using m_le by simp
  finally show ?thesis .
qed

lemma antijoin_op_steps:  "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs \<Longrightarrow> valid_inputs f attrs is \<Longrightarrow>
   steps (antijoin_op f proj bufs) is = (out, M) \<Longrightarrow>
   valid_outputs (min wm_\<alpha> wm_\<beta>) (length (attrs 1)) out \<and>
    (\<exists>f' bufs'. M = antijoin_op f' proj bufs' \<and>
      wf_antijoini
        (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is}))
        (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})) 
        (ANTIJOIN proj (ooov\<alpha> \<union> {(v, i). input.Val 1 i v \<in> set is \<and> i \<ge> (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is}))}) (ooov\<beta> \<union> {(v', i). input.Val 2 i v' \<in> set is}))
        (ooov\<beta> \<union> {(v, i). input.Val 2 i v \<in> set is}) \<alpha> \<beta> f' proj attrs bufs') \<and>
   {(v, i). output.Val i v \<in> set out} = 
    (ANTIJOIN proj 
      {(v,i). (v,i) \<in> (ooov\<alpha> \<union> {(v, i). input.Val 1 i v \<in> set is}) \<and> i < (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is}))}
      (ooov\<beta> \<union> {(v, i). input.Val 2 i v \<in> set is})) - 
    (ANTIJOIN proj {(v,i). (v,i) \<in> ooov\<alpha> - {(x,j). input.Val 1 j x \<in> set is} \<and> i < wm_\<beta>} ooov\<beta>)
   \<and> valid_Adv {i. output.Adv i \<in> set out} (min wm_\<alpha> wm_\<beta>)
     (min (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})))"
proof (induct f attrs "is" arbitrary: proj bufs out M wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> rule: valid_inputs.induct)
 case (1 f attrs)
  then show ?case
    apply (auto simp: ANTIJOIN_def)
    apply (rule exI)+
    by (auto simp: wf_antijoini_def)
next
  case (2 f attrs k i v "is")
  then have wm_alt: "wm_\<alpha> = f 1" "wm_\<beta> = f 2"
    by (metis wf_antijoini_def)+
  then obtain out_val' M_val' where out'_M': "step (antijoin_op f proj bufs) (input.Val k i v) = (out_val', M_val')"
    by fastforce
  have v_len: "length v = length (attrs k)" and v_ge: "f k \<le> i" using 2 by auto
  have step_pre: "if k = 1 then wm_\<alpha> \<le> i else wm_\<beta> \<le> i" using v_ge wm_alt exhaust_2'[of k] by auto
  from antijoin_op_step_Val[OF 2(2) step_pre v_len out'_M'] obtain bufs' where step1: "M_val' = antijoin_op f proj bufs'"
     "wf_antijoini wm_\<alpha> wm_\<beta> 
        (if k = 1 then
          if i \<ge> wm_\<beta> \<and> (v, i) \<in> ANTIJOIN proj {(v, i)} ooov\<beta>
          then insert (v, i) ooov\<alpha> else ooov\<alpha>
          else ANTIJOIN proj ooov\<alpha> {(v, i)}) 
        (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) 
        \<alpha> \<beta> f proj attrs bufs'"
     "set out_val' = (\<lambda>(v,i). output.Val i v) ` (if k = 1 \<and> i < wm_\<beta> then ANTIJOIN proj {(v,i)} ooov\<beta> else {})"
    by auto
  then have len_out': "Val i u \<in> set out_val' \<Longrightarrow> length u = length (attrs 1)" for i u
    unfolding wf_antijoini_def ANTIJOIN_def
    apply auto
    by (metis (no_types, lifting) "2.prems"(2) case_prodE emptyE fst_conv length_fv_tra
         mem_Collect_eq singletonD valid_inputs.simps(2))
  let ?ooov\<alpha>' = "if k = 1 then
          if i \<ge> wm_\<beta> \<and> (v, i) \<in> ANTIJOIN proj {(v, i)} ooov\<beta>
          then insert (v, i) ooov\<alpha> else ooov\<alpha>
          else ANTIJOIN proj ooov\<alpha> {(v, i)}"
  let ?ooov\<beta>' = "if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>"
  from 2(3) 2(1)[OF step1(2) _ prod.collapse[symmetric]] obtain f'' bufs'' where steps:
    "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (attrs 1)) (fst (steps (antijoin_op f proj bufs') is))"
    "snd (steps (antijoin_op f proj bufs') is) = antijoin_op f'' proj bufs''"
    "wf_antijoini
        (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is}))
        (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})) 
        (ANTIJOIN proj (?ooov\<alpha>' \<union> {(v, i). input.Val 1 i v \<in> set is \<and> i \<ge> (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is}))}) (?ooov\<beta>' \<union> {(v', i). input.Val 2 i v' \<in> set is}))
        (?ooov\<beta>' \<union> {(v, i). input.Val 2 i v \<in> set is}) \<alpha> \<beta> f'' proj attrs bufs''"
    "{(v, i). output.Val i v \<in> set (fst (steps (antijoin_op f proj bufs') is))} = 
    (ANTIJOIN proj 
      {(v,i). (v,i) \<in> (?ooov\<alpha>' \<union> {(v, i). input.Val 1 i v \<in> set is}) \<and> i < (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is}))}
      (?ooov\<beta>' \<union> {(v, i). input.Val 2 i v \<in> set is})) - 
    (ANTIJOIN proj {(v,i). (v,i) \<in>  ?ooov\<alpha>' - {(x,j). input.Val 1 j x \<in> set is} \<and> i < wm_\<beta>} ?ooov\<beta>')"
    "valid_Adv {i. output.Adv i \<in> set (fst (steps (antijoin_op f proj bufs') is))} (min wm_\<alpha> wm_\<beta>)
     (min (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})))"
    by auto
  have out_val: "{(v',i'). input.Val k' i' v' \<in> set (input.Val k i v # is)} = 
    (if k = k' then insert (v, i) {a. input.Val k' (snd a) (fst a) \<in> set is} else {a. input.Val k' (snd a) (fst a) \<in> set is})" for k' :: 2
    by auto
  have *: "ooov \<union> {(v, i). input.Val k' i v \<in> set is} =
    ooov \<union> {a. input.Val k' (snd a) (fst a) \<in> set is}" for ooov :: "('a list \<times> nat) set" and k' 
    by auto
  have len_cond_\<alpha>': "\<forall>(v,_) \<in> ?ooov\<alpha>'. length v = length (attrs 1)"
    using step1(2) unfolding wf_antijoini_def by blast
  have wf_antijoini_orig: "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs"
    using 2(2) by blast
  show ?case
  proof (intro conjI)
    have out_val'_set: "set out_val' \<subseteq> {output.Val i v}"
      using step1(3)
      by (simp add: ANTIJOIN_def image_subset_iff)
    have out_eq: "out = out_val' @ fst (steps (antijoin_op f proj bufs') is)"
      using 2(4) out'_M' step1(1) unfolding steps_Cons Let_def split_beta by auto
    have M_eq: "M = snd (steps (antijoin_op f proj bufs') is)"
      using 2(4) out'_M' step1(1) unfolding steps_Cons Let_def split_beta by auto
    have m_alt: "min wm_\<alpha> wm_\<beta> = min (f 1) (f 2)"
      using wm_alt by simp
    show "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (attrs 1)) out"
    proof (cases "out_val' = []")
      case True
      then show ?thesis using out_eq steps(1) m_alt by simp
    next
      case False
      have "k = 1"
      proof (rule ccontr)
        assume "k \<noteq> 1"
        then have "k = (2 :: 2)" using not1_2_eq_2 by blast
        then have "out_val' = []"
          using out'_M' by auto
        with False show False by simp
      qed
      then have "out_val' = [output.Val i v]"
        using out'_M' False
        by (auto split: if_splits)
      then have "out = output.Val i v # fst (steps (antijoin_op f proj bufs') is)"
        using out_eq by simp
      moreover have "f 1 \<le> i" using v_ge \<open>k = 1\<close>
        by auto
      moreover have "length v = length (attrs 1)"
        using v_len 2(3) wm_alt 
        by (simp add: \<open>out_val' = [output.Val i v]\<close> len_out')
      ultimately show ?thesis
        using wm_alt 
        using steps(1) by force
    qed
    have ext_Adv_sets:
      "{i. input.Adv 1 i \<in> set (input.Val k i v # is)} = {i. input.Adv 1 i \<in> set is}"
      "{i. input.Adv 2 i \<in> set (input.Val k i v # is)} = {i. input.Adv 2 i \<in> set is}"
      by auto
    have ext_Val_sets:
      "{(a,b). input.Val 1 b a \<in> set (input.Val k i v # is)} = (if k = 1 then {(v,i)} else {}) \<union> {(a,b). input.Val 1 b a \<in> set is}"
      "{(a,b). input.Val 2 b a \<in> set (input.Val k i v # is)} = (if k = 2 then {(v,i)} else {}) \<union> {(a,b). input.Val 2 b a \<in> set is}"
      by (cases "k = 1") auto
    have out_val'_set_eq: "{(v,i). output.Val i v \<in> set out_val'} = (if k = 1 \<and> i < wm_\<beta> then ANTIJOIN proj {(v,i)} ooov\<beta> else {})"
      using step1(3) by auto
    have adv_out_set: "{i. output.Adv i \<in> set out} = {i. output.Adv i \<in> set (fst (steps (antijoin_op f proj bufs') is))}"
      using out_eq step1(3) by (auto simp: ANTIJOIN_def)

    show "\<exists>f' bufs'. M = antijoin_op f' proj bufs' \<and>
      wf_antijoini
        (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)}))
        (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)}))
        (ANTIJOIN proj
          (ooov\<alpha> \<union> {a. case a of (va, ia) \<Rightarrow> input.Val 1 ia va \<in> set (input.Val k i v # is) \<and>
             Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)}) \<le> ia})
          (ooov\<beta> \<union> {a. case a of (v', ia) \<Rightarrow> input.Val 2 ia v' \<in> set (input.Val k i v # is)}))
        (ooov\<beta> \<union> {a. case a of (va, ia) \<Rightarrow> input.Val 2 ia va \<in> set (input.Val k i v # is)})
        \<alpha> \<beta> f' proj attrs bufs'"      
      using steps(2,3) step1(2) 2(3) wm_alt
      apply (auto simp: M_eq ext_Adv_sets ext_Val_sets ANTIJOIN_def split: if_splits)      subgoal
        apply (rule exI[of _ f''])
        apply (rule exI[of _ bufs''])
        apply simp
        apply (unfold wf_antijoini_def)
        apply (simp add: steps(3)[unfolded wf_antijoini_def] ANTIJOIN_def)
        apply (safe; simp?)
        subgoal
          using wf_antijoini_orig v_len valid_inputs_Val_length[OF 2(3)]
          by (auto simp: ANTIJOIN_def wf_antijoini_def)
        subgoal
          using wf_antijoini_orig valid_inputs_Val_length[OF 2(3)]
          apply (auto simp: ANTIJOIN_def wf_antijoini_def)
          by fastforce
        subgoal 
          by auto 
        subgoal 
          by auto 
        subgoal 
          by (meson not2_2_eq_1)
        subgoal
          by (meson not1_2_eq_2)
        subgoal
          by (meson not1_2_eq_2)
        subgoal
          by (meson not1_2_eq_2)
        subgoal
          by (meson not1_2_eq_2)
        subgoal
          using not1_2_eq_2 by presburger
        done
      subgoal
        apply (rule exI[of _ f''])
        apply (rule exI[of _ bufs''])
        apply simp
        using steps(3) unfolding wf_antijoini_def by auto
      subgoal
        apply (rule exI[of _ f''])
        apply (rule exI[of _ bufs''])
        apply simp
        apply (unfold wf_antijoini_def)
        apply (simp add: steps(3)[unfolded wf_antijoini_def] ANTIJOIN_def)
        apply (auto simp: ANTIJOIN_def ext_Val_sets ext_Adv_sets wm_alt wf_antijoini_orig v_len valid_inputs_Val_length[OF 2(3)] split: if_splits)
        subgoal
          apply (rule ccontr)
          apply (erule notE)
          apply (rule order_trans[of _ "Max (insert (f 2) {ia. input.Adv 2 ia \<in> set is})" _])
          apply (rule Max_ge)
          apply (simp)
          apply (simp only: vimage_def[symmetric])
          apply (rule finite_vimageI)
          apply simp
          apply (simp add: inj_on_def)
          apply (rule insertI1)
          apply assumption
          done
        done
      subgoal
        apply (rule exI[of _ f''])
        apply (rule exI[of _ bufs''])
        apply simp
        using steps(3) unfolding wf_antijoini_def by auto
      done   
    
    show "{a. case a of (v, i) \<Rightarrow> output.Val i v \<in> set out} =
       ANTIJOIN proj
        {a. case a of (va, ia) \<Rightarrow> (va, ia) \<in> (ooov\<alpha> \<union> {a. case a of (va, ia) \<Rightarrow> input.Val 1 ia va \<in> set (input.Val k i v # is)}) \<and> ia < Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)})}
        (ooov\<beta> \<union> {a. case a of (va, ia) \<Rightarrow> input.Val 2 ia va \<in> set (input.Val k i v # is)}) -
       ANTIJOIN proj
        {a. case a of (va, ia) \<Rightarrow> (va, ia) \<in> ooov\<alpha> - {(x,j). input.Val 1 j x \<in> set (input.Val k i v # is)} \<and> ia < wm_\<beta>}
        ooov\<beta>"    
    proof (cases "k = 1")
      case True
      then have k1: "k = 1" by simp
      have \<beta>'_k1: "?ooov\<beta>' = ooov\<beta>" using k1 by simp
      have out_val'_mem: "output.Val j x \<in> set out_val' \<longleftrightarrow> k = 1 \<and> i < wm_\<beta> \<and> x = v \<and> j = i \<and> (proj v, i) \<notin> ooov\<beta>"
        for j x using step1(3) by (auto simp: ANTIJOIN_def image_iff split: if_splits)
      show ?thesis
      proof (cases "i < wm_\<beta>")
        case i_lt: True
        have \<alpha>'_k1: "?ooov\<alpha>' = ooov\<alpha>"
          using k1 i_lt by (auto simp: Let_def)
        have cont: "{(v,i). output.Val i v \<in> set (fst (steps (antijoin_op f proj bufs') is))} =
          ANTIJOIN proj {(x,j). (x,j) \<in> (ooov\<alpha> \<union> {(x,j). input.Val 1 j x \<in> set is}) \<and> j < Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})} (ooov\<beta> \<union> {(x,j). input.Val 2 j x \<in> set is}) -
          ANTIJOIN proj {(x,j). (x,j) \<in> ooov\<alpha> - {(v,i). input.Val 1 i v \<in> set is} \<and> j < wm_\<beta>} ooov\<beta>"
          using steps(4) \<alpha>'_k1 \<beta>'_k1 by simp
        show ?thesis
          using out_eq cont out_val'_set_eq ext_Val_sets ext_Adv_sets k1 i_lt
          apply (simp add: ext_Val_sets ext_Adv_sets Un_assoc split: if_splits)
          apply (simp add: set_eq_iff ANTIJOIN_def split: prod.splits)
          using valid_inputs_Val_above[OF 2(3)]
          apply (auto simp: wm_alt)
          subgoal
            apply (subgoal_tac "finite {ia. input.Adv 2 ia \<in> set is}")
            apply (metis Max_ge finite.insertI insertI1 order_less_le_trans) 
            apply (simp add: finite_vimageI flip: vimage_def cong: rev_conj_cong)
            by (metis finite_adv_pre vimage_def)
          subgoal
            using valid_inputs_Val_above[OF 2(3)] i_lt wm_alt
            by (meson leD)
          done
      next
        case i_ge: False
        have \<alpha>'_k1: "?ooov\<alpha>' = (if (v,i) \<in> ANTIJOIN proj {(v,i)} ooov\<beta> then insert (v,i) ooov\<alpha> else ooov\<alpha>)"
          using k1 i_ge by (auto simp: Let_def)
        have split_set: "{(a,b). output.Val b a \<in> set (xs @ ys)} = {(a,b). output.Val b a \<in> set xs} \<union> {(a,b). output.Val b a \<in> set ys}" for xs ys :: "'a output list"
          by auto
        have LHS: "{a. case a of (v,i) \<Rightarrow> output.Val i v \<in> set out} =
          ANTIJOIN proj
            {(x,j). (x,j) \<in> (ooov\<alpha> \<union> {(v,i)} \<union> {(x,j). input.Val 1 j x \<in> set is}) \<and> j < Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})}
            (ooov\<beta> \<union> {(x,j). input.Val 2 j x \<in> set is}) -
          ANTIJOIN proj {(x,j). (x,j) \<in> (if (v,i) \<in> ANTIJOIN proj {(v,i)} ooov\<beta> then insert (v,i) ooov\<alpha> else ooov\<alpha>) - {(y,z). input.Val 1 z y \<in> set is} \<and> j < wm_\<beta>} ooov\<beta>"
          using out_eq out_val'_set_eq steps(4) \<alpha>'_k1 \<beta>'_k1 ext_Adv_sets
          apply (simp add: ext_Val_sets split_set split: if_splits)
          using i_ge apply force
          using i_ge apply fastforce
          subgoal unfolding ANTIJOIN_def by fast
          using k1 by force
        show ?thesis
          using LHS ext_Val_sets ext_Adv_sets k1 i_ge
          apply (simp add: ext_Val_sets ext_Adv_sets)
          by (simp add: set_eq_iff ANTIJOIN_def split: prod.splits)
      qed
        next
      case False
      then have k2: "k = 2" using not1_2_eq_2 by blast
      have \<alpha>'_k2: "?ooov\<alpha>' = ANTIJOIN proj ooov\<alpha> {(v,i)}" using False by simp
      have \<beta>'_k2: "?ooov\<beta>' = insert (v,i) ooov\<beta>" using False by simp
      have i_ge_wm\<beta>: "i \<ge> wm_\<beta>" using v_ge wm_alt k2 by simp
      have split_set: "{(a,b). output.Val b a \<in> set (xs @ ys)} = {(a,b). output.Val b a \<in> set xs} \<union> {(a,b). output.Val b a \<in> set ys}" for xs ys :: "'a output list"
        by auto
      have novals: "{(va,ia). output.Val ia va \<in> set out_val'} = {}"
        using out_val'_set_eq False by simp
      have out_set: "{(va,ia). output.Val ia va \<in> set out} =
          {(va,ia). output.Val ia va \<in> set (fst (steps (antijoin_op f proj bufs') is))}"
        using out_eq novals by (simp add: split_set)
      \<comment> \<open>the IH (steps(4)) specialised to k = 2 -- crucially KEEPS  - {input.Val 1 ...}\<close>
      have cont: "{(va,ia). output.Val ia va \<in> set (fst (steps (antijoin_op f proj bufs') is))} =
          ANTIJOIN proj {(va,ia). (va,ia) \<in> (ANTIJOIN proj ooov\<alpha> {(v,i)} \<union> {(va,ia). input.Val 1 ia va \<in> set is}) \<and> ia < Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})}
                        (insert (v,i) ooov\<beta> \<union> {(va,ia). input.Val 2 ia va \<in> set is}) -
          ANTIJOIN proj {(va,ia). (va,ia) \<in> ANTIJOIN proj ooov\<alpha> {(v,i)} - {(x,j). input.Val 1 j x \<in> set is} \<and> ia < wm_\<beta>} (insert (v,i) ooov\<beta>)"
        using steps(4) \<alpha>'_k2 \<beta>'_k2 by simp
      show ?thesis
        unfolding out_set cont
        using i_ge_wm\<beta> False k2
        by (auto simp: ext_Val_sets ext_Adv_sets ANTIJOIN_def)
    qed

   show "valid_Adv {i. output.Adv i \<in> set out} (min wm_\<alpha> wm_\<beta>)
      (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)})))"
      using steps(5) adv_out_set ext_Adv_sets
      by auto
  qed
next
  case (3 f attrs k i "is")
  then have wm_alt: "wm_\<alpha> = f 1" "wm_\<beta> = f 2" by (metis wf_antijoini_def)+
  have wf_orig: "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs" using 3 by blast
  have valid_tail: "valid_inputs (f(k := i)) attrs is" and wm_gt0: "f k < i" using 3 by auto
  have wm_gt: "if k = 1 then wm_\<alpha> < i else wm_\<beta> < i"
    using wm_gt0 wm_alt by (cases "k = 1") (auto dest: not1_2_eq_2)
  have f'1: "(f(k:=i)) 1 = (if k = 1 then i else wm_\<alpha>)" using wm_alt by auto
  have f'2: "(f(k:=i)) 2 = (if k = 2 then i else wm_\<beta>)" using wm_alt by (auto dest: not1_2_eq_2)
  have finA: "finite {ia. input.Adv 1 ia \<in> set is}" "finite {ia. input.Adv 2 ia \<in> set is}"
    by (rule finite_adv_pre)+
  have ext_Adv: "{ia. input.Adv 1 ia \<in> set (input.Adv k i # is)} = (if k=1 then insert i else id) {ia. input.Adv 1 ia \<in> set is}"
                "{ia. input.Adv 2 ia \<in> set (input.Adv k i # is)} = (if k=2 then insert i else id) {ia. input.Adv 2 ia \<in> set is}"
    by (cases "k=1"; cases "k=2"; auto)+
  have maxA1: "Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})
             = Max (insert ((f(k:=i)) 1) {ia. input.Adv 1 ia \<in> set is})"
  proof (cases "k = 1")
    case True
    hence sr: "{ia. input.Adv 1 ia \<in> set (input.Adv k i # is)} = insert i {ia. input.Adv 1 ia \<in> set is}" by auto
    have f1: "(f(k:=i)) 1 = i" using True by simp
    show ?thesis unfolding sr f1 by (rule Max_insert_low[OF finA(1)]) (use wm_gt0 wm_alt True in simp)
  next
    case False
    hence ne: "(1::2) \<noteq> k" by auto
    have "{ia. input.Adv 1 ia \<in> set (input.Adv k i # is)} = {ia. input.Adv 1 ia \<in> set is}" using ne by auto
    moreover have "(f(k:=i)) 1 = wm_\<alpha>" using ne wm_alt by (simp add: fun_upd_other)
    ultimately show ?thesis by simp
  qed
  have maxA2: "Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})
             = Max (insert ((f(k:=i)) 2) {ia. input.Adv 2 ia \<in> set is})"
  proof (cases "k = 2")
    case True
    hence sr: "{ia. input.Adv 2 ia \<in> set (input.Adv k i # is)} = insert i {ia. input.Adv 2 ia \<in> set is}" by auto
    have f2: "(f(k:=i)) 2 = i" using True by simp
    show ?thesis unfolding sr f2 by (rule Max_insert_low[OF finA(2)]) (use wm_gt0 wm_alt True in simp)
  next
    case False
    hence ne: "(2::2) \<noteq> k" by auto
    have "{ia. input.Adv 2 ia \<in> set (input.Adv k i # is)} = {ia. input.Adv 2 ia \<in> set is}" using ne by auto
    moreover have "(f(k:=i)) 2 = wm_\<beta>" using ne wm_alt by (simp add: fun_upd_other)
    ultimately show ?thesis by simp
  qed

  have minmono: "min wm_\<alpha> wm_\<beta> \<le> min ((f(k:=i)) 1) ((f(k:=i)) 2)"
    using wm_gt0 wm_alt by (cases "k=1") (auto simp: f'1 f'2 dest: not1_2_eq_2)

  obtain out_adv M_adv where out'_M': "step (antijoin_op f proj bufs) (input.Adv k i) = (out_adv, M_adv)" by fastforce
  from antijoin_op_step_Adv[OF wf_orig wm_gt out'_M'] obtain bufs' where step1:
    "M_adv = antijoin_op (f(k := i)) proj bufs'"
    "wf_antijoini ((f(k:=i)) 1) ((f(k:=i)) 2)
        {(v,j) \<in> ooov\<alpha>. j \<ge> (f(k:=i)) 2 \<and> (proj v,j) \<notin> ooov\<beta>} {(v,j) \<in> ooov\<beta>. j \<ge> min ((f(k:=i)) 1) ((f(k:=i)) 2)}
        \<alpha> \<beta> (f(k:=i)) proj attrs bufs'"
    "out_adv = (if f 2 < (f(k:=i)) 2 then concat (map (\<lambda>j. map (output.Val j) (get_buf_epoch 1 j bufs)) [f 2..<(f(k:=i)) 2]) else [])
              @ (if min (f 1) (f 2) < min ((f(k:=i)) 1) ((f(k:=i)) 2) then [output.Adv (min ((f(k:=i)) 1) ((f(k:=i)) 2))] else [])"
    by (auto simp: Let_def)
  let ?oa = "{(v,j). (v,j) \<in> ooov\<alpha> \<and> j \<ge> (f(k:=i)) 2 \<and> (proj v,j) \<notin> ooov\<beta>}"
  let ?ob = "{(v,j). (v,j) \<in> ooov\<beta> \<and> j \<ge> min ((f(k:=i)) 1) ((f(k:=i)) 2)}"
    from valid_tail 3(1)[OF step1(2) _ prod.collapse[symmetric]] obtain f'' bufs'' where steps:
    "valid_outputs (min ((f(k:=i)) 1) ((f(k:=i)) 2)) (length (attrs 1)) (fst (steps (antijoin_op (f(k:=i)) proj bufs') is))"
    "snd (steps (antijoin_op (f(k:=i)) proj bufs') is) = antijoin_op f'' proj bufs''"
    "wf_antijoini (Max (insert ((f(k:=i)) 1) {i. input.Adv 1 i \<in> set is})) (Max (insert ((f(k:=i)) 2) {i. input.Adv 2 i \<in> set is}))
        (ANTIJOIN proj (?oa \<union> {(v,ia). input.Val 1 ia v \<in> set is \<and> ia \<ge> Max (insert ((f(k:=i)) 2) {i. input.Adv 2 i \<in> set is})})
                       (?ob \<union> {(v,ia). input.Val 2 ia v \<in> set is}))
        (?ob \<union> {(v,ia). input.Val 2 ia v \<in> set is}) \<alpha> \<beta> f'' proj attrs bufs''"
    "{(v,ia). output.Val ia v \<in> set (fst (steps (antijoin_op (f(k:=i)) proj bufs') is))} =
        ANTIJOIN proj {(v,ia). (v,ia) \<in> (?oa \<union> {(v,ia). input.Val 1 ia v \<in> set is}) \<and> ia < Max (insert ((f(k:=i)) 2) {i. input.Adv 2 i \<in> set is})}
                      (?ob \<union> {(v,ia). input.Val 2 ia v \<in> set is})
      - ANTIJOIN proj {(v,ia). (v,ia) \<in> ?oa - {(x,j). input.Val 1 j x \<in> set is} \<and> ia < (f(k:=i)) 2} ?ob"
    "valid_Adv {ia. output.Adv ia \<in> set (fst (steps (antijoin_op (f(k:=i)) proj bufs') is))}
        (min ((f(k:=i)) 1) ((f(k:=i)) 2))
        (min (Max (insert ((f(k:=i)) 1) {i. input.Adv 1 i \<in> set is}))
             (Max (insert ((f(k:=i)) 2) {i. input.Adv 2 i \<in> set is})))"
    by (auto simp: fun_upd_def)
  have out_eq: "out = out_adv @ fst (steps (antijoin_op (f(k:=i)) proj bufs') is)"
    and M_eq:  "M = snd (steps (antijoin_op (f(k:=i)) proj bufs') is)"
    using 3(4) out'_M' step1(1) unfolding steps_Cons Let_def split_beta by auto
  \<comment> \<open>buffer-1 contents (from wf_orig) — turns the flush into an ANTIJOIN over ooov\<alpha>/ooov\<beta>\<close>
  have bufeq: "{(v, tp). v \<in> case_option {} set (bufs (1::2) tp)}
             = {(v, tp) \<in> ooov\<alpha>. wm_\<beta> \<le> tp \<and> (proj v, tp) \<notin> ooov\<beta>}"
    using wf_orig unfolding wf_antijoini_def by blast
  have buf1: "w \<in> set (get_buf_epoch 1 j bufs) \<longleftrightarrow> (w,j) \<in> ooov\<alpha> \<and> wm_\<beta> \<le> j \<and> (proj w,j) \<notin> ooov\<beta>" for w j
    using bufeq[unfolded set_eq_iff, rule_format, of "(w,j)"]
    by (simp add: get_buf_epoch_def split: option.splits)
  have buf1_len: "\<And>w j. w \<in> set (get_buf_epoch 1 j bufs) \<Longrightarrow> length w = length (attrs 1)"
    using wf_orig unfolding wf_antijoini_def by (force simp: buf1)

  show ?case
  proof (intro conjI)
    \<comment> \<open>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow> ① valid_outputs \<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<close>
    show "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (attrs 1)) out"
    proof -
      have rest: "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (attrs 1)) (fst (steps (antijoin_op (f(k:=i)) proj bufs') is))"
        using valid_outputs_antimono[OF steps(1) minmono] .
      show ?thesis
      proof (cases "f 2 < (f(k:=i)) 2")
        case True   \<comment> \<open>k = 2: flush present\<close>
        have fl: "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (attrs 1))
                    (concat (map (\<lambda>j. map (output.Val j) (get_buf_epoch 1 j bufs)) [f 2..<(f(k:=i)) 2]))"
          by (rule valid_outputs_flush) (use buf1_len wm_alt in auto)
        show ?thesis using out_eq step1(3) True fl rest minmono steps(1)
          apply (auto simp: valid_outputs_append intro!: valid_outputs_append split: if_splits)
          using min_less_iff_disj wm_alt(2) apply blast
          using min_less_iff_disj wm_alt(2) by blast
      next
        case False  \<comment> \<open>k = 1: no flush, only the optional Adv\<close>
        show ?thesis using out_eq step1(3) False rest steps(1)
          apply (auto split: if_splits)
          using min_less_iff_disj wm_alt(1) apply blast
          using min_less_iff_disj wm_alt(1) by blast
      qed
    qed

    \<comment> \<open>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow> ② \<exists> wf_antijoini \<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<close>
    show "\<exists>f' bufs'. M = antijoin_op f' proj bufs' \<and>
            wf_antijoini (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)}))
                         (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)}))
              (ANTIJOIN proj (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is) \<and> Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)}) \<le> ia})
                             (ooov\<beta> \<union> {(v', ia). input.Val 2 ia v' \<in> set (input.Adv k i # is)}))
              (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) \<alpha> \<beta> f' proj attrs bufs'"
      proof (intro exI[of _ f''] exI[of _ bufs''] conjI)
      show "M = antijoin_op f'' proj bufs''" using M_eq steps(2) by simp
    next
      show "wf_antijoini (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)}))
                         (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)}))
              (ANTIJOIN proj (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is) \<and> Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)}) \<le> ia})
                             (ooov\<beta> \<union> {(v', ia). input.Val 2 ia v' \<in> set (input.Adv k i # is)}))
              (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) \<alpha> \<beta> f'' proj attrs bufs''"
      proof -
        have wmA_ge: "(f(k:=i)) 1 \<le> Max (insert ((f(k:=i)) 1) {ia. input.Adv 1 ia \<in> set is})"
          using finA(1) by simp
        have wmB_ge: "(f(k:=i)) 2 \<le> Max (insert ((f(k:=i)) 2) {ia. input.Adv 2 ia \<in> set is})"
          using finA(2) by simp
        have baseM_le: "min ((f(k:=i)) 1) ((f(k:=i)) 2)
                      \<le> min (Max (insert ((f(k:=i)) 1) {ia. input.Adv 1 ia \<in> set is}))
                             (Max (insert ((f(k:=i)) 2) {ia. input.Adv 2 ia \<in> set is}))"
          using wmA_ge wmB_ge by (rule min.mono)
        show ?thesis
          unfolding maxA1 maxA2
          apply (rule wf_antijoini_cong_ooov\<alpha>[OF wf_antijoini_cong_ooov\<beta>[OF steps(3)]])
          subgoal 
            using baseM_le by auto
          subgoal
            using wf_orig[unfolded wf_antijoini_def] valid_inputs_Val_length[OF valid_tail] by auto
          subgoal
            using wmB_ge by (auto simp: ANTIJOIN_alt)
          subgoal
            using wf_orig[unfolded wf_antijoini_def] valid_inputs_Val_length[OF valid_tail] by (auto simp: ANTIJOIN_def)
          done
      qed  
    qed

    \<comment> \<open>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow> ③ output-Val equation  ({Val of out} = F \<union> H = goal) \<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<close>
    show "{a. case a of (v, i) \<Rightarrow> output.Val i v \<in> set out} =
       ANTIJOIN proj {a. case a of (va, ia) \<Rightarrow> (va, ia) \<in> (ooov\<alpha> \<union> {a. case a of (va, ia) \<Rightarrow> input.Val 1 ia va \<in> set (input.Adv k i # is)}) \<and> ia < Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})}
                     (ooov\<beta> \<union> {a. case a of (va, ia) \<Rightarrow> input.Val 2 ia va \<in> set (input.Adv k i # is)})
     - ANTIJOIN proj {a. case a of (va, ia) \<Rightarrow> (va, ia) \<in> ooov\<alpha> - {(x,j). input.Val 1 j x \<in> set (input.Adv k i # is)} \<and> ia < wm_\<beta>} ooov\<beta>"
    proof -
      \<comment> \<open>head Adv adds no Vals; rewrite the (Adv k i # is)-sets to is-sets and the frontier via maxA2\<close>
      have eqV: "\<And>P. {a. case a of (va,ia) \<Rightarrow> input.Val (P::2) ia va \<in> set (input.Adv k i # is)}
                    = {a. case a of (va,ia) \<Rightarrow> input.Val P ia va \<in> set is}" by auto
      \<comment> \<open>(a) out_adv contributes exactly the flush F (k=2) or nothing (k=1)\<close>
      have advVals: "{(v,j). output.Val j v \<in> set out_adv}
           = (if f 2 < (f(k:=i)) 2 then ANTIJOIN proj {(v,j). (v,j) \<in> ooov\<alpha> \<and> wm_\<beta> \<le> j \<and> j < (f(k:=i)) 2} ooov\<beta> else {})"
      proof (cases "f 2 < (f(k:=i)) 2")
        case True
        have "{(v,j). output.Val j v \<in> set out_adv}
            = {(v,j). output.Val j v \<in> set (concat (map (\<lambda>j. map (output.Val j) (get_buf_epoch 1 j bufs)) [f 2..<(f(k:=i)) 2]))}"
          using step1(3) True by auto
        also have "\<dots> = {(v,j). (v,j) \<in> ooov\<alpha> \<and> wm_\<beta> \<le> j \<and> j < (f(k:=i)) 2 \<and> (proj v,j) \<notin> ooov\<beta>}"
          by (simp only: flush_Val_set buf1 wm_alt) auto      \<comment> \<open>simp only, so set_concat can't fire first\<close>
        also have "\<dots> = ANTIJOIN proj {(v,j). (v,j) \<in> ooov\<alpha> \<and> wm_\<beta> \<le> j \<and> j < (f(k:=i)) 2} ooov\<beta>"
          by (auto simp: ANTIJOIN_alt)
        finally show ?thesis using True by simp
      next
        case False
        then show ?thesis using step1(3) by auto
      qed
      have split: "{(v,j). output.Val j v \<in> set out} = {(v,j). output.Val j v \<in> set out_adv} \<union> {(v,j). output.Val j v \<in> set (fst (steps (antijoin_op (f(k:=i)) proj bufs') is))}"
        using out_eq by auto
      show ?thesis
      proof (cases "k = 1")
        case True   \<comment> \<open>no flush; G = H by adv_k1\<close>
        then have "\<not> f 2 < (f(k:=i)) 2" by (simp add: f'2)
        with split advVals steps(4) show ?thesis
          using adv_k1[OF _ _ valid_inputs_Val_above[OF 3(3)] valid_inputs_Val_above[OF 3(3)]]
          apply (simp add: eqV f'1 f'2 maxA2 True set_eq_iff ANTIJOIN_def)
          by (metis (no_types, lifting) True f'1 linorder_not_le[of wm_\<beta>]
              min_le_iff_disj[of i wm_\<beta>] valid_inputs_Val_above[of "f(k := i)" attrs "is" k]
              valid_tail wm_alt(2))
      next
        case False
        then have k2: "k = 2" by (simp add: not1_2_eq_2)
        have wmb_lt_i: "wm_\<beta> < i"            using wm_gt0 wm_alt k2 by simp
        have flush_active: "f 2 < (f(k:=i)) 2" using wm_gt0 k2 by (simp add: f'2)
        have i_le_Madv: "i \<le> Max (insert i {ia. input.Adv 2 ia \<in> set is})"
          using finA(2) by simp
        have S1v: "\<And>x j. (x,j) \<in> {(x,j). input.Val 1 j x \<in> set is} \<Longrightarrow> wm_\<alpha> \<le> j"
          using valid_inputs_Val_above[OF valid_tail] 
          using False f'1 by fastforce
        have S2v: "\<And>x j. (x,j) \<in> {(x,j). input.Val 2 j x \<in> set is} \<Longrightarrow> i \<le> j"
          using valid_inputs_Val_above[OF valid_tail]
          using k2 by fastforce
        have "{(v,ia). output.Val ia v \<in> set out}
            = {(v,ia). output.Val ia v \<in> set out_adv}
            \<union> {(v,ia). output.Val ia v \<in> set (fst (steps (antijoin_op (f(k:=i)) proj bufs') is))}"
          using out_eq by auto
                also have "\<dots> =
            ANTIJOIN proj {(va,ia). (va,ia) \<in> (ooov\<alpha> \<union> {(va,ia). input.Val 1 ia va \<in> set (input.Adv k i # is)}) \<and> ia < Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})}
                          (ooov\<beta> \<union> {(va,ia). input.Val 2 ia va \<in> set (input.Adv k i # is)})
          - ANTIJOIN proj {(va,ia). (va,ia) \<in> ooov\<alpha> - {(x,j). input.Val 1 j x \<in> set (input.Adv k i # is)} \<and> ia < wm_\<beta>} ooov\<beta>"
        proof -
          have maxeq: "Max (insert wm_\<beta> {ia. ia = i \<or> input.Adv 2 ia \<in> set is})
                     = Max (insert i {ia. input.Adv 2 ia \<in> set is})"
          proof -
            have "insert wm_\<beta> {ia. ia = i \<or> input.Adv 2 ia \<in> set is}
                = insert wm_\<beta> (insert i {ia. input.Adv 2 ia \<in> set is})" by auto
            thus ?thesis using Max_insert_low[OF finA(2) wmb_lt_i] by simp
          qed
          show ?thesis
          proof -
            \<comment> \<open>(F) out_adv carries exactly the flush: the first summand of adv_k2's RHS\<close>
            have F: "{(v,ia). output.Val ia v \<in> set out_adv}
                   = ANTIJOIN proj {(v,j). (v,j) \<in> ooov\<alpha> \<and> wm_\<beta> \<le> j \<and> j < i} ooov\<beta>"
              apply (simp add: advVals flush_active k2 f'2 ANTIJOIN_def)
              by (metis wm_alt(2) wmb_lt_i)
            have tgt: "ANTIJOIN proj {(va,ia). (va,ia) \<in> (ooov\<alpha> \<union> {(va,ia). input.Val 1 ia va \<in> set (input.Adv k i # is)}) \<and> ia < Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})}
                                  (ooov\<beta> \<union> {(va,ia). input.Val 2 ia va \<in> set (input.Adv k i # is)})
                     - ANTIJOIN proj {(va,ia). (va,ia) \<in> ooov\<alpha> - {(x,j). input.Val 1 j x \<in> set (input.Adv k i # is)} \<and> ia < wm_\<beta>} ooov\<beta>
                   = ANTIJOIN proj {(v,j). (v,j) \<in> (ooov\<alpha> \<union> {(x,j). input.Val 1 j x \<in> set is}) \<and> j < Max (insert i {ia. input.Adv 2 ia \<in> set is})}
                                   (ooov\<beta> \<union> {(x,j). input.Val 2 j x \<in> set is})
                     - ANTIJOIN proj {(v,j). (v,j) \<in> ooov\<alpha> - {(x,j). input.Val 1 j x \<in> set is} \<and> j < wm_\<beta>} ooov\<beta>"
              by (simp add: eqV k2 maxeq)
            show ?thesis
              unfolding tgt F steps(4)
              apply (subst adv_k2[OF wmb_lt_i i_le_Madv S1v S2v])
              by (auto simp: f'1 f'2 k2 wm_alt dest!: not1_2_eq_2)
          qed
        qed
        finally show ?thesis .
      qed
    qed

    \<comment> \<open>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow> ④ valid_Adv \<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<midarrow>\<close>
    show "valid_Adv {ia. output.Adv ia \<in> set out} (min wm_\<alpha> wm_\<beta>)
            (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)}))
                 (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})))"
        proof -
      have advAdv: "{ia. output.Adv ia \<in> set out}
          = (if min (f 1) (f 2) < min ((f(k:=i)) 1) ((f(k:=i)) 2)
             then insert (min ((f(k:=i)) 1) ((f(k:=i)) 2)) else id)
              {ia. output.Adv ia \<in> set (fst (steps (antijoin_op (f(k:=i)) proj bufs') is))}"
        using out_eq step1(3) by (auto split: if_splits)
      have finO: "finite {ia. output.Adv ia \<in> set (fst (steps (antijoin_op (f(k:=i)) proj bufs') is))}"
      proof -
        have "output.Adv ` {ia. output.Adv ia \<in> set (fst (steps (antijoin_op (f(k:=i)) proj bufs') is))}
              \<subseteq> set (fst (steps (antijoin_op (f(k:=i)) proj bufs') is))" by blast
        from rev_finite_subset[OF finite_set this] show ?thesis
          by (metis finite_imageD inj_onI output.inject(2))
      qed
      show ?thesis
      proof (cases "min (f 1) (f 2) < min ((f(k:=i)) 1) ((f(k:=i)) 2)")
        case False 
        have "min wm_\<alpha> wm_\<beta> = min ((f(k:=i)) 1) ((f(k:=i)) 2)"
          using False minmono wm_alt by linarith
        thus ?thesis
          using steps(5) advAdv False 
          by (smt (verit, del_insts) id_apply maxA1 maxA2)
      next
        case True
        have advout: "{ia. output.Adv ia \<in> set out}
                      = insert (min ((f(k:=i)) 1) ((f(k:=i)) 2)) {ia. output.Adv ia \<in> set (fst (steps (antijoin_op (f(k:=i)) proj bufs') is))}"
                  using advAdv True by simp
        have n'eq: "min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)}))
                (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)}))
         = min (Max (insert wm_\<alpha> (insert ((f(k:=i)) 1) {ia. input.Adv 1 ia \<in> set is})))
               (Max (insert wm_\<beta> (insert ((f(k:=i)) 2) {ia. input.Adv 2 ia \<in> set is})))"
          using wm_gt wm_alt ext_Adv(1,2) by fastforce
        show ?thesis
          unfolding advout n'eq
          by (rule valid_Adv_mono[OF steps(5) refl refl finO finA(1) finA(2)])
            (use True wm_gt wm_alt minmono in \<open>auto simp: f'1 f'2 dest: not1_2_eq_2\<close>)
      qed
    qed
  qed
next
  case (4 uu uv vb vc va)
  then show ?case by simp
qed




lemma exists_op_step_Adv:
  assumes wf: "wf_existsi wmi ooov \<alpha> attrs bufs" and lt: "wmi < i"
    and step: "step (exists_op attrs bufs) (input.Adv k i) = (out, M)"
  shows "\<exists>bufs'. M = exists_op attrs bufs' \<and>
     wf_existsi i ooov \<alpha> attrs bufs' \<and>
     bufs' = clean_up_buffer bufs i \<and>
     out = [output.Adv i]"
proof -
  from step have eqs: "out = [output.Adv i]" "M = exists_op attrs (clean_up_buffer bufs i)"
    by simp_all
  have "wf_existsi i ooov \<alpha> attrs (clean_up_buffer bufs i)"
    using wf[unfolded wf_existsi_def] lt
    unfolding wf_existsi_def
    by (auto split: option.splits simp: set_eq_iff) fastforce
  with eqs show ?thesis by blast
qed

lemma exists_op_step_Val:
  assumes wf: "wf_existsi wmi ooov \<alpha> attrs bufs" and le: "wmi \<le> i"
    and len: "length v = length attrs"
    and v': "v' = perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) v"
    and step: "step (exists_op attrs bufs) (input.Val k i v) = (out, M)"
  shows "\<exists>bufs'. M = exists_op attrs bufs' \<and>
     wf_existsi wmi (insert (v', i) ooov) \<alpha> attrs bufs' \<and>
     set out = (if (v', i) \<in> ooov then {} else {output.Val i v'})"
proof -
  have attrs: "attrs = fv_tra \<alpha>"
    using wf by (simp add: wf_existsi_def)
  have mem: "(v' \<in> (case bufs i of Some x \<Rightarrow> x | None \<Rightarrow> {})) = ((v', i) \<in> ooov)"
    using wf[unfolded wf_existsi_def] le 
    by (auto simp: set_eq_iff split: option.splits) force
  let ?bufs' = "bufs(i \<mapsto> (case bufs i of Some x \<Rightarrow> Set.insert v' x | None \<Rightarrow> {v'}))"
  have step': "(out, M) =
      (if (v', i) \<in> ooov then ([], exists_op attrs bufs)
       else ([output.Val i v'], exists_op attrs ?bufs'))"
    using step 
    apply (simp add: Let_def v'[symmetric] mem)
    using mem v' by fastforce
  show ?thesis
  proof (cases "(v', i) \<in> ooov")
    case True
    with step' have o: "out = []" and m: "M = exists_op attrs bufs" by simp_all
    show ?thesis using True wf o m by (auto simp: insert_absorb)
  next
    case False
    with step' have o: "out = [output.Val i v']" and m: "M = exists_op attrs ?bufs'" by simp_all
    have wfb: "wf_existsi wmi (insert (v', i) ooov) \<alpha> attrs ?bufs'"
      unfolding wf_existsi_def
      using attrs wf[unfolded wf_existsi_def] le
      by (auto simp: set_eq_iff split: option.splits if_splits) fastforce
      show ?thesis using o m wfb False by auto
  qed
qed

lemma exists_op_steps:
  "wf_existsi wmi ooov \<alpha> attrs bufs \<Longrightarrow>
   valid_outputs wmi (length attrs) outs \<Longrightarrow>
   steps (exists_op attrs bufs) (map (oi k\<^sub>0) outs) = (out, M) \<Longrightarrow>
   valid_outputs wmi (length (filter (\<lambda>x. x \<noteq> 0) attrs)) out \<and>
   (\<exists>bufs'. M = exists_op attrs bufs' \<and>
      wf_existsi (Max (insert wmi {i. output.Adv i \<in> set outs}))
        (ooov \<union> EXISTS attrs {(v, i). output.Val i v \<in> set outs}) \<alpha> attrs bufs') \<and>
   {(v, i). output.Val i v \<in> set out} = EXISTS attrs {(v, i). output.Val i v \<in> set outs} - ooov \<and>
   valid_Adv {i. output.Adv i \<in> set out} wmi (Max (insert wmi {i. output.Adv i \<in> set outs}))"
proof (induct outs arbitrary: wmi ooov bufs out M)
  case Nil
  then show ?case by (auto simp: EXISTS_def)
next
  case (Cons x outs)
  have fin: "finite {i. output.Adv i \<in> set outs}"
    by (rule finite_subset[of _ "tp_of ` set outs"]) (force simp: image_iff)+
  show ?case
  proof (cases x)
    case (Val j w)
    define w' where "w' = perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) w"
    from Cons.prems(2) Val have wmj: "wmi \<le> j" and lw: "length w = length attrs"
      and vo: "valid_outputs wmi (length attrs) outs" by auto
    obtain o1 M1 where s1: "step (exists_op attrs bufs) (input.Val k\<^sub>0 j w) = (o1, M1)" by fastforce
    obtain o2 M2 where s2: "steps M1 (map (oi k\<^sub>0) outs) = (o2, M2)" by fastforce
    from Cons.prems(3) Val s1 s2 have outM: "out = o1 @ o2" "M = M2" by (simp_all add: steps_Cons)
    from exists_op_step_Val[OF Cons.prems(1) wmj lw w'_def s1] obtain bufs1 where
      M1: "M1 = exists_op attrs bufs1"
      and wf1: "wf_existsi wmi (insert (w', j) ooov) \<alpha> attrs bufs1"
      and o1: "o1 = (if (w', j) \<in> ooov then [] else [output.Val j w'])"
      by (smt (verit) exists_op.sel fst_conv input.case(1) insert_absorb
          list.inject list.set_cases list.simps(15) s1 set_empty2
          set_inc)
    from Cons.hyps[OF wf1 vo s2[unfolded M1]] obtain bufs2 where
      vo2: "valid_outputs wmi (length (filter (\<lambda>x. x \<noteq> 0) attrs)) o2"
      and M2: "M2 = exists_op attrs bufs2"
      and wf2: "wf_existsi (Max (insert wmi {i. output.Adv i \<in> set outs}))
              (insert (w', j) ooov \<union> EXISTS attrs {(v, i). output.Val i v \<in> set outs}) \<alpha> attrs bufs2"
      and val2: "{(v, i). output.Val i v \<in> set o2}
              = EXISTS attrs {(v, i). output.Val i v \<in> set outs} - insert (w', j) ooov"
      and adv2: "valid_Adv {i. output.Adv i \<in> set o2} wmi (Max (insert wmi {i. output.Adv i \<in> set outs}))"
      by blast
    have lw': "length w' = length (filter (\<lambda>x. x \<noteq> 0) attrs)" by (simp add: w'_def perm_tuple_def)
    have EX: "EXISTS attrs {(v, i). output.Val i v \<in> set (x # outs)}
            = insert (w', j) (EXISTS attrs {(v, i). output.Val i v \<in> set outs})"
      by (auto simp: Val EXISTS_def w'_def map_prod_def image_iff)
    have AD: "{i. output.Adv i \<in> set (x # outs)} = {i. output.Adv i \<in> set outs}" by (auto simp: Val)
    show ?thesis unfolding outM EX AD
      apply (intro conjI)
      subgoal using vo2 wmj lw' by (auto simp: o1)
      subgoal using M2 wf2 by (auto simp: Un_insert_left Un_insert_right)
      subgoal using val2 o1 by (cases "(w', j) \<in> ooov") auto
      subgoal using adv2 by (auto simp: o1)
      done
  next
    case (Adv j)
    from Cons.prems(2) Adv have wmj: "wmi < j" and vo: "valid_outputs j (length attrs) outs" by auto
    obtain o1 M1 where s1: "step (exists_op attrs bufs) (input.Adv k\<^sub>0 j) = (o1, M1)" by fastforce
    obtain o2 M2 where s2: "steps M1 (map (oi k\<^sub>0) outs) = (o2, M2)" by fastforce
    from Cons.prems(3) Adv s1 s2 have outM: "out = o1 @ o2" "M = M2"
      apply (metis (no_types, lifting) fst_conv list.simps(9) oi.simps(2)
          snd_conv split_beta steps_Cons)
      by (metis (no_types, lifting) Adv Cons.prems(3) list.simps(9) oi.simps(2)
          s1 s2 snd_conv split_beta steps_Cons)
    from exists_op_step_Adv[OF Cons.prems(1) wmj s1] obtain bufs1 where
      M1: "M1 = exists_op attrs bufs1"
      and wf1: "wf_existsi j ooov \<alpha> attrs bufs1"
      and o1: "o1 = [output.Adv j]" by blast
    from Cons.hyps[OF wf1 vo s2[unfolded M1]] obtain bufs2 where
      vo2: "valid_outputs j (length (filter (\<lambda>x. x \<noteq> 0) attrs)) o2"
      and M2: "M2 = exists_op attrs bufs2"
      and wf2: "wf_existsi (Max (insert j {i. output.Adv i \<in> set outs}))
              (ooov \<union> EXISTS attrs {(v, i). output.Val i v \<in> set outs}) \<alpha> attrs bufs2"
      and val2: "{(v, i). output.Val i v \<in> set o2}
              = EXISTS attrs {(v, i). output.Val i v \<in> set outs} - ooov"
      and adv2: "valid_Adv {i. output.Adv i \<in> set o2} j (Max (insert j {i. output.Adv i \<in> set outs}))"
      by blast
    have EX: "EXISTS attrs {(v, i). output.Val i v \<in> set (x # outs)}
            = EXISTS attrs {(v, i). output.Val i v \<in> set outs}" by (auto simp: Adv)
    have AD: "{i. output.Adv i \<in> set (x # outs)} = insert j {i. output.Adv i \<in> set outs}" by (auto simp: Adv)
    have MX: "Max (insert wmi (insert j {i. output.Adv i \<in> set outs}))
            = Max (insert j {i. output.Adv i \<in> set outs})"
      using wmj fin 
      apply (subst Max.insert) 
        apply (auto simp: max_def)
      by (meson Max_ge finite_insert insertCI less_imp_le_nat
          order_trans)
    show ?thesis unfolding outM EX AD MX
      apply (intro conjI)
      subgoal using vo2 wmj by (auto simp: o1)
      subgoal using M2 wf2 by auto
      subgoal using val2 o1 by auto
      subgoal using adv2 wmj fin by (auto simp: o1 valid_Adv_def)
      done
  qed
qed




lemma set_back_index_add_\<alpha>: "set (back_index_add_\<alpha> v back_index) = (if v \<in> fst ` set back_index then
  set back_index else insert (v, []) (set back_index))"
  by (auto simp: back_index_add_\<alpha>_def find_None_iff find_Some_iff
    image_iff in_set_conv_nth Ball_def split: option.splits)

lemma insert_alpha_sats_seqs_some: "fst (insert_alpha Temporal.Past v i obs I
          (back_index_add_\<alpha> v back_index) sats_seqs) \<alpha>_key = Some (inner, pseq) \<Longrightarrow>
inner \<beta>_key = Some sats \<Longrightarrow>
\<exists>pre_v pre_inner pre_pseq. sats_seqs pre_v = Some (pre_inner, pre_pseq)"
  unfolding insert_alpha_def
  apply (cases "sats_seqs v = None")
  by (auto split: if_splits)

lemma wf_Sats_empty[simp]: "wf_Sats mode proj I obs {} {} (Sats [] [])"
  by (auto simp: wf_Sats_def SEQ_def)

lemma wf_sinceiI:
"f (1 :: 2) = wm_\<alpha> \<Longrightarrow> f (2 :: 2) = wm_\<beta> \<Longrightarrow>
  proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>) \<Longrightarrow>
  obs_sorted obs \<Longrightarrow>
  attrs (1 :: 2) = fv_tra \<alpha> \<Longrightarrow>
  attrs (2 :: 2) = fv_tra \<beta> \<Longrightarrow>
  FV_tra \<alpha> \<subseteq> FV_tra \<beta> \<Longrightarrow>
  length (attrs 1) \<le> length (attrs 2) \<Longrightarrow>
  distinct (attrs 1) \<and> distinct (attrs 2) \<Longrightarrow>
  (\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b) \<Longrightarrow>
  (fst ` ooov\<alpha> \<union> proj ` fst ` ooov\<beta> = fst ` set back_index) \<Longrightarrow>
  (fst ` ooov\<beta> = {b. b \<in> set (back_index_all_\<beta> (proj b) back_index)}) \<Longrightarrow>
  distinct (back_index_all_\<alpha> back_index) \<Longrightarrow>
  (\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
  Some ((inner, pseq)) \<Rightarrow> (case inner \<beta>_key of
  Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> sats
  | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta>) \<and> \<alpha>_key \<in> fst ` set back_index \<and> (if \<alpha>_key \<in> fst ` ooov\<alpha> then set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>} else True)
  | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index) \<Longrightarrow>
  wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
  apply (auto simp add: wf_sincei_def)
  by presburger

lemma wf_sinceiE:
"wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<Longrightarrow>
  (f (1 :: 2) = wm_\<alpha> \<Longrightarrow> f (2 :: 2) = wm_\<beta> \<Longrightarrow>
  proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>) \<Longrightarrow>
  obs_sorted obs \<Longrightarrow>
  attrs (1 :: 2) = fv_tra \<alpha> \<Longrightarrow>
  attrs (2 :: 2) = fv_tra \<beta> \<Longrightarrow>
  FV_tra \<alpha> \<subseteq> FV_tra \<beta> \<Longrightarrow>
  length (attrs 1) \<le> length (attrs 2) \<Longrightarrow>
  distinct (attrs 1) \<and> distinct (attrs 2) \<Longrightarrow>
  (\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b) \<Longrightarrow>
  (fst ` ooov\<alpha> \<union> proj ` fst ` ooov\<beta> = fst ` set back_index) \<Longrightarrow>
  (fst ` ooov\<beta> = {b. b \<in> set (back_index_all_\<beta> (proj b) back_index)}) \<Longrightarrow>
  distinct (back_index_all_\<alpha> back_index) \<Longrightarrow>
  (\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
  Some ((inner, pseq)) \<Rightarrow> (case inner \<beta>_key of
  Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> sats
  | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta>) \<and> \<alpha>_key \<in> fst ` set back_index \<and> (if \<alpha>_key \<in> fst ` ooov\<alpha> then set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>} else True)
  | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index) \<Longrightarrow> thesis) \<Longrightarrow>
  thesis"
  by (auto simp add: wf_sincei_def)

lemma wf_SatsI: 
"(\<forall>s \<in> set (active sats). wf_Sat mode proj I obs ooov\<alpha> ooov\<beta> s) \<and> 
  sorted_wrt (\<lambda>x y. highest_tp x < highest_tp y) (active sats) \<and>
  sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats) \<and> 
  \<not>overlap (active sats) mode \<and> \<not>overlap_seqs (parked sats) mode \<and>
  (\<forall>(v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>.
    if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and>
      in_range i' (approximation Temporal.Past j I obs)
    then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
    else \<exists>s \<in> set (parked sats). beta_tp s = j) \<Longrightarrow> wf_Sats mode proj I obs ooov\<alpha> ooov\<beta> sats"
  by (auto simp add: wf_Sats_def)

lemma wf_SatsE: 
"wf_Sats mode proj I obs ooov\<alpha> ooov\<beta> sats \<Longrightarrow> ((\<forall>s \<in> set (active sats). wf_Sat mode proj I obs ooov\<alpha> ooov\<beta> s) \<and> 
  sorted_wrt (\<lambda>x y. highest_tp x < highest_tp y) (active sats) \<and>
  sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats) \<and> 
  \<not>overlap (active sats) mode \<and> \<not>overlap_seqs (parked sats) mode \<and>
  (\<forall>(v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>.
    if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and>
      in_range i' (approximation Temporal.Past j I obs)
    then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
    else \<exists>s \<in> set (parked sats). beta_tp s = j) \<Longrightarrow> thesis) \<Longrightarrow> thesis"
  by (auto simp add: wf_Sats_def)

lemma insert_alpha_iff: "fst (insert_alpha Temporal.Past v i obs I
                  (back_index_add_\<alpha> v back_index) sats_seqs)
             \<alpha>_key = None \<longleftrightarrow> \<alpha>_key \<noteq> v \<and> sats_seqs \<alpha>_key = None"
  apply (auto simp: wf_sincei_def)
  apply (auto simp: insert_alpha_def back_index_add_\<alpha>_def find_None_iff split: option.splits)
       apply (metis (no_types, lifting) fst_conv fun_upd_same option.distinct(1))
      
  apply (smt (verit, ccfv_SIG) fst_conv fun_upd_other fun_upd_same
      option.distinct(1))
  apply (smt (verit, ccfv_SIG) fst_conv fun_upd_other map_upd_Some_unfold
      option.distinct(1))
apply (smt (verit, ccfv_SIG) fst_conv fun_upd_other map_upd_Some_unfold
      option.distinct(1))
apply (smt (verit, ccfv_SIG) fst_conv fun_upd_other map_upd_Some_unfold
      option.distinct(1))
apply (smt (verit, ccfv_SIG) fst_conv fun_upd_other map_upd_Some_unfold
      option.distinct(1))
apply (smt (verit, ccfv_SIG) fst_conv fun_upd_other map_upd_Some_unfold
      option.distinct(1))
  done

lemma back_index_all_beta_iff: "
distinct (back_index_all_\<alpha> back_index) \<Longrightarrow>
    (\<alpha>_key, bs) \<in> set back_index \<Longrightarrow>
    \<beta>_key \<in> set bs \<Longrightarrow>
    \<beta>_key \<in> set (back_index_all_\<beta> \<alpha>_key back_index)
"
  apply (auto simp: back_index_all_\<beta>_def)
  apply (rule exI[of _ bs])
  apply (auto simp: back_index_all_\<alpha>_def)
  apply (rule exI[of _ \<alpha>_key])
  apply (induct back_index)
   apply auto
  done
  

lemma back_index_beta_verdicts: "
distinct (back_index_all_\<alpha> back_index) \<Longrightarrow>
  fst ` ooov\<beta> = {b. b \<in> set (back_index_all_\<beta> (proj b) back_index)} \<Longrightarrow>
  (proj \<beta>_key, bs3) \<in> set back_index \<Longrightarrow>
         \<beta>_key \<in> set bs3 \<Longrightarrow> \<beta>_key \<in> fst ` ooov\<beta>
"
  by (auto simp: back_index_all_beta_iff)

lemma SINCE_empty: "SINCE I obs attrs {} ooov\<beta> = {(v, i) \<in> ooov\<beta>. in_range i (approximation Temporal.Past i I obs)}"
  by (force simp: SINCE_def not_less Suc_le_eq)

(*needs rule about in_range and approximation*)
lemma SINCE_singleton: "SINCE I obs attrs {(v, i)} ooov\<beta> = 
  {(w, i + 1) | w. (w, i + 1) \<in> ooov\<beta> \<and> perm_tuple (attrs 1) (attrs 2) w = v \<and>
     in_range i (approximation Temporal.Past (i + 1) I obs)} \<union>
  {(v, i) \<in> ooov\<beta>. in_range i (approximation Temporal.Past i I obs)}"
  apply (clarsimp simp: SINCE_def not_less Suc_le_eq)
  apply safe
  subgoal for v j k
    apply (cases "j = Suc i")
    apply (metis Suc_mono atLeastLessThan_iff le_Suc_eq nat_less_le)
    apply simp
    apply (cases "j = k")
     apply simp
    subgoal
      sorry
    done
  oops
  

lemma since_op_step_Val:
  "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<Longrightarrow>
   if k = 1 then wm_\<alpha> \<le> i else wm_\<beta> \<le> i \<Longrightarrow> length v = length (attrs k) \<Longrightarrow>
   step (since_op f proj I obs attrs back_index sats_seqs) (input.Val k i v) = (out, M) \<Longrightarrow>
   \<exists>back_index' sats_seqs'. M = since_op f proj I obs attrs back_index' sats_seqs' \<and>
     wf_sincei wm_\<alpha> wm_\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
       (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> f proj I obs attrs back_index' sats_seqs' \<and>
     set out = (\<lambda>(v, i). output.Val i v) `
       (if k = 1 then SINCE I obs attrs {(v, i)} ooov\<beta> - SINCE I obs attrs {} ooov\<beta> else SINCE I obs attrs ooov\<alpha> {(v, i)} - SINCE I obs attrs ooov\<alpha> {})"
    unfolding since_op.simps
    apply (cases "k=1")
    subgoal
    apply auto
    apply (rule exI conjI)+
    apply blast
     apply auto
    subgoal
      apply (erule wf_sinceiE)
      apply (rule wf_sinceiI)
                  apply (auto simp: set_back_index_add_\<alpha> split: option.splits) [11]
      subgoal premises prems
        using prems(3,15,16,17)
        thm prems
        by (auto simp: back_index_all_\<beta>_def back_index_add_\<alpha>_def elim!: bexI[rotated] split: option.splits)
      subgoal
        apply (auto simp: back_index_add_\<alpha>_def back_index_all_\<alpha>_def split: option.splits)
        by (simp add: find_None_iff)
      subgoal premises prems
        apply safe
        subgoal for \<alpha>_key \<beta>_key
          apply (cases "\<alpha>_key \<in> fst ` ooov\<alpha>")
          subgoal
            apply (simp add: set_eq_iff insert_alpha_iff back_index_add_\<alpha>_def split: option.splits)
            using prems(16)
            apply (auto simp: find_None_iff)

                                apply (subgoal_tac "\<alpha>_key \<in> fst ` set back_index")
                                apply auto
                                apply (metis UnCI fst_conv image_eqI)
                                apply (auto simp: insert_alpha_def split: option.splits if_splits)
            using prems(19)[rule_format, of \<alpha>_key]
            apply auto
                                apply (metis fst_conv image_eqI)
                                apply(auto simp: Let_def split: if_splits)
                                apply (metis fst_conv image_eqI)
                                apply force
            
            apply (metis (mono_tags, lifting) fst_conv image_def mem_Collect_eq
                option.simps(4))

                                apply fastforce
            subgoal for bs inner pseq j inner0 pseq0
              using prems(19)[rule_format, of \<alpha>_key \<beta>_key]
              apply (auto split: if_splits)
               apply (metis fst_conv image_eqI)
              apply (metis fst_conv image_eqI)
              done
            
            apply (smt (verit, del_insts) fst_conv image_def mem_Collect_eq)
                                apply (smt (verit, del_insts) fst_conv image_def mem_Collect_eq)
            apply (smt (verit, del_insts) fst_conv image_def mem_Collect_eq)
            apply (smt (verit, del_insts) fst_conv image_def mem_Collect_eq)
            apply (smt (verit, del_insts) fst_conv image_def mem_Collect_eq)
            
                                apply (metis (no_types, lifting) ext UnCI fst_def pair_imageI)
            
                                apply (smt (verit, del_insts) fst_conv image_def mem_Collect_eq)
                                apply (smt (verit, del_insts) fst_conv image_def mem_Collect_eq)
                                apply (smt (verit, del_insts) fst_conv image_def mem_Collect_eq)

            
                                apply (metis option.simps(5))
            
                                apply fastforce
            
                                apply (metis option.simps(5))
            subgoal for j inner sats pseq
              using prems(19)[rule_format, of \<alpha>_key \<beta>_key]
              apply (auto split: if_splits)
              done
            subgoal for j inner sats pseq
              using prems(19)[rule_format, of \<alpha>_key \<beta>_key]
              apply (auto split: if_splits)
              by fastforce
            subgoal for j inner sats pseq
              using prems(19)[rule_format, of \<alpha>_key \<beta>_key]
              apply (auto split: if_splits)
              done
subgoal for j inner sats pseq
              using prems(19)[rule_format, of \<alpha>_key \<beta>_key]
              apply (auto split: if_splits)
               apply (erule wf_SatsE)
               apply (rule wf_SatsI)
               apply auto
              unfolding wf_Sat_def SEQ_def
                 apply auto
              apply fast
              subgoal for j1 j2 beta j3 j4 j5
                apply (cases "proj beta = v")
                using prems(16, 17) prems(19)[rule_format, of v \<beta>_key]
                 apply (auto simp: set_eq_iff)
                subgoal premises prems2
                  using prems2(22, 25) prems2(24)[rule_format, of "proj beta"]
                  apply (auto simp: back_index_all_\<beta>_def find_Some_iff dest!: nth_mem)
                  apply (metis (no_types, lifting) UnCI fst_conv image_insert insert_iff
                      mk_disjoint_insert prems(16))
apply (metis (no_types, lifting) UnCI fst_conv image_insert insert_iff
                      mk_disjoint_insert prems(16))
                  done
                subgoal premises prems2
                  using prems2(17)[rule_format, of j4 j5 beta] prems2(18, 20, 21, 22)
                  apply (auto split: if_splits)
                  done
                done

subgoal for j1 j2 beta j3 j4 
                apply (cases "proj beta = v")
                using prems(16, 17) prems(19)[rule_format, of v \<beta>_key]
                 apply (auto simp: set_eq_iff)
                subgoal premises prems2
                  using prems2(20, 23) prems2(22)[rule_format, of "proj beta"]
                  apply (auto simp: back_index_all_\<beta>_def find_Some_iff dest!: nth_mem)
                  apply (metis (no_types, lifting) UnCI fst_conv image_insert insert_iff
                      mk_disjoint_insert prems(16))
apply (metis (no_types, lifting) UnCI fst_conv image_insert insert_iff
                      mk_disjoint_insert prems(16))
                  done
                subgoal premises prems2
                  using prems2(17)[rule_format, of j4 j3 beta] prems2(18, 20, 21, 19)
                  apply (auto split: if_splits)
                  done
                done
              using mk_disjoint_insert by fastforce
            
                                apply fastforce
            using prems(19)[rule_format, of v]
                                apply auto
                                apply fastforce
            apply (metis (no_types, lifting) fst_conv image_insert insert_iff mem_Collect_eq
                mk_disjoint_insert)
                                apply fastforce
            apply (metis (no_types, lifting) fst_conv image_insert insert_iff mem_Collect_eq
                mk_disjoint_insert)
apply (metis (no_types, lifting) fst_conv image_insert insert_iff mem_Collect_eq
                mk_disjoint_insert)
apply (metis (no_types, lifting) fst_conv image_insert insert_iff mem_Collect_eq
                mk_disjoint_insert)
apply (metis (no_types, lifting) fst_conv image_insert insert_iff mem_Collect_eq
                mk_disjoint_insert)
apply (metis (no_types, lifting) fst_conv image_insert insert_iff mem_Collect_eq
                mk_disjoint_insert)
apply (metis (no_types, lifting) fst_conv image_insert insert_iff mem_Collect_eq
                mk_disjoint_insert)
apply (metis (no_types, lifting) fst_conv image_insert insert_iff
                mk_disjoint_insert)
            using mk_disjoint_insert apply fastforce
            
                                apply force
            
            apply (metis (mono_tags, lifting) fst_conv image_def mem_Collect_eq
                option.simps(4))
                                apply (auto simp: find_Some_iff back_index_all_\<beta>_def dest: nth_mem split: if_splits option.splits prod.splits)
            apply (metis (mono_tags, lifting) find_None_iff fst_conv nth_mem
                split_beta)
                                apply (auto simp: map_of_eq_None_iff image_iff split_beta dest!: nth_mem)
            using prems(15, 17)
                                apply (auto simp: set_eq_iff)
            subgoal premises prems2
              using prems2(7)[rule_format, of \<beta>_key] prems2(17)[rule_format, of \<beta>_key] prems2(6, 8, 15, 16)
              apply (auto simp: back_index_all_\<beta>_def find_Some_iff2)
              apply (auto split: option.splits)

                apply (metis (no_types, lifting) ext fst_def pair_imageI)
              
              apply (metis (mono_tags, lifting) fst_conv linorder_neqE_nat prems2(1,5) snd_conv
                  split_beta)
              using image_iff by fastforce
            
            apply (metis (no_types, lifting) fst_conv image_eqI option.simps(4))
            
                                apply (metis (lifting) fst_conv mem_Collect_eq)
                                apply (metis (lifting) fst_conv mem_Collect_eq)
            apply (metis (lifting) fst_conv mem_Collect_eq)
            apply (metis (lifting) fst_conv mem_Collect_eq)
                             apply (metis eq_fst_iff nth_mem)
            apply (metis (lifting) fst_conv mem_Collect_eq)
                           apply (metis (lifting) fst_conv mem_Collect_eq)
                          apply (metis eq_fst_iff nth_mem)
                         apply (auto dest!: map_of_SomeD split: option.splits prod.splits)
            subgoal premises prems2
              using prems2(8) prems2(9)[rule_format, of \<beta>_key] prems2(15, 16)
              apply (auto simp: back_index_all_\<beta>_def find_Some_iff2 dest!: nth_mem)
              by (smt (verit, best) case_prodE fst_conv in_set_conv_nth le_trans linorder_neqE_nat
                  nat_less_le prems2(10,14) split_beta)
            subgoal premises prems2
              using prems2(8) prems2(9)[rule_format, of \<beta>_key] prems2(15, 16)
              apply (auto simp: back_index_all_\<beta>_def find_Some_iff2 dest!: nth_mem)
              by (smt (verit, best) case_prodE fst_conv in_set_conv_nth le_trans linorder_neqE_nat
                  nat_less_le prems2(10,14) split_beta)
                        apply (metis (no_types, lifting) image_iff option.simps(5))
                       apply (metis (mono_tags, lifting) option.simps(5))
                      apply (metis (mono_tags, lifting) option.simps(5))
                     apply (metis fst_conv nth_mem surj_pair)
            
            subgoal premises prems2 for j bs1 bs2 inner pseq q1 q2 bs3 j1 sats
              using prems2(4, 8, 15, 17)
              using prems(19)[rule_format, of \<alpha>_key \<beta>_key] prems(18)
              using prems(15)[rule_format, of "(\<alpha>_key, bs3)"]
              using prems(17)
              using back_index_beta_verdicts[where ?proj="proj" and ?\<beta>_key="\<beta>_key" and ?back_index="back_index" and ?ooov\<beta>="ooov\<beta>" and ?bs3.0="bs3"]
              apply auto
              done

            subgoal premises prems2 for j bs1 sats inner pseq q1 q2 bs2 j1 sats1 outs
              using prems2(4, 8, 15, 17, 18)
              using prems(19)[rule_format, of \<alpha>_key \<beta>_key]
              apply auto
              apply (rule wf_SatsI)
              apply (erule wf_SatsE)
              apply auto
              subgoal sorry
              subgoal sorry
              subgoal sorry
              subgoal sorry
              subgoal sorry
              subgoal sorry
              subgoal sorry
              done
            subgoal sorry
            subgoal sorry
            subgoal sorry
            subgoal sorry
            subgoal sorry
            subgoal sorry
            subgoal sorry
            done
          subgoal sorry
          done
        done
      done
    subgoal sorry
    subgoal sorry
    done
  subgoal  (* k = 2 *)  sorry
  done

lemma since_op_steps:
  "wf_sincei wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<Longrightarrow> valid_inputs f attrs is \<Longrightarrow>
   steps (since_op f proj I obs attrs back_index sats_seqs) is = (out, M) \<Longrightarrow>
   valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) out \<and>
   (\<exists>f' back_index' sats_seqs' dedup'. M = since_op f' proj I obs attrs back_index' sats_seqs' \<and>
     wf_sincei
     (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is}))
     (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})) 
     (ooov\<alpha> \<union> {(v, i). input.Val 1 i v \<in> set is})
     (ooov\<beta> \<union> {(v, i). input.Val 2 i v \<in> set is}) \<alpha> \<beta> f' proj I obs attrs back_index' sats_seqs') \<and>
   {(v, i). output.Val i v \<in> set out} = 
        SINCE I obs attrs {(v,i). input.Val 1 i v \<in> set is} {(v,i). input.Val 2 i v \<in> set is} \<union> 
        SINCE I obs attrs {(v,i). input.Val 1 i v \<in> set is} ooov\<beta> - ooov\<beta> \<union>
        SINCE I obs attrs ooov\<alpha> {(v,i). input.Val 2 i v \<in> set is} \<and>
   valid_Adv {i. output.Adv i \<in> set out} (min wm_\<alpha> wm_\<beta>)
     (min (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})) )"
proof (induct f attrs "is" arbitrary: out M wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> rule: valid_inputs.induct)
  case (1 f attrs)
  then show ?case 
    unfolding SINCE_def by (auto simp: not_less)
next
  case (2 f attrs k i v "is")
  show ?case sorry
  (*then have wm_alt: "wm_\<alpha> = f 1" "wm_\<beta> = f 2"
    by (metis wf_sincei_def)+
  then obtain out' M' where out'_M': "step (since_op f proj I obs attrs back_index sats_seqs dedup) (input.Val k i v) = (out', M')"
    by fastforce
  then obtain obs' back_index' sats_seqs' dedup' where step1: "M' = since_op f proj I obs' attrs back_index' sats_seqs' dedup'"
     "wf_sincei wm_\<alpha> wm_\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> f proj I obs' attrs back_index' sats_seqs' dedup'"
     "set out' = (\<lambda>(v,i). output.Val i v) ` (if k = 1 then SINCE I obs attrs {(v, i)} ooov\<beta> else SINCE I obs attrs ooov\<alpha> {(v, i)})"
    using 2(3) since_op_step_Val[where k=k and i=i and v=v and out=out' and M=M', OF 2(2)]
    by (auto simp: wm_alt dest!: not1_2_eq_2 split: if_splits)
  then have len_out': "Val i u \<in> set out' \<Longrightarrow> length u = length (sane_union (attrs 1) (attrs 2))" for i u unfolding JOIN_def
    by (auto split: if_splits)
  from 2(3) 2(1)[OF step1(2) _ prod.collapse[symmetric]] obtain f'' bufs'' where steps:
    "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) (fst (steps (join_op f attrs bufs') is))"
    "snd (steps (join_op f attrs bufs') is) = join_op f'' attrs bufs''"
    "wf_joini (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is}))
       ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(v, i). input.Val 1 i v \<in> set is})
       ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(v, i). input.Val 2 i v \<in> set is})
       \<alpha> \<beta> f'' attrs bufs''"
    "{(v, i). output.Val i v \<in> set (fst (steps (join_op f attrs bufs') is))} =
        JOIN attrs {(v, i). input.Val 1 i v \<in> set is} (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union>
        JOIN attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) {(v, i). input.Val 2 i v \<in> set is} \<union>
        JOIN attrs {(v,i). input.Val 1 i v \<in> set is} {(v,i). input.Val 2 i v \<in> set is}"
    "valid_Adv
     {i. output.Adv i \<in> set (fst (steps (join_op f attrs bufs') is))}
     (min wm_\<alpha> wm_\<beta>)
     (min (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is}))
       (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})))"
    by auto
  have *: "ooov \<union> {(v, i). input.Val k i v \<in> set is} =
    ooov \<union> {a. input.Val k (snd a) (fst a) \<in> set is}" for ooov k 
    by auto
  have **: "{(v',i'). input.Val k' i' v' \<in> set (input.Val k i v # is)} = 
    (if k = k' then insert (v, i) {a. input.Val k' (snd a) (fst a) \<in> set is} else {a. input.Val k' (snd a) (fst a) \<in> set is})" for k' :: 2
    by auto
  from 2(3,4) out'_M' step1(1,3) steps show ?case
    unfolding **
    sorry

    apply (cases "k = 1")
     apply (auto 0 0 simp: * steps_Cons wm_alt set_eq_iff image_iff split_beta len_out' dest!: not1_2_eq_2 intro!: valid_outputs_Vals exI[where x=f''] exI[where x=bufs'']
        simp del: fv_tra_simps)
                        apply (simp_all add: JOIN_def)
               apply (metis (lifting) output.inject(1))
              apply (metis (lifting))
             apply (metis (lifting))
            apply (metis (lifting))
           apply (metis (lifting) output.inject(1))
          apply (metis (lifting))
         apply (metis (lifting) output.inject(1))
        apply (metis (lifting))
       apply (metis (lifting))
      apply (metis (lifting))
     apply (metis (lifting))
    apply (metis (lifting) output.inject(1))
    done
*)
next
  case (3 f attrs k i "is")
  then show ?case sorry
next
  case (4 f attrs k i "is")
  then show ?case 
    by simp
qed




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
  apply (rule cInf_mono)
  subgoal
    apply (subst Set.ex_in_conv[symmetric])
    apply (rule exI[of _ \<open>wm_pred \<pi>'\<close>])
    apply (subst mem_Collect_eq)
    apply (rule allI)
    by (meson add_increasing2 dual_order.trans enat_ord_simps(1) ooolower_le_oooupper wm_pred_ooolower zero_le)
   apply auto
  subgoal premises prems for \<alpha> I \<beta> j
    apply (cases \<open>wm_pred \<pi>\<close>)
     apply fastforce
    using prems
    apply (intro exI[of _ "ooolowertp \<pi> j"])
    apply (rule conjI)
     apply safe
    subgoal for n k
      apply (cases "k < j")
      subgoal
        apply (drule nonzero_wm_pred_ooo\<tau>)
        apply (subst (asm) not_None_eq)
        apply (erule exE)
        subgoal for \<tau>'
          apply (drule (1) ooolower_ge[of k j])
          apply (subgoal_tac \<open>ooolowertp \<pi> j \<le> j\<close>)
           apply (simp add: add_increasing2 ooo\<tau>_Some_eq_oooupper ooolowertp_not_None)
          using ooolowertp_le by force
        done
      apply (drule spec[of _ k])
      apply (frule nonzero_wm_pred_ooo\<tau>)
      apply (subst (asm) not_None_eq)
      apply (erule exE)
      apply (frule extend_pinput_ooo\<tau>_Some, assumption)
      apply simp
      subgoal for \<tau>'
        apply (rule order_trans)
         apply (erule mp)
        using extend_pinput_wm_pred apply fastforce
        apply (subgoal_tac \<open>j \<le> n\<close>)
         apply (metis (no_types) extend_pinput_ooo\<tau>_Some less_Suc_eq_le nonzero_wm_pred_ooo\<tau> ooo\<tau>_Some_eq_ooolower ooo\<tau>_Some_eq_oooupper ooolowertp_not_None option.exhaust_sel order_le_less zero_less_Suc)
        by simp
      done
    using ooolowertp_le by force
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

lemma wm_Until_le_min:
  \<open>wm \<pi> (Until \<alpha> I \<beta>) \<le> min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)\<close>
  apply (cases \<open>wm_pred \<pi>\<close>)
  using Inf_UNIV_nat apply force
  apply auto
   apply (rule cInf_lower2[of \<open>ooolowertp \<pi> (wm \<pi> \<alpha>)\<close>])
     apply safe
    apply (metis add_increasing2 enat_ord_simps(1) i0_lb less_zeroE nonzero_wm_pred_ooo\<tau> not_gr0 ooo\<tau>_Some_eq_ooolower ooo\<tau>_Some_eq_oooupper
      ooolower_ge ooolowertp_not_None option.exhaust_sel order_le_less)
  using ooolowertp_le apply force
  apply (rule cInf_lower2[of \<open>ooolowertp \<pi> (wm \<pi> \<beta>)\<close>])
    apply safe
   apply (metis add_increasing2 enat_ord_simps(1) i0_lb less_zeroE nonzero_wm_pred_ooo\<tau> not_gr0 ooo\<tau>_Some_eq_ooolower ooo\<tau>_Some_eq_oooupper
      ooolower_ge ooolowertp_not_None option.exhaust_sel order_le_less)
  using ooolowertp_le apply force
  done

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
    show ?case
    proof (rule ccontr)
      assume not_wm: "\<not> wm \<pi> (Until \<alpha> I \<beta>) \<le> i"
      hence i_less_wm: "i < wm \<pi> (Until \<alpha> I \<beta>)" by simp
      have i_less_pred: "i < wm_pred \<pi>"
        using i_less_wm wm_wm_pred[of \<pi> "Until \<alpha> I \<beta>"] by (meson order_less_le_trans)
      have i_eqs:
        "ooolower \<pi>' i = ooolower \<pi> i"
        "oooupper \<pi>' i = oooupper \<pi> i"
        using assms i_less_pred extend_pinput_ooolower_eq extend_pinput_oooupper_eq by blast+
      let ?X = "{i. \<forall>k. k < wm_pred \<pi> \<and> k \<le> min (wm \<pi> \<alpha>) (wm \<pi> \<beta>) \<longrightarrow> oooupper \<pi> i + right I \<ge> the (ooo\<tau> \<pi> k)}"
      have "i < \<Sqinter> ?X" using i_less_wm by simp
      hence "i \<notin> ?X" using order.strict_iff_not wellorder_Inf_le1 by meson
      then obtain k where k:
        "k < wm_pred \<pi>"
        "k \<le> min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)"
        "oooupper \<pi> i + right I < the (ooo\<tau> \<pi> k)"
        by auto
      then obtain tk where tk: "ooo\<tau> \<pi> k = Some tk"
        using nonzero_wm_pred_ooo\<tau> by blast
      have tk': "ooo\<tau> \<pi>' k = Some tk"
        using assms tk extend_pinput_ooo\<tau>_Some by blast
      obtain j where j:
        "j \<ge> i"
        "\<forall>\<tau> \<tau>'. ooolower \<pi>' i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi>' i \<longrightarrow> ooolower \<pi>' j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi>' j \<longrightarrow> mem (\<tau>' - \<tau>) I"
        "ooomon \<pi>' v j \<beta>"
        "\<forall>m\<in>{i..<j}. ooomon \<pi>' v m \<alpha>"
        using 2(1) by auto
      have j_less_k: "j < k"
      proof (rule ccontr)
        assume "\<not> j < k"
        hence k_le_j: "k \<le> j" by simp
        have tk_le_lower_j: "tk \<le> ooolower \<pi>' j"
        proof (cases "k < j")
          case True
          with tk' show ?thesis by (metis ooolower_ge)
        next
          case False
          with k_le_j have "k = j" by simp
          with tk' show ?thesis by (simp add: ooo\<tau>_Some_eq_ooolower)
        qed
        have not_mem: "\<not> mem (ooolower \<pi>' j - ooolower \<pi>' i) I"
        proof
          assume mem: "mem (ooolower \<pi>' j - ooolower \<pi>' i) I"
          have lower_i_le_lower_j: "ooolower \<pi>' i \<le> ooolower \<pi>' j"
          proof -
            have "enat (ooolower \<pi>' i) \<le> oooupper \<pi> i"
              using i_eqs(2) ooolower_le_oooupper[of \<pi>' i] by simp
            also have "... \<le> oooupper \<pi> i + right I" by simp
            also have "... < enat tk" using k(3) tk by simp
            also have "... \<le> enat (ooolower \<pi>' j)" using tk_le_lower_j by simp
            finally show ?thesis by simp
          qed
          have "enat (ooolower \<pi>' j - ooolower \<pi>' i) \<le> right I"
            using mem by auto
          with lower_i_le_lower_j have "enat (ooolower \<pi>' j) \<le> enat (ooolower \<pi>' i) + right I"
            by (simp add: enat_flip)
          also have "... \<le> oooupper \<pi> i + right I"
            using i_eqs(2) ooolower_le_oooupper[of \<pi>' i] by simp
          finally have upper: "enat (ooolower \<pi>' j) \<le> oooupper \<pi> i + right I" .
          have "oooupper \<pi> i + right I < enat tk" using k(3) tk by simp
          moreover have "enat tk \<le> enat (ooolower \<pi>' j)" using tk_le_lower_j by simp
          ultimately have "oooupper \<pi> i + right I < enat (ooolower \<pi>' j)" by (meson dual_order.strict_trans1)
          with upper show False by simp
        qed
        have mem: "mem (ooolower \<pi>' j - ooolower \<pi>' i) I"
          using j(2)[rule_format, of "ooolower \<pi>' i" "ooolower \<pi>' j"] ooolower_le_oooupper[of \<pi>' i] ooolower_le_oooupper[of \<pi>' j]
          by blast
        from not_mem mem show False by contradiction
      qed
      have j_less_wm_beta: "j < wm \<pi> \<beta>"
        using j_less_k k(2) by auto
      have beta_old: "ooomon \<pi> v j \<beta>"
      proof (rule ccontr)
        assume "\<not> ooomon \<pi> v j \<beta>"
        from Until.hyps(4)[of v j, OF j(3) this] j_less_wm_beta show False by (simp add: assms)
      qed
      have alpha_old: "\<forall>m\<in>{i..<j}. ooomon \<pi> v m \<alpha>"
      proof
        fix m
        assume m: "m \<in> {i..<j}"
        have m_old': "ooomon \<pi>' v m \<alpha>" using j(4) m by auto
        show "ooomon \<pi> v m \<alpha>"
        proof (rule ccontr)
          assume m_not_old: "\<not> ooomon \<pi> v m \<alpha>"
          have "m < wm \<pi> \<alpha>"
            using m j_less_k k(2) by auto
          from Until.hyps(2)[of v m, OF m_old' m_not_old] this show False by (simp add: assms)
        qed
      qed
      have j_less_pred: "j < wm_pred \<pi>"
        using j_less_k k(1) by auto
      have j_eqs:
        "ooolower \<pi>' j = ooolower \<pi> j"
        "oooupper \<pi>' j = oooupper \<pi> j"
        using assms j_less_pred extend_pinput_ooolower_eq extend_pinput_oooupper_eq by blast+
      have time_old:
        "\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow> ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem (\<tau>' - \<tau>) I"
        using j(2) i_eqs j_eqs by simp
      hence "ooomon \<pi> v i (Until \<alpha> I \<beta>)"
        using j(1) beta_old alpha_old by auto
      with 2(2) show False by contradiction
    qed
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

lemma map_upds_map_conv: "[xs [\<mapsto>] map f xs] = (Some o f) |` set xs"
  by (induct xs) (auto simp: fun_eq_iff restrict_map_def map_upd_upds_conv_if)

lemma map_upds_map_same: "length xs = length ys \<Longrightarrow> distinct xs \<Longrightarrow> map (the \<circ> [xs [\<mapsto>] ys]) xs = ys"
  by (induct xs ys rule: list_induct2) (auto simp: map_upd_upds_conv_if fun_upd_comp)

lemma oooverdicts_Join:
  "oooverdicts \<pi> (Join \<alpha> \<beta>) = JOIN (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
  unfolding oooverdicts_def JOIN_def
  apply (auto 0 3 simp: map_upds_map_conv)
  subgoal for u i v w
    apply (rule exI[of _ "[sane_union (fv_tra \<alpha>) (fv_tra \<beta>) [\<mapsto>] u]"])
    apply (auto simp: map_upds_map_conv map_upds_map_same)
    apply (smt (verit, ccfv_SIG) comp_apply domD ooomon_cong option.sel restrict_in set_fv_tra subsetD)
    apply (smt (verit, ccfv_SIG) comp_apply domD ooomon_cong option.sel restrict_in set_fv_tra subsetD)
    done
  done

value "sane_union [3::nat, 4] [1, 2, 3, 4, 4, 5, 6]"

(*
lemma list_union_to_insert[simp]: "List.union (x # xs) ys = List.union xs (if x \<in> set ys then ys else x # ys)"
  apply (auto split: if_splits)
  by (metis List.union_def o_apply fold_Cons List.insert_def)+

lemma list_union_empty2: "distinct xs \<Longrightarrow> List.union xs [] = rev xs"
proof (induction xs)
  case Nil
  then show ?case 
    by (metis rev_is_Nil_conv id_apply List.union_def fold.simps(1))
next
  case (Cons a xs)
  then show ?case 
    apply auto
    sorry
qed

lemma list_union_subset: "set xs \<subseteq> set ys \<Longrightarrow> List.union xs ys = ys"
proof (induction xs)
  case Nil
  then show ?case 
    by (metis id_apply List.union_def fold.simps(1))
next
  case (Cons a xs)
  then show ?case 
  proof (induction ys)
    case Nil
    then show ?case 
      by force
  next
    case (Cons a ys)
    then show ?case 
      by auto
  qed
qed

lemma list_union_empty[simp]: "List.union [] xs = xs"
  by (metis List.union_def id_apply fold.simps(1))


lemma list_union_append[simp]: "List.union (xs @ ys) zs = List.union ys (List.union xs zs)"
proof (induction xs)
  case Nil
  then show ?case 
    by auto
next
  case (Cons a xs)
  then show ?case 
    apply auto
  proof(induction ys)
    case Nil
    then show ?case 
      by auto
  next
    case (Cons a ys)
    then show ?case 
      apply auto
      subgoal
         apply (auto simp: List.union_def in_set_conv_decomp)
        by (metis List.insert_def List.union_def Un_iff list.set_intros(1)
            set_union)
      subgoal
        apply (auto simp: List.union_def in_set_conv_decomp)
        by (metis List.insert_def List.union_def Un_iff list.set_intros(1)
            set_union)
      subgoal
        apply (auto simp: List.union_def in_set_conv_decomp)
        by (metis List.insert_def List.union_def Un_iff list.set_intros(1,2) set_append
            set_union)
      subgoal
        apply (auto simp: List.union_def in_set_conv_decomp)
        by (metis List.insert_def List.union_def Un_iff in_set_conv_decomp set_ConsD
            set_union)
      done
  qed
qed

lemma list_union_reverse: "distinct xs \<Longrightarrow> distinct ys \<Longrightarrow> disjnt (set xs) (set ys) \<Longrightarrow> 
  List.union xs ys = rev (List.union ys (rev xs))"
proof (induction xs)
  case Nil
  then show ?case 
    apply auto
  proof (induction ys)
    case Nil
    then show ?case by auto
  next
    case (Cons a ys)
    then show ?case 
      apply auto
      sorry
      
  qed

next
  case (Cons a xs)
  then show ?case sorry
qed


lemma list_union_disjoint[simp]: "distinct xs \<Longrightarrow> disjnt (set xs) (set ys) \<Longrightarrow> List.union xs ys = rev xs @ ys"
proof (induction xs)
  case Nil
  then show ?case by auto
next
  case (Cons x xs)
  then show ?case 
    apply auto
  proof (induction ys)
    case Nil
    then show ?case 
      sorry
  next
    case (Cons y ys)
    then show ?case 
      apply auto
      sorry
  qed
qed



lemma sane_union_subset[simp]: "distinct xs \<Longrightarrow> distinct ys \<Longrightarrow> disjnt (set xs) (set ys) \<Longrightarrow> 
  sane_union xs (xs @ ys) = xs @ ys"
proof (induction xs)
  case Nil
  then show ?case 
    by auto
next
  case (Cons x xs)
  then show ?case 
  proof (induction ys)
    case Nil
    then show ?case 
      unfolding sane_union_def
      by (auto simp add: list_union_subset subsetI)
  next
    case (Cons y ys)
    then show ?case
      unfolding sane_union_def
      apply auto

      
  qed

qed

value "sane_union [1::nat,3] [1,2,3]"*)

lemma oooverdicts_Since:
  "oooverdicts \<pi> (Since \<alpha> I \<beta>) = SINCE I obs (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
  unfolding oooverdicts_def SINCE_def
  apply (auto 0 3 simp: map_upds_map_conv)
  subgoal for v i j
    apply (rule exI[of _ j])
    apply auto
      apply (rule exI[of _ v])
      apply auto
    sorry
  sorry


lemma sane_union_ConsL: "sane_union (x # xs) ys = x # sane_union xs (removeAll x ys)"
  apply (induct ys arbitrary: xs)
  apply (auto simp: sane_union_def List.union_def)
  by (metis List.insert_def append_Cons list.set_intros(2) rev.simps(2) rev_rev_ident set_ConsD set_rev)

lemma sane_union_idle: "set xs = set ys \<Longrightarrow> distinct xs \<Longrightarrow> sane_union xs ys = xs"
proof (induct xs arbitrary: ys)
  case (Cons a xs)
  from Cons(2-) show ?case
    by (auto simp: sane_union_ConsL intro!: Cons(1))
qed simp

lemma perm_tuple_map: 
  "set xs = set ys \<Longrightarrow> perm_tuple xs ys (map f xs) = map f ys"
  by (auto simp: perm_tuple_def)

lemma oooverdicts_Union:
  "FV_tra \<alpha> = FV_tra \<beta> \<Longrightarrow>
  oooverdicts \<pi> (Union \<alpha> \<beta>) = UNION (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
  unfolding oooverdicts_def UNION_def
  apply (auto simp: map_prod_def split_beta image_iff sane_union_idle perm_tuple_map)
  subgoal for v i
    apply (drule spec, erule disjE, drule spec, drule mp, assumption, drule mp, rule refl, blast)
    apply (erule notE)
    apply (auto simp: perm_tuple_map)
    done
  done

definition shift_fvs :: "nat list \<Rightarrow> nat list" where
  "shift_fvs xs = map (\<lambda>x. x - 1) (filter (\<lambda>x. 0 < x) xs)"

lemma shift_fvs_Nil[simp]: "shift_fvs [] = []"
  by (simp add: shift_fvs_def)
lemma shift_fvs_single[simp]: "shift_fvs [x] = (if 0 < x then [x - 1] else [])"
  by (simp add: shift_fvs_def)
lemma shift_fvs_append[simp]: "shift_fvs (xs @ ys) = shift_fvs xs @ shift_fvs ys"
  by (simp add: shift_fvs_def)
lemma shift_fvs_rev[simp]: "shift_fvs (rev xs) = rev (shift_fvs xs)"
  by (simp add: shift_fvs_def rev_map rev_filter)
lemma shift_fvs_concat: "shift_fvs (concat xss) = concat (map shift_fvs xss)"
  apply (simp add: shift_fvs_def filter_concat map_concat o_def)
  by (metis One_nat_def shift_fvs_def)
lemma set_shift_fvs: "set (shift_fvs xs) = (\<lambda>x. x - 1) ` {x \<in> set xs. 0 < x}"
  by (auto simp: shift_fvs_def)
lemma in_set_shift_fvs_pos: "0 < x \<Longrightarrow> ((x - 1) \<in> set (shift_fvs xs)) = (x \<in> set xs)"
  by (auto simp: shift_fvs_def image_iff) (metis Suc_pred)

lemma shift_fvs_insert:
  "shift_fvs (List.insert x xs)
   = (if 0 < x then List.insert (x - 1) (shift_fvs xs) else shift_fvs xs)"
  apply (auto simp: List.insert_def shift_fvs_def in_set_shift_fvs_pos)
  using Suc_pred by fastforce

lemma shift_fvs_union[simp]:
  "shift_fvs (List.union xs ys) = List.union (shift_fvs xs) (shift_fvs ys)"
  apply (induct xs arbitrary: ys)
  apply (simp_all add: List.union_def shift_fvs_insert shift_fvs_def)
  using One_nat_def shift_fvs_def shift_fvs_insert by presburger

lemma shift_fvs_sane_union[simp]:
  "shift_fvs (sane_union xs ys) = sane_union (shift_fvs xs) (shift_fvs ys)"
  by (simp add: sane_union_def)

lemma map_remdups_inj:
  "inj_on f (set xs) \<Longrightarrow> map f (remdups xs) = remdups (map f xs)"
  by (induct xs) (auto simp: inj_on_def)

lemma shift_fvs_remdups: "shift_fvs (remdups xs) = remdups (shift_fvs xs)"
  unfolding shift_fvs_def
  apply (auto simp: remdups_filter[symmetric] map_remdups_inj inj_on_def)
  by (smt (verit) Suc_pred inj_on_def map_remdups_inj mem_Collect_eq set_filter)

lemma shift_fvs_sane_remdups[simp]:
  "shift_fvs (sane_remdups xs) = sane_remdups (shift_fvs xs)"
  by (simp add: sane_remdups_def shift_fvs_remdups)

lemma fvi_trm_Suc: "fvi_trm (Suc b) t = shift_fvs (fvi_trm b t)"
  by (induct t) (auto simp: Suc_le_eq)

lemma fvi_tra_Suc: "fvi_tra (Suc b) \<alpha> = shift_fvs (fvi_tra b \<alpha>)"
  by (induct \<alpha> arbitrary: b)
     (auto simp: fvi_trm_Suc shift_fvs_concat o_def cong: map_cong)

lemma fv_tra_Exists_shift:
  "fv_tra (Exists \<alpha>) = map (\<lambda>x. x - 1) (filter (\<lambda>x. 0 < x) (fv_tra \<alpha>))"
  using fvi_tra_Suc[of 0 \<alpha>] by (simp add: fv_tra_def shift_fvs_def)

lemma map_fvi_trm_Suc:
  "map (fvi_trm (Suc b)) ts = map (\<lambda>t. shift_fvs (fvi_trm b t)) ts"
  by (rule map_cong[OF refl]) (simp add: fvi_trm_Suc)

lemma exists_tuple:
  "perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. 0 < x) (fv_tra \<alpha>)) (map (the \<circ> w) (fv_tra \<alpha>))
   = map (the \<circ> (\<lambda>n. w (Suc n))) (fv_tra (Exists \<alpha>))"
proof -
  have "perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. 0 < x) (fv_tra \<alpha>)) (map (the \<circ> w) (fv_tra \<alpha>))
      = map (the \<circ> w) (filter (\<lambda>x. 0 < x) (fv_tra \<alpha>))"
      by (simp add: perm_tuple_def comp_def)
  also have "\<dots> = map (the \<circ> (\<lambda>n. w (Suc n))) (fv_tra (Exists \<alpha>))"
    unfolding fv_tra_Exists_shift map_map
    by (intro map_cong[OF refl]) (auto simp: comp_def)
  finally show ?thesis .
qed

lemma oooverdicts_Exists:
  "oooverdicts \<pi> (Exists \<alpha>) = EXISTS (fv_tra \<alpha>) (oooverdicts \<pi> \<alpha>)"
  unfolding oooverdicts_def EXISTS_def
   apply (auto simp: map_prod_def split_beta image_iff perm_tuple_map)
  subgoal for v i z                          
    apply (rule exI[of _ "map (the \<circ> case_nat (Some z) v) (fv_tra \<alpha>)"])
    apply (rule conjI)
     apply (rule exI[of _ "case_nat (Some z) v"])
     apply (intro conjI refl, assumption)
     apply (auto simp: fvi_Suc subset_eq domIff split: nat.splits)[1]
    using exists_tuple[of \<alpha> "case_nat (Some z) v"] apply (simp add: comp_def)
    done
  subgoal for v i                               
    apply (rule exI[of _ "\<lambda>n. v (Suc n)"])
    apply (intro conjI)
      apply (rule exists_tuple)
     apply (rule exI[of _ "the (v 0)"])
    apply (smt (verit) domIff nat.case_eq_if nat.collapse ooomon_cong
        option.collapse set_fv_tra subset_eq)
    by (simp add: domIff fvi_Suc subset_eq)
  done

lemma JOIN_DiffL:
  "(\<forall>(v,i) \<in> A. length v = length (attrs 1)) \<Longrightarrow>
   (\<forall>(v,i) \<in> B. length v = length (attrs 1)) \<Longrightarrow>
  distinct (attrs 1) \<Longrightarrow>
  JOIN attrs (A - B) C = JOIN attrs A C - JOIN attrs B C"
  apply (auto simp: JOIN_def)
  subgoal for u i v w v' w'
    using map_upds_eqD[of "attrs 1" v v']
    apply fastforce
    done
  done

lemma JOIN_DiffR:
  "(\<forall>(v,i) \<in> A. length v = length (attrs 2)) \<Longrightarrow>
   (\<forall>(v,i) \<in> B. length v = length (attrs 2)) \<Longrightarrow>
  distinct (attrs 2) \<Longrightarrow>
  JOIN attrs C (A - B) = JOIN attrs C A - JOIN attrs C B"
  apply (auto 0 4 simp: JOIN_def)
  subgoal for u i v w v' w'
    using map_upds_eqD[of "attrs 2" w w']
    apply fastforce
    done
  done

lemma length_sane_union: "distinct xs \<Longrightarrow> length (sane_union xs ys) = card (set xs \<union> set ys)"
  by (metis distinct_card sane_union_def distinct_union distinct_rev set_sane_union)


lemma wf_antijoinI: "wf_antijoini (wm \<pi> \<alpha>) (wm \<pi> \<beta>)
    {(v, tp) \<in> ANTIJOIN proj (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>). tp \<ge> wm \<pi> \<beta>}
    (oooverdicts \<pi> \<beta>) \<alpha> \<beta> f proj attrs bufs \<Longrightarrow>
  wf_antijoin \<pi> \<alpha> \<beta> f proj attrs bufs"
  by (auto simp: wf_antijoini_def wf_antijoin_def ANTIJOIN_def)

lemma sane_union_absorb: "set ys \<subseteq> set xs \<Longrightarrow> distinct xs \<Longrightarrow> sane_union xs ys = xs"
  by (induct ys) (auto simp: sane_union_def List.union_def List.insert_def)

lemma length_sane_union_absorb: "set ys \<subseteq> set xs \<Longrightarrow> distinct xs \<Longrightarrow> length (sane_union xs ys) = length xs"
  by (simp add: sane_union_absorb)

lemma perm_tuple_restrict:
  assumes "set ys \<subseteq> set xs"
  shows "perm_tuple xs ys (map f xs) = map f ys"
proof -
  have "perm_tuple xs ys (map f xs) = map (\<lambda>y. map f xs ! index xs y) ys"
    by (simp add: perm_tuple_def comp_def)
  also have "\<dots> = map f ys"
    using assms by (intro list.map_cong0) (metis nth_index nth_map index_less_size_conv subsetD)
  finally show ?thesis .
qed

lemma oooverdicts_AntiJoin:
  assumes "FV_tra \<beta> \<subseteq> FV_tra \<alpha>"
  shows "oooverdicts \<pi> (AntiJoin \<alpha> \<beta>) =
    {(v,i) \<in> ANTIJOIN (perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>). i < wm \<pi> \<beta>}"
  unfolding oooverdicts_def ANTIJOIN_def
  using assms
  apply (auto simp: sane_union_absorb perm_tuple_map perm_tuple_restrict map_upds_map_conv)
   apply (smt (verit, ccfv_SIG) comp_apply domD ooomon_cong option.sel restrict_in set_fv_tra subsetD)
  by blast

lemma all_1: "(x :: 1) = 0"                         \<comment> \<open>type 1 has a single element\<close>
  by (metis (full_types) num1_eq_iff)
lemma UNIV_1: "(UNIV :: 1 set) = {0}"
  using all_1 by blast

lemma enum_1: "(Enum.enum :: 1 list) = [0]"
proof (cases "Enum.enum :: 1 list")
  case Nil
  then show ?thesis using in_enum[of "0::1"] by simp
next
  case (Cons a as)
  then show ?thesis using enum_distinct[where 'a = 1] 
    apply (cases as) 
     apply (auto simp: all_1 distinct_length_2_or_more)
     apply (metis all_1)
    by (metis all_1 distinct_length_2_or_more enum_distinct)
qed

lemma EXISTS_Un: "EXISTS attrs (A \<union> B) = EXISTS attrs A \<union> EXISTS attrs B"
  by (auto simp: EXISTS_def)

lemma card_FV_tra_Exists: "card (FV_tra (Exists \<alpha>)) = length (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>))"
  using distinct_card[OF distinct_fv_tra, of "Exists \<alpha>"] by (simp add: fv_tra_Exists_shift)

lemma wf_exists_existsi:
  "wf_exists \<pi> \<alpha> attrs bufs \<longleftrightarrow> wf_existsi (wm \<pi> \<alpha>) (oooverdicts \<pi> (Exists \<alpha>)) \<alpha> attrs bufs"
  by (auto simp: wf_exists_def wf_existsi_def oooverdicts_Exists)

lemma fun_upd_1: "(f :: 1 \<Rightarrow> 'b)(k := y) = (\<lambda>_. y)"
  by (simp add: fun_eq_iff all_1)

lemma step_comp_op_1:
  "step (comp_op (\<lambda>k::1. N) (exists_op attrs bufs)) input =
   (fst (steps (exists_op attrs bufs) (map (oi 0) (fst (step N input)))),
    comp_op (\<lambda>k. snd (step N input))
            (snd (steps (exists_op attrs bufs) (map (oi 0) (fst (step N input))))))"
  by (cases input) (simp_all add: fun_upd_1 enum_1  steps_Cons Let_def split_beta)

lemma ooomon_correct: "wf_state \<pi> M \<phi> \<Longrightarrow> extend_pinput input \<pi> = Some \<pi>' \<Longrightarrow> step M input = (out, M') \<Longrightarrow> 
  wf_state \<pi>' M' \<phi> \<and>
  valid_outputs (wm \<pi> \<phi>) (card (FV_tra \<phi>)) out \<and>
  {(v, i). Val i v \<in> set out} = oooverdicts \<pi>' \<phi> - oooverdicts \<pi> \<phi> \<and>
  valid_Adv {i. Adv i \<in> set out} (wm \<pi> \<phi>) (wm \<pi>' \<phi>)"
proof (induct \<pi> M \<phi> arbitrary: input \<pi>' out M' rule: wf_state.induct)
  case (wf_Pred M_Pred pred terms \<pi>)
  then show ?case
    apply (cases input)
      apply (auto simp: oooverdicts_def extend_pinput_Val_wm_pred extend_pinput_TS_wm_pred extend_pinput_Adv_wm_pred
        extend_pinput_Adv_same extend_pinput_Val_wm_pred_le extend_pinput_Adv_wm_pred_le
        extend_pinput_Val_ooo\<Gamma> extend_pinput_Adv_ooo\<Gamma> extend_pinput_TS_ooo\<Gamma>
        simp del: fv_tra_simps
        split: if_splits option.splits intro!: wf_state.wf_Pred)
    subgoal for v i
      apply (drule match_NoneD)
       apply fastforce
      apply auto
      apply metis
      done
    subgoal for i v f
      apply (drule match_SomeD)
       apply (auto intro!: exI[of _ f])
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
      subgoal for t x
        by (cases t; force)
      done
    subgoal for f f' i
      apply (drule spec[of _ f'])
      apply (auto simp del: fv_tra_simps)
      apply (drule match_SomeD)
       apply (auto simp del: fv_tra_simps)
      apply (erule notE)
      apply (rule map_cong)
       apply (auto simp add: fv_tra_def sane_remdups_def)
      subgoal for x t
        by (cases t; force)
      done
    done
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
    using wf_Join(8)
    unfolding out_M'_def out_M''_def wf_Join(1)
    by (cases input) (auto simp add: steps_Cons steps_append enum_2' out_\<beta>_def out_\<alpha>_def)

  have *: "oooverdicts \<pi> \<alpha> \<union> {(v, i). output.Val i v \<in> set out_\<alpha>} = oooverdicts \<pi>' \<alpha>"
    "oooverdicts \<pi> \<beta> \<union> {(v, i). output.Val i v \<in> set out_\<beta>} = oooverdicts \<pi>' \<beta>"
    using out wf_Join(7) by (auto dest: extend_pinput_oooverdicts)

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
        apply (metis extend_pinput_wm wf_Join(7))
       apply (rule adv)
     apply (metis extend_pinput_wm wf_Join(7))
    apply (rule wf_joinI)
    apply (simp add: Max_insert_Adv_eq[OF adv(1) extend_pinput_wm[OF wf_Join(7)], symmetric]
      Max_insert_Adv_eq[OF adv(2) extend_pinput_wm[OF wf_Join(7)], symmetric])
    done

  then obtain f'' bufs'' where
    join_op: "snd out_M'' = join_op f'' attrs bufs''" and
    wf_join: "wf_join \<pi>' \<alpha> \<beta> f'' attrs bufs''"
    by blast

  have "wf_state \<pi>' M_Join' (Join \<alpha> \<beta>)"
    using wf_Join(8) unfolding wf_Join(1) comp_op.sel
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
  have "distinct (attrs 1)" "set (attrs 1) = FV_tra \<alpha>" "set (attrs 2) = FV_tra \<beta>"
    using attrs_alt by auto
  then have "valid_outputs (wm \<pi> (Join \<alpha> \<beta>)) (card (FV_tra (Join \<alpha> \<beta>))) out"
    using wf_Join(6)[THEN wf_joini_init, THEN join_op_steps[where ?is="map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>"], of out "snd out_M''", THEN conjunct1]
    unfolding out_alt out_M'_def out_M''_def
    by (auto simp: valid_inputs_append[OF inp] steps_append split_beta
      length_sane_union)

  moreover
  have "{(v, i). output.Val i v \<in> set out} =
      JOIN attrs {(v, i). Val i v  \<in> set out_\<alpha>} (oooverdicts \<pi> \<beta>) \<union>
      JOIN attrs (oooverdicts \<pi> \<alpha>) {(v, i). Val i v \<in> set out_\<beta>} \<union>
      JOIN attrs {(v, i). Val i v  \<in> set out_\<alpha>} {(v, i). Val i v  \<in> set out_\<beta>}"
    unfolding out_alt out_M'_def out_M''_def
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
    apply auto
    done

  then have "{(v, i). Val i v \<in> set out} = oooverdicts \<pi>' (Join \<alpha> \<beta>) - oooverdicts \<pi> (Join \<alpha> \<beta>)"
    unfolding out out_alt oooverdicts_Join attrs_alt
    apply (elim trans)
    apply (subst (1 2) JOIN_DiffL)
    using attrs_alt oooverdicts_def apply force
    using attrs_alt oooverdicts_def apply force
    using attrs_alt apply force
    apply (subst (1 2 3) JOIN_DiffR)
    using attrs_alt oooverdicts_def apply force
    using attrs_alt oooverdicts_def apply force
    using attrs_alt apply force
    apply (auto simp: *[symmetric])
    done

  moreover
  have "valid_Adv {i. Adv i \<in> set out} (wm \<pi> (Join \<alpha> \<beta>)) (wm \<pi>' (Join \<alpha> \<beta>))"
    using adv unfolding out_alt out_M'_def out_M''_def
    using wf_Join(6)[THEN wf_joini_init, THEN join_op_steps[where ?is="map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>"],
      THEN conjunct2, THEN conjunct2, THEN conjunct2]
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
    apply (auto simp add: Max_insert_Adv_eq[OF adv(1) extend_pinput_wm[OF wf_Join(7)], symmetric]
      Max_insert_Adv_eq[OF adv(2) extend_pinput_wm[OF wf_Join(7)], symmetric])
    done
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

   have notin_iff: "\<And>x i S. (\<forall>w. (w,i) \<in> S \<longrightarrow> w \<noteq> x) = ((x,i) \<notin> S)" by auto

   have wm\<beta>_le: "\<And>tp. wm \<pi>' \<beta> \<le> tp \<Longrightarrow> wm \<pi> \<beta> \<le> tp"
    by (meson extend_pinput_wm[OF wf_AntiJoin(7)] order_trans)

   have "\<exists>f'' bufs''. snd out_M'' = antijoin_op f'' proj bufs'' \<and>
      wf_antijoin \<pi>' \<alpha> \<beta> f'' proj attrs bufs''"
    unfolding out_M'_def out_M''_def
    using wf_AntiJoin(6)[THEN wf_antijoin_init, THEN antijoin_op_steps[where ?is="map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>"]]
    apply (simp add: steps_append split_beta *)
    apply (drule meta_spec)
    apply (drule meta_mp)
    subgoal
      using valid wf_AntiJoin(6)
      apply (intro valid_inputs_append)
      apply (erule valid_outputs_valid_inputs; simp add: wf_antijoin_def)
       apply (erule valid_outputs_valid_inputs; simp add: wf_antijoin_def)
      apply simp
      done
    apply (drule meta_mp)
     apply (rule refl)
    apply (erule conjE exE)+
    apply (rule exI conjI)+
     apply assumption
      apply (simp add: wf_antijoin_def wf_antijoini_def ANTIJOIN_def
      Max_insert_Adv_eq[OF adv(1) extend_pinput_wm[OF wf_AntiJoin(7)]]
      Max_insert_Adv_eq[OF adv(2) extend_pinput_wm[OF wf_AntiJoin(7)]]
      * split: if_splits
      del: ANTIJOIN_Un1 ANTIJOIN_Un2)
    apply (rule set_eqI, clarsimp simp: ANTIJOIN_def notin_iff split: if_splits)
    using wm\<beta>_le by (auto simp: *[symmetric])

  then obtain f'' bufs'' where
    antijoin_op_eq: "snd out_M'' = antijoin_op f'' proj bufs''" and
    wf_antijoin: "wf_antijoin \<pi>' \<alpha> \<beta> f'' proj attrs bufs''"
    by blast

    have "wf_state \<pi>' M_AntiJoin' (AntiJoin \<alpha> \<beta>)"
    using wf_AntiJoin(8) unfolding wf_AntiJoin(1) comp_op.sel
    apply (simp add: enum_2' out_\<alpha>_def[symmetric] M_\<alpha>'_def[symmetric] out_\<beta>_def[symmetric] M_\<beta>'_def[symmetric])
    apply (drule conjunct2)
    apply hypsubst_thin
       apply (rule wf_state.wf_AntiJoin[OF _ wf wf_antijoin])
     apply (rule arg_cong2[where f = comp_op])
      apply (use exhaust_2' in \<open>auto simp: fun_eq_iff\<close>) []
    apply (cases input)
    by (use antijoin_op_eq in \<open>auto simp: out_M''_def out_M'_def steps_Cons\<close>)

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
    unfolding out_alt out_M'_def out_M''_def
    using wf_AntiJoin(6)[THEN wf_antijoini_init,
            THEN antijoin_op_steps[where ?is="map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>"]]
    apply (simp add: steps_append split_beta *)
    apply (drule meta_spec, drule meta_mp)
    subgoal
      using valid wf_AntiJoin(6) by (intro valid_inputs_append)
        (auto elim!: valid_outputs_valid_inputs simp: wf_antijoin_def)
    apply (drule meta_mp, rule refl)
    apply (simp add: Max_insert_Adv_eq[OF adv(1) extend_pinput_wm[OF wf_AntiJoin(7)]]
      Max_insert_Adv_eq[OF adv(2) extend_pinput_wm[OF wf_AntiJoin(7)]]
      oooverdicts_AntiJoin[OF fv_sub])
        apply (rule set_eqI, clarsimp simp: ANTIJOIN_def notin_iff proj_eq split: if_splits)
    using out(2) wm\<beta>_le
    by (auto simp: *[symmetric])

  moreover
  have "valid_Adv {i. Adv i \<in> set out} (wm \<pi> (AntiJoin \<alpha> \<beta>)) (wm \<pi>' (AntiJoin \<alpha> \<beta>))"
    using adv unfolding out_alt out_M'_def out_M''_def
    using wf_AntiJoin(6)[THEN wf_antijoini_init, THEN antijoin_op_steps[where ?is="map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>"],
      THEN conjunct2, THEN conjunct2, THEN conjunct2]
    apply (simp add: steps_append split_beta *)
    apply (drule meta_spec)
    apply (drule meta_mp)
    subgoal
      using valid wf_AntiJoin(6)
      apply (intro valid_inputs_append)
      apply (erule valid_outputs_valid_inputs; simp add: wf_antijoin_def)
       apply (erule valid_outputs_valid_inputs; simp add: wf_antijoin_def)
      apply simp
      done
    apply (drule meta_mp)
     apply (rule refl)
    by (auto simp add: Max_insert_Adv_eq[OF adv(1) extend_pinput_wm[OF wf_AntiJoin(7)], symmetric]
      Max_insert_Adv_eq[OF adv(2) extend_pinput_wm[OF wf_AntiJoin(7)], symmetric])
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

  have "\<exists>f'' X''. snd out_M'' = union_op f'' attrs X'' \<and>
      wf_union \<pi>' \<alpha> \<beta> f'' attrs X''"
    unfolding out_M'_def out_M''_def
    using wf_Union(6)[THEN wf_unioni_init, THEN union_op_steps[where ?is="map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>"]] wf_Union(7)
    apply (simp add: steps_append split_beta *)
    apply (drule meta_spec)
    apply (drule meta_mp)
    subgoal
      using valid wf_Union(6)
      unfolding wf_union_def
      apply (intro valid_inputs_append)
      apply (erule valid_outputs_valid_inputs; simp add: wf_union_def)
       apply (erule valid_outputs_valid_inputs; simp add: wf_union_def)
      apply simp
      done

    apply (drule meta_mp)
     apply (rule refl)
    apply (erule conjE exE)+
    subgoal for f' X'
      apply auto
      apply (rule exI conjI)+
       apply auto      
      unfolding wf_unioni_def wf_union_def
      apply auto
      subgoal
        by (metis Max_insert_Adv_eq adv(1) extend_pinput_wm)
      subgoal
        by (metis Max_insert_Adv_eq adv(2) extend_pinput_wm)
      subgoal
        unfolding UNION_def
        by (smt (verit, ccfv_threshold) "*"(1,2) Un_iff map_prod_imageI prod_fun_imageE)
      subgoal
        by (metis Max_insert_Adv_eq adv(1,2) extend_pinput_wm)
      subgoal
        unfolding UNION_def
        by (smt (verit, ccfv_threshold) "*"(1,2) Un_iff map_prod_imageI prod_fun_imageE)
      subgoal
        by (metis Max_insert_Adv_eq adv(1,2) extend_pinput_wm)
      subgoal
        unfolding UNION_def
        by (smt (verit, ccfv_threshold) "*"(1,2) Un_iff map_prod_imageI prod_fun_imageE)
      subgoal
        by (metis Max_insert_Adv_eq adv(1,2) extend_pinput_wm)
      done
    done

  then obtain f'' X'' where
    union_op: "snd out_M'' = union_op f'' attrs X''" and
    wf_union: "wf_union \<pi>' \<alpha> \<beta> f'' attrs X''"
    by blast

  have "wf_state \<pi>' M_Union' (Union \<alpha> \<beta>)"
    using wf_Union(8) unfolding wf_Union(1) comp_op.sel
    apply (simp add: enum_2' out_\<alpha>_def[symmetric] M_\<alpha>'_def[symmetric] out_\<beta>_def[symmetric] M_\<beta>'_def[symmetric])
    apply (drule conjunct2)
    apply hypsubst_thin
    apply (rule wf_state.wf_Union[OF _ wf wf_union])
     apply (rule arg_cong2[where f = comp_op])
     apply (use exhaust_2' in \<open>auto simp: fun_eq_iff\<close>) []
    apply (cases input)
    apply (use union_op in \<open>auto simp: out_M''_def out_M'_def steps_Cons\<close>)
    done

  moreover
  have "distinct (attrs 1)" "FV_tra \<alpha> = set (attrs 1)" "FV_tra \<beta> = set (attrs 2)"
    using attrs_alt by auto
  then have "valid_outputs (wm \<pi> (Union \<alpha> \<beta>)) (card (FV_tra (Union \<alpha> \<beta>))) out"
    using wf_Union(6)[THEN wf_unioni_init, THEN union_op_steps[where ?is="map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>"], of out "snd out_M''", THEN conjunct1]
    FV_tra[symmetric] unfolding out_alt out_M'_def out_M''_def
    by (auto simp: valid_inputs_append[OF inp] steps_append split_beta
      distinct_card)

  moreover
  have "{(v, i). output.Val i v \<in> set out} =
    UNION attrs {(v, i). Val i v  \<in> set out_\<alpha>} {(v, i). Val i v  \<in> set out_\<beta>} - UNION attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
    unfolding out_alt out_M'_def out_M''_def 
    using wf_Union(6)[THEN wf_unioni_init, THEN union_op_steps[where ?is="map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>"]]
    apply (simp add: steps_append split_beta *)
    apply (drule meta_spec)
    apply (drule meta_mp)
    subgoal
      using valid wf_Union(6)
      apply (intro valid_inputs_append)
      apply (erule valid_outputs_valid_inputs; simp add: wf_union_def)
       apply (erule valid_outputs_valid_inputs; simp add: wf_union_def)
      apply simp
      done
    apply (drule meta_mp)
     apply (rule refl)
    apply (erule conjE exE)+
    apply auto
    done
  then have "{(v, i). Val i v \<in> set out} = oooverdicts \<pi>' (Union \<alpha> \<beta>) - oooverdicts \<pi> (Union \<alpha> \<beta>)"
    unfolding out out_alt
    apply (subst (1 2) oooverdicts_Union)
     apply (rule FV_tra)
    apply (auto simp: UNION_def attrs_alt)
    done

  moreover

  have "valid_Adv {i. Adv i \<in> set out} (wm \<pi> (Union \<alpha> \<beta>)) (wm \<pi>' (Union \<alpha> \<beta>))"
    using adv unfolding out_alt out_M'_def out_M''_def
    using wf_Union(6)[THEN wf_unioni_init, THEN union_op_steps[where ?is="map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>"],
      THEN conjunct2, THEN conjunct2, THEN conjunct2]
    apply (simp add: steps_append split_beta *)
    apply (drule meta_spec)
    apply (drule meta_mp)
    subgoal
      using valid wf_Union(6)
      apply (intro valid_inputs_append)
      apply (erule valid_outputs_valid_inputs; simp add: wf_union_def)
       apply (erule valid_outputs_valid_inputs; simp add: wf_union_def)
      apply simp
      done
    apply (drule meta_mp)
     apply (rule refl)
    apply (auto simp add: Max_insert_Adv_eq[OF adv(1) extend_pinput_wm[OF wf_Union(7)], symmetric]
      Max_insert_Adv_eq[OF adv(2) extend_pinput_wm[OF wf_Union(7)], symmetric])
    done
  
  ultimately show "?case"
    by blast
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
    unfolding wf_since_def by (auto simp: fun_eq_iff dest!: not1_2_eq_2)

    have out_alt: "out = fst out_M' @ fst out_M'' @ fst out_M'''"
      unfolding out_M'_def out_M''_def out_M'''_def wf_Since(1)
      using wf_Since(8)
      apply (cases input) 
        apply(auto simp add: steps_Cons steps_append enum_2' out_\<beta>_def out_\<alpha>_def)
      subgoal for k i v
        
      sorry
    sorry
      

    have *: "oooverdicts \<pi> \<alpha> \<union> {(v, i). output.Val i v \<in> set out_\<alpha>} = oooverdicts \<pi>' \<alpha>"
        "oooverdicts \<pi> \<beta> \<union> {(v, i). output.Val i v \<in> set out_\<beta>} = oooverdicts \<pi>' \<beta>"
      using out wf_Since(7) by (auto dest: extend_pinput_oooverdicts)

    have "\<exists>f'' obs'' back_index'' sats_seqs''. 
      snd out_M''' = since_op f'' proj I obs'' attrs back_index'' sats_seqs'' \<and> 
      wf_since \<pi>' \<alpha> \<beta> f'' proj I obs'' attrs back_index'' sats_seqs''"
      unfolding out_M'_def out_M''_def
    using wf_Since(6)[THEN wf_sincei_init, THEN since_op_steps[where ?is="map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>"]] wf_Since(7)
    apply (simp add: steps_append split_beta *)
    apply (drule meta_spec)
    apply (drule meta_mp)
    subgoal
      using valid wf_Since(6)
      unfolding wf_union_def
      apply (intro valid_inputs_append)
      apply (erule valid_outputs_valid_inputs; simp add: wf_since_def)
       apply (erule valid_outputs_valid_inputs; simp add: wf_since_def)
      apply simp
      done

    apply (drule meta_mp)
     apply (rule refl)
    apply (erule conjE exE)+
    subgoal for f' back_index' sats_seqs'
      apply auto
      apply (rule exI conjI)+
      sorry
    done

    then obtain f'' obs'' back_index'' sats_seqs'' where
    since_op: "snd out_M''' = since_op f'' proj I obs'' attrs back_index'' sats_seqs''" and
    wf_since: "wf_since \<pi>' \<alpha> \<beta> f'' proj I obs'' attrs back_index'' sats_seqs''"
      by blast

    have "wf_state \<pi>' M_Since' (Since \<alpha> I \<beta>)"
      using wf_Since(8) unfolding wf_Since(1) comp_op.sel
    apply (simp add: enum_2' out_\<alpha>_def[symmetric] M_\<alpha>'_def[symmetric] out_\<beta>_def[symmetric] M_\<beta>'_def[symmetric])
    apply (drule conjunct2)
    apply hypsubst_thin
    apply (rule wf_state.wf_Since[OF _ wf wf_since])
    apply (rule arg_cong2[where f = comp_op])
    apply (use exhaust_2' in \<open>auto simp: fun_eq_iff\<close>) []
    apply (cases input)
    apply (use since_op in \<open>auto simp: out_M'''_def out_M''_def out_M'_def steps_Cons\<close>)
    done

    moreover have "valid_outputs (wm \<pi> (Since \<alpha> I \<beta>))
        (card (FV_tra (Since \<alpha> I \<beta>))) out" sorry

    moreover have "{(v, i). output.Val i v \<in> set out} =
       oooverdicts \<pi>' (Since \<alpha> I \<beta>) - oooverdicts \<pi> (Since \<alpha> I \<beta>)" 
      unfolding out out_alt out_M'_def out_M''_def out_M'''_def
      sorry
      

    moreover have "valid_Adv {i. output.Adv i \<in> set out} (wm \<pi> (Since \<alpha> I \<beta>))
        (wm \<pi>' (Since \<alpha> I \<beta>))" 
      using adv unfolding out_alt out_M'_def out_M''_def out_M'''_def
      using wf_Since(6)[THEN wf_sincei_init, THEN since_op_steps[where ?is="(ii input) @ map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>"],
        THEN conjunct2, THEN conjunct2, THEN conjunct2]
      apply (simp add: steps_append split_beta *)
      apply (drule meta_spec)
      apply (drule meta_mp)
      subgoal
        using valid wf_Since(6)
        apply (intro valid_inputs_append)
        subgoal 
          apply (cases input)
            apply auto
          subgoal for tp ts
            sorry
          sorry
        apply (erule valid_outputs_valid_inputs; simp add: wf_since_def)
         apply (erule valid_outputs_valid_inputs; simp add: wf_since_def)
         apply simp
        apply auto
           apply (cases input)
             apply simp
            apply simp
           apply auto
        subgoal sorry
        subgoal sorry
         apply (cases input)
           apply simp
          apply simp
         apply auto
        subgoal 
          sorry
        apply (cases input)
          apply simp
         apply simp
        apply auto
          sorry
        
      apply (auto simp add: 
          Max_insert_Adv_eq[OF adv(1) extend_pinput_wm[OF wf_Since(7)], symmetric]
        Max_insert_Adv_eq[OF adv(2) extend_pinput_wm[OF wf_Since(7)], symmetric])
      sorry
  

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
     apply (simp_all add: step_comp_op_1)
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
      apply (simp add: out_eq card_FV_tra_Exists attrs)
      by (metis fv_tra_Exists_shift fv_tra_def fvi_tra_Suc length_fv_tra
          length_map set_fvi_tra shift_fvs_def)
    show "{(v, i). Val i v \<in> set out} = oooverdicts \<pi>' (Exists \<alpha>) - oooverdicts \<pi> (Exists \<alpha>)"
      using val_set union_eq by (auto simp: out_eq)
    show "valid_Adv {i. Adv i \<in> set out} (wm \<pi> (Exists \<alpha>)) (wm \<pi>' (Exists \<alpha>))"
      using adv_out Max_eq by (simp add: out_eq)
  qed
qed


lemma wm_pred_oooempty[simp]: "wm_pred oooempty = 0"
  by transfer auto

lemma wm_oooempty[simp]: "wm oooempty \<alpha> = 0"
  by (metis le_zero_eq wm_pred_oooempty wm_wm_pred)

lemma ooomon_oooempty: "\<not> ooomon oooempty v i \<alpha>"
  by (induct \<alpha> arbitrary: v i) auto

lemma oooverdicts_oooempty[simp]: "oooverdicts oooempty \<alpha> = {}"
  unfolding oooverdicts_def
  by (auto simp: ooomon_oooempty)

lemma UNION_emptyR[simp]: "UNION attrs A {} = A"
  by (auto simp: UNION_def)

lemma "wf_tra \<alpha> \<Longrightarrow> wf_state oooempty (build \<alpha>) \<alpha>"
proof (induct \<alpha> rule: wf_tra.induct)
  case (1 r ts)
  then show ?case
    by (auto intro!: wf_state.wf_Pred)
next
  case (2 \<alpha> x t)
  then show ?case sorry
next
  case (3 \<alpha> neg t1 t2)
  then show ?case sorry
next
  case (4 \<alpha> \<beta>)
  then show ?case
    by (auto intro!: wf_state.wf_Union simp: wf_union_def)
next
  case (5 \<alpha> \<beta>)
  then show ?case
    by (auto intro!: wf_state.wf_Join simp: wf_join_def)
next
  case (6 \<alpha> \<beta>)
  then show ?case
    apply auto
  apply (rule wf_state.wf_AntiJoin[where attrs = "\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>"])
     apply simp                     
    apply assumption               
     apply assumption  
    apply (auto simp: wf_antijoin_def)
    by (simp add: ANTIJOIN_def)
next
  case (7 \<alpha>)
  then show ?case by (auto intro!: wf_state.wf_Exists simp: wf_exists_def EXISTS_def)
next  
  case (8 \<alpha> I \<beta>)
  then show ?case sorry
next
  case (9 \<alpha> I \<beta>)
  then show ?case sorry
qed

(* (p(x,y,z) OR q(x,y,x,z,5)) OR (p(x,z,y) OR p(y,x,z))*)
definition ex1 :: "tra" where
  (*"ex1 = Union (Pred STR ''p'' [Formula.Var 0, Formula.Var 1, Formula.Var 2])
      (Pred STR ''q'' [Formula.Var 0, Formula.Var 1, Formula.Var 0, Formula.Var 2, Formula.Const (EInt 5)])"*)
  "ex1 = Union (Union (Pred STR ''p'' [Formula.Var 0, Formula.Var 1, Formula.Var 2])
      (Pred STR ''q'' [Formula.Var 0, Formula.Var 1, Formula.Var 0, Formula.Var 2, Formula.Const (EInt 5)]))
    (Union (Pred STR ''p'' [Formula.Var 0, Formula.Var 2, Formula.Var 1])
      (Pred STR ''p'' [Formula.Var 1, Formula.Var 0, Formula.Var 2]))"
  

value "(build ex1)"
        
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
  "simple_since_overlap = Since (Pred STR ''a'' [Formula.Var 0] ) (interval 0 5) (Pred STR ''b'' [Formula.Var 0, Formula.Var 1])"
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
 pinput.Val STR ''a'' 3 (map EInt [4]),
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

end
