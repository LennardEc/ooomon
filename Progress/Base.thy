theory Base
  imports
    "MFODL_Monitor_Optimized.Monitor"
    RefinedCore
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

lift_definition wm_pred :: "'a oootrace \<Rightarrow> nat" is "\<lambda>(complete, _). length complete" .
lift_definition ooolength :: "'a oootrace \<Rightarrow> nat" is
  "\<lambda>(complete, incomplete). length complete + length incomplete" .
lift_definition ooocomplete :: "'a oootrace \<Rightarrow> ('a set \<times> nat) list" is "fst" .
lift_definition oooincomplete :: "'a oootrace \<Rightarrow> ('a set \<times> nat option) list" is "snd" .
lift_definition oooempty :: "'a oootrace" is "([], [])" by auto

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
proof (cases b)
  case (enat n)
  from this show ?thesis
    by (auto simp add: enat_sub_def max_def min_def)
next
  case infinity
  from this show ?thesis
    unfolding enat_sub_def
    by auto
qed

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
  | Equality Formula.trm Formula.trm
  | Union tra tra
  | Join tra tra
  | AntiJoin tra tra
  | Exists tra
  | Next \<I> tra
  | Prev \<I> tra
  | Since tra \<I> tra
  | Until tra \<I> tra
  | NegSince tra \<I> tra
  | NegUntil tra \<I> tra

fun mfotl_of_tra where
  "mfotl_of_tra (Pred r ts) = Formula.Pred r ts"
| "mfotl_of_tra (ExtendEq \<alpha> x t) = Formula.And (mfotl_of_tra \<alpha>) (Formula.Eq (Formula.Var x) t)"
| "mfotl_of_tra (FilterEq \<alpha> neg t1 t2) = Formula.And (mfotl_of_tra \<alpha>) ((if neg then Formula.Neg else id) (Formula.Eq t1 t2))"
| "mfotl_of_tra (Equality t1 t2) = (Formula.Eq t1 t2)"
| "mfotl_of_tra (Union \<alpha> \<beta>) = Formula.Or (mfotl_of_tra \<alpha>) (mfotl_of_tra \<beta>)"
| "mfotl_of_tra (Join \<alpha> \<beta>) = Formula.And (mfotl_of_tra \<alpha>) (mfotl_of_tra \<beta>)"
| "mfotl_of_tra (AntiJoin \<alpha> \<beta>) = Formula.And (mfotl_of_tra \<alpha>) (Formula.Neg (mfotl_of_tra \<beta>))"
| "mfotl_of_tra (Exists \<alpha>) = Formula.Exists (mfotl_of_tra \<alpha>)"
| "mfotl_of_tra (Next I \<beta>) = Formula.Next I (mfotl_of_tra \<beta>)"
| "mfotl_of_tra (Prev I \<beta>) = Formula.Prev I (mfotl_of_tra \<beta>)"
| "mfotl_of_tra (Since \<alpha> I \<beta>) = Formula.Since (mfotl_of_tra \<alpha>) I (mfotl_of_tra \<beta>)"
| "mfotl_of_tra (Until \<alpha> I \<beta>) = Formula.Until (mfotl_of_tra \<alpha>) I (mfotl_of_tra \<beta>)"
| "mfotl_of_tra (NegSince \<alpha> I \<beta>) = Formula.Since (Formula.Neg (mfotl_of_tra \<alpha>)) I (mfotl_of_tra \<beta>)"
| "mfotl_of_tra (NegUntil \<alpha> I \<beta>) = Formula.Until (Formula.Neg (mfotl_of_tra \<alpha>)) I (mfotl_of_tra \<beta>)"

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
| "fvi_tra i (Equality t1 t2) = sane_union (fvi_trm i t1) (fvi_trm i t2)"
| "fvi_tra i (Union \<alpha> \<beta>) = sane_union (fvi_tra i \<alpha>) (fvi_tra i \<beta>)"
| "fvi_tra i (Join \<alpha> \<beta>) = sane_union (fvi_tra i \<alpha>) (fvi_tra i \<beta>)"
| "fvi_tra i (AntiJoin \<alpha> \<beta>) = sane_union (fvi_tra i \<alpha>) (fvi_tra i \<beta>)"
| "fvi_tra i (Exists \<alpha>) = fvi_tra (i + 1) \<alpha>"
| "fvi_tra i (Next I \<beta>) = (fvi_tra i \<beta>)"
| "fvi_tra i (Prev I \<beta>) = (fvi_tra i \<beta>)"
| "fvi_tra i (Since \<alpha> I \<beta>) = sane_union (fvi_tra i \<alpha>) (fvi_tra i \<beta>)"
| "fvi_tra i (Until \<alpha> I \<beta>) = sane_union (fvi_tra i \<alpha>) (fvi_tra i \<beta>)"
| "fvi_tra i (NegSince \<alpha> I \<beta>) = sane_union (fvi_tra i \<alpha>) (fvi_tra i \<beta>)"
| "fvi_tra i (NegUntil \<alpha> I \<beta>) = sane_union (fvi_tra i \<alpha>) (fvi_tra i \<beta>)"

lemma distinct_fvi_trm[simp]: "distinct (fvi_trm b t)"
  by (induct t) auto

lemma distinct_fvi_tra[simp]: "distinct (fvi_tra i \<alpha>)"
  by (induct \<alpha> arbitrary: i) (auto simp: sane_remdups_def)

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
  "fv_tra (NegSince \<alpha> I \<beta>) = sane_union (fv_tra \<alpha>) (fv_tra \<beta>)"
  "fv_tra (NegUntil \<alpha> I \<beta>) = sane_union (fv_tra \<alpha>) (fv_tra \<beta>)"
  by (auto simp: fv_tra_def fv_trm_list_def)

lemma set_fv_trm_list[simp]: "set (fv_trm_list t) = fv_trm t"
  by (induct t) (auto simp: fv_trm_list_def)

fun wf_tra where
  "wf_tra (Pred r ts) = (\<forall>t \<in> set ts. Formula.is_Const t \<or> Formula.is_Var t)"
| "wf_tra (ExtendEq \<alpha> x t) = (wf_tra \<alpha> \<and> Formula.fv_trm t \<subseteq> FV_tra \<alpha>)"
| "wf_tra (FilterEq \<alpha> neg t1 t2) = (wf_tra \<alpha> \<and> Formula.fv_trm t1 \<subseteq> FV_tra \<alpha> \<and> Formula.fv_trm t2 \<subseteq> FV_tra \<alpha>)"
| "wf_tra (Equality t1 t2) = ((Formula.is_Const t1 \<and> Formula.is_Const t2) \<or> ((Formula.is_Var t1 \<or> Formula.is_Var t2) \<and> (Formula.is_Const t1 \<or> Formula.is_Const t2)))"
| "wf_tra (Union \<alpha> \<beta>) = (wf_tra \<alpha> \<and> wf_tra \<beta> \<and> FV_tra \<alpha> = FV_tra \<beta>)"
| "wf_tra (Join \<alpha> \<beta>) = (wf_tra \<alpha> \<and> wf_tra \<beta>)"
| "wf_tra (AntiJoin \<alpha> \<beta>) = (wf_tra \<alpha> \<and> wf_tra \<beta> \<and> FV_tra \<beta> \<subseteq> FV_tra \<alpha>)"
| "wf_tra (Exists \<alpha>) = wf_tra \<alpha>"
| "wf_tra (Next I \<beta>) = wf_tra \<beta>"
| "wf_tra (Prev I \<beta>) = wf_tra \<beta>"
| "wf_tra (Since \<alpha> I \<beta>) = (wf_tra \<alpha> \<and> wf_tra \<beta> \<and> FV_tra \<alpha> \<subseteq> FV_tra \<beta>)"
| "wf_tra (Until \<alpha> I \<beta>) = (wf_tra \<alpha> \<and> wf_tra \<beta> \<and> FV_tra \<alpha> \<subseteq> FV_tra \<beta>)"
| "wf_tra (NegSince \<alpha> I \<beta>) = (wf_tra \<alpha> \<and> wf_tra \<beta> \<and> FV_tra \<alpha> \<subseteq> FV_tra \<beta>)"
| "wf_tra (NegUntil \<alpha> I \<beta>) = (wf_tra \<alpha> \<and> wf_tra \<beta> \<and> FV_tra \<alpha> \<subseteq> FV_tra \<beta>)"

lemma set_fvi_trm[simp]: "set (fvi_trm i t) = Formula.fvi_trm i t"
  by (induct t) (auto simp: sane_union_def)

lemma set_fvi_tra[simp]: "set (fvi_tra i \<alpha>) = Formula.fvi i (mfotl_of_tra \<alpha>)"
  by (induct \<alpha> arbitrary: i) (auto simp: sane_remdups_def sane_union_def)

lemma set_fv_tra[simp]: "set (fv_tra \<alpha>) = Formula.fv (mfotl_of_tra \<alpha>)"
  unfolding fv_tra_def by simp

definition "ooosat \<sigma> v i \<alpha> = Formula.sat \<sigma> Map.empty v i (mfotl_of_tra \<alpha>)"

primrec wm where
  "wm \<pi> (Pred _ _) = wm_pred \<pi>"
| "wm \<pi> (ExtendEq \<alpha> _ _) = wm \<pi> \<alpha>"
| "wm \<pi> (FilterEq \<alpha> _ _ _) = wm \<pi> \<alpha>"
| "wm \<pi> (Equality _ _) = wm_pred \<pi>"
| "wm \<pi> (Union \<alpha> \<beta>) = min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)"
| "wm \<pi> (Join \<alpha> \<beta>) = min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)"
| "wm \<pi> (AntiJoin \<alpha> \<beta>) = min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)"
| "wm \<pi> (Exists \<alpha>) = wm \<pi> \<alpha>"
| "wm \<pi> (Prev I \<beta>) = wm \<pi> \<beta>"
| "wm \<pi> (Next I \<beta>) = (wm \<pi> \<beta>) - 1"
| "wm \<pi> (Since \<alpha> I \<beta>) = min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)"
| "wm \<pi> (Until \<alpha> I \<beta>) = Inf { i. \<forall>k. k < wm_pred \<pi> \<and> k < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>) \<longrightarrow> oooupper \<pi> i + right I \<ge> the (ooo\<tau> \<pi> k)}"
| "wm \<pi> (NegSince \<alpha> I \<beta>) = min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)"
| "wm \<pi> (NegUntil \<alpha> I \<beta>) = Inf { i. \<forall>k. k < wm_pred \<pi> \<and> k < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>) \<longrightarrow> oooupper \<pi> i + right I \<ge> the (ooo\<tau> \<pi> k)}"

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

lemma ooo\<tau>_Some_mono:
  assumes "ooo\<tau> \<pi> i = Some \<tau>1" and "ooo\<tau> \<pi> j = Some \<tau>2" and "i \<le> j"
  shows "\<tau>1 \<le> \<tau>2"
  using assms
proof (transfer fixing: i j, goal_cases)
  case (1 \<pi> \<tau>1 \<tau>2)
  obtain c d where cd: "\<pi> = (c, d)" by fastforce
  from 1(1) cd have S: "sorted (map snd c @ map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) d))" by simp
  from 1(2) cd have hi: "(if i < length c then Some (snd (c ! i)) else if i - length c < length d then snd (d ! (i - length c)) else None) = Some \<tau>1" by (smt (verit, ccfv_SIG) case_prod_conv)
  from 1(3) cd have hj: "(if j < length c then Some (snd (c ! j)) else if j - length c < length d then snd (d ! (j - length c)) else None) = Some \<tau>2" by (smt (verit, del_insts) case_prod_conv)
  from 1(4) have ij: "i \<le> j" .
  show ?case
  proof (cases "j < length c")
    case True
    with ij have iw: "i < length c" by simp
    from hi iw have t1: "snd (c ! i) = \<tau>1" by simp
    from hj True have t2: "snd (c ! j) = \<tau>2" by simp
    from S have "sorted (map snd c)" by (simp add: sorted_append)
    with iw True ij t1 t2 show ?thesis by (metis length_map nth_map sorted_nth_mono)
  next
    case False
    with hj have jd: "j - length c < length d" and jt: "snd (d ! (j - length c)) = Some \<tau>2"
      by (auto split: if_splits)
    show ?thesis
    proof (cases "i < length c")
      case True
      from hi True have t1: "snd (c ! i) = \<tau>1" by simp
      have m1: "\<tau>1 \<in> set (map snd c)" using t1 True by (metis length_map nth_map nth_mem)
      have "d ! (j - length c) \<in> set (filter (\<lambda>x. snd x \<noteq> None) d)"
        using jd jt by (auto simp: in_set_conv_nth)
      then have m2: "\<tau>2 \<in> set (map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) d))"
        using jt by force
      from S m1 m2 show ?thesis using sorted_append by blast
    next
      case False
      with hi have id: "i - length c < length d" and it: "snd (d ! (i - length c)) = Some \<tau>1"
        by (auto split: if_splits)
      let ?P = "\<lambda>x. snd x \<noteq> None"
      from S have sf: "sorted (map (the \<circ> snd) (filter ?P d))" by (simp add: sorted_append)
      have Pi: "?P (d ! (i - length c))" and Pj: "?P (d ! (j - length c))" using it jt by auto
      have le: "i - length c \<le> j - length c" using ij by simp
      have r_le: "reindex ?P d (i - length c) \<le> reindex ?P d (j - length c)"
        by (rule reindex_mono[OF jd Pi Pj le])
      have r_len: "reindex ?P d (j - length c) < length (filter ?P d)"
        by (simp add: jd jt reindex_le_length)
      have e1: "map (the \<circ> snd) (filter ?P d) ! reindex ?P d (i - length c) = \<tau>1"
        by (simp add: filter_reindex id it reindex_le_length)
      have e2: "map (the \<circ> snd) (filter ?P d) ! reindex ?P d (j - length c) = \<tau>2"
        by (simp add: filter_reindex jd jt reindex_le_length)
      from sf r_le r_len e1 e2 show ?thesis by (metis length_map sorted_nth_mono)
    qed
  qed
qed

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
  case (NegUntil \<alpha> I \<beta>)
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
| "ooomon \<pi> v i (Equality t1 t2) = (ooo\<tau> \<pi> i \<noteq> None \<and> eval_trm v t1 = eval_trm v t2)"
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
| "ooomon \<pi> v i (NegSince \<alpha> I \<beta>) = (\<exists>j\<le>i. 
(\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow> ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem(\<tau> - \<tau>') I) \<and>
 ooomon \<pi> v j \<beta> \<and> (\<forall>k \<in> {j <.. i}. k < wm \<pi> \<alpha> \<and> \<not> ooomon \<pi> v k \<alpha>))"
| "ooomon \<pi> v i (NegUntil \<alpha> I \<beta>) = (\<exists>j\<ge>i. 
(\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow> ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem(\<tau>' - \<tau>) I) \<and>
 ooomon \<pi> v j \<beta> \<and> (\<forall>k \<in> {i ..< j}. k < wm \<pi> \<alpha> \<and> \<not> ooomon \<pi> v k \<alpha>))"
| "ooomon \<pi> v i (Prev I \<beta>) = (case i of 0 \<Rightarrow> False | Suc j \<Rightarrow>
(\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow> ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem(\<tau> - \<tau>') I) \<and>
 ooomon \<pi> v j \<beta>)"
| "ooomon \<pi> v i (Next I \<beta>) = (
(\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow> ooolower \<pi> (Suc i) \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> (Suc i) \<longrightarrow> mem(\<tau>' - \<tau>) I) \<and>
 ooomon \<pi> v (Suc i) \<beta>)"

inductive pos_formula where
  "pos_formula (Pred r ts)"
| "pos_formula \<alpha> \<Longrightarrow> pos_formula (ExtendEq \<alpha> x t)"
| "pos_formula \<alpha> \<Longrightarrow> pos_formula (FilterEq \<alpha> neg t1 t2)"
| "pos_formula \<alpha> \<Longrightarrow> pos_formula \<beta> \<Longrightarrow> pos_formula (Union \<alpha> \<beta>)"
| "pos_formula \<alpha> \<Longrightarrow> pos_formula \<beta> \<Longrightarrow> pos_formula (Join \<alpha> \<beta>)"
| "pos_formula \<alpha> \<Longrightarrow> pos_formula (Exists \<alpha>)"
| "pos_formula \<alpha> \<Longrightarrow> pos_formula \<beta> \<Longrightarrow> pos_formula (Since \<alpha> I \<beta>)"
| "pos_formula \<alpha> \<Longrightarrow> pos_formula \<beta> \<Longrightarrow> pos_formula (Until \<alpha> I \<beta>)"
| "pos_formula \<alpha> \<Longrightarrow> pos_formula (Next I \<alpha>)"
| "pos_formula \<alpha> \<Longrightarrow> pos_formula (Prev I \<alpha>)"

lemma ooo\<Gamma>_ooolength: "i \<ge> ooolength \<pi> \<Longrightarrow> ooo\<Gamma> \<pi> i = {}"
  by (transfer) (auto simp: Let_def split: if_splits)
lemma ooo\<tau>_ooolength: "i \<ge> ooolength \<pi> \<Longrightarrow> ooo\<tau> \<pi> i = None"
  by (transfer) (auto simp: Let_def split: if_splits)
lemma last_nontrivial:
  assumes "ooolength \<pi> = Suc n" "ooo\<Gamma> \<pi> n = {}" "ooo\<tau> \<pi> n = None"
  shows "False"
proof -
  have *: "length ys - Suc 0 = n - length xs"
    if "length xs + length ys = Suc n"
    for xs :: "('a set \<times> nat) list" and ys :: "('a set \<times> nat option) list"
    using that by auto
  from assms show ?thesis
    by (transfer fixing: n) (auto simp: Let_def last_conv_nth not_less less_diff_conv2 *
      elim!: notE[of "_ = _"] intro: prod_eqI dest: arg_cong[where f = fst] split: if_splits)
qed

lemma ooo\<tau>_beyond: "ooolength \<pi> \<le> k \<Longrightarrow> ooo\<tau> \<pi> k = None"
  by transfer (auto simp: Let_def split: prod.splits)

lemma ooolength_cong:
  assumes G: "\<forall>i. ooo\<Gamma> \<pi> i = ooo\<Gamma> \<pi>' i" and T: "\<forall>i. ooo\<tau> \<pi> i = ooo\<tau> \<pi>' i"
  shows "ooolength \<pi> = ooolength \<pi>'"
proof -
  have key: "ooolength a \<le> ooolength b"
    if ag\<Gamma>: "\<forall>i. ooo\<Gamma> a i = ooo\<Gamma> b i" and agT: "\<forall>i. ooo\<tau> a i = ooo\<tau> b i" for a b
  proof (rule ccontr)
    assume "\<not> ooolength a \<le> ooolength b"
    then have lt: "ooolength b < ooolength a" by simp
    then have n: "ooolength a = Suc (ooolength a - 1)" by (cases "ooolength a") auto
    from lt have ge: "ooolength b \<le> ooolength a - 1" by simp
    have "ooo\<Gamma> a (ooolength a - 1) = {}"
      using ag\<Gamma> ge ooo\<Gamma>_ooolength by blast
    moreover have "ooo\<tau> a (ooolength a - 1) = None"
      using agT ge ooo\<tau>_beyond by auto
    ultimately show False by (rule last_nontrivial[OF n])
  qed
  have G': "\<forall>i. ooo\<Gamma> \<pi>' i = ooo\<Gamma> \<pi> i" using G by simp
  have T': "\<forall>i. ooo\<tau> \<pi>' i = ooo\<tau> \<pi> i" using T by simp
  from key[OF G T] key[OF G' T'] show ?thesis by (rule antisym)
qed

lemma oooupper_cong: "\<forall>i. ooo\<Gamma> \<pi> i = ooo\<Gamma> \<pi>' i \<Longrightarrow> \<forall>i. ooo\<tau> \<pi> i = ooo\<tau> \<pi>' i \<Longrightarrow> oooupper \<pi> i = oooupper \<pi>' i"
  unfolding oooupper_def
  by (auto simp: ooolength_cong[of \<pi> \<pi>'])

lemma ooolower_cong: "\<forall>i. ooo\<Gamma> \<pi> i = ooo\<Gamma> \<pi>' i \<Longrightarrow> \<forall>i. ooo\<tau> \<pi> i = ooo\<tau> \<pi>' i \<Longrightarrow> ooolower \<pi> i = ooolower \<pi>' i"
  unfolding ooolower_def
  by (auto simp: ooolength_cong[of \<pi> \<pi>'])

lemma ooomon_pos_formula_cong: 
  "pos_formula \<alpha> \<Longrightarrow> \<forall>i. ooo\<Gamma> \<pi> i = ooo\<Gamma> \<pi>' i \<Longrightarrow> \<forall>i. ooo\<tau> \<pi> i = ooo\<tau> \<pi>' i \<Longrightarrow>
  ooomon \<pi> v i \<alpha> = ooomon \<pi>' v i \<alpha>"
proof -
  assume pos: "pos_formula \<alpha>"
  assume G: "\<forall>i. ooo\<Gamma> \<pi> i = ooo\<Gamma> \<pi>' i" and T: "\<forall>i. ooo\<tau> \<pi> i = ooo\<tau> \<pi>' i"
  note low = ooolower_cong[OF G T]
  note up = oooupper_cong[OF G T]
  from pos show "ooomon \<pi> v i \<alpha> = ooomon \<pi>' v i \<alpha>" 
  proof (induct arbitrary: v i rule: pos_formula.induct)
    case (10 \<alpha> I)
    then show ?case by (simp add: low up split: nat.split)
  qed (auto simp add: low up G)
qed 

lemma eval_trm_cong: "(\<forall>x \<in> fv_trm t. v x = v' x) \<Longrightarrow> eval_trm v t = eval_trm v' t"
  by (induct t) auto

lemma ooomon_cong: 
  "\<forall>x \<in> FV_tra \<alpha>. v x = v' x \<Longrightarrow>
  ooomon \<pi> v i \<alpha> = ooomon \<pi> v' i \<alpha>"
proof (induct \<alpha> arbitrary: v v' i)
  case (Pred x1 x2)
  then show ?case
    by (auto, metis eval_trm_cong map_eq_conv, metis eval_trm_cong map_eq_conv)
next
  case (Equality t1 t2)
  then show ?case
    by (auto, metis eval_trm_cong Un_iff, metis eval_trm_cong Un_iff)
next
  case (ExtendEq \<alpha> x2 x3)
  then show ?case
    by (auto, metis eval_trm_cong Un_iff, metis eval_trm_cong Un_iff)
next
  case (FilterEq \<alpha> x2 x3 x4)
  then show ?case
    by (auto, metis eval_trm_cong Un_iff, metis eval_trm_cong Un_iff, metis eval_trm_cong Un_iff, metis eval_trm_cong Un_iff)
next
  case (Exists \<alpha>)
  then show ?case
    by (auto simp: Ball_def fvi_Suc, smt (verit, best) nat.case_eq_if nat.collapse, smt (verit, best) nat.case_eq_if nat.collapse)
qed (auto 19 0 split: nat.splits)

lift_definition ooono_progress :: "'a oootrace \<Rightarrow> 'a oootrace" is
  "\<lambda>(complete, incomplete). ([], map (apsnd Some) complete @ incomplete)"
  by (auto simp: last_map apsnd_def map_prod_def split_beta comp_def last_append)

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

codatatype ('i, 'o) op = Op (step: "'i \<Rightarrow> 'o list \<times> ('i, 'o) op")

definition "steps op is = fold (\<lambda>i (vs, op). let (vs', op') = step op i in (vs @ vs', op')) is ([], op)"

datatype ('k, 'a) input = Val (inp: 'k) (tp_of: tp) "'a list" | Adv (inp: 'k) (tp_of: tp) | is_TS: TS (tp_of: tp) ts | Cmp (inp: 'k) (tp_of: tp)
datatype 'a pinput = Val Formula.name (tp_of: tp) "'a list" | Adv (tp_of: tp) | is_TS: TS (tp_of: tp) ts | Cmp (tp_of: tp)
datatype 'a "output" = Val (tp_of: tp) "'a list" | Adv (tp_of: tp) | Cmp (tp_of: tp)

fun valid_pinput where
  "valid_pinput (pinput.Val p i v) \<pi> = (i \<ge> wm_pred \<pi> \<and> (p, v) \<notin> ooo\<Gamma> \<pi> i)"
| "valid_pinput (pinput.Adv i) \<pi> = (i > wm_pred \<pi> \<and> i < ooolength \<pi> \<and> (\<forall>k \<in> {wm_pred \<pi> ..< i}. ooo\<tau> \<pi> k \<noteq> None))"
| "valid_pinput (pinput.TS i t) \<pi> = (i \<ge> wm_pred \<pi> \<and> ooo\<tau> \<pi> i = None \<and> ooolower \<pi> i \<le> t \<and> t \<le> oooupper \<pi> i)"
| "valid_pinput (pinput.Cmp i) \<pi> = False"
  (* Cmp i is the per-time-point completion claim of the refined model.  A prefix trace cannot
     represent a gapped completion, so the claim is never legal here; its real legality lives at
     the ctrace level (extend_rinput). *)

definition "safe_list_update xs i f =
  (if i < length xs then xs[i := f (xs ! i)] else (xs @ replicate (i - length xs) ({}, None)) @ [f ({}, None)])"

lemma map_filter_list_update: "i < length xs \<Longrightarrow> g x = g (xs ! i) \<Longrightarrow> P x = P (xs ! i) \<Longrightarrow> map g (filter P (list_update xs i x)) = map g (filter P xs)"
  by (induct xs arbitrary: i) (auto simp: nth_Cons' split: if_splits nat.splits)

lemma sorted_insert_mid:
  "sorted (a @ b) \<Longrightarrow> (\<forall>x\<in>set a. x \<le> (t::'b::linorder)) \<Longrightarrow> (\<forall>y\<in>set b. t \<le> y) \<Longrightarrow> sorted (a @ t # b)"
  by (auto simp: sorted_append)

lemma ooolower_ge_le:
  "k \<le> i \<Longrightarrow> ooo\<tau> \<pi> k = Some s \<Longrightarrow> s \<le> ooolower \<pi> i"
  unfolding ooolower_def by (subst Max_ge_iff) (fastforce simp: Option.these_def)+

lemma oooupper_le_ge:
  "i \<le> k \<Longrightarrow> k < ooolength \<pi> \<Longrightarrow> ooo\<tau> \<pi> k = Some s \<Longrightarrow> oooupper \<pi> i \<le> enat s"
  unfolding oooupper_def by (subst Min_le_iff) (fastforce simp: Option.these_def)+

lemma kn_set_nth: "x \<in> set (map (the \<circ> snd) (filter (\<lambda>p. snd p \<noteq> None) xs)) \<Longrightarrow> \<exists>m < length xs. snd (xs ! m) = Some x"
proof -
  assume "x \<in> set (map (the \<circ> snd) (filter (\<lambda>p. snd p \<noteq> None) xs))"
  then obtain e where e: "e \<in> set xs" "snd e \<noteq> None" "x = the (snd e)" by (auto simp: o_def)
  from e(1) obtain m where m: "m < length xs" "xs ! m = e" by (metis in_set_conv_nth)
  have "snd (xs ! m) = Some x" using e(2,3) m(2) by (metis option.collapse)
  thus ?thesis using m(1) by blast
qed

lemma kn_set_take: "x \<in> set (map (the \<circ> snd) (filter (\<lambda>p. snd p \<noteq> None) (take n xs))) \<Longrightarrow> \<exists>m < n. m < length xs \<and> snd (xs ! m) = Some x"
proof -
  assume "x \<in> set (map (the \<circ> snd) (filter (\<lambda>p. snd p \<noteq> None) (take n xs)))"
  hence "\<exists>m<length (take n xs). snd (take n xs ! m) = Some x" by (rule kn_set_nth)
  then obtain m where m: "m < length (take n xs)" "snd (take n xs ! m) = Some x" by auto
  have "m < n" and "m < length xs" using m(1) by auto
  thus ?thesis using m(2) by (auto)
qed

lemma kn_set_drop: "x \<in> set (map (the \<circ> snd) (filter (\<lambda>p. snd p \<noteq> None) (drop n xs))) \<Longrightarrow> \<exists>m. n \<le> m \<and> m < length xs \<and> snd (xs ! m) = Some x"
proof -
  assume "x \<in> set (map (the \<circ> snd) (filter (\<lambda>p. snd p \<noteq> None) (drop n xs)))"
  hence "\<exists>m<length (drop n xs). snd (drop n xs ! m) = Some x" by (rule kn_set_nth)
  then obtain m where m: "m < length (drop n xs)" "snd (drop n xs ! m) = Some x" by auto
  have "n + m < length xs" using m(1) by auto
  thus ?thesis using m(2) by (auto intro!: exI[where x="n + m"])
qed

lemma extend_TS_preserves:
  fixes complete :: "('a set \<times> nat) list" and incomplete :: "('a set \<times> nat option) list"
  assumes srt0: "sorted (map snd complete @ map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) incomplete))"
      and lastne0: "incomplete \<noteq> [] \<longrightarrow> last incomplete \<noteq> ({}, None)"
      and wm: "wm_pred (Abs_oootrace (complete, incomplete)) \<le> i"
      and none: "ooo\<tau> (Abs_oootrace (complete, incomplete)) i = None"
      and lo: "ooolower (Abs_oootrace (complete, incomplete)) i \<le> t"
      and hi: "enat t \<le> oooupper (Abs_oootrace (complete, incomplete)) i"
  shows "(safe_list_update incomplete (i - length complete) (map_prod id (case_option (Some t) Some)) \<noteq> [] \<longrightarrow> last (safe_list_update incomplete (i - length complete) (map_prod id (case_option (Some t) Some))) \<noteq> ({}, None)) \<and> sorted (map snd complete @ map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) (safe_list_update incomplete (i - length complete) (map_prod id (case_option (Some t) Some)))))"
proof -
  let ?\<pi> = "Abs_oootrace (complete, incomplete)"
  let ?f = "map_prod id (case_option (Some t) Some)"
  let ?inc' = "safe_list_update incomplete (i - length complete) ?f"
  let ?kn = "\<lambda>inc. map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) inc)"

  have wf: "(complete, incomplete) \<in> {(complete, incomplete). (incomplete \<noteq> [] \<longrightarrow> last incomplete \<noteq> ({}, None)) \<and> sorted (map snd complete @ map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) incomplete))}"
    using srt0 lastne0 by simp
  have srt: "sorted (map snd complete @ ?kn incomplete)" using srt0 by simp
  have lastne: "incomplete \<noteq> [] \<Longrightarrow> last incomplete \<noteq> ({}, None)" using lastne0 by simp
  have tau: "ooo\<tau> ?\<pi> k = (if k < length complete then Some (snd (complete ! k)) else if k - length complete < length incomplete then snd (incomplete ! (k - length complete)) else None)" for k
    using wf by (simp add: ooo\<tau>.abs_eq eq_onp_def Let_def)
  have len_eq: "ooolength ?\<pi> = length complete + length incomplete"
    using wf by (simp add: ooolength.abs_eq eq_onp_def)
  have wm_eq: "wm_pred ?\<pi> = length complete"
    using wf by (simp add: wm_pred.abs_eq eq_onp_def)
  have wi: "length complete \<le> i" using wm wm_eq by simp
  have iwj: "i = length complete + (i - length complete)" using wi by simp
  have tau_inc: "ooo\<tau> ?\<pi> (length complete + m) = snd (incomplete ! m)" if "m < length incomplete" for m
    using that by (simp add: tau)
  have bound_le: "s \<le> t" if "k \<le> i" "ooo\<tau> ?\<pi> k = Some s" for k s
    using ooolower_ge_le[OF that] lo by (rule order_trans)
  have bound_ge: "t \<le> s" if "i \<le> k" "k < length complete + length incomplete" "ooo\<tau> ?\<pi> k = Some s" for k s
  proof -
    have "k < ooolength ?\<pi>" using that(2) len_eq by simp
    from oooupper_le_ge[OF that(1) this that(3)] hi show "t \<le> s"
      by (metis dual_order.trans enat_ord_simps(1))
  qed
  have le_complete: "x \<le> t" if "x \<in> set (map snd complete)" for x
  proof -
    from that obtain k where k: "k < length complete" "x = snd (complete ! k)" by (auto simp: in_set_conv_nth)
    have "k \<le> i" using k(1) wi by simp
    moreover have "ooo\<tau> ?\<pi> k = Some x" using k by (simp add: tau)
    ultimately show ?thesis by (rule bound_le)
  qed

  show ?thesis
  proof (cases "i - length complete < length incomplete")
    case True
    have sj: "snd (incomplete ! (i - length complete)) = None" using none wi True by (simp add: tau)
    have dropj: "drop (i - length complete) incomplete = incomplete ! (i - length complete) # drop (Suc (i - length complete)) incomplete"
      using True by (simp add: Cons_nth_drop_Suc)
    have filt_inc: "filter (\<lambda>x. snd x \<noteq> None) incomplete = filter (\<lambda>x. snd x \<noteq> None) (take (i - length complete) incomplete) @ filter (\<lambda>x. snd x \<noteq> None) (drop (Suc (i - length complete)) incomplete)"
    proof -
      have "filter (\<lambda>x. snd x \<noteq> None) incomplete = filter (\<lambda>x. snd x \<noteq> None) (take (i - length complete) incomplete) @ filter (\<lambda>x. snd x \<noteq> None) (drop (i - length complete) incomplete)"
        by (metis append_take_drop_id filter_append)
      thus ?thesis using dropj sj by simp
    qed
    have kn_inc: "?kn incomplete = ?kn (take (i - length complete) incomplete) @ ?kn (drop (Suc (i - length complete)) incomplete)"
      by (metis filt_inc map_append)
    have inc'_eq: "?inc' = take (i - length complete) incomplete @ (fst (incomplete ! (i - length complete)), Some t) # drop (Suc (i - length complete)) incomplete"
      using True sj by (simp add: safe_list_update_def upd_conv_take_nth_drop map_prod_def prod.case_eq_if)
    have kn_inc': "?kn ?inc' = ?kn (take (i - length complete) incomplete) @ t # ?kn (drop (Suc (i - length complete)) incomplete)"
      by (simp add: inc'_eq o_def)
    have before_le: "\<forall>x \<in> set (map snd complete @ ?kn (take (i - length complete) incomplete)). x \<le> t"
    proof (intro ballI)
      fix x assume "x \<in> set (map snd complete @ ?kn (take (i - length complete) incomplete))"
      then consider "x \<in> set (map snd complete)" | "x \<in> set (?kn (take (i - length complete) incomplete))" by auto
      thus "x \<le> t"
      proof cases
        case 1 thus ?thesis by (rule le_complete)
      next
        case 2
        then obtain m where m: "m < i - length complete" "m < length incomplete" "snd (incomplete ! m) = Some x"
          using kn_set_take by fast
        have "length complete + m \<le> i" using m(1) iwj by simp
        moreover have "ooo\<tau> ?\<pi> (length complete + m) = Some x" using m by (simp add: tau_inc)
        ultimately show ?thesis by (rule bound_le)
      qed
    qed
    have after_ge: "\<forall>y \<in> set (?kn (drop (Suc (i - length complete)) incomplete)). t \<le> y"
    proof (intro ballI)
      fix y assume "y \<in> set (?kn (drop (Suc (i - length complete)) incomplete))"
      then obtain m where m: "Suc (i - length complete) \<le> m" "m < length incomplete" "snd (incomplete ! m) = Some y"
        using kn_set_drop by fast
      have "i \<le> length complete + m" using m(1) iwj by simp
      moreover have "length complete + m < length complete + length incomplete" using m(2) by simp
      moreover have "ooo\<tau> ?\<pi> (length complete + m) = Some y" using m by (simp add: tau_inc)
      ultimately show "t \<le> y" by (rule bound_ge)
    qed
    have sorted': "sorted (map snd complete @ ?kn ?inc')"
      unfolding kn_inc' append_assoc[symmetric]
      by (rule sorted_insert_mid) (use srt[unfolded kn_inc] before_le after_ge in simp_all)
    have lastok: "last ?inc' \<noteq> ({}, None)"
    proof (cases "drop (Suc (i - length complete)) incomplete = []")
      case True thus ?thesis by (simp add: inc'_eq)
    next
      case False
      hence lt: "Suc (i - length complete) < length incomplete" by simp
      hence "last ?inc' = last incomplete" using inc'_eq by (simp)
      moreover have "incomplete \<noteq> []" using lt by auto
      ultimately show ?thesis using lastne by simp
    qed
    show ?thesis using sorted' lastok by (simp add: inc'_eq)
  next
    case False
    have inc'_eq2: "?inc' = incomplete @ replicate (i - length complete - length incomplete) ({}, None) @ [({}, Some t)]"
      using False by (simp add: safe_list_update_def map_prod_def)
    have kn_inc'2: "?kn ?inc' = ?kn incomplete @ [t]"
      by (simp add: inc'_eq2 o_def filter_empty_conv)
    have allkn_le: "\<forall>x \<in> set (map snd complete @ ?kn incomplete). x \<le> t"
    proof (intro ballI)
      fix x assume "x \<in> set (map snd complete @ ?kn incomplete)"
      then consider "x \<in> set (map snd complete)" | "x \<in> set (?kn incomplete)" by auto
      thus "x \<le> t"
      proof cases
        case 1 thus ?thesis by (rule le_complete)
      next
        case 2
        then obtain m where m: "m < length incomplete" "snd (incomplete ! m) = Some x"
          using kn_set_nth by fast
        have "length complete + m \<le> i" using m(1) False iwj by simp
        moreover have "ooo\<tau> ?\<pi> (length complete + m) = Some x" using m by (simp add: tau_inc)
        ultimately show ?thesis by (rule bound_le)
      qed
    qed
    have sorted'': "sorted (map snd complete @ ?kn ?inc')"
      unfolding kn_inc'2 append_assoc[symmetric]
      by (rule sorted_insert_mid[where b="[]"]) (use srt allkn_le in simp_all)
    show ?thesis using sorted'' by (simp add: inc'_eq2)
  qed
qed

lift_definition extend_pinput :: "'a pinput \<Rightarrow> (Formula.name \<times> 'a list) oootrace \<Rightarrow> (Formula.name \<times> 'a list) oootrace option" is
  "\<lambda>input (complete, incomplete). if valid_pinput input (Abs_oootrace (complete, incomplete)) then Some (let j = pinput.tp_of input - length complete in case input of
    pinput.Val p i v \<Rightarrow> (complete, safe_list_update incomplete j (map_prod (insert (p, v)) id))
  | pinput.Adv i \<Rightarrow> (complete @ map (map_prod id the) (take j incomplete), drop j incomplete)
  | pinput.TS i t \<Rightarrow> (complete, safe_list_update incomplete j (map_prod id (case_option (Some t) Some)))
  | pinput.Cmp i \<Rightarrow> (complete, incomplete)) else None"
proof (goal_cases)
  case (1 pinput prod)
  obtain complete incomplete where prod: "prod = (complete, incomplete)" by fastforce
  show ?case
  proof (cases "valid_pinput pinput (Abs_oootrace (complete, incomplete))")
    case False
    with prod show ?thesis by simp
  next
    case valid: True
    show ?thesis
    proof (cases pinput)
      case (Val p i v)
      let ?u = "safe_list_update incomplete (i - length complete) (map_prod (insert (p, v)) id)"
      from 1 prod have srt: "sorted (map snd complete @ map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) incomplete))"
        and lst: "incomplete \<noteq> [] \<longrightarrow> last incomplete \<noteq> ({}, None)" by auto
      have filteq: "map (the \<circ> snd) (filter (\<lambda>x. \<exists>y. snd x = Some y) ?u)
                  = map (the \<circ> snd) (filter (\<lambda>x. \<exists>y. snd x = Some y) incomplete)"
      proof (cases "i - length complete < length incomplete")
        case True
        then have "?u = incomplete[i - length complete := map_prod (insert (p, v)) id (incomplete ! (i - length complete))]"
          by (simp add: safe_list_update_def)
        then show ?thesis using True by (simp add: map_filter_list_update)
      next
        case False
        then have "?u = (incomplete @ replicate (i - length complete - length incomplete) ({}, None)) @ [({(p, v)}, None)]"
          by (simp add: safe_list_update_def map_prod_def)
        then show ?thesis by simp
      qed
      have g2: "sorted (map snd complete @ map (the \<circ> snd) (filter (\<lambda>x. \<exists>y. snd x = Some y) ?u))"
        using srt filteq by simp
      have g1: "?u \<noteq> [] \<longrightarrow> last ?u \<noteq> ({}, None)"
      proof (cases "i - length complete < length incomplete")
        case True
        then show ?thesis using lst by (simp add: safe_list_update_def last_list_update map_prod_def split_beta)
      next
        case False
        then show ?thesis by (simp add: safe_list_update_def map_prod_def)
      qed
      from prod valid Val g1 g2 show ?thesis by (simp add: Let_def)
    next
      case (Adv i)
      let ?\<pi> = "Abs_oootrace (complete, incomplete)"
      let ?j = "i - length complete"
      from 1 prod have mem: "(complete, incomplete) \<in> {(complete, incomplete). (incomplete \<noteq> [] \<longrightarrow> last incomplete \<noteq> ({}, None)) \<and> sorted (map snd complete @ map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) incomplete))}" by simp
      then have srt: "sorted (map snd complete @ map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) incomplete))"
        and lst: "incomplete \<noteq> [] \<longrightarrow> last incomplete \<noteq> ({}, None)" by auto
      from valid Adv have vld: "\<forall>k\<in>{wm_pred ?\<pi>..<i}. \<exists>y. ooo\<tau> ?\<pi> k = Some y" by simp
      have wm: "wm_pred ?\<pi> = length complete" using mem by (simp add: wm_pred.abs_eq eq_onp_def)
      have takesome: "filter (\<lambda>x. snd x \<noteq> None) (take ?j incomplete) = take ?j incomplete"
      proof -
        have "\<forall>x\<in>set (take ?j incomplete). snd x \<noteq> None"
        proof
          fix x assume "x \<in> set (take ?j incomplete)"
          then obtain m where m: "m < ?j" "m < length incomplete" "x = incomplete ! m"
            by (auto simp: in_set_conv_nth)
          have "length complete + m \<in> {wm_pred ?\<pi>..<i}" using m wm by auto
          then obtain y where "ooo\<tau> ?\<pi> (length complete + m) = Some y" using vld by blast
          moreover have "ooo\<tau> ?\<pi> (length complete + m) = snd (incomplete ! m)"
            using mem m by (simp add: ooo\<tau>.abs_eq eq_onp_def)
          ultimately show "snd x \<noteq> None" using m by simp
        qed
        thus ?thesis by (simp add: filter_id_conv)
      qed
      have g2: "sorted (map snd complete @ map (the \<circ> snd) (take ?j incomplete) @
                        map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) (drop ?j incomplete)))"
        using srt takesome by (metis append_take_drop_id filter_append map_append)
      show ?thesis using prod valid Adv lst g2 by (auto simp: Let_def)
    next
      case (TS i t)
      with prod valid show ?thesis
        using extend_TS_preserves "1" by auto
    next
      case (Cmp i)
      with valid show ?thesis by simp
    qed
  qed
qed

fun oi where
  "oi k (output.Val i v) = input.Val k i v"
| "oi k (output.Adv i) = input.Adv k i"
| "oi k (output.Cmp i) = input.Cmp k i"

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
   | pinput.TS i t \<Rightarrow> ([], pred_op p ts)
   | pinput.Cmp i \<Rightarrow> ([], pred_op p ts))"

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

primrec these :: "'a option list \<Rightarrow> 'a list" where
"these [] = []" |
"these (x # xs) = (case x of None \<Rightarrow> these xs | Some y \<Rightarrow> y # these xs)"

lemma set_these[simp]: "set (these xs) = Option.these (set xs)"
  by (induct xs) (auto split: option.splits)

value "join_tuple [2,3] [2, 3] ([]::nat list) ([]::nat list) "
value "join_tuple [1,2] [''a'', ''b''] [2,3] [''b'', ''c'']"
value "join_tuple [2,3] [''b'', ''c''] [1,2] [''a'', ''b'']"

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

value "fv_tra (Pred STR ''p'' [Formula.Var 1, Formula.Var 2, Formula.Var 0])"
value "fv_tra (Pred STR ''p'' [Formula.Var 2, Formula.Var 5, Formula.Var 7])"
value "fv_tra (Join (Pred STR ''p'' [Formula.Var 0, Formula.Var 1, Formula.Var 2]) (Pred STR ''p'' [Formula.Var 2, Formula.Var 5, Formula.Var 7]))"

type_synonym update_sat_fn = "(tp \<Rightarrow> nat \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I> \<Rightarrow> (tp \<times> tp) option)"  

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

lemma find_map_fst:
  assumes "\<And>x. fst (g x) = fst x"
  shows "find (\<lambda>(val, _). val = a') (map g xs)
       = map_option g (find (\<lambda>(val, _). val = a') xs)"
  by (induct xs) (auto simp: assms case_prod_beta)

lemma Min_atLeastAtMost_nat: "l \<le> u \<Longrightarrow> Min {l..u::nat} = l"
  by (intro Min_eqI) auto
lemma Max_atLeastAtMost_nat: "l \<le> u \<Longrightarrow> Max {l..u::nat} = u"
  by (intro Max_eqI) auto

lemma not_last_not_Inf:
  assumes "wf_obs_seq obs" and "Suc k < length obs" shows "\<not> is_Inf (obs ! k)"
proof -
  have "k < length (butlast obs)" using assms(2) by simp
  hence "obs ! k \<in> set (butlast obs)" by (metis nth_butlast nth_mem)
  thus ?thesis using assms(1) by (auto simp: wf_obs_seq_def)
qed

lemma cover_entry_unique:
  assumes wf: "wf_obs_seq obs" and m1: "e1 \<in> set obs" and m2: "e2 \<in> set obs"
      and i1: "inside_tp j e1" and i2: "inside_tp j e2"
  shows "e1 = e2"
proof -
  from m1 obtain k1 where k1: "k1 < length obs" and e1: "obs ! k1 = e1" by (metis in_set_conv_nth)
  from m2 obtain k2 where k2: "k2 < length obs" and e2: "obs ! k2 = e2" by (metis in_set_conv_nth)
  have s1: "obs_start e1 \<le> j" and s2: "obs_start e2 \<le> j"
    using i1[unfolded inside_tp_iff] i2[unfolded inside_tp_iff] by simp_all
  have "k1 = k2"
  proof (rule ccontr)
    assume "k1 \<noteq> k2"
    then consider (lt) "k1 < k2" | (gt) "k2 < k1" by linarith
    thus False
    proof cases
      case lt
      hence "Suc k1 < length obs" using k2 by linarith
      hence "\<not> is_Inf e1" using not_last_not_Inf[OF wf] e1 by metis
      hence "j \<le> obs_end e1" using i1
        using inside_tp_iff by blast
      moreover have "obs_end e1 < obs_start e2" using entry_gap[OF wf lt k2] e1 e2 by simp
      ultimately show False using s2 by linarith
    next
      case gt
      hence "Suc k2 < length obs" using k1 by linarith
      hence "\<not> is_Inf e2" using not_last_not_Inf[OF wf] e2 by metis
      hence "j \<le> obs_end e2" using i2 
         using inside_tp_iff by blast
      moreover have "obs_end e2 < obs_start e1" using entry_gap[OF wf gt k1] e1 e2 by simp
      ultimately show False using s1 by linarith
    qed
  qed
  thus ?thesis using e1 e2 by simp
qed

lemma in_zip_map_self: "(b, s) \<in> set (zip (map f xs) xs) \<Longrightarrow> b = f s"
  by (induct xs) auto

lemma set_dropWhile_subset: "set (dropWhile P xs) \<subseteq> set xs"
  by (induct xs) auto

lemma merge_run_subset:
  "set (map snd (takeWhile (\<lambda>(b, s). b) (dropWhile (\<lambda>(b, s). \<not> b) (zip connecting sats)))) \<subseteq> set sats"
proof
  fix x assume "x \<in> set (map snd (takeWhile (\<lambda>(b, s). b) (dropWhile (\<lambda>(b, s). \<not> b) (zip connecting sats))))"
  then obtain b where "(b, x) \<in> set (takeWhile (\<lambda>(b, s). b) (dropWhile (\<lambda>(b, s). \<not> b) (zip connecting sats)))"
    by auto
  then have "(b, x) \<in> set (zip connecting sats)"
    using set_takeWhileD set_dropWhile_subset by fast
  thus "x \<in> set sats" by (auto dest: set_zip_rightD)
qed

lemma active_split3:
  "length connects = length sats \<Longrightarrow>
     map snd (takeWhile (\<lambda>(b, s). \<not> b) (zip connects sats))
   @ map snd (takeWhile (\<lambda>(b, s). b) (dropWhile (\<lambda>(b, s). \<not> b) (zip connects sats)))
   @ map snd (dropWhile (\<lambda>(b, s). b) (dropWhile (\<lambda>(b, s). \<not> b) (zip connects sats)))
   = sats"
  by (metis map_append map_snd_zip takeWhile_dropWhile_id)

lemma insort_key_swap_distinct:
  "f a \<noteq> f b \<Longrightarrow> insort_key f a (insort_key f b xs) = insort_key f b (insort_key f a xs)"
  by (induct xs) auto

lemma sort_key_snoc_distinct_strict:
  assumes "sorted_wrt (\<lambda>x y. f x < f y) xs"
      and "\<forall>x \<in> set xs. f x \<noteq> f y"
  shows "sort_key f (xs @ [y]) = insort_key f y xs"
  using assms
proof (induct xs)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  have s_xs: "sorted_wrt (\<lambda>x y. f x < f y) xs" using Cons.prems(1) by simp
  have d_xs: "\<forall>z \<in> set xs. f z \<noteq> f y" using Cons.prems(2) by simp
  have ih: "sort_key f (xs @ [y]) = insort_key f y xs"
    using Cons.hyps[OF s_xs d_xs] .
  have d_x: "f y \<noteq> f x" using Cons.prems(2) by auto
  have x_lt: "\<forall>z \<in> set xs. f x \<le> f z"
    using Cons.prems(1) by (auto simp: less_le)
  hence ix_id: "insort_key f x xs = x # xs" by (induct xs) auto
  have "sort_key f ((x # xs) @ [y]) = insort_key f x (sort_key f (xs @ [y]))" by simp
  also have "\<dots> = insort_key f x (insort_key f y xs)" using ih by simp
  also have "\<dots> = insort_key f y (insort_key f x xs)"
    using insort_key_swap_distinct d_x by metis
  also have "\<dots> = insort_key f y (x # xs)" using ix_id by simp
  finally show ?case .
qed

lemma sorted_distinct_imp_strict_by_key:
  "sorted (map f xs) \<Longrightarrow> distinct (map f xs) \<Longrightarrow> sorted_wrt (\<lambda>x y. f x < f y) xs"
  by (induct xs) (auto simp: less_le)

lemma fold_max_le_iff: "fold max xs (a::nat) \<le> b \<longleftrightarrow> a \<le> b \<and> (\<forall>x\<in>set xs. x \<le> b)"
  by (induct xs arbitrary: a) auto

lemma le_fold_min_iff: "(b::nat) \<le> fold min xs a \<longleftrightarrow> b \<le> a \<and> (\<forall>x\<in>set xs. b \<le> x)"
  by (induct xs arbitrary: a) auto

lemma fold_min_map_le_cases:
  "fold min (map f xs) (a::'b::linorder) \<le> p \<Longrightarrow> a \<le> p \<or> (\<exists>x\<in>set xs. f x \<le> p)"
  by (induct xs arbitrary: a, auto simp: min_le_iff_disj, metis min_def)

lemma le_fold_max_map_cases:
  "(p::'b::linorder) \<le> fold max (map f xs) a \<Longrightarrow> p \<le> a \<or> (\<exists>x\<in>set xs. p \<le> f x)"
  by (induct xs arbitrary: a, auto simp add: le_max_iff_disj, metis max_def)

lemma fold_min_in: "fold min (map f xs) (a::'b::linorder) \<in> insert a (f ` set xs)"
proof (induct xs arbitrary: a)
  case Nil thus ?case by simp
next
  case (Cons y ys)
  have "fold min (map f (y#ys)) a = fold min (map f ys) (min (f y) a)" by simp
  also have "\<dots> \<in> insert (min (f y) a) (f ` set ys)" by (rule Cons.hyps)
  finally have mem: "fold min (map f (y#ys)) a \<in> insert (min (f y) a) (f ` set ys)" .
  have "min (f y) a = f y \<or> min (f y) a = a" by (simp add: min_def)
  thus ?case using mem by auto
qed

lemma fold_max_less_iff: "fold max xs (a::nat) < b \<longleftrightarrow> a < b \<and> (\<forall>x\<in>set xs. x < b)"
  by (induct xs arbitrary: a) auto

lemma less_fold_min_iff: "(b::nat) < fold min xs a \<longleftrightarrow> b < a \<and> (\<forall>x\<in>set xs. b < x)"
  by (induct xs arbitrary: a) auto

lemma fold_min_le_base: "fold min xs (a::'b::linorder) \<le> a"
proof (induct xs arbitrary: a)
  case (Cons x xs)
  have "fold min (x#xs) a = fold min xs (min x a)" by simp
  also have "\<dots> \<le> min x a" by (rule Cons.hyps)
  also have "\<dots> \<le> a" by simp
  finally show ?case .
qed simp

lemma fold_min_le_elem: "x \<in> set xs \<Longrightarrow> fold min (map f xs) (a::'b::linorder) \<le> f x"
proof (induct xs arbitrary: a)
  case (Cons y ys)
  show ?case
  proof (cases "x = y")
    case True
    have "fold min (map f (y#ys)) a = fold min (map f ys) (min (f y) a)" by simp
    also have "\<dots> \<le> min (f y) a" by (rule fold_min_le_base)
    also have "\<dots> \<le> f y" by simp
    finally show ?thesis using True by simp
  next
    case False
    hence "x \<in> set ys" using Cons.prems by simp
    thus ?thesis using Cons.hyps by simp
  qed
qed simp

lemma fold_max_ge_base: "(a::'b::linorder) \<le> fold max xs a"
proof (induct xs arbitrary: a)
  case (Cons x xs)
  have "a \<le> max x a" by simp
  also have "\<dots> \<le> fold max xs (max x a)" by (rule Cons.hyps)
  also have "\<dots> = fold max (x#xs) a" by simp
  finally show ?case .
qed simp

lemma fold_min_base_min: "min (fold min L (a::nat)) b = fold min L (min a b)"
  by (induction L arbitrary: a) (auto simp: min.commute min.left_commute)

lemma fold_max_base_max: "max (fold max L (a::nat)) b = fold max L (max a b)"
  by (induction L arbitrary: a) (auto simp: max.commute max.left_commute)

lemma min_image_eq_fold: "Min ((f::'a\<Rightarrow>nat) ` set (x # xs)) = fold min (map f xs) (f x)"
  by (metis Min.set_eq_fold list.set_map list.simps(9))

lemma max_image_eq_fold: "Max ((f::'a\<Rightarrow>nat) ` set (x # xs)) = fold max (map f xs) (f x)"
  by (metis Max.set_eq_fold list.set_map list.simps(9))

lemma Min_Union_image:
  assumes "finite A" "A \<noteq> {}"
  shows "(\<forall>a\<in>A. finite (f a) \<and> f a \<noteq> {}) \<Longrightarrow> Min (\<Union> (f ` A)) = Min ((\<lambda>a. Min (f a)) ` A)"
  using assms
proof (induct A rule: finite_ne_induct)
  case (singleton x) thus ?case by simp
next
  case (insert x F)
  have fx: "finite (f x)" "f x \<noteq> {}" using insert.prems by auto
  have pF: "\<And>a. a \<in> F \<Longrightarrow> finite (f a) \<and> f a \<noteq> {}" using insert.prems by auto
  have finU: "finite (\<Union> (f ` F))" using insert.hyps pF by auto
  have neU: "\<Union> (f ` F) \<noteq> {}" using insert.hyps pF by auto
  have IH: "Min (\<Union> (f ` F)) = Min ((\<lambda>a. Min (f a)) ` F)" using pF insert.hyps by blast
  have "Min (\<Union> (f ` insert x F)) = Min (f x \<union> \<Union> (f ` F))" by simp
  also have "\<dots> = min (Min (f x)) (Min (\<Union> (f ` F)))"
    using fx finU neU by (simp add: Min_Un)
  also have "\<dots> = min (Min (f x)) (Min ((\<lambda>a. Min (f a)) ` F))" using IH by simp
  also have "\<dots> = Min (insert (Min (f x)) ((\<lambda>a. Min (f a)) ` F))"
    using insert.hyps by (simp)
  also have "\<dots> = Min ((\<lambda>a. Min (f a)) ` insert x F)" by simp
  finally show ?case .
qed

lemma Max_Union_image:
  assumes "finite A" "A \<noteq> {}"
  shows "(\<forall>a\<in>A. finite (f a) \<and> f a \<noteq> {}) \<Longrightarrow> Max (\<Union> (f ` A)) = Max ((\<lambda>a. Max (f a)) ` A)"
  using assms
proof (induct A rule: finite_ne_induct)
  case (singleton x) thus ?case by simp
next
  case (insert x F)
  have fx: "finite (f x)" "f x \<noteq> {}" using insert.prems by auto
  have pF: "\<And>a. a \<in> F \<Longrightarrow> finite (f a) \<and> f a \<noteq> {}" using insert.prems by auto
  have finU: "finite (\<Union> (f ` F))" using insert.hyps pF by auto
  have neU: "\<Union> (f ` F) \<noteq> {}" using insert.hyps pF by auto
  have IH: "Max (\<Union> (f ` F)) = Max ((\<lambda>a. Max (f a)) ` F)" using pF insert.hyps by blast
  have "Max (\<Union> (f ` insert x F)) = Max (f x \<union> \<Union> (f ` F))" by simp
  also have "\<dots> = max (Max (f x)) (Max (\<Union> (f ` F)))"
    using fx finU neU by (simp add: Max_Un)
  also have "\<dots> = max (Max (f x)) (Max ((\<lambda>a. Max (f a)) ` F))" using IH by simp
  also have "\<dots> = Max (insert (Max (f x)) ((\<lambda>a. Max (f a)) ` F))"
    using insert.hyps by (simp)
  also have "\<dots> = Max ((\<lambda>a. Max (f a)) ` insert x F)" by simp
  finally show ?case .
qed

lemma map_snd_takeWhile_zip_neg:
  "map snd (takeWhile (\<lambda>(b,s). \<not> b) (zip (map g xs) (map f xs))) = map f (takeWhile (\<lambda>x. \<not> g x) xs)"
  by (induct xs) auto

lemma map_snd_takeWhile_zip_pos:
  "map snd (takeWhile (\<lambda>(b,s). b) (zip (map g xs) (map f xs))) = map f (takeWhile (\<lambda>x. g x) xs)"
  by (induct xs) auto

lemma dropWhile_zip_neg:
  "dropWhile (\<lambda>(b,s). \<not> b) (zip (map g xs) (map f xs))
   = zip (map g (dropWhile (\<lambda>x. \<not> g x) xs)) (map f (dropWhile (\<lambda>x. \<not> g x) xs))"
  by (induct xs) auto

lemma map_snd_dropWhile_zip_pos:
  "map snd (dropWhile (\<lambda>(b,s). b) (zip (map g xs) (map f xs))) = map f (dropWhile (\<lambda>x. g x) xs)"
  by (induct xs) auto

lemma sorted_wrt_gap_from_adj:
  assumes adj: "\<forall>i. Suc i < length zs \<longrightarrow> Suc (g (zs!i)) < f (zs!(Suc i))"
      and le: "\<forall>k. k < length zs \<longrightarrow> f (zs!k) \<le> g (zs!k)"
  shows "i < j \<Longrightarrow> j < length zs \<Longrightarrow> Suc (g (zs!i)) < f (zs!j)"
proof (induct j arbitrary: i)
  case 0 thus ?case by simp
next
  case (Suc j)
  show ?case
  proof (cases "i = j")
    case True thus ?thesis using Suc.prems(2) adj by simp
  next
    case False
    hence ij: "i < j" using Suc.prems(1) by simp
    have jl: "j < length zs" using Suc.prems(2) by simp
    have "Suc (g (zs!i)) < f (zs!j)" using Suc.hyps[OF ij jl] .
    moreover have "f (zs!j) \<le> g (zs!j)" using le jl by simp
    moreover have "Suc (g (zs!j)) < f (zs!(Suc j))" using adj Suc.prems(2) by simp
    ultimately show ?thesis by linarith
  qed
qed

lemma insort_key_map': "insort_key f (g x) (map g ys) = map g (insort_key (f \<circ> g) x ys)"
  by (induct ys) auto

lemma sort_key_map': "sort_key f (map g xs) = map g (sort_key (f \<circ> g) xs)"
  by (induct xs) (auto simp: insort_key_map' comp_def)

lemma sorted_byH_gap_imp_strict:
  fixes H L :: "'a \<Rightarrow> nat"
  assumes srt: "sorted_wrt (\<lambda>x y. H x \<le> H y) zs"
      and dist: "distinct zs"
      and bnd: "\<forall>x\<in>set zs. L x \<le> H x"
      and gap: "\<forall>x\<in>set zs. \<forall>y\<in>set zs. x \<noteq> y \<longrightarrow> H x < L y \<or> H y < L x"
  shows "sorted_wrt (\<lambda>x y. H x < L y) zs"
proof (unfold sorted_wrt_iff_nth_less, intro allI impI)
  fix i j assume ij: "i < j" and jl: "j < length zs"
  have il: "i < length zs" using ij jl by linarith
  have ne: "zs!i \<noteq> zs!j" using dist il jl ij nth_eq_iff_index_eq by fastforce
  have hle: "H (zs!i) \<le> H (zs!j)" using srt[unfolded sorted_wrt_iff_nth_less] ij jl by blast
  have g: "H (zs!i) < L (zs!j) \<or> H (zs!j) < L (zs!i)" using gap ne il jl by auto
  show "H (zs!i) < L (zs!j)"
  proof (rule ccontr)
    assume "\<not> H (zs!i) < L (zs!j)"
    with g have a1: "H (zs!j) < L (zs!i)" by simp
    have a2: "L (zs!i) \<le> H (zs!i)" using bnd il by simp
    show False using a1 a2 hle by linarith
  qed
qed

lemma sorted_wrt_pair:
  assumes "sorted_wrt P xs" and "x \<in> set xs" and "y \<in> set xs" and "x \<noteq> y"
  shows "P x y \<or> P y x"
proof -
  obtain i where i: "i < length xs" "xs!i = x" using assms(2) by (metis in_set_conv_nth)
  obtain j where j: "j < length xs" "xs!j = y" using assms(3) by (metis in_set_conv_nth)
  have nij: "i \<noteq> j" using i j assms(4) by auto
  show ?thesis
  proof (cases "i < j")
    case True thus ?thesis using assms(1) i j sorted_wrt_nth_less by metis
  next
    case False hence "j < i" using nij by simp
    thus ?thesis using assms(1) i j sorted_wrt_nth_less by metis
  qed
qed

lemma dropWhile_post_neg:
  assumes conv: "\<And>a b c. a \<le> b \<Longrightarrow> b \<le> c \<Longrightarrow> c < length xs \<Longrightarrow> P (xs!a) \<Longrightarrow> P (xs!c) \<Longrightarrow> P (xs!b)"
  shows "\<forall>y \<in> set (dropWhile P (dropWhile (\<lambda>x. \<not> P x) xs)). \<not> P y"
proof (intro ballI)
  fix y assume yp: "y \<in> set (dropWhile P (dropWhile (\<lambda>x. \<not> P x) xs))"
  define np  where "np  = length (takeWhile (\<lambda>x. \<not> P x) xs)"
  define npb where "npb = length (takeWhile P (dropWhile (\<lambda>x. \<not> P x) xs))"
  have wp_eq: "dropWhile (\<lambda>x. \<not> P x) xs = drop np xs" by (simp add: np_def dropWhile_eq_drop)
  have post_eq: "dropWhile P (dropWhile (\<lambda>x. \<not> P x) xs) = drop (np + npb) xs"
  proof -
    have "dropWhile P (dropWhile (\<lambda>x. \<not> P x) xs) = drop npb (dropWhile (\<lambda>x. \<not> P x) xs)"
      by (simp add: npb_def dropWhile_eq_drop)
    also have "\<dots> = drop npb (drop np xs)" using wp_eq by simp
    also have "\<dots> = drop (np + npb) xs" by (simp add: add.commute)
    finally show ?thesis .
  qed
  have ne: "dropWhile P (dropWhile (\<lambda>x. \<not> P x) xs) \<noteq> []" using yp by force
  have nplt: "np + npb < length xs" using ne post_eq by (metis drop_eq_Nil linorder_not_le)
  have wpne: "dropWhile (\<lambda>x. \<not> P x) xs \<noteq> []" using ne by (metis dropWhile.simps(1))
  have negpost: "\<not> P (xs ! (np + npb))"
    using hd_dropWhile[OF ne] post_eq nplt by (simp add: hd_drop_conv_nth)
  have midP: "P (xs ! np)"
  proof -
    have "\<not> (\<lambda>x. \<not> P x) (hd (dropWhile (\<lambda>x. \<not> P x) xs))" by (rule hd_dropWhile[OF wpne])
    moreover have "hd (dropWhile (\<lambda>x. \<not> P x) xs) = xs ! np" using wp_eq wpne nplt by (simp add: hd_drop_conv_nth)
    ultimately show ?thesis by simp
  qed
  obtain j where j: "j < length (drop (np + npb) xs)" and yj: "drop (np + npb) xs ! j = y"
    using yp post_eq by (metis in_set_conv_nth)
  have iy: "np + npb + j < length xs" using j by simp
  have "xs ! (np + npb + j) = y" using yj nplt by (simp add: add.assoc)
  show "\<not> P y"
  proof (rule ccontr)
    assume "\<not> \<not> P y" hence "P (xs ! (np + npb + j))" using \<open>xs ! (np + npb + j) = y\<close> by simp
    moreover have "np \<le> np + npb" by simp
    moreover have "np + npb \<le> np + npb + j" by simp
    ultimately have "P (xs ! (np + npb))" using conv[OF _ _ iy midP] by blast
    thus False using negpost by simp
  qed
qed

lemma sorted_wrt_filter_keep: "sorted_wrt P xs \<Longrightarrow> sorted_wrt P (filter Q xs)"
  by (induction xs) auto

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

lemma extend_pinput_Cmp: "extend_pinput (pinput.Cmp i) \<pi> = None"
  by (transfer) (auto simp: eq_onp_def)

lemma extend_pinput_Val_ooo\<Gamma>_new: "extend_pinput (pinput.Val p i v) \<pi> = Some \<pi>' \<Longrightarrow> (p, v) \<notin> ooo\<Gamma> \<pi> i"
  by (transfer) (auto simp: eq_onp_def wm_pred.abs_eq ooo\<tau>.abs_eq ooolength.abs_eq ooo\<Gamma>.abs_eq)

lemma extend_pinput_Val_ooo\<Gamma>: "extend_pinput (pinput.Val p i v) \<pi> = Some \<pi>' \<Longrightarrow> ooo\<Gamma> \<pi>' j = (if i = j then ooo\<Gamma> \<pi> j \<union> {(p, v)} else ooo\<Gamma> \<pi> j)"
  by (transfer fixing: p i v j)
     (auto split: if_splits simp: Let_def eq_onp_def wm_pred.abs_eq ooo\<Gamma>.abs_eq
           safe_list_update_def nth_append nth_list_update_alt min_def)

hide_const (open) complete

lemma extend_pinput_Adv_ooo\<Gamma>: "extend_pinput (pinput.Adv i) \<pi> = Some \<pi>' \<Longrightarrow> ooo\<Gamma> \<pi>' j = ooo\<Gamma> \<pi> j"
  by (transfer fixing: i j)
     (auto split: if_splits simp: Let_def wm_pred.abs_eq ooolength.abs_eq ooo\<tau>.abs_eq ooo\<Gamma>.abs_eq eq_onp_def nth_append)

lemma extend_pinput_TS_ooo\<Gamma>: "extend_pinput (pinput.TS i t) \<pi> = Some \<pi>' \<Longrightarrow> ooo\<Gamma> \<pi>' j = ooo\<Gamma> \<pi> j"
  by (transfer fixing: i j t)
     (auto split: if_splits simp: Let_def eq_onp_def wm_pred.abs_eq ooo\<tau>.abs_eq ooolength.abs_eq ooo\<Gamma>.abs_eq
           safe_list_update_def nth_append nth_list_update_alt)

lemma length_fv_tra[simp]: "length (fv_tra \<alpha>) = card (fv (mfotl_of_tra \<alpha>))"
  by (metis distinct_card distinct_fv_tra set_fv_tra)

lemma fv_tra_Const[simp]: "fv_tra (Pred STR '''' (trm.Const x # ts)) = fv_tra (Pred STR '''' ts)"
  by (auto simp: fv_tra_def)

lemma match_SomeD: "Monitor.match ts v = Some f \<Longrightarrow>
  \<forall>t\<in>set ts. Formula.is_Var t \<or> Formula.is_Const t \<Longrightarrow>
  length ts = length v \<and> dom f = FV_tra (Pred STR '''' ts) \<and> map (eval_trm f) ts = v"
  by (induction ts v arbitrary: f rule: match.induct, auto split: if_splits option.splits trm.splits, blast, smt (verit) Formula.fvi_trm.simps(1) Base.eval_trm.simps(1,2) bot_least diff_zero fun_upd_apply le_neq_implies_less match_fvi_trm_Some singletonI trm.is_Const_def trm.is_Var_def zero_order(3))

lemma match_NoneD: "Monitor.match ts v = None \<Longrightarrow>
  \<forall>t\<in>set ts. Formula.is_Var t \<or> Formula.is_Const t \<Longrightarrow>
  length ts \<noteq> length v \<or> (\<forall>f. FV_tra (Pred STR '''' ts) \<subseteq> dom f \<longrightarrow> map (eval_trm f) ts \<noteq> v)"
proof (induction ts v rule: match.induct)
  case (3 x ts y ys)
  then show ?case
  proof (auto split: if_splits option.splits, goal_cases)
    case (1 x2 x2a f)
    from 1 have meq: "map (eval_trm x2) ts = map (eval_trm f) ts"
      and domx2: "dom x2 = FV_tra (Pred STR '''' ts)" by (auto dest!: match_SomeD)
    from 1 have "x \<in> dom x2" by auto
    then have "x \<in> set (fv_tra (Pred STR '''' ts))" using domx2 by simp
    then obtain t where t: "t \<in> set ts" "x \<in> fv_trm t" by (auto simp: fv_tra_def)
    with 1 have "t = trm.Var x" by (cases t) auto
    with t meq have "eval_trm x2 (trm.Var x) = eval_trm f (trm.Var x)" by (metis map_eq_conv)
    then show ?case using 1 by simp
  qed
qed (auto split: if_splits option.splits)

lemma enum_2': "(enum :: 2 list) = [2, 1]"
  by (auto simp: enum_bit0_def list_eq_iff_nth_eq numeral_eq_Suc less_Suc_eq one_bit0_def zero_bit0_def Abs_bit0'_def, metis bit0.of_nat_eq card_bit0 card_num1 mod_self mult.commute nat_mult_1 of_nat_numeral)

lemma exhaust_2: "x = 0 \<or> (x :: 2) = 1"
  by (cases x, auto, smt (verit, best) of_int_0 of_int_1)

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

lemma add_to_buf_alt: 
  "add_to_buf k i v bufs k' j = (if k = k' \<and> i = j then Some (List.insert v (case_option [] id (bufs k i))) else bufs k' j)"
  by (auto simp: add_to_buf_def split: option.splits)

lemma not1_2_eq_2: "a \<noteq> 1 \<Longrightarrow> (a :: 2) = 2"
  using exhaust_2' by auto

lemma not2_2_eq_1: "a \<noteq> 2 \<Longrightarrow> (a :: 2) = 1"
  using exhaust_2' by auto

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
  by (induct a v u rule: list_induct3, auto dest: map_upd_eqD1, metis fun_upd_triv fun_upd_upd map_upds_apply_nontin)

lemma map_of_cong: "distinct (map fst m) \<Longrightarrow> distinct (map fst m') \<Longrightarrow>
   \<forall>y. (x, y) \<in> set m \<longleftrightarrow> (x, y) \<in> set m' \<Longrightarrow> map_of m x = map_of m' x"
  by (metis Some_eq_map_of_iff not_Some_eq)

lemma not_in_map_of: "x \<notin> set xs \<Longrightarrow> x \<notin> set a \<Longrightarrow>
 map_of (filter (\<lambda>(xa, v). xa = x \<or> xa \<in> set xs) (zip a v)) x = Some y \<Longrightarrow> False"
  by (metis (no_types, lifting) in_set_zipE map_of_SomeD mem_Collect_eq set_filter)

lemma set_inc: "v \<in> set([v])" by auto

lemma length_perm_tuple[simp]: "length (perm_tuple A B X) = length B"
  unfolding perm_tuple_def by simp

fun valid_outputs where
  "valid_outputs j n [] = True"
| "valid_outputs j n (output.Val i v # os) = (j \<le> i \<and> length v = n \<and> valid_outputs j n os)"
| "valid_outputs j n (output.Adv i # os) = (j < i \<and> valid_outputs i n os)"
| "valid_outputs j n (output.Cmp i # os) = valid_outputs j n os"

lemma valid_outputs_antimono: "valid_outputs i n os \<Longrightarrow> i \<ge> j \<Longrightarrow> valid_outputs j n os"
  by (induct i n os rule: valid_outputs.induct) auto

fun valid_inputs where
  "valid_inputs f attrs [] = True"
| "valid_inputs f attrs (input.Val k i v # is) = (f k \<le> i \<and> length v = length (attrs k) \<and> valid_inputs f attrs is)"
| "valid_inputs f attrs (input.Adv k i # is) = (f k < i \<and> valid_inputs (f(k := i)) attrs is)"
| "valid_inputs f attrs (input.TS tp ts # is) = valid_inputs f attrs is"
| "valid_inputs f attrs (input.Cmp k i # is) = valid_inputs f attrs is"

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
  assumes A: "valid_Adv A m m'"
    and m: "m = min i j"
    and m': "m' = min (Max (insert i B)) (Max (insert j C))"
    and fin: "finite A" "finite B" "finite C"
    and lt: "min wm_\<alpha> wm_\<beta> < min i j"
    and le: "wm_\<alpha> \<le> i" "wm_\<beta> \<le> j"
    and A': "A' = insert m A"
    and n: "n = min wm_\<alpha> wm_\<beta>"
    and n': "n' = min (Max (insert wm_\<alpha> (insert i B))) (Max (insert wm_\<beta> (insert j C)))"
  shows "valid_Adv A' n n'"
proof -
  have "wm_\<alpha> \<le> Max (insert i B)" using le(1) fin(2) by (meson Max_ge finite_insert insertI1 order_trans)
  hence a: "Max (insert wm_\<alpha> (insert i B)) = Max (insert i B)" using fin(2) by simp
  have "wm_\<beta> \<le> Max (insert j C)" using le(2) fin(3) by (meson Max_ge finite_insert insertI1 order_trans)
  hence b: "Max (insert wm_\<beta> (insert j C)) = Max (insert j C)" using fin(3) by simp
  have nn': "n' = m'" using n' m' a b by simp
  from A have A1: "{m'} - {m} \<subseteq> A" and A2: "A \<subseteq> {m<..m'}" by (auto simp: valid_Adv_def)
  have mm': "m \<le> m'" using A1 A2 by (cases "m' = m") auto
  have nm: "n < m" using lt n m by simp
  show ?thesis 
    unfolding valid_Adv_def A' nn' 
    by (smt (verit, best) A1 A2 Diff_eq_empty_iff Diff_insert Diff_insert2 Diff_single_insert Ioc_subset_iff
        dual_order.trans empty_Diff greaterThanAtMost_iff insert_subset less_or_eq_imp_le mm' nm)
qed

lemma Max_insert_Adv_eq:
  assumes "valid_Adv A m m'" "m \<le> m'"
  shows "Max (insert m A) = m'"
  using assms unfolding valid_Adv_def
  by (intro Max_eqI, metis finite_greaterThanAtMost finite_insert rev_finite_subset, fastforce+)

lemma Max_insert:
  assumes "finite B"
  shows "Max (insert A B) = A \<or> Max (insert A B) \<in> B"
proof -
  have "Max (insert A B) \<in> insert A B"
    by (metis assms insertCI finite.insertI Max_in Collect_empty_eq Collect_mem_eq)
  then show ?thesis
    by blast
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

lemma valid_outputs_append:
  "valid_outputs j n xs \<Longrightarrow> valid_outputs j n ys \<Longrightarrow>
   (\<forall>x \<in> set xs. \<exists>v e. x = output.Val e v) \<Longrightarrow> valid_outputs j n (xs @ ys)"
  by (induct j n xs rule: valid_outputs.induct) auto

lemma finite_adv_pre:
  "finite {ia. input.Adv k ia \<in> set is}"
proof -
  have "input.Adv k ` {ia. input.Adv k ia \<in> set is} \<subseteq> set is"
    by blast
  from rev_finite_subset[OF finite_set this]
  show ?thesis
    by (metis finite_imageD inj_onI input.inject(2))
qed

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

lemma flush_Val_set:
  "(output.Val j' v' \<in> set (concat (map (\<lambda>j. map (output.Val j) (g j)) [a..<c])))
     \<longleftrightarrow> (a \<le> j' \<and> j' < c \<and> v' \<in> set (g j'))"
  by auto

lemma valid_outputs_flush:
  "(\<And>j v. a \<le> j \<Longrightarrow> j < c \<Longrightarrow> v \<in> set (g j) \<Longrightarrow> length v = n) \<Longrightarrow> thr \<le> a \<Longrightarrow>
   valid_outputs thr n (concat (map (\<lambda>j. map (output.Val j) (g j)) [a..<c]))"
  by (intro valid_outputs_all_Vals) auto

lemma Max_insert_low:
  assumes "finite A" "m < n" shows "Max (insert m (insert n A)) = Max (insert n A)"
proof -
  have "n \<le> Max (insert n A)" using assms(1) by simp
  hence m_le: "m \<le> Max (insert n A)" using assms(2) by simp
  have "Max (insert m (insert n A)) = max m (Max (insert n A))" using assms(1) by (simp add: Max_insert)
  also have "\<dots> = Max (insert n A)" using m_le by simp
  finally show ?thesis .
qed

lemma map_snd_takeWhile_zip_neg_id:
  "map snd (takeWhile (\<lambda>(b, s). \<not> b) (zip (map g xs) xs)) = takeWhile (\<lambda>x. \<not> g x) xs"
  using map_snd_takeWhile_zip_neg[where g = g and f = id and xs = xs] by simp
lemma map_snd_dropWhile_zip_neg_id:
  "dropWhile (\<lambda>(b, s). \<not> b) (zip (map g xs) xs)
   = zip (map g (dropWhile (\<lambda>x. \<not> g x) xs)) (dropWhile (\<lambda>x. \<not> g x) xs)"
  using dropWhile_zip_neg[where g = g and f = id and xs = xs] by simp
lemma map_snd_takeWhile_zip_pos_id:
  "map snd (takeWhile (\<lambda>(b, s). b) (zip (map g xs) xs)) = takeWhile (\<lambda>x. g x) xs"
  using map_snd_takeWhile_zip_pos[where g = g and f = id and xs = xs] by simp

lemma map_of_map_self:
  "map_of (map (\<lambda>x. (x, g x)) xs) k = (if k \<in> set xs then Some (g k) else None)"
  by (induct xs) auto

lemma maps_Val_set:
  "set (List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i (g v)) is) xs)
   = (\<lambda>(v, i). output.Val i (g v)) ` {(v, i). \<exists>is. (v, is) \<in> set xs \<and> i \<in> set is}"
  by force

lemma Val_image_eq_iff:
  "((\<lambda>(v, i). output.Val i v) ` A = (\<lambda>(v, i). output.Val i v) ` B) \<longleftrightarrow> A = B"
proof -
  have "inj_on (\<lambda>(v, i). output.Val i v) (A \<union> B)"
    by (auto intro!: inj_onI split: prod.splits)
  thus ?thesis by (rule inj_on_Un_image_eq_iff)
qed

lemma map_of_zip_map: "map_of (zip xs (map f xs)) k = (if k \<in> set xs then Some (f k) else None)"
proof -
  have "zip xs (map f xs) = map (\<lambda>x. (x, f x)) xs" by (induct xs) auto
  thus ?thesis by (simp add: map_of_map_self)
qed

lemma maps_concat: "List.maps f (concat xss) = concat (map (List.maps f) xss)"
  by (induct xss) auto

lemma set_maps_zip_map: "set (List.maps (\<lambda>(w, is). map (g w) is) (zip xs (map h xs))) = (\<Union>x\<in>set xs. (g x) ` set (h x))"
proof -
  have "List.maps (\<lambda>(w, is). map (g w) is) (zip xs (map h xs)) = concat (map (\<lambda>x. map (g x) (h x)) xs)"
    by (induct xs) auto
  thus ?thesis by auto
qed

lemma valid_outputs_all_Val:
  "(\<forall>x \<in> set os. \<exists>i v. x = output.Val i v \<and> W \<le> i \<and> length v = n) \<Longrightarrow> valid_outputs W n os"
proof (induct os)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  obtain i v where x: "x = output.Val i v" and wi: "W \<le> i" and lv: "length v = n" using Cons.prems by auto
  have "valid_outputs W n xs" using Cons.prems Cons.hyps by auto
  thus ?case using x wi lv by simp
qed

lemma extend_pinput_wm_pred:
  assumes "extend_pinput input \<pi> = Some \<pi>'"
  shows "wm_pred \<pi> \<le> wm_pred \<pi>'"
proof (cases input)
  case (Val p i v)
  then have "extend_pinput (pinput.Val p i v) \<pi> = Some \<pi>'" using assms by simp
  then show ?thesis by (simp add: extend_pinput_Val_wm_pred)
next
  case (Adv i)
  then have "extend_pinput (pinput.Adv i) \<pi> = Some \<pi>'" using assms by simp
  then show ?thesis using extend_pinput_Adv_wm_pred extend_pinput_Adv_wm_pred_le by fastforce
next
  case (TS i t)
  then have "extend_pinput (pinput.TS i t) \<pi> = Some \<pi>'" using assms by simp
  then show ?thesis by (simp add: extend_pinput_TS_wm_pred)
next
  case (Cmp i)
  then have "extend_pinput (pinput.Cmp i) \<pi> = Some \<pi>'" using assms by simp
  then show ?thesis by (simp add: extend_pinput_Cmp)
qed

lemma finite_ooo\<tau>: "finite {i. ooo\<tau> \<pi> i \<noteq> None}"
  by (rule finite_subset[of _ "{0..< ooolength \<pi>}"])
     (auto simp: ooo\<tau>_Some_le_ooolength)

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

lemma extend_pinput_ooo\<tau>_Some: "extend_pinput input \<pi> = Some \<pi>' \<Longrightarrow> ooo\<tau> \<pi> k = Some \<tau>' \<Longrightarrow> ooo\<tau> \<pi>' k = Some \<tau>'"
  by (transfer fixing: input k \<tau>')
    (auto split: if_splits pinput.splits simp: Let_def wm_pred.abs_eq ooolength.abs_eq ooo\<tau>.abs_eq eq_onp_def nth_append
    safe_list_update_def nth_list_update_alt)

lemma ooolower_ge: "k < j \<Longrightarrow> ooo\<tau> \<pi> k = Some \<tau>' \<Longrightarrow> \<tau>' \<le> ooolower \<pi> j"
  unfolding ooolower_def using nat_less_le
  by (subst Max_ge_iff) (fastforce simp: Option.these_def)+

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
  by (auto simp: Option.these_def image_iff intro!: Min_antimono, metis extend_pinput_ooo\<tau>_Some ooo\<tau>_Some_le_ooolength option.distinct(1), rule finite_surj[where f="enat o the o ooo\<tau> \<pi>'"], rule finite_Collect_less_nat[where k="ooolength \<pi>'"], auto)

lemma Adv_oi_iff[simp]: "input.Adv (k :: 2) i \<in> oi k' ` set out \<longleftrightarrow> (k = k' \<and> output.Adv i \<in> set out)"
proof
  assume "input.Adv k i \<in> oi k' ` set out"
  then obtain x where x1: "x \<in> set out" and x2: "input.Adv k i = oi k' x" by auto
  show "k = k' \<and> output.Adv i \<in> set out"
  proof (cases x)
    case (Val i' v')
    then show ?thesis using x2 by simp
  next
    case (Adv i')
    then show ?thesis using x1 x2 by auto
  next
    case (Cmp i')
    then show ?thesis using x2 by simp
  qed
next
  assume "k = k' \<and> output.Adv i \<in> set out"
  then show "input.Adv k i \<in> oi k' ` set out" by force
qed

lemma Val_oi_iff[simp]: "input.Val (k :: 2) i v \<in> oi k' ` set out \<longleftrightarrow> (k = k' \<and> output.Val i v \<in> set out)"
proof
  assume "input.Val k i v \<in> oi k' ` set out"
  then obtain x where x1: "x \<in> set out" and x2: "input.Val k i v = oi k' x" by auto
  show "k = k' \<and> output.Val i v \<in> set out"
  proof (cases x)
    case (Val i' v')
    then show ?thesis using x1 x2 by auto
  next
    case (Adv i')
    then show ?thesis using x2 by simp
  next
    case (Cmp i')
    then show ?thesis using x2 by simp
  qed
next
  assume "k = k' \<and> output.Val i v \<in> set out"
  then show "input.Val k i v \<in> oi k' ` set out" by force
qed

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

value "sane_union [3::nat, 4] [1, 2, 3, 4, 4, 5, 6]"

lemma sane_union_ConsL: "sane_union (x # xs) ys = x # sane_union xs (removeAll x ys)"
  by (induct ys arbitrary: xs, auto simp: sane_union_def List.union_def, metis List.insert_def append_Cons list.set_intros(2) rev.simps(2) rev_rev_ident set_ConsD set_rev)

lemma sane_union_idle: "set xs = set ys \<Longrightarrow> distinct xs \<Longrightarrow> sane_union xs ys = xs"
proof (induct xs arbitrary: ys)
  case (Cons a xs)
  from Cons(2-) show ?case
    by (auto simp: sane_union_ConsL intro!: Cons(1))
qed simp

lemma perm_tuple_map: 
  "set xs = set ys \<Longrightarrow> perm_tuple xs ys (map f xs) = map f ys"
  by (auto simp: perm_tuple_def)

lemma map_remdups_inj:
  "inj_on f (set xs) \<Longrightarrow> map f (remdups xs) = remdups (map f xs)"
  by (induct xs) (auto simp: inj_on_def)

lemma length_sane_union: "distinct xs \<Longrightarrow> length (sane_union xs ys) = card (set xs \<union> set ys)"
  by (metis distinct_card sane_union_def distinct_union distinct_rev set_sane_union)

lemma sane_union_absorb: "set ys \<subseteq> set xs \<Longrightarrow> distinct xs \<Longrightarrow> sane_union xs ys = xs"
  by (induct ys) (auto simp: sane_union_def List.union_def List.insert_def)

lemma eval_trm_tuple:
  assumes "Formula.fv_trm t \<subseteq> set attrs" and "set attrs \<subseteq> dom v"
  shows "eval_trm (Map.empty(attrs [\<mapsto>] map (the \<circ> v) attrs)) t = eval_trm v t"
proof (rule eval_trm_cong, rule ballI)
  fix x assume "x \<in> fv_trm t"
  with assms have xa: "x \<in> set attrs" and xd: "x \<in> dom v" by auto
  show "(Map.empty(attrs [\<mapsto>] map (the \<circ> v) attrs)) x = v x"
    using xa xd by (auto simp: map_upds_map_conv restrict_map_def domIff)
qed

lemma fv_tra_FilterEq:
  assumes "Formula.fv_trm t1 \<subseteq> FV_tra \<alpha>" and "Formula.fv_trm t2 \<subseteq> FV_tra \<alpha>"
  shows "fv_tra (FilterEq \<alpha> neg t1 t2) = fv_tra \<alpha>"
proof -
  have s1: "set (fvi_trm 0 t1) \<subseteq> set (fv_tra \<alpha>)" "set (fvi_trm 0 t2) \<subseteq> set (fv_tra \<alpha>)"
    using assms by (metis fv_trm_list_def set_fv_trm_list set_fv_tra)+
  show ?thesis
    using s1 distinct_fv_tra by (simp add: fv_tra_def sane_union_absorb)
qed

lemma FV_tra_FilterEq:
  assumes "Formula.fv_trm t1 \<subseteq> FV_tra \<alpha>" and "Formula.fv_trm t2 \<subseteq> FV_tra \<alpha>"
  shows "FV_tra (FilterEq \<alpha> neg t1 t2) = FV_tra \<alpha>"
  using fv_tra_FilterEq[OF assms] by (simp flip: set_fv_tra)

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

lemma fv_tra_ExtendEq_set:
  assumes "Formula.fv_trm t \<subseteq> FV_tra \<alpha>"
  shows "set (fv_tra (ExtendEq \<alpha> x t)) = insert x (FV_tra \<alpha>)"
  using assms by auto

lemma recon_valuation:
  assumes "FV_tra \<alpha> \<subseteq> dom v" and "a \<in> FV_tra \<alpha>"
  shows "(Map.empty(fv_tra \<alpha> [\<mapsto>] map (the \<circ> v) (fv_tra \<alpha>))) a = v a"
  using assms by (auto simp: map_upds_map_conv restrict_map_def domIff)

lemma all_1: "(x :: 1) = 0" by (metis (full_types) num1_eq_iff)

lemma enum_1: "(Enum.enum :: 1 list) = [0]"
proof (cases "Enum.enum :: 1 list")
  case Nil
  then show ?thesis using in_enum[of "0::1"] by simp
next
  case (Cons a as)
  then show ?thesis using enum_distinct[where 'a = 1] 
    by (cases as, auto simp: all_1 distinct_length_2_or_more, metis (full_types) all_1, metis (full_types) all_1 distinct_length_2_or_more enum_distinct)
qed

lemma fun_upd_1: "(f :: 1 \<Rightarrow> 'b)(k := y) = (\<lambda>_. y)"
  by (simp add: fun_eq_iff all_1)

lemma extend_pinput_Some_valid:
  assumes ext: "extend_pinput input \<pi> = Some \<pi>'"
  shows "valid_pinput input \<pi>"
proof (rule ccontr)
  assume nv: "\<not> valid_pinput input \<pi>"
  obtain c i where rep: "Rep_oootrace \<pi> = (c, i)" by fastforce
  have abs: "Abs_oootrace (c, i) = \<pi>" using rep by (metis Rep_oootrace_inverse)
  have "map_option Rep_oootrace (extend_pinput input \<pi>) = None"
    unfolding extend_pinput.rep_eq rep using nv by (simp add: abs)
  thus False using ext by simp
qed

lemma extend_pinput_TS_validD:
  assumes ext: "extend_pinput (pinput.TS tp t) \<pi> = Some \<pi>'"
  shows "wm_pred \<pi> \<le> tp \<and> ooo\<tau> \<pi> tp = None \<and> ooolower \<pi> tp \<le> t \<and> enat t \<le> oooupper \<pi> tp"
  using extend_pinput_Some_valid[OF ext] by simp

lemma extend_pinput_TS_ooo\<tau>':
  assumes ext: "extend_pinput (pinput.TS tp t) \<pi> = Some \<pi>'"
  shows "ooo\<tau> \<pi>' k = (if k = tp then Some t else ooo\<tau> \<pi> k)"
  using ext
  by (transfer, auto simp: Let_def safe_list_update_def nth_append nth_list_update wm_pred.abs_eq ooo\<tau>.abs_eq eq_onp_def split: if_splits option.splits)

lemma extend_pinput_TS_ooolength:
  assumes ext: "extend_pinput (pinput.TS tp t) \<pi> = Some \<pi>'"
  shows "ooolength \<pi>' = max (ooolength \<pi>) (Suc tp)"
  using ext by transfer (auto simp: Let_def safe_list_update_def wm_pred.abs_eq ooo\<tau>.abs_eq eq_onp_def split: if_splits)

lemma extend_pinput_Val_ooo\<tau>':
  assumes ext: "extend_pinput (pinput.Val p i v) \<pi> = Some \<pi>'"
  shows "ooo\<tau> \<pi>' k = ooo\<tau> \<pi> k"
  using ext
  by (transfer fixing: p i v k)
     (auto split: if_splits simp: Let_def wm_pred.abs_eq ooolength.abs_eq ooo\<tau>.abs_eq eq_onp_def
           nth_append safe_list_update_def nth_list_update_alt)

lemma extend_pinput_Adv_ooo\<tau>':
  assumes ext: "extend_pinput (pinput.Adv j) \<pi> = Some \<pi>'"
  shows "ooo\<tau> \<pi>' k = ooo\<tau> \<pi> k"
  using ext
  by (transfer fixing: j k)
     (auto split: if_splits simp: Let_def wm_pred.abs_eq ooolength.abs_eq ooo\<tau>.abs_eq eq_onp_def
           nth_append safe_list_update_def nth_list_update_alt)

lemma these_finite[simp]: "finite A \<Longrightarrow> finite (Option.these A)"
  by (simp add: Option.these_def)

lemma extend_TS_ooolower:
  assumes ext: "extend_pinput (pinput.TS tp t) \<pi> = Some \<pi>'"
  shows "ooolower \<pi>' k = (if tp \<le> k then max (ooolower \<pi> k) t else ooolower \<pi> k)"
proof -
  have tau: "\<And>m. ooo\<tau> \<pi>' m = (if m = tp then Some t else ooo\<tau> \<pi> m)" using extend_pinput_TS_ooo\<tau>'[OF ext] .
  have tnone: "ooo\<tau> \<pi> tp = None" using extend_pinput_TS_validD[OF ext] by blast
  have fin: "finite (Option.these (ooo\<tau> \<pi> ` {x. x \<le> k}))" by simp
  show ?thesis
  proof (cases "tp \<le> k")
    case True
    have img: "Option.these (ooo\<tau> \<pi>' ` {x. x \<le> k}) = insert t (Option.these (ooo\<tau> \<pi> ` {x. x \<le> k}))"
    proof (intro equalityI subsetI)
      fix u assume "u \<in> Option.these (ooo\<tau> \<pi>' ` {x. x \<le> k})"
      then obtain x where x: "x \<le> k" "ooo\<tau> \<pi>' x = Some u" by (auto simp: Option.these_def)
      show "u \<in> insert t (Option.these (ooo\<tau> \<pi> ` {x. x \<le> k}))"
        using x tau by (cases "x = tp") (auto simp: Option.these_def image_iff split: if_splits)
    next
      fix u assume "u \<in> insert t (Option.these (ooo\<tau> \<pi> ` {x. x \<le> k}))"
      then consider "u = t" | "u \<in> Option.these (ooo\<tau> \<pi> ` {x. x \<le> k})" by auto
      thus "u \<in> Option.these (ooo\<tau> \<pi>' ` {x. x \<le> k})"
      proof cases
        case 1
        have "ooo\<tau> \<pi>' tp = Some t" using tau by simp
        thus ?thesis using True 1 by (auto simp: Option.these_def image_iff)
      next
        case 2
        then obtain x where x: "x \<le> k" "ooo\<tau> \<pi> x = Some u" by (auto simp: Option.these_def)
        have "x \<noteq> tp" using x(2) tnone by auto
        hence "ooo\<tau> \<pi>' x = Some u" using tau x(2) by simp
        thus ?thesis using x(1) by (auto simp: Option.these_def image_iff)
      qed
    qed
    have "ooolower \<pi>' k = Max (insert 0 (insert t (Option.these (ooo\<tau> \<pi> ` {x. x \<le> k}))))"
      unfolding ooolower_def img ..
    also have "\<dots> = max t (Max (insert 0 (Option.these (ooo\<tau> \<pi> ` {x. x \<le> k}))))"
    proof -
      have se: "insert 0 (insert t (Option.these (ooo\<tau> \<pi> ` {x. x \<le> k}))) = insert t (insert 0 (Option.these (ooo\<tau> \<pi> ` {x. x \<le> k})))"
        by (simp add: insert_commute)
      show ?thesis unfolding se using fin by simp
    qed
    finally show ?thesis using True unfolding ooolower_def by (simp add: max.commute)
  next
    case False
    have img: "ooo\<tau> \<pi>' ` {x. x \<le> k} = ooo\<tau> \<pi> ` {x. x \<le> k}"
      using tau False by (intro image_cong) auto
    show ?thesis using False unfolding ooolower_def img by simp
  qed
qed

lemma extend_TS_oooupper:
  assumes ext: "extend_pinput (pinput.TS tp t) \<pi> = Some \<pi>'"
  shows "oooupper \<pi>' k = (if k \<le> tp then min (oooupper \<pi> k) (enat t) else oooupper \<pi> k)"
proof -
  have tau: "\<And>m. ooo\<tau> \<pi>' m = (if m = tp then Some t else ooo\<tau> \<pi> m)" using extend_pinput_TS_ooo\<tau>'[OF ext] .
  have tnone: "ooo\<tau> \<pi> tp = None" using extend_pinput_TS_validD[OF ext] by blast
  have len: "ooolength \<pi>' = max (ooolength \<pi>) (Suc tp)" using extend_pinput_TS_ooolength[OF ext] .
  have fin: "finite (Option.these (ooo\<tau> \<pi> ` {x. k \<le> x \<and> x < ooolength \<pi>}))" by simp
  show ?thesis
  proof (cases "k \<le> tp")
    case True
    have img: "Option.these (ooo\<tau> \<pi>' ` {x. k \<le> x \<and> x < ooolength \<pi>'}) = insert t (Option.these (ooo\<tau> \<pi> ` {x. k \<le> x \<and> x < ooolength \<pi>}))"
    proof (intro equalityI subsetI)
      fix u assume "u \<in> Option.these (ooo\<tau> \<pi>' ` {x. k \<le> x \<and> x < ooolength \<pi>'})"
      then obtain x where x: "k \<le> x" "x < ooolength \<pi>'" "ooo\<tau> \<pi>' x = Some u" by (auto simp: Option.these_def)
      show "u \<in> insert t (Option.these (ooo\<tau> \<pi> ` {x. k \<le> x \<and> x < ooolength \<pi>}))"
      proof (cases "x = tp")
        case True thus ?thesis using x(3) tau by simp
      next
        case False
        hence tx: "ooo\<tau> \<pi> x = Some u" using x(3) tau by simp
        have "x < ooolength \<pi>" using tx ooo\<tau>_beyond by (metis linorder_not_less option.distinct(1))
        thus ?thesis using x(1) tx by (auto simp: Option.these_def image_iff)
      qed
    next
      fix u assume "u \<in> insert t (Option.these (ooo\<tau> \<pi> ` {x. k \<le> x \<and> x < ooolength \<pi>}))"
      then consider "u = t" | "u \<in> Option.these (ooo\<tau> \<pi> ` {x. k \<le> x \<and> x < ooolength \<pi>})" by auto
      thus "u \<in> Option.these (ooo\<tau> \<pi>' ` {x. k \<le> x \<and> x < ooolength \<pi>'})"
      proof cases
        case 1
        have m1: "ooo\<tau> \<pi>' tp = Some t" using tau by simp
        have m2: "tp < ooolength \<pi>'" using len by simp
        show ?thesis using m1 m2 True 1 by (auto simp: Option.these_def image_iff)
      next
        case 2
        then obtain x where x: "k \<le> x" "x < ooolength \<pi>" "ooo\<tau> \<pi> x = Some u" by (auto simp: Option.these_def)
        have "x \<noteq> tp" using x(3) tnone by auto
        hence "ooo\<tau> \<pi>' x = Some u" using tau x(3) by simp
        moreover have "x < ooolength \<pi>'" using x(2) len by simp
        ultimately show ?thesis using x(1) by (auto simp: Option.these_def image_iff)
      qed
    qed
    have "oooupper \<pi>' k = Min (insert \<infinity> (enat ` insert t (Option.these (ooo\<tau> \<pi> ` {x. k \<le> x \<and> x < ooolength \<pi>}))))"
      unfolding oooupper_def img ..
    also have "\<dots> = min (enat t) (Min (insert \<infinity> (enat ` Option.these (ooo\<tau> \<pi> ` {x. k \<le> x \<and> x < ooolength \<pi>}))))"
    proof -
      have se: "insert \<infinity> (enat ` insert t (Option.these (ooo\<tau> \<pi> ` {x. k \<le> x \<and> x < ooolength \<pi>})))
              = insert (enat t) (insert \<infinity> (enat ` Option.these (ooo\<tau> \<pi> ` {x. k \<le> x \<and> x < ooolength \<pi>})))"
        by (auto simp: insert_commute)
      show ?thesis unfolding se using fin by simp
    qed
    finally show ?thesis using True unfolding oooupper_def by (simp add: min.commute)
  next
    case False
    have img: "Option.these (ooo\<tau> \<pi>' ` {x. k \<le> x \<and> x < ooolength \<pi>'}) = Option.these (ooo\<tau> \<pi> ` {x. k \<le> x \<and> x < ooolength \<pi>})"
    proof (intro equalityI subsetI)
      fix u assume "u \<in> Option.these (ooo\<tau> \<pi>' ` {x. k \<le> x \<and> x < ooolength \<pi>'})"
      then obtain x where x: "k \<le> x" "x < ooolength \<pi>'" "ooo\<tau> \<pi>' x = Some u" by (auto simp: Option.these_def)
      have "x \<noteq> tp" using x(1) False by auto
      hence tx: "ooo\<tau> \<pi> x = Some u" using x(3) tau by simp
      have "x < ooolength \<pi>" using tx ooo\<tau>_beyond by (metis linorder_not_less option.distinct(1))
      thus "u \<in> Option.these (ooo\<tau> \<pi> ` {x. k \<le> x \<and> x < ooolength \<pi>})" using x(1) tx by (auto simp: Option.these_def image_iff)
    next
      fix u assume "u \<in> Option.these (ooo\<tau> \<pi> ` {x. k \<le> x \<and> x < ooolength \<pi>})"
      then obtain x where x: "k \<le> x" "x < ooolength \<pi>" "ooo\<tau> \<pi> x = Some u" by (auto simp: Option.these_def)
      have "x \<noteq> tp" using x(3) tnone by auto
      hence "ooo\<tau> \<pi>' x = Some u" using tau x(3) by simp
      moreover have "x < ooolength \<pi>'" using x(2) len by simp
      ultimately show "u \<in> Option.these (ooo\<tau> \<pi>' ` {x. k \<le> x \<and> x < ooolength \<pi>'})" using x(1) by (auto simp: Option.these_def image_iff)
    qed
    show ?thesis using False unfolding oooupper_def img by simp
  qed
qed

lemma valid_inputs_TS_front: "valid_inputs f attrs (ii input @ is) = valid_inputs f attrs is"
  by (cases input) auto

lemma batch_adv_bound:
  assumes adv\<alpha>: "valid_Adv {i. output.Adv i \<in> set out_\<alpha>} (wm \<pi> \<alpha>) (wm \<pi>' \<alpha>)"
      and adv\<beta>: "valid_Adv {i. output.Adv i \<in> set out_\<beta>} (wm \<pi> \<beta>) (wm \<pi>' \<beta>)"
      and mem: "input.Adv k i \<in> set (map (oi 2) out_\<beta> @ map (oi 1) out_\<alpha>)"
  shows "i \<le> wm_pred \<pi>'"
proof -
  have "output.Adv i \<in> set out_\<beta> \<or> output.Adv i \<in> set out_\<alpha>"
  proof -
    from mem obtain x where "(x \<in> set out_\<beta> \<and> input.Adv k i = oi 2 x) \<or> (x \<in> set out_\<alpha> \<and> input.Adv k i = oi 1 x)" by auto
    thus ?thesis by (cases x) auto
  qed
  hence "i \<le> wm \<pi>' \<beta> \<or> i \<le> wm \<pi>' \<alpha>" using adv\<alpha> adv\<beta> unfolding valid_Adv_def subset_iff by auto
  thus ?thesis using wm_wm_pred[of \<pi>' \<beta>] wm_wm_pred[of \<pi>' \<alpha>] by auto
qed

lemma in_oi_TS: "input.TS tp ts \<notin> set (map (oi k') os)"
proof (induct os)
  case Nil show ?case by simp
next
  case (Cons a os) thus ?case by (cases a) auto
qed

lemma ii_no_Val: "input.Val k i v \<notin> set (ii input)" by (cases input) auto
lemma ii_no_Adv: "input.Adv k i \<notin> set (ii input)" by (cases input) auto

lemma perm_tuple_cancel:
  assumes dxs: "distinct xs" and sub: "set xs \<subseteq> set ys" and len: "length v = length xs"
  shows "perm_tuple ys xs (perm_tuple xs ys v) = v"
proof -
  have "perm_tuple ys xs (perm_tuple xs ys v) = map (\<lambda>x. perm_tuple xs ys v ! index ys x) xs"
    by (simp add: perm_tuple_def comp_def)
  also have "\<dots> = map (\<lambda>x. v ! index xs x) xs"
  proof (intro list.map_cong0)
    fix x assume xin: "x \<in> set xs"
    have xys: "x \<in> set ys" using xin sub by blast
    have "perm_tuple xs ys v ! index ys x = v ! (map (index xs) ys ! index ys x)"
      unfolding perm_tuple_def by (intro nth_map) (simp add: xys index_less_size_conv)
    also have "\<dots> = v ! index xs (ys ! index ys x)"
      by (simp add: xys index_less_size_conv)
    also have "\<dots> = v ! index xs x" by (simp add: xys)
    finally show "perm_tuple xs ys v ! index ys x = v ! index xs x" .
  qed
  also have "\<dots> = v"
    by (rule nth_equalityI) (auto simp: len dxs index_nth_id)
  finally show ?thesis .
qed

lemma wm_pred_oooempty[simp]: "wm_pred oooempty = 0"
  by transfer auto

lemma wm_oooempty[simp]: "wm oooempty \<alpha> = 0"
  by (metis le_zero_eq wm_pred_oooempty wm_wm_pred)

lemma ooomon_oooempty: "\<not> ooomon oooempty v i \<alpha>"
  by (induct \<alpha> arbitrary: v i) (auto split: nat.splits)

lemma oooverdicts_oooempty[simp]: "oooverdicts oooempty \<alpha> = {}"
  unfolding oooverdicts_def
  by (auto simp: ooomon_oooempty)

lemma valid_Adv_trans:
  assumes "valid_Adv A m m1" and "valid_Adv B m1 m2" and "m \<le> m1" and "m1 \<le> m2"
  shows "valid_Adv (A \<union> B) m m2"
  using assms unfolding valid_Adv_def subset_iff by auto

lemma valid_Adv_imp_le: "valid_Adv A m m' \<Longrightarrow> m \<le> m'"
  by (cases "m \<le> m'") (auto simp: valid_Adv_def)


text \<open>The prefix trace as a per-time-point trace: the completed set is exactly the prefix
  below @{const wm_pred}.  Together with @{const rt_of_ctrace} this will close the triangle to
  the refined trace, and it is what makes every migrated statement collapse to the old one on
  gap-free inputs.\<close>

lift_definition ctrace_of_oootrace :: "'a oootrace \<Rightarrow> 'a ctrace" is
  "\<lambda>(complete, incomplete). (map (apsnd Some) complete @ incomplete, {i. i < length complete})"
  by (auto simp: comp_def nth_append apsnd_def map_prod_def split_beta)

lemma cdset_ctrace_of_oootrace: "cdset (ctrace_of_oootrace \<pi>) = {i. i < wm_pred \<pi>}"
  by transfer auto

lemma clength_ctrace_of_oootrace: "clength (ctrace_of_oootrace \<pi>) = ooolength \<pi>"
  by transfer auto

lemma c\<Gamma>_ctrace_of_oootrace: "c\<Gamma> (ctrace_of_oootrace \<pi>) i = ooo\<Gamma> \<pi> i"
  by transfer
     (auto simp: nth_append apsnd_def map_prod_def split_beta comp_def Let_def not_less
           split: if_splits)

lemma c\<tau>_ctrace_of_oootrace: "c\<tau> (ctrace_of_oootrace \<pi>) i = ooo\<tau> \<pi> i"
  by transfer
     (auto simp: nth_append apsnd_def map_prod_def split_beta comp_def Let_def not_less
           split: if_splits)

section \<open>Extending the per-time-point trace\<close>

text \<open>The refined input protocol.  Facts and timestamps land in the flat time-point list exactly
  as they landed in the prefix trace, except that the prefix band conditions disappear: a fact
  is legal at any time-point that is not yet complete, and a timestamp only has to respect its
  neighbours.  The scalar @{const pinput.Adv} token has no meaning here \<comment> \<open>a scalar advance is
  represented by the batch of its per-time-point completion claims\<close> and the new
  @{const pinput.Cmp} claim is legal exactly when the time-point's timestamp is known and the
  time-point is not already complete.  A completion claim moves nothing, so the repartition
  argument that made the prefix @{const pinput.Adv} case expensive has no counterpart here.\<close>

abbreviation clower :: "'a ctrace \<Rightarrow> nat \<Rightarrow> nat" where
  "clower \<pi> \<equiv> rlower (rt_of_ctrace \<pi>)"

abbreviation cupper :: "'a ctrace \<Rightarrow> nat \<Rightarrow> enat" where
  "cupper \<pi> \<equiv> rupper (rt_of_ctrace \<pi>)"

lemma c\<tau>_Some_clength: "c\<tau> \<pi> i \<noteq> None \<Longrightarrow> i < clength \<pi>"
  by transfer (auto split: if_splits)

lemma clower_ge_le: "k \<le> i \<Longrightarrow> c\<tau> \<pi> k = Some s \<Longrightarrow> s \<le> clower \<pi> i"
  unfolding rlower_def
  by (subst Max_ge_iff) (fastforce simp: Option.these_def r\<tau>_rt_of_ctrace image_iff)+

lemma cupper_le_ge:
  assumes a: "i \<le> k" and b: "k < clength \<pi>" and c: "c\<tau> \<pi> k = Some s"
  shows "cupper \<pi> i \<le> enat s"
proof -
  have fin: "finite {x. i \<le> x \<and> x < rlength (rt_of_ctrace \<pi>)}"
    by (rule finite_subset[of _ "{..< rlength (rt_of_ctrace \<pi>)}"]) auto
  have mem: "enat s \<in> insert \<infinity>
      (enat ` Option.these (r\<tau> (rt_of_ctrace \<pi>) ` {x. i \<le> x \<and> x < rlength (rt_of_ctrace \<pi>)}))"
    using a b c by (fastforce simp: Option.these_def r\<tau>_rt_of_ctrace rlength_rt_of_ctrace image_iff)
  show ?thesis
    unfolding rupper_def
    by (intro Min_le) (use fin mem in \<open>auto simp: Option.these_def\<close>)
qed

fun valid_rinput :: "'a pinput \<Rightarrow> (Formula.name \<times> 'a list) ctrace \<Rightarrow> bool" where
  "valid_rinput (pinput.Val p i v) \<pi> = ((p, v) \<notin> c\<Gamma> \<pi> i \<and> i \<notin> cdset \<pi>)"
| "valid_rinput (pinput.Adv i) \<pi> = False"
| "valid_rinput (pinput.TS i t) \<pi> = (c\<tau> \<pi> i = None \<and> clower \<pi> i \<le> t \<and> enat t \<le> cupper \<pi> i)"
| "valid_rinput (pinput.Cmp i) \<pi> = (c\<tau> \<pi> i \<noteq> None \<and> i \<notin> cdset \<pi>)"

lift_definition extend_rinput ::
  "'a pinput \<Rightarrow> (Formula.name \<times> 'a list) ctrace \<Rightarrow> (Formula.name \<times> 'a list) ctrace option" is
  "\<lambda>input (tps, dset). if valid_rinput input (Abs_ctrace (tps, dset))
     then Some (case input of
       pinput.Val p i v \<Rightarrow> (safe_list_update tps i (map_prod (insert (p, v)) id), dset)
     | pinput.Adv i \<Rightarrow> (tps, dset)
     | pinput.TS i t \<Rightarrow> (safe_list_update tps i (map_prod id (case_option (Some t) Some)), dset)
     | pinput.Cmp i \<Rightarrow> (tps, insert i dset))
     else None"
proof (goal_cases)
  case (1 input prod)
  obtain tps dset where prod: "prod = (tps, dset)" by fastforce
  let ?\<pi> = "Abs_ctrace (tps, dset)"
  from 1 prod have srt: "sorted (map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) tps))"
    and dinv: "\<forall>j \<in> dset. j < length tps \<and> snd (tps ! j) \<noteq> None" by auto
  have ct: "\<And>j. c\<tau> ?\<pi> j = (if j < length tps then snd (tps ! j) else None)"
    using 1 prod by (simp add: c\<tau>.abs_eq eq_onp_def)
  have cd: "cdset ?\<pi> = dset"
    using 1 prod by (simp add: cdset.abs_eq eq_onp_def)
  have cl: "clength ?\<pi> = length tps"
    using 1 prod by (simp add: clength.abs_eq eq_onp_def)
  show ?case
  proof (cases "valid_rinput input ?\<pi>")
    case False
    with prod show ?thesis by simp
  next
    case valid: True
    show ?thesis
    proof (cases input)
      case (Adv i)
      with valid show ?thesis by simp
    next
      case (Cmp i)
      from valid Cmp have tn: "c\<tau> ?\<pi> i \<noteq> None" and nd: "i \<notin> dset" by (simp_all add: cd)
      have mem: "i < length tps" "snd (tps ! i) \<noteq> None"
        using tn unfolding ct by (auto split: if_splits)
      show ?thesis using prod valid Cmp srt dinv mem by auto
    next
      case (Val p i v)
      let ?u = "safe_list_update tps i (map_prod (insert (p, v)) id)"
      have filteq: "map (the \<circ> snd) (filter (\<lambda>x. \<exists>y. snd x = Some y) ?u)
                  = map (the \<circ> snd) (filter (\<lambda>x. \<exists>y. snd x = Some y) tps)"
      proof (cases "i < length tps")
        case True
        then have "?u = tps[i := map_prod (insert (p, v)) id (tps ! i)]"
          by (simp add: safe_list_update_def)
        then show ?thesis using True by (simp add: map_filter_list_update)
      next
        case False
        then have "?u = (tps @ replicate (i - length tps) ({}, None)) @ [({(p, v)}, None)]"
          by (simp add: safe_list_update_def map_prod_def)
        then show ?thesis by simp
      qed
      have g2: "sorted (map (the \<circ> snd) (filter (\<lambda>x. \<exists>y. snd x = Some y) ?u))"
        using srt filteq by simp
      have g1: "\<forall>j \<in> dset. j < length ?u \<and> snd (?u ! j) \<noteq> None"
      proof
        fix j assume j: "j \<in> dset"
        have jl: "j < length tps" and js: "snd (tps ! j) \<noteq> None" using dinv j by auto
        have len: "length tps \<le> length ?u" by (simp add: safe_list_update_def)
        have "snd (?u ! j) = snd (tps ! j)"
          using jl by (auto simp: safe_list_update_def nth_append nth_list_update_alt
                            map_prod_def split_beta)
        thus "j < length ?u \<and> snd (?u ! j) \<noteq> None" using jl js len by simp
      qed
      show ?thesis using prod valid Val g1 g2 by auto
    next
      case (TS i t)
      let ?u = "safe_list_update tps i (map_prod id (case_option (Some t) Some))"
      from valid TS have tnone: "c\<tau> ?\<pi> i = None"
        and lo: "clower ?\<pi> i \<le> t" and hi: "enat t \<le> cupper ?\<pi> i" by simp_all
      have bound_le: "\<And>k s. k \<le> i \<Longrightarrow> c\<tau> ?\<pi> k = Some s \<Longrightarrow> s \<le> t"
      proof -
        fix k s assume a: "k \<le> i" and c: "c\<tau> ?\<pi> k = Some s"
        have "s \<le> clower ?\<pi> i" using a c by (meson clower_ge_le)
        from order_trans[OF this lo] show "s \<le> t" .
      qed
      have bound_ge: "\<And>k s. i \<le> k \<Longrightarrow> k < length tps \<Longrightarrow> c\<tau> ?\<pi> k = Some s \<Longrightarrow> t \<le> s"
      proof -
        fix k s assume a: "i \<le> k" and b: "k < length tps" and c: "c\<tau> ?\<pi> k = Some s"
        have "k < clength ?\<pi>" using b cl by simp
        hence "cupper ?\<pi> i \<le> enat s" using a c by (meson cupper_le_ge)
        from order_trans[OF hi this] show "t \<le> s" by simp
      qed
      show ?thesis
      proof (cases "i < length tps")
        case True
        have si: "snd (tps ! i) = None" using tnone True unfolding ct by (simp split: if_splits)
        have u_eq: "?u = take i tps @ (fst (tps ! i), Some t) # drop (Suc i) tps"
          using True si
          by (simp add: safe_list_update_def upd_conv_take_nth_drop map_prod_def prod.case_eq_if)
        have dropi: "drop i tps = tps ! i # drop (Suc i) tps"
          using True by (simp add: Cons_nth_drop_Suc)
        have kn_split: "map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) tps)
             = map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) (take i tps))
             @ map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) (drop (Suc i) tps))"
        proof -
          have "filter (\<lambda>x. snd x \<noteq> None) tps
              = filter (\<lambda>x. snd x \<noteq> None) (take i tps) @ filter (\<lambda>x. snd x \<noteq> None) (drop i tps)"
            by (metis append_take_drop_id filter_append)
          thus ?thesis using dropi si by simp
        qed
        have kn_u: "map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) ?u)
             = map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) (take i tps))
             @ t # map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) (drop (Suc i) tps))"
          by (simp add: u_eq o_def)
        have before_le: "\<forall>x \<in> set (map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) (take i tps))). x \<le> t"
        proof (intro ballI)
          fix x assume "x \<in> set (map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) (take i tps)))"
          then obtain m where m: "m < i" "m < length tps" "snd (tps ! m) = Some x"
            using kn_set_take by fast
          have "m \<le> i" using m(1) by simp
          moreover have "c\<tau> ?\<pi> m = Some x" using m by (simp add: ct)
          ultimately show "x \<le> t" by (rule bound_le)
        qed
        have after_ge: "\<forall>y \<in> set (map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) (drop (Suc i) tps))). t \<le> y"
        proof (intro ballI)
          fix y assume "y \<in> set (map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) (drop (Suc i) tps)))"
          then obtain m where m: "Suc i \<le> m" "m < length tps" "snd (tps ! m) = Some y"
            using kn_set_drop by fast
          have "i \<le> m" using m(1) by simp
          moreover have "m < length tps" using m(2) .
          moreover have "c\<tau> ?\<pi> m = Some y" using m by (simp add: ct)
          ultimately show "t \<le> y" by (rule bound_ge)
        qed
        have g2: "sorted (map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) ?u))"
          unfolding kn_u
          by (rule sorted_insert_mid) (use srt[unfolded kn_split] before_le after_ge in simp_all)
        have g1: "\<forall>j \<in> dset. j < length ?u \<and> snd (?u ! j) \<noteq> None"
        proof
          fix j assume j: "j \<in> dset"
          have jl: "j < length tps" and js: "snd (tps ! j) \<noteq> None" using dinv j by auto
          show "j < length ?u \<and> snd (?u ! j) \<noteq> None"
            using jl js True
            by (auto simp: safe_list_update_def nth_list_update_alt map_prod_def split_beta
                     split: option.splits)
        qed
        show ?thesis using prod valid TS g1 g2 by auto
      next
        case False
        have u_eq2: "?u = (tps @ replicate (i - length tps) ({}, None)) @ [({}, Some t)]"
          using False by (simp add: safe_list_update_def map_prod_def)
        have kn_u2: "map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) ?u)
                   = map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) tps) @ [t]"
          by (simp add: u_eq2 o_def filter_empty_conv)
        have allkn_le: "\<forall>x \<in> set (map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) tps)). x \<le> t"
        proof (intro ballI)
          fix x assume "x \<in> set (map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) tps))"
          then obtain m where m: "m < length tps" "snd (tps ! m) = Some x"
            using kn_set_nth by fast
          have "m \<le> i" using m(1) False by simp
          moreover have "c\<tau> ?\<pi> m = Some x" using m by (simp add: ct)
          ultimately show "x \<le> t" by (rule bound_le)
        qed
        have g2: "sorted (map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) ?u))"
          unfolding kn_u2
          by (rule sorted_insert_mid[where b="[]"]) (use srt allkn_le in simp_all)
        have g1: "\<forall>j \<in> dset. j < length ?u \<and> snd (?u ! j) \<noteq> None"
        proof
          fix j assume j: "j \<in> dset"
          have jl: "j < length tps" and js: "snd (tps ! j) \<noteq> None" using dinv j by auto
          show "j < length ?u \<and> snd (?u ! j) \<noteq> None"
            using jl js by (auto simp: u_eq2 nth_append)
        qed
        show ?thesis using prod valid TS g1 g2 by auto
      qed
    qed
  qed
qed

lemma extend_rinput_Some_valid:
  assumes ext: "extend_rinput input \<pi> = Some \<pi>'"
  shows "valid_rinput input \<pi>"
proof (rule ccontr)
  assume nv: "\<not> valid_rinput input \<pi>"
  obtain tps dset where rep: "Rep_ctrace \<pi> = (tps, dset)" by fastforce
  have abs: "Abs_ctrace (tps, dset) = \<pi>" using rep by (metis Rep_ctrace_inverse)
  have "map_option Rep_ctrace (extend_rinput input \<pi>) = None"
    unfolding extend_rinput.rep_eq rep using nv by (simp add: abs)
  thus False using ext by simp
qed

lemma extend_rinput_valid_Some:
  assumes v: "valid_rinput input \<pi>"
  shows "\<exists>\<pi>'. extend_rinput input \<pi> = Some \<pi>'"
proof -
  obtain tps dset where rep: "Rep_ctrace \<pi> = (tps, dset)" by fastforce
  have abs: "Abs_ctrace (tps, dset) = \<pi>" using rep by (metis Rep_ctrace_inverse)
  have "map_option Rep_ctrace (extend_rinput input \<pi>) \<noteq> None"
    unfolding extend_rinput.rep_eq rep using v by (simp add: abs)
  thus ?thesis by auto
qed

lemma extend_rinput_Adv: "extend_rinput (pinput.Adv i) \<pi> = None"
  by (cases "extend_rinput (pinput.Adv i) \<pi>") (auto dest: extend_rinput_Some_valid)

lemma extend_rinput_TS_validD:
  "extend_rinput (pinput.TS i t) \<pi> = Some \<pi>' \<Longrightarrow>
     c\<tau> \<pi> i = None \<and> clower \<pi> i \<le> t \<and> enat t \<le> cupper \<pi> i"
  by (drule extend_rinput_Some_valid) simp

lemma extend_rinput_Cmp_validD:
  "extend_rinput (pinput.Cmp i) \<pi> = Some \<pi>' \<Longrightarrow> c\<tau> \<pi> i \<noteq> None \<and> i \<notin> cdset \<pi>"
  by (drule extend_rinput_Some_valid) simp

text \<open>The accessor family, exactly parallel to the @{const extend_pinput} one.  The
  @{const pinput.Cmp} lemmas are the point of the exercise: a completion claim changes the
  completed set and nothing else.\<close>

lemma extend_rinput_Cmp_cdset:
  "extend_rinput (pinput.Cmp i) \<pi> = Some \<pi>' \<Longrightarrow> cdset \<pi>' = insert i (cdset \<pi>)"
  by (transfer fixing: i) (auto split: if_splits simp: eq_onp_def)

lemma extend_rinput_Cmp_c\<Gamma>:
  "extend_rinput (pinput.Cmp i) \<pi> = Some \<pi>' \<Longrightarrow> c\<Gamma> \<pi>' j = c\<Gamma> \<pi> j"
  by (transfer fixing: i j) (auto split: if_splits simp: eq_onp_def)

lemma extend_rinput_Cmp_c\<tau>:
  "extend_rinput (pinput.Cmp i) \<pi> = Some \<pi>' \<Longrightarrow> c\<tau> \<pi>' j = c\<tau> \<pi> j"
  by (transfer fixing: i j) (auto split: if_splits simp: eq_onp_def)

lemma extend_rinput_Cmp_clength:
  "extend_rinput (pinput.Cmp i) \<pi> = Some \<pi>' \<Longrightarrow> clength \<pi>' = clength \<pi>"
  by (transfer fixing: i) (auto split: if_splits simp: eq_onp_def)

lemma extend_rinput_Val_rep:
  assumes ext: "extend_rinput (pinput.Val p i v) \<pi> = Some \<pi>'"
    and rep: "Rep_ctrace \<pi> = (tps, dset)"
  shows "Rep_ctrace \<pi>' = (safe_list_update tps i (map_prod (insert (p, v)) id), dset)"
proof -
  have abs: "Abs_ctrace (tps, dset) = \<pi>" using rep by (metis Rep_ctrace_inverse)
  have vl: "valid_rinput (pinput.Val p i v) \<pi>" by (rule extend_rinput_Some_valid[OF ext])
  have "map_option Rep_ctrace (extend_rinput (pinput.Val p i v) \<pi>)
      = Some (safe_list_update tps i (map_prod (insert (p, v)) id), dset)"
    unfolding extend_rinput.rep_eq rep using vl by (simp add: abs)
  thus ?thesis using ext by simp
qed

lemma extend_rinput_Val_c\<Gamma>':
  assumes ext: "extend_rinput (pinput.Val p i v) \<pi> = Some \<pi>'"
  shows "c\<Gamma> \<pi>' j = (if j = i then insert (p, v) (c\<Gamma> \<pi> j) else c\<Gamma> \<pi> j)"
proof -
  obtain tps dset where rep: "Rep_ctrace \<pi> = (tps, dset)" by fastforce
  let ?u = "safe_list_update tps i (map_prod (insert (p, v)) id)"
  have rep': "Rep_ctrace \<pi>' = (?u, dset)" by (rule extend_rinput_Val_rep[OF ext rep])
  have cg: "\<And>m. c\<Gamma> \<pi> m = (if m < length tps then fst (tps ! m) else {})"
    by (simp add: c\<Gamma>.rep_eq rep)
  have cg': "\<And>m. c\<Gamma> \<pi>' m = (if m < length ?u then fst (?u ! m) else {})"
    by (simp add: c\<Gamma>.rep_eq rep')
  show ?thesis
  proof (cases "i < length tps")
    case iin: True
    have u_upd: "?u = tps[i := (insert (p, v) (fst (tps ! i)), snd (tps ! i))]"
      using iin by (simp add: safe_list_update_def map_prod_def prod.case_eq_if)
    show ?thesis using iin by (simp add: cg cg' u_upd nth_list_update_alt)
  next
    case iout: False
    have u_app: "?u = (tps @ replicate (i - length tps) ({}, None)) @ [({(p, v)}, None)]"
      using iout by (simp add: safe_list_update_def map_prod_def)
    have lenA: "length (tps @ replicate (i - length tps) ({}, None)) = i"
    proof -
      have "length (tps @ replicate (i - length tps) ({}, None)) = length tps + (i - length tps)"
        by simp
      also have "\<dots> = i" using iout by presburger
      finally show ?thesis .
    qed
    have len: "length ?u = Suc i" using iout by (auto simp add: u_app lenA)
    show ?thesis
    proof (cases "j = i")
      case jeq: True
      have "?u ! i = ({(p, v)}, None)" using iout by (simp add: u_app nth_append lenA)
      moreover have "c\<Gamma> \<pi> i = {}" using iout by (simp add: cg)
      ultimately show ?thesis using jeq len by (simp add: cg')
    next
      case jne: False
      show ?thesis
      proof (cases "j < length tps")
        case jin: True
        have js: "j < Suc i" using jin iout by presburger
        have "?u ! j = tps ! j" using jin by (simp add: u_app nth_append)
        then show ?thesis using jin jne js len by (simp add: cg cg')
      next
        case jout: False
        show ?thesis
        proof (cases "j < Suc i")
          case jmid: True
          have ji: "j < i" using jmid jne by presburger
          have lt1: "j - length tps < i - length tps" using ji jout by presburger
          have "?u ! j = ({}, None)"
            using jout ji lt1 by (simp add: u_app nth_append not_less lenA)
          then show ?thesis using jout jne jmid len by (simp add: cg cg')
        next
          case jhigh: False
          then show ?thesis using jout jne len by (simp add: cg cg')
        qed
      qed
    qed
  qed
qed

lemma extend_rinput_Val_c\<tau>':
  assumes ext: "extend_rinput (pinput.Val p i v) \<pi> = Some \<pi>'"
  shows "c\<tau> \<pi>' k = c\<tau> \<pi> k"
proof -
  obtain tps dset where rep: "Rep_ctrace \<pi> = (tps, dset)" by fastforce
  let ?u = "safe_list_update tps i (map_prod (insert (p, v)) id)"
  have rep': "Rep_ctrace \<pi>' = (?u, dset)" by (rule extend_rinput_Val_rep[OF ext rep])
  have ct: "\<And>m. c\<tau> \<pi> m = (if m < length tps then snd (tps ! m) else None)"
    by (simp add: c\<tau>.rep_eq rep)
  have ct': "\<And>m. c\<tau> \<pi>' m = (if m < length ?u then snd (?u ! m) else None)"
    by (simp add: c\<tau>.rep_eq rep')
  show ?thesis
  proof (cases "i < length tps")
    case iin: True
    have u_upd: "?u = tps[i := (insert (p, v) (fst (tps ! i)), snd (tps ! i))]"
      using iin by (simp add: safe_list_update_def map_prod_def prod.case_eq_if)
    show ?thesis using iin by (simp add: ct ct' u_upd nth_list_update_alt)
  next
    case iout: False
    have u_app: "?u = (tps @ replicate (i - length tps) ({}, None)) @ [({(p, v)}, None)]"
      using iout by (simp add: safe_list_update_def map_prod_def)
    have lenA: "length (tps @ replicate (i - length tps) ({}, None)) = i"
    proof -
      have "length (tps @ replicate (i - length tps) ({}, None)) = length tps + (i - length tps)"
        by simp
      also have "\<dots> = i" using iout by presburger
      finally show ?thesis .
    qed
    have len: "length ?u = Suc i" using iout by (auto simp add: u_app lenA)
    show ?thesis
    proof (cases "k < length tps")
      case kin: True
      have ks: "k < Suc i" using kin iout by presburger
      have "?u ! k = tps ! k" using kin by (simp add: u_app nth_append)
      then show ?thesis using kin ks len by (simp add: ct ct')
    next
      case kout: False
      show ?thesis
      proof (cases "k < Suc i")
        case kmid: True
        have "snd (?u ! k) = None"
        proof (cases "k = i")
          case True
          have "?u ! k = ({(p, v)}, None)" using True iout by (simp add: u_app nth_append lenA)
          thus ?thesis by simp
        next
          case False
          have ki: "k < i" using kmid False by presburger
          have lt1: "k - length tps < i - length tps" using ki kout by presburger
          have "?u ! k = ({}, None)"
            using kout ki lt1 by (simp add: u_app nth_append not_less lenA)
          thus ?thesis by simp
        qed
        then show ?thesis using kout kmid len by (simp add: ct ct')
      next
        case khigh: False
        then show ?thesis using kout len by (simp add: ct ct')
      qed
    qed
  qed
qed

lemma extend_rinput_Val_cdset:
  "extend_rinput (pinput.Val p i v) \<pi> = Some \<pi>' \<Longrightarrow> cdset \<pi>' = cdset \<pi>"
  by (transfer fixing: p i v) (auto split: if_splits simp: eq_onp_def)

lemma extend_rinput_Val_clength:
  "extend_rinput (pinput.Val p i v) \<pi> = Some \<pi>' \<Longrightarrow> clength \<pi>' = max (clength \<pi>) (Suc i)"
  by (transfer fixing: p i v)
     (auto split: if_splits simp: eq_onp_def safe_list_update_def)

lemma extend_rinput_TS_rep:
  assumes ext: "extend_rinput (pinput.TS i t) \<pi> = Some \<pi>'"
    and rep: "Rep_ctrace \<pi> = (tps, dset)"
  shows "Rep_ctrace \<pi>' = (safe_list_update tps i (map_prod id (case_option (Some t) Some)), dset)"
proof -
  have abs: "Abs_ctrace (tps, dset) = \<pi>" using rep by (metis Rep_ctrace_inverse)
  have vl: "valid_rinput (pinput.TS i t) \<pi>" by (rule extend_rinput_Some_valid[OF ext])
  have "map_option Rep_ctrace (extend_rinput (pinput.TS i t) \<pi>)
      = Some (safe_list_update tps i (map_prod id (case_option (Some t) Some)), dset)"
    unfolding extend_rinput.rep_eq rep using vl by (simp add: abs)
  thus ?thesis using ext by simp
qed

lemma extend_rinput_TS_c\<tau>':
  assumes ext: "extend_rinput (pinput.TS i t) \<pi> = Some \<pi>'"
  shows "c\<tau> \<pi>' k = (if k = i then Some t else c\<tau> \<pi> k)"
proof -
  obtain tps dset where rep: "Rep_ctrace \<pi> = (tps, dset)" by fastforce
  let ?u = "safe_list_update tps i (map_prod id (case_option (Some t) Some))"
  have rep': "Rep_ctrace \<pi>' = (?u, dset)" by (rule extend_rinput_TS_rep[OF ext rep])
  have ct: "\<And>m. c\<tau> \<pi> m = (if m < length tps then snd (tps ! m) else None)"
    by (simp add: c\<tau>.rep_eq rep)
  have ct': "\<And>m. c\<tau> \<pi>' m = (if m < length ?u then snd (?u ! m) else None)"
    by (simp add: c\<tau>.rep_eq rep')
  have tn: "c\<tau> \<pi> i = None" using extend_rinput_TS_validD[OF ext] by blast
  show ?thesis
  proof (cases "i < length tps")
    case iin: True
    have si: "snd (tps ! i) = None" using tn iin by (simp add: ct)
    have u_upd: "?u = tps[i := (fst (tps ! i), Some t)]"
      using iin si by (simp add: safe_list_update_def map_prod_def prod.case_eq_if)
    show ?thesis using iin by (simp add: ct ct' u_upd nth_list_update_alt)
  next
    case iout: False
    have u_app: "?u = (tps @ replicate (i - length tps) ({}, None)) @ [({}, Some t)]"
      using iout by (simp add: safe_list_update_def map_prod_def)
    have lenA: "length (tps @ replicate (i - length tps) ({}, None)) = i"
    proof -
      have "length (tps @ replicate (i - length tps) ({}, None)) = length tps + (i - length tps)"
        by simp
      also have "\<dots> = i" using iout by presburger
      finally show ?thesis .
    qed
    have len: "length ?u = Suc i" using iout by (auto simp add: u_app lenA)
    show ?thesis
    proof (cases "k = i")
      case keq: True
      have "?u ! i = ({}, Some t)" using iout by (simp add: u_app nth_append lenA)
      then show ?thesis using keq len by (simp add: ct')
    next
      case kne: False
      show ?thesis
      proof (cases "k < length tps")
        case kin: True
        have ks: "k < Suc i" using kin iout by presburger
        have "?u ! k = tps ! k" using kin by (simp add: u_app nth_append)
        then show ?thesis using kin kne ks len by (simp add: ct ct')
      next
        case kout: False
        show ?thesis
        proof (cases "k < Suc i")
          case kmid: True
          have ki: "k < i" using kmid kne by presburger
          have lt1: "k - length tps < i - length tps" using ki kout by presburger
          have "?u ! k = ({}, None)"
            using kout ki lt1 by (simp add: u_app nth_append not_less lenA)
          then show ?thesis using kout kne kmid len by (simp add: ct ct')
        next
          case khigh: False
          then show ?thesis using kout kne len by (simp add: ct ct')
        qed
      qed
    qed
  qed
qed

lemma extend_rinput_TS_c\<Gamma>:
  assumes ext: "extend_rinput (pinput.TS i t) \<pi> = Some \<pi>'"
  shows "c\<Gamma> \<pi>' j = c\<Gamma> \<pi> j"
proof -
  obtain tps dset where rep: "Rep_ctrace \<pi> = (tps, dset)" by fastforce
  let ?u = "safe_list_update tps i (map_prod id (case_option (Some t) Some))"
  have rep': "Rep_ctrace \<pi>' = (?u, dset)" by (rule extend_rinput_TS_rep[OF ext rep])
  have cg: "\<And>m. c\<Gamma> \<pi> m = (if m < length tps then fst (tps ! m) else {})"
    by (simp add: c\<Gamma>.rep_eq rep)
  have cg': "\<And>m. c\<Gamma> \<pi>' m = (if m < length ?u then fst (?u ! m) else {})"
    by (simp add: c\<Gamma>.rep_eq rep')
  show ?thesis
  proof (cases "i < length tps")
    case iin: True
    have u_upd: "?u = tps[i := (fst (tps ! i), case_option (Some t) Some (snd (tps ! i)))]"
      using iin by (simp add: safe_list_update_def map_prod_def prod.case_eq_if)
    show ?thesis using iin by (simp add: cg cg' u_upd nth_list_update_alt)
  next
    case iout: False
    have u_app: "?u = (tps @ replicate (i - length tps) ({}, None)) @ [({}, Some t)]"
      using iout by (simp add: safe_list_update_def map_prod_def)
    have lenA: "length (tps @ replicate (i - length tps) ({}, None)) = i"
    proof -
      have "length (tps @ replicate (i - length tps) ({}, None)) = length tps + (i - length tps)"
        by simp
      also have "\<dots> = i" using iout by presburger
      finally show ?thesis .
    qed
    have len: "length ?u = Suc i" using iout by (auto simp add: u_app lenA)
    show ?thesis
    proof (cases "j = i")
      case jeq: True
      have "?u ! i = ({}, Some t)" using iout by (simp add: u_app nth_append lenA)
      then show ?thesis using jeq iout len by (simp add: cg cg')
    next
      case jne: False
      show ?thesis
      proof (cases "j < length tps")
        case jin: True
        have js: "j < Suc i" using jin iout by presburger
        have "?u ! j = tps ! j" using jin by (simp add: u_app nth_append)
        then show ?thesis using jin js len by (simp add: cg cg')
      next
        case jout: False
        show ?thesis
        proof (cases "j < Suc i")
          case jmid: True
          have ji: "j < i" using jmid jne by presburger
          have lt1: "j - length tps < i - length tps" using ji jout by presburger
          have "?u ! j = ({}, None)"
            using jout ji lt1 by (simp add: u_app nth_append not_less lenA)
          then show ?thesis using jout jmid len by (simp add: cg cg')
        next
          case jhigh: False
          then show ?thesis using jout len by (simp add: cg cg')
        qed
      qed
    qed
  qed
qed

lemma extend_rinput_TS_cdset:
  "extend_rinput (pinput.TS i t) \<pi> = Some \<pi>' \<Longrightarrow> cdset \<pi>' = cdset \<pi>"
  by (transfer fixing: i t) (auto split: if_splits simp: eq_onp_def)

lemma extend_rinput_TS_clength:
  "extend_rinput (pinput.TS i t) \<pi> = Some \<pi>' \<Longrightarrow> clength \<pi>' = max (clength \<pi>) (Suc i)"
  by (transfer fixing: i t)
     (auto split: if_splits simp: eq_onp_def safe_list_update_def)

text \<open>The growth capstone: every legal refined input extends the refined view of the trace.
  This is what feeds the monotonicity of every reachable-window notion \<comment> \<open>@{thm rreach_rextends}
  and friends apply directly\<close> and it is the semantic content of ``a completion claim moves
  nothing''.\<close>

lemma extend_rinput_rextends:
  assumes ext: "extend_rinput input \<pi> = Some \<pi>'"
  shows "rextends (rt_of_ctrace \<pi>') (rt_of_ctrace \<pi>)"
proof -
  have v: "valid_rinput input \<pi>" by (rule extend_rinput_Some_valid[OF ext])
  show ?thesis
  proof (cases input)
    case (Val p i v)
    show ?thesis
      unfolding rextends_def rlength_rt_of_ctrace r\<Gamma>_rt_of_ctrace r\<tau>_rt_of_ctrace
                rsettled_rt_of_ctrace
      using extend_rinput_Val_clength[OF ext[unfolded Val]]
            extend_rinput_Val_c\<Gamma>'[OF ext[unfolded Val]]
            extend_rinput_Val_c\<tau>'[OF ext[unfolded Val]]
            extend_rinput_Val_cdset[OF ext[unfolded Val]]
      by auto
  next
    case (Adv i)
    with v show ?thesis by simp
  next
    case (TS i t)
    have tn: "c\<tau> \<pi> i = None" using v unfolding TS by simp
    show ?thesis
      unfolding rextends_def rlength_rt_of_ctrace r\<Gamma>_rt_of_ctrace r\<tau>_rt_of_ctrace
                rsettled_rt_of_ctrace
      using extend_rinput_TS_clength[OF ext[unfolded TS]]
            extend_rinput_TS_c\<Gamma>[OF ext[unfolded TS]]
            extend_rinput_TS_c\<tau>'[OF ext[unfolded TS]]
            extend_rinput_TS_cdset[OF ext[unfolded TS]] tn
      by (auto split: if_splits)
  next
    case (Cmp i)
    show ?thesis
      unfolding rextends_def rlength_rt_of_ctrace r\<Gamma>_rt_of_ctrace r\<tau>_rt_of_ctrace
                rsettled_rt_of_ctrace
      using extend_rinput_Cmp_clength[OF ext[unfolded Cmp]]
            extend_rinput_Cmp_c\<Gamma>[OF ext[unfolded Cmp]]
            extend_rinput_Cmp_c\<tau>[OF ext[unfolded Cmp]]
            extend_rinput_Cmp_cdset[OF ext[unfolded Cmp]]
      by auto
  qed
qed

lemma extend_rinput_Cmp_tp_complete:
  "extend_rinput (pinput.Cmp i) \<pi> = Some \<pi>' \<Longrightarrow>
     tp_complete (rt_of_ctrace \<pi>') j \<longleftrightarrow> j = i \<or> tp_complete (rt_of_ctrace \<pi>) j"
  by (simp add: tp_complete_rt_of_ctrace extend_rinput_Cmp_cdset)

type_synonym 'a settled = "tra \<Rightarrow> ((nat \<rightharpoonup> 'a) \<times> nat) set"

definition tp_settled :: "(tra \<Rightarrow> nat set) \<Rightarrow> event_data settled" where
  "tp_settled D \<alpha> = {(v, i). i \<in> D \<alpha>}"

text \<open>Note that @{term D} is indexed by the formula, exactly as the watermark is.  A single set
  of time-points shared by all formulas would not do: @{const Next} would force it to be closed
  under successor and @{const Prev} under predecessor, hence empty or everything, and everything
  is impossible on a trace of finite length.  The watermark avoids this by shrinking as it
  passes a temporal operator, and any per-time-point notion has to do the same.

  The conditions below are a SUFFICIENT condition for coherence at such a family, not literally
  the specialisation of the verdict-level coherence conditions to it.  They differ in the base case: the
  specialisation would ask only that the facts named by the formula's own argument list be
  settled, whereas @{const tp_complete} asks that the whole time-point be, which is the notion
  the section is about and the stronger of the two.  Everything below is stated against the
  stronger reading.

  With that said, every valuation disappears, and one condition changes shape rather than merely
  losing an argument: @{const Exists} becomes the plain implication
  @{term "i \<in> D (Exists \<alpha>) \<longrightarrow> i \<in> D \<alpha>"}, with no quantifier over the witness.  That is
  the concrete advantage of settling time-points over settling keys, and it is the one place the
  two granularities trade against each other.\<close>

definition tp_coherent ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> (tra \<Rightarrow> nat set) \<Rightarrow> bool" where
  "tp_coherent \<pi> D \<longleftrightarrow>
     (\<forall>r ts i. i \<in> D (Pred r ts) \<longrightarrow> tp_complete \<pi> i) \<and>
     (\<forall>t1 t2 i. i \<in> D (Equality t1 t2) \<longrightarrow> r\<tau> \<pi> i \<noteq> None) \<and>
     (\<forall>\<alpha> x t i. i \<in> D (ExtendEq \<alpha> x t) \<longrightarrow> i \<in> D \<alpha>) \<and>
     (\<forall>\<alpha> n a b i. i \<in> D (FilterEq \<alpha> n a b) \<longrightarrow> i \<in> D \<alpha>) \<and>
     (\<forall>\<alpha> \<beta> i. i \<in> D (tra.Union \<alpha> \<beta>) \<longrightarrow> i \<in> D \<alpha> \<and> i \<in> D \<beta>) \<and>
     (\<forall>\<alpha> \<beta> i. i \<in> D (Join \<alpha> \<beta>) \<longrightarrow> i \<in> D \<alpha> \<and> i \<in> D \<beta>) \<and>
     (\<forall>\<alpha> \<beta> i. i \<in> D (AntiJoin \<alpha> \<beta>) \<longrightarrow> i \<in> D \<alpha> \<and> i \<in> D \<beta>) \<and>
     (\<forall>\<alpha> i. i \<in> D (Exists \<alpha>) \<longrightarrow> i \<in> D \<alpha>) \<and>
     (\<forall>I \<beta> i. i \<in> D (Prev I \<beta>) \<longrightarrow>
        r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta>)) \<and>
     (\<forall>I \<beta> i. i \<in> D (Next I \<beta>) \<longrightarrow>
        r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> Suc i \<in> D \<beta>) \<and>
     (\<forall>\<alpha> I \<beta> i. i \<in> D (Since \<alpha> I \<beta>) \<longrightarrow> r\<tau> \<pi> i \<noteq> None \<and>
        (\<forall>j \<in> rreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and>
           (\<forall>k \<in> {j <.. i}. k \<in> D \<alpha>))) \<and>
     (\<forall>\<alpha> I \<beta> i. i \<in> D (NegSince \<alpha> I \<beta>) \<longrightarrow> r\<tau> \<pi> i \<noteq> None \<and>
        (\<forall>j \<in> rreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and>
           (\<forall>k \<in> {j <.. i}. k \<in> D \<alpha>))) \<and>
     (\<forall>\<alpha> I \<beta> i. i \<in> D (Until \<alpha> I \<beta>) \<longrightarrow> r\<tau> \<pi> i \<noteq> None \<and>
        (\<forall>j \<in> rreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and>
           (\<forall>k \<in> {i ..< j}. k \<in> D \<alpha>))) \<and>
     (\<forall>\<alpha> I \<beta> i. i \<in> D (NegUntil \<alpha> I \<beta>) \<longrightarrow> r\<tau> \<pi> i \<noteq> None \<and>
        (\<forall>j \<in> rreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and>
           (\<forall>k \<in> {i ..< j}. k \<in> D \<alpha>)))"


text \<open>The legality of a batch of completion claims: the completed set only grows, and the
  emitted claims are exactly the delta.  This replaces the Max algebra of @{const valid_Adv}:
  where frontiers composed by taking maxima, completed sets compose by union absorption.\<close>

definition valid_Cmp :: "nat set \<Rightarrow> nat set \<Rightarrow> nat set \<Rightarrow> bool" where
  "valid_Cmp A D D' \<longleftrightarrow> D \<subseteq> D' \<and> A = D' - D"

lemma valid_Cmp_empty: "valid_Cmp {} D D"
  by (simp add: valid_Cmp_def)

lemma valid_Cmp_grow: "valid_Cmp A D D' \<Longrightarrow> D \<subseteq> D'"
  by (simp add: valid_Cmp_def)

lemma valid_Cmp_fresh: "valid_Cmp A D D' \<Longrightarrow> A \<inter> D = {}"
  unfolding valid_Cmp_def by auto

lemma valid_Cmp_trans:
  "valid_Cmp A D D' \<Longrightarrow> valid_Cmp B D' D'' \<Longrightarrow> valid_Cmp (A \<union> B) D D''"
  unfolding valid_Cmp_def by auto

text \<open>Conservativity of the token vocabularies.  On contiguous completed sets \<comment> \<open>the shape
  every unmigrated scalar operator maintains\<close> the two views are interconvertible: a legal
  batch of completion claims is exactly the interval between the recovered frontiers and
  induces a legal scalar advance on them, and conversely a legal scalar advance is a legal
  claim batch over the initial segments.  This is what keeps the scalar operators green while
  the pipeline around them speaks the set vocabulary.\<close>

definition contiguous_below :: "nat set \<Rightarrow> bool" where
  "contiguous_below D \<longleftrightarrow> (\<exists>m. D = {..<m})"

lemma contiguous_below_lessThan [simp]: "contiguous_below {..<m}"
  unfolding contiguous_below_def by blast

lemma contiguous_below_adv_view: "contiguous_below D \<Longrightarrow> D = {..<adv_view D}"
  unfolding contiguous_below_def by auto

lemma adv_view_upt: "adv_view (set [0 ..< m]) = m"
  by (simp add: atLeast0LessThan)

lemma valid_Adv_le: "valid_Adv A m m' \<Longrightarrow> m \<le> m'"
  unfolding valid_Adv_def by (cases "m' = m") auto

theorem prefix_view_conservative:
  assumes cmp: "valid_Cmp A D D'"
      and c:  "contiguous_below D"
      and c': "contiguous_below D'"
  shows "valid_Adv ({adv_view D'} - {adv_view D}) (adv_view D) (adv_view D')"
    and "A = {adv_view D ..< adv_view D'}"
proof -
  obtain m where m: "D = {..<m}" using c unfolding contiguous_below_def by blast
  obtain m' where m': "D' = {..<m'}" using c' unfolding contiguous_below_def by blast
  have av: "adv_view D = m" and av': "adv_view D' = m'" by (simp_all add: m m')
  have sub: "{..<m} \<subseteq> {..<m'}" and Aeq: "A = {..<m'} - {..<m}"
    using cmp unfolding valid_Cmp_def m m' by auto
  have le: "m \<le> m'" using sub by (simp add: lessThan_subset_iff)
  show "valid_Adv ({adv_view D'} - {adv_view D}) (adv_view D) (adv_view D')"
    unfolding valid_Adv_def av av' using le by auto
  show "A = {adv_view D ..< adv_view D'}"
    unfolding av av' Aeq by auto
qed

lemma valid_Adv_valid_Cmp:
  assumes adv: "valid_Adv A m m'"
  shows "valid_Cmp {m ..< m'} {..<m} {..<m'}"
proof -
  have "m \<le> m'" by (rule valid_Adv_le[OF adv])
  thus ?thesis unfolding valid_Cmp_def by (auto simp: lessThan_subset_iff)
qed

text \<open>The set-valued watermark: for each formula, the time-points at which the dataflow can
  have decided every verdict.  The equations mirror the recursion of @{const wm} pointwise:
  minima become intersections, @{const Next}'s subtraction becomes a successor preimage, and
  the temporal fixed points become reachable-window conditions.  The temporal equations carry
  the conjuncts @{term "i \<in> Dwm \<pi> \<alpha>"} and @{term "i \<in> Dwm \<pi> \<beta>"}: an operator cannot
  announce a compound where its inputs are undecided, which is the causality @{const wm}
  enforced structurally by taking minima.\<close>

primrec Dwm :: "(Formula.name \<times> event_data list) ctrace \<Rightarrow> tra \<Rightarrow> nat set" where
  "Dwm \<pi> (Pred r ts) = cdset \<pi>"
| "Dwm \<pi> (ExtendEq \<alpha> x t) = Dwm \<pi> \<alpha>"
| "Dwm \<pi> (FilterEq \<alpha> n t1 t2) = Dwm \<pi> \<alpha>"
| "Dwm \<pi> (Equality t1 t2) = {i. c\<tau> \<pi> i \<noteq> None}"
| "Dwm \<pi> (Union \<alpha> \<beta>) = Dwm \<pi> \<alpha> \<inter> Dwm \<pi> \<beta>"
| "Dwm \<pi> (Join \<alpha> \<beta>) = Dwm \<pi> \<alpha> \<inter> Dwm \<pi> \<beta>"
| "Dwm \<pi> (AntiJoin \<alpha> \<beta>) = Dwm \<pi> \<alpha> \<inter> Dwm \<pi> \<beta>"
| "Dwm \<pi> (Exists \<alpha>) = Dwm \<pi> \<alpha>"
| "Dwm \<pi> (Next I \<beta>) =
     {i. c\<tau> \<pi> i \<noteq> None \<and> c\<tau> \<pi> (Suc i) \<noteq> None \<and> Suc i \<in> Dwm \<pi> \<beta>}"
| "Dwm \<pi> (Prev I \<beta>) =
     {i. c\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> c\<tau> \<pi> j \<noteq> None \<and> j \<in> Dwm \<pi> \<beta>)}"
| "Dwm \<pi> (Since \<alpha> I \<beta>) =
     {i. c\<tau> \<pi> i \<noteq> None \<and> i \<in> Dwm \<pi> \<alpha> \<and> i \<in> Dwm \<pi> \<beta> \<and>
         (\<forall>j \<in> rreach_past (rt_of_ctrace \<pi>) I i. c\<tau> \<pi> j \<noteq> None \<and> j \<in> Dwm \<pi> \<beta> \<and>
            (\<forall>k \<in> {j <.. i}. k \<in> Dwm \<pi> \<alpha>))}"
| "Dwm \<pi> (Until \<alpha> I \<beta>) =
     {i. c\<tau> \<pi> i \<noteq> None \<and> i \<in> Dwm \<pi> \<alpha> \<and> i \<in> Dwm \<pi> \<beta> \<and>
         (\<forall>j \<in> rreach (rt_of_ctrace \<pi>) I i. c\<tau> \<pi> j \<noteq> None \<and> j \<in> Dwm \<pi> \<beta> \<and>
            (\<forall>k \<in> {i ..< j}. k \<in> Dwm \<pi> \<alpha>))}"
| "Dwm \<pi> (NegSince \<alpha> I \<beta>) =
     {i. c\<tau> \<pi> i \<noteq> None \<and> i \<in> Dwm \<pi> \<alpha> \<and> i \<in> Dwm \<pi> \<beta> \<and>
         (\<forall>j \<in> rreach_past (rt_of_ctrace \<pi>) I i. c\<tau> \<pi> j \<noteq> None \<and> j \<in> Dwm \<pi> \<beta> \<and>
            (\<forall>k \<in> {j <.. i}. k \<in> Dwm \<pi> \<alpha>))}"
| "Dwm \<pi> (NegUntil \<alpha> I \<beta>) =
     {i. c\<tau> \<pi> i \<noteq> None \<and> i \<in> Dwm \<pi> \<alpha> \<and> i \<in> Dwm \<pi> \<beta> \<and>
         (\<forall>j \<in> rreach (rt_of_ctrace \<pi>) I i. c\<tau> \<pi> j \<noteq> None \<and> j \<in> Dwm \<pi> \<beta> \<and>
            (\<forall>k \<in> {i ..< j}. k \<in> Dwm \<pi> \<alpha>))}"

text \<open>The set-valued watermark is a coherent per-time-point family.  Every clause is
  definitional: the temporal windows in the equations are stated over exactly the reachable
  sets the coherence conditions quantify over, so nothing beyond the accessor bridges is
  needed.  This is the sufficiency half of the old watermark-recursion correctness; maximality
  is deliberately not claimed, since the causality conjuncts place @{const Dwm} strictly below
  the greatest coherent family.\<close>

theorem Dwm_tp_coherent: "tp_coherent (rt_of_ctrace \<pi>) (Dwm \<pi>)"
proof -
  let ?\<rho> = "rt_of_ctrace \<pi>"
  have c1: "\<forall>r ts i. i \<in> Dwm \<pi> (Pred r ts) \<longrightarrow> tp_complete ?\<rho> i"
    by (auto simp: tp_complete_rt_of_ctrace)
  have c2: "\<forall>t1 t2 i. i \<in> Dwm \<pi> (Equality t1 t2) \<longrightarrow> r\<tau> ?\<rho> i \<noteq> None"
    by (auto simp: r\<tau>_rt_of_ctrace)
  have c3: "\<forall>\<alpha> x t i. i \<in> Dwm \<pi> (ExtendEq \<alpha> x t) \<longrightarrow> i \<in> Dwm \<pi> \<alpha>"
    by auto
  have c4: "\<forall>\<alpha> n a b i. i \<in> Dwm \<pi> (FilterEq \<alpha> n a b) \<longrightarrow> i \<in> Dwm \<pi> \<alpha>"
    by auto
  have c5: "\<forall>\<alpha> \<beta> i. i \<in> Dwm \<pi> (tra.Union \<alpha> \<beta>) \<longrightarrow> i \<in> Dwm \<pi> \<alpha> \<and> i \<in> Dwm \<pi> \<beta>"
    by auto
  have c6: "\<forall>\<alpha> \<beta> i. i \<in> Dwm \<pi> (Join \<alpha> \<beta>) \<longrightarrow> i \<in> Dwm \<pi> \<alpha> \<and> i \<in> Dwm \<pi> \<beta>"
    by auto
  have c7: "\<forall>\<alpha> \<beta> i. i \<in> Dwm \<pi> (AntiJoin \<alpha> \<beta>) \<longrightarrow> i \<in> Dwm \<pi> \<alpha> \<and> i \<in> Dwm \<pi> \<beta>"
    by auto
  have c8: "\<forall>\<alpha> i. i \<in> Dwm \<pi> (Exists \<alpha>) \<longrightarrow> i \<in> Dwm \<pi> \<alpha>"
    by auto
  have c9: "\<forall>I \<beta> i. i \<in> Dwm \<pi> (Prev I \<beta>) \<longrightarrow>
      r\<tau> ?\<rho> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> ?\<rho> j \<noteq> None \<and> j \<in> Dwm \<pi> \<beta>)"
    by (auto simp: r\<tau>_rt_of_ctrace)
  have c10: "\<forall>I \<beta> i. i \<in> Dwm \<pi> (Next I \<beta>) \<longrightarrow>
      r\<tau> ?\<rho> i \<noteq> None \<and> r\<tau> ?\<rho> (Suc i) \<noteq> None \<and> Suc i \<in> Dwm \<pi> \<beta>"
    by (auto simp: r\<tau>_rt_of_ctrace)
  have c11: "\<forall>\<alpha> I \<beta> i. i \<in> Dwm \<pi> (Since \<alpha> I \<beta>) \<longrightarrow>
      r\<tau> ?\<rho> i \<noteq> None \<and>
      (\<forall>j \<in> rreach_past ?\<rho> I i. r\<tau> ?\<rho> j \<noteq> None \<and> j \<in> Dwm \<pi> \<beta> \<and>
         (\<forall>k \<in> {j <.. i}. k \<in> Dwm \<pi> \<alpha>))"
    by (auto simp: r\<tau>_rt_of_ctrace)
  have c12: "\<forall>\<alpha> I \<beta> i. i \<in> Dwm \<pi> (NegSince \<alpha> I \<beta>) \<longrightarrow>
      r\<tau> ?\<rho> i \<noteq> None \<and>
      (\<forall>j \<in> rreach_past ?\<rho> I i. r\<tau> ?\<rho> j \<noteq> None \<and> j \<in> Dwm \<pi> \<beta> \<and>
         (\<forall>k \<in> {j <.. i}. k \<in> Dwm \<pi> \<alpha>))"
    by (auto simp: r\<tau>_rt_of_ctrace)
  have c13: "\<forall>\<alpha> I \<beta> i. i \<in> Dwm \<pi> (Until \<alpha> I \<beta>) \<longrightarrow>
      r\<tau> ?\<rho> i \<noteq> None \<and>
      (\<forall>j \<in> rreach ?\<rho> I i. r\<tau> ?\<rho> j \<noteq> None \<and> j \<in> Dwm \<pi> \<beta> \<and>
         (\<forall>k \<in> {i ..< j}. k \<in> Dwm \<pi> \<alpha>))"
    by (auto simp: r\<tau>_rt_of_ctrace)
  have c14: "\<forall>\<alpha> I \<beta> i. i \<in> Dwm \<pi> (NegUntil \<alpha> I \<beta>) \<longrightarrow>
      r\<tau> ?\<rho> i \<noteq> None \<and>
      (\<forall>j \<in> rreach ?\<rho> I i. r\<tau> ?\<rho> j \<noteq> None \<and> j \<in> Dwm \<pi> \<beta> \<and>
         (\<forall>k \<in> {i ..< j}. k \<in> Dwm \<pi> \<alpha>))"
    by (auto simp: r\<tau>_rt_of_ctrace)
  show ?thesis
    unfolding tp_coherent_def
    using c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 by blast
qed

text \<open>Monotonicity of the announced set under growth.  Stated against @{const rextends} so it
  covers any sequence of refined inputs, not just a single step: presence of facts and
  completion claims only accumulate, and timestamp knowledge only shrinks the reachable
  windows, so every conjunct of every @{const Dwm} equation is preserved.  The single-step
  version follows through @{thm extend_rinput_rextends}.\<close>

theorem Dwm_rextends_mono:
  assumes E: "rextends (rt_of_ctrace \<pi>') (rt_of_ctrace \<pi>)"
  shows "Dwm \<pi> \<phi> \<subseteq> Dwm \<pi>' \<phi>"
proof -
  have tau: "\<And>i. c\<tau> \<pi> i \<noteq> None \<Longrightarrow> c\<tau> \<pi>' i \<noteq> None"
    using rextends_r\<tau>[OF E] by (simp add: r\<tau>_rt_of_ctrace)
  have dset: "cdset \<pi> \<subseteq> cdset \<pi>'"
  proof
    fix i assume "i \<in> cdset \<pi>"
    hence "(undefined, i) \<in> rsettled (rt_of_ctrace \<pi>)" by (simp add: rsettled_rt_of_ctrace)
    hence "(undefined, i) \<in> rsettled (rt_of_ctrace \<pi>')"
      using E unfolding rextends_def by blast
    thus "i \<in> cdset \<pi>'" by (simp add: rsettled_rt_of_ctrace)
  qed
  have rp: "\<And>I i. rreach_past (rt_of_ctrace \<pi>') I i \<subseteq> rreach_past (rt_of_ctrace \<pi>) I i"
    by (rule rreach_past_rextends[OF E])
  have rf: "\<And>I i. rreach (rt_of_ctrace \<pi>') I i \<subseteq> rreach (rt_of_ctrace \<pi>) I i"
    by (rule rreach_rextends[OF E])
  show ?thesis
  proof (induction \<phi>)
    case (Pred r ts)
    show ?case using dset by simp
  next
    case (ExtendEq \<alpha> x t)
    then show ?case by simp
  next
    case (FilterEq \<alpha> n t1 t2)
    then show ?case by simp
  next
    case (Equality t1 t2)
    show ?case using tau by auto
  next
    case (Union \<alpha> \<beta>)
    then show ?case by auto
  next
    case (Join \<alpha> \<beta>)
    then show ?case by auto
  next
    case (AntiJoin \<alpha> \<beta>)
    then show ?case by auto
  next
    case (Exists \<alpha>)
    then show ?case by simp
  next
    case (Next I \<beta>)
    then show ?case using tau by auto
  next
    case (Prev I \<beta>)
    then show ?case using tau by auto
  next
    case (Since \<alpha> I \<beta>)
    show ?case
    proof
      fix x assume "x \<in> Dwm \<pi> (Since \<alpha> I \<beta>)"
      hence x: "c\<tau> \<pi> x \<noteq> None" "x \<in> Dwm \<pi> \<alpha>" "x \<in> Dwm \<pi> \<beta>"
        and W: "\<forall>j \<in> rreach_past (rt_of_ctrace \<pi>) I x. c\<tau> \<pi> j \<noteq> None \<and> j \<in> Dwm \<pi> \<beta> \<and>
                  (\<forall>k \<in> {j <.. x}. k \<in> Dwm \<pi> \<alpha>)"
        by auto
      have W': "\<forall>j \<in> rreach_past (rt_of_ctrace \<pi>') I x. c\<tau> \<pi>' j \<noteq> None \<and> j \<in> Dwm \<pi>' \<beta> \<and>
                  (\<forall>k \<in> {j <.. x}. k \<in> Dwm \<pi>' \<alpha>)"
      proof
        fix j assume "j \<in> rreach_past (rt_of_ctrace \<pi>') I x"
        hence "j \<in> rreach_past (rt_of_ctrace \<pi>) I x" using rp by blast
        thus "c\<tau> \<pi>' j \<noteq> None \<and> j \<in> Dwm \<pi>' \<beta> \<and> (\<forall>k \<in> {j <.. x}. k \<in> Dwm \<pi>' \<alpha>)"
          using W tau Since.IH by blast
      qed
      show "x \<in> Dwm \<pi>' (Since \<alpha> I \<beta>)"
        using x W' tau Since.IH by auto
    qed
  next
    case (Until \<alpha> I \<beta>)
    show ?case
    proof
      fix x assume "x \<in> Dwm \<pi> (Until \<alpha> I \<beta>)"
      hence x: "c\<tau> \<pi> x \<noteq> None" "x \<in> Dwm \<pi> \<alpha>" "x \<in> Dwm \<pi> \<beta>"
        and W: "\<forall>j \<in> rreach (rt_of_ctrace \<pi>) I x. c\<tau> \<pi> j \<noteq> None \<and> j \<in> Dwm \<pi> \<beta> \<and>
                  (\<forall>k \<in> {x ..< j}. k \<in> Dwm \<pi> \<alpha>)"
        by auto
      have W': "\<forall>j \<in> rreach (rt_of_ctrace \<pi>') I x. c\<tau> \<pi>' j \<noteq> None \<and> j \<in> Dwm \<pi>' \<beta> \<and>
                  (\<forall>k \<in> {x ..< j}. k \<in> Dwm \<pi>' \<alpha>)"
      proof
        fix j assume "j \<in> rreach (rt_of_ctrace \<pi>') I x"
        hence "j \<in> rreach (rt_of_ctrace \<pi>) I x" using rf by blast
        thus "c\<tau> \<pi>' j \<noteq> None \<and> j \<in> Dwm \<pi>' \<beta> \<and> (\<forall>k \<in> {x ..< j}. k \<in> Dwm \<pi>' \<alpha>)"
          using W tau Until.IH by blast
      qed
      show "x \<in> Dwm \<pi>' (Until \<alpha> I \<beta>)"
        using x W' tau Until.IH by auto
    qed
  next
    case (NegSince \<alpha> I \<beta>)
    show ?case
    proof
      fix x assume "x \<in> Dwm \<pi> (NegSince \<alpha> I \<beta>)"
      hence x: "c\<tau> \<pi> x \<noteq> None" "x \<in> Dwm \<pi> \<alpha>" "x \<in> Dwm \<pi> \<beta>"
        and W: "\<forall>j \<in> rreach_past (rt_of_ctrace \<pi>) I x. c\<tau> \<pi> j \<noteq> None \<and> j \<in> Dwm \<pi> \<beta> \<and>
                  (\<forall>k \<in> {j <.. x}. k \<in> Dwm \<pi> \<alpha>)"
        by auto
      have W': "\<forall>j \<in> rreach_past (rt_of_ctrace \<pi>') I x. c\<tau> \<pi>' j \<noteq> None \<and> j \<in> Dwm \<pi>' \<beta> \<and>
                  (\<forall>k \<in> {j <.. x}. k \<in> Dwm \<pi>' \<alpha>)"
      proof
        fix j assume "j \<in> rreach_past (rt_of_ctrace \<pi>') I x"
        hence "j \<in> rreach_past (rt_of_ctrace \<pi>) I x" using rp by blast
        thus "c\<tau> \<pi>' j \<noteq> None \<and> j \<in> Dwm \<pi>' \<beta> \<and> (\<forall>k \<in> {j <.. x}. k \<in> Dwm \<pi>' \<alpha>)"
          using W tau NegSince.IH by blast
      qed
      show "x \<in> Dwm \<pi>' (NegSince \<alpha> I \<beta>)"
        using x W' tau NegSince.IH by auto
    qed
  next
    case (NegUntil \<alpha> I \<beta>)
    show ?case
    proof
      fix x assume "x \<in> Dwm \<pi> (NegUntil \<alpha> I \<beta>)"
      hence x: "c\<tau> \<pi> x \<noteq> None" "x \<in> Dwm \<pi> \<alpha>" "x \<in> Dwm \<pi> \<beta>"
        and W: "\<forall>j \<in> rreach (rt_of_ctrace \<pi>) I x. c\<tau> \<pi> j \<noteq> None \<and> j \<in> Dwm \<pi> \<beta> \<and>
                  (\<forall>k \<in> {x ..< j}. k \<in> Dwm \<pi> \<alpha>)"
        by auto
      have W': "\<forall>j \<in> rreach (rt_of_ctrace \<pi>') I x. c\<tau> \<pi>' j \<noteq> None \<and> j \<in> Dwm \<pi>' \<beta> \<and>
                  (\<forall>k \<in> {x ..< j}. k \<in> Dwm \<pi>' \<alpha>)"
      proof
        fix j assume "j \<in> rreach (rt_of_ctrace \<pi>') I x"
        hence "j \<in> rreach (rt_of_ctrace \<pi>) I x" using rf by blast
        thus "c\<tau> \<pi>' j \<noteq> None \<and> j \<in> Dwm \<pi>' \<beta> \<and> (\<forall>k \<in> {x ..< j}. k \<in> Dwm \<pi>' \<alpha>)"
          using W tau NegUntil.IH by blast
      qed
      show "x \<in> Dwm \<pi>' (NegUntil \<alpha> I \<beta>)"
        using x W' tau NegUntil.IH by auto
    qed
  qed
qed

theorem Dwm_mono:
  assumes ext: "extend_rinput input \<pi> = Some \<pi>'"
  shows "Dwm \<pi> \<phi> \<subseteq> Dwm \<pi>' \<phi>"
  by (rule Dwm_rextends_mono[OF extend_rinput_rextends[OF ext]])

section \<open>Settledness families\<close>


text \<open>The progress notion of the preceding development, read as a settledness family.
  Note that membership does not depend on the valuation, and that the set is downward
  closed in the time-point: these are exactly the two restrictions the refinement lifts.\<close>

definition prefix_settled ::
  "(Formula.name \<times> event_data list) oootrace \<Rightarrow> event_data settled" where
  "prefix_settled \<pi> \<alpha> = {(v, i). i < wm \<pi> \<alpha>}"

section \<open>The semantics, parametric in the progress notion\<close>

text \<open>The reference semantics of the preceding sections, with two changes.  Its trace is a
  refined one, so facts and timestamps are read through @{const r\<Gamma>} and @{const r\<tau>}; and the
  three places where the original consults the watermark in order to license a NEGATIVE
  conclusion consult a settledness family @{term S} instead.  Those three are @{const AntiJoin},
  @{const NegSince} and @{const NegUntil}.  Everything else is copied unchanged, because
  everything else was already event-wise: this is the sense in which progress was the last
  prefix-shaped thing in the semantics.\<close>

primrec ooomon_rt ::
  "event_data settled \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow>
   (nat \<rightharpoonup> event_data) \<Rightarrow> nat \<Rightarrow> tra \<Rightarrow> bool" where
  "ooomon_rt S \<pi> v i (Pred r ts) = ((r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> i)"
| "ooomon_rt S \<pi> v i (ExtendEq \<alpha> x t) = (ooomon_rt S \<pi> v i \<alpha> \<and> the (v x) = eval_trm v t)"
| "ooomon_rt S \<pi> v i (FilterEq \<alpha> neg t1 t2) = (ooomon_rt S \<pi> v i \<alpha> \<and> (if neg then Not else id) (eval_trm v t1 = eval_trm v t2))"
| "ooomon_rt S \<pi> v i (Equality t1 t2) = (r\<tau> \<pi> i \<noteq> None \<and> eval_trm v t1 = eval_trm v t2)"
| "ooomon_rt S \<pi> v i (Union \<alpha> \<beta>) = (ooomon_rt S \<pi> v i \<alpha> \<or> ooomon_rt S \<pi> v i \<beta>)"
| "ooomon_rt S \<pi> v i (Join \<alpha> \<beta>) = (ooomon_rt S \<pi> v i \<alpha> \<and> ooomon_rt S \<pi> v i \<beta>)"
| "ooomon_rt S \<pi> v i (AntiJoin \<alpha> \<beta>) = (ooomon_rt S \<pi> v i \<alpha> \<and> \<not> ooomon_rt S \<pi> v i \<beta> \<and> (v, i) \<in> S \<beta>)"
| "ooomon_rt S \<pi> v i (Exists \<alpha>) = (\<exists>z. ooomon_rt S \<pi> (case_nat (Some z) v) i \<alpha>)"
| "ooomon_rt S \<pi> v i (Since \<alpha> I \<beta>) = (\<exists>j\<le>i.
(\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow> rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem(\<tau> - \<tau>') I) \<and>
 ooomon_rt S \<pi> v j \<beta> \<and> (\<forall>k \<in> {j <.. i}. ooomon_rt S \<pi> v k \<alpha>))"
| "ooomon_rt S \<pi> v i (Until \<alpha> I \<beta>) = (\<exists>j\<ge>i.
(\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow> rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem(\<tau>' - \<tau>) I) \<and>
 ooomon_rt S \<pi> v j \<beta> \<and> (\<forall>k \<in> {i ..< j}. ooomon_rt S \<pi> v k \<alpha>))"
| "ooomon_rt S \<pi> v i (NegSince \<alpha> I \<beta>) = (\<exists>j\<le>i.
(\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow> rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem(\<tau> - \<tau>') I) \<and>
 ooomon_rt S \<pi> v j \<beta> \<and> (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha> \<and> \<not> ooomon_rt S \<pi> v k \<alpha>))"
| "ooomon_rt S \<pi> v i (NegUntil \<alpha> I \<beta>) = (\<exists>j\<ge>i.
(\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow> rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem(\<tau>' - \<tau>) I) \<and>
 ooomon_rt S \<pi> v j \<beta> \<and> (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha> \<and> \<not> ooomon_rt S \<pi> v k \<alpha>))"
| "ooomon_rt S \<pi> v i (Prev I \<beta>) = (case i of 0 \<Rightarrow> False | Suc j \<Rightarrow>
(\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow> rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem(\<tau> - \<tau>') I) \<and>
 ooomon_rt S \<pi> v j \<beta>)"
| "ooomon_rt S \<pi> v i (Next I \<beta>) = (
(\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow> rlower \<pi> (Suc i) \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> (Suc i) \<longrightarrow> mem(\<tau>' - \<tau>) I) \<and>
 ooomon_rt S \<pi> v (Suc i) \<beta>)"

section \<open>The refined monitor semantics on the per-time-point trace\<close>

text \<open>The Stage-1 semantics trio on @{typ "'a ctrace"}.  The embedding is @{const rembed} read
  through the adapter, so a completed time-point pins its fact set exactly and an uncompleted
  one only bounds it from below; the prefix embedding is the special case where the completed
  set is an initial segment.  The monitor semantics instantiates the settledness parameter of
  @{const ooomon_rt} at the announced family @{const Dwm}.\<close>

definition cembed :: "'a ctrace \<Rightarrow> 'a trace \<Rightarrow> bool" where
  "cembed \<pi> \<sigma> \<longleftrightarrow> rembed (rt_of_ctrace \<pi>) \<sigma>"

lemma cembed_iff:
  "cembed \<pi> \<sigma> \<longleftrightarrow> (\<forall>i. (case c\<tau> \<pi> i of None \<Rightarrow> True | Some t \<Rightarrow> t = \<tau> \<sigma> i) \<and>
     (if i \<in> cdset \<pi> then c\<Gamma> \<pi> i = \<Gamma> \<sigma> i else c\<Gamma> \<pi> i \<subseteq> \<Gamma> \<sigma> i))"
proof -
  have *: "\<And>i. (c\<Gamma> \<pi> i \<subseteq> \<Gamma> \<sigma> i \<and>
        (\<forall>x. (x, i) \<in> rsettled (rt_of_ctrace \<pi>) \<longrightarrow> x \<in> \<Gamma> \<sigma> i \<longrightarrow> x \<in> c\<Gamma> \<pi> i))
      \<longleftrightarrow> (if i \<in> cdset \<pi> then c\<Gamma> \<pi> i = \<Gamma> \<sigma> i else c\<Gamma> \<pi> i \<subseteq> \<Gamma> \<sigma> i)"
    unfolding rsettled_rt_of_ctrace by (auto split: if_splits)
  show ?thesis
    unfolding cembed_def rembed_def r\<Gamma>_rt_of_ctrace r\<tau>_rt_of_ctrace
    using * by blast
qed

text \<open>The re-keyed form of @{thm wm_pred_oooembed_ooo\<Gamma>}: below the completed set, the trace
  is an exact record.\<close>

lemma cembed_cdset_c\<Gamma>:
  "i \<in> cdset \<pi> \<Longrightarrow> x \<in> \<Gamma> \<sigma> i \<Longrightarrow> cembed \<pi> \<sigma> \<Longrightarrow> x \<in> c\<Gamma> \<pi> i"
  unfolding cembed_iff by (auto split: if_splits)

lemma cembed_ctrace_of_oootrace:
  "cembed (ctrace_of_oootrace \<pi>) \<sigma> \<longleftrightarrow> oooembed \<pi> \<sigma>"
  unfolding cembed_iff oooembed_def
  by (simp add: c\<Gamma>_ctrace_of_oootrace c\<tau>_ctrace_of_oootrace cdset_ctrace_of_oootrace)

definition cmon ::
  "(Formula.name \<times> event_data list) ctrace \<Rightarrow> (nat \<rightharpoonup> event_data) \<Rightarrow> nat \<Rightarrow> tra \<Rightarrow> bool" where
  "cmon \<pi> = ooomon_rt (tp_settled (Dwm \<pi>)) (rt_of_ctrace \<pi>)"

definition cverdicts ::
  "(Formula.name \<times> event_data list) ctrace \<Rightarrow> tra \<Rightarrow> (event_data list \<times> nat) set" where
  "cverdicts \<pi> \<alpha> = {(map (the o v) (fv_tra \<alpha>), i) | v i. cmon \<pi> v i \<alpha> \<and> FV_tra \<alpha> \<subseteq> dom v}"

lemma cverdicts_length: "(w, j) \<in> cverdicts \<pi> \<beta> \<Longrightarrow> length w = length (fv_tra \<beta>)"
  unfolding cverdicts_def by auto

section \<open>Protocol translation: prefix inputs as refined inputs\<close>

text \<open>The bridge between the two input protocols.  @{const ctrace_of_oootrace} intertwines
  @{const extend_pinput} with @{const extend_rinput}: a fact or a timestamp translates to
  itself, and the scalar @{const pinput.Adv} token translates to the batch of per-time-point
  completion claims over the interval it advances across.  This is the statement that the
  refined protocol loses nothing: any legal prefix run is a legal refined run of the
  translated inputs, landing on the translated trace.\<close>

lemma extend_pinput_Val_ooolength:
  assumes ext: "extend_pinput (pinput.Val p i v) \<pi> = Some \<pi>'"
  shows "ooolength \<pi>' = max (ooolength \<pi>) (Suc i)"
  using ext
  by transfer
     (auto simp: Let_def safe_list_update_def wm_pred.abs_eq ooo\<Gamma>.abs_eq eq_onp_def
           split: if_splits)

lemma extend_pinput_Adv_ooolength:
  assumes ext: "extend_pinput (pinput.Adv i) \<pi> = Some \<pi>'"
  shows "ooolength \<pi>' = ooolength \<pi>"
proof (rule ooolength_cong)
  show "\<forall>j. ooo\<Gamma> \<pi>' j = ooo\<Gamma> \<pi> j"
    using extend_pinput_Adv_ooo\<Gamma>[OF ext] by blast
  show "\<forall>j. ooo\<tau> \<pi>' j = ooo\<tau> \<pi> j"
    using extend_pinput_Adv_ooo\<tau>'[OF ext] by blast
qed

lemma ctrace_eqI:
  assumes G: "\<And>j. c\<Gamma> \<pi> j = c\<Gamma> \<pi>' j"
      and T: "\<And>j. c\<tau> \<pi> j = c\<tau> \<pi>' j"
      and D: "cdset \<pi> = cdset \<pi>'"
      and L: "clength \<pi> = clength \<pi>'"
  shows "\<pi> = \<pi>'"
proof -
  obtain tps ds where p: "Rep_ctrace \<pi> = (tps, ds)" by fastforce
  obtain tps' ds' where p': "Rep_ctrace \<pi>' = (tps', ds')" by fastforce
  have len: "length tps = length tps'"
    using L by (simp add: clength.rep_eq p p')
  have "tps = tps'"
  proof (rule nth_equalityI)
    show "length tps = length tps'" by (rule len)
  next
    fix j assume j: "j < length tps"
    have "fst (tps ! j) = fst (tps' ! j)"
      using G[of j] j len by (simp add: c\<Gamma>.rep_eq p p')
    moreover have "snd (tps ! j) = snd (tps' ! j)"
      using T[of j] j len by (simp add: c\<tau>.rep_eq p p')
    ultimately show "tps ! j = tps' ! j" by (rule prod_eqI)
  qed
  moreover have "ds = ds'"
    using D by (simp add: cdset.rep_eq p p')
  ultimately have "Rep_ctrace \<pi> = Rep_ctrace \<pi>'" using p p' by simp
  thus ?thesis by (metis Rep_ctrace_inverse)
qed

lemma clower_ctrace_of_oootrace: "clower (ctrace_of_oootrace \<pi>) j = ooolower \<pi> j"
proof -
  have f: "r\<tau> (rt_of_ctrace (ctrace_of_oootrace \<pi>)) = ooo\<tau> \<pi>"
    by (rule ext) (simp add: r\<tau>_rt_of_ctrace c\<tau>_ctrace_of_oootrace)
  show ?thesis unfolding rlower_def ooolower_def f ..
qed

lemma cupper_ctrace_of_oootrace: "cupper (ctrace_of_oootrace \<pi>) j = oooupper \<pi> j"
proof -
  have f: "r\<tau> (rt_of_ctrace (ctrace_of_oootrace \<pi>)) = ooo\<tau> \<pi>"
    by (rule ext) (simp add: r\<tau>_rt_of_ctrace c\<tau>_ctrace_of_oootrace)
  have l: "rlength (rt_of_ctrace (ctrace_of_oootrace \<pi>)) = ooolength \<pi>"
    by (simp add: rlength_rt_of_ctrace clength_ctrace_of_oootrace)
  show ?thesis unfolding rupper_def oooupper_def f l ..
qed

fun extend_rinputs ::
  "'a pinput list \<Rightarrow> (Formula.name \<times> 'a list) ctrace \<Rightarrow> (Formula.name \<times> 'a list) ctrace option" where
  "extend_rinputs [] \<pi> = Some \<pi>"
| "extend_rinputs (x # xs) \<pi> =
     (case extend_rinput x \<pi> of None \<Rightarrow> None | Some \<pi>1 \<Rightarrow> extend_rinputs xs \<pi>1)"

lemma extend_rinput_ctrace_of_oootrace_Val:
  assumes ext: "extend_pinput (pinput.Val p i v) \<pi> = Some \<pi>'"
  shows "extend_rinput (pinput.Val p i v) (ctrace_of_oootrace \<pi>)
           = Some (ctrace_of_oootrace \<pi>')"
proof -
  have ov: "valid_pinput (pinput.Val p i v) \<pi>" by (rule extend_pinput_Some_valid[OF ext])
  have vl: "valid_rinput (pinput.Val p i v) (ctrace_of_oootrace \<pi>)"
    using ov by (auto simp: c\<Gamma>_ctrace_of_oootrace cdset_ctrace_of_oootrace not_less)
  then obtain \<rho> where r: "extend_rinput (pinput.Val p i v) (ctrace_of_oootrace \<pi>) = Some \<rho>"
    using extend_rinput_valid_Some by blast
  have "\<rho> = ctrace_of_oootrace \<pi>'"
  proof (rule ctrace_eqI)
    show "\<And>j. c\<Gamma> \<rho> j = c\<Gamma> (ctrace_of_oootrace \<pi>') j"
      using extend_rinput_Val_c\<Gamma>'[OF r] extend_pinput_Val_ooo\<Gamma>[OF ext]
      by (auto simp: c\<Gamma>_ctrace_of_oootrace)
    show "\<And>j. c\<tau> \<rho> j = c\<tau> (ctrace_of_oootrace \<pi>') j"
      using extend_rinput_Val_c\<tau>'[OF r] extend_pinput_Val_ooo\<tau>'[OF ext]
      by (simp add: c\<tau>_ctrace_of_oootrace)
    show "cdset \<rho> = cdset (ctrace_of_oootrace \<pi>')"
      using extend_rinput_Val_cdset[OF r] extend_pinput_Val_wm_pred[OF ext]
      by (simp add: cdset_ctrace_of_oootrace)
    show "clength \<rho> = clength (ctrace_of_oootrace \<pi>')"
      using extend_rinput_Val_clength[OF r] extend_pinput_Val_ooolength[OF ext]
      by (simp add: clength_ctrace_of_oootrace)
  qed
  with r show ?thesis by simp
qed

lemma extend_rinput_ctrace_of_oootrace_TS:
  assumes ext: "extend_pinput (pinput.TS i t) \<pi> = Some \<pi>'"
  shows "extend_rinput (pinput.TS i t) (ctrace_of_oootrace \<pi>)
           = Some (ctrace_of_oootrace \<pi>')"
proof -
  have vl: "valid_rinput (pinput.TS i t) (ctrace_of_oootrace \<pi>)"
    using extend_pinput_TS_validD[OF ext]
    by (simp add: c\<tau>_ctrace_of_oootrace clower_ctrace_of_oootrace cupper_ctrace_of_oootrace)
  then obtain \<rho> where r: "extend_rinput (pinput.TS i t) (ctrace_of_oootrace \<pi>) = Some \<rho>"
    using extend_rinput_valid_Some by blast
  have "\<rho> = ctrace_of_oootrace \<pi>'"
  proof (rule ctrace_eqI)
    show "\<And>j. c\<Gamma> \<rho> j = c\<Gamma> (ctrace_of_oootrace \<pi>') j"
      using extend_rinput_TS_c\<Gamma>[OF r] extend_pinput_TS_ooo\<Gamma>[OF ext]
      by (simp add: c\<Gamma>_ctrace_of_oootrace)
    show "\<And>j. c\<tau> \<rho> j = c\<tau> (ctrace_of_oootrace \<pi>') j"
      using extend_rinput_TS_c\<tau>'[OF r] extend_pinput_TS_ooo\<tau>'[OF ext]
      by (simp add: c\<tau>_ctrace_of_oootrace)
    show "cdset \<rho> = cdset (ctrace_of_oootrace \<pi>')"
      using extend_rinput_TS_cdset[OF r] extend_pinput_TS_wm_pred[OF ext]
      by (simp add: cdset_ctrace_of_oootrace)
    show "clength \<rho> = clength (ctrace_of_oootrace \<pi>')"
      using extend_rinput_TS_clength[OF r] extend_pinput_TS_ooolength[OF ext]
      by (simp add: clength_ctrace_of_oootrace)
  qed
  with r show ?thesis by simp
qed

lemma extend_rinputs_Cmp_upt_aux:
  assumes "n = b - a"
      and "\<And>k. a \<le> k \<Longrightarrow> k < b \<Longrightarrow> c\<tau> \<pi> k \<noteq> None"
      and "\<And>k. a \<le> k \<Longrightarrow> k < b \<Longrightarrow> k \<notin> cdset \<pi>"
  shows "\<exists>\<rho>. extend_rinputs (map pinput.Cmp [a ..< b]) \<pi> = Some \<rho> \<and>
             (\<forall>j. c\<Gamma> \<rho> j = c\<Gamma> \<pi> j) \<and> (\<forall>j. c\<tau> \<rho> j = c\<tau> \<pi> j) \<and>
             clength \<rho> = clength \<pi> \<and> cdset \<rho> = cdset \<pi> \<union> {a ..< b}"
  using assms
proof (induction n arbitrary: a \<pi>)
  case 0
  hence e: "[a ..< b] = []" and s: "{a ..< b} = {}" by auto
  show ?case unfolding e s by auto
next
  case (Suc n)
  have ab: "a < b" using Suc.prems(1) by presburger
  have upt: "[a ..< b] = a # [Suc a ..< b]" using ab by (simp add: upt_conv_Cons)
  have vl: "valid_rinput (pinput.Cmp a) \<pi>"
    using Suc.prems(2)[of a] Suc.prems(3)[of a] ab by simp
  then obtain \<pi>1 where e1: "extend_rinput (pinput.Cmp a) \<pi> = Some \<pi>1"
    using extend_rinput_valid_Some by blast
  have g1: "\<And>j. c\<Gamma> \<pi>1 j = c\<Gamma> \<pi> j" and t1: "\<And>j. c\<tau> \<pi>1 j = c\<tau> \<pi> j"
    and l1: "clength \<pi>1 = clength \<pi>" and d1: "cdset \<pi>1 = insert a (cdset \<pi>)"
    using extend_rinput_Cmp_c\<Gamma>[OF e1] extend_rinput_Cmp_c\<tau>[OF e1]
          extend_rinput_Cmp_clength[OF e1] extend_rinput_Cmp_cdset[OF e1] by auto
  have "\<exists>\<rho>. extend_rinputs (map pinput.Cmp [Suc a ..< b]) \<pi>1 = Some \<rho> \<and>
        (\<forall>j. c\<Gamma> \<rho> j = c\<Gamma> \<pi>1 j) \<and> (\<forall>j. c\<tau> \<rho> j = c\<tau> \<pi>1 j) \<and>
        clength \<rho> = clength \<pi>1 \<and> cdset \<rho> = cdset \<pi>1 \<union> {Suc a ..< b}"
  proof (rule Suc.IH)
    show "n = b - Suc a" using Suc.prems(1) ab by presburger
  next
    fix k assume k: "Suc a \<le> k" "k < b"
    hence "a \<le> k" by simp
    thus "c\<tau> \<pi>1 k \<noteq> None" using t1 Suc.prems(2) k(2) by simp
  next
    fix k assume k: "Suc a \<le> k" "k < b"
    hence "a \<le> k" by simp
    thus "k \<notin> cdset \<pi>1" using d1 Suc.prems(3) k by simp
  qed
  then obtain \<rho> where IH: "extend_rinputs (map pinput.Cmp [Suc a ..< b]) \<pi>1 = Some \<rho>"
    and IHg: "\<forall>j. c\<Gamma> \<rho> j = c\<Gamma> \<pi>1 j" and IHt: "\<forall>j. c\<tau> \<rho> j = c\<tau> \<pi>1 j"
    and IHl: "clength \<rho> = clength \<pi>1" and IHd: "cdset \<rho> = cdset \<pi>1 \<union> {Suc a ..< b}"
    by blast
  have comp: "extend_rinputs (map pinput.Cmp [a ..< b]) \<pi> = Some \<rho>"
    by (simp add: upt e1 IH)
  show ?case
  proof (intro exI conjI)
    show "extend_rinputs (map pinput.Cmp [a ..< b]) \<pi> = Some \<rho>" by (rule comp)
    show "\<forall>j. c\<Gamma> \<rho> j = c\<Gamma> \<pi> j" using IHg g1 by simp
    show "\<forall>j. c\<tau> \<rho> j = c\<tau> \<pi> j" using IHt t1 by simp
    show "clength \<rho> = clength \<pi>" using IHl l1 by simp
    show "cdset \<rho> = cdset \<pi> \<union> {a ..< b}" using IHd d1 ab by force
  qed
qed

lemma extend_rinputs_Cmp_upt:
  assumes "\<And>k. a \<le> k \<Longrightarrow> k < b \<Longrightarrow> c\<tau> \<pi> k \<noteq> None"
      and "\<And>k. a \<le> k \<Longrightarrow> k < b \<Longrightarrow> k \<notin> cdset \<pi>"
  shows "\<exists>\<rho>. extend_rinputs (map pinput.Cmp [a ..< b]) \<pi> = Some \<rho> \<and>
             (\<forall>j. c\<Gamma> \<rho> j = c\<Gamma> \<pi> j) \<and> (\<forall>j. c\<tau> \<rho> j = c\<tau> \<pi> j) \<and>
             clength \<rho> = clength \<pi> \<and> cdset \<rho> = cdset \<pi> \<union> {a ..< b}"
  using extend_rinputs_Cmp_upt_aux[OF refl assms] .

lemma extend_rinputs_ctrace_of_oootrace_Adv:
  assumes ext: "extend_pinput (pinput.Adv i) \<pi> = Some \<pi>'"
  shows "extend_rinputs (map pinput.Cmp [wm_pred \<pi> ..< i]) (ctrace_of_oootrace \<pi>)
           = Some (ctrace_of_oootrace \<pi>')"
proof -
  have ov: "valid_pinput (pinput.Adv i) \<pi>" by (rule extend_pinput_Some_valid[OF ext])
  hence wlt: "wm_pred \<pi> < i" by simp
  have band: "\<And>k. wm_pred \<pi> \<le> k \<Longrightarrow> k < i \<Longrightarrow> ooo\<tau> \<pi> k \<noteq> None"
    using ov by fastforce
  have "\<exists>\<rho>. extend_rinputs (map pinput.Cmp [wm_pred \<pi> ..< i]) (ctrace_of_oootrace \<pi>) = Some \<rho> \<and>
        (\<forall>j. c\<Gamma> \<rho> j = c\<Gamma> (ctrace_of_oootrace \<pi>) j) \<and>
        (\<forall>j. c\<tau> \<rho> j = c\<tau> (ctrace_of_oootrace \<pi>) j) \<and>
        clength \<rho> = clength (ctrace_of_oootrace \<pi>) \<and>
        cdset \<rho> = cdset (ctrace_of_oootrace \<pi>) \<union> {wm_pred \<pi> ..< i}"
  proof (rule extend_rinputs_Cmp_upt)
    fix k assume "wm_pred \<pi> \<le> k" "k < i"
    thus "c\<tau> (ctrace_of_oootrace \<pi>) k \<noteq> None"
      using band by (simp add: c\<tau>_ctrace_of_oootrace)
  next
    fix k assume "wm_pred \<pi> \<le> k" "k < i"
    thus "k \<notin> cdset (ctrace_of_oootrace \<pi>)"
      by (simp add: cdset_ctrace_of_oootrace not_less)
  qed
  then obtain \<rho> where r: "extend_rinputs (map pinput.Cmp [wm_pred \<pi> ..< i]) (ctrace_of_oootrace \<pi>) = Some \<rho>"
    and rg: "\<forall>j. c\<Gamma> \<rho> j = c\<Gamma> (ctrace_of_oootrace \<pi>) j"
    and rt: "\<forall>j. c\<tau> \<rho> j = c\<tau> (ctrace_of_oootrace \<pi>) j"
    and rl: "clength \<rho> = clength (ctrace_of_oootrace \<pi>)"
    and rd: "cdset \<rho> = cdset (ctrace_of_oootrace \<pi>) \<union> {wm_pred \<pi> ..< i}"
    by blast
  have "\<rho> = ctrace_of_oootrace \<pi>'"
  proof (rule ctrace_eqI)
    show "\<And>j. c\<Gamma> \<rho> j = c\<Gamma> (ctrace_of_oootrace \<pi>') j"
      using rg extend_pinput_Adv_ooo\<Gamma>[OF ext] by (simp add: c\<Gamma>_ctrace_of_oootrace)
    show "\<And>j. c\<tau> \<rho> j = c\<tau> (ctrace_of_oootrace \<pi>') j"
      using rt extend_pinput_Adv_ooo\<tau>'[OF ext] by (simp add: c\<tau>_ctrace_of_oootrace)
    show "cdset \<rho> = cdset (ctrace_of_oootrace \<pi>')"
    proof -
      have u: "{j. j < wm_pred \<pi>} \<union> {wm_pred \<pi> ..< i} = {j. j < i}"
        using wlt by auto
      show ?thesis
        using rd extend_pinput_Adv_wm_pred[OF ext]
        by (simp add: cdset_ctrace_of_oootrace u)
    qed
    show "clength \<rho> = clength (ctrace_of_oootrace \<pi>')"
      using rl extend_pinput_Adv_ooolength[OF ext]
      by (simp add: clength_ctrace_of_oootrace)
  qed
  with r show ?thesis by simp
qed

fun rinputs_of_pinput ::
  "'a pinput \<Rightarrow> (Formula.name \<times> 'a list) oootrace \<Rightarrow> 'a pinput list" where
  "rinputs_of_pinput (pinput.Adv i) \<pi> = map pinput.Cmp [wm_pred \<pi> ..< i]"
| "rinputs_of_pinput x \<pi> = [x]"

theorem extend_pinput_refined:
  assumes ext: "extend_pinput input \<pi> = Some \<pi>'"
  shows "extend_rinputs (rinputs_of_pinput input \<pi>) (ctrace_of_oootrace \<pi>)
           = Some (ctrace_of_oootrace \<pi>')"
proof (cases input)
  case (Val p i v)
  then show ?thesis using ext by (simp add: extend_rinput_ctrace_of_oootrace_Val)
next
  case (Adv i)
  then show ?thesis using ext by (simp add: extend_rinputs_ctrace_of_oootrace_Adv)
next
  case (TS i t)
  then show ?thesis using ext by (simp add: extend_rinput_ctrace_of_oootrace_TS)
next
  case (Cmp i)
  then show ?thesis using ext by (simp add: extend_pinput_Cmp)
qed

end