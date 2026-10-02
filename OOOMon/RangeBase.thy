theory RangeBase
  imports
    "MFODL_Monitor_Optimized.Monitor"
    "RangeObservationSequence"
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

definition enat_sub :: "nat \<Rightarrow> enat \<Rightarrow> nat" where "enat_sub n m = (case m of enat m \<Rightarrow> n - m | \<infinity> \<Rightarrow> 0)"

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

lemma eval_trm_cong: "(\<forall>x \<in> fv_trm t. v x = v' x) \<Longrightarrow> eval_trm v t = eval_trm v' t"
  by (induct t) auto

section \<open>Finite sets of time-points\<close>

text \<open>The operators of the prefix development carry progress as one number.  Under gapped
  progress the operator state holds a finite set of completed time-points, and it must be
  executable.  A sorted duplicate-free list is the simplest faithful carrier; the interval
  compression an implementation would use refines this representation and changes nothing
  proved against the abstraction to a set of naturals.\<close>

typedef tpset = "{xs :: nat list. sorted xs \<and> distinct xs}"
  by (rule exI[of _ "[]"]) auto

setup_lifting type_definition_tpset

lift_definition set_of :: "tpset \<Rightarrow> nat set" is set .

text \<open>The carrier is a LIST, so a completed set is finite by construction.  Stated here, beside
  the type, because it is what makes every announcement expressible: a claim batch is a finite
  list of tokens, so an operator may only announce a finite delta, and the delta of a temporal
  operator is bounded by its channels' completed sets rather than by the incoming claim's range.\<close>

lemma finite_set_of [simp]: "finite (set_of t)"
  by transfer simp

lift_definition tps_empty :: tpset is "[]" by simp

lift_definition tps_insert :: "nat \<Rightarrow> tpset \<Rightarrow> tpset" is
  "\<lambda>i xs. if i \<in> set xs then xs else insort i xs"
  by (auto simp: sorted_insort set_insort_key distinct_insort)

lemma set_of_tps_empty [simp]: "set_of tps_empty = {}"
  by transfer simp

lemma set_of_tps_insert [simp]: "set_of (tps_insert i t) = insert i (set_of t)"
  by transfer (auto simp: set_insort_key)

text \<open>The recovered watermark: the least time-point not in the set, computed by a scan.  On a
  gap-free set this is exactly the old frontier, which is what the suffix cleaners will cut at.\<close>

fun min_unc :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "min_unc [] n = n"
| "min_unc (x # xs) n =
     (if x = n then min_unc xs (Suc n) else if x < n then min_unc xs n else n)"

lemma min_unc_spec:
  "sorted xs \<Longrightarrow> distinct xs \<Longrightarrow>
   n \<le> min_unc xs n \<and> min_unc xs n \<notin> set xs \<and> {n..<min_unc xs n} \<subseteq> set xs"
proof (induction xs n rule: min_unc.induct)
  case (1 n)
  show ?case by simp
next
  case (2 x xs n)
  have sxs: "sorted xs" and dxs: "distinct xs" and xle: "\<And>y. y \<in> set xs \<Longrightarrow> x \<le> y"
    and xnotin: "x \<notin> set xs"
    using "2.prems" by auto
  show ?case
  proof (cases "x = n")
    case True
    have ih: "Suc n \<le> min_unc xs (Suc n) \<and> min_unc xs (Suc n) \<notin> set xs \<and>
              {Suc n..<min_unc xs (Suc n)} \<subseteq> set xs"
      using "2.IH"(1)[OF True sxs dxs] .
    have cover: "{n..<min_unc xs (Suc n)} \<subseteq> set (x # xs)"
    proof
      fix k assume k: "k \<in> {n..<min_unc xs (Suc n)}"
      show "k \<in> set (x # xs)"
      proof (cases "k = n")
        case True thus ?thesis using \<open>x = n\<close> by simp
      next
        case False
        hence "k \<in> {Suc n..<min_unc xs (Suc n)}" using k by auto
        thus ?thesis using ih by auto
      qed
    qed
    have nin: "min_unc xs (Suc n) \<notin> set (x # xs)"
      using ih True by auto
    show ?thesis using True ih cover nin by auto
  next
    case False
    show ?thesis
    proof (cases "x < n")
      case True
      have ih: "n \<le> min_unc xs n \<and> min_unc xs n \<notin> set xs \<and> {n..<min_unc xs n} \<subseteq> set xs"
        using "2.IH"(2)[OF False True sxs dxs] .
      have "min_unc xs n \<noteq> x" using ih True by auto
      thus ?thesis using ih False True by auto
    next
      case False'': False
      hence xgt: "n < x" using \<open>x \<noteq> n\<close> by arith
      have "n \<notin> set (x # xs)"
      proof
        assume "n \<in> set (x # xs)"
        hence "n = x \<or> n \<in> set xs" by simp
        thus False using xgt xle by force
      qed
      thus ?thesis using xgt \<open>x \<noteq> n\<close> by auto
    qed
  qed
qed

lift_definition tps_min_uncovered :: "tpset \<Rightarrow> nat" is "\<lambda>xs. min_unc xs 0" .

lemma tps_min_uncovered_notin: "tps_min_uncovered t \<notin> set_of t"
  by transfer (blast dest: min_unc_spec)

lemma tps_min_uncovered_covers: "{..<tps_min_uncovered t} \<subseteq> set_of t"
proof -
  have "{0..<tps_min_uncovered t} \<subseteq> set_of t"
    by transfer (blast dest: min_unc_spec)
  thus ?thesis by (simp add: atLeast0LessThan)
qed

lemma tps_min_uncovered_eq:
  assumes eq: "set_of t = {..<w}"
  shows "tps_min_uncovered t = w"
proof -
  have lo: "w \<le> tps_min_uncovered t"
    using tps_min_uncovered_notin[of t, unfolded eq] by simp
  have hi: "tps_min_uncovered t \<le> w"
    using tps_min_uncovered_covers[of t, unfolded eq] by (simp add: lessThan_subset_iff)
  show ?thesis using lo hi by simp
qed

section \<open>The completion algebra\<close>

definition valid_Cmp :: "nat set \<Rightarrow> nat set \<Rightarrow> nat set \<Rightarrow> bool" where
  "valid_Cmp A D D' \<longleftrightarrow> D \<subseteq> D' \<and> A = D' - D"

codatatype ('i, 'o) op = Op (step: "'i \<Rightarrow> 'o list \<times> ('i, 'o) op")

definition "steps op is = fold (\<lambda>i (vs, op). let (vs', op') = step op i in (vs @ vs', op')) is ([], op)"

lemma map_filter_list_update: "i < length xs \<Longrightarrow> g x = g (xs ! i) \<Longrightarrow> P x = P (xs ! i) \<Longrightarrow> map g (filter P (list_update xs i x)) = map g (filter P xs)"
  by (induct xs arbitrary: i) (auto simp: nth_Cons' split: if_splits nat.splits)

lemma sorted_insert_mid:
  "sorted (a @ b) \<Longrightarrow> (\<forall>x\<in>set a. x \<le> (t::'b::linorder)) \<Longrightarrow> (\<forall>y\<in>set b. t \<le> y) \<Longrightarrow> sorted (a @ t # b)"
  by (auto simp: sorted_append)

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

abbreviation match where
  "match ts v \<equiv> (case Monitor.match ts v of None \<Rightarrow> [] | Some f \<Rightarrow> [map (the o f) (fv_tra (Pred STR '''' ts))])"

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

definition perm_tuple :: "'a list \<Rightarrow> 'a list \<Rightarrow> 'b list \<Rightarrow> 'b list" where
  "perm_tuple A B X = map (\<lambda>i. X ! i) (map (index A) B)"

text \<open>The definitional equation prints as \<open>map (nth X) \<dots>\<close> in the target language, and the
  partial application \<open>nth X\<close> already matches \<open>X\<close> against \<open>x # xs\<close> there, so a closed
  subformula (\<open>X = []\<close>) aborts even though \<open>B = []\<close> means no index is ever taken.  Keep
  \<open>nth\<close> fully applied under the binder.\<close>

lemma perm_tuple_code [code]:
  "perm_tuple A B X = map (\<lambda>b. X ! index A b) B"
  unfolding perm_tuple_def by simp

primrec these :: "'a option list \<Rightarrow> 'a list" where
"these [] = []" |
"these (x # xs) = (case x of None \<Rightarrow> these xs | Some y \<Rightarrow> y # these xs)"

lemma set_these[simp]: "set (these xs) = Option.these (set xs)"
  by (induct xs) (auto split: option.splits)

value "join_tuple [2,3] [2, 3] ([]::nat list) ([]::nat list) "
value "join_tuple [1,2] [''a'', ''b''] [2,3] [''b'', ''c'']"
value "join_tuple [2,3] [''b'', ''c''] [1,2] [''a'', ''b'']"

value "fv_tra (Pred STR ''p'' [Formula.Var 1, Formula.Var 2, Formula.Var 0])"
value "fv_tra (Pred STR ''p'' [Formula.Var 2, Formula.Var 5, Formula.Var 7])"
value "fv_tra (Join (Pred STR ''p'' [Formula.Var 0, Formula.Var 1, Formula.Var 2]) (Pred STR ''p'' [Formula.Var 2, Formula.Var 5, Formula.Var 7]))"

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

hide_const (open) complete

lemma length_fv_tra[simp]: "length (fv_tra \<alpha>) = card (fv (mfotl_of_tra \<alpha>))"
  by (metis distinct_card distinct_fv_tra set_fv_tra)

lemma match_SomeD: "Monitor.match ts v = Some f \<Longrightarrow>
  \<forall>t\<in>set ts. Formula.is_Var t \<or> Formula.is_Const t \<Longrightarrow>
  length ts = length v \<and> dom f = FV_tra (Pred STR '''' ts) \<and> map (eval_trm f) ts = v"
  by (induction ts v arbitrary: f rule: match.induct, auto split: if_splits option.splits trm.splits, blast, smt (verit) Formula.fvi_trm.simps(1) RangeBase.eval_trm.simps(1,2) bot_least diff_zero fun_upd_apply le_neq_implies_less match_fvi_trm_Some singletonI trm.is_Const_def trm.is_Var_def zero_order(3))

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
proof (cases x, goal_cases)
  case (1 z)
  then have "z = 0 \<or> z = 1" by auto
  then show ?case using 1 by auto
qed

lemma exhaust_2': "x = 1 \<or> (x :: 2) = 2"
  using exhaust_2 by force

lemma steps_Nil[simp,code]: "steps op [] = ([], op)" by (auto simp: steps_def)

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

lemma not1_2_eq_2: "a \<noteq> 1 \<Longrightarrow> (a :: 2) = 2"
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

lemma length_perm_tuple[simp]: "length (perm_tuple A B X) = length B"
  unfolding perm_tuple_def by simp

lemma Max_insert:
  assumes "finite B"
  shows "Max (insert A B) = A \<or> Max (insert A B) \<in> B"
proof -
  have "Max (insert A B) \<in> insert A B"
    by (metis assms insertCI finite.insertI Max_in Collect_empty_eq Collect_mem_eq)
  then show ?thesis
    by blast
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

lemma maps_pair_set:
  "set (List.maps (\<lambda>(v, is). map (\<lambda>i. (v, i)) is) xs)
   = {(v, i). \<exists>is. (v, is) \<in> set xs \<and> i \<in> set is}"
  by force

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

lemma these_finite[simp]: "finite A \<Longrightarrow> finite (Option.these A)"
  by (simp add: Option.these_def)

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

(*  One progress token carrying a RANGE of completed time-points.

    The deleted prefix development had two tokens: an ADV, moving a frontier (a bulk claim
    about [f k, i)), and a point completion.  They were redundant: both are claims that a
    set of time-points is complete, differing only in shape.  Here there is ONE token,
    Cmp k lo hi, meaning "[lo, hi) is complete on channel k", and both old tokens are its
    special cases:

      the old Adv k i   is   Cmp k (hull dn k) i   -- extend the prefix up to i
      the old point i   is   Cmp k i (Suc i)       -- complete the single point i

    Nothing in the token says whether a claim extends a prefix or lands above a gap.  The
    receiver decides that, by choosing which VIEW of its completed set it reads:

      covered dn k i  -- membership, for licensing a negative conclusion
      hull dn k       -- least uncovered time-point, for garbage collection

    This material (formerly theory Tokens) is additive over the Base content above: it
    introduces a parallel wire, so no existing development is touched.
*)

section \<open>Inserting a range into the completed set\<close>

lemma set_of_fold_tps_insert: "set_of (fold tps_insert xs t) = set_of t \<union> set xs"
  by (induct xs arbitrary: t) auto

definition tps_insert_range :: "nat \<Rightarrow> nat \<Rightarrow> tpset \<Rightarrow> tpset" where
  "tps_insert_range lo hi t = fold tps_insert [lo ..< hi] t"

lemma set_of_tps_insert_range [simp]:
  "set_of (tps_insert_range lo hi t) = set_of t \<union> {lo ..< hi}"
  unfolding tps_insert_range_def by (simp add: set_of_fold_tps_insert)

lemma tps_insert_range_mono: "set_of t \<subseteq> set_of (tps_insert_range lo hi t)"
  by simp

text \<open>The single-point and prefix-extension special cases.\<close>

lemma set_of_tps_insert_range_point:
  "set_of (tps_insert_range i (Suc i) t) = insert i (set_of t)"
  by simp

section \<open>The two views of a completed set\<close>

definition covered :: "tpset \<Rightarrow> nat \<Rightarrow> bool" where
  "covered t i \<longleftrightarrow> i \<in> set_of t"

definition hull_of :: "tpset \<Rightarrow> nat" where
  "hull_of t = tps_min_uncovered t"

lemma covered_hull: "i < hull_of t \<Longrightarrow> covered t i"
  unfolding covered_def hull_of_def using tps_min_uncovered_covers by blast

lemma not_covered_hull: "\<not> covered t (hull_of t)"
  unfolding covered_def hull_of_def by (rule tps_min_uncovered_notin)

text \<open>Filling the hole at the hull can move it by an unbounded amount, which is the point of
  keeping the set and deriving the hull rather than folding a scalar.\<close>

lemma hull_of_mono: "set_of t \<subseteq> set_of t' \<Longrightarrow> hull_of t \<le> hull_of t'"
proof -
  assume sub: "set_of t \<subseteq> set_of t'"
  have "{..< hull_of t} \<subseteq> set_of t'"
    using tps_min_uncovered_covers sub unfolding hull_of_def by blast
  hence "hull_of t' \<notin> {..< hull_of t}"
    using not_covered_hull unfolding covered_def by blast
  thus ?thesis by simp
qed

section \<open>The wire\<close>

datatype ('k, 'a) input =
    Val (inp: 'k) (tp_of: tp) "'a list"
  | is_TS: TS (tp_of: tp) ts
  | Cmp (inp: 'k) (ilo: tp) (ihi: tp)

text \<open>\<open>output\<close> is an outer-syntax keyword, so the type name has to be quoted HERE, at
  the declaration.  Every later use sits inside inner syntax and needs no quoting.\<close>

datatype 'a "output" =
    oVal (otp_of: tp) "'a list"
  | oCmp (olo: tp) (ohi: tp)

fun oi :: "'k \<Rightarrow> 'a output \<Rightarrow> ('k, 'a) input" where
  "oi k (oVal i v) = Val k i v"
| "oi k (oCmp lo hi) = Cmp k lo hi"

section \<open>Legality of a token stream\<close>

text \<open>Two obligations, and both matter.  A fact may only arrive at a time-point that is not
  yet complete: this is what makes completion irrevocable, and without it a completed
  time-point could be re-opened and no per-time-point conclusion would be stable.  A
  completion claim must be fresh: it announces exactly what it adds, which is the exactness
  half of the old valid_Adv algebra restated on sets.\<close>

fun valid_inputs :: "('k \<Rightarrow> tpset) \<Rightarrow> ('k \<Rightarrow> 'b list) \<Rightarrow> ('k, 'a) input list \<Rightarrow> bool" where
  "valid_inputs dn attrs [] = True"
| "valid_inputs dn attrs (Val k i v # is) =
     (\<not> covered (dn k) i \<and> length v = length (attrs k) \<and> valid_inputs dn attrs is)"
| "valid_inputs dn attrs (TS tp t # is) = valid_inputs dn attrs is"
| "valid_inputs dn attrs (Cmp k lo hi # is) =
     (lo \<le> hi \<and> {lo ..< hi} \<inter> set_of (dn k) = {} \<and>
      valid_inputs (dn(k := tps_insert_range lo hi (dn k))) attrs is)"

text \<open>A completion claim on the output side is legal exactly when it is fresh with respect to
  what has already been announced, so the announced set grows and the claims are its deltas.\<close>

text \<open>Both halves of the output contract mirror the input contract exactly.  A verdict may only
  be reported at a time-point this stream has NOT yet declared complete: that is what makes a
  completion irrevocable on the output side, and it is what lets a downstream buffered operator
  collect state below its floor.  Without it a stream could re-open a time-point it had closed,
  and a consumer that had already discarded its bookkeeping there would re-emit.\<close>

fun valid_outputs :: "nat set \<Rightarrow> nat \<Rightarrow> 'a output list \<Rightarrow> bool" where
  "valid_outputs D n [] = True"
| "valid_outputs D n (oVal i v # os) = (i \<notin> D \<and> length v = n \<and> valid_outputs D n os)"
| "valid_outputs D n (oCmp lo hi # os) =
     (lo \<le> hi \<and> {lo ..< hi} \<inter> D = {} \<and> valid_outputs (D \<union> {lo ..< hi}) n os)"

text \<open>The freshness half, in the form a consumer uses it: a verdict token never lands inside the
  set already announced, so a consumer may treat everything below its floor as settled.\<close>

lemma valid_outputs_Val_fresh:
  "valid_outputs D n os \<Longrightarrow> oVal i v \<in> set os \<Longrightarrow> i \<notin> D"
proof (induct os arbitrary: D)
  case Nil thus ?case by simp
next
  case (Cons a os)
  show ?case
  proof (cases a)
    case (oVal j w)
    show ?thesis
    proof (cases "a = oVal i v")
      case True with oVal Cons.prems(1) show ?thesis by auto
    next
      case False
      with Cons.prems(2) have "oVal i v \<in> set os" by auto
      moreover from Cons.prems(1) oVal have "valid_outputs D n os" by simp
      ultimately show ?thesis using Cons.hyps by blast
    qed
  next
    case (oCmp lo hi)
    from Cons.prems(2) oCmp have inos: "oVal i v \<in> set os" by auto
    from Cons.prems(1) oCmp have "valid_outputs (D \<union> {lo ..< hi}) n os" by simp
    from Cons.hyps[OF this inos] show ?thesis by blast
  qed
qed

text \<open>The announced set of an output batch, and the fact that it is exactly the delta.\<close>

fun announced :: "'a output list \<Rightarrow> nat set" where
  "announced [] = {}"
| "announced (oVal i v # os) = announced os"
| "announced (oCmp lo hi # os) = {lo ..< hi} \<union> announced os"

lemma announced_append [simp]: "announced (xs @ ys) = announced xs \<union> announced ys"
proof (induct xs)
  case Nil thus ?case by simp
next
  case (Cons a xs) thus ?case by (cases a) auto
qed

lemma announced_fresh: "valid_outputs D n os \<Longrightarrow> announced os \<inter> D = {}"
proof (induct os arbitrary: D)
  case Nil thus ?case by simp
next
  case (Cons a os)
  show ?case
  proof (cases a)
    case (oVal i v)
    with Cons show ?thesis by simp
  next
    case (oCmp lo hi)
    with Cons.prems have d1: "{lo ..< hi} \<inter> D = {}"
      and d2: "valid_outputs (D \<union> {lo ..< hi}) n os" by simp_all
    from Cons.hyps[OF d2] have "announced os \<inter> (D \<union> {lo ..< hi}) = {}" .
    hence "announced os \<inter> D = {}" by blast
    with d1 oCmp show ?thesis by auto
  qed
qed

lemma announced_valid_Cmp:
  "valid_outputs D n os \<Longrightarrow> valid_Cmp (announced os) D (D \<union> announced os)"
  using announced_fresh by (auto simp: valid_Cmp_def)

lemma valid_outputs_mono: "valid_outputs D n os \<Longrightarrow> D \<subseteq> D \<union> announced os"
  by blast

section \<open>Relating a range claim to the old two tokens\<close>

text \<open>Both old tokens are instances, which is the sense in which one token suffices.\<close>

lemma range_is_point: "set_of (tps_insert_range i (Suc i) t) = insert i (set_of t)"
  by simp

lemma range_is_prefix_bump:
  assumes "set_of t = {..< n}" and "n \<le> i"
  shows "set_of (tps_insert_range n i t) = {..< i}"
  using assms by force

lemma hull_after_prefix_bump:
  assumes "set_of t = {..< n}" and "n \<le> i"
  shows "hull_of (tps_insert_range n i t) = i"
proof -
  have "set_of (tps_insert_range n i t) = {..< i}" by (rule range_is_prefix_bump[OF assms])
  thus ?thesis unfolding hull_of_def by (rule tps_min_uncovered_eq)
qed

(*  The trace and the reference semantics for the range wire.

    Written fresh rather than migrated.  The prefix development stores progress twice: a
    contiguous "complete" list plus, since the gapped extension, a set of completions above
    it.  That duplication is what forced two tokens.  Here the trace stores ONE completed
    set, and the prefix is recovered as a view (rhull) when a consumer wants it.

    Consequences that fall out rather than being arranged:
      - one token suffices (Cmp), because there is one thing to claim about;
      - "nothing changes at a completed time-point" is provable directly from the input
        contract, which is what every per-time-point conclusion rests on;
      - the AntiJoin guard is a membership test, so a verdict is available as soon as its
        own time-point is complete, whatever happened at earlier ones.
*)

section \<open>A trace whose progress is a set\<close>

text \<open>A time-point carries a fact set and possibly a timestamp.  A completed time-point must
  exist and must have a timestamp: a completion claim is only meaningful once the time-point
  is on the wire, and the timestamps of known points are sorted.\<close>

typedef 'a rtrace =
  "{(tps :: ('a set \<times> nat option) list, dset :: nat set).
     sorted (map (the o snd) (filter (\<lambda>x. snd x \<noteq> None) tps)) \<and>
     (\<forall>i \<in> dset. i < length tps \<and> snd (tps ! i) \<noteq> None)}"
  by (rule exI[of _ "([], {})"]) auto

setup_lifting type_definition_rtrace

lift_definition tps :: "'a rtrace \<Rightarrow> ('a set \<times> nat option) list" is fst .
lift_definition dset :: "'a rtrace \<Rightarrow> nat set" is snd .
lift_definition rlength :: "'a rtrace \<Rightarrow> nat" is "\<lambda>(tps, _). length tps" .
lift_definition rempty :: "'a rtrace" is "([], {})" by auto

lift_definition r\<Gamma> :: "'a rtrace \<Rightarrow> nat \<Rightarrow> 'a set" is
  "\<lambda>(tps, _) i. if i < length tps then fst (tps ! i) else {}" .

lift_definition r\<tau> :: "'a rtrace \<Rightarrow> nat \<Rightarrow> nat option" is
  "\<lambda>(tps, _) i. if i < length tps then snd (tps ! i) else None" .

lemma r\<Gamma>_rempty [simp]: "r\<Gamma> rempty i = {}" by transfer simp
lemma r\<tau>_rempty [simp]: "r\<tau> rempty i = None" by transfer simp
lemma dset_rempty [simp]: "dset rempty = {}" by transfer simp

text \<open>The completed set is the progress, full stop.  The prefix is a derived view.\<close>

definition rhull :: "'a rtrace \<Rightarrow> nat" where
  "rhull \<pi> = (LEAST n. n \<notin> dset \<pi>)"

text \<open>\<^bold>\<open>No consumer.\<close>  \<^const>\<open>rhull\<close> is kept deliberately: it is the only place in
  this session where the recoverability claim made in the design note above is actually written
  down as a function, so deleting it would leave that note asserting a property with nothing
  behind it.  It is a design claim, not dead code awaiting removal.\<close>

text \<open>The timestamp BOUNDS a time-point can still take, given what the trace records: the
  largest timestamp known at or before it, and the smallest known at or after it.  Transferred
  verbatim from the refined development -- they read only \<^const>\<open>r\<tau>\<close> and
  \<^const>\<open>rlength\<close>.\<close>

definition lower :: "'a rtrace \<Rightarrow> nat \<Rightarrow> nat" where
  "lower \<pi> tp = Max (insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> tp})))"

definition upper :: "'a rtrace \<Rightarrow> nat \<Rightarrow> enat" where
  "upper \<pi> tp = Min (insert \<infinity> (enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> tp \<and> x < rlength \<pi>}))))"

text \<open>A completed time-point lies within the recorded prefix -- part of the type invariant,
  and what \<open>rembed_rupper_eq\<close> needs to pinch the upper bound at a completed point.\<close>

lemma dset_lt_rlength: "i \<in> dset \<pi> \<Longrightarrow> i < rlength \<pi>"
  by transfer auto

lemma dset_complete_has_ts: "i \<in> dset \<pi> \<Longrightarrow> r\<tau> \<pi> i \<noteq> None"
  by transfer auto

lemma r\<tau>_rlength: "r\<tau> \<pi> i \<noteq> None \<Longrightarrow> i < rlength \<pi>"
  by transfer (auto split: if_splits)

subsection \<open>Known timestamps are sorted, and the bounds pinch where they are known\<close>

text \<open>The typedef invariant says the timestamps that ARE recorded appear in time-point order.
  Reading it back off a pair of time-points is the one place that invariant is used, and it goes
  through \<^const>\<open>reindex\<close>, the general list machinery Base.thy uses for the same step on the
  prefix trace (\<open>ooo\<tau>_Some_mono\<close>).  The range trace is the easier case: one list, so
  only the last branch of that proof survives.\<close>

lemma r\<tau>_Some_mono:
  assumes "r\<tau> \<pi> a = Some s" and "r\<tau> \<pi> b = Some t" and "a \<le> b"
  shows "s \<le> t"
  using assms
proof (transfer fixing: a b, goal_cases)
  case (1 \<pi> s t)
  obtain tps dset where p: "\<pi> = (tps, dset)" by (cases \<pi>) auto
  let ?P = "\<lambda>x. snd x \<noteq> None"
  from 1(1) p have S: "sorted (map (the \<circ> snd) (filter ?P tps))" by simp
  from 1(2) p have ha: "a < length tps" and sa: "snd (tps ! a) = Some s"
    by (auto split: if_splits)
  from 1(3) p have hb: "b < length tps" and sb: "snd (tps ! b) = Some t"
    by (auto split: if_splits)
  have Pa: "?P (tps ! a)" and Pb: "?P (tps ! b)" using sa sb by auto
  text \<open>\<open>P\<close> is pinned at every use: \<open>?P (?xs ! ?i)\<close> against a concrete
    \<open>snd (tps ! b) \<noteq> None\<close> is a higher-order match with several solutions, and
    \<open>OF\<close> rejects it as ambiguous rather than picking one.\<close>
  have r_le: "reindex ?P tps a \<le> reindex ?P tps b"
    by (rule reindex_mono[where P = "\<lambda>x. snd x \<noteq> None", OF hb Pa Pb 1(4)])
  have r_len: "reindex ?P tps b < length (filter ?P tps)"
    by (rule reindex_le_length[where P = "\<lambda>x. snd x \<noteq> None", OF hb Pb])
  have r_len_a: "reindex ?P tps a < length (filter ?P tps)"
    by (rule reindex_le_length[where P = "\<lambda>x. snd x \<noteq> None", OF ha Pa])
  have e1: "map (the \<circ> snd) (filter ?P tps) ! reindex ?P tps a = s"
    using filter_reindex[where P = "\<lambda>x. snd x \<noteq> None", OF ha Pa] sa r_len_a by simp
  have e2: "map (the \<circ> snd) (filter ?P tps) ! reindex ?P tps b = t"
    using filter_reindex[where P = "\<lambda>x. snd x \<noteq> None", OF hb Pb] sb r_len by simp
  from S r_le r_len e1 e2 show ?case by (metis length_map sorted_nth_mono)
qed

text \<open>Consequently the bounds PINCH at a time-point whose timestamp is recorded: nothing at or
  before it can exceed that timestamp, and nothing at or after it can undercut it.  Note this is
  intrinsic to the trace -- it needs no embedding into a concrete trace, so it is available to the
  correctness layer, which has no \<open>\<sigma>\<close> to appeal to.\<close>

lemma lower_eq_known:
  assumes t: "r\<tau> \<pi> i = Some s"
  shows "lower \<pi> i = s"
proof -
  let ?A = "insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> i}))"
  have fin: "finite ?A" by (simp add: Option.these_def)
  have mem: "s \<in> ?A" using t by (force simp: Option.these_def)
  have ub: "u \<le> s" if "u \<in> ?A" for u
  proof -
    from that consider "u = 0" | "u \<in> Option.these (r\<tau> \<pi> ` {x. x \<le> i})" by auto
    thus ?thesis
    proof cases
      case 1 thus ?thesis by simp
    next
      case 2
      then obtain k where k: "k \<le> i" and ku: "r\<tau> \<pi> k = Some u"
        by (auto simp: Option.these_def)
      show ?thesis by (rule r\<tau>_Some_mono[OF ku t k])
    qed
  qed
  show ?thesis unfolding lower_def by (rule Max_eqI[OF fin ub mem])
qed

lemma upper_eq_known:
  assumes t: "r\<tau> \<pi> i = Some s"
  shows "upper \<pi> i = enat s"
proof -
  have len: "i < rlength \<pi>" using t by (simp add: r\<tau>_rlength)
  let ?A = "insert \<infinity> (enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> i \<and> x < rlength \<pi>})))"
  have "{x. i \<le> x \<and> x < rlength \<pi>} = {i ..< rlength \<pi>}" by auto
  hence fin: "finite ?A" by (simp add: Option.these_def)
  have mem: "enat s \<in> ?A" using t len by (force simp: Option.these_def)
  have lb: "enat s \<le> u" if "u \<in> ?A" for u
  proof -
    from that consider "u = \<infinity>"
      | "u \<in> enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> i \<and> x < rlength \<pi>}))" by auto
    thus ?thesis
    proof cases
      case 1 thus ?thesis by simp
    next
      case 2
      then obtain w k where uw: "u = enat w" and k: "i \<le> k" and kw: "r\<tau> \<pi> k = Some w"
        by (auto simp: Option.these_def)
      have "s \<le> w" by (rule r\<tau>_Some_mono[OF t kw k])
      thus ?thesis unfolding uw by simp
    qed
  qed
  show ?thesis unfolding upper_def by (rule Min_eqI[OF fin lb mem])
qed

text \<open>The bounds are never empty: whatever the trace has recorded, the lower bound does not
  exceed the upper one.  Both witnesses are recorded timestamps, at a point at or before \<open>i\<close>
  and at a point at or after it, so this is again just sortedness.\<close>

lemma lower_le_upper: "enat (lower \<pi> i) \<le> upper \<pi> i"
proof -
  let ?L = "insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> i}))"
  let ?U = "insert \<infinity> (enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> i \<and> x < rlength \<pi>})))"
  have finL: "finite ?L" by (simp add: Option.these_def)
  have "{x. i \<le> x \<and> x < rlength \<pi>} = {i ..< rlength \<pi>}" by auto
  hence finU: "finite ?U" by (simp add: Option.these_def)
  have memL: "lower \<pi> i \<in> ?L" unfolding lower_def by (rule Max_in[OF finL]) simp
  have memU: "upper \<pi> i \<in> ?U" unfolding upper_def by (rule Min_in[OF finU]) simp
  show ?thesis
  proof (cases "upper \<pi> i")
    case infinity thus ?thesis by simp
  next
    case (enat u)
    from memU enat obtain m where m: "i \<le> m" and mu: "r\<tau> \<pi> m = Some u"
      by (auto simp: Option.these_def)
    show ?thesis
    proof (cases "lower \<pi> i = 0")
      case True thus ?thesis unfolding enat True by simp
    next
      case False
      with memL obtain k where k: "k \<le> i" and kl: "r\<tau> \<pi> k = Some (lower \<pi> i)"
        by (auto simp: Option.these_def)
      have km: "k \<le> m" using k m by simp
      have "lower \<pi> i \<le> u" by (rule r\<tau>_Some_mono[OF kl mu km])
      thus ?thesis unfolding enat by simp
    qed
  qed
qed

text \<open>So the BOUNDS form of a two-time-point condition collapses to the EXACT form as soon as
  both timestamps are known.  Stated for an arbitrary binary predicate, because
  \<^const>\<open>Prev\<close>, \<^const>\<open>Next\<close> and, later, \<^const>\<open>Since\<close> and
  \<^const>\<open>Until\<close> all need exactly this step, in both directions: the bounds form is what an
  operator can decide early, the exact form is what a completed time-point pins down.\<close>

lemma bounds_collapse:
  assumes a: "r\<tau> \<pi> x = Some s" and b: "r\<tau> \<pi> y = Some u"
  shows "(\<forall>t t'. lower \<pi> x \<le> t \<longrightarrow> enat t \<le> upper \<pi> x \<longrightarrow>
                 lower \<pi> y \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> y \<longrightarrow> P t t') \<longleftrightarrow> P s u"
  unfolding lower_eq_known[OF a] upper_eq_known[OF a]
            lower_eq_known[OF b] upper_eq_known[OF b]
  by auto

subsection \<open>What ONE new timestamp does to the bounds\<close>

text \<open>Recording a single timestamp moves the bounds in exactly one way: at or after the new
  point only the lower bound can rise, at or before it only the upper bound can drop.  Everything
  else is untouched.

  This is the TRACE half of keeping an operator's observation sequence in step with the trace, and
  it is worth having separately because it is cheap -- it reads only the definitions -- whereas the
  matching statement about \<open>insert_into_obsseq\<close> is where the real work lives.  Stated on
  the \<^const>\<open>r\<tau>\<close> equation rather than on \<open>extends\<close> so that it does not drag
  the token datatype in; the \<open>pTS\<close> case of \<open>extends\<close> supplies exactly
  these hypotheses.\<close>

lemma lower_add_ts:
  assumes tau: "\<And>j. r\<tau> \<pi>' j = (if j = i then Some t else r\<tau> \<pi> j)"
      and none: "r\<tau> \<pi> i = None"
  shows "lower \<pi>' k = (if i \<le> k then max (lower \<pi> k) t else lower \<pi> k)"
proof -
  let ?S = "Option.these (r\<tau> \<pi> ` {x. x \<le> k})"
  have fin: "finite ?S" by (simp add: Option.these_def)
  have seq: "Option.these (r\<tau> \<pi>' ` {x. x \<le> k}) = (if i \<le> k then insert t ?S else ?S)"
  proof (rule set_eqI)
    fix u
    show "(u \<in> Option.these (r\<tau> \<pi>' ` {x. x \<le> k}))
        = (u \<in> (if i \<le> k then insert t ?S else ?S))"
    proof
      assume "u \<in> Option.these (r\<tau> \<pi>' ` {x. x \<le> k})"
      then obtain x where xk: "x \<le> k" and xu: "r\<tau> \<pi>' x = Some u"
        by (auto simp: Option.these_def)
      show "u \<in> (if i \<le> k then insert t ?S else ?S)"
      proof (cases "x = i")
        case True
        have "u = t" using xu tau unfolding True by simp
        moreover have "i \<le> k" using xk unfolding True .
        ultimately show ?thesis by simp
      next
        case False
        hence "r\<tau> \<pi> x = Some u" using xu tau by simp
        hence "u \<in> ?S" using xk by (force simp: Option.these_def)
        thus ?thesis by simp
      qed
    next
      assume A: "u \<in> (if i \<le> k then insert t ?S else ?S)"
      show "u \<in> Option.these (r\<tau> \<pi>' ` {x. x \<le> k})"
      proof (cases "i \<le> k \<and> u = t")
        case True
        hence "r\<tau> \<pi>' i = Some u" using tau by simp
        thus ?thesis using True by (force simp: Option.these_def)
      next
        case False
        hence "u \<in> ?S" using A by (auto split: if_splits)
        then obtain x where xk: "x \<le> k" and xu: "r\<tau> \<pi> x = Some u"
          by (auto simp: Option.these_def)
        have "x \<noteq> i" using xu none by auto
        hence "r\<tau> \<pi>' x = Some u" using xu tau by simp
        thus ?thesis using xk by (force simp: Option.these_def)
      qed
    qed
  qed
  show ?thesis
  proof (cases "i \<le> k")
    case True
    have "lower \<pi>' k = Max (insert 0 (insert t ?S))"
      unfolding lower_def seq using True by simp
    also have "\<dots> = Max (insert t (insert 0 ?S))" by (simp add: insert_commute)
    also have "\<dots> = max t (Max (insert 0 ?S))" using fin by (simp add: Max_insert)
    finally show ?thesis unfolding lower_def using True by (simp add: max.commute)
  next
    case False
    thus ?thesis unfolding lower_def seq by simp
  qed
qed

lemma upper_add_ts:
  assumes tau: "\<And>j. r\<tau> \<pi>' j = (if j = i then Some t else r\<tau> \<pi> j)"
      and none: "r\<tau> \<pi> i = None"
      and len: "rlength \<pi> \<le> rlength \<pi>'"
  shows "upper \<pi>' k = (if k \<le> i then min (upper \<pi> k) (enat t) else upper \<pi> k)"
proof -
  let ?T = "Option.these (r\<tau> \<pi> ` {x. x \<ge> k \<and> x < rlength \<pi>})"
  have "{x. k \<le> x \<and> x < rlength \<pi>} = {k ..< rlength \<pi>}" by auto
  hence fin: "finite (enat ` ?T)" by (simp add: Option.these_def)
  have ti: "r\<tau> \<pi>' i = Some t" using tau by simp
  hence ilen: "i < rlength \<pi>'" by (simp add: r\<tau>_rlength)
  text \<open>Widening the range to \<open>rlength \<pi>'\<close> contributes nothing beyond the new point:
    every index the extension adds carries no timestamp, so it drops out of
    \<^const>\<open>Option.these\<close> anyway.  That is why the \<open>< rlength\<close> restriction can be
    moved between the two traces for free.\<close>
  have seq: "Option.these (r\<tau> \<pi>' ` {x. x \<ge> k \<and> x < rlength \<pi>'})
           = (if k \<le> i then insert t ?T else ?T)"
  proof (rule set_eqI)
    fix u
    show "(u \<in> Option.these (r\<tau> \<pi>' ` {x. x \<ge> k \<and> x < rlength \<pi>'}))
        = (u \<in> (if k \<le> i then insert t ?T else ?T))"
    proof
      assume "u \<in> Option.these (r\<tau> \<pi>' ` {x. x \<ge> k \<and> x < rlength \<pi>'})"
      then obtain x where xk: "k \<le> x" and xu: "r\<tau> \<pi>' x = Some u"
        by (auto simp: Option.these_def)
      show "u \<in> (if k \<le> i then insert t ?T else ?T)"
      proof (cases "x = i")
        case True
        have "u = t" using xu tau unfolding True by simp
        moreover have "k \<le> i" using xk unfolding True .
        ultimately show ?thesis by simp
      next
        case False
        hence xp: "r\<tau> \<pi> x = Some u" using xu tau by simp
        hence "x < rlength \<pi>" by (simp add: r\<tau>_rlength)
        hence "u \<in> ?T" using xk xp by (force simp: Option.these_def)
        thus ?thesis by simp
      qed
    next
      assume A: "u \<in> (if k \<le> i then insert t ?T else ?T)"
      show "u \<in> Option.these (r\<tau> \<pi>' ` {x. x \<ge> k \<and> x < rlength \<pi>'})"
      proof (cases "k \<le> i \<and> u = t")
        case True
        hence "r\<tau> \<pi>' i = Some u" using ti by simp
        thus ?thesis using True ilen by (force simp: Option.these_def)
      next
        case False
        hence "u \<in> ?T" using A by (auto split: if_splits)
        then obtain x where xk: "k \<le> x" and xl: "x < rlength \<pi>"
          and xu: "r\<tau> \<pi> x = Some u" by (auto simp: Option.these_def)
        have "x \<noteq> i" using xu none by auto
        hence "r\<tau> \<pi>' x = Some u" using xu tau by simp
        thus ?thesis using xk xl len by (force simp: Option.these_def)
      qed
    qed
  qed
  show ?thesis
  proof (cases "k \<le> i")
    case True
    have "upper \<pi>' k = Min (insert \<infinity> (enat ` insert t ?T))"
      unfolding upper_def seq using True by simp
    also have "\<dots> = Min (insert \<infinity> (insert (enat t) (enat ` ?T)))" by simp
    also have "\<dots> = Min (insert (enat t) (insert \<infinity> (enat ` ?T)))"
      by (simp add: insert_commute)
    also have "\<dots> = min (enat t) (Min (insert \<infinity> (enat ` ?T)))"
      using fin by (simp add: Min_insert)
    finally show ?thesis unfolding upper_def using True by (simp add: min.commute)
  next
    case False
    thus ?thesis unfolding upper_def seq by simp
  qed
qed

text \<open>Conversely, a token that records NO timestamp leaves both bounds alone -- even though it
  may extend the recorded prefix, because every index it adds carries \<open>None\<close> and so
  contributes nothing to either extremum.  This is what makes the interval test invariant across a
  fact or a claim, so only a timestamp event can change a Prev/Next verdict.\<close>

lemma lower_tau_cong:
  assumes tau: "\<And>j. r\<tau> \<pi>' j = r\<tau> \<pi> j"
  shows "lower \<pi>' k = lower \<pi> k"
  unfolding lower_def using tau by simp

lemma upper_tau_cong:
  assumes tau: "\<And>j. r\<tau> \<pi>' j = r\<tau> \<pi> j" and len: "rlength \<pi> \<le> rlength \<pi>'"
  shows "upper \<pi>' k = upper \<pi> k"
proof -
  have "Option.these (r\<tau> \<pi>' ` {x. x \<ge> k \<and> x < rlength \<pi>'})
      = Option.these (r\<tau> \<pi> ` {x. x \<ge> k \<and> x < rlength \<pi>})"
  proof (rule set_eqI)
    fix u
    show "(u \<in> Option.these (r\<tau> \<pi>' ` {x. x \<ge> k \<and> x < rlength \<pi>'}))
        = (u \<in> Option.these (r\<tau> \<pi> ` {x. x \<ge> k \<and> x < rlength \<pi>}))"
    proof
      assume "u \<in> Option.these (r\<tau> \<pi>' ` {x. x \<ge> k \<and> x < rlength \<pi>'})"
      then obtain x where xk: "k \<le> x" and xu: "r\<tau> \<pi>' x = Some u"
        by (auto simp: Option.these_def)
      have xp: "r\<tau> \<pi> x = Some u" using xu tau by simp
      hence "x < rlength \<pi>" by (simp add: r\<tau>_rlength)
      thus "u \<in> Option.these (r\<tau> \<pi> ` {x. x \<ge> k \<and> x < rlength \<pi>})"
        using xk xp by (force simp: Option.these_def)
    next
      assume "u \<in> Option.these (r\<tau> \<pi> ` {x. x \<ge> k \<and> x < rlength \<pi>})"
      then obtain x where xk: "k \<le> x" and xl: "x < rlength \<pi>" and xu: "r\<tau> \<pi> x = Some u"
        by (auto simp: Option.these_def)
      have "r\<tau> \<pi>' x = Some u" using xu tau by simp
      thus "u \<in> Option.these (r\<tau> \<pi>' ` {x. x \<ge> k \<and> x < rlength \<pi>'})"
        using xk xl len by (force simp: Option.these_def)
    qed
  qed
  thus ?thesis unfolding upper_def by simp
qed

text \<open>A newly recorded timestamp necessarily lies INSIDE the bounds the trace already had for
  that time-point.  This is not an extra assumption on the input: it falls out of sortedness,
  because the extended trace is itself a legal trace.  It is what discharges the
  "timestamp within the current range" side conditions that the observation-sequence insertion
  lemmas carry, so it saves strengthening the trace-input contract to demand them.\<close>

lemma new_ts_within_bounds:
  assumes tau: "\<And>j. r\<tau> \<pi>' j = (if j = i then Some t else r\<tau> \<pi> j)"
      and none: "r\<tau> \<pi> i = None"
      and len: "rlength \<pi> \<le> rlength \<pi>'"
  shows "lower \<pi> i \<le> t \<and> enat t \<le> upper \<pi> i"
proof -
  have ti: "r\<tau> \<pi>' i = Some t" using tau by simp
  have l1: "lower \<pi>' i = t" by (rule lower_eq_known[OF ti])
  have l2: "lower \<pi>' i = max (lower \<pi> i) t"
    using lower_add_ts[OF tau none, of i] by simp
  have u1: "upper \<pi>' i = enat t" by (rule upper_eq_known[OF ti])
  have u2: "upper \<pi>' i = min (upper \<pi> i) (enat t)"
    using upper_add_ts[OF tau none len, of i] by simp
  from l1 l2 have "max (lower \<pi> i) t = t" by simp
  hence lo: "lower \<pi> i \<le> t" by (simp add: max_def split: if_splits)
  from u1 u2 have "min (upper \<pi> i) (enat t) = enat t" by simp
  hence hi: "enat t \<le> upper \<pi> i" by (simp add: min_def split: if_splits)
  show ?thesis using lo hi by simp
qed

section \<open>Extending the trace with one token\<close>

text \<open>Three events.  A fact may only arrive at a time-point that is not yet complete; a
  timestamp only where there is none; a completion claim only for time-points that have a
  timestamp and are not already complete.  The last two conjuncts of the Val case and the
  freshness of the Cmp case are what make completion irrevocable.\<close>

datatype 'a pinput =
    pVal Formula.name (ptp_of: tp) "'a list"
  | is_pTS: pTS (ptp_of: tp) ts
  | pCmp (plo: tp) (phi: tp)

fun valid :: "'a pinput \<Rightarrow> (Formula.name \<times> 'a list) rtrace \<Rightarrow> bool" where
  "valid (pVal p i v) \<pi> = (i \<notin> dset \<pi> \<and> (p, v) \<notin> r\<Gamma> \<pi> i)"
| "valid (pTS i t) \<pi> = (i \<notin> dset \<pi> \<and> r\<tau> \<pi> i = None)"
| "valid (pCmp lo hi) \<pi> =
     (lo \<le> hi \<and> {lo ..< hi} \<inter> dset \<pi> = {} \<and>
      (\<forall>i \<in> {lo ..< hi}. r\<tau> \<pi> i \<noteq> None))"

end
