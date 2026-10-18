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


codatatype ('i, 'o) op = Op (step: "'i \<Rightarrow> 'o list \<times> ('i, 'o) op")


definition "steps op is = fold (\<lambda>i (vs, op). let (vs', op') = step op i in (vs @ vs', op')) is ([], op)"


definition "safe_list_update xs i f =
  (if i < length xs then xs[i := f (xs ! i)] else (xs @ replicate (i - length xs) ({}, None)) @ [f ({}, None)])"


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


definition add_to_buf :: "2 \<Rightarrow> tp \<Rightarrow> 'a list \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> 'a list list)) \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> 'a list list))" where
 "add_to_buf k i v buf = buf(k := (case buf k i of None \<Rightarrow> (buf k)(i \<mapsto> [v]) | Some y \<Rightarrow> (buf k)(i \<mapsto> List.insert v y)))"


value "let state = add_to_buf 2 1 [(1::nat)] (\<lambda>_. Map.empty); state' = add_to_buf 2 1 [(2::nat)] state;
           state'' = add_to_buf 2 1 [(1::nat)] state' in case (state'' 2) 1  of None \<Rightarrow> [] | Some x \<Rightarrow> x"


definition get_buf_epoch :: "2 \<Rightarrow> tp \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> 'a list list)) \<Rightarrow> 'a list list" where
 "get_buf_epoch k i buf = (case buf k i of None \<Rightarrow> [] | Some y \<Rightarrow> y)"


value "fv_tra (Pred STR ''p'' [Formula.Var 1, Formula.Var 2, Formula.Var 0])"

value "fv_tra (Pred STR ''p'' [Formula.Var 2, Formula.Var 5, Formula.Var 7])"

value "fv_tra (Join (Pred STR ''p'' [Formula.Var 0, Formula.Var 1, Formula.Var 2]) (Pred STR ''p'' [Formula.Var 2, Formula.Var 5, Formula.Var 7]))"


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


lemma add_to_buf_alt: 
  "add_to_buf k i v bufs k' j = (if k = k' \<and> i = j then Some (List.insert v (case_option [] id (bufs k i))) else bufs k' j)"
  by (auto simp: add_to_buf_def split: option.splits)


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


lemma min_lt_a[simp]: "min (a::int) b < a \<Longrightarrow> b < a" by linarith

lemma min_lt_b[simp]: "min (a::int) b < b \<Longrightarrow> a < b" by linarith


lemma map_upds_map_conv: "[xs [\<mapsto>] map f xs] = (Some o f) |` set xs"
  by (induct xs) (auto simp: fun_eq_iff restrict_map_def map_upd_upds_conv_if)


lemma map_upds_map_same: "length xs = length ys \<Longrightarrow> distinct xs \<Longrightarrow> map (the \<circ> [xs [\<mapsto>] ys]) xs = ys"
  by (induct xs ys rule: list_induct2) (auto simp: map_upd_upds_conv_if fun_upd_comp)


value "sane_union [3::nat, 4] [1, 2, 3, 4, 4, 5, 6]"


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


text \<open>Valuations of the semantics are de Bruijn lists, as in MFODL; the operators keep working
  with partial maps.  These lemmas pass between the two, as in OOOMon.\<close>

lemma eval_trm_Some_nth[simp]: "eval_trm (Some \<circ> (!) v) = Formula.eval_trm v"
proof
  fix t show "eval_trm (Some \<circ> (!) v) t = Formula.eval_trm v t" by (induct t) auto
qed

lemma eval_trm_nth: "\<forall>x\<in>Formula.fv_trm t. v ! x = the (f x) \<Longrightarrow> Formula.eval_trm v t = eval_trm f t"
  by (induct t) auto

definition lval :: "(nat \<rightharpoonup> 'a) \<Rightarrow> nat list \<Rightarrow> 'a list" where
  "lval f xs = map (the \<circ> f) [0..<Suc (Max (insert 0 (set xs)))]"

lemma nth_lval[simp]: "x \<in> set xs \<Longrightarrow> lval f xs ! x = the (f x)"
proof -
  assume "x \<in> set xs"
  then have "x < Suc (Max (insert 0 (set xs)))" by (simp add: less_Suc_eq_le)
  then show ?thesis unfolding lval_def by (simp del: upt_Suc)
qed

lemma map_nth_lval[simp]: "set ys \<subseteq> set xs \<Longrightarrow> map ((!) (lval f xs)) ys = map (the \<circ> f) ys"
  by auto

text \<open>Every tuple over distinct variables is the projection of some valuation list.\<close>

lemma tuple_lval: "distinct xs \<Longrightarrow> length xs = length u \<Longrightarrow> map ((!) (lval [xs [\<mapsto>] u] xs)) xs = u"
  by (simp add: map_upds_map_same)

text \<open>A tuple projected from a valuation list, read back into an environment, recovers the
  list on its variables, and evaluates a term over them like the list.\<close>

lemma recon_nth: "a \<in> set xs \<Longrightarrow> (Map.empty(xs [\<mapsto>] map ((!) v) xs)) a = Some (v ! a)"
  by (auto simp: map_upds_map_conv restrict_map_def)

lemma eval_trm_tuple_nth:
  assumes "Formula.fv_trm t \<subseteq> set attrs"
  shows "eval_trm (Map.empty(attrs [\<mapsto>] map ((!) v) attrs)) t = Formula.eval_trm v t"
proof -
  have "eval_trm (Map.empty(attrs [\<mapsto>] map ((!) v) attrs)) t = eval_trm (Some \<circ> (!) v) t"
    using assms by (intro eval_trm_cong) (auto simp: map_upds_map_conv restrict_map_def)
  then show ?thesis by simp
qed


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


lemma c\<tau>_Some_clength: "c\<tau> \<pi> i \<noteq> None \<Longrightarrow> i < clength \<pi>"
  by transfer (auto split: if_splits)


type_synonym 'a settled = "tra \<Rightarrow> ('a list \<times> nat) set"


definition tp_settled :: "(tra \<Rightarrow> nat set) \<Rightarrow> event_data settled" where
  "tp_settled D \<alpha> = {(v, i). i \<in> D \<alpha>}"


definition tp_coherent ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> (tra \<Rightarrow> nat set) \<Rightarrow> bool" where
  "tp_coherent \<pi> D \<longleftrightarrow>
     (\<forall>r ts i. i \<in> D (Pred r ts) \<longrightarrow> tp_complete \<pi> i) \<and>
     (\<forall>t1 t2 i. i \<in> D (Equality t1 t2) \<longrightarrow> known \<pi> i) \<and>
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
        (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and>
           (\<forall>k \<in> {j <.. i}. k \<in> D \<alpha>))) \<and>
     (\<forall>\<alpha> I \<beta> i. i \<in> D (NegSince \<alpha> I \<beta>) \<longrightarrow> r\<tau> \<pi> i \<noteq> None \<and>
        (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and>
           (\<forall>k \<in> {j <.. i}. k \<in> D \<alpha>))) \<and>
     (\<forall>\<alpha> I \<beta> i. i \<in> D (Until \<alpha> I \<beta>) \<longrightarrow> r\<tau> \<pi> i \<noteq> None \<and>
        (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and>
           (\<forall>k \<in> {i ..< j}. k \<in> D \<alpha>))) \<and>
     (\<forall>\<alpha> I \<beta> i. i \<in> D (NegUntil \<alpha> I \<beta>) \<longrightarrow> r\<tau> \<pi> i \<noteq> None \<and>
        (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and>
           (\<forall>k \<in> {i ..< j}. k \<in> D \<alpha>)))"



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
   event_data list \<Rightarrow> nat \<Rightarrow> tra \<Rightarrow> bool" where
  "ooomon_rt S \<pi> v i (Pred r ts) = ((r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> i)"
| "ooomon_rt S \<pi> v i (ExtendEq \<alpha> x t) = (ooomon_rt S \<pi> v i \<alpha> \<and> v ! x = Formula.eval_trm v t)"
| "ooomon_rt S \<pi> v i (FilterEq \<alpha> neg t1 t2) = (ooomon_rt S \<pi> v i \<alpha> \<and> (if neg then Not else id) (Formula.eval_trm v t1 = Formula.eval_trm v t2))"
| "ooomon_rt S \<pi> v i (Equality t1 t2) = (known \<pi> i \<and> Formula.eval_trm v t1 = Formula.eval_trm v t2)"
| "ooomon_rt S \<pi> v i (Union \<alpha> \<beta>) = (ooomon_rt S \<pi> v i \<alpha> \<or> ooomon_rt S \<pi> v i \<beta>)"
| "ooomon_rt S \<pi> v i (Join \<alpha> \<beta>) = (ooomon_rt S \<pi> v i \<alpha> \<and> ooomon_rt S \<pi> v i \<beta>)"
| "ooomon_rt S \<pi> v i (AntiJoin \<alpha> \<beta>) = (ooomon_rt S \<pi> v i \<alpha> \<and> \<not> ooomon_rt S \<pi> v i \<beta> \<and> (v, i) \<in> S \<beta>)"
| "ooomon_rt S \<pi> v i (Exists \<alpha>) = (\<exists>z. ooomon_rt S \<pi> (z # v) i \<alpha>)"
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


end

