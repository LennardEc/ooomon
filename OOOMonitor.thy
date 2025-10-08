
chapter ‹Out-of-Order Monitor›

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
ML ‹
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
        @{term abs_double} $ (@{term "of_finite_Float :: Float.float ⇒ (11, 52) float"} $
          (@{term Float} $ HOLogic.mk_number @{typ int} i $ HOLogic.mk_number @{typ int} e))
      end);
end›

code_printing
  type_constructor double ⇀ (Eval) "real"
  | constant "uminus :: double ⇒ double" ⇀ (Eval) "Real.~"
  | constant "(+) :: double ⇒ double ⇒ double" ⇀ (Eval) "Real.+ ((_), (_))"
  | constant "(*) :: double ⇒ double ⇒ double" ⇀ (Eval) "Real.* ((_), (_))"
  | constant "(/) :: double ⇒ double ⇒ double" ⇀ (Eval) "Real.'/ ((_), (_))"
  | constant "(-) :: double ⇒ double ⇒ double" ⇀ (Eval) "Real.- ((_), (_))"
  | constant "0 :: double" ⇀ (Eval) "0.0"
  | constant "1 :: double" ⇀ (Eval) "1.0"
  | constant "(≤) :: double ⇒ double ⇒ bool" ⇀ (Eval) "Real.<= ((_), (_))"
  | constant "(<) :: double ⇒ double ⇒ bool" ⇀ (Eval) "Real.< ((_), (_))"
  | constant "sqrt_double :: double ⇒ double" ⇀ (Eval) "Math.sqrt"
  | constant "Code_Double.infinity :: double" ⇀ (Eval) "Real.posInf"
  | constant "nan :: double" ⇀ (Eval) "RealUtil.nan"
  | constant "is_zero :: double ⇒ bool" ⇀ (Eval) "RealUtil.iszero"
  | constant "is_infinite :: double ⇒ bool" ⇀ (Eval) "RealUtil.isinfinite"
  | constant "is_nan :: double ⇒ bool" ⇀ (Eval) "Real.isNan"
  | constant "copysign_double :: double ⇒ double ⇒ double" ⇀ (Eval) "RealUtil.copysign"
  | constant "compare_double :: double ⇒ double ⇒ integer" ⇀ (Eval) "RealUtil.compare"
  | constant "double_of_integer :: integer ⇒ double" ⇀ (Eval) "Real.fromInt"
  | constant "integer_of_double :: double ⇒ integer" ⇀ (Eval) "RealUtil.toInt"
  | constant "Code_Evaluation.term_of :: double ⇒ term" ⇀ (Eval) "RealUtil.toTerm"

section ‹Out-of-Order Traces›

typedef 'a oootrace = "{(complete :: ('a set × nat) list, incomplete :: ('a set × nat option) list).
  (incomplete ≠ [] ⟶ last incomplete ≠ ({}, None)) ∧
  sorted (map snd complete @ map (the o snd) (filter (λx. snd x ≠ None) incomplete))}"
  by (rule exI[of _ "([], [])"]) auto

setup_lifting type_definition_oootrace

(* wm_pred is the length of the complete part of the trace*)
lift_definition wm_pred :: "'a oootrace ⇒ nat" is "λ(complete, _). length complete" .
lift_definition ooolength :: "'a oootrace ⇒ nat" is
  "λ(complete, incomplete). length complete + length incomplete" .
lift_definition ooocomplete :: "'a oootrace ⇒ ('a set × nat) list" is "fst" .
lift_definition oooincomplete :: "'a oootrace ⇒ ('a set × nat option) list" is "snd" .

lift_definition oooΓ :: "'a oootrace ⇒ nat ⇒ 'a set" is 
   "λ(complete, incomplete) i.
    let w = length complete in
    if i < w then fst (complete ! i) else
    let j = i - w in
    if j < length incomplete then fst (incomplete ! j)
    else {}".

lift_definition oooτ :: "'a oootrace ⇒ nat ⇒ nat option" is
   "λ(complete, incomplete) i.
    let w = length complete in
    if i < w then Some (snd (complete ! i)) else
    let j = i - w in
    if j < length incomplete then snd (incomplete ! j)
    else None" .

definition embed :: "nat ⇒ 'a trace ⇒ 'a trace ⇒ bool" where
"embed wm s1 s2 = (∀i. τ s1 i = τ s2 i ∧ (if i < wm then Γ s1 i = Γ s2 i else Γ s1 i ⊆ Γ s2 i))"

definition oooembed :: "'a oootrace ⇒ 'a trace ⇒ bool" where
"oooembed π σ = (∀i. (case oooτ π i of None ⇒ True | Some t ⇒ t = τ σ i) ∧ (if i < wm_pred π then oooΓ π i = Γ σ i else oooΓ π i ⊆ Γ σ i))"

definition ooolower :: "'a oootrace ⇒ nat ⇒ nat" where
"ooolower trace tp = Max (insert 0 (Option.these (oooτ trace ` {x. x ≤ tp})))"

definition oooupper :: "'a oootrace ⇒ nat ⇒ enat" where
"oooupper trace tp = Min (insert ∞ (enat ` (Option.these (oooτ trace ` {x. x ≥ tp ∧ x < ooolength trace }))))"

definition oooTsInterval :: "'a oootrace ⇒ nat ⇒ (nat × enat)" where
 "oooTsInterval trace tp = (ooolower trace tp, oooupper trace tp)"

datatype (discs_sels) tra = Pred Formula.name "Formula.trm list"
  | ExtendEq tra nat Formula.trm
  | FilterEq tra bool Formula.trm Formula.trm
  | Union tra tra
  | Join tra tra
  | AntiJoin tra tra
  | Exists tra
  | Since tra ℐ tra
  | Until tra ℐ tra
(*  | Rel bool constant relation ⇒ True and False*)

fun mfotl_of_tra where
  "mfotl_of_tra (Pred r ts) = Formula.Pred r ts"
| "mfotl_of_tra (ExtendEq α x t) = Formula.And (mfotl_of_tra α) (Formula.Eq (Formula.Var x) t)"
| "mfotl_of_tra (FilterEq α neg t1 t2) = Formula.And (mfotl_of_tra α) ((if neg then Formula.Neg else id) (Formula.Eq t1 t2))"
| "mfotl_of_tra (Union α β) = Formula.Or (mfotl_of_tra α) (mfotl_of_tra β)"
| "mfotl_of_tra (Join α β) = Formula.And (mfotl_of_tra α) (mfotl_of_tra β)"
| "mfotl_of_tra (AntiJoin α β) = Formula.And (mfotl_of_tra α) (Formula.Neg (mfotl_of_tra β))"
| "mfotl_of_tra (Exists α) = Formula.Exists (mfotl_of_tra α)"
| "mfotl_of_tra (Since α I β) = Formula.Since (mfotl_of_tra α) I (mfotl_of_tra β)"
| "mfotl_of_tra (Until α I β) = Formula.Until (mfotl_of_tra α) I (mfotl_of_tra β)"

definition "sane_remdups = rev o remdups o rev"
definition "sane_union l r = rev (List.union r (rev l))"

primrec fvi_trm :: "nat ⇒ Formula.trm ⇒ nat list" where
  "fvi_trm b (Formula.Var x) = (if b ≤ x then [x - b] else [])"
| "fvi_trm b (Formula.Const _) = []"
| "fvi_trm b (Formula.Plus x y) = sane_union (fvi_trm b x) (fvi_trm b y)"
| "fvi_trm b (Formula.Minus x y) = sane_union (fvi_trm b x) (fvi_trm b y)"
| "fvi_trm b (Formula.UMinus x) = fvi_trm b x"
| "fvi_trm b (Formula.Mult x y) = sane_union (fvi_trm b x) (fvi_trm b y)"
| "fvi_trm b (Formula.Div x y) = sane_union (fvi_trm b x) (fvi_trm b y)"
| "fvi_trm b (Formula.Mod x y) = sane_union (fvi_trm b x) (fvi_trm b y)"
| "fvi_trm b (Formula.F2i x) = fvi_trm b x"
| "fvi_trm b (Formula.I2f x) = fvi_trm b x"


fun fvi_tra :: "nat ⇒ tra ⇒ nat list" where
  "fvi_tra i (Pred r ts) = sane_remdups (List.maps (fvi_trm i) ts)"
| "fvi_tra i (ExtendEq α x t) = sane_union (fvi_tra i α) (sane_union (fvi_trm i (Formula.Var x)) (fvi_trm i t))"
| "fvi_tra i (FilterEq α neg t1 t2) = sane_union (sane_union (fvi_tra i α) (fvi_trm i t1)) (fvi_trm i t2)"
| "fvi_tra i (Union α β) = sane_union (fvi_tra i α) (fvi_tra i β)"
| "fvi_tra i (Join α β) = sane_union (fvi_tra i α) (fvi_tra i β)"
| "fvi_tra i (AntiJoin α β) = sane_union (fvi_tra i α) (fvi_tra i β)"
| "fvi_tra i (Exists α) = fvi_tra (i + 1) α"
| "fvi_tra i (Since α I β) = sane_union (fvi_tra i α) (fvi_tra i β)"
| "fvi_tra i (Until α I β) = sane_union (fvi_tra i α) (fvi_tra i β)"

definition "fv_tra α = fvi_tra 0 α"
abbreviation "FV_tra α ≡ set (fv_tra α)"

fun wf_tra where
  "wf_tra (Pred r ts) = (∀t ∈ set ts. Formula.is_Const t ∨ Formula.is_Var t)"
| "wf_tra (ExtendEq α x t) = (wf_tra α ∧ Formula.fv_trm t ⊆ FV_tra α)"
| "wf_tra (FilterEq α neg t1 t2) = (wf_tra α ∧ Formula.fv_trm t1 ⊆ FV_tra α ∧ Formula.fv_trm t2 ⊆ FV_tra α)"
| "wf_tra (Union α β) = (wf_tra α ∧ wf_tra β ∧ FV_tra α = FV_tra β)"
| "wf_tra (Join α β) = (wf_tra α ∧ wf_tra β)"
| "wf_tra (AntiJoin α β) = (wf_tra α ∧ wf_tra β ∧ FV_tra β ⊆ FV_tra α)"
| "wf_tra (Exists α) = wf_tra α"
| "wf_tra (Since α I β) = (wf_tra α ∧ wf_tra β ∧ FV_tra α ⊆ FV_tra β)"
| "wf_tra (Until α I β) = (wf_tra α ∧ wf_tra β ∧ FV_tra α ⊆ FV_tra β)"
(*| "wf_tra (Rel b) = True"*)

lemma set_fvi_trm[simp]: "set (fvi_trm i t) = Formula.fvi_trm i t"
  by (induct t) (auto simp: sane_union_def)

lemma set_fvi_tra[simp]: "set (fvi_tra i α) = Formula.fvi i (mfotl_of_tra α)"
  by (induct α arbitrary: i) (auto simp: sane_remdups_def sane_union_def List.maps_def)

lemma set_fv_tra[simp]: "set (fv_tra α) = Formula.fv (mfotl_of_tra α)"
  unfolding fv_tra_def by simp

lemma wf_tra_safe_formula: "wf_tra α ⟹ safe_formula (mfotl_of_tra α)"
  by (induct α) (auto simp: safe_assignment_def split: trm.splits)

definition "ooosat σ v i α = Formula.sat σ Map.empty v i (mfotl_of_tra α)"

primrec wm where
  "wm π (Pred _ _) = wm_pred π"
| "wm π (ExtendEq α _ _) = wm π α"
| "wm π (FilterEq α _ _ _) = wm π α"
| "wm π (Union α β) = min (wm π α) (wm π β)"
| "wm π (Join α β) = min (wm π α) (wm π β)"
| "wm π (AntiJoin α β) = min (wm π α) (wm π β)"
| "wm π (Exists α) = wm π α"
| "wm π (Since α I β) = min (wm π α) (wm π β)"
| "wm π (Until α I β) = (if wm_pred π = 0 then 0 else
    Inf ({i. ∃τ1. oooτ π i = Some τ1 ∧ 
  (∀k τ2. k < wm_pred π ∧ k ≤ min (wm π α) (wm π β) ∧
   oooτ π k = Some τ2 ⟶ τ1 + right I ≥ τ2)}))"

lemma nonzero_wm_pred_oooτ: "i < wm_pred π ⟹ oooτ π i ≠ None"
  by transfer auto

definition "reindex P xs i = find_index (λ(x, j). i = j) (filter (P o fst) (zip xs [0 ..< length xs]))"

lemma find_index_map[simp]: "find_index P (map f xs) = find_index (P o f) xs"
  by (induct xs) auto

lemma reindex_Cons: "i ≤ length xs ⟹ P ((x # xs) ! i) ⟹
  reindex P (x # xs) i = (if i = 0 then 0 else if P x then Suc (reindex P xs (i - 1)) else reindex P xs (i - 1))"
  by (auto simp: reindex_def upt_conv_Cons gr0_conv_Suc zip_map2 filter_map o_def split_beta
    simp del: upt_Suc simp flip: map_Suc_upt intro!: arg_cong2[where f=find_index])

lemma filter_reindex: "i < length xs ⟹ P (xs ! i) ⟹ filter P xs ! reindex P xs i = xs ! i"
  by (induct xs arbitrary: i) (auto simp: reindex_Cons)

lemma reindex_le_length: "i < length xs ⟹ P (xs ! i) ⟹ reindex P xs i < length (filter P xs)"
  by (induct xs arbitrary: i) (auto simp: reindex_Cons)

lemma reindex_mono: "j < length xs ⟹ P (xs ! i) ⟹ P (xs ! j) ⟹ i ≤ j ⟹ reindex P xs i ≤ reindex P xs j"
  by (induct xs arbitrary: i j) (auto simp: reindex_Cons)

lemma oooτ_Some_mono: "oooτ π i = Some τ1 ⟹ oooτ π j = Some τ2 ⟹ i ≤ j ⟹ τ1 ≤ τ2"
  apply transfer
  apply (auto simp: Let_def sorted_append split: if_splits)
  using sorted_nth_mono apply fastforce
  using sorted_nth_mono apply fastforce
  apply (metis (no_types, opaque_lifting) nth_mem option.sel snd_conv surj_pair)
  apply (auto simp: sorted_iff_nth_mono[of "map (the o snd) _"])
  subgoal for complete incomplete i τ1 j τ2
    apply (drule spec2[of _ "reindex (λx. snd x ≠ None) incomplete (i - length complete)"
                            "reindex (λx. snd x ≠ None) incomplete (j - length complete)"])
    apply (auto simp: reindex_mono filter_reindex reindex_le_length)
    done
  done

lemma wm_wm_pred: "wm π α ≤ wm_pred π"
  apply (induct α)
         apply (auto simp: Inf_le_iff)
  apply (rule cInf_lower2[of "wm_pred π - 1"])
  apply (insert nonzero_wm_pred_oooτ[of "wm_pred π - 1" π])
    apply (auto simp: gr0_conv_Suc less_Suc_eq)
  apply (rotate_tac 4)
  apply (drule oooτ_Some_mono, assumption)
    apply (auto simp: less_Suc_eq)
  apply (simp add: add_increasing2)
  done

primrec eval_trm :: "_ ⇒ Formula.trm ⇒ event_data" where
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

primrec ooomon :: "(Formula.name × event_data list) oootrace ⇒ (nat ⇀ event_data) ⇒ nat ⇒ tra ⇒ bool" where
  "ooomon π v i (Pred r ts) = ((r, map (eval_trm v) ts) ∈ oooΓ π i)"
| "ooomon π v i (ExtendEq α x t) = (ooomon π v i α ∧ the (v x) = eval_trm v t)"
| "ooomon π v i (FilterEq α neg t1 t2) = (ooomon π v i α ∧ (if neg then Not else id) (eval_trm v t1 = eval_trm v t2))"
| "ooomon π v i (Union α β) = (ooomon π v i α ∨ ooomon π v i β)"
| "ooomon π v i (Join α β) = (ooomon π v i α ∧ ooomon π v i β)"
| "ooomon π v i (AntiJoin α β) = (ooomon π v i α ∧ ¬ ooomon π v i β ∧ wm π β > i)"
| "ooomon π v i (Exists α) = (∃z. ooomon π (case_nat (Some z) v) i α)"
| "ooomon π v i (Since α I β) = (∃j≤i. 
(∀τ τ'. ooolower π i ≤ τ ⟶ enat τ ≤ oooupper π i ⟶ ooolower π j ≤ τ' ⟶ enat τ' ≤ oooupper π j ⟶ mem(τ - τ') I) ∧
 ooomon π v j β ∧ (∀k ∈ {j <.. i}. ooomon π v k α))"
| "ooomon π v i (Until α I β) = (∃j≥i. 
(∀τ τ'. ooolower π i ≤ τ ⟶ enat τ ≤ oooupper π i ⟶ ooolower π j ≤ τ' ⟶ enat τ' ≤ oooupper π j ⟶ mem(τ' - τ) I) ∧
 ooomon π v j β ∧ (∀k ∈ {i ..< j}. ooomon π v k α))"

inductive pos_formula where
  "pos_formula (Pred r ts)"
| "pos_formula α ⟹ pos_formula (ExtendEq α x t)"
| "pos_formula α ⟹ pos_formula (FilterEq α neg t1 t2)"
| "pos_formula α ⟹ pos_formula β ⟹ pos_formula (Union α β)"
| "pos_formula α ⟹ pos_formula β ⟹ pos_formula (Join α β)"
| "pos_formula α ⟹ pos_formula (Exists α)"
| "pos_formula α ⟹ pos_formula β ⟹ pos_formula (Since α I β)"
| "pos_formula α ⟹ pos_formula β ⟹ pos_formula (Until α I β)"

lemma oooΓ_ooolength: "i ≥ ooolength π ⟹ oooΓ π i = {}"
  by (transfer) (auto simp: Let_def split: if_splits)
lemma oooτ_ooolength: "i ≥ ooolength π ⟹ oooτ π i = None"
  by (transfer) (auto simp: Let_def split: if_splits)
lemma last_nontrivial:
  "ooolength π = Suc n ⟹ oooΓ π n = {} ⟹ oooτ π n = None ⟹ False"
  apply (transfer)
  apply (auto simp: Let_def last_conv_nth split: if_splits)
  apply (metis Suc_diff_diff add_diff_cancel_left' diff_zero
      surjective_pairing)
  apply simp
  done

lemma ooolength_cong: "∀i. oooΓ π i = oooΓ π' i ⟹ ∀i. oooτ π i = oooτ π' i ⟹ ooolength π = ooolength π'"
  apply (rule linorder_cases[rotated], assumption)
   apply (rule FalseE)
   apply (drule spec[of _ "ooolength π - 1"])+
  apply (cases "ooolength π")
     apply (auto simp: oooΓ_ooolength oooτ_ooolength dest:last_nontrivial) [2]
   apply (rule FalseE)
   apply (drule spec[of _ "ooolength π' - 1"])+
  apply (cases "ooolength π'")
     apply (auto simp: oooΓ_ooolength oooτ_ooolength dest:last_nontrivial) [2]
  done
lemma oooupper_cong: "∀i. oooΓ π i = oooΓ π' i ⟹ ∀i. oooτ π i = oooτ π' i ⟹ oooupper π i = oooupper π' i"
  unfolding oooupper_def
  by (auto simp: ooolength_cong[of π π'])
lemma ooolower_cong: "∀i. oooΓ π i = oooΓ π' i ⟹ ∀i. oooτ π i = oooτ π' i ⟹ ooolower π i = ooolower π' i"
  unfolding ooolower_def
  by (auto simp: ooolength_cong[of π π'])

lemma ooomon_pos_formula_cong: 
  "pos_formula α ⟹ ∀i. oooΓ π i = oooΓ π' i ⟹ ∀i. oooτ π i = oooτ π' i ⟹
  ooomon π v i α = ooomon π' v i α"
  by (induct α arbitrary: v i pred: pos_formula)
    (simp_all add: oooupper_cong[of π π'] ooolower_cong[of π π'])

lift_definition ooono_progress :: "'a oootrace ⇒ 'a oootrace" is
  "λ(complete, incomplete). ([], map (apsnd Some) complete @ incomplete)"
  by (auto simp: last_map apsnd_def map_prod_def split_beta comp_def last_append)

lemma ooomon_pos_formula_ooono_progress:
  "pos_formula α ⟹ ooomon (ooono_progress π) v i α = ooomon π v i α"
  apply (erule ooomon_pos_formula_cong)
  subgoal by transfer (auto simp: Let_def nth_append split: if_splits)
  subgoal by transfer (auto simp: Let_def nth_append split: if_splits)
  done


definition "oooverdicts π α = {(map (the o v) (fv_tra α), i) | v i. ooomon π v i α ∧ FV_tra α ⊆ dom v}"

lemma oooΓ_oooembed: "x ∈ oooΓ π i ⟹ oooembed π σ ⟹ x ∈ Γ σ i"
  unfolding oooembed_def oooΓ_def
  by (auto split: if_splits)

lemma wm_pred_oooembed_oooΓ: "i < wm_pred π ⟹ x ∈ Γ σ i ⟹ oooembed π σ ⟹ x ∈ oooΓ π i"
  unfolding oooembed_def oooΓ_def
  by (auto split: if_splits)

lemma oooτ_oooembed: "oooτ π i = Some t ⟹ oooembed π σ ⟹ τ σ i = t"
  unfolding oooembed_def
  by (auto split: if_splits option.splits)

lemma enat_flip: "y ≤ x ⟹ enat (x - y) ≤ e ⟷ enat x ≤ enat y + e"
  by (metis enat.simps(3) enat_add_left_cancel_le le_add_diff_inverse plus_enat_simps(1))

lemma oooupper_ge_τ:  "oooembed π σ ⟹ oooupper π i ≥ τ σ i"
  unfolding oooupper_def oooembed_def Option.these_def
  by (fastforce split: option.splits intro!: Min.boundedI)

lemma ooolower_le_τ: "oooembed π σ ⟹ ooolower π i ≤ τ σ i"
  unfolding ooolower_def oooembed_def Option.these_def
  by (fastforce split: option.splits intro!: Max.boundedI)

lemma oooτ_Some_le_ooolength: "oooτ π i = Some y ⟹ i < ooolength π" 
  by(transfer)(auto simp: Let_def split: if_splits)

lemma oooτ_Some_eq_oooupper: "oooτ π i = Some y ⟹ oooupper π i = enat y" 
   unfolding oooupper_def Option.these_def
   by(auto 0 4 simp add: image_image image_iff intro!: oooτ_Some_le_ooolength
       Min_eq_iff[THEN iffD2] finite_surj[where A="{0 ..< ooolength π}" and f="oooτ π"]
     dest: oooτ_Some_mono sym)

lemma oooτ_Some_eq_ooolower : "oooτ π i = Some y ⟹ ooolower π i = y" 
  unfolding ooolower_def Option.these_def
  by (auto simp add: Max_eq_iff image_iff dest: oooτ_Some_mono[OF sym])

lemma eval_trm_alt: 
  "∀x ∈ fv_trm t. v x = Some (w ! x) ⟹ eval_trm v t = Formula.eval_trm w t"
  by (induct t) auto

lemma le_wm_ooomon_ooosat:
  "oooembed π σ ⟹ i < wm π α ⟹ ∀x ∈ Formula.fv (mfotl_of_tra α). v x = Some (w ! x) ⟹ ooomon π v i α = ooosat σ w i α"
proof (induct α arbitrary: i v w)
  case (Pred p ts)
  then show ?case
    by (auto simp: ooosat_def eval_trm_alt[of _ v w] elim!: oooΓ_oooembed[rotated]
      wm_pred_oooembed_oooΓ[rotated 2]
      map_cong[THEN arg_cong[where f = "λx. (p, x) ∈ _"], THEN iffD1, rotated -1])
next
  case (ExtendEq α x t)
  then show ?case
    by (auto simp: ooosat_def eval_trm_alt[of _ v w])
next
  case (FilterEq α b t1 t2)
  then show ?case 
    by (auto simp: ooosat_def eval_trm_alt[of _ v w])
next
  case (Exists α)
  from Exists(2-) show ?case
    unfolding ooosat_def ooomon.simps Formula.sat.simps mfotl_of_tra.simps
    by (intro ex_cong1 Exists(1)[unfolded ooosat_def])
      (auto simp: Ball_def fvi_Suc split: nat.splits)
next
  case (Since α I β)
  show ?case
    unfolding ooosat_def ooomon.simps wm.simps sat.simps mfotl_of_tra.simps
  proof (intro ex_cong, goal_cases eq)
    case (eq j)
    with Since(4)
    have "i < wm_pred π" "j < wm_pred π" "i < wm π α" "i < wm π β" "j < wm π α" "j < wm π β"
      unfolding wm.simps
      by (auto elim!: order.strict_trans2 order.strict_trans1 intro: wm_wm_pred)
    with Since(1-3,5) show ?case
      apply(auto simp: ooosat_def ooolower_le_τ  oooupper_ge_τ oooτ_Some_eq_ooolower oooτ_Some_eq_oooupper oooτ_oooembed ball_Un dest!: nonzero_wm_pred_oooτ)
      subgoal by blast
      subgoal
        by (smt (verit, del_insts) greaterThanAtMost_iff le_neq_implies_less nat_le_linear order.asym order.trans)
      subgoal by blast
      subgoal
        by (smt (verit, del_insts) greaterThanAtMost_iff le_neq_implies_less nat_le_linear order.asym order.trans)
      done
  qed
next
  case (Until α I β)
  show ?case
    unfolding ooosat_def ooomon.simps wm.simps sat.simps mfotl_of_tra.simps
  proof (intro ex_cong, goal_cases eq)
    case (eq j)
    with Until(4)
    have "i < wm_pred π"
      by (auto elim!: order.strict_trans2 intro: wm_wm_pred simp del: wm.simps)
    then obtain τ1 where τ1: "oooτ π i = Some τ1"
      using nonzero_wm_pred_oooτ by auto
    moreover
    { fix k
      assume "τ σ k ≤ τ σ i + right I"
      with Until(4) have "k < wm π α ∧ k < wm π β"
        apply (simp add: less_eq_Suc_le[of i] split: if_splits)
        apply (subst (asm) le_cInf_iff)
          apply simp
          apply (rule exI[of _ "wm_pred π - 1"])
        using nonzero_wm_pred_oooτ[of "wm_pred π - 1" "π"]
          apply simp
          apply (erule exE)
          apply (rule exI)
          apply (rule conjI)
           apply assumption
          apply (rule allI impI)+
          apply (cases "wm_pred π")
           apply (simp_all add: less_Suc_eq_le)
         apply (metis (mono_tags, lifting) add_increasing2 enat_ord_simps(1) oooτ_Some_mono zero_le)
        apply (drule spec[of _ "i"])
        apply (auto simp: τ1)
         apply (metis (no_types) Until(3) τ_mono calculation enat_ord_simps(1) leI oooτ_oooembed order.trans)+
        done
    } note * = this
    show ?case
    proof (cases "oooτ π j")
      case None
      with *[of j] Until(1-3) τ1 eq show ?thesis
        unfolding ooosat_def
        apply (auto simp add: oooτ_Some_eq_oooupper oooτ_Some_eq_ooolower oooτ_oooembed enat_flip oooτ_Some_mono ooolower_le_τ oooupper_ge_τ)
        apply (smt (verit, ccfv_SIG) τ_mono enat_flip linorder_not_less nonzero_wm_pred_oooτ oooτ_oooembed ooolower_le_τ oooupper_ge_τ order.strict_trans1 wm_wm_pred)
        apply (metis τ_mono enat_flip eq nonzero_wm_pred_oooτ oooτ_oooembed ooolower_le_τ oooupper_ge_τ order_less_le_trans wm_wm_pred)
        apply (metis τ_mono enat_flip nonzero_wm_pred_oooτ oooτ_oooembed order_less_le_trans wm_wm_pred)
        apply (metis τ_mono enat_flip nonzero_wm_pred_oooτ oooτ_oooembed order_less_le_trans wm_wm_pred)
        apply (metis τ_mono enat_flip nonzero_wm_pred_oooτ oooτ_oooembed order_less_le_trans wm_wm_pred)
        apply (metis τ_mono enat_flip eq nonzero_wm_pred_oooτ oooτ_oooembed order_less_le_trans wm_wm_pred)
       done
    next
      case (Some τ2)
      with * Until(1-3, 5) τ1 eq show ?thesis
        apply(auto simp: ooosat_def ooolower_le_τ  oooupper_ge_τ oooτ_Some_eq_ooolower oooτ_Some_eq_oooupper oooτ_oooembed ball_Un enat_flip oooτ_Some_mono dest!: nonzero_wm_pred_oooτ)
        using oooτ_oooembed apply blast
        apply (smt (verit, best) atLeastLessThan_iff less_or_eq_imp_le oooτ_oooembed order_less_le_trans)
        using oooτ_oooembed apply blast
        apply (smt (verit, ccfv_SIG) atLeastLessThan_iff dual_order.strict_trans oooτ_oooembed)
       done
    qed
  qed
qed (auto 6 0 simp: ooosat_def oooΓ_oooembed oooτ_oooembed ball_Un
  wm_pred_oooembed_oooΓ nonzero_wm_pred_oooτ split: if_splits cong: if_cong)

lemma ooomon_sound: "ooomon π v i α ⟹ oooembed π σ ⟹ ∀x ∈ Formula.fv (mfotl_of_tra α). v x = Some (w ! x) ⟹ ooosat σ w i α"
proof (induct α arbitrary: v w i)
  case (Pred p ts)
  then show ?case
    by (auto simp: ooosat_def eval_trm_alt[of _ v w] elim!: oooΓ_oooembed[rotated]
      wm_pred_oooembed_oooΓ[rotated 2]
      map_cong[THEN arg_cong[where f = "λx. (p, x) ∈ _"], THEN iffD1, rotated -1])
next
  case (ExtendEq α x t)
  then show ?case
    by (auto simp: ooosat_def eval_trm_alt[of _ v w])
next
  case (FilterEq α b t1 t2)
  then show ?case
    by (auto simp: ooosat_def eval_trm_alt[of _ v w])
next
  case (AntiJoin α β)
  from AntiJoin(1,2)[of v i w] AntiJoin(3-) le_wm_ooomon_ooosat[of π σ i β v w] show ?case
    by (auto simp: ball_Un ooosat_def)
next
  case (Exists α)
  from Exists(2-) show ?case
    unfolding ooosat_def ooomon.simps Formula.sat.simps mfotl_of_tra.simps
    by (elim ex_forward Exists(1)[unfolded ooosat_def])
      (auto simp: Ball_def fvi_Suc split: nat.splits)
next
  case (Since α I β)
  from Since(1,2)[of v _ w] Since(3-) show ?case
    by (auto simp: ooosat_def oooΓ_oooembed oooτ_oooembed le_wm_ooomon_ooosat ooolower_le_τ oooupper_ge_τ ball_Un)
next
  case (Until α I β)
  from Until(1,2)[of v _ w] Until(3-) show ?case
    by (auto simp: ooosat_def oooΓ_oooembed oooτ_oooembed le_wm_ooomon_ooosat ooolower_le_τ oooupper_ge_τ ball_Un)
qed (auto simp: ooosat_def)

codatatype ('i, 'o) op = Op (step: "'i ⇒ 'o list × ('i, 'o) op")

definition "steps op is = fold (λi (vs, op). let (vs', op') = step op i in (vs @ vs', op')) is ([], op)"

datatype ('k, 'a) input = Val 'k (tp_of: tp) "'a list" | Adv 'k (tp_of: tp) | is_TS: TS (tp_of: tp) ts
datatype 'a pinput = Val Formula.name (tp_of: tp) "'a list" | Adv (tp_of: tp) | is_TS: TS (tp_of: tp) ts
datatype 'a "output" = Val (tp_of: tp) "'a list" | Adv (tp_of: tp)

fun valid_pinput where
  "valid_pinput (pinput.Val p i v) π = (i ≥ wm_pred π ∧ (p, v) ∉ oooΓ π i)"
| "valid_pinput (pinput.Adv i) π = (i > wm_pred π ∧ i < ooolength π ∧ (∀k ∈ {wm_pred π ..< i}. oooτ π k ≠ None))"
| "valid_pinput (pinput.TS i t) π = (i ≥ wm_pred π ∧ (case oooτ π i of None ⇒ ooolower π i ≤ t ∧ t ≤ oooupper π i | Some u ⇒ t = u))"

definition "safe_list_update xs i f =
  (if i < length xs then xs[i := f (xs ! i)] else (xs @ replicate (i - length xs) ({}, None)) @ [f ({}, None)])"

(*
lift_definition oooadd :: "Formula.name ⇒ tp ⇒ 'a list ⇒ (Formula.name × 'a list) oootrace ⇒ (Formula.name × 'a list) oootrace" is
  "λp i v (complete, incomplete). (complete, safe_list_update incomplete (i - length complete) (map_prod (insert (p, v)) id))"
  apply (auto simp: safe_list_update_def sorted_append map_prod_def split_beta map_filter_alt split: if_splits)
  sledgehammer
   apply (metis (no_types, lifting) ext list_update_id comp_def map_update snd_conv)
  apply (smt (verit, best) Int_Collect List.list_update_id insert_iff
      option.sel set_update_memI set_update_subset_insert snd_conv
      subsetD)
  done
*)

lemma map_filter_list_update: "i < length xs ⟹ g x = g (xs ! i) ⟹ P x = P (xs ! i) ⟹ map g (filter P (list_update xs i x)) = map g (filter P xs)"
  by (induct xs arbitrary: i) (auto simp: nth_Cons' split: if_splits nat.splits)

lift_definition extend_pinput :: "'a pinput ⇒ (Formula.name × 'a list) oootrace ⇒ (Formula.name × 'a list) oootrace option" is
  "λinput (complete, incomplete). if valid_pinput input (Abs_oootrace (complete, incomplete)) then Some (let j = pinput.tp_of input - length complete in case input of
    pinput.Val p i v ⇒ (complete, safe_list_update incomplete j (map_prod (insert (p, v)) id))
  | pinput.Adv i ⇒ (complete @ map (map_prod id the) (take j incomplete), drop j incomplete)
  | pinput.TS i t ⇒ (complete, safe_list_update incomplete j (map_prod id (case_option (Some t) Some)))) else None"
  subgoal for input π
    apply (cases input; cases π; hypsubst_thin)
      apply (simp_all add: Let_def)
    subgoal for p i v
      apply (auto simp: Let_def safe_list_update_def map_filter_list_update)
      apply (metis (no_types, lifting) fst_conv insert_not_empty last_list_update map_prod_simp prod.collapse)
      done
    subgoal for i complete incomplete
      apply (auto simp: Let_def eq_onp_def wm_pred.abs_eq oooτ.abs_eq ooolength.abs_eq)
        apply (subst (asm) append_take_drop_id[symmetric, of incomplete "i - length complete"])
        apply (unfold filter_append)
        apply (subgoal_tac "filter (λx. ∃y. snd x = Some y) (take (i - length complete) incomplete) = take (i - length complete) incomplete")
         apply simp
        apply (auto simp: filter_id_conv in_set_conv_nth split: if_splits)
        subgoal for _ _ j
          apply (drule bspec[where x = "j + length complete"])
           apply auto
        done
      done
    subgoal for i t complete incomplete
      unfolding ooolower_def oooupper_def
      apply (auto simp: Let_def safe_list_update_def map_filter_list_update eq_onp_def wm_pred.abs_eq oooτ.abs_eq ooolength.abs_eq split: option.splits)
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
          thm prems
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
          thm prems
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

primcorec comp_op :: "('k :: enum ⇒ 'a poperator) ⇒ ('k, 'a) operator ⇒ 'a poperator" where
  "comp_op ops op = Op (λinput. let (vsi, opi) = steps op (ii input);
     (vs, ops', op') = fold (λk (vs, ops, op).
     let (vsk, opk) = step (ops k) input;
         (vs', op') = steps op (map (oi k) vsk)
     in (vs @ vs', ops(k := opk), op')) Enum.enum (vsi, ops, opi)
     in (vs, comp_op ops' op'))"

abbreviation match where
  "match ts v ≡ (case Monitor.match ts v of None ⇒ [] | Some f ⇒ [map (the o f) (fv_tra (Pred STR '''' ts))])"

primcorec pred_op where
  "pred_op p ts = Op (λinput. case input of
     pinput.Val q i v ⇒ (if p = q then map (output.Val i) (match ts v) else [], pred_op p ts)
   | pinput.Adv i ⇒ ([output.Adv i], pred_op p ts)
   | pinput.TS i t ⇒ ([], pred_op p ts))"

definition binary_frontier :: "(2 × tp) option ⇒ 2 ⇒ tp ⇒ tp option × (2 × tp) option" where
  "binary_frontier f k i = (case f of
       None ⇒ (None, (Some (k, i)))
     | Some (l, j) ⇒ if k = l then (None, (Some (k, max i j)))
        else if i < j then (Some i, (Some (l, j)))
        else if j < i then (Some j, (Some (k, i)))
        else (Some i, None))"

definition clean_up_buffer :: "(tp ⇀ 'a) ⇒ tp ⇒ (tp ⇀ 'a)" where 
 "clean_up_buffer buf frontier = fold (λk buf. buf(k := None)) [0 ..< frontier] buf"

definition clean_up_buffer2 :: "(2 ⇒ (tp ⇀ 'a list list)) ⇒ (2 ⇒ nat) ⇒ (2 ⇒ (tp ⇀ 'a list list))" where
 "clean_up_buffer2 buf frontier k = clean_up_buffer (buf k) (frontier k)"

lemma clean_up_buffer_Some_alt[simp]: "clean_up_buffer buf i j = Some a ⟷ (buf j = Some a ∧ j ≥ i)"
  unfolding clean_up_buffer_def
  by (induct i) auto

lemma clean_up_buffer_None_alt[simp]: "clean_up_buffer buf i j = None ⟷ (buf j = None ∨ j < i)"
  unfolding clean_up_buffer_def
  by (induct i) auto

lemma clean_up_buffer2_Some_alt[simp]: "clean_up_buffer2 buf i k j = Some a ⟷ (buf k j = Some a ∧ j ≥ i k)"
  unfolding clean_up_buffer2_def
  by auto

lemma clean_up_buffer2_None_alt[simp]: "clean_up_buffer2 buf i k j = None ⟷ (buf k j = None ∨ j < i k)"
  unfolding clean_up_buffer2_def
  by auto

primcorec union_op :: "(2 × tp) option ⇒ (tp ⇀ 'a list list) ⇒ 'a binary_operator" where
  "union_op f X = Op (λi. case i of
     input.Val _ i v ⇒ (if v ∈ (case X i of Some X ⇒ set X | None ⇒ {})
       then [] else [output.Val i v], union_op f (X(i ↦ (case X i of Some X ⇒ List.insert v X | None ⇒ [v]))))
   | input.Adv k i ⇒ let (adv, f') = binary_frontier f k i in
       (case adv of Some i ⇒ [output.Adv i] | _ ⇒ [], union_op f' (clean_up_buffer X i))
   | input.TS i t ⇒ ([], union_op f X))"

primrec these :: "'a option list ⇒ 'a list" where
"these [] = []" |
"these (x # xs) = (case x of None ⇒ these xs | Some y ⇒ y # these xs)"

definition join_tuple :: "nat list ⇒ 'a list ⇒ nat list ⇒ 'a list ⇒ 'a list option" where
  "join_tuple a1 v1 a2 v2 =
     (let kvs = map_of (filter (λ(x, v). x ∈ set a2) (zip a1 v1));
          rhs = fold (λ(x, c) s. case_option None (λv.
            case kvs x of None ⇒ Some (c # v) | Some d ⇒ if c = d then Some v else None) s)
            (zip a2 v2) (Some [])
     in map_option (λv. v1 @ rev v) rhs)"

(* join with buffer lhs and rhs *)
definition join_with_buffer_lhs :: "nat list ⇒ 'a list list ⇒ nat list ⇒ 'a list ⇒ 'a list list" where 
  "join_with_buffer_lhs a1 vs a2 v2 = these (map (λv1. join_tuple a1 v1 a2 v2) vs)"

definition join_with_buffer_rhs :: "nat list ⇒ 'a list ⇒ nat list ⇒ 'a list list ⇒ 'a list list" where 
  "join_with_buffer_rhs a1 v1 a2 vs = these (map (λv2. join_tuple a1 v1 a2 v2) vs)"

definition add_to_buf :: "2 ⇒ tp ⇒ 'a list ⇒ (2 ⇒ (tp ⇀ 'a list list)) ⇒ (2 ⇒ (tp ⇀ 'a list list))" where
 "add_to_buf k i v buf = buf(k := (case buf k i of None ⇒ (buf k)(i ↦ [v]) | Some y ⇒ (buf k)(i ↦ List.insert v y)))"

value "let state = add_to_buf 2 1 [(1::nat)] (λ_. Map.empty); state' = add_to_buf 2 1 [(2::nat)] state;
           state'' = add_to_buf 2 1 [(1::nat)] state' in case (state'' 2) 1  of None ⇒ [] | Some x ⇒ x"

definition get_buf_epoch :: "2 ⇒ tp ⇒ (2 ⇒ (tp ⇀ 'a list list)) ⇒ 'a list list" where
 "get_buf_epoch k i buf = (case buf k i of None ⇒ [] | Some y ⇒ y)"

definition deduplication :: "tp ⇒ 'a list list ⇒ (tp ⇀ 'a list set) ⇒ 'a list list × (tp ⇀ 'a list set)" where
 "deduplication i vs dedup = 
  (let res = (case dedup i of None ⇒ vs | Some y ⇒ filter (λx. x ∉ y) vs)
   in (res, dedup(i ↦ (case dedup i of None ⇒ set res | Some y ⇒ set res ∪ y))))"                                          

primcorec join_op :: "(2 × tp) option ⇒ (2 ⇒ nat list) ⇒ (2 ⇒ (tp ⇀ 'a list list)) ⇒ 'a binary_operator" where
  "join_op f attrs bufs = Op (λi. case i of 
    input.Val k i v ⇒ (
     let k' = (if k = 1 then 2 else 1);
         buf' = add_to_buf k i v bufs;
         join_res = if k=1
           then join_with_buffer_rhs (attrs k) v (attrs k') (get_buf_epoch k' i buf')
           else join_with_buffer_lhs (attrs k') (get_buf_epoch k' i buf') (attrs k) v
     in
      ((map (λval. output.Val i val) join_res), join_op f attrs buf'))
   | input.Adv k i ⇒ let (adv, f') = binary_frontier f k i in
       (case adv of Some i ⇒ [output.Adv i] | _ ⇒ [], join_op f' attrs (clean_up_buffer2 bufs (λk'. if k = k' then i else 0)))
   | input.TS i t ⇒ ([], join_op f attrs bufs))"

fun proj_tuple where
  "proj_tuple [] ys ds = []"
| "proj_tuple (x # xs) ys ds = ds ! find_index (λy. x = y) ys # proj_tuple xs ys ds"

primcorec antijoin_op :: "(2 ⇒ tp) ⇒ ('a list ⇒ 'a list) ⇒ (2 ⇒ (tp ⇀ 'a list list)) ⇒ 'a binary_operator" where
  "antijoin_op f proj bufs = Op (λi. case i of 
    input.Val k i v ⇒ (if k = 1 ∧ i ≤ f 2
      then if proj v ∈ set (get_buf_epoch 2 i bufs)
        then ([], antijoin_op f proj bufs)
        else ([output.Val i v], antijoin_op f proj bufs)
      else ([], antijoin_op f proj
        (if k = 1 then if proj v ∈ set (get_buf_epoch 2 i bufs) then bufs else add_to_buf k i v bufs
        else (add_to_buf k i v bufs)(1 := (bufs 1)(i ↦ [v' ← get_buf_epoch 1 i bufs. proj v' ≠ v])))))
   | input.Adv k i ⇒ let f' = f(k := i); m = min (f' 1) (f' 2);
       out = if f 2 < f' 2 then concat (map (λi. map (output.Val i) (get_buf_epoch 1 i bufs)) [f 2 ..< Suc (f' 2)]) else [];
       adv = if min (f 1) (f 2) < m then [output.Adv m] else []
       in (out @ adv,
         antijoin_op f' proj (clean_up_buffer2 bufs (λk. if k = 1 then f' 2 else m)))
   | input.TS i t ⇒ ([], antijoin_op f proj bufs))"

value "fv_tra (Pred STR ''p'' [Formula.Var 1, Formula.Var 2, Formula.Var 0])"
value "fv_tra (Pred STR ''p'' [Formula.Var 2, Formula.Var 5, Formula.Var 7])"
value "fv_tra (Join (Pred STR ''p'' [Formula.Var 0, Formula.Var 1, Formula.Var 2]) (Pred STR ''p'' [Formula.Var 2, Formula.Var 5, Formula.Var 7]))"




(*  Since and Until logic *)
datatype Sat = Sat (lowest_tp: nat) (highest_tp: nat) (lowest_seq: nat) (highest_seq: nat) (lowest_out: nat) (highest_out: nat) (init: bool)
datatype Sats = Sats (active: "Sat list") (parked: "Sat list") 

type_synonym 'a α_β_mapping = "('a list ⇀ (('a list ⇀ Sats) × nat list))"
type_synonym update_sat_fn = "(tp ⇒ nat ⇒ obs_seq ⇒ Interval.ℐ ⇒ (tp × tp) option)"  

definition back_index_add_α :: "'a list ⇒ ('a list × 'a list list) list ⇒ ('a list × 'a list list) list" where
  "back_index_add_α α back_index = (case find (λ(val, _). val = α) back_index of None ⇒ [(α, [])]@back_index | Some x ⇒ back_index)"

definition back_index_add_β :: "'a list ⇒ 'a list ⇒ ('a list × 'a list list) list ⇒ ('a list × 'a list list) list" where
  "back_index_add_β α β back_index = (case find (λ(val, _). val=α) back_index of 
      None ⇒ [(α, [β])]@back_index | Some x ⇒ map (λ(val, vals). if val=α then (val, List.insert β vals) else (val, vals)) back_index)"

definition back_index_all_α :: "('a list × 'a list list) list ⇒ 'a list list" where
  "back_index_all_α back_index = map (λ(val, _). val) back_index"

definition back_index_all_β :: "'a list ⇒ ('a list × 'a list list) list ⇒ 'a list list" where
  "back_index_all_β α back_index = (case find (λ(val, _). val = α) back_index of None ⇒ [] | Some (_, vals) ⇒ vals)"

type_synonym get_pseq = "tp ⇒ nat list ⇒ tp list"
definition get_since_seq :: "tp ⇒ nat list ⇒ tp list" where
 "get_since_seq tp sats = (if sats=[] then [tp] else 
  (let all_elems = map nat [(int (tp+1)) .. (int (last (sort sats)))] in
   fst (fold (λtp' (res, guard). if guard ∧ tp' ∈ set sats then (res @ [tp'], True) else (res, False)) all_elems ([tp], True))
))"

fun get_until_seq_inner :: "tp ⇒ nat list ⇒ tp list" where
  "get_until_seq_inner 0 sats = (if 0 ∈ set sats then [0] else [])"
| "get_until_seq_inner tp sats = (if tp ∈ set sats then get_until_seq_inner (tp-1) sats @ [tp] else [])"

definition get_until_seq :: "tp ⇒ nat list ⇒ tp list" where
  "get_until_seq tp pseq = get_until_seq_inner tp (List.insert tp pseq)"

type_synonym compute_sat  = "tp ⇒ Interval.ℐ ⇒ obs_seq ⇒ nat list ⇒ Sat"
definition compute_sat_until ::  "tp ⇒ Interval.ℐ ⇒ obs_seq ⇒ nat list ⇒ Sat" where
 "compute_sat_until tp I obs seq = (
  let 
    seqs = sort (get_until_seq tp (List.insert tp seq));
    (low_seq, up_seq) = (last (rev seqs), last seqs);
    default = Sat tp tp low_seq up_seq tp tp False;
    a = left I
  in
   (case right I of
      enat b ⇒ (case actual_look_up_ts_implementation tp obs of
         Literal _ y ⇒ (case ts_to_tp (y-b) (y-a) obs of
             Literal _ b ⇒ (if a ≥ low_seq
                            then Sat tp tp low_seq up_seq b b True 
                            else default)
           | Interval _ a _ b ⇒ (if a ≥ low_seq ∧ b ≥ low_seq 
                                 then Sat tp tp low_seq up_seq a b True 
                                 else if a < low_seq ∧ b ≥ low_seq
                                      then Sat tp tp low_seq up_seq low_seq b True 
                                      else default)
           | InfInterval _ b ⇒ default)
       | Interval x _ y _ ⇒ (if y-b ≥ x-a  then default 
           else (case ts_to_tp (y-b) (x-a) obs of
            Literal _ b ⇒ (if a ≥ low_seq
                            then Sat tp tp low_seq up_seq b b True 
                            else default)
           | Interval _ a _ b ⇒ (if a ≥ low_seq ∧ b ≥ low_seq 
                                 then Sat tp tp low_seq up_seq a b True 
                                 else if a < low_seq ∧ b ≥ low_seq
                                      then Sat tp tp low_seq up_seq low_seq b True 
                                      else default)
           | InfInterval _ b ⇒ default))
       | InfInterval _ _ ⇒ default)
     | ∞ ⇒ (if a=0 then Sat tp tp low_seq up_seq low_seq tp True else
       case actual_look_up_ts_implementation tp obs of
         Literal _ y ⇒ (case ts_to_tp (y-a) (y-a) obs of
             Literal a _ ⇒ (if a ≥ low_seq
                            then Sat tp tp low_seq up_seq low_seq a True
                            else default)
           | Interval _ _ a _ ⇒ (if a ≥ low_seq
                                  then Sat tp tp low_seq up_seq low_seq a True
                                  else default)
           | InfInterval _ _ ⇒ default)
       | Interval _ x _ _ ⇒ (case ts_to_tp (x-a) (x-a) obs of
             Literal a _ ⇒ (if a ≥ low_seq then Sat tp tp low_seq up_seq low_seq a True else default)
           | Interval  _ _ a _ ⇒  (if a ≥ low_seq then Sat tp tp low_seq up_seq low_seq a True else default)
           | InfInterval _ _ ⇒ default)
       | InfInterval _ y ⇒ default)))"

definition compute_sat_since :: "tp ⇒ Interval.ℐ ⇒ obs_seq ⇒ nat list ⇒ Sat" where
 "compute_sat_since tp I obs seq = (
  let 
    seqs = List.insert tp (get_since_seq tp seq);
    (low_seq, up_seq) = (last (rev seqs), last seqs);
    a = left I
  in
    (case right I of
        enat b ⇒ (case actual_look_up_ts_implementation tp obs of
          Literal _ y ⇒ (case ts_to_tp (y+a) (y+b) obs of 
                            Literal x _ ⇒ (if x ≤ up_seq 
                                           then Sat tp tp low_seq up_seq x x True 
                                           else Sat tp tp low_seq up_seq tp tp (a=0))
                          | Interval a _ x _ ⇒ (if a ≤ up_seq ∧ x ≤ up_seq 
                                                then Sat tp tp low_seq up_seq a x True
                                                else if a ≤ up_seq ∧ x > up_seq 
                                                     then Sat tp tp low_seq up_seq a up_seq True 
                                                     else Sat tp tp low_seq up_seq tp tp False )
                          | InfInterval _ _ ⇒ Sat tp tp low_seq up_seq tp tp (a=0)
                         )
          | Interval _ x _ y ⇒ (case ts_to_tp (x+a) (y+b) obs of 
                            Literal z _ ⇒ (if z ≤ up_seq 
                                           then Sat tp tp low_seq up_seq z z True 
                                           else Sat tp tp low_seq up_seq tp tp False)
                          | Interval a _ b _ ⇒ (if a ≤ up_seq ∧ b ≤ up_seq 
                                                then Sat tp tp low_seq up_seq a b True
                                                else if a ≤ up_seq ∧ b > up_seq 
                                                     then Sat tp tp low_seq up_seq a up_seq True 
                                                     else Sat tp tp low_seq up_seq tp tp False )
                          | InfInterval _ _ ⇒ Sat tp tp low_seq up_seq tp tp False
                         )
          | InfInterval _ _ ⇒ Sat tp tp low_seq up_seq tp tp (a=0))
      | ∞ ⇒ (if a = 0 then Sat tp tp low_seq up_seq tp up_seq True else 
        (case actual_look_up_ts_implementation tp obs of
          Literal _ x ⇒ (case ts_to_tp (x+a) (x+a) obs of 
                                Literal b _ ⇒ (if b ≤ up_seq 
                                                then Sat tp tp low_seq up_seq b up_seq True 
                                                else Sat tp tp low_seq up_seq tp tp False)
                              | Interval b _ _ _ ⇒ (if b ≤ up_seq 
                                                    then Sat tp tp low_seq up_seq b up_seq True 
                                                    else Sat tp tp low_seq up_seq tp tp False)
                              | InfInterval _ _ ⇒ Sat tp tp low_seq up_seq tp tp False )
          | Interval _ _ _ y ⇒ (case ts_to_tp (y+a) (y+a)obs  of 
                                Literal b _ ⇒ (if b ≤ up_seq 
                                                then Sat tp tp low_seq up_seq b up_seq True 
                                                else Sat tp tp low_seq up_seq tp tp False)
                              | Interval b _ _ _ ⇒ (if b ≤ up_seq 
                                                    then Sat tp tp low_seq up_seq b up_seq True 
                                                    else Sat tp tp low_seq up_seq tp tp False)
                              | InfInterval _ _ ⇒ Sat tp tp low_seq up_seq tp tp False )
          | InfInterval _ y ⇒ Sat tp tp low_seq up_seq tp tp False))))"


definition is_connected :: "Sat ⇒ Sat ⇒ bool" where
 "is_connected new old = ((lowest_out new) ≤ (highest_out old) ∨ (highest_out old)+(nat 1) = lowest_out new ∨ highest_out new ≥ lowest_out old ∨ (highest_out new)+(nat 1) = lowest_out old)"

definition merge_sat :: "Sat ⇒ Sat ⇒ Sat" where
 "merge_sat a b = Sat (min (lowest_tp a) (lowest_tp b)) (max (highest_tp a) (highest_tp b)) 
   (min (lowest_seq a) (lowest_seq b)) (max (highest_seq a) (highest_seq b))
   (min (lowest_out a) (lowest_out b)) (max (highest_out a) (highest_out b))
   True"

definition insert_into_parked :: "Sats ⇒ Sat ⇒ (Sats × nat list)" where
 "insert_into_parked sats sat = (let parked' = sort_key highest_tp (parked sats @ [sat]) in (Sats (active sats) (parked'), []))"

definition merge_sat_into_active :: "Sat ⇒ bool list ⇒ Sat list ⇒ Sat list" where 
 "merge_sat_into_active sat connects sats = (
  let 
    prefix = takeWhile (λ(b, sats). b=True) (zip connects sats);
    both'  = dropWhile (λ(b, sats). b=True) prefix;
    middle = takeWhile (λ(b, sats). b=False) both';
    suffix = map (λ(b, sat). sat) (dropWhile (λ(b, sats). b=False) middle);
    prefix' = map (λ(b, sat). sat) prefix;
    middle' = map (λ(b, sat). sat) middle;
    new_middle = (
      if length middle' > 1 
      then merge_sat sat (merge_sat (last (rev middle')) (last middle'))
      else merge_sat sat (last (rev middle')))
  in
    prefix' @ [new_middle] @ suffix)"

definition insert_into_active :: "Sats ⇒ Sat ⇒ (Sats × nat list)" where
 "insert_into_active sats sat = (
   let connecting = map (λsa. is_connected sat sa) (active sats);
       no_overlap = Option.is_none (find (λf. f=False) connecting);
       active' = (if ¬no_overlap 
        then merge_sat_into_active sat connecting (active sats) 
        else sort_key highest_tp (active sats @ [sat]))
   in (Sats active' (parked sats), map nat [(lowest_out sat)..(highest_out sat)]))"

definition insert_beta_in_sats :: "Sats ⇒ Sat ⇒ (Sats × nat list)" where
 "insert_beta_in_sats sats sat = (if init sat then insert_into_active sats sat else insert_into_parked sats sat)"

definition insert_beta :: "'a list ⇒ 'a list ⇒ tp ⇒ Interval.ℐ ⇒ obs_seq ⇒ compute_sat 
⇒ get_pseq ⇒ 'a α_β_mapping ⇒ 'a α_β_mapping  × nat list" where
  "insert_beta α_key β_key tp I obs_seq compute_sat get_seq mapping = (
   case  mapping α_key of Some (inner_map, pseq) ⇒ let
     sats = (case inner_map β_key of Some sats ⇒ sats | None ⇒ Sats [] []);
     (sats', output) = insert_beta_in_sats sats (compute_sat tp I obs_seq pseq);
     new_mapping = mapping(α_key ↦ (inner_map(β_key ↦ sats'), pseq))
   in
     (new_mapping, output)
  | None ⇒ let
     (sats', output) = insert_beta_in_sats (Sats [] []) (compute_sat tp I obs_seq []);
     new_mapping = mapping(α_key ↦ ((Map.empty)(β_key ↦ sats'), []))
   in (new_mapping, output)
)"

type_synonym update_time_sats = "Sat ⇒ obs_seq ⇒ Interval.ℐ ⇒ update_sat_fn ⇒ Sat option"
fun split_on_opt :: "Sat list ⇒ Sat list ⇒ Sat list  ⇒ update_time_sats ⇒ update_sat_fn ⇒ obs_seq ⇒ Interval.ℐ ⇒ (Sat list × Sat list)" where 
  "split_on_opt [] x y f fn obs_seq I = (x,y)"
| "split_on_opt (x#xs) old new f fn obs_seq I = (if Option.is_none (f x obs_seq I fn) 
    then split_on_opt xs (x#old) new f fn obs_seq I 
    else split_on_opt xs old ((the (f x obs_seq I fn)) # new) f fn obs_seq I)"

fun apply_updates :: "Sats ⇒ Sat list ⇒ nat list ⇒ (Sats × nat list)" where
  "apply_updates sats [] res = (sats, res)"
| "apply_updates sats (x#xs) res = (let (sats', res') = if init x then  insert_into_active sats x else insert_into_parked sats x in apply_updates sats' xs (res @ res'))"

definition update_time_sats_since :: "Sat ⇒ obs_seq ⇒ Interval.ℐ ⇒ update_sat_fn ⇒ Sat option"  where 
 "update_time_sats_since sat obs I fn = (
   let 
    new = (if lowest_tp sat = highest_tp sat 
    then fn (highest_tp sat) (highest_seq sat) obs I
    else (let low_opt = fn (lowest_tp sat) (highest_seq sat) obs I; up_opt = fn (highest_tp sat) (highest_seq sat) obs I 
          in case (low_opt, up_opt) of
                (Some (low, _), Some(_, up)) ⇒ Some (low, up) | (None, Some (low, up)) ⇒ Some (low, up)
              | (Some (low, up), None) ⇒ Some (low, up) | (None, None) ⇒ None))
   in
    ( case new of 
        Some (new_low, new_up) ⇒ 
          (let
            (b, new_low) = (if new_low < lowest_out sat 
                     then (if new_low ≥ lowest_seq sat 
                           then (True, new_low) 
                           else (if lowest_seq sat < lowest_out sat 
                                 then (True, lowest_seq sat) 
                                 else (False, new_low))) 
                     else (False, new_low));
            (b', new_up) = (if new_up > highest_out sat 
                            then (if new_up ≤ highest_seq sat 
                                  then (True, new_up)
                                  else (if highest_out sat < highest_seq sat 
                                        then (True, highest_seq sat)
                                        else (False, new_up))) 
                            else (False, new_up))
           in
            if b ∨ b' 
            then Some (Sat (lowest_tp sat) (highest_tp sat) (lowest_seq sat) (highest_seq sat) new_low new_up (init sat ∨ b ∨ b'))
            else Some (Sat (lowest_tp sat) (highest_tp sat) (lowest_seq sat) (highest_seq sat) (lowest_out sat) (highest_out sat) (init sat))
          ) | None ⇒ None ))"


definition update_time_sats_until :: "Sat ⇒ obs_seq ⇒ Interval.ℐ  ⇒ update_sat_fn ⇒ Sat option"  where 
 "update_time_sats_until sat obs I fn = (
   let 
    new = (if lowest_tp sat = highest_tp sat 
    then fn (lowest_tp sat) (lowest_seq sat) obs I
    else (let low_opt = fn (lowest_tp sat) (lowest_seq sat) obs I; up_opt = fn (highest_tp sat) (lowest_seq sat) obs I 
          in case (low_opt, up_opt) of
                (Some (low, _), Some(_, up)) ⇒ Some (low, up) | (None, Some (low, up)) ⇒ Some (low, up)
              | (Some (low, up), None) ⇒ Some (low, up) | (None, None) ⇒ None))
   in
    ( case new of 
        Some (new_low, new_up) ⇒ 
          (let
            (b, new_low) = (if new_low < lowest_out sat 
                     then (if new_low ≥ lowest_seq sat 
                           then (True, new_low) 
                           else (if lowest_seq sat < lowest_out sat 
                                 then (True, lowest_seq sat) 
                                 else (False, new_low))) 
                     else (False, new_low));
            (b', new_up) = (if new_up > highest_out sat 
                            then (if new_up ≤ highest_seq sat 
                                  then (True, new_up)
                                  else (if highest_out sat < highest_seq sat 
                                        then (True, highest_seq sat)
                                        else (False, new_up))) 
                            else (False, new_up))
           in
            if b ∨ b' 
            then Some (Sat (lowest_tp sat) (highest_tp sat) (lowest_seq sat) (highest_seq sat) new_low new_up (init sat ∨ b ∨ b'))
            else Some (Sat (lowest_tp sat) (highest_tp sat) (lowest_seq sat) (highest_seq sat) (lowest_out sat) (highest_out sat) (init sat))
          ) | None ⇒ None ))"


(* since and until update lowest/highest seq*)
definition update_seqs_since :: "Sat ⇒ nat list ⇒ Sat" where
 "update_seqs_since sat pseq = (
    let 
      tmp_sats = get_since_seq (lowest_tp sat) pseq; 
      tps = (if tmp_sats = [] then None else Some ((last (rev tmp_sats)), last tmp_sats)) 
    in
     case tps of None ⇒ sat
     | Some (low, up) ⇒ (if (lowest_seq sat)+1 = low ∨ (lowest_seq sat) ≥ low then Sat (lowest_tp sat) (highest_tp sat) (min (lowest_seq sat) low) (max (highest_seq sat) up ) (lowest_out sat) (highest_out sat) (init sat) else sat)
)"

definition update_seqs_until :: "Sat ⇒ nat list ⇒ Sat" where
 "update_seqs_until sat pseq = (
  let
    tmp_sats = get_until_seq (lowest_seq sat) pseq; 
    tps = (if tmp_sats = [] then None else Some ((last (rev tmp_sats)), last tmp_sats)) 
  in
    case tps of None ⇒ sat
     | Some (low, up) ⇒ (if low = (lowest_seq sat)+1 ∨ low ≤ (lowest_seq sat)
                          then Sat (lowest_tp sat) (highest_tp sat) (min (lowest_seq sat) low) (max (highest_seq sat) up) (lowest_out sat) (highest_out sat) (init sat) 
                          else sat))"

(* use update_time_sats *)
definition update_alpha_sats :: "Sats ⇒ nat list ⇒ obs_seq ⇒ Interval.ℐ ⇒ 
 (Sat ⇒ nat list ⇒ Sat) ⇒
 update_time_sats ⇒
 update_sat_fn 
 ⇒ (Sats × nat list)" where
 "update_alpha_sats sats pseq obs_seq I pseq_fn update_time_sats fn  = (
    let 
      parked' = map (λsat. pseq_fn sat pseq) (parked sats);
      active' = map (λsat. pseq_fn sat pseq) (active sats);
      (parked'', new_parked) = split_on_opt parked' [] [] update_time_sats fn obs_seq I;
      (active'', new_active) = split_on_opt active' [] [] update_time_sats fn obs_seq I
   in                           
      apply_updates (Sats parked'' active'') (new_active @ new_parked) []
  )"

definition insert_alpha :: "'a list ⇒ tp ⇒ obs_seq ⇒ Interval.ℐ ⇒
 ('a list × 'a list list) list ⇒
 (Sat ⇒ nat list ⇒ Sat) ⇒ 
 update_sat_fn ⇒ update_time_sats ⇒ 'a α_β_mapping 
 ⇒ 'a α_β_mapping  × ('a list × nat list) list" where
  "insert_alpha α_key tp obs_seq I back_index pseq_upd single_tp_update update_time mapping = (
    case mapping α_key of Some (inner_map, pseq) ⇒ let
      pseq' = List.insert tp pseq;
      all_β = back_index_all_β α_key back_index;
      β_sats_output = map (λβ. let sats = case inner_map β of None ⇒ (Sats [] []) | Some x ⇒ x ; 
                                   (sats, output) = update_alpha_sats sats pseq' obs_seq I pseq_upd update_time single_tp_update  
                                in (β, sats, output)) all_β;
      output = map (λ(β, _, outs). (β, outs)) β_sats_output;
      satss = map (λ(β, sats, _). (β, sats)) β_sats_output
    in
     (mapping(α_key ↦ (map_of satss, pseq')), output)
   | None ⇒ (mapping(α_key ↦ (Map.empty , [tp])), [])
)"


(* Insert Time Since/Until  *)
fun split_on_opt_time :: "Sat list ⇒ Sat list ⇒ Sat list  ⇒ update_sat_fn ⇒ update_time_sats ⇒ obs_seq ⇒ Interval.ℐ ⇒ (Sat list × Sat list)" where 
  "split_on_opt_time [] x y f fn obs_seq I = (x,y)"
| "split_on_opt_time (x#xs) old new f fn obs_seq I = (if Option.is_none (fn x obs_seq I f) 
    then split_on_opt_time xs (x#old) new f fn obs_seq I 
    else split_on_opt_time xs old ((the (fn x obs_seq I f)) # new) f fn obs_seq I)"

(* Also pass highest seq and for a some on ∞ pass highest_seq as up*)
definition since_single_tp_update :: "tp ⇒ nat ⇒ obs_seq ⇒ Interval.ℐ ⇒ (tp × tp) option" where
 "since_single_tp_update tp high_seq obs_seq I = (
   let beta_ts = (case actual_look_up_ts_implementation tp obs_seq of Literal _ y ⇒ Some (y, y) | Interval _ x _ y ⇒ Some (x, y) | InfInterval _ _ ⇒ None);
       tps = (case beta_ts of Some (low, up) ⇒ (let a = left I in case right I of  enat b ⇒ ts_to_tp (a + low) (up + b) obs_seq | ∞ ⇒ ts_to_tp (a + low) (a + low) obs_seq) | None ⇒ InfInterval 0 0)
   in (
    (if right I = ∞ then case tps of Literal x _ ⇒ Some (x, high_seq) | Interval x _ _ _ ⇒ Some (x,high_seq) | InfInterval _ _ ⇒ None
    else case tps of Literal x _ ⇒ Some (x,x) | Interval x _ y _ ⇒ Some (x,y) | InfInterval _ _ ⇒ None))
)"

definition until_single_tp_update :: "tp ⇒ nat ⇒ obs_seq ⇒ Interval.ℐ ⇒ (tp × tp) option" where
 "until_single_tp_update tp low_seq obs_seq I = (
   let 
      tps_opt = (                           
       let a = left I; beta_tss = actual_look_up_ts_implementation tp obs_seq in (case right I of
          enat b ⇒ (case beta_tss of 
               Literal _ x ⇒ (if x < a then None else Some (ts_to_tp (x-b) (x-a) obs_seq))
             | Interval _ x _ y ⇒ (if x-b ≥ x-a then None else Some (ts_to_tp (x-b) (x-a) obs_seq))
             | InfInterval _ _ ⇒ None)
          | ∞ ⇒ (case beta_tss of
               Literal _ x ⇒ (if x < a then None else Some (ts_to_tp (x-a) (x-a) obs_seq))
             | Interval _ x _ _ ⇒ (if x < a then None else Some (ts_to_tp (x-a) (x-a) obs_seq))
             | InfInterval _ _ ⇒ None)))
   in (if right I = ∞ then case tps_opt of None ⇒ None | Some tps ⇒ (case tps of Literal x _ ⇒ Some (0::nat, x) | Interval _ _ y _ ⇒ Some (0::nat, y) | InfInterval _ _ ⇒ None) 
       else case tps_opt of None ⇒ None | Some tps ⇒ (case tps of Literal x _ ⇒ Some (x,x) | Interval x _ y _ ⇒ Some (x,y) | InfInterval _ _ ⇒ None)))"

definition update_sats_time :: "Sats ⇒ obs_seq ⇒ Interval.ℐ  ⇒ update_sat_fn ⇒ update_time_sats ⇒ (Sats × nat list)" where 
 "update_sats_time sats obs_seq I f fn = (
  let 
    (old_park, new_park) = split_on_opt_time (parked sats) [] [] f fn obs_seq I;
    (old_act, new_act)   = split_on_opt_time (active sats) [] [] f fn obs_seq I
  in
    apply_updates (Sats old_park old_act) (new_park @ new_act) []
)"

(* call update_sats_time for each beta *)
definition insert_time :: "tp ⇒ obs_seq ⇒ Interval.ℐ ⇒ ('a list × 'a list list) list ⇒ update_sat_fn ⇒ update_time_sats ⇒
  'a α_β_mapping ⇒ 'a α_β_mapping  × ('a list × nat list) list" where 
  "insert_time tp obs_seq I back_index fn_single_update fn mapping = (
   let
    αs = back_index_all_α back_index;
    res = map (λα. case mapping α of None ⇒ undefined | Some (inner, pseq) ⇒ (let 
          βs = back_index_all_β α back_index; 
          new_inner = map (λβ. (case inner β of None ⇒ (Sats [] [], []) | Some x ⇒ update_sats_time x obs_seq I fn_single_update fn)) βs;
          new_sats = map fst new_inner;          
          outputs = zip βs (map snd new_inner);
          mapping' = map_of (zip βs new_sats)
         in  ((mapping', pseq), outputs))) αs;
    new_mappings = map fst res;
    aggr_output  = concat (map snd res)
   in
    ((map_of (zip αs new_mappings)), aggr_output))"


definition into_output :: "('a list × tp list) list ⇒ ('a list × tp) list" where
 "into_output xs = concat (map (λx. map (λtp. (fst x, tp)) (snd x)) xs)"

(*todo eager clean-up*)
definition clean_up_temporal :: "tp ⇒ ('a list × 'a list list) list ⇒ 'a α_β_mapping ⇒ 'a α_β_mapping " where
 "clean_up_temporal f_tp back_index mapping = mapping"

definition temporal_deduplication :: "('a list × tp) list ⇒ (tp ⇀ 'a list set) ⇒ ('a list × tp) list × (tp ⇀ 'a list set) " where
 "temporal_deduplication inputs dedup = fold (λ(tup, tp) (res, dedup) .
      let 
       (verdict, dedup') = case dedup tp of None ⇒ (True, dedup(tp ↦ {tup}))
       | Some s ⇒ (if tup ∈ s then False else True, dedup(tp ↦ Set.insert tup s))
      in (if verdict then res @ [(tup, tp)] else res, dedup')) inputs ([], dedup)"

primcorec since_op :: "(2 ⇒ tp) ⇒ ('a list ⇒ 'a list) ⇒ Interval.ℐ ⇒ obs list ⇒ (2 ⇒ nat list) ⇒ ('a list × 'a list list) list ⇒ 'a α_β_mapping ⇒ (tp ⇀ 'a list set) ⇒ 'a binary_operator" where
  "since_op f proj I obs attrs back_index sats_seqs dedup = Op (λi. case i of 
     input.Val k i v ⇒ (if k=1 
      then (let back_index = back_index_add_α v back_index;
                (sats_seq', output) = insert_alpha v i obs I back_index update_seqs_since since_single_tp_update update_time_sats_since sats_seqs;
                (output, dedup) = temporal_deduplication (into_output output) dedup 
             in (map (λ(v, i). output.Val i v) output, since_op f proj I obs attrs back_index sats_seq' dedup)) 
      else (let α_key = proj v;
                back_index = back_index_add_β α_key v back_index;
                (sats_seq', output) = insert_beta α_key v i I obs compute_sat_since get_since_seq sats_seqs;
                (output, dedup) = temporal_deduplication (map (λi. (v, i)) output) dedup 
             in (map (λ(v, i). output.Val i v) output, since_op f proj I obs attrs back_index sats_seq' dedup)))
   | input.TS i t ⇒ (let obs' = insert_into_obsseq i t obs;
                         (sats_seq', output) = insert_time i obs' I back_index since_single_tp_update update_time_sats_since  sats_seqs;
                         (output, dedup) = temporal_deduplication (into_output output) dedup 
                      in (map (λ(v, i). output.Val i v) output, since_op f proj I obs' attrs back_index sats_seq' dedup))
   | input.Adv k i ⇒ let f' = f(k := i); m = min (f' 1) (f' 2);
       adv = if min (f 1) (f 2) < m then [output.Adv m] else []
      in (adv, since_op f' proj I obs attrs back_index (clean_up_temporal m back_index sats_seqs) dedup))"


primcorec until_op :: "(2 ⇒ tp) ⇒ ('a list ⇒ 'a list) ⇒ Interval.ℐ ⇒ obs list ⇒ (2 ⇒ nat list) ⇒ ('a list × 'a list list) list ⇒ 'a α_β_mapping ⇒ (tp ⇀ 'a list set) ⇒ 'a binary_operator" where
  "until_op f proj I obs attrs back_index sats_seqs dedup = Op (λi. case i of 
     input.Val k i v ⇒ (if k=1 
      then (let back_index = back_index_add_α v back_index;
                (sats_seqs, output) = insert_alpha v i obs I back_index update_seqs_until until_single_tp_update update_time_sats_until sats_seqs;
                (outputs, dedup) = temporal_deduplication (into_output output) dedup 
             in (map (λ(v, i). output.Val i v) outputs, until_op f proj I obs attrs back_index sats_seqs dedup)) 
      else (let α_key = proj v;
                back_index = back_index_add_β α_key v back_index;
                (sats_seqs, output) = insert_beta α_key v i I obs compute_sat_until get_until_seq sats_seqs;
                (output', dedup) = temporal_deduplication (map (λi. (v, i)) output) dedup 
             in (map (λi. output.Val i v) output, until_op f proj I obs attrs back_index sats_seqs dedup)))
   |  input.TS i t ⇒ (let obs' = insert_into_obsseq i t obs;
                         (sats_seqs, output) = insert_time i obs' I back_index until_single_tp_update update_time_sats_until sats_seqs;
                         (outputs, dedup) = temporal_deduplication (into_output output) dedup 
                      in (map (λ(v, i). output.Val i v) outputs, until_op f proj I obs' attrs back_index sats_seqs dedup))
   | input.Adv k i  ⇒ ([], until_op f proj I obs attrs back_index sats_seqs dedup)
)"

fun build :: "tra ⇒ event_data poperator" where
  "build (Pred p ts) = pred_op p ts"
| "build (Union α β) = comp_op (λk. if k = 1 then build α else build β) (union_op None Map.empty)"
| "build (Join α β) = comp_op (λk. if k = 1 then build α else build β) (join_op None (λk. if k = 1 then fv_tra α else fv_tra β) (λ_. Map.empty))"
| "build (AntiJoin α β) = comp_op (λk. if k = 1 then build α else build β) (antijoin_op (λ_. 0) (proj_tuple (fv_tra β) (fv_tra α)) (λ_. Map.empty))"
| "build (Since α I β) = comp_op (λk. if k = 1 then build α else build β) (since_op (λ_. 0) (proj_tuple (fv_tra α) (fv_tra β)) I 
              [InfInterval 0 0] (λk. if k = 1 then fv_tra α else fv_tra β) [] Map.empty Map.empty)"
| "build (Until α I β) = comp_op (λk. if k = 1 then build α else build β) (until_op (λ_. 0) (proj_tuple (fv_tra α) (fv_tra β)) I 
              [InfInterval 0 0] (λk. if k = 1 then fv_tra α else fv_tra β) [] Map.empty Map.empty)"
| "build _ = undefined"

definition "wf_joini wm_α wm_β ooovα ooovβ α β f attrs bufs ⟷
  (f = None ⟶ wm_α = wm_β) ∧
  (∀x. f = Some (1, x) ⟶ wm_α > wm_β ∧ x = wm_α) ∧
  (∀x. f = Some (2, x) ⟶ wm_α < wm_β ∧ x = wm_β) ∧
  attrs 1 = fv_tra α ∧
  attrs 2 = fv_tra β ∧
  {(v, tp). v ∈ case_option {} set (bufs 1 tp)} = {(v, tp) ∈ ooovα. tp ≥ wm_α} ∧
  {(v, tp). v ∈ case_option {} set (bufs 2 tp)} = {(v, tp) ∈ ooovβ. tp ≥ wm_β}"


definition "wf_join π α β f attrs bufs ⟷
  (f = None ⟶ wm π α = wm π β) ∧
  (∀x. f = Some (1, x) ⟶ wm π α > wm π β ∧ x = wm π α) ∧
  (∀x. f = Some (2, x) ⟶ wm π α < wm π β ∧ x = wm π β) ∧
  attrs 1 = fv_tra α ∧
  attrs 2 = fv_tra β ∧
  {(v, tp). v ∈ case_option {} set (bufs 1 tp)} = {(v, tp) ∈ oooverdicts π α. tp ≥ wm π α} ∧
  {(v, tp). v ∈ case_option {} set (bufs 2 tp)} = {(v, tp) ∈ oooverdicts π β. tp ≥ wm π β}"

inductive wf_state where
  wf_Pred: "M_Pred = pred_op p ts ⟹ wf_state π M_Pred (Pred p ts)"
| wf_Join: "M_Join = comp_op (λk. if k = 1 then M_α else M_β) (join_op f attrs bufs) ⟹
   wf_state π M_α α ⟹
   wf_state π M_β β ⟹
   wf_join π α β f attrs bufs ⟹
   wf_state π M_Join (Join α β)"

lemma extend_pinput_Val_wm_pred: "extend_pinput (pinput.Val p i v) π = Some π' ⟹ wm_pred π' = wm_pred π"
  by transfer (auto simp: Let_def split: if_splits)

lemma extend_pinput_TS_wm_pred: "extend_pinput (pinput.TS i t) π = Some π' ⟹ wm_pred π' = wm_pred π"
  by transfer (auto simp: Let_def oooupper_def ooolower_def split: if_splits option.splits)

lemma extend_pinput_Adv_wm_pred: "extend_pinput (pinput.Adv i) π = Some π' ⟹ wm_pred π' = i"
  by transfer (auto simp: Let_def eq_onp_def wm_pred.abs_eq oooτ.abs_eq ooolength.abs_eq split: if_splits)

lemma extend_pinput_Adv_same: "extend_pinput (pinput.Adv (wm_pred π)) π = None"
  by (transfer) (auto simp: eq_onp_def wm_pred.abs_eq oooτ.abs_eq ooolength.abs_eq)

lemma extend_pinput_Val_oooΓ_new: "extend_pinput (pinput.Val p i v) π = Some π' ⟹ (p, v) ∉ oooΓ π i"
  by (transfer) (auto simp: eq_onp_def wm_pred.abs_eq oooτ.abs_eq ooolength.abs_eq oooΓ.abs_eq)

lemma extend_pinput_Val_oooΓ: "extend_pinput (pinput.Val p i v) π = Some π' ⟹ oooΓ π' j = (if i = j then oooΓ π j ∪ {(p, v)} else oooΓ π j)"
  apply transfer
  apply (auto simp: Let_def oooupper_def ooolower_def eq_onp_def wm_pred.abs_eq oooτ.abs_eq ooolength.abs_eq oooΓ.abs_eq
         split: if_splits option.splits)
  apply (auto simp add: split_beta safe_list_update_def nth_append split: if_splits)
  done

hide_const (open) complete

lemma extend_pinput_Adv_oooΓ: "extend_pinput (pinput.Adv i) π = Some π' ⟹ oooΓ π' j = oooΓ π j"
  apply transfer
  apply (auto simp: Let_def eq_onp_def wm_pred.abs_eq oooτ.abs_eq ooolength.abs_eq oooΓ.abs_eq split: if_splits option.splits)
  apply (smt (verit) fst_map_prod id_apply le_add_diff_inverse length_take less_or_eq_imp_le linorder_not_less min_def nat_add_left_cancel_less nth_append nth_map nth_take order_less_le_trans split_beta)
  apply (smt (verit) fst_map_prod id_apply leI le_add_diff_inverse less_or_eq_imp_le nat_add_left_cancel_less nth_append nth_map nth_take order_less_le_trans take_map)
  apply linarith
  apply linarith
  apply (simp add: nth_append)
  apply (simp add: nth_append)
  apply auto
  done

lemma extend_pinput_TS_oooΓ: "extend_pinput (pinput.TS i t) π = Some π' ⟹ oooΓ π' j = oooΓ π j"
  apply transfer'
  apply (auto simp: Let_def oooΓ_def ooolength_def ooocomplete_def oooincomplete_def case_prod_app 
         safe_list_update_def Option.these_def nth_append
         split: if_splits option.splits)
  apply(auto simp: ooolower_def oooupper_def wm_pred_def)
  apply (metis (no_types, lifting) fst_map_prod id_apply nth_list_update_eq nth_list_update_neq)
    apply (metis (no_types, opaque_lifting) eq_id_iff fst_map_prod nth_list_update_eq nth_list_update_neq) 
   apply (simp add: nth_list_update)
  apply (metis (no_types, opaque_lifting) fst_map_prod id_apply nth_list_update_eq nth_list_update_neq)
  done

lemma distinct_sane_remdups[simp]: "distinct (sane_remdups xs)"
  by (auto simp: sane_remdups_def)

lemma distinct_sane_union[simp]: "distinct xs ⟹ distinct (sane_union xs ys)"
  by (auto simp: sane_union_def)

lemma distinct_fvi_tra: "distinct (fvi_tra i α)"
  by (induct α arbitrary: i) auto

lemma distinct_fv_tra[simp]: "distinct (fv_tra α)"
  by (auto simp: fv_tra_def distinct_fvi_tra)

lemma length_fv_tra[simp]: "length (fv_tra α) = card (fv (mfotl_of_tra α))"
  by (metis distinct_card distinct_fv_tra set_fv_tra)

lemma fv_tra_Const[simp]: "fv_tra (Pred STR '''' (trm.Const x # ts)) = fv_tra (Pred STR '''' ts)"
  by (auto simp: fv_tra_def maps_def)

lemma match_SomeD: "Monitor.match ts v = Some f ⟹
  ∀t∈set ts. Formula.is_Var t ∨ Formula.is_Const t ⟹
  length ts = length v ∧ dom f = FV_tra (Pred STR '''' ts) ∧ map (eval_trm f) ts = v"
  apply (induction ts v arbitrary: f rule: match.induct)
  apply (auto split: if_splits option.splits trm.splits)
   apply blast
  apply (smt (verit) Formula.fvi_trm.simps(1) OOOMonitor.eval_trm.simps(1,2) bot_least diff_zero
      fun_upd_apply le_neq_implies_less match_fvi_trm_Some singletonI trm.is_Const_def
      trm.is_Var_def zero_order(3))
  done

lemma match_NoneD: "Monitor.match ts v = None ⟹
  ∀t∈set ts. Formula.is_Var t ∨ Formula.is_Const t ⟹
  length ts ≠ length v ∨ (∀f. FV_tra (Pred STR '''' ts) ⊆ dom f ⟶ map (eval_trm f) ts ≠ v)"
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

lemma eval_trm_cong: "(∀x ∈ fv_trm t. v x = v' x) ⟹ eval_trm v t = eval_trm v' t"
  by (induct t) auto

lemma enum_2: "(enum :: 2 list) = [0, 1]"
  by (auto simp: enum_bit0_def list_eq_iff_nth_eq numeral_eq_Suc less_Suc_eq one_bit0_def zero_bit0_def Abs_bit0'_def)

lemma exhaust_2: "x = 0 ∨ (x :: 2) = 1"
  apply (cases x)
  apply auto
  apply (smt (verit, best) of_int_0 of_int_1)
  done

lemma exhaust_2': "x = 1 ∨ (x :: 2) = 2"
  using exhaust_2 by force

lemma steps_Nil[simp,code]: "steps op [] = ([], op)" by (auto simp: steps_def)

lemma steps_One: "steps op (x#[]) = step op x" by (auto simp: steps_def)

lemma fold_step_prefix:
  ‹fold (λi (vs, op). case step op i of (vs', x) ⇒ (vs @ vs', x)) xs (vs, op') = (out', op'') ⟹
   fold (λi (vs, op). case step op i of (vs', x) ⇒ (vs @ vs', x)) xs (out @ vs, op') = (out @ out', op'')›
  by (induction xs arbitrary: op' vs) (auto split: prod.splits)

lemma steps_Cons[code]: 
  "steps op (x # xs) = (let (out, op') = step op x; (out', op'') = steps op' xs in (out @ out', op''))"
  using fold_step_prefix by (simp add: steps_def split: prod.splits) fastforce

lemma wf_joini_init: "wf_join π α β f attrs bufs ⟹
  wf_joini (wm π α) (wm π β) (oooverdicts π α) (oooverdicts π β) α β f attrs bufs"
  unfolding wf_joini_def wf_join_def by auto

lemma add_to_buf_alt: 
  "add_to_buf k i v bufs k' j = (if k = k' ∧ i = j then Some (List.insert v (case_option [] id (bufs k i))) else bufs k' j)"
  by (auto simp: add_to_buf_def split: option.splits)

definition "A" :: "'a list ⇒ nat ⇒ (2 ⇒ nat list) ⇒ ('a list × nat) set ⇒ ('a list × nat) set" where
  "A v i attrs ooovβ = (λv. Pair v i) ` Option.these (join_tuple (attrs 1) v (attrs 2) ` {v. (v, i) ∈ ooovβ})"

lemma join_with_buffer_Nil[simp]:
  "join_with_buffer_rhs a v b [] = []" "join_with_buffer_lhs a [] b v = []"
  by (auto simp: join_with_buffer_rhs_def join_with_buffer_lhs_def)

lemma get_buf_epoch_unchanged: "k ≠ k' ⟹ (get_buf_epoch k i (add_to_buf k' i v bufs)) = get_buf_epoch k i bufs"
  unfolding get_buf_epoch_def add_to_buf_def by auto

lemma unpack_epoch: "k ≠ k' ⟹ (get_buf_epoch k i (add_to_buf k' i v bufs)) = (case bufs k i of None ⇒ [] | Some x ⇒ x)"
  using get_buf_epoch_unchanged[of "k" "k'"] unfolding get_buf_epoch_def by (simp add: add_to_buf_alt)


lemma join_op_step_Val:
  "wf_joini wm_α wm_β ooovα ooovβ α β f attrs bufs ⟹ if k = 1 then wm_α ≤ i else wm_β ≤ i ⟹
   step (join_op f attrs bufs) (input.Val k i v) = (out, M) ⟹
   ∃bufs'. M = join_op f attrs bufs' ∧
     wf_joini wm_α wm_β (if k = 1 then insert (v, i) ooovα else ooovα)
       (if k ≠ 1 then insert (v, i) ooovβ else ooovβ) α β f attrs bufs'"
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
    apply blast
  subgoal premises prems
    using prems(1,7)
    unfolding add_to_buf_alt
    apply simp
    apply (intro conjI impI)
    apply (rule set_eqI)
    subgoal for vi
      apply (cases vi; cases "snd vi = i")
       apply (auto simp: set_eq_iff)
      apply (metis (lifting) option.simps(5))
      apply (metis empty_iff not_None_eq option.simps(4,5))
      done
    done
  subgoal premises prems
    using prems(1,8)
    unfolding add_to_buf_alt
    apply simp
    apply (intro conjI impI)
    apply (rule set_eqI)
    subgoal for vi
      apply (cases vi; cases "snd vi = i")
       apply (auto simp: set_eq_iff intro: exhaust_2'[THEN disjE, of k])
        apply (metis (lifting) option.simps(5))
       apply (metis empty_iff not_None_eq option.simps(4,5))
      done
    done
  done

lemma join_op_step_TS:
  "wf_joini wm_α wm_β ooovα ooovβ α β f attrs bufs ⟹
   step (join_op f attrs bufs) (input.TS i ts) = (out, M) ⟹
   M = join_op f attrs bufs ∧ wf_joini wm_α wm_β ooovα ooovβ α β f attrs bufs ∧ out = []"
  unfolding join_op.simps input.case by blast

lemma not1_2_eq_2: "a ≠ 1 ⟹ (a :: 2) = 2"
  using exhaust_2' by auto

lemma not2_2_eq_1: "a ≠ 2 ⟹ (a :: 2) = 1"
  using exhaust_2' by auto

lemma join_op_step_Adv:
  "wf_joini wm_α wm_β ooovα ooovβ α β f attrs bufs ⟹ if k = 1 then wm_α < i else wm_β < i ⟹
   step (join_op f attrs bufs) (input.Adv k i) = (out, M) ⟹
   ∃f' bufs'. M = join_op f' attrs bufs' ∧
     wf_joini (if k = 1 then i else wm_α) (if k = 2 then i else wm_β) {(v,j) ∈ ooovα. k = 1 ⟶ j ≥ i}
       {(v,j) ∈ ooovβ. k = 2 ⟶ j ≥ i} α β f' attrs bufs'"
  unfolding join_op.simps input.case simp_thms prod.inject
  apply (erule conjE)
  apply hypsubst_thin
  apply (rule exI conjI refl)+
  apply (unfold wf_joini_def)
  apply (erule conjE)+
  apply (intro conjI)
        apply (auto simp add: binary_frontier_def split: option.splits dest!: not1_2_eq_2 not2_2_eq_1)
             apply (smt (verit, best) case_prodD case_prodI le_trans less_or_eq_imp_le mem_Collect_eq)
            apply (smt (verit, best) case_prodD case_prodI le_trans less_or_eq_imp_le mem_Collect_eq)
           apply (smt (verit, best) case_prodD case_prodI le_trans less_or_eq_imp_le mem_Collect_eq)
          apply (smt (verit, best) case_prodD case_prodI le_trans less_or_eq_imp_le mem_Collect_eq)
         apply (smt (verit, best) case_prodD case_prodI le_trans less_or_eq_imp_le mem_Collect_eq)
        apply (smt (verit, best) case_prodD case_prodI le_trans less_or_eq_imp_le mem_Collect_eq)
       apply (smt (verit, best) case_prodD case_prodI le_trans less_or_eq_imp_le mem_Collect_eq)
      apply (smt (verit, best) case_prodD case_prodI le_trans less_or_eq_imp_le mem_Collect_eq)
     apply (smt (verit, best) case_prodD case_prodI le_trans less_or_eq_imp_le mem_Collect_eq)
    apply (smt (verit, best) case_prodD case_prodI le_trans less_or_eq_imp_le mem_Collect_eq)
   apply (smt (verit, best) case_prodD case_prodI le_trans less_or_eq_imp_le mem_Collect_eq)
  apply (smt (verit, best) case_prodD case_prodI le_trans less_or_eq_imp_le mem_Collect_eq)
  done

(*
lemma join_op_steps:
  "wf_joini wm_α wm_β ooovα ooovβ α β f attrs bufs ⟹ wm_α ≤ i ⟹
   steps (join_op f attrs bufs) (input.Val 1 i v) = (out, M) ⟹
   ∃f' bufs'. M = join_op f' attrs bufs' ∧
     wf_joini wm_α wm_β (insert (v, i) ooovα) ooovβ α β f' attrs bufs'"
  sorry
*)

lemma extend_pinput_wm_pred: "extend_pinput input π = Some π' ⟹ wm_pred π ≤ wm_pred π'"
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


lemma finite_oooτ: "finite {i. oooτ π i ≠ None}"
  by (rule finite_subset[of _ "{0..< ooolength π}"])
     (auto simp: oooτ_Some_le_ooolength)

lemma oooτ_wm_pred_some: "0 < wm_pred π ⟹ oooτ π (Max {i. oooτ π i ≠ None}) ≠ None"
proof - 
  assume somes: "0 < wm_pred π"
  from somes have has_somes: "∃i. oooτ π i ≠ None"
    apply (auto simp: wm_pred_def oooτ_def)
    by (metis nonzero_wm_pred_oooτ not_None_eq oooτ.rep_eq wm_pred.rep_eq)
  from has_somes have non_empty: "{i. oooτ π i ≠ None} ≠ {}" by simp
  from non_empty have "∃j. j = (Max {i. oooτ π i ≠ None})" by simp
  then obtain j where j_def: "j = (Max {i. oooτ π i ≠ None})"  by force
  then have "oooτ π j ≠ None" using Max_in[OF finite_oooτ non_empty] by auto  
  then show "oooτ π (Max {i. oooτ π i ≠ None}) ≠ None"
    unfolding j_def .
qed

lemma oooτ_wm_pred_leq: "0 < wm_pred π' ⟹ k < wm_pred π' ⟹ oooτ π' k = Some τ2
 ⟹ enat τ2  ≤ enat (the (oooτ π' (Max {i. oooτ π' i ≠  None}))) + right x2"
proof -
  assume as1: "0 < wm_pred π'" and as2: "k < wm_pred π'" and as3: "oooτ π' k = Some τ2"
  then have I_pos: "right x2 ≥ 0" by simp
  from as1 as2 as3 have k_in: "k ∈ {i. oooτ π' i ≠  None}" by simp
  then have k_leq_max: "k ≤ (Max {i. oooτ π' i ≠  None})" using Max_ge[OF finite_oooτ k_in] by auto
  from as3 k_leq_max have r2_leq: "enat τ2 ≤ enat (the (oooτ π' (Max {i. oooτ π' i ≠  None})))" 
    by (metis (no_types, lifting) Collect_cong as1 enat_ord_simps(1) oooτ_Some_mono oooτ_wm_pred_some option.collapse)
  from I_pos r2_leq show "enat τ2 ≤ enat (the (oooτ π' (Max {i. oooτ π' i ≠  None}))) + right x2"
    by auto (simp add: add.commute add_increasing)
qed

lemma extend_pinput_TS_wm: "extend_pinput (TS i t) π = Some π' ⟹ wm π' α = wm π α"
proof (induct α)
  case (Pred p ts)
  then show ?case
    by (simp add: extend_pinput_TS_wm_pred)
next
  case (Until α I β)
  then have wm_pred: "wm_pred π' = wm_pred π"
    by (simp add: extend_pinput_TS_wm_pred)
  define wm_α and wm_β  where "wm_α = wm π α" "wm_β = wm π β"
  with Until have *: "wm π' α = wm_α" "wm π' β = wm_β" "wm π α = wm_α" "wm π β = wm_β"
    by auto
  have **: "oooτ π' j = Some u ⟷ (oooτ π j = Some u ∨ j = i ∧ t = u)" for j u
    sorry
  show ?case
    unfolding * wm.simps wm_pred
    apply (intro if_cong; simp add: **)+
    sorry
qed auto
 
lemma "extend_pinput input π = Some π' ⟹ wm π' α = wm π α"
proof (induct α)
  case (Until α I β)
  define wm_α and wm_β  where "wm_α = wm π α" "wm_β = wm π β"
  with Until have *: "wm π' α = wm_α" "wm π' β = wm_β" "wm π α = wm_α" "wm π β = wm_β"
    by auto
  from Until.prems show ?case
    unfolding * wm.simps
    apply (intro if_cong arg_cong[where f = "λX. ⨅ X"] set_eqI; simp)+
    apply transfer
    apply (auto 0 0 simp: Let_def eq_onp_def wm_pred.abs_eq oooτ.abs_eq ooolength.abs_eq oooΓ.abs_eq
      split: if_splits pinput.splits)
    sorry
qed
  

lemma extend_pinput_wm: "extend_pinput input π = Some π' ⟹ wm π α ≤ wm π' α"
  apply (induct α)
  apply (auto simp: extend_pinput_wm_pred)
  apply (metis extend_pinput_wm_pred linorder_not_less)

  apply (rule cInf_mono)
  apply auto
  apply (rule exI[of _ "Max {i. oooτ π' i ≠ None}"])
  apply (rule exI[of _ "the (oooτ π' (Max {i. oooτ π' i ≠ None}))"])
   apply (intro conjI allI impI)

  subgoal premises prems
    using prems(5)
    by (metis oooτ_wm_pred_some option.collapse)

  subgoal premises prems
    using prems(5,8,9)
    using oooτ_wm_pred_leq by blast

  subgoal premises prems for α I β i τ
    using prems
    
    sorry

  sorry

lemma extend_pinput_oooΓ: "extend_pinput input π = Some π' ⟹ oooΓ π i ⊆ oooΓ π' i"
  by transfer (auto simp: Let_def eq_onp_def wm_pred.abs_eq oooτ.abs_eq ooolength.abs_eq oooΓ.abs_eq
    safe_list_update_def nth_append nth_list_update_alt
    split: if_splits pinput.splits)

lemma extend_pinput_ooomon:
  assumes "extend_pinput input π = Some π'"
  shows "ooomon π v i α ⟹ ooomon π' v i α" "ooomon π' v i α ⟹ ¬ ooomon π v i α ⟹
  i ≥ wm π α"
  using assms
proof (induct α arbitrary: i v)
  case (Pred p ts)
  {
    case 1
    then show ?case by (auto dest: extend_pinput_oooΓ)
  next
    case 2
    then show ?case
      unfolding wm.simps ooomon.simps
      apply transfer
      apply (auto simp: Let_def eq_onp_def wm_pred.abs_eq oooτ.abs_eq ooolength.abs_eq oooΓ.abs_eq
    safe_list_update_def nth_append nth_list_update_alt
    split: if_splits pinput.splits)
      done
  }
next
  case (AntiJoin α1 α2)
  {
    case 1
    then show ?case 
      apply auto
      using AntiJoin.hyps(1) apply blast
      using AntiJoin.hyps(4) apply fastforce
      using extend_pinput_wm order_less_le_trans by blast
  next
    case 2
    then show ?case 
      apply auto
      using AntiJoin.hyps(2) min_le_iff_disj apply blast
      using AntiJoin.hyps(3) by blast
  }
next
  case (Exists α)
  {
    case 1
    then show ?case
      using Exists.hyps(1) ooomon.simps(7) by blast
  next
    case 2
    then show ?case
      using Exists.hyps(2) by auto
  }
next
  case (Since α1 x2 α2)
  {
    case 1
    then show ?case sorry
  next
    case 2
    then show ?case sorry
  }
next
  case (Until α1 x2 α2)
  {
    case 1
    then show ?case sorry
  next
    case 2
    then show ?case sorry
  }
qed fastforce+
          apply (auto dest: extend_pinput_oooΓ)
  apply (auto simp: extend_pinput_def)
      apply (cases input)

  sorry


lemma "extend_pinput input π = Some π' ⟹ ooomon π' v i α ⟹ ¬ ooomon π v i α ⟹
  i ≥ wm π α"
  apply (induct α arbitrary: i v)
   apply (auto simp: min_def not_le extend_pinput_ooomon)
   subgoal for i ts j
    apply (cases input)
     apply transfer apply auto []
     apply (smt (verit, best) fst_conv nat_le_linear nat_less_le option.distinct(1) option.inject pinput.simps(10))
     apply (smt (verit, best) fst_conv le_eq_less_or_eq nat_le_linear option.distinct(1) option.inject pinput.simps(10))
     apply (smt (verit, best) fst_conv le_eq_less_or_eq nat_le_linear option.distinct(1) option.inject pinput.simps(10))
     apply (smt (z3) fst_conv le_eq_less_or_eq nat_le_linear option.distinct(1) option.inject pinput.simps(10))
     apply (simp add: extend_pinput_Adv_oooΓ)
     apply (simp add: extend_pinput_TS_oooΓ)
     done
   apply (meson extend_pinput_ooomon(2) le_trans nat_less_le)
   apply (meson dual_order.trans extend_pinput_ooomon(2))
   apply (meson extend_pinput_ooomon(2) le_trans nat_less_le)
   using extend_pinput_ooomon(2) le_trans apply blast
   apply (meson extend_pinput_ooomon(2) le_trans nat_less_le)

   

  sorry

lemma ooomon_correct: "wf_state π M φ ⟹ wf_tra φ ⟹ extend_pinput input π = Some π' ⟹ step M input = (out, M') ⟹ 
  wf_state π' M' φ ∧
  {(v, i). Val i v ∈ set out} = oooverdicts π' φ - oooverdicts π φ ∧
  {i. Adv i ∈ set out} = {wm π' φ} - {wm π φ}"
proof (induct π M φ arbitrary: input π' out M' rule: wf_state.induct)
  case (wf_Pred M_Pred pred terms π)
  then show ?case
    apply (cases input)
      apply (auto simp: oooverdicts_def extend_pinput_Val_wm_pred extend_pinput_TS_wm_pred extend_pinput_Adv_wm_pred
        extend_pinput_Adv_same
        extend_pinput_Val_oooΓ extend_pinput_Adv_oooΓ extend_pinput_TS_oooΓ split: if_splits option.splits intro!: wf_state.wf_Pred)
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
      apply (drule extend_pinput_Val_oooΓ_new)
      apply (subgoal_tac "map (eval_trm f) terms = map (eval_trm f') terms")
       apply simp
      apply (rule map_cong[OF refl])
      apply (rule eval_trm_cong)
      apply (auto simp add: fv_tra_def sane_remdups_def maps_def)
      using trm.is_Const_def trm.is_Var_def apply force
      done
    subgoal for f f' i
      apply (drule spec[of _ f'])
      apply auto
      apply (drule match_SomeD)
       apply auto
      apply (erule notE)
      apply (rule map_cong)
      apply (auto simp add: fv_tra_def sane_remdups_def maps_def)
      using trm.is_Const_def trm.is_Var_def apply force
      done
    done             
next
  case (wf_Join M_Join M_α M_β f attrs bufs π α β)
  define out_α where "out_α = fst (step M_α input)"
  define M_α' where "M_α' = snd (step M_α input)"
  define out_β where "out_β = fst (step M_β input)"
  define M_β' where "M_β' = snd (step M_β input)"
  
  from wf_Join(3)[OF _ wf_Join(8), of out_α M_α']
       wf_Join(5)[OF _ wf_Join(8), of out_β M_β'] wf_Join(7)
  have wf: "wf_state π' M_α' α" "wf_state π' M_β' β" and
   out: "{(v, i). Val i v ∈ set out_β} = oooverdicts π' β - oooverdicts π β"
   "{(v, i). Val i v ∈ set out_α} = oooverdicts π' α - oooverdicts π α" and
   adv: "{i. Adv i ∈ set out_α} = {wm π' α} - {wm π α}"
   "{i. Adv i ∈ set out_β} = {wm π' β} - {wm π β}"
    by (auto simp: out_α_def out_β_def M_α'_def M_β'_def)

  define out_M' where "out_M' = steps (join_op f attrs bufs) (map (oi 0) out_β)"
  define out_M'' where "out_M'' = steps (snd out_M') (map (oi 1) out_α)"
  have "∃f'' bufs''. snd out_M'' = join_op f'' attrs bufs'' ∧
      wf_join π' α β f'' attrs bufs''"
    unfolding out_M'_def out_M''_def using wf_Join(6)
    sorry

  then obtain f'' bufs'' where
    join_op: "snd out_M'' = join_op f'' attrs bufs''" and
    wf_join: "wf_join π' α β f'' attrs bufs''"
    by blast

  have "wf_state π' M' (Join α β)"
    using wf_Join(9) unfolding wf_Join(1) comp_op.sel
    apply (simp add: enum_2 out_α_def[symmetric] M_α'_def[symmetric] out_β_def[symmetric] M_β'_def[symmetric])
    apply (drule conjunct2)
    apply hypsubst_thin
    apply (rule wf_state.wf_Join[OF _ wf wf_join])
     apply (rule arg_cong2[where f = comp_op])
     apply (use exhaust_2 in ‹auto simp: fun_eq_iff›) []
    apply (cases input)
    apply (use join_op in ‹auto simp: out_M''_def out_M'_def steps_Cons›)
    done

  moreover
  have "{(v, i). Val i v ∈ set out} = oooverdicts π' (Join α β) - oooverdicts π (Join α β)"
    sorry

  moreover
  have "{i. Adv i ∈ set out} = {wm π' (Join α β)} - {wm π (Join α β)}"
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
  "simple_since_overlap = Since (Pred STR ''a'' [Formula.Var 0] ) (interval 1 ∞) (Pred STR ''b'' [Formula.Var 0, Formula.Var 1])"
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
type_synonym pred = "Formula.name × nat"
type_synonym 'a verdicts = "('a list × tp) list"

record ('s, 'a) input =
  data :: "tp ⇒ 'a list ⇒ 's ⇒ 'a verdicts × 's"
  frontier :: "tp ⇒ 's ⇒ tp option × 'a verdicts × 's"

definition dummy_input where
  "dummy_input = ⦇data = (λ_ _ s. ([], s)), frontier = (λ_ s. (None, [], s))⦈"

record ('s, 'a) operator =
  inputs :: "(pred, ('s, 'a) input) fmap"
  time :: "(tp ⇒ ts ⇒ 's ⇒ 'a verdicts × 's) option"
  state :: 's

definition step_data :: "Formula.name ⇒ tp ⇒ 'a list ⇒ ('s, 'a) operator ⇒ 'a verdicts × ('s, 'a) operator" where
  "step_data p tp v op =
    (let (vs, st) = case fmlookup (inputs op) (p, length v) of
         Some i ⇒ data i tp v (state op)
       | None ⇒ ([], state op)
     in (vs, op⦇state := st⦈))"

definition steps_data :: "Formula.name ⇒ 'a verdicts ⇒ ('s, 'a) operator ⇒ 'a verdicts × ('s, 'a) operator" where
  "steps_data p vs op = fold (λ(v, tp) (vs, op). let (vs', op') = step_data p tp v op in (vs @ vs', op)) vs ([], op)"

definition step_time :: "tp ⇒ ts ⇒ ('s, 'a) operator ⇒ 'a verdicts × ('s, 'a) operator" where
  "step_time tp ts op =
    (let (vs, st) = case time op of Some f ⇒ f tp ts (state op) | None ⇒ ([], state op) in (vs, op⦇state := st⦈))"

definition advance :: "pred ⇒ tp ⇒ ('s, 'a) operator ⇒ 'a verdicts × ('s, 'a) operator" where
  "advance p tp op = 
    (let (_, vs, st) = case fmlookup (inputs op) p of Some i ⇒ frontier i tp (state op) | None ⇒ (None, [], state op) in (vs, op⦇state := st⦈))"

datatype 's state = Comp "(pred, 's state) fmap" 's

abbreviation "Basic s ≡ Comp fmempty s"

definition "arity op = card (fmdom' (inputs op))"

context includes fset.lifting and fmap.lifting begin
lift_definition fbulkload :: "'a fset ⇒ ('a ⇒ 'b) ⇒ ('a, 'b) fmap" is
  "λX f x. if x ∈ X then Some (f x) else None"
  by (auto simp: dom_def)

definition compose :: "(pred, ('s state, 'a) operator) fmap ⇒ ('s, 'a) operator ⇒ ('s state, 'a) operator" where
  "compose ops op =
     (⦇inputs = fbulkload (ffUnion (fimage (fmdom o inputs) (fmran ops))) (λp.
           ffold (λop i. if p ∉ fmdom' (inputs op) then i else 
             i) dummy_input (fmran ops)),
         time = if time op = None ∧ (∀op ∈ fmran' ops. time op = None) then None
            else Some undefined,
         state = Comp (fmmap state ops) (state op)⦈)"
*)

type_synonym ts = "nat"

lift_definition oootail :: "'a oootrace ⇒ 'a oootrace" is
  "λ(complete, incomplete). if length complete > 0 then (tl complete, incomplete) 
                            else if length incomplete > 0 then (complete, tl incomplete) 
                                 else (complete, incomplete)"
  apply(auto simp: sorted_tl map_tl last_tl split: if_splits)
  using sorted_tl apply fastforce
  by (metis (no_types, lifting) filter.simps(2) list.collapse list.sel(3) map_tl sorted_tl)


definition is_empty_obs_seq :: "obs_seq ⇒ bool" where "is_empty_obs_seq os = (os = [InfInterval 0 0])"
lift_definition is_empty_oootrace :: "'a oootrace ⇒ bool" is
  "λ(complete, incomplete). (length complete = 0 ∧ (∀τ ∈ snd ` set incomplete. τ = None))".

lift_definition empty_obs_seq :: "obs_seq" is "[InfInterval 0 0]".
lift_definition empty_oootrace :: "'a oootrace" is "([],[])" by auto

lift_definition ooolast_tp_with_known_ts :: "'a oootrace ⇒ nat option" is
 "λ(complete, incomplete). let T = {0 ..< length complete} ∪
  (λi. i + length complete) ` {i ∈ {0 ..< length incomplete}. snd (incomplete ! i) ≠ None}
   in (if T={} then None else Some (Max T))".

inductive invar_obs_seq_aux :: "tp ⇒ ts ⇒ obs_seq ⇒ 'a oootrace ⇒ bool" where
  empty:    "ooolast_tp_with_known_ts σ = None ⟹
    invar_obs_seq_aux 0 0 [InfInterval 0 0] σ"
| last:     "ooolast_tp_with_known_ts σ = Some i ⟹ oooτ σ i = Some ti ⟹
    invar_obs_seq_aux (Suc i) ti [InfInterval (Suc i) ti] σ"
| literal:  "t ≤ ti ⟹ invar_obs_seq_aux (Suc i) ti obs σ ⟹ oooτ σ i = Some ti ⟹
    invar_obs_seq_aux i t (Literal i ti # obs) σ"
| interval: "i ≤ j ⟹ ti < tj ⟹ invar_obs_seq_aux (Suc (Suc j)) tj obs σ ⟹
    (∀k ∈ {i .. j}. oooτ σ k = None) ⟹ oooτ σ (Suc j) = Some tj ⟹
    invar_obs_seq_aux i ti (Interval i ti j tj # Literal (Suc j) tj # obs) σ"

abbreviation invar_obs_seq :: "obs_seq ⇒ 'a oootrace ⇒ bool" where
  "invar_obs_seq obs σ ≡ invar_obs_seq_aux 0 0 obs σ"

definition decode_obs :: "obs ⇒ (nat × enat)" where
  "decode_obs x = (case x of InfInterval _ lb ⇒ (lb, ∞) 
      | Literal _ ts ⇒ (ts, enat ts)
      | Interval _ a _ b ⇒ (a, enat b))"


lemma ooolast_None_ooolower_zero: "ooolast_tp_with_known_ts σ = None ⟹ ooolower σ tp = 0"
  unfolding ooolower_def
  apply(transfer)
  apply(auto simp add: Let_def Option.these_def image_iff split: if_splits)
   apply (smt (verit, del_insts) Collect_empty_eq Max.singleton bot_nat_0.not_eq_extremum image_iff image_is_empty option.discI)
  by (smt (verit) Max_singleton image_subset_iff insert_not_empty mem_Collect_eq singleton_insert_inj_eq' these_empty_eq these_insert_Some)

lemma ooolast_None_oooupper_inf: "ooolast_tp_with_known_ts σ = None ⟹ oooupper σ tp = ∞"
  unfolding oooupper_def Option.these_def
  apply(transfer)
  apply(auto simp add: Let_def image_iff split: if_splits)
  by (smt (verit, best) Min_singleton empty_Collect_eq image_is_empty option.discI)

lemma oooτ_with_tp_larger_ooolast: "ooolast_tp_with_known_ts σ = Some x ⟹ Suc x ≤ tp ⟹ oooτ σ tp = None"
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

lemma sorted_nth_mono_options: "sorted (map (the ∘ snd) (filter (λx. ∃y. snd x = Some y) xs)) ⟹ i ≤ j ⟹ j < length xs 
  ⟹ snd (xs ! i) = Some tsa ⟹ snd (xs ! j) = Some tsb ⟹ tsa ≤ tsb"
  by (smt (verit, ccfv_threshold) comp_def filter_reindex length_map nth_map option.sel order_le_less_trans reindex_le_length reindex_mono sorted_iff_nth_mono)

(* two indices on a sorted data structure*)
lemma ooolower_with_out_of_bounds_tp_is_last_known: "ooolast_tp_with_known_ts σ = Some x ⟹ Suc x ≤ tp
     ⟹ oooτ σ x = Some ts ⟹ ooolower σ tp = ts"
  unfolding ooolower_def Option.these_def using oooτ_with_tp_larger_ooolast[of σ x] oooτ_Some_mono[of σ _ _ x ts]
  apply (subst Max_eq_iff)
    apply (auto simp: image_iff)
   apply (metis Suc_leD option.discI option.sel)
  apply (metis not_less_eq_eq option.discI option.sel)
  done

lemma ooolast_some_implies_oooτ_some: "ooolast_tp_with_known_ts σ = Some x ⟹ ∃ts. oooτ σ x = Some ts"
  unfolding ooolast_tp_with_known_ts_def oooτ_def
  apply(transfer)
  apply(auto simp: Let_def split: if_splits)
  subgoal for complete incomplete tp ts
    apply(cases "snd (incomplete ! (Max ({0..<length complete} ∪  (λx. x + length complete) ` {i. i < length incomplete ∧  (∃y. snd (incomplete ! i) = Some y)}) -  length complete))"; simp)
    using Max_in[where A="({0..<length complete} ∪ (λx. x + length complete) `  {i. i < length incomplete ∧  (∃y. snd (incomplete ! i) = Some y)})"] 
    apply(auto)
    done
  subgoal for complete incomplete tp ts
    using Max_in[where A="({0..<length complete} ∪ (λx. x + length complete) `  {i. i < length incomplete ∧  (∃y. snd (incomplete ! i) = Some y)})"] 
    apply(auto)
    done
  subgoal for complete incomplete tp ts
    apply(cases "snd (incomplete ! (Max ({0..<length complete} ∪  (λx. x + length complete) ` {i. i < length incomplete ∧  (∃y. snd (incomplete ! i) = Some y)}) -  length complete))"; simp)
    using Max_in[where A="({0..<length complete} ∪ (λx. x + length complete) `  {i. i < length incomplete ∧  (∃y. snd (incomplete ! i) = Some y)})"] 
    apply(auto)
    apply fastforce
    done
  subgoal for complete incomplete tp ts
     using Max_in[where A="({0..<length complete} ∪ (λx. x + length complete) `  {i. i < length incomplete ∧  (∃y. snd (incomplete ! i) = Some y)})"] 
     apply(auto)
     apply (smt (z3) UnCI diff_add_inverse2 image_iff mem_Collect_eq not_add_less2)
     done
   done

lemma last_case_ooolower_out_of_bounds_eq_oooupper_in_bounds: "ooolast_tp_with_known_ts σ = Some x ⟹ Suc x ≤ tp  ⟹
  oooτ σ x = Some (ooolower σ tp)"
  using ooolast_some_implies_oooτ_some[of σ x] oooτ_Some_eq_oooupper[of σ x] ooolower_with_out_of_bounds_tp_is_last_known[of σ x]
  by auto

lemma last_case_upper_out_of_bounds: "ooolast_tp_with_known_ts σ = Some x ⟹ Suc x ≤ tp ⟹ oooupper σ tp = ∞"
  unfolding oooupper_def
  by (subst Min_eq_iff) (auto simp add: oooτ_with_tp_larger_ooolast Option.these_def)

lemma ooolower_bounded_below:
  "oooτ σ l = Some x ∨ oooτ σ l = None ∧ l = 0 ∧ x = 0 ⟹ l ≤ u ⟹ (⋀tp. tp ∈ {l <.. u} ⟹ oooτ σ tp = None) ⟹ ooolower σ u = x"
  unfolding ooolower_def Option.these_def
  apply (subst Max_eq_iff)
    apply (auto simp: image_iff)
  apply (metis linorder_not_le oooτ_Some_mono option.distinct(1) option.sel)
  apply (metis le_zero_eq linorder_le_less_linear option.discI)
  done

lemma ooolower_bounded_above:
  "oooτ σ u = Some x ⟹ l ≤ u ⟹ (⋀tp. tp ∈ {l ..< u} ⟹ oooτ σ tp = None) ⟹ oooupper σ l = enat x"
  unfolding oooupper_def Option.these_def
  apply (subst Min_eq_iff)
    apply (auto 0 3 simp: image_iff intro!: finite_subset[where B="enat ` the ` oooτ σ ` {0 ..< ooolength σ}", simplified])
   apply (rule exI[of _ "Some x"] exI[of _ "u"] conjI)+
     apply (auto simp: oooτ_Some_le_ooolength)
  apply (metis linorder_le_less_linear oooτ_Some_mono option.discI option.sel)
  done

lemma obs_seq_look_up_ts_eqiv_ooolower_oooupper:
  "invar_obs_seq_aux i t os σ ⟹ j ≥ i ⟹ if i = 0 then t = 0 else oooτ σ (i - 1) = Some t ⟹
   decode_obs (lookup_obs j os) = (ooolower σ j, oooupper σ j)"
  unfolding lookup_obs_def decode_obs_def
proof(induction i t os σ arbitrary: j rule: invar_obs_seq_aux.induct)
  case (empty σ)
  then show ?case 
    by (auto simp add: ooolast_None_ooolower_zero ooolast_None_oooupper_inf)
next
  case (last σ i ti)
  then show ?case
    by (auto simp: last_case_upper_out_of_bounds last_case_ooolower_out_of_bounds_eq_oooupper_in_bounds)
next
  case (literal t ti i obs σ)
  then show ?case
    by (auto simp add: oooτ_Some_eq_ooolower oooτ_Some_eq_oooupper)
next
  case (interval i j ti tj obs σ l)
  then show ?case
    using ooolower_bounded_below[of σ "i - 1" ti l]
          ooolower_bounded_above[of σ "Suc j" tj l]
    by(auto simp add: oooτ_Some_eq_ooolower oooτ_Some_eq_oooupper gr0_conv_Suc split: if_splits)
qed


inductive invar_sorted_obs_seq_aux :: "ts ⇒ obs_seq ⇒ bool" where
  empty:    "invar_sorted_obs_seq_aux 0 [InfInterval 0 0]"
| last:     "ts ≤ ts_last ⟹ invar_sorted_obs_seq_aux ts [InfInterval last_tp ts_last]"
| literal:  "ts ≤ literal_ts ⟹ invar_sorted_obs_seq_aux literal_ts os ⟹ 
                                 invar_sorted_obs_seq_aux ts (Literal tp literal_ts # os)"
| Interval: "ts ≤ low_ts ⟹ low_ts < lit_ts  ⟹ invar_sorted_obs_seq_aux lit_ts os ⟹
             invar_sorted_obs_seq_aux ts (Interval l_tp low_ts up_tp lit_ts # Literal (Suc up_tp) lit_ts  # os)"

abbreviation invar_sorted_obs_seq :: "obs_seq ⇒ bool" where "invar_sorted_obs_seq os ≡ invar_sorted_obs_seq_aux 0 os"

lemma "invar_obs_seq_aux x l os σ ⟹ invar_sorted_obs_seq_aux l os"
  by (induct x l os σ rule: invar_obs_seq_aux.induct) (auto intro: invar_sorted_obs_seq_aux.intros)


definition ltp_of :: "obs_seq ⇒ nat ⇒ nat" where 
 "ltp_of os j = (case os ! j of Literal tp _ ⇒ tp | Interval tp _ _ _ ⇒ tp | InfInterval tp _ ⇒ tp)"

definition utp_of :: "obs_seq ⇒ nat ⇒ nat option" where
 "utp_of os i = (case os ! i of Literal tp _ ⇒ Some tp | Interval _ _ tp _ ⇒ Some tp | InfInterval tp _ ⇒ None)"

lemma invar_obs_seq_aux_utp_of_None[simp]:
  "invar_obs_seq_aux x l os σ ⟹ i < length os ⟹ utp_of os i = None ⟷ i = length os - 1"
  by (induct x l os σ arbitrary: i pred: invar_obs_seq_aux)
    (auto simp: utp_of_def nth_Cons' elim: invar_obs_seq_aux.cases split: obs.splits)

lemma invar_obs_seq_aux_last:
  assumes "invar_obs_seq_aux x l os σ"
  obtains y ty where "os ! (length os - Suc 0) = InfInterval y ty"
  using assms
  by (atomize_elim, induct x l os σ pred: invar_obs_seq_aux)
    (auto simp: nth_Cons' elim: invar_obs_seq_aux.cases)

lemma invar_obs_seq_aux_Interval_less:
  "invar_obs_seq_aux x l os σ ⟹ i < length os ⟹ os ! i = Interval i ti j tj ⟹ i < j"
  sorry

lemma "invar_obs_seq_aux x l os σ ⟹ i ≤ j ⟹ j < length os ⟹ tp ≤ ltp_of os j ⟹ 
   (case utp_of os i of Some utp ⇒ utp ≤ tp | None ⇒ True)  ⟹
    os ! bin_search tp i j os =
    the (find
          (case_obs (λtp' x. tp = tp')
            (λl x u xa. tp ∈ {l..u}) (λl x. l ≤ tp)) (take (j - i) (drop i os)))"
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