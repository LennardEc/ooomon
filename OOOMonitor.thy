
chapter ‹Out-of-Order Monitor›

theory OOOMonitor
  imports "MFOTL_Monitor.Monitor" "List-Index.List_Index" "ObservationSequence"
begin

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
lift_definition ooolength_complete :: "'a oootrace ⇒ nat" is
  "λ(complete, _). length complete" .
lift_definition ooolength_incomplete :: "'a oootrace ⇒ nat" is
  "λ(_, incomplete). length incomplete" .

lemma sorted_last_greatest: "sorted xs ⟹ last xs ≤ x ⟹ a ∈ set xs ⟹ a ≤ x"
  by (induct xs arbitrary: x)
    (fastforce split: if_splits dest: last_in_set)+

fun fill where
  "fill i [] = []"
| "fill i ((X, Some j) # xs) = (X, j) # fill j xs"
| "fill i ((X, None) # xs) = (X, i) # fill i xs"

lemma length_fill[simp]: "length (fill i xs) = length xs"
  by (induct i xs rule: fill.induct) auto

lemma set_fill_le: "set (fill i xs) ⊆ fst ` set xs × insert i (Option.these (snd ` set xs))"
  by (induct i xs rule: fill.induct) auto

lemma sorted_fill: "sorted (i # map (the o snd) (filter (λx. snd x ≠ None) xs)) ⟹
  sorted (map snd (fill i xs))"
  apply (induct i xs rule: fill.induct)
    apply (auto split: if_splits)
   apply (smt (verit) empty_iff fill.elims insert_iff less_le_trans list.map(2) list.set(1) list.set(2) nle_le not_less option.sel set_zip_rightD snd_conv sorted_simps(2) zip_map_fst_snd)+
  done

lemma last_filter: "P (last xs) ⟹ last (filter P xs) = last xs"
  by (induct xs) (auto simp add: filter_empty_conv)

lift_definition complete :: "'a oootrace ⇒ 'a trace" is "λ(complete, incomplete).
  if complete = [] ∧ incomplete = []
  then smap (λi. ({}, i)) nats
  else let i = if complete = [] then 0 else snd (last complete);
           J = Option.these (set (map snd incomplete));
           j = Max (insert i J) in
    complete @- fill i incomplete @- smap (λi. ({}, i)) (fromN j)"
  apply (auto simp: stream.map_comp o_def stream.map_ident ssorted_shift sincreasing_shift
      split_beta Let_def sorted_append)
        apply (metis in_set_zipE last_map sorted_last_greatest zip_map_fst_snd)
       apply (rule sorted_fill)
       apply (auto simp: o_def) []
  subgoal for incomplete Y j i
    apply (drule set_mp[OF set_fill_le])
    apply (auto simp: Option.these_def)
    done
  subgoal for complete incomplete
    apply (rule sorted_fill)
    apply (fastforce simp: o_def) []
    done
  subgoal for complete incomplete Y j i
    apply (drule set_mp[OF set_fill_le])
    apply (auto simp: Option.these_def)
    done
  subgoal for complete incomplete Y j X i
    apply (drule set_mp[OF set_fill_le])
    apply (auto simp: Option.these_def)
     apply (metis order.refl last_map set_zip_rightD sorted_last_greatest zip_map_fst_snd)
    apply fastforce
    done
  subgoal for complete incomplete Y j i
    apply (auto simp: Option.these_def)
     apply (metis last_map set_zip_rightD sorted_last_greatest zip_map_fst_snd)
    done
  done

(* return all element for tp i *)
definition oooΓ :: "'a oootrace ⇒ nat ⇒ 'a set" where
   "oooΓ π i = Γ (complete π) i"

fun isInInterval :: "(nat × nat) ⇒ nat ⇒ bool" where
  "isInInterval tup alpha_ts = (if alpha_ts ≥ (fst tup) ∧ alpha_ts ≤ (snd tup) then True else False)"

(* get timestamp *)
lift_definition oooτ :: "'a oootrace ⇒ nat ⇒ nat option" is
   "λ(complete, incomplete) i.
    let w = length complete in
    if i < w then Some (snd (complete ! i)) else
    let j = i - w in
    if j < length incomplete then snd (incomplete ! j)
    else None" .


definition embed :: "nat ⇒ 'a trace ⇒ 'a trace ⇒ bool" where
"embed wm s1 s2 = (∀i. τ s1 i = τ s2 i ∧ (if i < wm then Γ s1 i = Γ s2 i else Γ s1 i ⊆ Γ s2 i))"

(* oootrace can be embeded into trace *)
definition oooembed :: "'a oootrace ⇒ 'a trace ⇒ bool" where
"oooembed π σ = (∀i. (case oooτ π i of None ⇒ True | Some t ⇒ t = τ σ i) ∧ (if i < wm_pred π then oooΓ π i = Γ σ i else oooΓ π i ⊆ Γ σ i))"

(*definition ooooooembed :: "'a oootrace ⇒ 'a oootrace ⇒ bool" where
  "ooooooembed π σ = (wm_pred π ≤ wm_pred σ ∧ oooembed π (complete σ))"*)

(* get lower timestamp *)
definition ooolower :: "'a oootrace ⇒ nat ⇒ nat" where
"ooolower trace tp = Max (insert 0 (Option.these (oooτ trace ` {x. x ≤ tp})))"

(* get upper timestamp *)
definition oooupper :: "'a oootrace ⇒ nat ⇒ enat" where
"oooupper trace tp = Min (insert ∞ (enat ` (Option.these (oooτ trace ` {x. x ≥ tp ∧ x < ooolength trace }))))"

(* quantify the interval for any time point*)
definition oooTsInterval :: "'a oootrace ⇒ nat ⇒ (nat × enat)" where
 "oooTsInterval trace tp = (ooolower trace tp, oooupper trace tp)"

datatype (discs_sels) 'a tra = Pred MFOTL.name "'a MFOTL.trm list" | Eq "'a MFOTL.trm" "'a MFOTL.trm"
  | Union "'a tra" "'a tra"
  | Join "'a tra" "'a tra"
  | AntiJoin "'a tra" "'a tra"
  | Exists "'a tra"
  | Since "'a tra" ℐ "'a tra"
  | Until "'a tra" ℐ "'a tra"

fun mfotl_of_tra where
  "mfotl_of_tra (Pred r ts) = MFOTL.Pred r ts"
| "mfotl_of_tra (Eq t1 t2) = MFOTL.Eq t1 t2"
| "mfotl_of_tra (Union α β) = MFOTL.Or (mfotl_of_tra α) (mfotl_of_tra β)"
| "mfotl_of_tra (Join α β) = MFOTL.And (mfotl_of_tra α) (mfotl_of_tra β)"
| "mfotl_of_tra (AntiJoin α β) = MFOTL.And (mfotl_of_tra α) (MFOTL.Neg (mfotl_of_tra β))"
| "mfotl_of_tra (Exists α) = MFOTL.Exists (mfotl_of_tra α)"
| "mfotl_of_tra (Since α I β) = MFOTL.Since (mfotl_of_tra α) I (mfotl_of_tra β)"
| "mfotl_of_tra (Until α I β) = MFOTL.Until (mfotl_of_tra α) I (mfotl_of_tra β)"

definition "ooosat σ v i α = MFOTL.sat σ v i (mfotl_of_tra α)"

(* compute minimal watermark
    either the wm_pred (length of complete trace) or wm_pred minus right bound of until
    oootrace ⇒ formula ⇒ nat*)
primrec wm where
  "wm π (Pred _ _) = wm_pred π"
| "wm π (Eq _ _) = wm_pred π"
| "wm π (Union α β) = min (wm π α) (wm π β)"
| "wm π (Join α β) = min (wm π α) (wm π β)"
| "wm π (AntiJoin α β) = min (wm π α) (wm π β)"
| "wm π (Exists α) = wm π α"
| "wm π (Since α I β) = min (wm π α) (wm π β)"
| "wm π (Until α I β) = (if wm_pred π = 0 then 0 else
    Inf ({i. ∃τ1. oooτ π i = Some τ1 ∧ 
  (∀k τ2. k < wm_pred π ∧ k ≤ min (wm π α) (wm π β) ∧
   oooτ π k = Some τ2 ⟶ τ1 + right I ≥ τ2)}))"

(* for a tp  below the length of the complete prefix the oooτ yields a result *)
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

(* if the ts for i and for j is defined and i ≤ j it follows that (ts for i) ≤ (ts for j)  *)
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

(* the watermark for a formula is less or equal to the length of the complete trace
   since wm is either wm_pred or wm_pred-until_future_reach *)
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

(* is the valuation satisfied for a given oootrace, environment, timepoint and formula?*)
primrec ooomon :: "(MFOTL.name × 'a list) oootrace ⇒ 'a MFOTL.env ⇒ nat ⇒ 'a tra ⇒ bool" where
  "ooomon π v i (Pred r ts) = ((r, map (MFOTL.eval_trm v) ts) ∈ oooΓ π i)"
| "ooomon π v i (Eq t1 t2) = (oooτ π i ≠ None ∧ MFOTL.eval_trm v t1 = MFOTL.eval_trm v t2)"
| "ooomon π v i (Union α β) = (ooomon π v i α ∨ ooomon π v i β)"
| "ooomon π v i (Join α β) = (ooomon π v i α ∧ ooomon π v i β)"
| "ooomon π v i (AntiJoin α β) = (ooomon π v i α ∧ ¬ ooomon π v i β ∧ wm π β > i)"
| "ooomon π v i (Exists α) = (∃z. ooomon π (z # v) i α)"
| "ooomon π v i (Since α I β) = (∃j≤i. 
(∀τ τ'. ooolower π i ≤ τ ⟶ enat τ ≤ oooupper π i ⟶ ooolower π j ≤ τ' ⟶ enat τ' ≤ oooupper π j ⟶ mem(τ - τ') I) ∧
 ooomon π v j β ∧ (∀k ∈ {j <.. i}. ooomon π v k α))"
| "ooomon π v i (Until α I β) = (∃j≥i. 
(∀τ τ'. ooolower π i ≤ τ ⟶ enat τ ≤ oooupper π i ⟶ ooolower π j ≤ τ' ⟶ enat τ' ≤ oooupper π j ⟶ mem(τ' - τ) I) ∧
 ooomon π v j β ∧ (∀k ∈ {i ..< j}. ooomon π v k α))"

definition "oooverdicts π α = {(v, i). ooomon π v i α}"

lemma fst_fill_nth: "i < length xs ⟹ fst (fill z xs ! i) = fst (xs ! i)"
  by (induct z xs arbitrary: i rule: fill.induct)
    (auto simp: nth_Cons')


(* 
   i: timepoint
   x: event
   σ: trace
   π: oootrace

   if event x is member of i and π is a prefix of σ then x in the table i of the trace
 *)
lemma oooΓ_oooembed: "x ∈ oooΓ π i ⟹ oooembed π σ ⟹ x ∈ Γ σ i"
  unfolding oooembed_def oooΓ_def
  by (auto split: if_splits)

(* if tp in the complete oootrace prefix, 
   x in the trace, oootrace is prefix of trace 
   then x is also a member in the oootrace and hence oooΓ is true *)
lemma wm_pred_oooembed_oooΓ: "i < wm_pred π ⟹ x ∈ Γ σ i ⟹ oooembed π σ ⟹ x ∈ oooΓ π i"
  unfolding oooembed_def oooΓ_def
  by (auto split: if_splits)

lemma nth_fill_keep: "i < length xs ⟹ snd (xs ! i) = Some t ⟹ fill z xs ! i = (fst (xs ! i), t)"
  by (induct z xs arbitrary: i rule: fill.induct) (auto simp: nth_Cons')

(* if the ts for tp i is defined
   oootrace is a prefix of trace
   then the of τ on the trace is equivalent to oooτ 
*)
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

lemma le_wm_ooomon_ooosat:
  "oooembed π σ ⟹ i < wm π α ⟹ ooomon π v i α = ooosat σ v i α"
proof (induct α arbitrary: i v)
  case (Since α I β)
  show ?case
    unfolding ooosat_def sat_And ooomon.simps wm.simps sat.simps mfotl_of_tra.simps
  proof (intro ex_cong, goal_cases eq)
    case (eq j)
    with Since(4)
    have "i < wm_pred π" "j < wm_pred π" "i < wm π α" "i < wm π β" "j < wm π α" "j < wm π β"
      unfolding wm.simps
      by (auto elim!: order.strict_trans2 order.strict_trans1 intro: wm_wm_pred)
    with Since(1-3) show ?case
      by(auto simp: ooosat_def ooolower_le_τ  oooupper_ge_τ oooτ_Some_eq_ooolower oooτ_Some_eq_oooupper oooτ_oooembed dest!: nonzero_wm_pred_oooτ)
  qed
next
  case (Until α I β)
  show ?case
    unfolding ooosat_def sat_And ooomon.simps wm.simps sat.simps mfotl_of_tra.simps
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
        apply (metis τ_mono enat_flip oooτ_oooembed ooolower_le_τ oooupper_ge_τ)
        apply (meson add_increasing2 atLeastLessThan_iff enat_flip enat_ord_simps(1) less_imp_le_nat nle_le ooolower_le_τ oooupper_ge_τ order_less_le_trans zero_le)
        apply (metis (no_types, lifting) τ_mono enat_flip nonzero_wm_pred_oooτ oooτ_oooembed order_less_le_trans wm_wm_pred)
        apply (metis (no_types, lifting) τ_mono enat_flip nonzero_wm_pred_oooτ oooτ_oooembed order_less_le_trans wm_wm_pred)
        apply (metis τ_mono enat_flip oooτ_oooembed)
        by (metis (no_types, lifting) τ_mono enat_flip eq nonzero_wm_pred_oooτ oooτ_oooembed order_less_le_trans wm_wm_pred)
    next
      case (Some τ2)
      with * Until(1-3) τ1 eq show ?thesis
        unfolding ooosat_def
        apply(auto simp add: oooτ_Some_eq_oooupper oooτ_Some_eq_ooolower oooτ_oooembed enat_flip oooτ_Some_mono)
       apply (metis (no_types, opaque_lifting) atLeastLessThan_iff order.strict_trans oooτ_oooembed)
        apply (metis (no_types, opaque_lifting) atLeastLessThan_iff order.strict_trans oooτ_oooembed)
        done
    qed
  qed
qed (auto simp: ooosat_def sat_And oooΓ_oooembed oooτ_oooembed
  wm_pred_oooembed_oooΓ nonzero_wm_pred_oooτ split: if_splits cong: if_cong)

  
lemma ooomon_sound: "ooomon π v i α ⟹ oooembed π σ ⟹ ooosat σ v i α"
  by(induct α arbitrary: v i)
    (auto simp: ooosat_def sat_And oooΓ_oooembed oooτ_oooembed le_wm_ooomon_ooosat ooolower_le_τ oooupper_ge_τ)

(* 
 oootail of the oootrace is either drop complete or if empty incomplete

   invar :: 0 ⇒ os ⇒ oootace ⇒ bool   

   inductive invar_aux :: ts ⇒ obs_seq ⇒ oootrace ⇒ bool
                 "invar l [(l,inf)] empty_trace"
                  invar u os (tail σ) ⇒ oooτ 0 σ = None    ⇒ "invar l [(l,u) # os] σ"
   invar os (tail σ) ⇒ oooτ 0 σ = Some ts ⇒ "invar ts [(ts) # os]  σ"


  pred invar::obs_seq ⇒ oootrace ⇒ bool
  invar os σ ⇒ obs_seq.assoc_interval os t = (ooolower σ t, oooupper σ t)  

  invar os σ ⇒ invar (add_tp_ts os (tp,ts)) (extend (tp,ts) σ)
*)

type_synonym ts = "nat" 

fun tail :: "'a list ⇒ 'a list" where "tail [] = []" | "tail (x#xs) = xs"

lift_definition oootail :: "'a oootrace ⇒ 'a oootrace" is
  "λ(complete, incomplete). if length complete > 0 then (tail complete, incomplete) 
                            else if length incomplete > 0 then (complete, tail incomplete) 
                                 else (complete, incomplete)"
  apply(auto split: if_splits)
  using sorted_wrt.elims(2) apply fastforce
  subgoal for complete 
    by (metis last_ConsR tail.elims)
  subgoal for complete incomplete
    by (smt (verit) append_Cons list.simps(9) sorted_wrt.simps(2) tail.elims)
  subgoal for complete
    by (smt (verit) filter.simps(2) sorted_wrt.elims(2) sorted_wrt_map tail.elims tail.simps(1) tail.simps(2))
  done

definition is_empty_obs_seq :: "obs_seq ⇒ bool" where "is_empty_obs_seq os = (os = [InfInterval(0,0)])"
lift_definition is_empty_oootrace :: "'a oootrace ⇒ bool" is
  "λ(complete, incomplete). (length complete = 0 ∧ (∀τ ∈ snd ` set incomplete. τ = None))".

lift_definition empty_obs_seq :: "obs_seq" is "[InfInterval(0,0)]".
lift_definition empty_oootrace :: "'a oootrace" is "([],[])" by auto

(*lift_definition ooolast_tp_with_known_ts :: "'a oootrace ⇒ nat option" is
 "λ(complete, incomplete). let T = snd ` set complete ∪ Option.these (snd ` set incomplete) 
   in (if T={} then None else Some (Max T))".*)

lift_definition ooolast_tp_with_known_ts :: "'a oootrace ⇒ nat option" is
 "λ(complete, incomplete). let T = {0 ..< length complete} ∪
  (λi. i + length complete) ` {i ∈ {0 ..< length incomplete}. snd (incomplete ! i) ≠ None}
   in (if T={} then None else Some (Max T))".

inductive invar_obs_seq_aux :: "tp ⇒ ts ⇒ obs_seq ⇒ 'a oootrace ⇒ bool" where
  empty:    "ooolast_tp_with_known_ts σ = None
                   ⟹ invar_obs_seq_aux 0 0 [InfInterval(0,0)] σ"
| last:     "ooolast_tp_with_known_ts σ = Some x 
                   ⟹ invar_obs_seq_aux (Suc x) l [InfInterval(Suc x,l)] σ"
| literal:  "lb≥ts ⟹ invar_obs_seq_aux (Suc x) ts obs σ ⟹ oooτ σ x = Some ts
                   ⟹ invar_obs_seq_aux x lb (Literal(x,ts)#obs) σ"
| interval: " lb=l ⟹ invar_obs_seq_aux (Suc (Suc y)) u obs σ ⟹ (∀z ∈ {x .. y}. oooτ σ z = None)
                  ⟹ invar_obs_seq_aux x lb (Interval(x,y,l,u)#Literal(Suc y, u)#obs) σ"

abbreviation invar_obs_seq :: "obs_seq ⇒ 'a oootrace ⇒ bool" where
  "invar_obs_seq obs σ ≡ invar_obs_seq_aux 0 0 obs σ"

fun returnIntervals_to_pair :: "ts ⇒ ReturnIntervals ⇒ (nat × enat)" where
  "returnIntervals_to_pair lb x = (case x of ReturnEmpty ⇒ (lb, ∞) 
      | ReturnLiteral(ts) ⇒ (ts, enat ts)
      | ReturnInterval(a,b) ⇒ (a, enat b))"

lemma ooolower_empty_oootrace: "is_empty_oootrace σ ⟹ ooolower σ tp = 0"
  unfolding ooolower_def Option.these_def
  apply(transfer)
  apply(auto simp: image_iff)
  apply (smt (verit, best) Collect_empty_eq Max.singleton image_empty not_None_eq not_less0)
  by (smt (verit, ccfv_SIG) Collect_empty_eq Max_singleton option.discI setcompr_eq_image)

lemma oooupper_empty_oootrace: "is_empty_oootrace σ ⟹ oooupper σ tp = ∞"
  unfolding oooupper_def Option.these_def
  apply(transfer)
  apply(auto simp: image_iff)
  by (smt (verit, ccfv_SIG) Min_singleton empty_Collect_eq image_empty not_Some_eq)

lemma empty_obs_seq_0_inf: "obs_seqs_look_up_ts tp empty_obs_seq = ReturnEmpty"
  apply(auto) by (simp add: empty_obs_seq.rep_eq)


lemma ooolower_too_large: "ooolength σ ≤ tp ⟹ ooolower σ (ooolength σ) = ooolower σ tp"
  unfolding ooolower_def Option.these_def
  apply(transfer)
  apply(auto simp add: Let_def)
  apply(erule notE)
   apply(rule arg_cong[where f=Max])
   apply(auto)[]
  apply(rule arg_cong[where f=Max])
   apply(auto)[]
  done

lemma oooupper_too_large: "ooolength σ ≤ tp ⟹ 0 < ooolength σ ⟹ oooupper σ tp = ∞"
  unfolding oooupper_def Option.these_def
  apply(transfer)
  by (metis (no_types, lifting) Min_singleton empty_Collect_eq empty_iff image_empty leD le_trans)

lemma ooolength_zero_implies_oooupper_inf: "ooolength σ = 0 ⟹ oooupper σ tp = ∞"
  unfolding ooolength_def oooupper_def Option.these_def
  apply(transfer)
  apply(auto)
  done

lemma ooolength_zero_implies_ooolower_zero: "ooolength σ = 0 ⟹ ooolower σ tp = 0"
  unfolding ooolength_def ooolower_def Option.these_def
  apply(transfer)
  apply(auto)
  apply (smt (verit, best) Max.singleton empty_Collect_eq imageE image_empty less_nat_zero_code option.distinct(1))
  apply (smt (verit) Max_singleton empty_Collect_eq image_empty image_iff option.distinct(1))
  done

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

lemma x: "ooolast_tp_with_known_ts σ = None ⟹ oooτ σ tp = None"
  by (metis infinity_ne_i0 not_Some_eq oooτ_Some_eq_ooolower oooτ_Some_eq_oooupper ooolast_None_ooolower_zero ooolast_None_oooupper_inf zero_enat_def)

lemma oooupper_with_in_bounds_tp_is_last_known: "ooolast_tp_with_known_ts σ = Some x
     ⟹ oooτ σ x = Some ts ⟹ oooupper σ x = ts" by (auto simp add: oooτ_Some_eq_oooupper)

lemma ooolower_with_in_bounds_tp_is_last_known: "ooolast_tp_with_known_ts σ = Some x
     ⟹ oooτ σ x = Some ts ⟹ ooolower σ x = ts" by (auto simp add: oooτ_Some_eq_ooolower)

lemma oooτ_with_tp_larger_ooolast: "ooolast_tp_with_known_ts σ = Some x ⟹ 
Suc x ≤ tp ⟹ oooτ σ tp = None"
  apply(transfer)
  apply(auto simp add: Suc_le_eq Let_def Option.these_def image_iff sorted_append split: if_splits)
  using atLeast0LessThan apply blast
  using atLeast0LessThan apply auto[1]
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

lemma simplified_ooolower_with_out_of_bounds_tp_is_last_known: "xb + length completed < tp ⟹ xa ≤ tp ⟹
    length completed ≤ xa ⟹ xb < length incomplete ⟹ xa - length completed < length incomplete ⟹
    snd (incomplete ! xb) = Some ts ⟹ Some tsa = snd (incomplete ! (xa - length completed)) ⟹
    sorted (map (the ∘ snd) (filter (λx. ∃y. snd x = Some y) incomplete)) ⟹
    xa ∈ (λx. x + length completed) ` {i. i < length incomplete ∧ (∃y. snd (incomplete ! i) = Some y)}"
  apply(transfer)
  by (smt (verit) image_iff le_add_diff_inverse2 mem_Collect_eq)

lemma sorted_nth_mono_options: "sorted (map (the ∘ snd) (filter (λx. ∃y. snd x = Some y) xs)) ⟹ i ≤ j ⟹ j < length xs 
  ⟹ snd (xs ! i) = Some tsa ⟹ snd (xs ! j) = Some tsb ⟹ tsa ≤ tsb"
  by (smt (verit, ccfv_threshold) comp_def filter_reindex length_map nth_map option.sel order_le_less_trans reindex_le_length reindex_mono sorted_iff_nth_mono)

lemma ooolower_with_out_of_bounds_tp_is_last_known: "ooolast_tp_with_known_ts σ = Some x ⟹ Suc x ≤ tp 
     ⟹ oooτ σ x = Some ts ⟹ ooolower σ tp = ts"
  unfolding ooolower_def Option.these_def
  apply(transfer)
  apply(auto simp add: Let_def Suc_le_eq oooτ_Some_eq_ooolower Max_eq_iff image_iff split: if_splits)
  using nat_less_le apply fastforce
               apply (smt (verit) length_map less_zeroE list.size(3) map_nth nth_map nth_mem option.discI option.sel set_upt sorted_nth_mono)
  using nat_less_le apply auto[2]
            apply (smt (verit, ccfv_threshold) Nat.add_0_right Nat.add_diff_assoc Nat.add_diff_assoc2 add_is_0 diff_self_eq_0 less_or_eq_imp_le nat_less_le option.discI option.sel)
           apply (smt (verit) diff_add_inverse2 ex_least_nat_le less_nat_zero_code less_or_eq_imp_le option.discI option.sel trans_less_add2)
          apply (metis (no_types, lifting) UnI1 atLeast0LessThan le_neq_implies_less lessThan_iff order_refl sorted_append sorted_map sorted_wrt_nth_less)
         apply (metis atLeast0LessThan le_neq_implies_less lessThan_iff sorted_map sorted_wrt_iff_nth_less verit_comp_simplify1(2))
        apply (metis (mono_tags, lifting) UnI1 atLeast0LessThan lessThan_iff nless_le order_refl sorted_append sorted_map sorted_wrt_iff_nth_less)
       apply (metis (mono_tags, lifting) Un_iff image_iff mem_Collect_eq not_add_less2 order_le_less_trans)
      apply (metis (mono_tags, lifting) UnCI image_iff mem_Collect_eq not_add_less2 order_le_less_trans)   
  subgoal for complete incomplete tp ts index_complete index_incomplete
    apply(simp add: sorted_append)
    apply(drule bspec) 
     apply(auto)
    by (metis (no_types, opaque_lifting) nth_mem option.sel split_pairs)
  using ‹⋀tsa tpa index_incomplete index_complete incomplete complete.  ⟦index_incomplete + length complete < tpa; ∀a∈{0..<length complete} ∪ (λx. x + length complete) ` {i. i < length incomplete ∧ (∃y. snd (incomplete ! i) = Some y)}. a ≤ index_incomplete + length complete; sorted (map snd complete @ map (the ∘ snd) (filter (λx. ∃y. snd x = Some y) incomplete)); last incomplete ≠ ({}, None); index_complete < length complete; index_incomplete < length incomplete; snd (incomplete ! index_incomplete) = Some tsa; complete ≠ []; incomplete ≠ []⟧ ⟹ snd (complete ! index_complete) ≤ tsa› atLeastLessThan0 apply fastforce
  subgoal for complete incomplete tp ts xa tsa xb
    apply(simp add: sorted_append)
    apply(drule bspec[where x="xa"])
     apply(auto)[]
     apply (smt (verit, del_insts) image_iff le_add_diff_inverse2 linorder_not_less mem_Collect_eq)
    apply(simp add: sorted_append not_less le_diff_conv[symmetric])
    apply(auto)[]
    by (metis (mono_tags, lifting) option.sel sorted_nth_mono_options)
  subgoal for complete incomplete tp ts xa tsa xb index tsb   
    apply(simp add: sorted_append not_less le_diff_conv[symmetric])
    apply(drule bspec[where x="xa"])
     apply(auto)[]
    using simplified_ooolower_with_out_of_bounds_tp_is_last_known apply blast
    by (metis (mono_tags, lifting) option.sel sorted_nth_mono_options)
  done


lemma ooolast_ts_eq_oooupper: "ooolast_tp_with_known_ts σ = Some x ⟹ 
    oooτ σ x = Some ts ⟹ the_enat (oooupper σ x) = ts"
  unfolding oooupper_def oooτ_def Option.these_def
  apply(transfer)
  apply(auto)
  subgoal for complete tp ts
    apply(simp add: Let_def image_iff split: if_splits)
    apply(cases "(Min (insert ∞ (enat ` the ` {x. (∃xa≥tp.  xa < length complete ∧ x = Some (snd (complete ! xa))) ∧ (∃y. x = Some y)})))")
     apply(simp)
     apply(subst (asm) Min_eq_iff)
       apply(rule finite_subset[where B="insert ∞ (enat ` snd ` set complete)"])
        apply(auto)[4]
     apply(drule spec[where x="Some (snd (complete ! tp))"])
     apply(auto)[]
      apply(drule spec[where x="tp"])
      apply(auto)[]
     apply(drule bspec[where x="tp"])
      apply(auto)[]
    using Orderings.order_eq_iff sorted_nth_mono apply fastforce
    apply(simp)
    apply(subst (asm) Min_eq_iff)
      apply(rule finite_subset[where B="insert ∞ (enat ` snd ` set complete)"])
       apply(auto)
    done
  subgoal for complete incomplete tp ts
    apply(simp add: Let_def image_iff sorted_append)
    apply(auto)
    apply(cases "(Min (insert ∞ (enat ` the ` {x. ((∃xa∈{x. tp ≤ x ∧ x < length complete + length incomplete} ∩
                        {x. x < length complete}. x = Some (snd (complete ! xa))) ∨
                  (∃xa∈{x. tp ≤ x ∧ x < length complete + length incomplete} ∩
                        {x. ¬ x < length complete} ∩ {x. x - length complete < length incomplete}.  x = snd (incomplete ! (xa - length complete))) ∨
                  (∃x≥tp. x < length complete + length incomplete ∧   ¬ x < length complete ∧ ¬ x - length complete < length incomplete) ∧ x = None) ∧  (∃y. x = Some y)})))")
     apply(simp)
     apply(subst (asm) Min_eq_iff)
       apply(auto)[2]
     apply(auto simp: not_less)
      apply (smt (verit) IntI Nat.add_0_right le_antisym length_greater_0_conv length_map less_or_eq_imp_le list.size(3) mem_Collect_eq nat_add_left_cancel_less nth_map option.sel order_le_less_trans sorted_nth_mono)
    subgoal for tsa index
      apply (cases "tp < length complete"; simp add: Let_def split: if_splits)
       apply(subst (asm) Max_eq_iff)
         apply auto[2]
       apply (metis (mono_tags, lifting) UnCI image_eqI mem_Collect_eq not_add_less2 order_le_less_trans)
      apply(simp add: not_less)
      apply(subst (asm) Max_eq_iff)
        apply(auto)[2]
      apply(drule spec[where x="Some ts"])
      apply(drule conjunct2)
      apply(drule bspec[where x="index"])
       apply(auto)[]
              apply (metis (mono_tags, lifting) Collect_conj_eq le_refl mem_Collect_eq order_le_less_trans)
             apply (smt (verit, ccfv_threshold) image_eqI le_add_diff_inverse2 le_eq_less_or_eq mem_Collect_eq order_le_less_trans)
            apply (metis (mono_tags, lifting) Int_Collect le_refl mem_Collect_eq order_le_less_trans)
           apply (smt (verit, del_insts) Nat.add_diff_assoc2 diff_add_inverse2 image_eqI mem_Collect_eq nat_less_le not_None_eq order_le_less_trans)
          apply (metis (mono_tags, lifting) Int_Collect le_refl mem_Collect_eq order_le_less_trans)
         apply (smt (verit, del_insts) Nat.add_diff_assoc2 diff_add_inverse2 image_iff le_trans mem_Collect_eq)
        apply (metis (mono_tags, lifting) Int_Collect le_refl mem_Collect_eq order_le_less_trans)
       apply (smt (verit, ccfv_threshold) Nat.add_diff_assoc2 diff_add_inverse2 image_iff le_trans mem_Collect_eq)
      apply (metis Orderings.order_eq_iff option.sel)
      done
    apply(subst (asm) Min_eq_iff)
      apply(auto)[2]
    apply(simp add: Let_def not_less split: if_splits)
     apply (smt (verit, del_insts) Int_Collect mem_Collect_eq nat_le_iff_add not_Some_eq order_less_le_trans verit_comp_simplify1(2))
    apply(subst (asm) Max_eq_iff)
      apply(auto)[2]
    apply(drule spec[where x="Some ts"])
    apply(drule conjunct2)
    apply(drule bspec[where x="tp"])
    using Nat.le_imp_diff_is_add apply blast
    apply (smt (verit) Int_Collect le_add_diff_inverse mem_Collect_eq nat_add_left_cancel_less not_None_eq)
    done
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

(*************************************** 
lemma out_of_bounds_ooolower_is_le: " oooτ σ x = Some ts ⟹
    x ≤ tp ⟹ ts ≤ ooolower σ tp"
  unfolding ooolower_def Option.these_def
  apply(transfer)
  apply(auto simp add: Let_def Suc_le_eq oooτ_Some_eq_ooolower Max_eq_iff image_iff split: if_splits)
  subgoal for complete index tp
    apply(cases "Max (insert 0 (the ` {x. (∃xa. (xa < length complete ⟶ xa ≤ tp ∧ x = Some (snd (complete ! xa))) ∧ (xa < length complete ∨ xa ≤ tp ∧ x = None)) ∧ (∃y. x = Some y)}))")
     apply(auto)
     apply(subst (asm) Max_eq_iff)
    apply(rule finite_subset[where A="(insert 0 (the ` {x. (∃xa. (xa < length complete ⟶ xa ≤ tp ∧ x = Some (snd (complete ! xa))) ∧  (xa < length complete ∨ xa ≤ tp ∧ x = None)) ∧ (∃y. x = Some y)}))"])
     apply(auto)
    sorry

  subgoal for complete incomplete index tp
    sorry

  subgoal for complete incomplete index ts tp
    apply(auto simp: not_less)
    sorry
 oops

lemma tps_mono: "i < j ⟹ oooupper σ i ≠ ∞ ⟹ the_enat (oooupper σ i) ≤ ooolower σ j"
  unfolding oooupper_def ooolower_def
  apply(transfer)
  apply(auto simp: Let_def Option.these_def not_le split: if_split)
  subgoal for lower upper complete
    apply(simp add: not_less)
    apply(cases "(Min (insert ∞ (enat ` the `  {x ∈ (λx. Some (snd (complete ! x))) ` {x. lower ≤ x ∧ x < length complete}.  ∃y. x = Some y})))")
     apply(auto)[]
     apply(subst (asm) Min_eq_iff)
       apply(auto)
    apply(drule spec[where x="Some (snd (complete ! lower))"])
    apply (smt (verit, del_insts) Int_def dual_order.strict_trans2 image_iff linorder_not_less mem_Collect_eq nat_le_linear)
    done
  
  subgoal for lower upper complete incomplete ts
    apply(auto simp: not_less sorted_append)
    sorry
  oops
***************************************)

lemma last_case_ooolower_out_of_bounds_eq_oooupper_in_bounds: "ooolast_tp_with_known_ts σ = Some x ⟹ Suc x ≤ tp  ⟹
the_enat (oooupper σ x) = ooolower σ tp"
  apply(transfer)
  using ooolast_some_implies_oooτ_some ooolast_ts_eq_oooupper ooolower_with_out_of_bounds_tp_is_last_known by blast

lemma last_case_upper_out_of_bounds: "
ooolast_tp_with_known_ts σ = Some x ⟹ Suc x ≤ tp ⟹ ∞ = oooupper σ tp"
  unfolding oooupper_def
  apply(auto simp add: oooτ_with_tp_larger_ooolast Suc_le_eq Option.these_def Min_eq_iff image_iff)
  by (smt (verit, del_insts) Collect_empty_eq Min_singleton image_is_empty option.discI)

lemma obs_seq_look_up_ts_eqiv_ooolower_oooupper:
  "invar_obs_seq_aux x l os σ ⟹ tp ≥ x ⟹ l = (if x=0 then 0 else the_enat (oooupper σ (x-1))) ⟹
returnIntervals_to_pair l (obs_seqs_look_up_ts tp os) = (ooolower σ tp, oooupper σ tp)"
proof(induction x l os σ arbitrary: tp rule: invar_obs_seq_aux.induct)
  case (empty σ)
  then show ?case 
    by (auto simp add: ooolast_None_ooolower_zero 
                       ooolast_None_oooupper_inf)
next
  case (last σ x l)
  then show ?case
    by (auto simp: last_case_upper_out_of_bounds 
                   last_case_ooolower_out_of_bounds_eq_oooupper_in_bounds)
next
  case (literal lb ts x obs σ)
  then show ?case 
    apply(auto simp add: oooτ_Some_eq_ooolower oooτ_Some_eq_oooupper  Suc_le_eq split: ReturnIntervals.splits)
    apply (metis (no_types, lifting) Pair_inject ReturnIntervals.simps(9))
    apply (metis (mono_tags) ReturnIntervals.simps(9) snd_conv)
    apply (metis (mono_tags, lifting) Pair_inject ReturnIntervals.simps(9)  nat_less_le)
    apply (metis (no_types, lifting) Pair_inject ReturnIntervals.simps(9) le_neq_implies_less)
    using less_eq_Suc_le apply fastforce
    apply (metis (mono_tags) ReturnIntervals.simps(10) old.prod.case snd_conv)
    apply (metis (mono_tags) Pair_inject ReturnIntervals.simps(10) nat_less_le old.prod.case)
    apply (metis (mono_tags) ReturnIntervals.simps(10) le_neq_implies_less old.prod.case snd_conv)
    using less_eq_Suc_le apply fastforce
    using less_eq_Suc_le apply fastforce
   (* subgoal
      apply(transfer)
      apply(drule meta_spec[where x="tp"])
      apply(auto simp: oooupper_def ooolower_def)
      apply (rule antisym[rotated])
      apply(simp add: Let_def oooτ_def ooolength_def split: if_splits)
       apply(auto simp: Option.these_def)
    *)
      by (metis (mono_tags) ReturnIntervals.simps(11) le_neq_implies_less snd_conv)
  next
  case (interval lb l y u obs σ x)
  then show ?case 
    apply(auto simp add: Suc_le_eq oooτ_with_tp_larger_ooolast)
   
    oops  
qed
  
end