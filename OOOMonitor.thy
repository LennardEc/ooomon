
chapter \<open>Out-of-Order Monitor\<close>

theory OOOMonitor
  imports "MFOTL_Monitor.MFOTL" "List-Index.List_Index" "ObservationSequence"
begin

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
lift_definition ooolength_complete :: "'a oootrace \<Rightarrow> nat" is
  "\<lambda>(complete, _). length complete" .
lift_definition ooolength_incomplete :: "'a oootrace \<Rightarrow> nat" is
  "\<lambda>(_, incomplete). length incomplete" .

lemma sorted_last_greatest: "sorted xs \<Longrightarrow> last xs \<le> x \<Longrightarrow> a \<in> set xs \<Longrightarrow> a \<le> x"
  by (induct xs arbitrary: x)
    (fastforce split: if_splits dest: last_in_set)+

fun fill where
  "fill i [] = []"
| "fill i ((X, Some j) # xs) = (X, j) # fill j xs"
| "fill i ((X, None) # xs) = (X, i) # fill i xs"

lemma length_fill[simp]: "length (fill i xs) = length xs"
  by (induct i xs rule: fill.induct) auto

lemma set_fill_le: "set (fill i xs) \<subseteq> fst ` set xs \<times> insert i (Option.these (snd ` set xs))"
  by (induct i xs rule: fill.induct) auto

lemma sorted_fill: "sorted (i # map (the o snd) (filter (\<lambda>x. snd x \<noteq> None) xs)) \<Longrightarrow>
  sorted (map snd (fill i xs))"
  apply (induct i xs rule: fill.induct)
    apply (auto split: if_splits)
   apply (smt (verit) empty_iff fill.elims insert_iff less_le_trans list.map(2) list.set(1) list.set(2) nle_le not_less option.sel set_zip_rightD snd_conv sorted_simps(2) zip_map_fst_snd)+
  done

lemma last_filter: "P (last xs) \<Longrightarrow> last (filter P xs) = last xs"
  by (induct xs) (auto simp add: filter_empty_conv)

lift_definition complete :: "'a oootrace \<Rightarrow> 'a trace" is "\<lambda>(complete, incomplete).
  if complete = [] \<and> incomplete = []
  then smap (\<lambda>i. ({}, i)) nats
  else let i = if complete = [] then 0 else snd (last complete);
           J = Option.these (set (map snd incomplete));
           j = Max (insert i J) in
    complete @- fill i incomplete @- smap (\<lambda>i. ({}, i)) (fromN j)"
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
definition ooo\<Gamma> :: "'a oootrace \<Rightarrow> nat \<Rightarrow> 'a set" where
   "ooo\<Gamma> \<pi> i = \<Gamma> (complete \<pi>) i"

fun isInInterval :: "(nat \<times> nat) \<Rightarrow> nat \<Rightarrow> bool" where
  "isInInterval tup alpha_ts = (if alpha_ts \<ge> (fst tup) \<and> alpha_ts \<le> (snd tup) then True else False)"

(* get timestamp *)
lift_definition ooo\<tau> :: "'a oootrace \<Rightarrow> nat \<Rightarrow> nat option" is
   "\<lambda>(complete, incomplete) i.
    let w = length complete in
    if i < w then Some (snd (complete ! i)) else
    let j = i - w in
    if j < length incomplete then snd (incomplete ! j)
    else None" .


definition embed :: "nat \<Rightarrow> 'a trace \<Rightarrow> 'a trace \<Rightarrow> bool" where
"embed wm s1 s2 = (\<forall>i. \<tau> s1 i = \<tau> s2 i \<and> (if i < wm then \<Gamma> s1 i = \<Gamma> s2 i else \<Gamma> s1 i \<subseteq> \<Gamma> s2 i))"

(* oootrace can be embeded into trace *)
definition oooembed :: "'a oootrace \<Rightarrow> 'a trace \<Rightarrow> bool" where
"oooembed \<pi> \<sigma> = (\<forall>i. (case ooo\<tau> \<pi> i of None \<Rightarrow> True | Some t \<Rightarrow> t = \<tau> \<sigma> i) \<and> (if i < wm_pred \<pi> then ooo\<Gamma> \<pi> i = \<Gamma> \<sigma> i else ooo\<Gamma> \<pi> i \<subseteq> \<Gamma> \<sigma> i))"

(*definition ooooooembed :: "'a oootrace \<Rightarrow> 'a oootrace \<Rightarrow> bool" where
  "ooooooembed \<pi> \<sigma> = (wm_pred \<pi> \<le> wm_pred \<sigma> \<and> oooembed \<pi> (complete \<sigma>))"*)

(* get lower timestamp *)
definition ooolower :: "'a oootrace \<Rightarrow> nat \<Rightarrow> nat" where
"ooolower trace tp = Max (insert 0 (Option.these (ooo\<tau> trace ` {x. x \<le> tp})))"

(* get upper timestamp *)
definition oooupper :: "'a oootrace \<Rightarrow> nat \<Rightarrow> enat" where
"oooupper trace tp = Min (insert \<infinity> (enat ` (Option.these (ooo\<tau> trace ` {x. x \<ge> tp \<and> x < ooolength trace }))))"

(* quantify the interval for any time point*)
definition oooTsInterval :: "'a oootrace \<Rightarrow> nat \<Rightarrow> (nat \<times> enat)" where
 "oooTsInterval trace tp = (ooolower trace tp, oooupper trace tp)"

datatype (discs_sels) 'a tra = Pred MFOTL.name "'a MFOTL.trm list" | Eq "'a MFOTL.trm" "'a MFOTL.trm"
  | Union "'a tra" "'a tra"
  | Join "'a tra" "'a tra"
  | AntiJoin "'a tra" "'a tra"
  | Exists "'a tra"
  | Since "'a tra" \<I> "'a tra"
  | Until "'a tra" \<I> "'a tra"

fun mfotl_of_tra where
  "mfotl_of_tra (Pred r ts) = MFOTL.Pred r ts"
| "mfotl_of_tra (Eq t1 t2) = MFOTL.Eq t1 t2"
| "mfotl_of_tra (Union \<alpha> \<beta>) = MFOTL.Or (mfotl_of_tra \<alpha>) (mfotl_of_tra \<beta>)"
| "mfotl_of_tra (Join \<alpha> \<beta>) = MFOTL.And (mfotl_of_tra \<alpha>) (mfotl_of_tra \<beta>)"
| "mfotl_of_tra (AntiJoin \<alpha> \<beta>) = MFOTL.And (mfotl_of_tra \<alpha>) (MFOTL.Neg (mfotl_of_tra \<beta>))"
| "mfotl_of_tra (Exists \<alpha>) = MFOTL.Exists (mfotl_of_tra \<alpha>)"
| "mfotl_of_tra (Since \<alpha> I \<beta>) = MFOTL.Since (mfotl_of_tra \<alpha>) I (mfotl_of_tra \<beta>)"
| "mfotl_of_tra (Until \<alpha> I \<beta>) = MFOTL.Until (mfotl_of_tra \<alpha>) I (mfotl_of_tra \<beta>)"

definition "ooosat \<sigma> v i \<alpha> = MFOTL.sat \<sigma> v i (mfotl_of_tra \<alpha>)"

(* compute minimal watermark
    either the wm_pred (length of complete trace) or wm_pred minus right bound of until
    oootrace \<Rightarrow> formula \<Rightarrow> nat*)
primrec wm where
  "wm \<pi> (Pred _ _) = wm_pred \<pi>"
| "wm \<pi> (Eq _ _) = wm_pred \<pi>"
| "wm \<pi> (Union \<alpha> \<beta>) = min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)"
| "wm \<pi> (Join \<alpha> \<beta>) = min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)"
| "wm \<pi> (AntiJoin \<alpha> \<beta>) = min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)"
| "wm \<pi> (Exists \<alpha>) = wm \<pi> \<alpha>"
| "wm \<pi> (Since \<alpha> I \<beta>) = min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)"
| "wm \<pi> (Until \<alpha> I \<beta>) = (if wm_pred \<pi> = 0 then 0 else
    Inf ({i. \<exists>\<tau>1. ooo\<tau> \<pi> i = Some \<tau>1 \<and> 
  (\<forall>k \<tau>2. k < wm_pred \<pi> \<and> k \<le> min (wm \<pi> \<alpha>) (wm \<pi> \<beta>) \<and>
   ooo\<tau> \<pi> k = Some \<tau>2 \<longrightarrow> \<tau>1 + right I \<ge> \<tau>2)}))"

(* for a tp  below the length of the complete prefix the ooo\<tau> yields a result *)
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

(* if the ts for i and for j is defined and i \<le> j it follows that (ts for i) \<le> (ts for j)  *)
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

(* the watermark for a formula is less or equal to the length of the complete trace
   since wm is either wm_pred or wm_pred-until_future_reach *)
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

(* is the valuation satisfied for a given oootrace, environment, timepoint and formula?*)
primrec ooomon :: "(MFOTL.name \<times> 'a list) oootrace \<Rightarrow> 'a MFOTL.env \<Rightarrow> nat \<Rightarrow> 'a tra \<Rightarrow> bool" where
  "ooomon \<pi> v i (Pred r ts) = ((r, map (MFOTL.eval_trm v) ts) \<in> ooo\<Gamma> \<pi> i)"
| "ooomon \<pi> v i (Eq t1 t2) = (ooo\<tau> \<pi> i \<noteq> None \<and> MFOTL.eval_trm v t1 = MFOTL.eval_trm v t2)"
| "ooomon \<pi> v i (Union \<alpha> \<beta>) = (ooomon \<pi> v i \<alpha> \<or> ooomon \<pi> v i \<beta>)"
| "ooomon \<pi> v i (Join \<alpha> \<beta>) = (ooomon \<pi> v i \<alpha> \<and> ooomon \<pi> v i \<beta>)"
| "ooomon \<pi> v i (AntiJoin \<alpha> \<beta>) = (ooomon \<pi> v i \<alpha> \<and> \<not> ooomon \<pi> v i \<beta> \<and> wm \<pi> \<beta> > i)"
| "ooomon \<pi> v i (Exists \<alpha>) = (\<exists>z. ooomon \<pi> (z # v) i \<alpha>)"
| "ooomon \<pi> v i (Since \<alpha> I \<beta>) = (\<exists>j\<le>i. 
(\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow> ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem(\<tau> - \<tau>') I) \<and>
 ooomon \<pi> v j \<beta> \<and> (\<forall>k \<in> {j <.. i}. ooomon \<pi> v k \<alpha>))"
| "ooomon \<pi> v i (Until \<alpha> I \<beta>) = (\<exists>j\<ge>i. 
(\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow> ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem(\<tau>' - \<tau>) I) \<and>
 ooomon \<pi> v j \<beta> \<and> (\<forall>k \<in> {i ..< j}. ooomon \<pi> v k \<alpha>))"

definition "oooverdicts \<pi> \<alpha> = {(v, i). ooomon \<pi> v i \<alpha>}"

lemma fst_fill_nth: "i < length xs \<Longrightarrow> fst (fill z xs ! i) = fst (xs ! i)"
  by (induct z xs arbitrary: i rule: fill.induct)
    (auto simp: nth_Cons')


(* 
   i: timepoint
   x: event
   \<sigma>: trace
   \<pi>: oootrace

   if event x is member of i and \<pi> is a prefix of \<sigma> then x in the table i of the trace
 *)
lemma ooo\<Gamma>_oooembed: "x \<in> ooo\<Gamma> \<pi> i \<Longrightarrow> oooembed \<pi> \<sigma> \<Longrightarrow> x \<in> \<Gamma> \<sigma> i"
  unfolding oooembed_def ooo\<Gamma>_def
  by (auto split: if_splits)

(* if tp in the complete oootrace prefix, 
   x in the trace, oootrace is prefix of trace 
   then x is also a member in the oootrace and hence ooo\<Gamma> is true *)
lemma wm_pred_oooembed_ooo\<Gamma>: "i < wm_pred \<pi> \<Longrightarrow> x \<in> \<Gamma> \<sigma> i \<Longrightarrow> oooembed \<pi> \<sigma> \<Longrightarrow> x \<in> ooo\<Gamma> \<pi> i"
  unfolding oooembed_def ooo\<Gamma>_def
  by (auto split: if_splits)

lemma nth_fill_keep: "i < length xs \<Longrightarrow> snd (xs ! i) = Some t \<Longrightarrow> fill z xs ! i = (fst (xs ! i), t)"
  by (induct z xs arbitrary: i rule: fill.induct) (auto simp: nth_Cons')

(* if the ts for tp i is defined
   oootrace is a prefix of trace
   then the of \<tau> on the trace is equivalent to ooo\<tau> 
*)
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

lemma le_wm_ooomon_ooosat:
  "oooembed \<pi> \<sigma> \<Longrightarrow> i < wm \<pi> \<alpha> \<Longrightarrow> ooomon \<pi> v i \<alpha> = ooosat \<sigma> v i \<alpha>"
proof (induct \<alpha> arbitrary: i v)
  case (Since \<alpha> I \<beta>)
  show ?case
    unfolding ooosat_def sat_And ooomon.simps wm.simps sat.simps mfotl_of_tra.simps
  proof (intro ex_cong, goal_cases eq)
    case (eq j)
    with Since(4)
    have "i < wm_pred \<pi>" "j < wm_pred \<pi>" "i < wm \<pi> \<alpha>" "i < wm \<pi> \<beta>" "j < wm \<pi> \<alpha>" "j < wm \<pi> \<beta>"
      unfolding wm.simps
      by (auto elim!: order.strict_trans2 order.strict_trans1 intro: wm_wm_pred)
    with Since(1-3) show ?case
      by(auto simp: ooosat_def ooolower_le_\<tau>  oooupper_ge_\<tau> ooo\<tau>_Some_eq_ooolower ooo\<tau>_Some_eq_oooupper ooo\<tau>_oooembed dest!: nonzero_wm_pred_ooo\<tau>)
  qed
next
  case (Until \<alpha> I \<beta>)
  show ?case
    unfolding ooosat_def sat_And ooomon.simps wm.simps sat.simps mfotl_of_tra.simps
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
        apply (metis \<tau>_mono enat_flip ooo\<tau>_oooembed ooolower_le_\<tau> oooupper_ge_\<tau>)
        apply (meson add_increasing2 atLeastLessThan_iff enat_flip enat_ord_simps(1) less_imp_le_nat nle_le ooolower_le_\<tau> oooupper_ge_\<tau> order_less_le_trans zero_le)
        apply (metis (no_types, lifting) \<tau>_mono enat_flip nonzero_wm_pred_ooo\<tau> ooo\<tau>_oooembed order_less_le_trans wm_wm_pred)
        apply (metis (no_types, lifting) \<tau>_mono enat_flip nonzero_wm_pred_ooo\<tau> ooo\<tau>_oooembed order_less_le_trans wm_wm_pred)
        apply (metis \<tau>_mono enat_flip ooo\<tau>_oooembed)
        by (metis (no_types, lifting) \<tau>_mono enat_flip eq nonzero_wm_pred_ooo\<tau> ooo\<tau>_oooembed order_less_le_trans wm_wm_pred)
    next
      case (Some \<tau>2)
      with * Until(1-3) \<tau>1 eq show ?thesis
        unfolding ooosat_def
        apply(auto simp add: ooo\<tau>_Some_eq_oooupper ooo\<tau>_Some_eq_ooolower ooo\<tau>_oooembed enat_flip ooo\<tau>_Some_mono)
       apply (metis (no_types, opaque_lifting) atLeastLessThan_iff order.strict_trans ooo\<tau>_oooembed)
        apply (metis (no_types, opaque_lifting) atLeastLessThan_iff order.strict_trans ooo\<tau>_oooembed)
        done
    qed
  qed
qed (auto simp: ooosat_def sat_And ooo\<Gamma>_oooembed ooo\<tau>_oooembed
  wm_pred_oooembed_ooo\<Gamma> nonzero_wm_pred_ooo\<tau> split: if_splits cong: if_cong)

  
lemma ooomon_sound: "ooomon \<pi> v i \<alpha> \<Longrightarrow> oooembed \<pi> \<sigma> \<Longrightarrow> ooosat \<sigma> v i \<alpha>"
  by(induct \<alpha> arbitrary: v i)
    (auto simp: ooosat_def sat_And ooo\<Gamma>_oooembed ooo\<tau>_oooembed le_wm_ooomon_ooosat ooolower_le_\<tau> oooupper_ge_\<tau>)

(* 
 oootail of the oootrace is either drop complete or if empty incomplete

   invar :: 0 \<Rightarrow> os \<Rightarrow> oootace \<Rightarrow> bool   

   inductive invar_aux :: ts \<Rightarrow> obs_seq \<Rightarrow> oootrace \<Rightarrow> bool
                 "invar l [(l,inf)] empty_trace"
                  invar u os (tail \<sigma>) \<Rightarrow> ooo\<tau> 0 \<sigma> = None    \<Rightarrow> "invar l [(l,u) # os] \<sigma>"
   invar os (tail \<sigma>) \<Rightarrow> ooo\<tau> 0 \<sigma> = Some ts \<Rightarrow> "invar ts [(ts) # os]  \<sigma>"


  pred invar::obs_seq \<Rightarrow> oootrace \<Rightarrow> bool
  invar os \<sigma> \<Rightarrow> obs_seq.assoc_interval os t = (ooolower \<sigma> t, oooupper \<sigma> t)  

  invar os \<sigma> \<Rightarrow> invar (add_tp_ts os (tp,ts)) (extend (tp,ts) \<sigma>)
*)

type_synonym ts = "nat"

lift_definition oootail :: "'a oootrace \<Rightarrow> 'a oootrace" is
  "\<lambda>(complete, incomplete). if length complete > 0 then (tl complete, incomplete) 
                            else if length incomplete > 0 then (complete, tl incomplete) 
                                 else (complete, incomplete)"
  apply(auto simp: sorted_tl map_tl last_tl split: if_splits)
  using sorted_tl apply fastforce
  by (metis (no_types, lifting) filter.simps(2) list.collapse list.sel(3) map_tl sorted_tl)

(* Empty
  ([],[])
 
  [InfInterval(0,0)]
*)

(* Single element
 ([({...}, 1)], [])

 [Literal(0,1), InfInterval(1,1)]
*)


(*
     0           1            2           3            4              5            6
([({...}, 1), ({...}, 3), ({...}, 3), ({...}, 7)], [({}, None), ({...}, None), ({}, Some 11)])

[Literal(0,1), Literal(1,3), Literal(2,3), Literal(3,7), Interval(4,5, 7,11), Literal(6,11), InfInterval(7,11)]
*)

definition is_empty_obs_seq :: "obs_seq \<Rightarrow> bool" where "is_empty_obs_seq os = (os = [InfInterval 0 0])"
lift_definition is_empty_oootrace :: "'a oootrace \<Rightarrow> bool" is
  "\<lambda>(complete, incomplete). (length complete = 0 \<and> (\<forall>\<tau> \<in> snd ` set incomplete. \<tau> = None))".

lift_definition empty_obs_seq :: "obs_seq" is "[InfInterval 0 0]".
lift_definition empty_oootrace :: "'a oootrace" is "([],[])" by auto

lift_definition ooolast_tp_with_known_ts :: "'a oootrace \<Rightarrow> nat option" is
 "\<lambda>(complete, incomplete). let T = {0 ..< length complete} \<union>
  (\<lambda>i. i + length complete) ` {i \<in> {0 ..< length incomplete}. snd (incomplete ! i) \<noteq> None}
   in (if T={} then None else Some (Max T))".

(* get lower timestamp *)
definition ooolower_pres :: "'a oootrace \<Rightarrow> nat \<Rightarrow> nat" where
"ooolower_pres trace tp = Max (insert 0 (Option.these (ooo\<tau> trace ` {x. x \<le> tp})))"

(* get upper timestamp *)
definition oooupper_pres :: "'a oootrace \<Rightarrow> nat \<Rightarrow> enat" where
"oooupper_pres trace tp = Min (insert \<infinity> (enat ` (Option.these (ooo\<tau> trace ` {x. x \<ge> tp \<and> x < ooolength trace }))))"


inductive invar_obs_seq_aux :: "tp \<Rightarrow> ts \<Rightarrow> obs_seq \<Rightarrow> 'a oootrace \<Rightarrow> bool" where
  empty:    "ooolast_tp_with_known_ts \<sigma> = None
                   \<Longrightarrow> invar_obs_seq_aux 0 0 [InfInterval 0 0] \<sigma>"
| last:     "ooolast_tp_with_known_ts \<sigma> = Some x 
                   \<Longrightarrow> invar_obs_seq_aux (Suc x) l [InfInterval (Suc x) l] \<sigma>"
| literal:  "lb\<ge>ts \<Longrightarrow> invar_obs_seq_aux (Suc x) ts obs \<sigma> \<Longrightarrow> ooo\<tau> \<sigma> x = Some ts
                   \<Longrightarrow> invar_obs_seq_aux x lb (Literal x ts # obs) \<sigma>"
| interval: " lb=l \<Longrightarrow> invar_obs_seq_aux (Suc (Suc y)) u obs \<sigma> \<Longrightarrow> (\<forall>z \<in> {x .. y}. ooo\<tau> \<sigma> z = None) \<Longrightarrow> ooo\<tau> \<sigma> (Suc y) = Some u
                  \<Longrightarrow> invar_obs_seq_aux x lb (Interval x l y u # Literal (Suc y) u # obs) \<sigma>"

abbreviation invar_obs_seq :: "obs_seq \<Rightarrow> 'a oootrace \<Rightarrow> bool" where
  "invar_obs_seq obs \<sigma> \<equiv> invar_obs_seq_aux 0 0 obs \<sigma>"

fun returnIntervals_to_pair :: "InternalIntervals \<Rightarrow> (nat \<times> enat)" where
  "returnIntervals_to_pair x = (case x of InfInterval _ lb \<Rightarrow> (lb, \<infinity>) 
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

(* to indices on a sorted data structure*)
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
  "invar_obs_seq_aux x l os \<sigma> \<Longrightarrow> tp \<ge> x \<Longrightarrow> if x=0 then l = 0 else ooo\<tau> \<sigma> (x - 1) = Some l \<Longrightarrow>
   returnIntervals_to_pair (obs_seqs_look_up_ts tp os) = (ooolower \<sigma> tp, oooupper \<sigma> tp)"
proof(induction x l os \<sigma> arbitrary: tp rule: invar_obs_seq_aux.induct)
  case (empty \<sigma>)
  then show ?case 
    by (auto simp add: ooolast_None_ooolower_zero 
                       ooolast_None_oooupper_inf)
next
  case (last \<sigma> x l)
  then show ?case
    by (auto simp: last_case_upper_out_of_bounds 
                   last_case_ooolower_out_of_bounds_eq_oooupper_in_bounds)
next
  case (literal lb ts x obs \<sigma>)
  then show ?case
    by (auto simp add: ooo\<tau>_Some_eq_ooolower ooo\<tau>_Some_eq_oooupper)
next
  case (interval lb l y u obs \<sigma> x)
  then show ?case
    using ooolower_bounded_below[of \<sigma> "if x = 0 then 0 else x - 1" l tp]
          ooolower_bounded_above[of \<sigma> "Suc y" u tp]
    by(auto simp add: ooo\<tau>_Some_eq_ooolower ooo\<tau>_Some_eq_oooupper gr0_conv_Suc split: if_splits)
qed

(*************************************** 
lemma out_of_bounds_ooolower_is_le: " ooo\<tau> \<sigma> x = Some ts \<Longrightarrow>
    x \<le> tp \<Longrightarrow> ts \<le> ooolower \<sigma> tp"
  unfolding ooolower_def Option.these_def
  apply(transfer)
  apply(auto simp add: Let_def Suc_le_eq ooo\<tau>_Some_eq_ooolower Max_eq_iff image_iff split: if_splits)
  subgoal for complete index tp
    apply(cases "Max (insert 0 (the ` {x. (\<exists>xa. (xa < length complete \<longrightarrow> xa \<le> tp \<and> x = Some (snd (complete ! xa))) \<and> (xa < length complete \<or> xa \<le> tp \<and> x = None)) \<and> (\<exists>y. x = Some y)}))")
     apply(auto)
     apply(subst (asm) Max_eq_iff)
    apply(rule finite_subset[where A="(insert 0 (the ` {x. (\<exists>xa. (xa < length complete \<longrightarrow> xa \<le> tp \<and> x = Some (snd (complete ! xa))) \<and>  (xa < length complete \<or> xa \<le> tp \<and> x = None)) \<and> (\<exists>y. x = Some y)}))"])
     apply(auto)
    sorry

  subgoal for complete incomplete index tp
    sorry

  subgoal for complete incomplete index ts tp
    apply(auto simp: not_less)
    sorry
 oops

lemma tps_mono: "i < j \<Longrightarrow> oooupper \<sigma> i \<noteq> \<infinity> \<Longrightarrow> the_enat (oooupper \<sigma> i) \<le> ooolower \<sigma> j"
  unfolding oooupper_def ooolower_def
  apply(transfer)
  apply(auto simp: Let_def Option.these_def not_le split: if_split)
  subgoal for lower upper complete
    apply(simp add: not_less)
    apply(cases "(Min (insert \<infinity> (enat ` the `  {x \<in> (\<lambda>x. Some (snd (complete ! x))) ` {x. lower \<le> x \<and> x < length complete}.  \<exists>y. x = Some y})))")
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

(** new **)
lemma ooolower_with_out_of_bounds_tp_le_last_known: "Suc x \<le> tp 
     \<Longrightarrow> ooo\<tau> \<sigma> x = Some ts \<Longrightarrow> ts \<le> ooolower \<sigma> tp"
  unfolding ooolower_def Option.these_def
  apply(transfer)
  apply(auto simp add: Let_def Suc_le_eq ooo\<tau>_Some_eq_ooolower 
        ooolower_with_out_of_bounds_tp_is_last_known Max_eq_iff image_iff split: if_splits)
  subgoal for index tp complete
    apply(simp add: not_le)
    apply(cases "Max (insert 0 (the `
           {x. (\<exists>xa. (xa < length complete \<longrightarrow>
                      xa \<le> tp \<and> x = Some (snd (complete ! xa))) \<and>
                     (xa < length complete \<or> xa \<le> tp \<and> x = None)) \<and>
               (\<exists>y. x = Some y)}))")
     apply(auto simp: Max_insert)
     apply(rule bspec[where x="index"])
      apply(auto)

    
    sorry
  oops
(** new  **)

***************************************)
  
end