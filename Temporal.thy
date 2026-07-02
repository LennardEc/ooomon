theory Temporal
  imports
    Base
begin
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
    else (let seq' = filter (\<lambda>i. i < tp) (rev (sort sequences));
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

definition SEQ :: "('a list \<Rightarrow> 'a list) \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat \<times> nat) set" where
"SEQ proj A B = 
  {(v, i, j). j \<le> i \<and> (v, j) \<in> B \<and> (\<forall>k \<in> {j + 1 ..< i + 1}. (proj v, k) \<in> A)}"

definition full_interval :: "Interval.\<I> \<Rightarrow> bool" where
  "full_interval I \<longleftrightarrow> left I = 0 \<and> right I = \<infinity>"

lemma full_interval_mem: "full_interval I \<Longrightarrow> mem x I"
  by (simp add: full_interval_def)

text \<open>Truncation-correct per-candidate qualification: the EXACT condition under which every pair of
  timestamps compatible with the windows of candidate i and anchor j is in the interval.
  The approximation between-encoding is sound but incomplete: for left I = 0 the truncated
  subtraction makes the lower constraint vacuous (the encoding still demands lo_i >= up_j), and for
  right I = infinity the qualifying trailing InfInterval contributes only its start tp to the bounded Range.\<close>
definition tp_qualifies :: "Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> tp \<Rightarrow> tp \<Rightarrow> bool" where
  "tp_qualifies I obs j i \<longleftrightarrow>
     (left I = 0 \<or> snd (approximate_ts j obs) + enat (left I) \<le> enat (fst (approximate_ts i obs))) \<and>
     snd (approximate_ts i obs) \<le> enat (fst (approximate_ts j obs)) + right I"

lemma full_interval_qualifies: "full_interval I \<Longrightarrow> tp_qualifies I obs j i"
  by (simp add: full_interval_def tp_qualifies_def)

definition qual_band :: "Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> tp \<Rightarrow> Ranges \<Rightarrow> Ranges" where
  "qual_band I obs j r = (case r of Ranges.Empty \<Rightarrow> Ranges.Empty
     | Ranges.Range a b \<Rightarrow> (let Q = {i \<in> {a..b}. tp_qualifies I obs j i}
        in if Q = {} then Ranges.Empty else Ranges.Range (Min Q) (Max Q)))"


definition "qual_band_fut I obs j r = (case r of Ranges.Empty \<Rightarrow> Ranges.Empty
     | Ranges.Range a b \<Rightarrow> (let Q = {i \<in> {a..b}. tp_qualifies I obs i j}
        in if Q = {} then Ranges.Empty else Ranges.Range (Min Q) (Max Q)))"

definition "active_beta proj ooov\<alpha> ooov\<beta> I obs v i \<longleftrightarrow>
  (\<exists>i'. (v, i', i) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs i i')"

definition "wf_Sat_pre mode proj I obs ooov\<alpha> ooov\<beta> v s \<longleftrightarrow>
    lowest_tp s \<le> highest_tp s \<and> lowest_out s \<le> highest_out s \<and>
    (if mode = Temporal.Past
     then seq s \<ge> lowest_tp s \<and> lowest_out s \<ge> lowest_tp s \<and> highest_out s \<ge> highest_tp s \<and> highest_out s \<le> seq s
     else seq s \<le> highest_tp s \<and> lowest_out s \<le> lowest_tp s \<and> highest_out s \<le> highest_tp s \<and> seq s \<le> lowest_out s) \<and>
    (v, lowest_tp s) \<in> ooov\<beta> \<and> (v, highest_tp s) \<in> ooov\<beta> \<and>
    (\<forall>i \<in> {lowest_tp s + 1..highest_tp s - 1}. (proj v, i) \<in> ooov\<alpha> \<or> (v, i) \<in> ooov\<beta>) \<and>
    (if mode = Temporal.Past
      then \<forall>i \<in> {highest_tp s + 1..seq s}. (proj v, i) \<in> ooov\<alpha>
      else \<forall>i \<in> {seq s..<lowest_tp s}. (proj v, i) \<in> ooov\<alpha>)"

definition "region_subsumes proj I obs ooov\<alpha> v s \<longleftrightarrow>
  (\<forall>tp i. lowest_tp s \<le> tp \<and> tp \<le> highest_tp s \<and> tp \<le> i
          \<and> tp_qualifies I obs tp i
          \<and> (\<forall>k\<in>{tp + 1..<i + 1}. (proj v, k) \<in> ooov\<alpha>)
     \<longrightarrow> lowest_out s \<le> i \<and> i \<le> highest_out s)"

definition "wf_Sat mode proj I obs ooov\<alpha> ooov\<beta> v s \<longleftrightarrow>
    wf_Sat_pre mode proj I obs ooov\<alpha> ooov\<beta> v s \<and>
    (if mode = Temporal.Past
     then ({lowest_out s .. highest_out s} =
             {i. \<exists>j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
                     \<and> tp_qualifies I obs j i})
          \<and> region_subsumes proj I obs ooov\<alpha> v s
     else (\<forall>i \<in> {lowest_out s..highest_out s}. \<exists>j. (v, j) \<in> ooov\<beta> \<and> in_range j (approximation mode i I obs)))"

lemma region_output_overlap:
  assumes s:    "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      and lone: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v lone"
      and pt:   "highest_tp lone = lowest_tp lone"
      and reg:  "lowest_tp s \<le> lowest_tp lone" "lowest_tp lone \<le> highest_tp s"
  shows "lowest_out lone \<le> highest_out s \<and> lowest_out s \<le> highest_out lone + 1"
proof -
  from lone have lout: "{lowest_out lone..highest_out lone} =
      {i. \<exists>j. (v,i,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
              \<and> tp_qualifies I obs j i}"
    by (simp add: wf_Sat_def)
  from s have sout: "{lowest_out s..highest_out s} =
      {i. \<exists>j. (v,i,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
              \<and> tp_qualifies I obs j i}"
    by (simp add: wf_Sat_def)
  have sub: "{lowest_out lone..highest_out lone} \<subseteq> {lowest_out s..highest_out s}"
    unfolding lout sout using pt reg by fastforce         \<comment> \<open>lone's only \<beta> is tp \<in> [lt s, ht s]\<close>
  from lone have "lowest_out lone \<le> highest_out lone" 
    by (simp add: wf_Sat_def wf_Sat_pre_def)
  with sub show ?thesis apply (auto simp: subset_eq)
    by (meson atLeastAtMost_iff le_SucI le_refl)
qed

definition sat_endpoints_ok :: "Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> Sat \<Rightarrow> bool" where
  "sat_endpoints_ok I obs s \<longleftrightarrow>
     (\<exists>a1 b1 a2 b2.
        qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (seq s)) = Range a1 b1 \<and>
        qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (seq s)) = Range a2 b2 \<and>
        lowest_out s = max a1 (lowest_tp s) \<and>
        highest_out s = min b2 (seq s) \<and>
        a2 \<le> highest_out s)"

definition "wf_Sats mode proj I obs ooov\<alpha> ooov\<beta> v sats \<longleftrightarrow>
  (\<forall>s \<in> set (active sats). wf_Sat mode proj I obs ooov\<alpha> ooov\<beta> v s) \<and>
  sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats) \<and>
  sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats) \<and>
  \<not> overlap (active sats) mode \<and>
  (\<forall>s \<in> set (active sats). sat_endpoints_ok I obs s) \<and>
  (\<forall>s \<in> set (parked sats). \<forall>k \<in> {beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>) \<and>
  (\<forall>s \<in> set (parked sats). (v, beta_tp s) \<in> ooov\<beta>) \<and>
  (\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow>
    (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'
     then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
     else \<exists>s \<in> set (parked sats). beta_tp s = j)) \<and>
  (\<forall>s \<in> set (active sats). \<forall>k \<in> {lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>)"


(*lemma wf_Sat_cong:
  assumes a: "\<forall>j. ((proj v, j) \<in> ooov\<alpha>') = ((proj v, j) \<in> ooov\<alpha>)"
      and b: "\<forall>j. ((v, j) \<in> ooov\<beta>') = ((v, j) \<in> ooov\<beta>)"
  shows "wf_Sat mode proj I obs ooov\<alpha>' ooov\<beta>' v s = wf_Sat mode proj I obs ooov\<alpha> ooov\<beta> v s"
  using a b 
  by (simp add: wf_Sat_def active_beta_def SEQ_def wf_Sat_pre_def region_subsumes_def)*)

lemma wf_Sats_cong:
  assumes a: "\<forall>j. ((proj v, j) \<in> ooov\<alpha>') = ((proj v, j) \<in> ooov\<alpha>)"
      and b: "\<forall>j. ((v, j) \<in> ooov\<beta>') = ((v, j) \<in> ooov\<beta>)"
  shows "wf_Sats mode proj I obs ooov\<alpha>' ooov\<beta>' v sats = wf_Sats mode proj I obs ooov\<alpha> ooov\<beta> v sats"
  using a b by (simp add: wf_Sats_def wf_Sat_pre_def wf_Sat_def active_beta_def SEQ_def region_subsumes_def)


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
      overlap = (if mode = Temporal.Past then qual_band I obs tp seqs
                 else qual_band_fut I obs tp seqs);
      seq' = (if Temporal.Past = mode then up seqs else low seqs)
  in 
    ((if overlap = Empty then Inl (Seq tp seq') 
      else Inr (Sat tp tp seq' (low overlap) (up overlap))), overlap))"

definition insert_into_parked :: "Sats \<Rightarrow> Seq \<Rightarrow> (Sats \<times> nat list)" where
 "insert_into_parked sats sat = (
    if list_ex (\<lambda>s. beta_tp s = beta_tp sat) (parked sats)
    then (sats, [])
    else (let parked' = sort_key beta_tp (parked sats @ [sat]) in (Sats (active sats) parked', [])))"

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

fun chain_merge :: "Temporal \<Rightarrow> Sat \<Rightarrow> Sat list \<Rightarrow> tp list \<Rightarrow> Sat \<times> tp list" where
  "chain_merge mode sat [] acc = (sat, acc)"
| "chain_merge mode sat (x#xs) acc = (
    let (sat', out') = (merge_sat mode sat x) in chain_merge mode sat' xs (List.union out' acc))"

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

definition insert_into_active_inner :: "Temporal \<Rightarrow> Sat list \<Rightarrow> Sat \<Rightarrow> bool \<Rightarrow> (Sat list \<times> nat list)" where
  "insert_into_active_inner mode sats sat init_f  = (
      let connecting = map (\<lambda>sa. is_connected mode sat sa \<or> is_connected mode sa sat) (sats);
          no_overlap = list_all Not connecting
      in 
        (if no_overlap 
         then (sort_key highest_tp (sats @ [sat]), if init_f then [lowest_out sat ..< highest_out sat + 1] else [])
         else merge_sat_into_active mode sat connecting (sats)))"

definition insert_into_active :: "Temporal \<Rightarrow> Sats \<Rightarrow> Sat \<Rightarrow> bool \<Rightarrow> (Sats \<times> nat list)" where
 "insert_into_active mode sats sat init_f = (
   let (sats', out') = insert_into_active_inner mode (active sats) sat init_f
   in (Sats sats' (parked sats), out'))"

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

definition new_output :: "Sat \<Rightarrow> Ranges \<Rightarrow> bool" where  "new_output sat r = (case overlapping r (Ranges.Range (lowest_tp sat) (seq sat)) of
      Empty \<Rightarrow> False
    | Ranges.Range a b \<Rightarrow> a < lowest_out sat \<or> highest_out sat < b)"

definition new_output_fut :: "Sat \<Rightarrow> Ranges \<Rightarrow> bool" where  "new_output_fut sat r = (case overlapping r (Ranges.Range (seq sat) (highest_tp sat)) of
      Empty \<Rightarrow> False
    | Ranges.Range a b \<Rightarrow> a < lowest_out sat \<or> highest_out sat < b)"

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

lemma merge_sat_run_covered:
  assumes a: "\<forall>k\<in>{lowest_tp a + 1 .. lowest_out a}. (proj v, k) \<in> ooov\<alpha>"
      and b: "\<forall>k\<in>{lowest_tp b + 1 .. lowest_out b}. (proj v, k) \<in> ooov\<alpha>"
  shows "\<forall>k\<in>{lowest_tp (fst (merge_sat mode a b)) + 1 .. lowest_out (fst (merge_sat mode a b))}. (proj v, k) \<in> ooov\<alpha>"
proof -
  have m1: "lowest_tp (fst (merge_sat mode a b)) = min (lowest_tp a) (lowest_tp b)"
   and m2: "lowest_out (fst (merge_sat mode a b)) = min (lowest_out a) (lowest_out b)"
    by (simp_all add: merge_sat_def Let_def)
  show ?thesis
  proof (intro ballI)
    fix k assume "k \<in> {lowest_tp (fst (merge_sat mode a b)) + 1 .. lowest_out (fst (merge_sat mode a b))}"
    hence k1: "min (lowest_tp a) (lowest_tp b) < k" and k2: "k \<le> min (lowest_out a) (lowest_out b)"
      by (simp_all add: m1 m2)
    from k2 have k2a: "k \<le> lowest_out a" and k2b: "k \<le> lowest_out b" by simp_all
    show "(proj v, k) \<in> ooov\<alpha>"
    proof (cases "lowest_tp a < k")
      case True with k2a a show ?thesis by auto
    next
      case False with k1 have "lowest_tp b < k" by (simp add: min_less_iff_disj)
      with k2b b show ?thesis by auto
    qed
  qed
qed

lemma chain_merge_run_covered:
  assumes "\<forall>k\<in>{lowest_tp sat + 1 .. lowest_out sat}. (proj v, k) \<in> ooov\<alpha>"
      and "\<forall>s\<in>set xs. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
  shows "\<forall>k\<in>{lowest_tp (fst (chain_merge mode sat xs acc)) + 1 .. lowest_out (fst (chain_merge mode sat xs acc))}. (proj v, k) \<in> ooov\<alpha>"
  using assms
proof (induct xs arbitrary: sat acc)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  let ?sat' = "fst (merge_sat mode sat x)"
  have xcov: "\<forall>k\<in>{lowest_tp x + 1 .. lowest_out x}. (proj v, k) \<in> ooov\<alpha>" using Cons.prems(2) by simp
  have cov': "\<forall>k\<in>{lowest_tp ?sat' + 1 .. lowest_out ?sat'}. (proj v, k) \<in> ooov\<alpha>"
    by (rule merge_sat_run_covered[where proj=proj and v=v, OF Cons.prems(1) xcov])
  have eq: "fst (chain_merge mode sat (x # xs) acc) = fst (chain_merge mode ?sat' xs (List.union (snd (merge_sat mode sat x)) acc))"
    by (simp add: case_prod_beta)
  have xscov: "\<forall>s\<in>set xs. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" using Cons.prems(2) by simp
  show ?case unfolding eq by (rule Cons.hyps[OF cov' xscov])
qed


fun split_on_opt_time_passive :: "Temporal \<Rightarrow> Seq list \<Rightarrow> Seq list \<Rightarrow> Sat list \<Rightarrow> tp list \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I> \<Rightarrow> (Seq list \<times> Sat list \<times> tp list)" where 
  "split_on_opt_time_passive mode [] old new acc obs_seq I = (old, new, acc)"
| "split_on_opt_time_passive mode (sat#xs) old new acc obs_seq I = 
    (let (seq_sat, out) = compute_sat mode (beta_tp sat) I obs_seq (if mode = Temporal.Past then [(beta_tp sat) ..< (sequence sat)+1] else [(sequence sat) ..< (beta_tp sat)+1]);
        out' = (if out = Empty then [] else [low out ..< (up out)+1]);
        acc' = List.remdups (out' @ acc)      
        in (case seq_sat of
         Inr sat_val \<Rightarrow> split_on_opt_time_passive mode xs old (sat_val # new) acc' obs_seq I
        | Inl seq_val \<Rightarrow> split_on_opt_time_passive mode xs (old @ [seq_val]) new acc obs_seq I)
      )"

fun split_on_opt_time_active :: "Temporal \<Rightarrow> Sat list \<Rightarrow> Sat list \<Rightarrow> Sat list \<Rightarrow> tp list \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I> \<Rightarrow> (Sat list \<times> Sat list \<times> tp list)" where 
  "split_on_opt_time_active mode [] old new acc obs_seq I = (old, new, acc)"
| "split_on_opt_time_active mode (sat#xs) old new acc obs_seq I = 
    (let prev_approx = (if mode = Temporal.Past then qual_band I obs_seq (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) else qual_band_fut I obs_seq (lowest_tp sat) (Ranges.Range (seq sat) (highest_tp sat)));
         curr_approx = (if mode = Temporal.Past then qual_band I obs_seq (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) else qual_band_fut I obs_seq (highest_tp sat) (Ranges.Range (seq sat) (highest_tp sat)))
      in
        if (if mode = Temporal.Past then new_output sat prev_approx \<or> new_output sat curr_approx else new_output_fut sat prev_approx \<or> new_output_fut sat curr_approx) then

          let (sat', out) = update_sat mode sat prev_approx curr_approx; acc' = List.remdups (out @ acc) in
          split_on_opt_time_active mode xs old (sat' # new) acc' obs_seq I
        else 
          split_on_opt_time_active mode xs (old @ [sat]) new acc obs_seq I)"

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
    old_reach = concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) (active sats));
    (parked, unparked, out) = split_on_opt_time_passive mode (parked sats) [] [] [] obs_seq I;
    (active, updated, out') = split_on_opt_time_active mode (active sats) [] [] [] obs_seq I;
    (new_active, out'') = apply_updates_list mode active (unparked @ updated) []
  in
   (Sats new_active parked, filter (\<lambda>m. m \<notin> set old_reach) (List.remdups (out @ out' @ out''))))"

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

definition pseq_fn_sat :: "Temporal \<Rightarrow> Sat \<Rightarrow> nat list \<Rightarrow> Sat" where
  "pseq_fn_sat mode sat pseq = (
     let fix = if mode = Temporal.Past then (highest_tp sat) else (lowest_tp sat);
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
   in update_sats_time mode sats' obs_seq I)"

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
                    in \<not>(tp < f_tp \<and> enat tp_ts + right I < enat f_ts)));        active' = filter cond_active (active sats);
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

definition clean_up_pseq :: "tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> tp list \<Rightarrow> tp list" where
 "clean_up_pseq f_tp I obs pseq = filter (\<lambda>n. \<not> (n < f_tp \<and> enat (fst (approximate_ts n obs)) + right I < enat (fst (approximate_ts f_tp obs)))) pseq"

definition clean_up_pseq_fut :: "tp \<Rightarrow> tp list \<Rightarrow> tp list" where
  \<comment> \<open>Option A (reach-aware Future GC): keep every \<alpha> \<ge> the frontier f_tp PLUS the single topmost \<alpha> < f_tp.
     Purely positional (no interval / live_tp) — this is exactly the set the downward walk from any live
     anchor \<ge> f_tp needs (Max{\<alpha><anchor} is either an \<alpha> \<ge> f_tp or the topmost sub-frontier \<alpha>).\<close>
  "clean_up_pseq_fut f_tp pseq = filter (\<lambda>n. f_tp \<le> n \<or> (\<forall>m\<in>set pseq. m < f_tp \<longrightarrow> m \<le> n)) pseq"

lemma clean_up_pseq_fut_set:
  "set (clean_up_pseq_fut f_tp pseq)
     = {n \<in> set pseq. f_tp \<le> n} \<union> (if {k \<in> set pseq. k < f_tp} = {} then {} else {Max {k \<in> set pseq. k < f_tp}})"
proof -
  let ?B = "{k \<in> set pseq. k < f_tp}"
  have finB: "finite ?B" by simp
  have "set (clean_up_pseq_fut f_tp pseq) = {n \<in> set pseq. f_tp \<le> n \<or> (\<forall>m\<in>set pseq. m < f_tp \<longrightarrow> m \<le> n)}"
    by (auto simp: clean_up_pseq_fut_def)
  also have "\<dots> = {n \<in> set pseq. f_tp \<le> n} \<union> {n \<in> set pseq. n < f_tp \<and> (\<forall>m\<in>set pseq. m < f_tp \<longrightarrow> m \<le> n)}"
    by auto
  also have "{n \<in> set pseq. n < f_tp \<and> (\<forall>m\<in>set pseq. m < f_tp \<longrightarrow> m \<le> n)} = (if ?B = {} then {} else {Max ?B})"
  proof (cases "?B = {}")
    case True thus ?thesis by auto
  next
    case False
    have "{n \<in> set pseq. n < f_tp \<and> (\<forall>m\<in>set pseq. m < f_tp \<longrightarrow> m \<le> n)} = {Max ?B}"
    proof (rule set_eqI, rule iffI)
      fix n assume "n \<in> {n \<in> set pseq. n < f_tp \<and> (\<forall>m\<in>set pseq. m < f_tp \<longrightarrow> m \<le> n)}"
      hence nn: "n \<in> set pseq" "n < f_tp" and ge: "\<forall>m\<in>set pseq. m < f_tp \<longrightarrow> m \<le> n" by auto
      have "n \<in> ?B" using nn by simp
      have "Max ?B \<le> n" using ge Max_in[OF finB False] by auto
      moreover have "n \<le> Max ?B" using Max_ge[OF finB] \<open>n \<in> ?B\<close> by simp
      ultimately show "n \<in> {Max ?B}" by simp
    next
      fix n assume "n \<in> {Max ?B}"
      hence n: "n = Max ?B" by simp
      have mem: "Max ?B \<in> ?B" by (rule Max_in[OF finB False])
      hence "Max ?B \<in> set pseq" "Max ?B < f_tp" by auto
      moreover have "\<forall>m\<in>set pseq. m < f_tp \<longrightarrow> m \<le> Max ?B" using Max_ge[OF finB] by auto
      ultimately show "n \<in> {n \<in> set pseq. n < f_tp \<and> (\<forall>m\<in>set pseq. m < f_tp \<longrightarrow> m \<le> n)}" using n by auto
    qed
    thus ?thesis using False by simp
  qed
  finally show ?thesis by simp
qed

lemma clean_up_pseq_fut_distinct:
  "distinct pseq \<Longrightarrow> distinct (clean_up_pseq_fut f_tp pseq)"
  by (simp add: clean_up_pseq_fut_def)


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
               pseq' = clean_up_pseq f_tp I obs_seq pseq;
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

definition insert_neg_alpha :: "'a list \<Rightarrow> tp \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I> \<Rightarrow>
 ('a list \<times> 'a list list) list \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a \<alpha>_\<beta>_mapping" where
  "insert_neg_alpha \<alpha>_key tp obs_seq I back_index mapping = (
    case mapping \<alpha>_key of None \<Rightarrow> mapping(\<alpha>_key \<mapsto> (Map.empty , [tp]))
    |  Some (inner_map, pseq) \<Rightarrow> mapping(\<alpha>_key \<mapsto> (inner_map, List.insert tp pseq)))"

definition insert_neg_beta_in_sats_naive :: "Sats \<Rightarrow> Temporal \<Rightarrow> tp \<Rightarrow> Interval.\<I> \<Rightarrow> (Sats \<times> nat list)" where
 "insert_neg_beta_in_sats_naive sats mode tp I = (
   if left I = 0 then
     insert_into_active mode sats (Sat tp tp tp tp tp) True
   else
     insert_into_parked sats (Seq tp tp) 
)"

definition compute_neg_sat :: "Temporal \<Rightarrow> tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> nat \<Rightarrow> (Seq + Sat) \<times> Ranges" where
"compute_neg_sat mode tp I obs seqs = (
  let seqs = (if mode = Temporal.Past then Ranges.Range tp seqs else Ranges.Range seqs tp);
      overlap = (if mode = Temporal.Past then qual_band I obs tp seqs
                 else qual_band_fut I obs tp seqs);
      seq' = (if Temporal.Past = mode then up seqs else low seqs)
  in 
    ((if overlap = Empty then Inl (Seq tp seq') 
      else Inr (Sat tp tp seq' (low overlap) (up overlap))), overlap))"


definition insert_neg_beta_in_sats :: "Sats \<Rightarrow> Temporal \<Rightarrow> tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> tp \<Rightarrow> (Sats \<times> nat list)" where
  "insert_neg_beta_in_sats sats mode tp I obs seq_val = (
   let (result, out) = compute_neg_sat mode tp I obs seq_val
   in (case result of
         Inl seq_val \<Rightarrow> insert_into_parked sats seq_val
       | Inr sat_val \<Rightarrow> insert_into_active mode sats sat_val True
      ))"

definition "get_anti_sequence mode gaps s e = 
  (if mode = Temporal.Past then
    (let above = filter (\<lambda>g. s < g) gaps
      in max s (if above = [] then e else min e (Min (set above) - 1)))
   else
    (if Suc e < s then s
     else let below = filter (\<lambda>g. g < s) gaps
            in if below = [] then 0 else Max (set below) + 1)
)"

definition insert_neg_beta :: "Temporal \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> tp \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a \<alpha>_\<beta>_mapping  \<times> nat list" where
  "insert_neg_beta mode \<alpha>_key \<beta>_key tp I obs \<alpha>f mapping  = (
   case mapping \<alpha>_key of 
   Some (inner_map, pseq) \<Rightarrow> 
    let
     seq_end = get_anti_sequence mode pseq tp \<alpha>f;
     sats = (case inner_map \<beta>_key of Some sats \<Rightarrow> sats | None \<Rightarrow> Sats [] []);
     (sats', output) = insert_neg_beta_in_sats sats mode tp I obs seq_end;
     new_mapping = mapping(\<alpha>_key \<mapsto> (inner_map(\<beta>_key \<mapsto> sats'), pseq))
   in
     (new_mapping, output)
  | None \<Rightarrow> let
     seq_end = get_anti_sequence mode [] tp \<alpha>f;
     (sats', output) = insert_neg_beta_in_sats (Sats [] []) mode tp I obs seq_end;
     new_mapping = mapping(\<alpha>_key \<mapsto> ((Map.empty)(\<beta>_key \<mapsto> sats'), []))
   in (new_mapping, output)
)"


definition anti_pseq_fn_sat :: "Temporal \<Rightarrow> Sat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> Sat" where
  "anti_pseq_fn_sat mode sat pseq \<alpha>f = (
     let fix = if mode = Temporal.Past then (highest_tp sat) else (lowest_tp sat);
         seq' = get_anti_sequence mode pseq fix \<alpha>f;
         seq'' = (if Temporal.Past = mode then max (seq sat) seq' else max (seq sat) seq')
     in Sat (lowest_tp sat) (highest_tp sat) seq'' (lowest_out sat) (highest_out sat)
)"

definition anti_pseq_fn_seq :: "Temporal \<Rightarrow> Seq \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> Seq" where
  "anti_pseq_fn_seq mode seq_val pseq \<alpha>f = (Seq (beta_tp seq_val) (if mode = Temporal.Past then get_anti_sequence mode pseq (beta_tp seq_val) \<alpha>f else max (sequence seq_val) (get_anti_sequence mode pseq (beta_tp seq_val) \<alpha>f)))"

definition neg_comp_res :: "Temporal \<Rightarrow> tp \<Rightarrow> Sats \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I> \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> (Sats \<times> nat list)" where
 "neg_comp_res mode tp sats obs I pseq \<alpha>f = (
    let 
      parked' = map (\<lambda>sat. anti_pseq_fn_seq mode sat pseq \<alpha>f) (parked sats);
      active' = map (\<lambda>sat. anti_pseq_fn_sat mode sat pseq \<alpha>f) (active sats);
      sats' = Sats active' parked'
   in update_sats_time mode sats' obs I)"

definition neg_compute_results :: "Temporal \<Rightarrow> tp \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I> \<Rightarrow> nat \<Rightarrow> ('a list \<times> 'a list list) list 
  \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<times> ('a list \<times> nat list) list" where 
  "neg_compute_results mode tp obs_seq I \<alpha>f back_index mapping = (
   let
    \<alpha>s = back_index_all_\<alpha> back_index;
    res = map (\<lambda>\<alpha>. case mapping \<alpha> of None \<Rightarrow> undefined | Some (inner, pseq) \<Rightarrow> (let 
          \<beta>s = back_index_all_\<beta> \<alpha> back_index; 
          new_inner = map (\<lambda>\<beta>. (case inner \<beta> of 
                     None \<Rightarrow> (Sats [] [], []) 
                   | Some sats \<Rightarrow> neg_comp_res mode tp sats obs_seq I pseq \<alpha>f)) \<beta>s;
          new_sats = map fst new_inner;          
          outputs = zip \<beta>s (map snd new_inner);
          mapping' = map_of (zip \<beta>s new_sats)
         in  ((mapping', pseq), outputs))) \<alpha>s;
    new_mappings = map fst res;
    aggr_output  = concat (map snd res)
   in
    ((map_of (zip \<alpha>s new_mappings)), aggr_output))"

definition obs_cover :: "tp \<Rightarrow> obs_seq \<Rightarrow> obs" where
  "obs_cover j obs = the (find (inside_tp j) obs)"

lemma wf_obs_seq_find:  (* obs-model: coverage \<emdash> every tp has a (unique) covering entry *)
  assumes wf: "wf_obs_seq obs"
  shows "find (inside_tp j) obs = Some (obs_cover j obs)"
proof -
  have "\<exists>e \<in> set obs. inside_tp j e" by (rule wf_obs_seq_covers[OF wf])
  hence "find (inside_tp j) obs \<noteq> None" by (auto simp: find_None_iff)
  thus ?thesis by (cases "find (inside_tp j) obs") (auto simp: obs_cover_def)
qed

(* ===== covering entry is unique \<Longrightarrow> approximate_ts = its ts-range (toward obs-refinement mono) ===== *)
lemma approximate_ts_cover:
  assumes wf: "wf_obs_seq obs" and ins: "inside_tp j e" and mem: "e \<in> set obs"
  shows "approximate_ts j obs = to_ts_range e"
proof -
  have f: "find (inside_tp j) obs = Some (obs_cover j obs)" by (rule wf_obs_seq_find[OF wf])
  have c1: "inside_tp j (obs_cover j obs)" and c2: "obs_cover j obs \<in> set obs"
    using f apply (metis find_Some_iff)
    by (metis f find_Some_iff nth_mem)
  have "obs_cover j obs = e" using cover_entry_unique[OF wf c2 mem c1 ins] .
  thus ?thesis by (simp add: approximate_ts_def obs_cover_def del: inside_tp.simps)
qed

lemma approximate_ts_mono:
  assumes wf: "wf_obs_seq obs" and ii: "i \<le> i'"
  shows "fst (approximate_ts i obs) \<le> fst (approximate_ts i' obs)
       \<and> snd (approximate_ts i obs) \<le> snd (approximate_ts i' obs)"
proof -
  let ?ci = "obs_cover i obs" and ?ci' = "obs_cover i' obs"
  have cim: "?ci \<in> set obs" using wf_obs_seq_find[OF wf, of i] by (metis find_Some_iff nth_mem)
  have cii: "inside_tp i ?ci" using wf_obs_seq_find[OF wf, of i] by (metis find_Some_iff)
  have ci'm: "?ci' \<in> set obs" using wf_obs_seq_find[OF wf, of i'] by (metis find_Some_iff nth_mem)
  have ci'i: "inside_tp i' ?ci'" using wf_obs_seq_find[OF wf, of i'] by (metis find_Some_iff)
  obtain p where p: "p < length obs" "obs ! p = ?ci" using cim by (metis in_set_conv_nth)
  obtain p' where p': "p' < length obs" "obs ! p' = ?ci'" using ci'm by (metis in_set_conv_nth)
  have srt: "obs_sorted obs" and wfo: "list_all wf_obs obs" using wf by (simp_all add: wf_obs_seq_def)
  have ats_i: "approximate_ts i obs = to_ts_range ?ci" using approximate_ts_cover[OF wf cii cim] .
  have ats_i': "approximate_ts i' obs = to_ts_range ?ci'" using approximate_ts_cover[OF wf ci'i ci'm] .
  have pp: "p \<le> p'"
  proof (rule ccontr)
    assume "\<not> p \<le> p'"
    hence plt: "p' < p" by simp
    have gap: "obs_end (obs ! p') < obs_start (obs ! p)" by (rule entry_gap[OF wf plt p(1)])
    have ninf: "\<not> is_Inf (obs ! p')" using not_last_not_Inf[OF wf] plt p(1) by simp
    have "i' \<le> obs_end ?ci'" using ci'i ninf p'(2) by (cases "?ci'") auto
    moreover have "obs_start ?ci \<le> i" using cii by (cases "?ci") auto
    ultimately show False using gap p(2) p'(2) ii by simp
  qed
  show ?thesis using to_ts_mono_idx[OF srt wfo pp p'(1)] p(2) p'(2) ats_i ats_i' by simp
qed

lemma approximate_ts_insert_narrow:
  assumes wf:     "wf_obs_seq obs"
    and notlit:   "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
    and tslo:     "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
    and tshi:     "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "fst (approximate_ts j obs) \<le> fst (approximate_ts j (insert_into_obsseq tp ts obs))
       \<and> snd (approximate_ts j (insert_into_obsseq tp ts obs)) \<le> snd (approximate_ts j obs)"
proof -
  define obs' where "obs' = insert_into_obsseq tp ts obs"
  have wf': "wf_obs_seq obs'"
    unfolding obs'_def by (rule wf_obs_seq_insert_into_obsseq[OF wf notlit tslo tshi])
  have f': "find (inside_tp j) obs' = Some (obs_cover j obs')" by (rule wf_obs_seq_find[OF wf'])
  have c1': "inside_tp j (obs_cover j obs')" using f' by (metis find_Some_iff)
  have c2': "obs_cover j obs' \<in> set obs'" using f' by (metis find_Some_iff nth_mem)
  have aobs': "approximate_ts j obs' = to_ts_range (obs_cover j obs')"
    by (rule approximate_ts_cover[OF wf' c1' c2'])
  have c2'': "obs_cover j obs' \<in> set (insert_into_obsseq tp ts obs)"
    using c2' by (simp add: obs'_def)
  obtain e where e_mem: "e \<in> set obs"
    and e_cov: "\<forall>j'. inside_tp j' (obs_cover j obs') \<longrightarrow> inside_tp j' e"
    and e_lo: "fst (to_ts_range e) \<le> fst (to_ts_range (obs_cover j obs'))"
    and e_hi: "snd (to_ts_range (obs_cover j obs')) \<le> snd (to_ts_range e)"
    using insert_into_obsseq_refines[OF wf notlit tslo tshi c2''] by blast
  have "inside_tp j e" using e_cov c1' by blast
  have aobs: "approximate_ts j obs = to_ts_range e"
    by (rule approximate_ts_cover[OF wf \<open>inside_tp j e\<close> e_mem])
  have "fst (approximate_ts j obs) \<le> fst (approximate_ts j obs')
        \<and> snd (approximate_ts j obs') \<le> snd (approximate_ts j obs)"
    using e_lo e_hi by (simp add: aobs aobs')
  thus ?thesis by (simp add: obs'_def)
qed

text \<open>Contiguity of the qualifying band: the two conditions of @{const tp_qualifies} are upward- resp.
  downward-closed in the candidate, so qualification over an anchor is convex.\<close>
lemma tp_qualifies_contig:
  assumes wf: "wf_obs_seq obs"
      and i12: "i1 \<le> i2" and i23: "i2 \<le> i3"
      and q1: "tp_qualifies I obs j i1" and q3: "tp_qualifies I obs j i3"
  shows "tp_qualifies I obs j i2"
proof -
  have m12: "fst (approximate_ts i1 obs) \<le> fst (approximate_ts i2 obs)"
    using i12 wf
    unfolding wf_obs_seq_def
    apply (simp add: approximate_ts_mono)
    using approximate_ts_mono_wf local.wf by blast
  have m23: "snd (approximate_ts i2 obs) \<le> snd (approximate_ts i3 obs)"
    using i23 wf
    unfolding wf_obs_seq_def
    apply (simp add: approximate_ts_mono)
    using approximate_ts_mono_wf local.wf by blast
  have L: "left I = 0 \<or> snd (approximate_ts j obs) + enat (left I) \<le> enat (fst (approximate_ts i2 obs))"
    using q1 m12 unfolding tp_qualifies_def
    by (metis enat_ord_simps(1) order_trans)
  have R: "snd (approximate_ts i2 obs) \<le> enat (fst (approximate_ts j obs)) + right I"
    using q3 m23 unfolding tp_qualifies_def by (meson order_trans)
  show ?thesis unfolding tp_qualifies_def using L R by simp
qed


definition "wf_back_index proj ooov\<alpha> ooov\<beta> back_index \<longleftrightarrow>
  (\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b) \<and>
  fst ` ooov\<alpha> \<union> proj ` fst ` ooov\<beta> = fst ` set back_index \<and>
  fst ` ooov\<beta> = {b. b \<in> set (back_index_all_\<beta> (proj b) back_index)} \<and>
  distinct (back_index_all_\<alpha> back_index)"

lemma set_back_index_add_\<beta>:
  "set (back_index_add_\<beta> a v back_index) =
   (if a \<in> fst ` set back_index
    then (\<lambda>(val, vals). if val = a then (val, List.insert v vals) else (val, vals)) ` set back_index
    else insert (a, [v]) (set back_index))"
  by (auto simp: back_index_add_\<beta>_def find_None_iff find_Some_iff image_iff
      in_set_conv_nth Ball_def split: option.splits) blast+

lemma back_index_all_\<alpha>_add_\<alpha>:
  "back_index_all_\<alpha> (back_index_add_\<alpha> v back_index) =
   (if v \<in> fst ` set back_index then back_index_all_\<alpha> back_index else v # back_index_all_\<alpha> back_index)"
  apply (auto simp: back_index_all_\<alpha>_def back_index_add_\<alpha>_def find_None_iff image_iff
      in_set_conv_nth split: option.splits)
  by (metis (mono_tags, lifting) find_None_iff option.distinct(1) split_beta)

lemma back_index_all_\<alpha>_add_\<beta>:
  "back_index_all_\<alpha> (back_index_add_\<beta> a v back_index) =
   (if a \<in> fst ` set back_index then back_index_all_\<alpha> back_index else a # back_index_all_\<alpha> back_index)"
  apply (auto simp: back_index_all_\<alpha>_def back_index_add_\<beta>_def find_None_iff
      case_prod_beta cong: map_cong split: option.splits)
  by (smt (verit, ccfv_threshold) find_None_iff image_iff option.distinct(1) split_beta)

lemma back_index_all_\<beta>_add_\<alpha> [simp]:
  "back_index_all_\<beta> a' (back_index_add_\<alpha> v back_index) = back_index_all_\<beta> a' back_index"
  apply (auto simp: back_index_all_\<beta>_def back_index_add_\<alpha>_def find_Some_iff
 find_None_iff find_None_iff2 split: option.splits)
  apply (metis (mono_tags, lifting) nth_mem)
  apply (metis length_nth_simps(2) nth_mem prod.inject set_ConsD)
  apply (smt (verit, ccfv_threshold) case_prod_conv less_Suc_eq_0_disj
        linorder_neqE_nat nth_Cons_0 nth_Cons_Suc nth_mem snd_conv)
  apply (metis nth_mem)
  apply (metis nth_mem)
    by (metis (mono_tags, lifting) linorder_neqE_nat old.prod.case snd_conv)

lemma set_back_index_add_\<alpha>: "set (back_index_add_\<alpha> v back_index) = (if v \<in> fst ` set back_index then
  set back_index else insert (v, []) (set back_index))"
  by (auto simp: back_index_add_\<alpha>_def find_None_iff find_Some_iff
    image_iff in_set_conv_nth Ball_def split: option.splits)

lemma back_index_all_\<beta>_add_\<beta>:
  "back_index_all_\<beta> a' (back_index_add_\<beta> a v back_index) =
   (if a' = a then List.insert v (back_index_all_\<beta> a back_index) else back_index_all_\<beta> a' back_index)"
proof (cases "find (\<lambda>(val, _). val = a) back_index")
  case None
  then show ?thesis
    by (cases "a' = a") (simp_all add: back_index_all_\<beta>_def back_index_add_\<beta>_def)
next
  case (Some w)
  have g: "fst ((\<lambda>(val, vals). if val = a then (val, List.insert v vals) else (val, vals)) x) = fst x"
    for x by (cases x) simp
  from Some show ?thesis
    apply (cases "a' = a")
    apply (auto simp: back_index_all_\<beta>_def back_index_add_\<beta>_def find_map_fst[OF g] split: option.splits)
     apply (smt (verit) find_Some_iff prod.collapse prod.inject split_beta)
    by (metis (mono_tags, lifting) case_prodD find_Some_iff)
qed

lemma wf_back_index_Nil: "wf_back_index proj {} {} []"
  by (simp add: wf_back_index_def back_index_all_\<alpha>_def back_index_all_\<beta>_def)

lemma fst_back_index_g:
  "fst ((\<lambda>(val, vals). if val = a then (val, List.insert v vals) else (val, vals)) x) = fst x"
  by (cases x) auto

lemma set_back_index_all_\<alpha>: "set (back_index_all_\<alpha> back_index) = fst ` set back_index"
  by (simp add: back_index_all_\<alpha>_def) force

lemma fst_set_back_index_add_\<beta>:
  "fst ` set (back_index_add_\<beta> a v back_index) = insert a (fst ` set back_index)"
  by (auto simp: set_back_index_add_\<beta> image_image fst_back_index_g split: if_splits)

lemma wf_back_index_add_\<alpha>:
  assumes "wf_back_index proj ooov\<alpha> ooov\<beta> back_index"
  shows "wf_back_index proj (insert (v, i) ooov\<alpha>) ooov\<beta> (back_index_add_\<alpha> v back_index)"
proof -
  from assms have
    BI1: "\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b" and
    BI2: "fst ` ooov\<alpha> \<union> proj ` fst ` ooov\<beta> = fst ` set back_index" and
    BI3: "fst ` ooov\<beta> = {b. b \<in> set (back_index_all_\<beta> (proj b) back_index)}" and
    BI4: "distinct (back_index_all_\<alpha> back_index)"
       apply (auto simp: wf_back_index_def back_index_all_\<beta>_def back_index_all_\<alpha>_def)
     apply blast
    by (metis (no_types, lifting) UnE fst_conv image_eqI)
  show ?thesis unfolding wf_back_index_def
  proof (intro conjI)
    show "\<forall>(a, bs) \<in> set (back_index_add_\<alpha> v back_index). \<forall>b \<in> set bs. a = proj b"
      using BI1 by (auto simp: set_back_index_add_\<alpha> split: if_splits)
    show "fst ` insert (v, i) ooov\<alpha> \<union> proj ` fst ` ooov\<beta>
        = fst ` set (back_index_add_\<alpha> v back_index)"
      using BI2 by (auto simp: set_back_index_add_\<alpha> split: if_splits)
    show "fst ` ooov\<beta> = {b. b \<in> set (back_index_all_\<beta> (proj b) (back_index_add_\<alpha> v back_index))}"
      using BI3 by simp
    show "distinct (back_index_all_\<alpha> (back_index_add_\<alpha> v back_index))"
      using BI4 by (auto simp: back_index_all_\<alpha>_add_\<alpha> set_back_index_all_\<alpha> split: if_splits)
    qed
qed

lemma wf_back_index_add_\<beta>:
  assumes "wf_back_index proj ooov\<alpha> ooov\<beta> back_index"
  shows "wf_back_index proj ooov\<alpha> (insert (v, i) ooov\<beta>) (back_index_add_\<beta> (proj v) v back_index)"
proof -
  from assms have
    BI1: "\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b" and
    BI2: "fst ` ooov\<alpha> \<union> proj ` fst ` ooov\<beta> = fst ` set back_index" and
    BI3: "fst ` ooov\<beta> = {b. b \<in> set (back_index_all_\<beta> (proj b) back_index)}" and
    BI4: "distinct (back_index_all_\<alpha> back_index)"
       apply (auto simp: wf_back_index_def back_index_all_\<beta>_def back_index_all_\<alpha>_def)
     apply blast
    by (metis (no_types, lifting) UnE fst_conv image_eqI)
  show ?thesis unfolding wf_back_index_def
  proof (intro conjI)
    show "\<forall>(a, bs) \<in> set (back_index_add_\<beta> (proj v) v back_index). \<forall>b \<in> set bs. a = proj b"
      using BI1 by (fastforce simp: set_back_index_add_\<beta> split: if_splits)
    show "fst ` ooov\<alpha> \<union> proj ` fst ` insert (v, i) ooov\<beta>
        = fst ` set (back_index_add_\<beta> (proj v) v back_index)"
      using BI2 by (simp add: fst_set_back_index_add_\<beta>)
    show "fst ` insert (v, i) ooov\<beta>
        = {b. b \<in> set (back_index_all_\<beta> (proj b) (back_index_add_\<beta> (proj v) v back_index))}"
      using BI3 by (auto simp: back_index_all_\<beta>_add_\<beta> set_eq_iff split: if_splits)
    show "distinct (back_index_all_\<alpha> (back_index_add_\<beta> (proj v) v back_index))"
      using BI4 
        apply (auto simp: back_index_all_\<alpha>_def back_index_add_\<beta>_def find_None_iff
                    image_iff fst_back_index_g comp_def split: option.splits)
      by (metis (no_types, lifting) ext fst_back_index_g fst_def)
    qed
  qed



definition "sats_dom_ok back_index sats_seqs \<longleftrightarrow>
  (\<forall>\<alpha>_key. (sats_seqs \<alpha>_key = None) = (\<alpha>_key \<notin> fst ` set back_index))"

definition "wf_sats_content proj I obs ooov\<alpha> ooov\<beta> sats_seqs \<longleftrightarrow>
  (\<forall>\<alpha>_key inner pseq. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow>
     distinct pseq \<and>
     (\<alpha>_key \<in> fst ` ooov\<alpha> \<longrightarrow> set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>}) \<and>
     (\<forall>\<beta>_key. case inner \<beta>_key of
        None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key
      | Some sats \<Rightarrow> \<alpha>_key = proj \<beta>_key \<and> \<beta>_key \<in> fst ` ooov\<beta>
                      \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats))"                                                       

definition "wf_sats proj I obs ooov\<alpha> ooov\<beta> back_index sats_seqs \<longleftrightarrow>
  sats_dom_ok back_index sats_seqs \<and> wf_sats_content proj I obs ooov\<alpha> ooov\<beta> sats_seqs"

(* init *)
lemma sats_dom_ok_Nil: "sats_dom_ok [] Map.empty"
  by (simp add: sats_dom_ok_def)

lemma wf_sats_Nil: "wf_sats proj I obs {} {} [] Map.empty"
  by (simp add: wf_sats_def sats_dom_ok_def wf_sats_content_def)

(* empty Sats, now witness-parametrised *)
lemma wf_Sats_empty[simp]: "wf_Sats mode proj I obs {} {} v (Sats [] [])"
  by (auto simp: wf_Sats_def SEQ_def)  

lemma low_get_pseq_Past[simp]:  "low (get_pseq Temporal.Past tp pseq) = tp"
  by (simp add: get_pseq_def)

lemma up_get_pseq_Past_ge:      "tp \<le> up (get_pseq Temporal.Past tp pseq)"
  by (simp add: get_pseq_def)

lemma overlapping_Range:
  assumes "overlapping (Range a b) (Range c d) = Range lo hi"
  shows "lo = max a c \<and> hi = min b d \<and> lo \<le> hi"
  using assms
  apply (auto simp: overlapping_def Min_atLeastAtMost_nat Max_atLeastAtMost_nat split: if_splits)
  apply (smt (verit) Min_atLeastAtMost_nat Ranges.distinct(1) Ranges.inject
        max_def min_def_raw)
  apply (smt (verit, del_insts) Max_atLeastAtMost_nat Ranges.distinct(1)
        Ranges.inject max_def min_def_raw)
  by (smt (verit, best) Max_atLeastAtMost_nat Min_atLeastAtMost_nat
      Ranges.distinct(1) Ranges.inject max_def min_def_raw)

lemma in_overlapping_Range:     (* every output point lies in both input ranges *)
  "overlapping (Range a b) (Range c d) = Range lo hi \<Longrightarrow> lo \<le> x \<Longrightarrow> x \<le> hi \<Longrightarrow>
   a \<le> x \<and> x \<le> b \<and> c \<le> x \<and> x \<le> d"
  by (drule overlapping_Range) auto


(* the accumulator is just a prefix *)
lemma collect_seq_acc:
  "collect_seq mode tp xs cmp acc = acc @ collect_seq mode tp xs cmp []"
proof (induct xs arbitrary: tp acc)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases "cmp tp x")
    case False then show ?thesis by simp
  next
    case True
    define tp' where "tp' = (if mode = Temporal.Past then tp + 1 else tp - 1)"
    have "collect_seq mode tp (x # xs) cmp acc = collect_seq mode tp' xs cmp (acc @ [x])"
      using True by (simp add: tp'_def)
    also have "\<dots> = (acc @ [x]) @ collect_seq mode tp' xs cmp []" using Cons.hyps by blast
    also have "\<dots> = acc @ collect_seq mode tp' xs cmp [x]" using Cons.hyps[of tp' "[x]"] by simp
    also have "\<dots> = acc @ collect_seq mode tp (x # xs) cmp []" using True by (simp add: tp'_def)
    finally show ?thesis .
  qed
qed

(* hence a clean cons-recursion for the acc = [] case *)
lemma cs_Cons:
  "collect_seq Temporal.Past tp (x # xs) (\<lambda>i y. i + 1 = y) []
   = (if Suc tp = x then x # collect_seq Temporal.Past (Suc tp) xs (\<lambda>i y. i + 1 = y) [] else [])"
proof (cases "Suc tp = x")
  case True
  have "collect_seq Temporal.Past tp (x # xs) (\<lambda>i y. i + 1 = y) []
      = collect_seq Temporal.Past (Suc tp) xs (\<lambda>i y. i + 1 = y) [x]" using True by simp
  also have "\<dots> = [x] @ collect_seq Temporal.Past (Suc tp) xs (\<lambda>i y. i + 1 = y) []"
    by (rule collect_seq_acc)
  finally show ?thesis using True by simp
next
  case False then show ?thesis by simp
qed

(* every index in (tp, tp+len] is a collected element, hence in the input list *)
lemma cs_index_mem:
  "tp < j \<Longrightarrow> j \<le> tp + length (collect_seq Temporal.Past tp xs (\<lambda>i y. i + 1 = y) []) \<Longrightarrow> j \<in> set xs"
proof (induct xs arbitrary: tp j)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases "Suc tp = x")
    case False
    with Cons.prems show ?thesis by (simp add: cs_Cons)   (* len = 0, so tp < j \<le> tp is absurd *)
  next
    case True
    with Cons.prems have len: "j \<le> Suc tp + length (collect_seq Temporal.Past (Suc tp) xs (\<lambda>i y. i + 1 = y) [])"
      apply (simp add: cs_Cons)
      by (metis One_nat_def Suc_eq_plus1 add_Suc add_Suc_right append_Cons collect_seq_acc list.size(4))
    show ?thesis
    proof (cases "j = Suc tp")
      case True with \<open>Suc tp = x\<close> show ?thesis by simp
    next
      case False
      with \<open>tp < j\<close> have "Suc tp < j" by simp
      from Cons.hyps[OF this len] show ?thesis by simp
    qed
  qed
qed

(* the payoff *)
lemma get_pseq_run_alpha:
  assumes "set pseq = {j. (proj v, j) \<in> ooov\<alpha>}"
      and "tp < j" and "j \<le> up (get_pseq Temporal.Past tp pseq)"
  shows "(proj v, j) \<in> ooov\<alpha>"
proof -
  have "j \<le> tp + length (collect_seq Temporal.Past tp (filter (\<lambda>i. i > tp) (sort pseq)) (\<lambda>i y. i + 1 = y) [])"
    using assms(3) by (simp add: get_pseq_def)
  from cs_index_mem[OF assms(2) this] have "j \<in> set (filter (\<lambda>i. i > tp) (sort pseq))" .
  then have "j \<in> set pseq" by auto
  with assms(1) show ?thesis by auto
qed

(* converse of cs_index_mem: a consecutive run present in a sorted distinct list is collected *)
lemma cs_run_complete:
  "sorted xs \<Longrightarrow> distinct xs \<Longrightarrow> (\<forall>x\<in>set xs. tp < x) \<Longrightarrow> (\<forall>k. tp < k \<and> k \<le> j \<longrightarrow> k \<in> set xs) \<Longrightarrow>
   j \<le> tp + length (collect_seq Temporal.Past tp xs (\<lambda>i y. i + 1 = y) [])"
proof (induct xs arbitrary: tp j)
  case Nil
  thus ?case by auto
next
  case (Cons x xs)
  show ?case
  proof (cases "tp < j")
    case False thus ?thesis by simp
  next
    case True
    have mem: "tp + 1 \<in> set (x # xs)" using Cons.prems(4) True by auto
    have xeq: "x = tp + 1"
    proof -
      have "x \<le> tp + 1" using mem Cons.prems(1) by auto
      moreover have "tp < x" using Cons.prems(3) by simp
      ultimately show ?thesis by simp
    qed
    have sx: "sorted xs" using Cons.prems(1) by simp
    have dx: "distinct xs" using Cons.prems(2) by simp
    have gx: "\<forall>y\<in>set xs. tp + 1 < y"
    proof
      fix y assume y: "y \<in> set xs"
      have "tp + 1 \<le> y" using Cons.prems(1) xeq y by auto
      moreover have "y \<noteq> tp + 1" using Cons.prems(2) xeq y by auto
      ultimately show "tp + 1 < y" by simp
    qed
    have runx: "\<forall>k. tp + 1 < k \<and> k \<le> j \<longrightarrow> k \<in> set xs"
    proof (intro allI impI)
      fix k assume k: "tp + 1 < k \<and> k \<le> j"
      hence "tp < k" "k \<le> j" by auto
      with Cons.prems(4) have "k \<in> set (x # xs)" by auto
      with k xeq show "k \<in> set xs" by auto
    qed
    from Cons.hyps[OF sx dx gx runx]
    have IH: "j \<le> (tp + 1) + length (collect_seq Temporal.Past (tp + 1) xs (\<lambda>i y. i + 1 = y) [])" .
    have "collect_seq Temporal.Past tp (x # xs) (\<lambda>i y. i + 1 = y) []
            = x # collect_seq Temporal.Past (tp + 1) xs (\<lambda>i y. i + 1 = y) []"
      using xeq cs_Cons by presburger
    thus ?thesis using IH by simp
  qed
qed

lemma get_pseq_run_complete:
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist: "distinct pseq"
      and run: "\<forall>k. tp < k \<and> k \<le> j \<longrightarrow> (proj v, k) \<in> ooov\<alpha>"
  shows "j \<le> up (get_pseq Temporal.Past tp pseq)"
proof -
  let ?xs = "filter (\<lambda>i. i > tp) (sort pseq)"
  have "sorted ?xs" by (simp add: sorted_filter)
  moreover have "distinct ?xs" using dist by (simp)
  moreover have "\<forall>x\<in>set ?xs. tp < x" by auto
  moreover have "\<forall>k. tp < k \<and> k \<le> j \<longrightarrow> k \<in> set ?xs"
    using run inv by auto
  ultimately have "j \<le> tp + length (collect_seq Temporal.Past tp ?xs (\<lambda>i y. i + 1 = y) [])"
    by (rule cs_run_complete)
  thus ?thesis by (simp add: get_pseq_def)
qed

lemma qual_band_le:
  assumes q: "qual_band I obs j r = Ranges.Range l u"
  shows "l \<le> u"
proof (cases r)
  case Empty thus ?thesis using q by (simp add: qual_band_def)
next
  case (Range a b)
  let ?Q = "{i \<in> {a..b}. tp_qualifies I obs j i}"
  have fin: "finite ?Q" by simp
  have ne: "?Q \<noteq> {}" and leq: "l = Min ?Q" and ueq: "u = Max ?Q"
    using q Range by (auto simp: qual_band_def Let_def split: if_splits)
  have "Min ?Q \<le> Max ?Q" using Min_le[OF fin Max_in[OF fin ne]] .
  thus ?thesis using leq ueq by simp
qed

lemma qual_band_run_mono:
  assumes q: "qual_band I obs j (Ranges.Range a x) = Ranges.Range l u"
      and a'a: "a' \<le> a" and xx': "x \<le> x'"
  shows "\<exists>l' u'. qual_band I obs j (Ranges.Range a' x') = Ranges.Range l' u' \<and> l' \<le> l \<and> u \<le> u'"
proof -
  let ?Q = "{i \<in> {a..x}. tp_qualifies I obs j i}"
  let ?Q' = "{i \<in> {a'..x'}. tp_qualifies I obs j i}"
  have fin: "finite ?Q" and fin': "finite ?Q'" by auto
  have ne: "?Q \<noteq> {}" using q by (auto simp: qual_band_def Let_def split: if_splits)
  have lu: "l = Min ?Q" "u = Max ?Q" using q ne by (auto simp: qual_band_def Let_def split: if_splits)
  have sub: "?Q \<subseteq> ?Q'" using a'a xx' by auto
  have ne': "?Q' \<noteq> {}" using ne sub by auto
  have qb': "qual_band I obs j (Ranges.Range a' x') = Ranges.Range (Min ?Q') (Max ?Q')"
    using ne' by (simp add: qual_band_def Let_def)
  have "Min ?Q' \<le> l" unfolding lu(1) using Min_le[OF fin'] Min_in[OF fin ne] sub by blast
  moreover have "u \<le> Max ?Q'" unfolding lu(2) using Max_ge[OF fin'] Max_in[OF fin ne] sub by blast
  ultimately show ?thesis using qb' by blast
qed

lemma qual_band_extend_up:
  assumes q: "qual_band I obs j (Ranges.Range a x) = Ranges.Range l u"
      and xx': "x \<le> x'"
  shows "\<exists>u'. qual_band I obs j (Ranges.Range a x') = Ranges.Range l u' \<and> u \<le> u'"
proof -
  let ?Q = "{i \<in> {a..x}. tp_qualifies I obs j i}"
  let ?Q' = "{i \<in> {a..x'}. tp_qualifies I obs j i}"
  have fin: "finite ?Q" and fin': "finite ?Q'" by auto
  have ne: "?Q \<noteq> {}" using q by (auto simp: qual_band_def Let_def split: if_splits)
  have lu: "l = Min ?Q" "u = Max ?Q" using q ne by (auto simp: qual_band_def Let_def split: if_splits)
  have sub: "?Q \<subseteq> ?Q'" using xx' by auto
  have ne': "?Q' \<noteq> {}" using ne sub by auto
  have qb': "qual_band I obs j (Ranges.Range a x') = Ranges.Range (Min ?Q') (Max ?Q')"
    using ne' by (simp add: qual_band_def Let_def)
  have lx: "l \<le> x" using Min_in[OF fin ne] lu(1) by auto
  have lmin: "Min ?Q' = l"
  proof (rule le_antisym)
    show "Min ?Q' \<le> l" unfolding lu(1) using Min_le[OF fin'] Min_in[OF fin ne] sub by blast
    show "l \<le> Min ?Q'"
    proof (rule Min.boundedI[OF fin' ne'])
      fix q' assume "q' \<in> ?Q'"
      then consider "q' \<in> ?Q" | "x < q'" by force
      thus "l \<le> q'"
      proof cases
        case 1 thus ?thesis unfolding lu(1) using Min_le[OF fin] by simp
      next
        case 2 thus ?thesis using lx by simp
      qed
    qed
  qed
  have "u \<le> Max ?Q'" unfolding lu(2) using Max_ge[OF fin'] Max_in[OF fin ne] sub by blast
  thus ?thesis using qb' lmin by auto
qed

lemma compute_sat_Inr_shape:
  assumes "compute_sat Temporal.Past i I obs pseq = (Inr sat, r)"
  shows "sat = Sat i i (up (get_pseq Temporal.Past i pseq)) (low r) (up r) \<and>
         r = qual_band I obs i (get_pseq Temporal.Past i pseq) \<and>
         low r \<le> up r"
proof -
  from assms
  have rov: "r = qual_band I obs i (get_pseq Temporal.Past i pseq)"
    and sat: "sat = Sat i i (up (get_pseq Temporal.Past i pseq)) (low r) (up r)"
    and ne:  "r \<noteq> Empty"
    by (auto simp: compute_sat_def Let_def split: if_splits)
  have "low r \<le> up r"
  proof (cases r)
    case Empty thus ?thesis using ne by simp
  next
    case (Range l u)
    hence "qual_band I obs i (get_pseq Temporal.Past i pseq) = Ranges.Range l u" using rov by simp
    thus ?thesis using Range qual_band_le by fastforce
  qed
  with rov sat show ?thesis by blast
qed

lemma is_connected_PastD:
  assumes a: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v a"
      and b: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v b"
      and "is_connected Temporal.Past a b"
  shows "lowest_tp a \<le> seq b \<and> lowest_tp b \<le> seq a + 1 \<and>
         lowest_out a \<le> highest_out b \<and> lowest_out b \<le> highest_out a + 1"
proof -
  from a have "lowest_tp a \<le> seq a" "lowest_out a \<le> highest_out a" 
    by (auto simp: wf_Sat_def wf_Sat_pre_def)
  moreover from b have "lowest_tp b \<le> seq b" "lowest_out b \<le> highest_out b" 
    by (auto simp: wf_Sat_def wf_Sat_pre_def)
  ultimately show ?thesis
    using assms(3)
    by (auto simp: is_connected_def past_overlap_pair_def wf_overlapping_def min_def max_def)
qed

lemma wf_Sat_imp_pre: "wf_Sat mode proj I obs ooov\<alpha> ooov\<beta> v s \<Longrightarrow> wf_Sat_pre mode proj I obs ooov\<alpha> ooov\<beta> v s"
  by (simp add: wf_Sat_def)                       \<comment> \<open>now trivial: wf_Sat = pre \<and> \<dots>\<close>

lemma wf_Sat_pre_imp_wf:
  assumes "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      and "{lowest_out s .. highest_out s} =
            {i. \<exists>j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
                    \<and> tp_qualifies I obs j i}"
      and "region_subsumes proj I obs ooov\<alpha> v s"
    shows "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
  using assms by (simp add: wf_Sat_def)
 

lemma wf_Sat_pre_Past_unfold:                      \<comment> \<open>drop the output conjunct\<close>
  "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<longleftrightarrow>
   lowest_tp s \<le> highest_tp s \<and> lowest_out s \<le> highest_out s \<and>
   lowest_tp s \<le> seq s \<and> lowest_tp s \<le> lowest_out s \<and>
   highest_tp s \<le> highest_out s \<and> highest_out s \<le> seq s \<and>
   (v, lowest_tp s) \<in> ooov\<beta> \<and> (v, highest_tp s) \<in> ooov\<beta> \<and>
   (\<forall>i\<in>{lowest_tp s + 1 .. highest_tp s - 1}. (proj v, i) \<in> ooov\<alpha> \<or> (v, i) \<in> ooov\<beta>) \<and>
   (\<forall>i\<in>{highest_tp s + 1 .. seq s}. (proj v, i) \<in> ooov\<alpha>)"
  by (auto simp: wf_Sat_pre_def)

lemma wf_Sat_Past_unfold:
  "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<longleftrightarrow>
   lowest_tp s \<le> highest_tp s \<and> lowest_out s \<le> highest_out s \<and>
   lowest_tp s \<le> seq s \<and> lowest_tp s \<le> lowest_out s \<and>
   highest_tp s \<le> highest_out s \<and> highest_out s \<le> seq s \<and>
   (v, lowest_tp s) \<in> ooov\<beta> \<and> (v, highest_tp s) \<in> ooov\<beta> \<and>
   (\<forall>i\<in>{lowest_tp s + 1 .. highest_tp s - 1}. (proj v, i) \<in> ooov\<alpha> \<or> (v, i) \<in> ooov\<beta>) \<and>
   (\<forall>i\<in>{highest_tp s + 1 .. seq s}. (proj v, i) \<in> ooov\<alpha>) \<and>
   ({lowest_out s .. highest_out s} =
     {i. \<exists>j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
             \<and> tp_qualifies I obs j i})
   \<and> region_subsumes proj I obs ooov\<alpha> v s"
  by (auto simp: wf_Sat_def wf_Sat_pre_def)

lemma qual_band_in_range:
  assumes wf: "wf_obs_seq obs"
  shows "in_range i (qual_band I obs j r) \<longleftrightarrow> in_range i r \<and> tp_qualifies I obs j i"
proof (cases r)
  case Empty thus ?thesis by (simp add: qual_band_def in_range_def)
next
  case (Range a b)
  let ?Q = "{i \<in> {a..b}. tp_qualifies I obs j i}"
  have finQ: "finite ?Q" by simp
  show ?thesis
  proof (cases "?Q = {}")
    case True
    have "\<not> (in_range i r \<and> tp_qualifies I obs j i)"
      using True unfolding Range in_range_def by auto
    thus ?thesis using True Range by (simp add: qual_band_def in_range_def)
  next
    case False
    have qb: "qual_band I obs j r = Ranges.Range (Min ?Q) (Max ?Q)"
      using False Range by (simp add: qual_band_def Let_def)
    have minQ: "Min ?Q \<in> ?Q" by (rule Min_in[OF finQ False])
    have maxQ: "Max ?Q \<in> ?Q" by (rule Max_in[OF finQ False])
    show ?thesis
    proof
      assume "in_range i (qual_band I obs j r)"
      hence bnds: "Min ?Q \<le> i" "i \<le> Max ?Q" unfolding qb in_range_def by auto
      have qi: "tp_qualifies I obs j i"
        using tp_qualifies_contig[OF wf bnds(1) bnds(2)] minQ maxQ by auto
      have "a \<le> Min ?Q" "Max ?Q \<le> b" using minQ maxQ by auto
      hence "in_range i r" using bnds Range by (simp add: in_range_def)
      thus "in_range i r \<and> tp_qualifies I obs j i" using qi by simp
    next
      assume "in_range i r \<and> tp_qualifies I obs j i"
      hence "i \<in> ?Q" unfolding Range in_range_def by auto
      hence "Min ?Q \<le> i \<and> i \<le> Max ?Q" using finQ by auto
      thus "in_range i (qual_band I obs j r)" unfolding qb in_range_def by simp
    qed
  qed
qed

lemmas approximate_ts_mono_wf = approximate_ts_mono

lemma qual_band_min_anchor_mono:
  assumes wfobs: "wf_obs_seq obs"
      and jj': "j \<le> j'"
      and qb:  "qual_band I obs j  r = Ranges.Range l u"
      and qb': "qual_band I obs j' r = Ranges.Range l' u'"
  shows "l \<le> l'"
proof (rule ccontr)
  assume "\<not> l \<le> l'"
  hence ll': "l' < l" by simp
  note mwf = approximate_ts_mono_wf[OF wfobs]
  have lmem: "in_range l (qual_band I obs j r)" using qb qual_band_le[OF qb] by (simp add: in_range_def)
  have l'mem: "in_range l' (qual_band I obs j' r)" using qb' qual_band_le[OF qb'] by (simp add: in_range_def)
  have lq: "tp_qualifies I obs j l"
    using qual_band_in_range[OF wfobs] lmem by auto
  have l'q: "tp_qualifies I obs j' l'" and l'r: "in_range l' r"
    using qual_band_in_range[OF wfobs] l'mem by auto
  have low: "left I = 0 \<or> snd (approximate_ts j obs) + enat (left I) \<le> enat (fst (approximate_ts l' obs))"
  proof (cases "left I = 0")
    case True thus ?thesis by simp
  next
    case False
    have "snd (approximate_ts j' obs) + enat (left I) \<le> enat (fst (approximate_ts l' obs))"
      using l'q False unfolding tp_qualifies_def by auto
    moreover have "snd (approximate_ts j obs) \<le> snd (approximate_ts j' obs)"
      using mwf[OF jj'] by auto
    ultimately show ?thesis by (meson add_right_mono order_trans)
  qed
  have up: "snd (approximate_ts l' obs) \<le> enat (fst (approximate_ts j obs)) + right I"
  proof -
    have "snd (approximate_ts l' obs) \<le> snd (approximate_ts l obs)"
      using mwf[of l' l] ll' by auto
    moreover have "snd (approximate_ts l obs) \<le> enat (fst (approximate_ts j obs)) + right I"
      using lq unfolding tp_qualifies_def by auto
    ultimately show ?thesis by (meson order_trans)
  qed
  have l'qj: "tp_qualifies I obs j l'" unfolding tp_qualifies_def using low up by simp
  have "in_range l' (qual_band I obs j r)"
    using qual_band_in_range[OF wfobs] l'qj l'r by auto
  hence "l \<le> l'" using qb by (simp add: in_range_def)
  with ll' show False by simp
qed

lemma qual_band_max_anchor_mono:
  assumes wfobs: "wf_obs_seq obs"
      and jj': "j \<le> j'"
      and qb:  "qual_band I obs j  r = Ranges.Range l u"
      and qb': "qual_band I obs j' r = Ranges.Range l' u'"
  shows "u \<le> u'"
proof (rule ccontr)
  assume "\<not> u \<le> u'"
  hence uu': "u' < u" by simp
  note mwf = approximate_ts_mono_wf[OF wfobs]
  have umem: "in_range u (qual_band I obs j r)" using qb qual_band_le[OF qb] by (simp add: in_range_def)
  have l'mem: "in_range l' (qual_band I obs j' r)" using qb' qual_band_le[OF qb'] by (simp add: in_range_def)
  have uq: "tp_qualifies I obs j u" and ur: "in_range u r"
    using qual_band_in_range[OF wfobs] umem by auto
  have l'q: "tp_qualifies I obs j' l'" using qual_band_in_range[OF wfobs] l'mem by auto
  have l'u: "l' \<le> u" using qual_band_le[OF qb'] uu' by simp
  have low: "left I = 0 \<or> snd (approximate_ts j' obs) + enat (left I) \<le> enat (fst (approximate_ts u obs))"
  proof (cases "left I = 0")
    case True thus ?thesis by simp
  next
    case False
    have "snd (approximate_ts j' obs) + enat (left I) \<le> enat (fst (approximate_ts l' obs))"
      using l'q False unfolding tp_qualifies_def by auto
    moreover have "enat (fst (approximate_ts l' obs)) \<le> enat (fst (approximate_ts u obs))"
      using mwf[of l' u] l'u by auto
    ultimately show ?thesis by (meson order_trans)
  qed
  have up: "snd (approximate_ts u obs) \<le> enat (fst (approximate_ts j' obs)) + right I"
  proof -
    have "snd (approximate_ts u obs) \<le> enat (fst (approximate_ts j obs)) + right I"
      using uq unfolding tp_qualifies_def by auto
    moreover have "enat (fst (approximate_ts j obs)) + right I \<le> enat (fst (approximate_ts j' obs)) + right I"
      using mwf[OF jj'] by (auto simp: add_right_mono)
    ultimately show ?thesis by (meson order_trans)
  qed
  have uqj': "tp_qualifies I obs j' u" unfolding tp_qualifies_def using low up by simp
  have "in_range u (qual_band I obs j' r)"
    using qual_band_in_range[OF wfobs] uqj' ur by auto
  hence "u \<le> u'" using qb' by (simp add: in_range_def)
  with uu' show False by simp
qed


(* ===== keystone: the singleton Sat from compute_sat (Inr) is wf_Sat for the inserted \<beta> ===== *)
lemma compute_sat_Inr_wf_Sat:
  assumes cs:   "compute_sat Temporal.Past i I obs pseq = (Inr lone, ov)"
      and wfobs: "wf_obs_seq obs"
      and inv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist: "distinct pseq"
  shows "wf_Sat Temporal.Past proj I obs ooov\<alpha> (insert (v,i) ooov\<beta>) v lone"
proof -
  let ?S  = "up (get_pseq Temporal.Past i pseq)"
  from compute_sat_Inr_shape[OF cs]
  have lone_eq: "lone = Sat i i ?S (low ov) (up ov)"
   and ov_eq:   "ov = qual_band I obs i (get_pseq Temporal.Past i pseq)"
   and lohi:    "low ov \<le> up ov" by auto
  have iS: "i \<le> ?S" by (rule up_get_pseq_Past_ge)
  have gp: "get_pseq Temporal.Past i pseq = Range i ?S" by (simp add: get_pseq_def)
  have ne: "ov \<noteq> Empty" using cs by (auto simp: compute_sat_def Let_def split: if_splits)
  obtain lo hi where ov_R: "ov = Range lo hi" using ne by (cases ov) auto
  have low_ov: "low ov = lo" and up_ov: "up ov = hi" using ov_R by simp_all
  have memiff: "\<And>q. in_range q ov \<longleftrightarrow> (i \<le> q \<and> q \<le> ?S \<and> tp_qualifies I obs i q)"
    unfolding ov_eq using qual_band_in_range[OF wfobs] 
    apply (auto simp: in_range_def)
      apply (metis Ranges.simps(5) gp)
     apply (metis Ranges.case_eq_if)
    by (metis Ranges.simps(5) gp)
  have lo_mem: "in_range lo ov" and hi_mem: "in_range hi ov"
    using ov_R lohi low_ov up_ov by (simp_all add: in_range_def)
  have ilo: "i \<le> low ov" using memiff[of lo] lo_mem low_ov by simp
  have ihi: "i \<le> up ov" using ilo lohi by simp
  have hiS: "up ov \<le> ?S" using memiff[of hi] hi_mem up_ov by simp
  have alpha: "\<And>k. i < k \<Longrightarrow> k \<le> ?S \<Longrightarrow> (proj v, k) \<in> ooov\<alpha>"
    using inv by (rule get_pseq_run_alpha)
  have complete: "\<And>q. i \<le> q \<Longrightarrow> (\<forall>k\<in>{i+1..q}. (proj v, k) \<in> ooov\<alpha>) \<Longrightarrow> q \<le> ?S"
  proof -
    fix q assume "i \<le> q" and run: "\<forall>k\<in>{i+1..q}. (proj v, k) \<in> ooov\<alpha>"
    have "\<forall>k. i < k \<and> k \<le> q \<longrightarrow> (proj v, k) \<in> ooov\<alpha>" using run by auto
    thus "q \<le> ?S" by (rule get_pseq_run_complete[where proj=proj and v=v, OF inv dist])
  qed
  have ext: "\<forall>k\<in>{i+1..?S}. (proj v, k) \<in> ooov\<alpha>" using alpha by auto
  have pre: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> (insert (v,i) ooov\<beta>) v lone"
    unfolding lone_eq wf_Sat_pre_Past_unfold Sat.sel
    using iS lohi ilo ihi hiS ext by auto
  have out: "{lowest_out lone .. highest_out lone} =
      {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
              \<and> tp_qualifies I obs j q}"
  proof (rule set_eqI)
    fix q
    have sl: "lowest_out lone = low ov" "highest_out lone = up ov"
             "lowest_tp lone = i" "highest_tp lone = i" by (simp_all add: lone_eq)
    show "(q \<in> {lowest_out lone .. highest_out lone})
        = (q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
                       \<and> tp_qualifies I obs j q})"
    proof
      assume "q \<in> {lowest_out lone .. highest_out lone}"
      hence "in_range q ov" using sl low_ov up_ov ov_R by (simp add: in_range_def)
      hence iq: "i \<le> q" and qS: "q \<le> ?S" and tq: "tp_qualifies I obs i q" using memiff by auto
      have "(v,q,i) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>)"
        using iq qS alpha by (auto simp: SEQ_def)
      thus "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
                       \<and> tp_qualifies I obs j q}" using sl tq by auto
    next
      assume "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
                       \<and> tp_qualifies I obs j q}"
      then obtain j where seq: "(v,q,j) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>)"
        and ji: "j = i" and tq: "tp_qualifies I obs i q" using sl by auto
      from seq ji have iq: "i \<le> q" and run: "\<forall>k\<in>{i+1..q}. (proj v, k) \<in> ooov\<alpha>"
        by (auto simp: SEQ_def)
      have qS: "q \<le> ?S" using iq run by (rule complete)
      have "in_range q ov" using memiff iq qS tq by auto
      thus "q \<in> {lowest_out lone .. highest_out lone}" using sl ov_R low_ov up_ov by (simp add: in_range_def)
    qed
  qed
  have rs: "region_subsumes proj I obs ooov\<alpha> v lone"
    unfolding region_subsumes_def lone_eq Sat.sel
  proof (intro allI impI, elim conjE)
    fix tp q
    assume tlo: "i \<le> tp" and thi: "tp \<le> i" and tq: "tp \<le> q"
       and ir: "tp_qualifies I obs tp q"
       and run: "\<forall>k\<in>{tp+1..<q+1}. (proj v, k) \<in> ooov\<alpha>"
    have tpi: "tp = i" using tlo thi by simp
    have iq: "i \<le> q" using tq tpi by simp
    have run': "\<forall>k\<in>{i+1..q}. (proj v, k) \<in> ooov\<alpha>" using run tpi by auto
    have qS: "q \<le> ?S" using iq run' by (rule complete)
    have "in_range q ov" using memiff iq qS ir tpi by auto
    thus "low ov \<le> q \<and> q \<le> up ov" using ov_R low_ov up_ov by (simp add: in_range_def)
  qed
  show ?thesis using pre out rs by (rule wf_Sat_pre_imp_wf)
qed

lemma overlapping_Empty_disjoint:
  assumes "overlapping (Range a b) (Range c d) = Empty"
  shows "{a..b} \<inter> {c..d} = {}"
proof (rule ccontr)
  assume "{a..b} \<inter> {c..d} \<noteq> {}"
  hence "overlapping (Range a b) (Range c d)
           = Range (Min ({a..b} \<inter> {c..d})) (Max ({a..b} \<inter> {c..d}))"
    by (simp add: overlapping_def Let_def is_empty_def)
  with assms show False by simp
qed

(* ===== companion to the keystone: compute_sat (Inl) means tp i produces NO output ===== *)
lemma compute_sat_Inl_no_out:
  assumes cs:   "compute_sat Temporal.Past i I obs pseq = (Inl sq, ov)"
      and wfobs: "wf_obs_seq obs"
      and inv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist: "distinct pseq"
  shows "\<not> (\<exists>k. (v,k,i) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>)
                \<and> tp_qualifies I obs i k)"
proof
  let ?S = "up (get_pseq Temporal.Past i pseq)"
  assume "\<exists>k. (v,k,i) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>) \<and> tp_qualifies I obs i k"
  then obtain k where seqk: "(v,k,i) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>)"
    and tqk: "tp_qualifies I obs i k" by blast
  from seqk have ik: "i \<le> k" and run: "\<forall>m\<in>{i+1..<k+1}. (proj v,m) \<in> ooov\<alpha>"
    by (auto simp: SEQ_def)
  have kS: "k \<le> ?S"
  proof -
    have "\<forall>m. i < m \<and> m \<le> k \<longrightarrow> (proj v,m) \<in> ooov\<alpha>" using run by auto
    thus "k \<le> ?S" by (rule get_pseq_run_complete[where proj=proj and v=v, OF inv dist])
  qed
  have gp: "get_pseq Temporal.Past i pseq = Range i ?S" by (simp add: get_pseq_def)
  have ov_emp: "qual_band I obs i (get_pseq Temporal.Past i pseq) = Empty"
    using cs by (auto simp: compute_sat_def Let_def split: if_splits)
  have "in_range k (qual_band I obs i (get_pseq Temporal.Past i pseq))"
    using qual_band_in_range[OF wfobs] ik kS tqk 
    apply (auto simp: in_range_def)
    by (metis gp Ranges.simps(5))
  thus False using ov_emp by (simp add: in_range_def)
qed

lemma compute_sat_Inr_wf_Sat_mem:
  assumes cs:   "compute_sat Temporal.Past i I obs pseq = (Inr lone, ov)"
      and wfobs: "wf_obs_seq obs"
      and inv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist: "distinct pseq"
      and mem:  "(v, i) \<in> ooov\<beta>"
  shows "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v lone"
proof -
  have e: "insert (v, i) ooov\<beta> = ooov\<beta>" using mem by blast
  have "wf_Sat Temporal.Past proj I obs ooov\<alpha> (insert (v, i) ooov\<beta>) v lone"
    using cs wfobs inv dist by (rule compute_sat_Inr_wf_Sat)
  thus ?thesis using e by simp
qed

lemma wf_Sat_covers:
  assumes "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      and "lowest_tp s \<le> i" "i \<le> seq s"
  shows "(proj v, i) \<in> ooov\<alpha> \<or> (v, i) \<in> ooov\<beta>"
proof (cases "highest_tp s < i")
  case True with assms show ?thesis by (force simp: wf_Sat_def wf_Sat_pre_def)
next
  case False 
  with assms have "i = lowest_tp s \<or> i = highest_tp s \<or> (lowest_tp s < i \<and> i < highest_tp s)"
    by linarith
  with assms show ?thesis by (force simp: wf_Sat_def wf_Sat_pre_def)
qed

lemma is_connected_mono:
  assumes c:  "is_connected Temporal.Past x y"
      and x1: "lowest_tp x \<le> seq x" and x2: "lowest_out x \<le> highest_out x"
      and b1: "lowest_tp big \<le> lowest_tp x" and b2: "seq x \<le> seq big"
      and b3: "lowest_out big \<le> lowest_out x" and b4: "highest_out x \<le> highest_out big"
  shows "is_connected Temporal.Past big y"
proof -
  from c have
        c1: "min (lowest_tp x) (seq x + 1) \<le> max (lowest_tp y) (seq y)"
    and c2: "min (lowest_tp y) (seq y) \<le> max (lowest_tp x) (seq x + 1)"
    and c3: "min (lowest_out x) (highest_out x + 1) \<le> max (lowest_out y) (highest_out y)"
    and c4: "min (lowest_out y) (highest_out y) \<le> max (lowest_out x) (highest_out x + 1)"
    by (auto simp: is_connected_def past_overlap_pair_def wf_overlapping_def)
  show ?thesis
    unfolding is_connected_def past_overlap_pair_def wf_overlapping_def
    using c1 c2 c3 c4 x1 x2 b1 b2 b3 b4 by (auto simp: min_def max_def)
qed

text \<open>Second-argument companion of @{thm is_connected_mono}: connection is preserved when the OTHER
  Sat is widened to a containing one.  Used to lift "x connects to a cluster element y" to "x connects
  to the merge cc \<supseteq> y" in the cluster-merge wf proof.\<close>
lemma is_connected_mono_snd:
  assumes c:  "is_connected Temporal.Past x y"
      and y1: "lowest_tp y \<le> seq y" and y2: "lowest_out y \<le> highest_out y"
      and b1: "lowest_tp big \<le> lowest_tp y" and b2: "seq y \<le> seq big"
      and b3: "lowest_out big \<le> lowest_out y" and b4: "highest_out y \<le> highest_out big"
  shows "is_connected Temporal.Past x big"
proof -
  from c have
        c1: "min (lowest_tp x) (seq x + 1) \<le> max (lowest_tp y) (seq y)"
    and c2: "min (lowest_tp y) (seq y) \<le> max (lowest_tp x) (seq x + 1)"
    and c3: "min (lowest_out x) (highest_out x + 1) \<le> max (lowest_out y) (highest_out y)"
    and c4: "min (lowest_out y) (highest_out y) \<le> max (lowest_out x) (highest_out x + 1)"
    by (auto simp: is_connected_def past_overlap_pair_def wf_overlapping_def)
  show ?thesis
    unfolding is_connected_def past_overlap_pair_def wf_overlapping_def
    using c1 c2 c3 c4 y1 y2 b1 b2 b3 b4 by (auto simp: min_def max_def)
qed

lemma merge_run_connects:
  assumes conn_def: "connecting = map (\<lambda>s. is_connected mode sat s) sats"
  shows "\<forall>x \<in> set (map snd (takeWhile (\<lambda>(b, s). b) (dropWhile (\<lambda>(b, s). \<not> b) (zip connecting sats)))).
           is_connected mode sat x"
proof
  fix x assume "x \<in> set (map snd (takeWhile (\<lambda>(b, s). b) (dropWhile (\<lambda>(b, s). \<not> b) (zip connecting sats))))"
  then obtain b where bs: "(b, x) \<in> set (takeWhile (\<lambda>(b, s). b) (dropWhile (\<lambda>(b, s). \<not> b) (zip connecting sats)))"
    by auto
  from set_takeWhileD[OF bs] have b_true: "b"
    and indrop: "(b, x) \<in> set (dropWhile (\<lambda>(b, s). \<not> b) (zip connecting sats))" by auto
  from indrop set_dropWhile_subset have "(b, x) \<in> set (zip connecting sats)"
    by fast
  then have "b = is_connected mode sat x" unfolding conn_def by (rule in_zip_map_self)
  with b_true show "is_connected mode sat x" by simp
qed

lemma is_connected_PastD':
  assumes "lowest_tp a \<le> seq a" "lowest_out a \<le> highest_out a"
      and "lowest_tp b \<le> seq b" "lowest_out b \<le> highest_out b"
      and "is_connected Temporal.Past a b"
  shows "lowest_tp a \<le> seq b \<and> lowest_tp b \<le> seq a + 1 \<and>
         lowest_out a \<le> highest_out b \<and> lowest_out b \<le> highest_out a + 1"
  using assms by (auto simp: is_connected_def past_overlap_pair_def wf_overlapping_def min_def max_def)

lemma wf_Sat_pre_covers:
  assumes "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      and "lowest_tp s \<le> i" "i \<le> seq s"
  shows "(proj v, i) \<in> ooov\<alpha> \<or> (v, i) \<in> ooov\<beta>"
proof (cases "highest_tp s < i")
  case True
  with assms show ?thesis by (force simp: wf_Sat_pre_def)
next
  case False
  with assms have "i = lowest_tp s \<or> i = highest_tp s \<or> (lowest_tp s < i \<and> i < highest_tp s)"
    by linarith
  with assms show ?thesis by (force simp: wf_Sat_pre_def)
qed

lemma merge_sat_pre:
  assumes a: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v a"
      and b: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v b"
      and c: "is_connected Temporal.Past a b"
  shows "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (fst (merge_sat Temporal.Past a b))"
proof -
  have aF: "lowest_tp a \<le> highest_tp a" "lowest_out a \<le> highest_out a"
           "lowest_tp a \<le> seq a" "lowest_tp a \<le> lowest_out a"
           "highest_tp a \<le> highest_out a" "highest_out a \<le> seq a"
           "(v, lowest_tp a) \<in> ooov\<beta>" "(v, highest_tp a) \<in> ooov\<beta>"
           "\<forall>i\<in>{lowest_tp a + 1 .. highest_tp a - 1}. (proj v, i) \<in> ooov\<alpha> \<or> (v, i) \<in> ooov\<beta>"
           "\<forall>i\<in>{highest_tp a + 1 .. seq a}. (proj v, i) \<in> ooov\<alpha>"
    using a by (auto simp: wf_Sat_pre_def)
  have bF: "lowest_tp b \<le> highest_tp b" "lowest_out b \<le> highest_out b"
           "lowest_tp b \<le> seq b" "lowest_tp b \<le> lowest_out b"
           "highest_tp b \<le> highest_out b" "highest_out b \<le> seq b"
           "(v, lowest_tp b) \<in> ooov\<beta>" "(v, highest_tp b) \<in> ooov\<beta>"
           "\<forall>i\<in>{lowest_tp b + 1 .. highest_tp b - 1}. (proj v, i) \<in> ooov\<alpha> \<or> (v, i) \<in> ooov\<beta>"
           "\<forall>i\<in>{highest_tp b + 1 .. seq b}. (proj v, i) \<in> ooov\<alpha>"
    using b by (auto simp: wf_Sat_pre_def)
  from is_connected_PastD'[OF aF(3) aF(2) bF(3) bF(2) c]
  have laD: "lowest_tp a \<le> seq b" and lbD: "lowest_tp b \<le> seq a + 1"
   and oalD: "lowest_out a \<le> highest_out b" and oblD: "lowest_out b \<le> highest_out a + 1"
    by auto
  have ha_sa: "highest_tp a \<le> seq a" using aF(5) aF(6) by simp
  have hb_sb: "highest_tp b \<le> seq b" using bF(5) bF(6) by simp
  have GAP: "\<forall>i\<in>{min (lowest_tp a) (lowest_tp b) + 1 .. max (highest_tp a) (highest_tp b) - 1}.
               (proj v, i) \<in> ooov\<alpha> \<or> (v, i) \<in> ooov\<beta>"
  proof
    fix i assume "i \<in> {min (lowest_tp a) (lowest_tp b) + 1 .. max (highest_tp a) (highest_tp b) - 1}"
    then have mem: "i \<in> {lowest_tp a .. seq a} \<or> i \<in> {lowest_tp b .. seq b}"
      using laD lbD ha_sa hb_sb aF(1) bF(1)
      apply (auto simp: min_def max_def) 
       apply (metis (full_types) Suc_leD)
      by (metis (full_types) diff_le_self le_trans)
    then show "(proj v, i) \<in> ooov\<alpha> \<or> (v, i) \<in> ooov\<beta>"
    proof
      assume "i \<in> {lowest_tp a .. seq a}"
      then show ?thesis using wf_Sat_pre_covers[OF a] by auto
    next
      assume "i \<in> {lowest_tp b .. seq b}"
      then show ?thesis using wf_Sat_pre_covers[OF b] by auto
    qed
  qed
  have EXT: "\<forall>i\<in>{max (highest_tp a) (highest_tp b) + 1 .. max (seq a) (seq b)}. (proj v, i) \<in> ooov\<alpha>"
  proof
    fix i assume "i \<in> {max (highest_tp a) (highest_tp b) + 1 .. max (seq a) (seq b)}"
    then have "i \<in> {highest_tp a + 1 .. seq a} \<or> i \<in> {highest_tp b + 1 .. seq b}"
      apply (auto simp: max_def)
         apply (metis (full_types))
        apply (smt (verit, best) nat_int_comparison(3) of_nat_Suc)
      using dual_order.trans apply fastforce
      by (metis (full_types))
    then show "(proj v, i) \<in> ooov\<alpha>" using aF(10) bF(10) by blast
  qed
  have meq: "fst (merge_sat Temporal.Past a b)
     = Sat (min (lowest_tp a) (lowest_tp b)) (max (highest_tp a) (highest_tp b))
           (max (seq a) (seq b)) (min (lowest_out a) (lowest_out b)) (max (highest_out a) (highest_out b))"
    by (simp add: merge_sat_def)
  show ?thesis
    apply (unfold meq wf_Sat_pre_Past_unfold Sat.sel)
    apply (intro conjI)
    subgoal using aF(1) bF(1) by (auto simp: min_def max_def)
    subgoal using aF(2) bF(2) by (auto simp: min_def max_def)
    subgoal using aF(3) bF(3) by (auto simp: min_def max_def)
    subgoal using aF(4) bF(4) by (auto simp: min_def max_def)
    subgoal using aF(5) bF(5) by (auto simp: min_def max_def)
    subgoal using aF(6) bF(6) by (auto simp: min_def max_def)
    subgoal using aF(7) bF(7) by (auto simp: min_def max_def)
    subgoal using aF(8) bF(8) by (auto simp: min_def max_def)
    subgoal by (rule GAP)
    subgoal by (rule EXT)
    done
qed


lemma gapfree_mono:
  assumes "\<forall>a\<in>S. \<forall>b\<in>S. \<forall>j. highest_tp a < j \<and> j < lowest_tp b
              \<and> active_beta proj ooov\<alpha> ooov\<beta> I obs v j \<longrightarrow> (v, j) \<notin> ooov\<beta>"
      and "\<forall>a'\<in>S'. \<exists>a\<in>S. highest_tp a \<le> highest_tp a'"
      and "\<forall>b'\<in>S'. \<exists>b\<in>S. lowest_tp b' \<le> lowest_tp b"
  shows "\<forall>a\<in>S'. \<forall>b\<in>S'. \<forall>j. highest_tp a < j \<and> j < lowest_tp b
              \<and> active_beta proj ooov\<alpha> ooov\<beta> I obs v j \<longrightarrow> (v, j) \<notin> ooov\<beta>"
proof (intro ballI allI impI)
  fix a' b' j
  assume a': "a' \<in> S'" and b': "b' \<in> S'"
     and h: "highest_tp a' < j \<and> j < lowest_tp b'
             \<and> active_beta proj ooov\<alpha> ooov\<beta> I obs v j"
  from a' assms(2) obtain a where a: "a \<in> S" and a_le: "highest_tp a \<le> highest_tp a'" by blast
  from b' assms(3) obtain b where b: "b \<in> S" and b_le: "lowest_tp b' \<le> lowest_tp b" by blast
  from h a_le have "highest_tp a < j" by linarith
  moreover from h b_le have "j < lowest_tp b" by linarith
  moreover from h have "active_beta proj ooov\<alpha> ooov\<beta> I obs v j" by simp
  ultimately show "(v, j) \<notin> ooov\<beta>" using assms(1) a b by blast
qed

lemma merge_sat_output:
  assumes a: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v a"
      and b: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v b"
      and c: "is_connected Temporal.Past a b"
      and nogap:  "\<forall>j. highest_tp a < j \<and> j < lowest_tp b
                       \<and> active_beta proj ooov\<alpha> ooov\<beta> I obs v j \<longrightarrow> (v, j) \<notin> ooov\<beta>"
      and nogap': "\<forall>j. highest_tp b < j \<and> j < lowest_tp a
                       \<and> active_beta proj ooov\<alpha> ooov\<beta> I obs v j \<longrightarrow> (v, j) \<notin> ooov\<beta>"
     shows "{lowest_out (fst (merge_sat Temporal.Past a b)) .. highest_out (fst (merge_sat Temporal.Past a b))}
       = {i. \<exists>j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>
                  \<and> lowest_tp (fst (merge_sat Temporal.Past a b)) \<le> j
                  \<and> j \<le> highest_tp (fst (merge_sat Temporal.Past a b))
                  \<and> tp_qualifies I obs j i}"
proof -
  let ?r = "fst (merge_sat Temporal.Past a b)"
  have meq: "?r = Sat (min (lowest_tp a) (lowest_tp b)) (max (highest_tp a) (highest_tp b))
                      (max (seq a) (seq b))
                      (min (lowest_out a) (lowest_out b)) (max (highest_out a) (highest_out b))"
    by (simp add: merge_sat_def)
  have aF: "lowest_out a \<le> highest_out a" "lowest_tp a \<le> seq a" "lowest_tp a \<le> highest_tp a"
    using a by (auto simp: wf_Sat_def wf_Sat_pre_def)
  have bF: "lowest_out b \<le> highest_out b" "lowest_tp b \<le> seq b" "lowest_tp b \<le> highest_tp b"
    using b by (auto simp: wf_Sat_def wf_Sat_pre_def)
  have aOut: "{lowest_out a..highest_out a} =
    {i. \<exists>j. (v,i,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp a \<le> j \<and> j \<le> highest_tp a
            \<and> tp_qualifies I obs j i}"
    using a by (simp add: wf_Sat_def)
  have bOut: "{lowest_out b..highest_out b} =
    {i. \<exists>j. (v,i,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp b \<le> j \<and> j \<le> highest_tp b
            \<and> tp_qualifies I obs j i}"
    using b by (simp add: wf_Sat_def)
  from is_connected_PastD'[OF aF(2) aF(1) bF(2) bF(1) c]
  have oalD: "lowest_out a \<le> highest_out b"
   and oblD: "lowest_out b \<le> highest_out a + 1"
    by auto
  have ranges: "{min (lowest_out a) (lowest_out b) .. max (highest_out a) (highest_out b)}
              = {lowest_out a..highest_out a} \<union> {lowest_out b..highest_out b}"
    using oalD oblD aF(1) bF(1) by (auto simp: min_def max_def)
  show ?thesis
  proof (rule set_eqI)
    fix i
    have lhs_eq: "(i \<in> {lowest_out ?r..highest_out ?r}) =
                  (i \<in> {lowest_out a..highest_out a} \<or> i \<in> {lowest_out b..highest_out b})"
      using ranges by (simp add: meq)
    show "(i \<in> {lowest_out ?r..highest_out ?r}) =
          (i \<in> {i. \<exists>j. (v,i,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>
                       \<and> lowest_tp ?r \<le> j \<and> j \<le> highest_tp ?r
                       \<and> tp_qualifies I obs j i})"
    proof
      assume "i \<in> {lowest_out ?r..highest_out ?r}"
      with lhs_eq have "i \<in> {lowest_out a..highest_out a} \<or> i \<in> {lowest_out b..highest_out b}" by simp
      then show "i \<in> {i. \<exists>j. (v,i,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>
                              \<and> lowest_tp ?r \<le> j \<and> j \<le> highest_tp ?r
                              \<and> tp_qualifies I obs j i}"
        unfolding meq Sat.sel
        using aOut bOut by (auto simp: min_def max_def)
    next
      assume RHS: "i \<in> {i. \<exists>j. (v,i,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>
                                \<and> lowest_tp ?r \<le> j \<and> j \<le> highest_tp ?r
                                \<and> tp_qualifies I obs j i}"
      then obtain j where j: "(v,i,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
                       and jlo: "min (lowest_tp a) (lowest_tp b) \<le> j"
                       and jhi: "j \<le> max (highest_tp a) (highest_tp b)"
                       and irng: "tp_qualifies I obs j i"
        by (auto simp: meq)
      from j have jbeta: "(v, j) \<in> ooov\<beta>" by (simp add: SEQ_def)
      consider (Ain) "lowest_tp a \<le> j \<and> j \<le> highest_tp a"
             | (Bin) "lowest_tp b \<le> j \<and> j \<le> highest_tp b"
             | (Gap) "highest_tp a < j \<and> j < lowest_tp b \<or> highest_tp b < j \<and> j < lowest_tp a"
        using jlo jhi aF(3) bF(3) 
        apply (auto simp: min_def max_def)
        by (metis (full_types) leI)
      then show "i \<in> {lowest_out ?r..highest_out ?r}"
      proof cases
        case Ain
        with j irng have "i \<in> {lowest_out a..highest_out a}" using aOut by auto
        then show ?thesis using lhs_eq by simp
      next
        case Bin
        with j irng have "i \<in> {lowest_out b..highest_out b}" using bOut by auto
        then show ?thesis using lhs_eq by simp
      next
        case Gap
        have active_j: "active_beta proj ooov\<alpha> ooov\<beta> I obs v j"
        unfolding active_beta_def using j irng by blast
        with Gap jbeta nogap nogap' show ?thesis by blast
      qed
    qed
  qed
qed


lemma approximation_subsume:
  assumes wf: "wf_obs_seq obs" and jle1: "j1 \<le> j" and jle2: "j \<le> j2"
      and q1: "tp_qualifies I obs j1 i"
      and q2: "tp_qualifies I obs j2 i"
  shows "tp_qualifies I obs j i"
proof -
  have m1: "fst (approximate_ts j1 obs) \<le> fst (approximate_ts j obs)"
           "snd (approximate_ts j1 obs) \<le> snd (approximate_ts j obs)"
    using approximate_ts_mono_wf[OF wf jle1] by auto
  have m2: "fst (approximate_ts j obs) \<le> fst (approximate_ts j2 obs)"
           "snd (approximate_ts j obs) \<le> snd (approximate_ts j2 obs)"
    using approximate_ts_mono_wf[OF wf jle2] by auto
  have L: "left I = 0 \<or> snd (approximate_ts j obs) + enat (left I) \<le> enat (fst (approximate_ts i obs))"
  proof (cases "left I = 0")
    case True thus ?thesis by simp
  next
    case False
    hence "snd (approximate_ts j2 obs) + enat (left I) \<le> enat (fst (approximate_ts i obs))"
      using q2 unfolding tp_qualifies_def by auto
    moreover have "snd (approximate_ts j obs) + enat (left I) \<le> snd (approximate_ts j2 obs) + enat (left I)"
      using m2(2) by (simp add: add_right_mono)
    ultimately show ?thesis by (meson order_trans)
  qed
  have R: "snd (approximate_ts i obs) \<le> enat (fst (approximate_ts j obs)) + right I"
  proof -
    have "snd (approximate_ts i obs) \<le> enat (fst (approximate_ts j1 obs)) + right I"
      using q1 unfolding tp_qualifies_def by auto
    moreover have "enat (fst (approximate_ts j1 obs)) + right I \<le> enat (fst (approximate_ts j obs)) + right I"
      using m1(1) by (simp add: add_right_mono)
    ultimately show ?thesis by (meson order_trans)
  qed
  show ?thesis unfolding tp_qualifies_def using L R by simp
qed

(* [obs-model checkpoint: InfInterval-qualifier fix \<Rightarrow> narrow/Range_le/endpoint_mono/subsume reprocessed] *)

text \<open>The linchpin: resolving a TS-input only GROWS the approximation (obs-refinement monotonicity).
  Combines (A) @{thm approximate_ts_insert_narrow} (the ts-window widens) with the obs-refinement
  qtps growth @{thm qtps_seq_insert_mono} and window-widening @{thm qtps_widen_mono}.\<close>
lemma approximation_obs_mono:
  assumes wf:     "wf_obs_seq obs"
    and notlit:   "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
    and tslo:     "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
    and tshi:     "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    and ir:       "tp_qualifies I obs j i"
  shows "tp_qualifies I (insert_into_obsseq tp ts obs) j i"
proof -
  let ?obs' = "insert_into_obsseq tp ts obs"
  have nj: "fst (approximate_ts j obs) \<le> fst (approximate_ts j ?obs')
          \<and> snd (approximate_ts j ?obs') \<le> snd (approximate_ts j obs)"
    by (rule approximate_ts_insert_narrow[OF wf notlit tslo tshi])
  have ni: "fst (approximate_ts i obs) \<le> fst (approximate_ts i ?obs')
          \<and> snd (approximate_ts i ?obs') \<le> snd (approximate_ts i obs)"
    by (rule approximate_ts_insert_narrow[OF wf notlit tslo tshi])
  have L: "left I = 0 \<or> snd (approximate_ts j ?obs') + enat (left I) \<le> enat (fst (approximate_ts i ?obs'))"
  proof (cases "left I = 0")
    case True thus ?thesis by simp
  next
    case False
    hence "snd (approximate_ts j obs) + enat (left I) \<le> enat (fst (approximate_ts i obs))"
      using ir unfolding tp_qualifies_def by auto
    moreover have "snd (approximate_ts j ?obs') + enat (left I) \<le> snd (approximate_ts j obs) + enat (left I)"
      using nj by (simp add: add_right_mono)
    moreover have "enat (fst (approximate_ts i obs)) \<le> enat (fst (approximate_ts i ?obs'))"
      using ni by simp
    ultimately show ?thesis by (meson order_trans)
  qed
  have R: "snd (approximate_ts i ?obs') \<le> enat (fst (approximate_ts j ?obs')) + right I"
  proof -
    have "snd (approximate_ts i obs) \<le> enat (fst (approximate_ts j obs)) + right I"
      using ir unfolding tp_qualifies_def by auto
    moreover have "snd (approximate_ts i ?obs') \<le> snd (approximate_ts i obs)" using ni by simp
    moreover have "enat (fst (approximate_ts j obs)) + right I \<le> enat (fst (approximate_ts j ?obs')) + right I"
      using nj by (simp add: add_right_mono)
    ultimately show ?thesis by (meson order_trans)
  qed
  show ?thesis unfolding tp_qualifies_def using L R by simp
qed

lemma gap_subsume_dir:
  assumes wfx:  "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      and wfy:  "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v y"
      and wfobs: "wf_obs_seq obs"
      and ordx: "highest_tp x < tp" and ordy: "tp < lowest_tp y"
      and reach: "tp \<le> seq x"
      and seam:  "lowest_out y \<le> highest_out x + 1"
      and ti: "tp \<le> i" and ir: "tp_qualifies I obs tp i"
      and al: "\<forall>k\<in>{tp+1..<i+1}. (proj v, k) \<in> ooov\<alpha>"
  shows "(lowest_out x \<le> i \<and> i \<le> highest_out x) \<or> (lowest_out y \<le> i \<and> i \<le> highest_out y)"
proof -
  note mwf = approximate_ts_mono_wf[OF wfobs]
  from wfx have xbeta: "(v, highest_tp x) \<in> ooov\<beta>"
    and xreach: "\<forall>k\<in>{highest_tp x+1..seq x}. (proj v, k) \<in> ooov\<alpha>"
    and xlohi: "lowest_out x \<le> highest_out x" and xtp: "lowest_tp x \<le> highest_tp x"
    by (auto simp: wf_Sat_Past_unfold)
  from wfx have x_out: "{lowest_out x .. highest_out x} =
      {i. \<exists>j. (v,i,j)\<in>SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp x \<le> j \<and> j \<le> highest_tp x \<and> tp_qualifies I obs j i}"
    by (simp add: wf_Sat_Past_unfold)
  from wfy have ybeta: "(v, lowest_tp y) \<in> ooov\<beta>" and ylohi: "lowest_out y \<le> highest_out y"
    and yltlo: "lowest_tp y \<le> lowest_out y" and ytp: "lowest_tp y \<le> highest_tp y"
    by (auto simp: wf_Sat_Past_unfold)
  from wfy have y_out: "{lowest_out y .. highest_out y} =
      {i. \<exists>j. (v,i,j)\<in>SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp y \<le> j \<and> j \<le> highest_tp y \<and> tp_qualifies I obs j i}"
    by (simp add: wf_Sat_Past_unfold)
  have "highest_out x \<in> {lowest_out x .. highest_out x}" using xlohi by simp
  with x_out obtain jx where jx: "(v, highest_out x, jx) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
      "lowest_tp x \<le> jx" "jx \<le> highest_tp x" "tp_qualifies I obs jx (highest_out x)" by auto
  have "lowest_out y \<in> {lowest_out y .. highest_out y}" using ylohi by simp
  with y_out obtain jy where jy: "(v, lowest_out y, jy) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
      "lowest_tp y \<le> jy" "jy \<le> highest_tp y" "tp_qualifies I obs jy (lowest_out y)" by auto
  show ?thesis
  proof (cases "i \<le> highest_out x")
    case True
    have L: "left I = 0 \<or> snd (approximate_ts (highest_tp x) obs) + enat (left I) \<le> enat (fst (approximate_ts i obs))"
    proof (cases "left I = 0")
      case True thus ?thesis by simp
    next
      case False
      hence irL: "snd (approximate_ts tp obs) + enat (left I) \<le> enat (fst (approximate_ts i obs))"
        using ir unfolding tp_qualifies_def by auto
      have "snd (approximate_ts (highest_tp x) obs) \<le> snd (approximate_ts tp obs)"
        using mwf[of "highest_tp x" tp] ordx by auto
      hence "snd (approximate_ts (highest_tp x) obs) + enat (left I) \<le> snd (approximate_ts tp obs) + enat (left I)"
        by (simp add: add_right_mono)
      thus ?thesis using irL by (meson order_trans)
    qed
    have R: "snd (approximate_ts i obs) \<le> enat (fst (approximate_ts (highest_tp x) obs)) + right I"
    proof -
      have "snd (approximate_ts i obs) \<le> snd (approximate_ts (highest_out x) obs)"
        using mwf[of i "highest_out x"] True by auto
      moreover have "snd (approximate_ts (highest_out x) obs) \<le> enat (fst (approximate_ts jx obs)) + right I"
        using jx(4) unfolding tp_qualifies_def by auto
      moreover have "enat (fst (approximate_ts jx obs)) + right I \<le> enat (fst (approximate_ts (highest_tp x) obs)) + right I"
        using mwf[of jx "highest_tp x"] jx(3) by (auto simp: add_right_mono)
      ultimately show ?thesis by (meson order_trans)
    qed
    have tqx: "tp_qualifies I obs (highest_tp x) i" unfolding tp_qualifies_def using L R by simp
    have areach: "\<forall>k\<in>{highest_tp x+1..<i+1}. (proj v,k)\<in>ooov\<alpha>"
    proof
      fix k assume "k \<in> {highest_tp x+1..<i+1}"
      hence k: "highest_tp x < k" "k \<le> i" by auto
      show "(proj v,k)\<in>ooov\<alpha>"
        using k xreach al reach by (cases "k \<le> tp") auto
    qed
    have ti': "highest_tp x \<le> i" using ordx ti by simp
    have "(v,i,highest_tp x) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
      using ti' xbeta areach by (auto simp: SEQ_def)
    hence "i \<in> {lowest_out x .. highest_out x}" using x_out xtp tqx by auto
    thus ?thesis by auto
  next
    case False
    hence hoxi: "highest_out x < i" by simp
    have loyi: "lowest_out y \<le> i" using seam hoxi by simp
    have ltyi: "lowest_tp y \<le> i" using yltlo loyi by simp
    have L: "left I = 0 \<or> snd (approximate_ts (lowest_tp y) obs) + enat (left I) \<le> enat (fst (approximate_ts i obs))"
    proof (cases "left I = 0")
      case True thus ?thesis by simp
    next
      case False
      hence jyL: "snd (approximate_ts jy obs) + enat (left I) \<le> enat (fst (approximate_ts (lowest_out y) obs))"
        using jy(4) unfolding tp_qualifies_def by auto
      have "snd (approximate_ts (lowest_tp y) obs) \<le> snd (approximate_ts jy obs)"
        using mwf[of "lowest_tp y" jy] jy(2) by auto
      hence a: "snd (approximate_ts (lowest_tp y) obs) + enat (left I) \<le> snd (approximate_ts jy obs) + enat (left I)"
        by (simp add: add_right_mono)
      have b: "enat (fst (approximate_ts (lowest_out y) obs)) \<le> enat (fst (approximate_ts i obs))"
        using mwf[of "lowest_out y" i] loyi by auto
      show ?thesis using a jyL b by (meson order_trans)
    qed
    have R: "snd (approximate_ts i obs) \<le> enat (fst (approximate_ts (lowest_tp y) obs)) + right I"
    proof -
      have "snd (approximate_ts i obs) \<le> enat (fst (approximate_ts tp obs)) + right I"
        using ir unfolding tp_qualifies_def by auto
      moreover have "enat (fst (approximate_ts tp obs)) + right I \<le> enat (fst (approximate_ts (lowest_tp y) obs)) + right I"
        using mwf[of tp "lowest_tp y"] ordy by (auto simp: add_right_mono)
      ultimately show ?thesis by (meson order_trans)
    qed
    have tqy: "tp_qualifies I obs (lowest_tp y) i" unfolding tp_qualifies_def using L R by simp
    have areach: "\<forall>k\<in>{lowest_tp y+1..<i+1}. (proj v,k)\<in>ooov\<alpha>"
    proof
      fix k assume "k \<in> {lowest_tp y+1..<i+1}"
      hence "tp < k" "k < i + 1" using ordy by auto
      thus "(proj v,k)\<in>ooov\<alpha>" using al by auto
    qed
    have "(v,i,lowest_tp y) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
      using ltyi ybeta areach by (auto simp: SEQ_def)
    hence "i \<in> {lowest_out y .. highest_out y}" using y_out ytp tqy by auto
    thus ?thesis by auto
  qed
qed


lemma merge_region_subsumes:
  assumes a:      "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v a"
      and b:      "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v b"
      and c:      "is_connected Temporal.Past a b"
      and nogap:  "\<forall>j. highest_tp a < j \<and> j < lowest_tp b \<and> active_beta proj ooov\<alpha> ooov\<beta> I obs v j \<longrightarrow> (v, j) \<notin> ooov\<beta>"
      and nogap': "\<forall>j. highest_tp b < j \<and> j < lowest_tp a \<and> active_beta proj ooov\<alpha> ooov\<beta> I obs v j \<longrightarrow> (v, j) \<notin> ooov\<beta>"
      and wfobs:  "wf_obs_seq obs"
  shows "region_subsumes proj I obs ooov\<alpha> v (fst (merge_sat Temporal.Past a b))"
proof -
  let ?r = "fst (merge_sat Temporal.Past a b)"
  have meq: "?r = Sat (min (lowest_tp a) (lowest_tp b)) (max (highest_tp a) (highest_tp b))
                      (max (seq a) (seq b)) (min (lowest_out a) (lowest_out b)) (max (highest_out a) (highest_out b))"
    by (simp add: merge_sat_def)
  have out: "{lowest_out ?r .. highest_out ?r} =
       {i. \<exists>j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp ?r \<le> j \<and> j \<le> highest_tp ?r
                \<and> tp_qualifies I obs j i}"
    using a b c nogap nogap' by (rule merge_sat_output)
  from a have a_rs: "region_subsumes proj I obs ooov\<alpha> v a" by (simp add: wf_Sat_Past_unfold)
  from a have a_out: "{lowest_out a .. highest_out a} =
       {i. \<exists>j. (v,i,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp a \<le> j \<and> j \<le> highest_tp a \<and> tp_qualifies I obs j i}"
    by (simp add: wf_Sat_Past_unfold)
  from b have b_rs: "region_subsumes proj I obs ooov\<alpha> v b" by (simp add: wf_Sat_Past_unfold)
  from b have b_out: "{lowest_out b .. highest_out b} =
       {i. \<exists>j. (v,i,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp b \<le> j \<and> j \<le> highest_tp b \<and> tp_qualifies I obs j i}"
    by (simp add: wf_Sat_Past_unfold)
  show ?thesis
    unfolding region_subsumes_def
  proof (intro allI impI, elim conjE)
    fix tp i
    assume thi: "tp \<le> highest_tp ?r" and tlo: "lowest_tp ?r \<le> tp" and ti: "tp \<le> i"
       and ir: "tp_qualifies I obs tp i"
       and al: "\<forall>k\<in>{tp+1..<i+1}. (proj v, k) \<in> ooov\<alpha>"
    have goal_eq: "(lowest_out ?r \<le> i \<and> i \<le> highest_out ?r) =
                   (i \<in> {i. \<exists>j. (v,i,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp ?r \<le> j \<and> j \<le> highest_tp ?r
                                \<and> tp_qualifies I obs j i})"
      using out by auto
    consider (inA) "lowest_tp a \<le> tp \<and> tp \<le> highest_tp a"
           | (inB) "lowest_tp b \<le> tp \<and> tp \<le> highest_tp b"
           | (gap) "\<not>(lowest_tp a \<le> tp \<and> tp \<le> highest_tp a) \<and> \<not>(lowest_tp b \<le> tp \<and> tp \<le> highest_tp b)"
      by blast
    then show "lowest_out ?r \<le> i \<and> i \<le> highest_out ?r"
    proof cases
      case inA
      with ti ir al a_rs have "lowest_out a \<le> i \<and> i \<le> highest_out a" by (auto simp: region_subsumes_def)
      then have "i \<in> {lowest_out a .. highest_out a}" by simp
      with a_out obtain j where j: "(v,i,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" "lowest_tp a \<le> j" "j \<le> highest_tp a"
                                   "tp_qualifies I obs j i" by blast
      from j(2,3) have "lowest_tp ?r \<le> j" "j \<le> highest_tp ?r" by (auto simp: meq)
      with j(1,4) goal_eq show ?thesis by auto
    next
      case inB
      with ti ir al b_rs have "lowest_out b \<le> i \<and> i \<le> highest_out b" by (auto simp: region_subsumes_def)
      then have "i \<in> {lowest_out b .. highest_out b}" by simp
      with b_out obtain j where j: "(v,i,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" "lowest_tp b \<le> j" "j \<le> highest_tp b"
                                   "tp_qualifies I obs j i" by blast
      from j(2,3) have "lowest_tp ?r \<le> j" "j \<le> highest_tp ?r" by (auto simp: meq)
      with j(1,4) goal_eq show ?thesis by auto
    next
      case gap
      from c have reach_ov: "wf_overlapping (lowest_tp a) (seq a + 1) (lowest_tp b) (seq b)"
              and out_ov:   "wf_overlapping (lowest_out a) (highest_out a + 1) (lowest_out b) (highest_out b)"
        by (auto simp: is_connected_def past_overlap_pair_def)
      have abnd: "lowest_tp a \<le> seq a" "lowest_out a \<le> highest_out a"
              "lowest_tp b \<le> seq b" "lowest_out b \<le> highest_out b"
        using a b by (auto simp: wf_Sat_def wf_Sat_pre_def)
      have tlo': "min (lowest_tp a) (lowest_tp b) \<le> tp" using tlo meq by simp
      have thi': "tp \<le> max (highest_tp a) (highest_tp b)" using thi meq by simp
      from gap tlo' thi' consider
          (dab) "highest_tp a < tp \<and> tp < lowest_tp b"
        | (dba) "highest_tp b < tp \<and> tp < lowest_tp a"
        by (auto simp: min_def max_def split: if_splits)
      then show ?thesis
      proof cases
        case dab
        have ra: "tp \<le> seq a" using reach_ov dab abnd by (auto simp: wf_overlapping_def min_def max_def)
        have sm: "lowest_out b \<le> highest_out a + 1" using out_ov abnd by (auto simp: wf_overlapping_def min_def max_def)
        have "(lowest_out a \<le> i \<and> i \<le> highest_out a) \<or> (lowest_out b \<le> i \<and> i \<le> highest_out b)"
          using gap_subsume_dir[OF a b wfobs _ _ ra sm ti ir al] dab by auto
        thus ?thesis by (auto simp: meq)
      next
        case dba
        have rb: "tp \<le> seq b" using reach_ov dba abnd by (auto simp: wf_overlapping_def min_def max_def)
        have sm: "lowest_out a \<le> highest_out b + 1" using out_ov abnd by (auto simp: wf_overlapping_def min_def max_def)
        have "(lowest_out b \<le> i \<and> i \<le> highest_out b) \<or> (lowest_out a \<le> i \<and> i \<le> highest_out a)"
          using gap_subsume_dir[OF b a wfobs _ _ rb sm ti ir al] dba by auto
        thus ?thesis by (auto simp: meq)
      qed
    qed
  qed
qed

lemma is_connected_eq_output_overlap:
  assumes "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v a"
      and "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v b"
  shows "is_connected Temporal.Past a b =
         (lowest_out a \<le> highest_out b \<and> lowest_out b \<le> highest_out a + 1)"
proof -
  from assms(1) have ba: "lowest_tp a \<le> lowest_out a" "highest_out a \<le> seq a"
      "lowest_tp a \<le> seq a" "lowest_out a \<le> highest_out a"
    by (auto simp: wf_Sat_Past_unfold)
  from assms(2) have bb: "lowest_tp b \<le> lowest_out b" "highest_out b \<le> seq b"
      "lowest_tp b \<le> seq b" "lowest_out b \<le> highest_out b"
    by (auto simp: wf_Sat_Past_unfold)
  show ?thesis
    using ba bb
    by (auto simp: is_connected_def past_overlap_pair_def wf_overlapping_def min_def max_def)
qed

lemma is_connected_output_convex:
  assumes na: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v nw"
      and b:  "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v B"
      and o1: "highest_out A < lowest_out B"
      and o2: "highest_out B < lowest_out C"
      and cA: "is_connected Temporal.Past nw A"
      and cC: "is_connected Temporal.Past nw C"
      and a:  "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v A"
      and cc: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v C"
  shows "is_connected Temporal.Past nw B"
proof -
  have wfbB: "lowest_out B \<le> highest_out B" using b by (auto simp: wf_Sat_Past_unfold)
  from is_connected_eq_output_overlap[OF na a] cA
  have A1: "lowest_out nw \<le> highest_out A \<and> lowest_out A \<le> highest_out nw + 1" by simp
  from is_connected_eq_output_overlap[OF na cc] cC
  have C1: "lowest_out nw \<le> highest_out C \<and> lowest_out C \<le> highest_out nw + 1" by simp
  have "lowest_out nw \<le> highest_out B \<and> lowest_out B \<le> highest_out nw + 1"
    using A1 C1 o1 o2 wfbB by linarith
  thus ?thesis using is_connected_eq_output_overlap[OF na b] by simp
qed

lemma merge_sat_wf:
  assumes a:       "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v a"
      and b:       "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v b"
      and c:       "is_connected Temporal.Past a b"
      and nogap:  "\<forall>j. highest_tp a < j \<and> j < lowest_tp b \<and> active_beta proj ooov\<alpha> ooov\<beta> I obs v j \<longrightarrow> (v, j) \<notin> ooov\<beta>"
      and nogap': "\<forall>j. highest_tp b < j \<and> j < lowest_tp a \<and> active_beta proj ooov\<alpha> ooov\<beta> I obs v j \<longrightarrow> (v, j) \<notin> ooov\<beta>"
      and wfobs:   "wf_obs_seq obs"
  shows "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (fst (merge_sat Temporal.Past a b))"
proof -
  have ap: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v a" using a by (rule wf_Sat_imp_pre)
  have bp: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v b" using b by (rule wf_Sat_imp_pre)
  have pre: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (fst (merge_sat Temporal.Past a b))"
    using ap bp c by (rule merge_sat_pre)
  have out: "{lowest_out (fst (merge_sat Temporal.Past a b)) .. highest_out (fst (merge_sat Temporal.Past a b))}
       = {i. \<exists>j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>
                  \<and> lowest_tp (fst (merge_sat Temporal.Past a b)) \<le> j
                  \<and> j \<le> highest_tp (fst (merge_sat Temporal.Past a b))
                  \<and> tp_qualifies I obs j i}"
    using a b c nogap nogap' by (rule merge_sat_output)
  have rs: "region_subsumes proj I obs ooov\<alpha> v (fst (merge_sat Temporal.Past a b))"
    using a b c nogap nogap' wfobs by (rule merge_region_subsumes)
  from pre out rs show ?thesis by (rule wf_Sat_pre_imp_wf)
qed

lemma chain_merge_wf:
  assumes "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and "\<forall>x \<in> set xs. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      and "\<forall>x \<in> set xs. is_connected Temporal.Past sat x \<or> is_connected Temporal.Past x sat"
      and gapfree: "\<forall>a\<in>insert sat (set xs). \<forall>b\<in>insert sat (set xs).
         \<forall>j. highest_tp a < j \<and> j < lowest_tp b
              \<and> active_beta proj ooov\<alpha> ooov\<beta> I obs v j \<longrightarrow> (v, j) \<notin> ooov\<beta>"
      and wfobs: "wf_obs_seq obs"
  shows "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v
           (fst (chain_merge Temporal.Past sat xs acc))"
  using assms
proof (induct xs arbitrary: sat acc)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  obtain sat' out' where m: "merge_sat Temporal.Past sat x = (sat', out')"
    by (cases "merge_sat Temporal.Past sat x") auto
  have wfx:  "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
    using Cons.prems(2) by simp
  have wfxs: "\<forall>y \<in> set xs. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v y"
    using Cons.prems(2) by simp
  have conn: "is_connected Temporal.Past sat x \<or> is_connected Temporal.Past x sat" using Cons.prems(3) by simp
    have nogap_sx: "\<forall>j. highest_tp sat < j \<and> j < lowest_tp x
                       \<and> active_beta proj ooov\<alpha> ooov\<beta> I obs v j
                       \<longrightarrow> (v, j) \<notin> ooov\<beta>"
    using Cons.prems(4) by auto
  have nogap_xs: "\<forall>j. highest_tp x < j \<and> j < lowest_tp sat
                       \<and> active_beta proj ooov\<alpha> ooov\<beta> I obs v j
                       \<longrightarrow> (v, j) \<notin> ooov\<beta>"
    using Cons.prems(4) by auto
  have wf_sat': "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat'"
  proof (cases "is_connected Temporal.Past sat x")
    case True
    show ?thesis using merge_sat_wf[OF Cons.prems(1) wfx True nogap_sx nogap_xs] m
      by (simp add: wfobs)
  next
    case False
    hence cxs: "is_connected Temporal.Past x sat" using conn by simp
    have w: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (fst (merge_sat Temporal.Past x sat))"
      using merge_sat_wf[OF wfx Cons.prems(1) cxs nogap_xs nogap_sx]
      by (simp add: wfobs)
    have "fst (merge_sat Temporal.Past x sat) = sat'"
      using m by (simp add: merge_sat_def min.commute max.commute)
    thus ?thesis using w by simp
  qed
  have sat'_eq: "sat' = Sat (min (lowest_tp sat) (lowest_tp x))
                            (max (highest_tp sat) (highest_tp x))
                            (max (seq sat) (seq x))
                            (min (lowest_out sat) (lowest_out x))
                            (max (highest_out sat) (highest_out x))"
    using m by (simp add: merge_sat_def)
  have sat_ord: "lowest_tp sat \<le> seq sat" "lowest_out sat \<le> highest_out sat"
    using Cons.prems(1) by (auto simp: wf_Sat_def wf_Sat_pre_def)
  have contains_sat: "lowest_tp sat' \<le> lowest_tp sat" "seq sat \<le> seq sat'"
                     "lowest_out sat' \<le> lowest_out sat" "highest_out sat \<le> highest_out sat'"
    by (auto simp: sat'_eq)
  have conn': "\<forall>y \<in> set xs. is_connected Temporal.Past sat' y \<or> is_connected Temporal.Past y sat'"
  proof
    fix y assume yin: "y \<in> set xs"
    have wfy: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v y" using wfxs yin by simp
    from Cons.prems(3) yin have "is_connected Temporal.Past sat y \<or> is_connected Temporal.Past y sat" by simp
    thus "is_connected Temporal.Past sat' y \<or> is_connected Temporal.Past y sat'"
    proof
      assume "is_connected Temporal.Past sat y"
      from is_connected_mono[OF this sat_ord(1) sat_ord(2)
                               contains_sat(1) contains_sat(2)
                               contains_sat(3) contains_sat(4)]
      show ?thesis by simp
    next
      assume cys: "is_connected Temporal.Past y sat"
      have "lowest_out y \<le> highest_out sat" "lowest_out sat \<le> highest_out y + 1"
        using cys is_connected_eq_output_overlap[OF wfy Cons.prems(1)] by simp_all
      then have "lowest_out y \<le> highest_out sat' \<and> lowest_out sat' \<le> highest_out y + 1"
        using contains_sat(3) contains_sat(4) by linarith
      thus ?thesis using is_connected_eq_output_overlap[OF wfy wf_sat'] by simp
    qed
  qed
  have cov_a: "\<forall>a'\<in>insert sat' (set xs).
                 \<exists>a\<in>insert sat (insert x (set xs)). highest_tp a \<le> highest_tp a'"
  proof
    fix a' assume "a' \<in> insert sat' (set xs)"
    then consider (S) "a' = sat'" | (X) "a' \<in> set xs" by blast
    thus "\<exists>a\<in>insert sat (insert x (set xs)). highest_tp a \<le> highest_tp a'"
    proof cases
      case S
      hence "highest_tp sat \<le> highest_tp a'" by (simp add: sat'_eq)
      thus ?thesis by auto
    next
      case X
      thus ?thesis by auto
    qed
  qed
  have cov_b: "\<forall>b'\<in>insert sat' (set xs).
                 \<exists>b\<in>insert sat (insert x (set xs)). lowest_tp b' \<le> lowest_tp b"
  proof
    fix b' assume "b' \<in> insert sat' (set xs)"
    then consider (S) "b' = sat'" | (X) "b' \<in> set xs" by blast
    thus "\<exists>b\<in>insert sat (insert x (set xs)). lowest_tp b' \<le> lowest_tp b"
    proof cases
      case S
      hence "lowest_tp b' \<le> lowest_tp sat" by (simp add: sat'_eq)
      thus ?thesis by auto
    next
      case X
      thus ?thesis by auto
    qed
  qed
  have gap_lifted:
    "\<forall>a\<in>insert sat (insert x (set xs)). \<forall>b\<in>insert sat (insert x (set xs)).
        \<forall>j. highest_tp a < j \<and> j < lowest_tp b
             \<and> active_beta proj ooov\<alpha> ooov\<beta> I obs v j
             \<longrightarrow> (v, j) \<notin> ooov\<beta>"
    using Cons.prems(4) by auto
  have gapfree': "\<forall>a\<in>insert sat' (set xs). \<forall>b\<in>insert sat' (set xs).
                    \<forall>j. highest_tp a < j \<and> j < lowest_tp b
                         \<and> active_beta proj ooov\<alpha> ooov\<beta> I obs v j
                         \<longrightarrow> (v, j) \<notin> ooov\<beta>"
    using gapfree_mono[OF gap_lifted cov_a cov_b] .
  have step: "fst (chain_merge Temporal.Past sat (x # xs) acc)
            = fst (chain_merge Temporal.Past sat' xs (List.union out' acc))"
    by (simp add: m)
  from Cons.hyps[OF wf_sat' wfxs conn' gapfree'] step show ?case 
    by (simp add: sat'_eq wfobs)
qed


lemma chain_merge_pre:
  assumes "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and "\<forall>x \<in> set xs. wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      and "\<forall>x \<in> set xs. is_connected Temporal.Past sat x"
  shows "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (fst (chain_merge Temporal.Past sat xs acc))"
  using assms
proof (induct xs arbitrary: sat acc)
  case Nil
  thus ?case by simp
next
  case (Cons x xs)
  obtain sat' out' where m: "merge_sat Temporal.Past sat x = (sat', out')"
    by (cases "merge_sat Temporal.Past sat x") auto
  have wfx:  "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"           using Cons.prems(2) by simp
  have wfxs: "\<forall>y \<in> set xs. wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v y" using Cons.prems(2) by simp
  have conn: "is_connected Temporal.Past sat x"  using Cons.prems(3) by simp
  have wf_sat': "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat'"
    using merge_sat_pre[OF Cons.prems(1) wfx conn] m by simp
  have sat_ord: "lowest_tp sat \<le> seq sat" "lowest_out sat \<le> highest_out sat"
    using Cons.prems(1) by (auto simp: wf_Sat_pre_def)
  have sat'_eq: "sat' = Sat (min (lowest_tp sat) (lowest_tp x)) (max (highest_tp sat) (highest_tp x))
                    (max (seq sat) (seq x)) (min (lowest_out sat) (lowest_out x)) (max (highest_out sat) (highest_out x))"
    using m by (simp add: merge_sat_def)
  have contains: "lowest_tp sat' \<le> lowest_tp sat" "seq sat \<le> seq sat'"
                 "lowest_out sat' \<le> lowest_out sat" "highest_out sat \<le> highest_out sat'"
    by (auto simp: sat'_eq)
  have conn': "\<forall>y \<in> set xs. is_connected Temporal.Past sat' y"
  proof
    fix y assume "y \<in> set xs"
    then have "is_connected Temporal.Past sat y" using Cons.prems(3) by simp
    from is_connected_mono[OF this sat_ord(1) sat_ord(2) contains(1) contains(2) contains(3) contains(4)]
    show "is_connected Temporal.Past sat' y" .
  qed
  have step: "fst (chain_merge Temporal.Past sat (x # xs) acc)
            = fst (chain_merge Temporal.Past sat' xs (List.union out' acc))"
    by (simp add: m)
  from Cons.hyps[OF wf_sat' wfxs conn'] step show ?case by simp
qed

lemma overlap_append:
  "overlap (xs @ ys) mode \<longleftrightarrow>
     overlap xs mode \<or> overlap ys mode \<or>
     (xs \<noteq> [] \<and> ys \<noteq> [] \<and> is_connected mode (last xs) (hd ys))"
  apply (induct xs rule: induct_list012) 
    apply (auto split: list.splits)
    apply (metis overlap.elims(2) list.sel(1) list.inject)
   apply (metis overlap.elims(2) overlap.simps(1))
  by (metis hd_Cons_tl overlap.simps(1))

lemma not_overlap_append1: "\<not> overlap (xs @ ys) mode \<Longrightarrow> \<not> overlap xs mode"
  by (auto simp: overlap_append)

lemma not_overlap_append2: "\<not> overlap (xs @ ys) mode \<Longrightarrow> \<not> overlap ys mode"
  by (auto simp: overlap_append)

lemma not_overlap_sandwich:
  "(\<not> overlap (xs @ r # ys) mode) \<longleftrightarrow>
     \<not> overlap xs mode \<and> \<not> overlap ys mode \<and>
     (xs = [] \<or> \<not> is_connected mode (last xs) r) \<and>
     (ys = [] \<or> \<not> is_connected mode r (hd ys))"
proof -
  have a: "overlap (xs @ r # ys) mode \<longleftrightarrow>
           overlap xs mode \<or> overlap (r # ys) mode \<or> (xs \<noteq> [] \<and> is_connected mode (last xs) r)"
    using overlap_append[of xs "r # ys" mode] by simp
  have b: "overlap (r # ys) mode \<longleftrightarrow> overlap ys mode \<or> (ys \<noteq> [] \<and> is_connected mode r (hd ys))"
    using overlap_append[of "[r]" ys mode] by simp
  from a b show ?thesis by auto
qed

lemma beta_in_region_connects:
  assumes s:    "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      and lone: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v lone"
      and reg:  "lowest_tp s \<le> lowest_tp lone" "lowest_tp lone \<le> highest_tp s"   \<comment> \<open>lone's \<beta> in s's \<beta>-region\<close>
      and out:  "lowest_out lone \<le> highest_out s"                                  \<comment> \<open>(W) the window-span fact\<close>
                "lowest_out s \<le> highest_out lone + 1"
  shows "is_connected Temporal.Past lone s"
proof -
  from s    have s1: "lowest_tp s \<le> highest_tp s" "highest_tp s \<le> seq s" "lowest_out s \<le> highest_out s"
    by (auto simp: wf_Sat_def wf_Sat_pre_def)
  from lone have l1: "lowest_tp lone \<le> seq lone" "lowest_out lone \<le> highest_out lone"
    by (auto simp: wf_Sat_def wf_Sat_pre_def)
  have tp_ov:  "wf_overlapping (lowest_tp lone) (seq lone + 1) (lowest_tp s) (seq s)"
    using reg s1 l1 by (auto simp: wf_overlapping_def min_def max_def)
  have out_ov: "wf_overlapping (lowest_out lone) (highest_out lone + 1) (lowest_out s) (highest_out s)"
    using out s1 l1 by (auto simp: wf_overlapping_def min_def max_def)
  show ?thesis
    apply (simp add: is_connected_def past_overlap_pair_def tp_ov out_ov)
    using out_ov tp_ov by auto
qed


lemma overlap_seqs_append:
  "overlap_seqs (xs @ ys) mode \<longleftrightarrow>
     overlap_seqs xs mode \<or> overlap_seqs ys mode \<or>
     (xs \<noteq> [] \<and> ys \<noteq> [] \<and> is_connected_seqs mode (last xs) (hd ys))"
  apply (induct xs rule: induct_list012)
    apply (auto split: list.splits)
    apply (metis overlap_seqs.elims(2) list.sel(1) list.inject)
   apply (metis overlap_seqs.elims(2) overlap_seqs.simps(1))
  by (metis hd_Cons_tl overlap_seqs.simps(1))

lemma wf_Sats_insert_into_parked:
  assumes wf:    "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and fresh: "\<forall>s \<in> set (parked sats). beta_tp s \<noteq> beta_tp new_seq"
      and ord:   "\<forall>s \<in> set (parked sats). sequence s < sequence new_seq \<or> sequence s > sequence new_seq"
      and not_overlap_new:
            "\<forall>s \<in> set (parked sats). \<not> is_connected_seqs Temporal.Past new_seq s
                                  \<and> \<not> is_connected_seqs Temporal.Past s new_seq"
      and run_new: "\<forall>k \<in> {beta_tp new_seq + 1 .. sequence new_seq}. (proj v, k) \<in> ooov\<alpha>"
      and beta\<beta>_new: "(v, beta_tp new_seq) \<in> ooov\<beta>"
  shows "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v
           (fst (insert_into_parked sats new_seq))"
proof -
  have nd: "\<not> list_ex (\<lambda>s. beta_tp s = beta_tp new_seq) (parked sats)"
    using fresh by (auto simp: list_ex_iff)
  have eq: "fst (insert_into_parked sats new_seq) =
              Sats (active sats) (sort_key beta_tp (parked sats @ [new_seq]))"
    by (simp add: insert_into_parked_def nd)
  from wf have parts:
        "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
        "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
        "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats)"
        "\<not> overlap (active sats) Temporal.Past"
        "\<forall>i j. (v,i,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow>
              (if \<exists>i'. (v,i',j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'
               then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
               else \<exists>s\<in>set (parked sats). beta_tp s = j)"
    apply (auto simp: wf_Sats_def SEQ_def)
    by (metis atLeastAtMost_iff)
  have eok_act: "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats_def)
  have run_park: "\<forall>s\<in>set (parked sats). \<forall>k\<in>{beta_tp s + 1..sequence s}. (proj v, k) \<in> ooov\<alpha>"
    using wf by (simp add: wf_Sats_def)
  have c8base: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" using wf by (simp add: wf_Sats_def)
  show ?thesis
    unfolding eq wf_Sats_def
    apply (intro conjI)
    subgoal using parts(1) by simp                                 (* active untouched *)
    subgoal using parts(2) by simp                                 (* active sortedness untouched *)
      subgoal
  proof -
    let ?ys = "parked sats @ [new_seq]"
    let ?zs = "sort_key beta_tp ?ys"
    have d_p: "distinct (map beta_tp (parked sats))"
      using parts(3) 
      apply (induct "parked sats") 
       apply (auto)
      using sorted_wrt_map_mono strict_sorted_iff by blast
    with fresh have d_y: "distinct (map beta_tp ?ys)" by auto
       hence d_z: "distinct (map beta_tp ?zs)"
    proof -
      have l: "length (map beta_tp ?zs) = length (map beta_tp ?ys)" by simp
      have s: "set (map beta_tp ?zs)  = set (map beta_tp ?ys)"  by simp
      from d_y l s show ?thesis 
        by (metis card_distinct distinct_card)
    qed
    have s_z: "sorted (map beta_tp ?zs)" by (rule sorted_sort_key)
    from sorted_distinct_imp_strict_by_key[OF s_z d_z]
    show "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y)
                     (parked (Sats (active sats) ?zs))"
      using sorted_distinct_imp_strict_by_key[OF s_z d_z] by simp
  qed
    subgoal using parts(4) by auto                                 (* \<not>overlap active untouched *)
    subgoal using eok_act by simp
    subgoal using run_park run_new by (auto)
    subgoal using c8base beta\<beta>_new by auto
    subgoal using parts(5)
      by (smt (verit) Sats.sel(1,2) Un_iff local.wf set_append set_sort wf_Sats_def)
    subgoal using wf by (simp add: wf_Sats_def)
    done
qed

lemma not_overlap_insort_key:
  assumes "\<not> overlap xs mode"
      and "\<forall>s \<in> set xs. \<not> is_connected mode new s
                       \<and> \<not> is_connected mode s new"
  shows "\<not> overlap (insort_key highest_tp new xs) mode"
  using assms
proof (induct xs)
  case Nil thus ?case by simp
next
  case (Cons x xs')
  show ?case
  proof (cases "highest_tp new \<le> highest_tp x")
    case True
    hence eq: "insort_key highest_tp new (x # xs') = new # x # xs'" by simp
    show ?thesis using eq Cons.prems by auto
  next
    case False
    hence eq: "insort_key highest_tp new (x # xs') = x # insort_key highest_tp new xs'" by simp
    have h1: "\<not> overlap xs' mode"
      using Cons.prems(1) by (cases xs') auto
    have h2: "\<forall>s\<in>set xs'. \<not> is_connected mode new s \<and> \<not> is_connected mode s new"
      using Cons.prems(2) by auto
    have ih: "\<not> overlap (insort_key highest_tp new xs') mode"
      using Cons.hyps[OF h1 h2] .
    show ?thesis
    proof (cases xs')
      case Nil
      hence "insort_key highest_tp new xs' = [new]" by simp
      with eq Cons.prems(2) show ?thesis by auto
    next
      case (Cons x' xs'')
      have hd_ins: "hd (insort_key highest_tp new xs')
                  = (if highest_tp new \<le> highest_tp x' then new else x')"
        using Cons by simp
      have nc_xx': "\<not> is_connected mode x x'"
        using Cons.prems(1) Cons by simp
      have nc_new: "\<not> is_connected mode x new"
        using Cons.prems(2) by auto
      show ?thesis using eq ih hd_ins nc_xx' nc_new Cons by auto
    qed
  qed
qed

lemma sorted_wrt_lt_implies_strict_highest:
  assumes "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) xs"
      and "\<forall>s \<in> set xs. lowest_tp s \<le> highest_tp s"
  shows "sorted_wrt (\<lambda>x y. highest_tp x < highest_tp y) xs"
  using assms
proof (induct xs)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  have "\<forall>y \<in> set xs. highest_tp x < lowest_tp y" using Cons.prems(1) by simp
  with Cons.prems(2) have "\<forall>y \<in> set xs. highest_tp x < highest_tp y" by force
  with Cons show ?case by auto
qed

lemma sorted_wrt_lt_insort_key_highest:
  assumes sorted:   "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) xs"
      and disjoint: "\<forall>s \<in> set xs. highest_tp new < lowest_tp s
                                  \<or> highest_tp s < lowest_tp new"
      and bnd_new:  "lowest_tp new \<le> highest_tp new"
      and bnd_xs:   "\<forall>s \<in> set xs. lowest_tp s \<le> highest_tp s"
  shows "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (insort_key highest_tp new xs)"
  using assms
proof (induct xs)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  have s_xs: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) xs"
    using Cons.prems(1) by simp
  have x_lt_xs: "\<forall>z \<in> set xs. highest_tp x < lowest_tp z"
    using Cons.prems(1) by simp
  have b_x: "lowest_tp x \<le> highest_tp x" using Cons.prems(4) by simp
  have b_xs: "\<forall>s \<in> set xs. lowest_tp s \<le> highest_tp s" using Cons.prems(4) by simp
  have d_xs: "\<forall>s \<in> set xs. highest_tp new < lowest_tp s \<or> highest_tp s < lowest_tp new"
    using Cons.prems(2) by simp
  have d_x: "highest_tp new < lowest_tp x \<or> highest_tp x < lowest_tp new"
    using Cons.prems(2) by simp
  show ?case
  proof (cases "highest_tp new \<le> highest_tp x")
    case True
    hence eq: "insort_key highest_tp new (x # xs) = new # x # xs" by simp
    have hn_lt_lx: "highest_tp new < lowest_tp x"
      using d_x True bnd_new b_x by linarith
    have hn_lt_xs: "\<forall>z \<in> set xs. highest_tp new < lowest_tp z"
      using hn_lt_lx b_x x_lt_xs by force
    from eq hn_lt_lx hn_lt_xs Cons.prems(1) show ?thesis by simp
  next
    case False
    hence eq: "insort_key highest_tp new (x # xs) = x # insort_key highest_tp new xs"
      by simp
    have hx_lt_hn: "highest_tp x < highest_tp new" using False by simp
    have hx_lt_ln: "highest_tp x < lowest_tp new"
      using d_x hx_lt_hn bnd_new b_x by linarith
    have ih: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (insort_key highest_tp new xs)"
      using Cons.hyps[OF s_xs d_xs bnd_new b_xs] .
    have x_lt_all: "\<forall>z \<in> set (insort_key highest_tp new xs). highest_tp x < lowest_tp z"
      using set_insort_key x_lt_xs hx_lt_ln 
      apply auto
      by (smt (verit, best) insertE set_insort_key x_lt_xs)
    from eq ih x_lt_all show ?thesis by simp
  qed
qed

(* structural core of the sort branch — usable under a changed ooov\<beta>.
   Same pattern as wf_Sats_insert_into_active_merge_struct: drops base coverage. *)
lemma wf_Sats_insert_into_active_no_overlap_struct:
  assumes wf_act:    "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      and sorted_tp: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
      and nov:       "\<not> overlap (active sats) Temporal.Past"
      and wf_new:    "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v new_sat"
      and no_conn:
          "\<forall>s \<in> set (active sats). \<not> is_connected Temporal.Past new_sat s
                                  \<and> \<not> is_connected Temporal.Past s new_sat"
      and disjoint_reg:
          "\<forall>s \<in> set (active sats). highest_tp new_sat < lowest_tp s
                                  \<or> highest_tp s < lowest_tp new_sat"
  shows "(\<forall>s\<in>set (sort_key highest_tp (active sats @ [new_sat])). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (sort_key highest_tp (active sats @ [new_sat]))
       \<and> \<not> overlap (sort_key highest_tp (active sats @ [new_sat])) Temporal.Past"
proof -
  have bounds_active: "\<forall>s \<in> set (active sats). lowest_tp s \<le> highest_tp s"
    using wf_act by (auto simp: wf_Sat_def wf_Sat_pre_def)
  have bounds_new: "lowest_tp new_sat \<le> highest_tp new_sat"
    using wf_new by (auto simp: wf_Sat_def wf_Sat_pre_def)
  have htp_distinct: "\<forall>s \<in> set (active sats). highest_tp s \<noteq> highest_tp new_sat"
    using disjoint_reg bounds_active bounds_new by force
  have s_strict: "sorted_wrt (\<lambda>x y. highest_tp x < highest_tp y) (active sats)"
    using sorted_wrt_lt_implies_strict_highest[OF sorted_tp bounds_active] .
  have sort_eq: "sort_key highest_tp (active sats @ [new_sat])
              = insort_key highest_tp new_sat (active sats)"
    using sort_key_snoc_distinct_strict[OF s_strict htp_distinct] .
  have set_eq: "set (sort_key highest_tp (active sats @ [new_sat]))
              = insert new_sat (set (active sats))" by simp
  have c1: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [new_sat])). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
    using wf_act wf_new set_eq by auto
  have c2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (sort_key highest_tp (active sats @ [new_sat]))"
    unfolding sort_eq
    using sorted_wrt_lt_insort_key_highest[OF sorted_tp disjoint_reg bounds_new bounds_active] .
  have c4: "\<not> overlap (sort_key highest_tp (active sats @ [new_sat])) Temporal.Past"
    unfolding sort_eq
    using not_overlap_insort_key[OF nov no_conn] .
  show ?thesis using c1 c2 c4 by blast
qed

lemma wf_Sats_insert_into_active_no_overlap:
  assumes wf:     "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and wf_new: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v new_sat"
      and no_conn:
          "\<forall>s \<in> set (active sats). \<not> is_connected Temporal.Past new_sat s
                                  \<and> \<not> is_connected Temporal.Past s new_sat"
      and disjoint_reg:
          "\<forall>s \<in> set (active sats). highest_tp new_sat < lowest_tp s
                                  \<or> highest_tp s < lowest_tp new_sat"
      and eok_new: "sat_endpoints_ok I obs new_sat"
      and live_new: "\<forall>k \<in> {lowest_tp new_sat + 1 .. lowest_out new_sat}. (proj v, k) \<in> ooov\<alpha>"
  shows "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v
           (Sats (sort_key highest_tp (active sats @ [new_sat])) (parked sats))"
proof -
  have parts:
    "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
    "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
    "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats)"
    "\<not> overlap (active sats) Temporal.Past"
    "\<forall>i j. (v,i,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow>
        (if \<exists>i'. (v,i',j) \<in> SEQ proj ooov\<alpha> ooov\<beta>
              \<and> tp_qualifies I obs j i'
         then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
         else \<exists>s\<in>set (parked sats). beta_tp s = j)"
    using wf unfolding wf_Sats_def by blast+
  have bounds_active: "\<forall>s \<in> set (active sats). lowest_tp s \<le> highest_tp s"
    using parts(1) by (auto simp: wf_Sat_def wf_Sat_pre_def)
  have bounds_new: "lowest_tp new_sat \<le> highest_tp new_sat"
    using wf_new by (auto simp: wf_Sat_def wf_Sat_pre_def)
  have htp_distinct: "\<forall>s \<in> set (active sats). highest_tp s \<noteq> highest_tp new_sat"
    using disjoint_reg bounds_active bounds_new by force
  have s_strict: "sorted_wrt (\<lambda>x y. highest_tp x < highest_tp y) (active sats)"
    using sorted_wrt_lt_implies_strict_highest[OF parts(2) bounds_active] .
  have sort_eq: "sort_key highest_tp (active sats @ [new_sat])
              = insort_key highest_tp new_sat (active sats)"
    using sort_key_snoc_distinct_strict[OF s_strict htp_distinct] .
  have set_eq: "set (sort_key highest_tp (active sats @ [new_sat]))
              = insert new_sat (set (active sats))" by simp
  have eok_act: "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats_def)
  have run_park: "\<forall>s\<in>set (parked sats). \<forall>k\<in>{beta_tp s + 1..sequence s}. (proj v, k) \<in> ooov\<alpha>"
    using wf by (simp add: wf_Sats_def)
  have c8: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" using wf by (simp add: wf_Sats_def)
  show ?thesis
    unfolding wf_Sats_def Sats.sel
    apply (intro conjI)
    subgoal using parts(1) wf_new set_eq by auto
    subgoal
      unfolding sort_eq
      using sorted_wrt_lt_insort_key_highest[OF parts(2) disjoint_reg bounds_new bounds_active] .
    subgoal using parts(3) .
    subgoal
      unfolding sort_eq
      using not_overlap_insort_key[OF parts(4) no_conn] .   
    subgoal unfolding set_eq using eok_act eok_new by auto
    subgoal using run_park .
    subgoal using c8 .
    subgoal
      unfolding set_eq
      using parts(5)
      by (smt (verit) local.wf subset_eq subset_insertI wf_Sats_def)
    subgoal unfolding set_eq using wf live_new by (auto simp: wf_Sats_def)
    done
qed


lemma wf_Sat_insert_beta_off_region:
  assumes wf:  "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      and off: "tp < lowest_tp s \<or> highest_tp s < tp"
  shows "wf_Sat Temporal.Past proj I obs ooov\<alpha> (insert (v, tp) ooov\<beta>) v s"
proof -
  have pre: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
    using wf by (rule wf_Sat_imp_pre)
  have pre': "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> (insert (v, tp) ooov\<beta>) v s"
    using pre by (auto simp: wf_Sat_pre_def)                         \<comment> \<open>\<beta>-endpoints / gap only grow\<close>
  have seq_eq: "\<And>i j. lowest_tp s \<le> j \<Longrightarrow> j \<le> highest_tp s \<Longrightarrow>
      ((v,i,j) \<in> SEQ proj ooov\<alpha> (insert (v,tp) ooov\<beta>))
        = ((v,i,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>)"
    using off by (auto simp: SEQ_def)                                 \<comment> \<open>j \<in> [lt,ht] \<Longrightarrow> j \<noteq> tp\<close>
  have out: "{lowest_out s .. highest_out s} =
      {i. \<exists>j. (v,i,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
              \<and> tp_qualifies I obs j i}"
    using wf by (simp add: wf_Sat_def)
  have out': "{lowest_out s .. highest_out s} =
      {i. \<exists>j. (v,i,j) \<in> SEQ proj ooov\<alpha> (insert (v,tp) ooov\<beta>) \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
              \<and> tp_qualifies I obs j i}"
  proof -
    have "{i. \<exists>j. (v,i,j) \<in> SEQ proj ooov\<alpha> (insert (v,tp) ooov\<beta>) \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
                  \<and> tp_qualifies I obs j i}
        = {i. \<exists>j. (v,i,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
                  \<and> tp_qualifies I obs j i}"
      using seq_eq by blast
    with out show ?thesis by simp
  qed
  have rs: "region_subsumes proj I obs ooov\<alpha> v s" using wf by (simp add: wf_Sat_Past_unfold)
  show ?thesis using pre' out' rs by (simp add: wf_Sat_def)
qed

lemma wf_Sat_output_witness:
  assumes "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      and "lowest_out s \<le> i" "i \<le> highest_out s"
  shows "\<exists>j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
             \<and> tp_qualifies I obs j i"
proof -
  from assms(1) have "{lowest_out s..highest_out s}
    = {i. \<exists>j. (v,i,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
              \<and> tp_qualifies I obs j i}"
    by (simp add: wf_Sat_def)
  with assms(2,3) show ?thesis by auto
qed

lemma lone_output_bounds:
  assumes cs: "compute_sat Temporal.Past tp I obs seqs = (Inr lone, ov)"
  shows "lowest_tp lone = tp"
    and "highest_tp lone = tp"
    and "lowest_out lone \<le> highest_out lone"
proof -
  let ?sq = "get_pseq Temporal.Past tp seqs"
  let ?ov = "qual_band I obs tp ?sq"
  have unf: "compute_sat Temporal.Past tp I obs seqs
        = ((if ?ov = Empty then Inl (Seq tp (up ?sq))
            else Inr (Sat tp tp (up ?sq) (low ?ov) (up ?ov))), ?ov)"
    by (simp add: compute_sat_def Let_def)
  with cs have ne: "?ov \<noteq> Empty" and le: "lone = Sat tp tp (up ?sq) (low ?ov) (up ?ov)"
    by (auto split: if_splits)
  from ne obtain l u where r: "?ov = Range l u" by (cases ?ov) auto
  have lu: "l \<le> u" using qual_band_le[OF r] .
  show "lowest_tp lone = tp"  using le by simp
  show "highest_tp lone = tp" using le by simp
  show "lowest_out lone \<le> highest_out lone" using le r lu by simp
qed

lemma wf_Sat_insert_beta_in_region:
  assumes wf:  "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      and reg1: "lowest_tp s \<le> tp" and reg2: "tp \<le> highest_tp s"
  shows "wf_Sat Temporal.Past proj I obs ooov\<alpha> (insert (v, tp) ooov\<beta>) v s"
proof -
  let ?\<beta>' = "insert (v, tp) ooov\<beta>"
  let ?R = "\<lambda>\<beta>. {i. \<exists>j. (v,i,j) \<in> SEQ proj ooov\<alpha> \<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
                       \<and> tp_qualifies I obs j i}"
  from wf have pre: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" by (rule wf_Sat_imp_pre)
  from wf have sub: "region_subsumes proj I obs ooov\<alpha> v s" by (simp add: wf_Sat_Past_unfold)
  have pre': "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ?\<beta>' v s"
    using pre by (auto simp: wf_Sat_pre_Past_unfold)
  from wf have out: "{lowest_out s..highest_out s} = ?R ooov\<beta>" by (simp add: wf_Sat_Past_unfold)
  have RR: "?R ?\<beta>' = ?R ooov\<beta>"
  proof
    show "?R ?\<beta>' \<subseteq> ?R ooov\<beta>"
    proof
      fix i assume "i \<in> ?R ?\<beta>'"
      then obtain j where j: "(v,i,j) \<in> SEQ proj ooov\<alpha> ?\<beta>'" "lowest_tp s \<le> j" "j \<le> highest_tp s"
                            "tp_qualifies I obs j i" by blast
      from j(1) have ji: "j \<le> i" and jb: "(v,j) \<in> ?\<beta>'" and ja: "\<forall>k\<in>{j+1..<i+1}. (proj v,k) \<in> ooov\<alpha>"
        by (auto simp: SEQ_def)
      from jb consider "(v,j) \<in> ooov\<beta>" | "j = tp" by auto
      thus "i \<in> ?R ooov\<beta>"
      proof cases
        case 1 with ji ja j(2,3,4) show ?thesis by (auto simp: SEQ_def)
      next
        case 2
        with j(2,3,4) ji ja sub have "lowest_out s \<le> i \<and> i \<le> highest_out s"
          by (auto simp: region_subsumes_def)
        with out show ?thesis by auto
      qed
    qed
  next
    show "?R ooov\<beta> \<subseteq> ?R ?\<beta>'" by (auto simp: SEQ_def)
  qed
  have out': "{lowest_out s..highest_out s} = ?R ?\<beta>'" using out RR by simp
  from pre' out' show ?thesis 
    by (simp add: wf_Sat_def sub)
qed

lemma wf_Sat_region_output_order:
  assumes wfA: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v A"
      and wfB: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v B"
      and wfobs: "wf_obs_seq obs"
      and reg:  "highest_tp A < lowest_tp B"
      and nc:   "\<not> is_connected Temporal.Past A B"
  shows "highest_out A < lowest_out B"
proof (rule ccontr)
  assume notlt: "\<not> highest_out A < lowest_out B"
  from nc is_connected_eq_output_overlap[OF wfA wfB]
  have "\<not> (lowest_out A \<le> highest_out B \<and> lowest_out B \<le> highest_out A + 1)" by simp
  with notlt have loAgt: "highest_out B < lowest_out A" by simp
  from wfA have Aout: "{lowest_out A..highest_out A} =
       {i. \<exists>j. (v,i,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp A \<le> j \<and> j \<le> highest_tp A
               \<and> tp_qualifies I obs j i}"
    and Abeta: "(v, highest_tp A) \<in> ooov\<beta>"
    and Aae: "\<forall>k\<in>{highest_tp A+1..seq A}. (proj v,k) \<in> ooov\<alpha>"
    and AlhA: "lowest_out A \<le> highest_out A" and AhseqA: "highest_out A \<le> seq A"
    and Altht: "lowest_tp A \<le> highest_tp A" by (auto simp: wf_Sat_Past_unfold)
  from wfB have Blh: "lowest_out B \<le> highest_out B" and Bltlo: "lowest_tp B \<le> lowest_out B"
    by (auto simp: wf_Sat_Past_unfold)
  from wf_Sat_output_witness[OF wfB Blh order_refl] obtain jB where
    jB: "(v, highest_out B, jB) \<in> SEQ proj ooov\<alpha> ooov\<beta>" "lowest_tp B \<le> jB" "jB \<le> highest_tp B"
        "tp_qualifies I obs jB (highest_out B)" by auto
  from wf_Sat_output_witness[OF wfA order_refl AlhA] obtain jA where
    jA: "(v, lowest_out A, jA) \<in> SEQ proj ooov\<alpha> ooov\<beta>" "lowest_tp A \<le> jA" "jA \<le> highest_tp A"
        "tp_qualifies I obs jA (lowest_out A)" by auto
  note mwf = approximate_ts_mono_wf[OF wfobs]
  have jAjB: "jA \<le> jB" using jA(3) reg jB(2) by simp
  have tqjA: "tp_qualifies I obs jA (highest_out B)"
  proof -
    have low: "left I = 0 \<or> snd (approximate_ts jA obs) + enat (left I) \<le> enat (fst (approximate_ts (highest_out B) obs))"
    proof (cases "left I = 0")
      case True thus ?thesis by simp
    next
      case False
      have "snd (approximate_ts jB obs) + enat (left I) \<le> enat (fst (approximate_ts (highest_out B) obs))"
        using jB(4) False unfolding tp_qualifies_def by auto
      moreover have "snd (approximate_ts jA obs) \<le> snd (approximate_ts jB obs)"
        using mwf[of jA jB] jAjB by auto
      ultimately show ?thesis by (meson add_right_mono order_trans)
    qed
    have up: "snd (approximate_ts (highest_out B) obs) \<le> enat (fst (approximate_ts jA obs)) + right I"
    proof -
      have "snd (approximate_ts (highest_out B) obs) \<le> snd (approximate_ts (lowest_out A) obs)"
        using mwf[of "highest_out B" "lowest_out A"] loAgt by auto
      moreover have "snd (approximate_ts (lowest_out A) obs) \<le> enat (fst (approximate_ts jA obs)) + right I"
        using jA(4) unfolding tp_qualifies_def by auto
      ultimately show ?thesis by (meson order_trans)
    qed
    show ?thesis unfolding tp_qualifies_def using low up by simp
  qed
  have htjB: "highest_tp A \<le> jB" using reg jB(2) by simp
  have htA_q: "tp_qualifies I obs (highest_tp A) (highest_out B)"
    using approximation_subsume[OF wfobs jA(3) htjB tqjA jB(4)] .
  have htA_lt: "highest_tp A < highest_out B" using reg Bltlo Blh by linarith
  have hoB_seq: "highest_out B \<le> seq A" using loAgt AlhA AhseqA by linarith
  have areach: "\<forall>k\<in>{highest_tp A+1..<highest_out B+1}. (proj v,k) \<in> ooov\<alpha>"
    using Aae hoB_seq by auto
  have "(v, highest_out B, highest_tp A) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
    using htA_lt Abeta areach by (auto simp: SEQ_def)
  with htA_q Altht Aout have "highest_out B \<in> {lowest_out A..highest_out A}" by auto
  thus False using loAgt by simp
qed

lemma sorted_wrt_output_ordered:
  assumes "\<forall>x\<in>set xs. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      and "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) xs"
      and "\<not> overlap xs Temporal.Past"
      and "wf_obs_seq obs"
  shows "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) xs"
  using assms
proof (induct xs rule: induct_list012)
  case 1 thus ?case by simp
next
  case (2 x) thus ?case by simp
next
  case (3 x y rest)
  have wfx: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using "3.prems"(1) by simp
  have wfy: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v y" using "3.prems"(1) by simp
  have reg: "highest_tp x < lowest_tp y" using "3.prems"(2) by simp
  have nc: "\<not> is_connected Temporal.Past x y" using "3.prems"(3) by simp
  have hoxloy: "highest_out x < lowest_out y"
    by (rule wf_Sat_region_output_order[OF wfx wfy "3.prems"(4) reg nc])
  have ih: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (y # rest)"
  proof (rule "3.hyps")
    show "\<forall>x\<in>set (y#rest). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using "3.prems"(1) by simp
    show "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (y#rest)" using "3.prems"(2) by simp
    show "\<not> overlap (y#rest) Temporal.Past" using "3.prems"(3) by simp
    show "wf_obs_seq obs" using "3.prems"(4) .
  qed
  have wfylh: "lowest_out y \<le> highest_out y" using wfy by (auto simp: wf_Sat_Past_unfold)
  have "\<forall>w\<in>set (y#rest). highest_out x < lowest_out w"
  proof
    fix w assume "w \<in> set (y#rest)"
    then consider "w = y" | "w \<in> set rest" by auto
    thus "highest_out x < lowest_out w"
    proof cases
      case 1 thus ?thesis using hoxloy by simp
    next
      case 2
      have "highest_out y < lowest_out w" using ih 2 by auto
      thus ?thesis using hoxloy wfylh by simp
    qed
  qed
  with ih show ?case by simp
qed

lemma no_overlap_nth:
  "\<not> overlap xs mode \<Longrightarrow> Suc i < length xs \<Longrightarrow> \<not> is_connected mode (xs ! i) (xs ! Suc i)"
proof (induct xs arbitrary: i rule: induct_list012)
  case 1 thus ?case by simp
next
  case (2 x) thus ?case by simp
next
  case (3 x y rest)
  show ?case
  proof (cases i)
    case 0 thus ?thesis using "3.prems"(1) by simp
  next
    case (Suc i')
    have "\<not> overlap (y # rest) mode" using "3.prems"(1) by simp
    moreover have "Suc i' < length (y # rest)" using "3.prems"(2) Suc by simp
    ultimately have "\<not> is_connected mode ((y # rest) ! i') ((y # rest) ! Suc i')" by (rule "3.hyps")
    thus ?thesis using Suc by simp
  qed
qed

text \<open>The STRICT pairwise output gap: in a wf_Sat, region-sorted, non-overlapping list,
  ANY earlier Sat's output hull ends at least 2 below any later one's start — strong enough that
  is_connected fails even at the +1 reach boundary.  Combines output-ordering
  (@{thm sorted_wrt_output_ordered}) with the consecutive non-connection.  This is what lets a
  filtered SUBLIST stay non-overlapping.\<close>
lemma no_overlap_out_gap:
  assumes wf:    "\<forall>x\<in>set xs. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      and srt:   "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) xs"
      and nov:   "\<not> overlap xs Temporal.Past"
      and wfobs: "wf_obs_seq obs"
      and ij:    "i < j" and jl: "j < length xs"
  shows "highest_out (xs ! i) + 1 < lowest_out (xs ! j)"
proof -
  have il: "i < length xs" using ij jl by linarith
  have so: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) xs"
    by (rule sorted_wrt_output_ordered[OF wf srt nov wfobs])
  have hoLT: "\<And>p q. p < q \<Longrightarrow> q < length xs \<Longrightarrow> highest_out (xs ! p) < lowest_out (xs ! q)"
    using so by (auto simp: sorted_wrt_iff_nth_less)
  have lohoP: "\<And>k. k < length xs \<Longrightarrow> lowest_out (xs ! k) \<le> highest_out (xs ! k)"
    using wf by (auto simp: wf_Sat_Past_unfold)
  show ?thesis
  proof (cases "Suc i = j")
    case True
    have wfi: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (xs ! i)" using wf il by (simp)
    have wfj: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (xs ! j)" using wf jl by (simp)
    have nc: "\<not> is_connected Temporal.Past (xs ! i) (xs ! j)"
      using no_overlap_nth[OF nov, of i] jl True by simp
    have eq: "is_connected Temporal.Past (xs ! i) (xs ! j) =
              (lowest_out (xs ! i) \<le> highest_out (xs ! j) \<and> lowest_out (xs ! j) \<le> highest_out (xs ! i) + 1)"
      by (rule is_connected_eq_output_overlap[OF wfi wfj])
    have a1: "highest_out (xs ! i) < lowest_out (xs ! j)" using hoLT[OF ij jl] .
    have a2: "lowest_out (xs ! i) \<le> highest_out (xs ! i)" using lohoP il .
    have a3: "lowest_out (xs ! j) \<le> highest_out (xs ! j)" using lohoP jl .
    from nc eq a1 a2 a3 show ?thesis by auto
  next
    case False
    hence sij: "Suc i < j" using ij by simp
    have sl: "Suc i < length xs" using sij jl by linarith
    have "highest_out (xs ! i) < lowest_out (xs ! Suc i)" using hoLT[of i "Suc i"] sl by simp
    moreover have "lowest_out (xs ! Suc i) \<le> highest_out (xs ! Suc i)" using lohoP sl .
    moreover have "highest_out (xs ! Suc i) < lowest_out (xs ! j)" using hoLT[OF sij jl] .
    ultimately show ?thesis by linarith
  qed
qed

text \<open>@{const wf_Sat}, region-sorted, non-overlapping list \<Longrightarrow> the strict output gap holds PAIRWISE,
  i.e. @{term "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b)"}.  (Sorted-list form of the gap.)\<close>
lemma out_gap_sorted:
  assumes "\<forall>x\<in>set xs. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      and "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) xs"
      and "\<not> overlap xs Temporal.Past"
      and "wf_obs_seq obs"
  shows "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) xs"
  using no_overlap_out_gap[OF assms] by (simp add: sorted_wrt_iff_nth_less)

text \<open>Converse: any @{const wf_Sat} list carrying the strict pairwise output gap is non-overlapping.
  Together with @{thm out_gap_sorted} this characterizes non-overlap for wf region-sorted
  lists as the strict-output-gap sorted_wrt predicate — a property trivially
  inherited by map-with-fixed-output and @{const filter}.\<close>
lemma out_gap_imp_no_overlap:
  assumes wf:  "\<forall>x\<in>set ys. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      and gap: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) ys"
  shows "\<not> overlap ys Temporal.Past"
  using wf gap
proof (induct ys rule: induct_list012)
  case 1 thus ?case by simp
next
  case (2 x) thus ?case by simp
next
  case (3 x y rest)
  have wfx: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
   and wfy: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v y" using "3.prems"(1) by simp_all
  have gxy: "highest_out x + 1 < lowest_out y" using "3.prems"(2) by simp
  have ncxy: "\<not> is_connected Temporal.Past x y"
    using is_connected_eq_output_overlap[OF wfx wfy] gxy by auto
  have "\<not> overlap (y # rest) Temporal.Past"
  proof (rule "3.hyps")
    show "\<forall>x\<in>set (y # rest). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using "3.prems"(1) by simp
    show "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (y # rest)" using "3.prems"(2) by simp
  qed
  thus ?case using ncxy by simp
qed

lemma is_connected_false_stays:
  assumes wfall: "\<forall>x\<in>set (a#b#cs). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      and wfnw:  "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v nw"
      and sord:  "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (a#b#cs)"
      and ca:    "is_connected Temporal.Past nw a"
      and ncb:   "\<not> is_connected Temporal.Past nw b"
  shows "\<forall>c\<in>set (b#cs). \<not> is_connected Temporal.Past nw c"
proof -
  have wfa: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v a" using wfall by simp
  have wfb: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v b" using wfall by simp
  have o1: "highest_out a < lowest_out b" using sord by simp
  have "\<forall>c\<in>set cs. \<not> is_connected Temporal.Past nw c"
  proof
    fix c assume cin: "c \<in> set cs"
    have wfc: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v c" using wfall cin by simp
    have o2: "highest_out b < lowest_out c" using sord cin by auto
    show "\<not> is_connected Temporal.Past nw c"
    proof
      assume "is_connected Temporal.Past nw c"
      from is_connected_output_convex[OF wfnw wfb o1 o2 ca this wfa wfc] ncb
      show False by simp
    qed
  qed
  with ncb show ?thesis by simp
qed

lemma chain_merge_highest_tp:
  "highest_tp (fst (chain_merge Temporal.Past sat xs acc)) = fold max (map highest_tp xs) (highest_tp sat)"
proof (induct xs arbitrary: sat acc)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  obtain sat' out' where m: "merge_sat Temporal.Past sat x = (sat', out')"
    by (cases "merge_sat Temporal.Past sat x") auto
  have sat'_eq: "sat' = Sat (min (lowest_tp sat) (lowest_tp x)) (max (highest_tp sat) (highest_tp x)) (max (seq sat) (seq x)) (min (lowest_out sat) (lowest_out x)) (max (highest_out sat) (highest_out x))"
    using m by (simp add: merge_sat_def)
  have "highest_tp (fst (chain_merge Temporal.Past sat (x#xs) acc)) = fold max (map highest_tp xs) (highest_tp sat')"
    using Cons.hyps by (simp add: m)
  thus ?case by (simp add: sat'_eq max.commute)
qed

lemma chain_merge_lowest_tp:
  "lowest_tp (fst (chain_merge Temporal.Past sat xs acc)) = fold min (map lowest_tp xs) (lowest_tp sat)"
proof (induct xs arbitrary: sat acc)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  obtain sat' out' where m: "merge_sat Temporal.Past sat x = (sat', out')"
    by (cases "merge_sat Temporal.Past sat x") auto
  have sat'_eq: "sat' = Sat (min (lowest_tp sat) (lowest_tp x)) (max (highest_tp sat) (highest_tp x)) (max (seq sat) (seq x)) (min (lowest_out sat) (lowest_out x)) (max (highest_out sat) (highest_out x))"
    using m by (simp add: merge_sat_def)
  have "lowest_tp (fst (chain_merge Temporal.Past sat (x#xs) acc)) = fold min (map lowest_tp xs) (lowest_tp sat')"
    using Cons.hyps by (simp add: m)
  thus ?case by (simp add: sat'_eq min.commute)
qed

lemma wf_Sat_output_region_order:
  assumes wfA: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v A"
      and wfB: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v B"
      and wfobs: "wf_obs_seq obs"
      and disj: "highest_tp A < lowest_tp B \<or> highest_tp B < lowest_tp A"
      and out:  "highest_out A < lowest_out B"
  shows "highest_tp A < lowest_tp B"
proof -
  have ncBA: "\<not> is_connected Temporal.Past B A"
    using is_connected_eq_output_overlap[OF wfB wfA] out by simp
  show ?thesis
  proof (rule ccontr)
    assume "\<not> highest_tp A < lowest_tp B"
    with disj have rba: "highest_tp B < lowest_tp A" by simp
    from wf_Sat_region_output_order[OF wfB wfA wfobs rba ncBA]
    have "highest_out B < lowest_out A" .
    moreover have "lowest_out B \<le> highest_out B" using wfB by (auto simp: wf_Sat_Past_unfold)
    moreover have "lowest_out A \<le> highest_out A" using wfA by (auto simp: wf_Sat_Past_unfold)
    ultimately show False using out by linarith
  qed
qed

lemma merge_connects_wf:
  assumes wf_act:  "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      and wf_new:  "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v new_sat"
      and gapfree: "\<forall>a\<in>insert new_sat (set (active sats)). \<forall>b\<in>insert new_sat (set (active sats)).
                      \<forall>j. highest_tp a < j \<and> j < lowest_tp b
                           \<and> active_beta proj ooov\<alpha> ooov\<beta> I obs v j \<longrightarrow> (v,j) \<notin> ooov\<beta>"
      and wfobs:   "wf_obs_seq obs"
  defines "cs \<equiv> map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not> b)
                    (zip (map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)) (active sats))))"
  shows "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (fst (chain_merge Temporal.Past new_sat cs []))"
proof -
  have sub: "set cs \<subseteq> set (active sats)"
    unfolding cs_def by (rule merge_run_subset)
  have conn: "\<forall>x\<in>set cs. is_connected Temporal.Past new_sat x \<or> is_connected Temporal.Past x new_sat"
  proof
    fix x assume "x \<in> set cs"
    then obtain b where bx: "(b,x) \<in> set (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not> b) (zip (map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)) (active sats))))"
      unfolding cs_def by auto
    from set_takeWhileD[OF bx] have b_true: "b"
      and indrop: "(b,x) \<in> set (dropWhile (\<lambda>(b,s). \<not> b) (zip (map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)) (active sats)))" by auto
    from indrop set_dropWhile_subset have "(b,x) \<in> set (zip (map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)) (active sats))" by fast
    then have "b = (is_connected Temporal.Past new_sat x \<or> is_connected Temporal.Past x new_sat)" by (rule in_zip_map_self)
    with b_true show "is_connected Temporal.Past new_sat x \<or> is_connected Temporal.Past x new_sat" by simp
  qed
  have wfcs: "\<forall>x\<in>set cs. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
  proof
    fix x assume "x \<in> set cs"
    with sub have "x \<in> set (active sats)" by auto
    thus "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_act by auto
  qed
  have gf: "\<forall>a\<in>insert new_sat (set cs). \<forall>b\<in>insert new_sat (set cs).
              \<forall>j. highest_tp a < j \<and> j < lowest_tp b
                   \<and> active_beta proj ooov\<alpha> ooov\<beta> I obs v j \<longrightarrow> (v,j) \<notin> ooov\<beta>"
    using gapfree sub by blast
  show ?thesis
    by (rule chain_merge_wf[OF wf_new wfcs conn gf wfobs])
qed


lemma merge_active_all_wf:
  fixes new_sat :: Sat
  assumes wf:    "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and c_wf:  "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v connects''"
  defines "pre  \<equiv> map snd (takeWhile (\<lambda>(b,s). \<not>b)
                    (zip (map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)) (active sats)))"
      and "post \<equiv> map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b)
                    (zip (map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)) (active sats))))"
  shows "\<forall>s\<in>set (pre @ [connects''] @ post). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
proof -
  let ?z = "zip (map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)) (active sats)"
  have pre_sub: "set pre \<subseteq> set (active sats)"
  proof
    fix x assume "x \<in> set pre"
    then obtain b where "(b,x) \<in> set (takeWhile (\<lambda>(b,s). \<not>b) ?z)" unfolding pre_def by auto
    from set_takeWhileD[OF this] have "(b,x) \<in> set ?z" by auto
    thus "x \<in> set (active sats)" by (auto dest: set_zip_rightD)
  qed
  have post_sub: "set post \<subseteq> set (active sats)"
  proof
    fix x assume "x \<in> set post"
    then obtain b where "(b,x) \<in> set (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))"
      unfolding post_def by auto
    then have "(b,x) \<in> set ?z"  by (meson set_dropWhileD)
    thus "x \<in> set (active sats)" by (auto dest: set_zip_rightD)
  qed
  have wf_act: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
    using wf by (simp add: wf_Sats_def)
  show ?thesis using pre_sub post_sub wf_act c_wf by auto
qed

(* ============ per-Sats preservation (the genuine content) ============ *)
lemma chain_merge_highest_out:
  "highest_out (fst (chain_merge Temporal.Past sat xs acc)) = fold max (map highest_out xs) (highest_out sat)"
proof (induct xs arbitrary: sat acc)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  obtain sat' out' where m: "merge_sat Temporal.Past sat x = (sat', out')" by (cases "merge_sat Temporal.Past sat x") auto
  have e: "sat' = Sat (min (lowest_tp sat) (lowest_tp x)) (max (highest_tp sat) (highest_tp x)) (max (seq sat) (seq x)) (min (lowest_out sat) (lowest_out x)) (max (highest_out sat) (highest_out x))" using m by (simp add: merge_sat_def)
  have "highest_out (fst (chain_merge Temporal.Past sat (x#xs) acc)) = fold max (map highest_out xs) (highest_out sat')"
    using Cons.hyps by (simp add: m)
  thus ?case by (simp add: e max.commute)
qed

lemma chain_merge_lowest_out:
  "lowest_out (fst (chain_merge Temporal.Past sat xs acc)) = fold min (map lowest_out xs) (lowest_out sat)"
proof (induct xs arbitrary: sat acc)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  obtain sat' out' where m: "merge_sat Temporal.Past sat x = (sat', out')" by (cases "merge_sat Temporal.Past sat x") auto
  have e: "sat' = Sat (min (lowest_tp sat) (lowest_tp x)) (max (highest_tp sat) (highest_tp x)) (max (seq sat) (seq x)) (min (lowest_out sat) (lowest_out x)) (max (highest_out sat) (highest_out x))" using m by (simp add: merge_sat_def)
  have "lowest_out (fst (chain_merge Temporal.Past sat (x#xs) acc)) = fold min (map lowest_out xs) (lowest_out sat')"
    using Cons.hyps by (simp add: m)
  thus ?case by (simp add: e min.commute)
qed

lemma chain_merge_seq:
  "seq (fst (chain_merge Temporal.Past sat xs acc)) = fold max (map seq xs) (seq sat)"
proof (induct xs arbitrary: sat acc)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  obtain sat' out' where m: "merge_sat Temporal.Past sat x = (sat', out')" by (cases "merge_sat Temporal.Past sat x") auto
  have e: "sat' = Sat (min (lowest_tp sat) (lowest_tp x)) (max (highest_tp sat) (highest_tp x)) (max (seq sat) (seq x)) (min (lowest_out sat) (lowest_out x)) (max (highest_out sat) (highest_out x))" using m by (simp add: merge_sat_def)
  have "seq (fst (chain_merge Temporal.Past sat (x#xs) acc)) = fold max (map seq xs) (seq sat')"
    using Cons.hyps by (simp add: m)
  thus ?case by (simp add: e max.commute)
qed

lemma fold_max_in: "fold max (map f xs) (a::'b::linorder) \<in> insert a (f ` set xs)"
proof (induct xs arbitrary: a)
  case Nil thus ?case by simp
next
  case (Cons y ys)
  have "fold max (map f (y#ys)) a = fold max (map f ys) (max (f y) a)" by simp
  also have "\<dots> \<in> insert (max (f y) a) (f ` set ys)" by (rule Cons.hyps)
  finally have mem: "fold max (map f (y#ys)) a \<in> insert (max (f y) a) (f ` set ys)" .
  have "max (f y) a = f y \<or> max (f y) a = a" by (simp add: max_def)
  thus ?case using mem by auto
qed

(* ---- strict fold-min/max bound helpers (for the merge sortedness/overlap proof) ---- *)
lemma fold_max_ge_elem: "x \<in> set xs \<Longrightarrow> f x \<le> fold max (map f xs) (a::'b::linorder)"
proof (induct xs arbitrary: a)
  case (Cons y ys)
  show ?case
  proof (cases "x = y")
    case True
    have "f y \<le> max (f y) a" by simp
    also have "\<dots> \<le> fold max (map f ys) (max (f y) a)" by (rule fold_max_ge_base)
    also have "\<dots> = fold max (map f (y#ys)) a" by simp
    finally show ?thesis using True by simp
  next
    case False
    hence "x \<in> set ys" using Cons.prems by simp
    thus ?thesis using Cons.hyps by simp
  qed
qed simp

(* ---- output-overlap characterisations of the symmetric connection bit ---- *)
lemma conn_band:
  assumes nw: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v nw"
      and x:  "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      and c:  "is_connected Temporal.Past nw x \<or> is_connected Temporal.Past x nw"
  shows "lowest_out x \<le> highest_out nw + 1 \<and> lowest_out nw \<le> highest_out x + 1"
proof -
  consider "lowest_out nw \<le> highest_out x \<and> lowest_out x \<le> highest_out nw + 1"
         | "lowest_out x \<le> highest_out nw \<and> lowest_out nw \<le> highest_out x + 1"
    using c is_connected_eq_output_overlap[OF nw x] is_connected_eq_output_overlap[OF x nw] by auto
  thus ?thesis by cases linarith+
qed

lemma nonconn_dichotomy:
  assumes nw: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v nw"
      and x:  "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      and nc: "\<not> (is_connected Temporal.Past nw x \<or> is_connected Temporal.Past x nw)"
  shows "highest_out x + 1 < lowest_out nw \<or> highest_out nw + 1 < lowest_out x"
proof (rule ccontr)
  assume "\<not> (highest_out x + 1 < lowest_out nw \<or> highest_out nw + 1 < lowest_out x)"
  hence A: "lowest_out nw \<le> highest_out x + 1" and B: "lowest_out x \<le> highest_out nw + 1" by auto
  have b1: "lowest_out nw \<le> highest_out nw" using nw by (auto simp: wf_Sat_Past_unfold)
  have b2: "lowest_out x \<le> highest_out x" using x by (auto simp: wf_Sat_Past_unfold)
  have "is_connected Temporal.Past nw x \<or> is_connected Temporal.Past x nw"
  proof (cases "lowest_out nw \<le> highest_out x")
    case True
    hence "is_connected Temporal.Past nw x" using B is_connected_eq_output_overlap[OF nw x] by simp
    thus ?thesis ..
  next
    case False
    hence "lowest_out x \<le> highest_out nw" using A b1 b2 by linarith
    hence "is_connected Temporal.Past x nw" using A is_connected_eq_output_overlap[OF x nw] by simp
    thus ?thesis ..
  qed
  with nc show False by simp
qed

(* ---- a \<not>overlapping, output-sorted, wf active list has output gaps \<ge> 2 ---- *)
lemma active_output_gap:
  assumes "\<forall>x\<in>set xs. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      and "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) xs"
      and "\<not> overlap xs Temporal.Past"
      and "wf_obs_seq obs"
  shows "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) xs"
  using assms
proof (induct xs rule: induct_list012)
  case 1 thus ?case by simp
next
  case (2 x) thus ?case by simp
next
  case (3 x y rest)
  have wfx: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using "3.prems"(1) by simp
  have wfy: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v y" using "3.prems"(1) by simp
  have reg: "highest_tp x < lowest_tp y" using "3.prems"(2) by simp
  have nc: "\<not> is_connected Temporal.Past x y" using "3.prems"(3) by simp
  have hoxloy: "highest_out x < lowest_out y"
    by (rule wf_Sat_region_output_order[OF wfx wfy "3.prems"(4) reg nc])
  have wfxlo: "lowest_out x \<le> highest_out x" using wfx by (auto simp: wf_Sat_Past_unfold)
  have wfylo: "lowest_out y \<le> highest_out y" using wfy by (auto simp: wf_Sat_Past_unfold)
  have e: "is_connected Temporal.Past x y = (lowest_out x \<le> highest_out y \<and> lowest_out y \<le> highest_out x + 1)"
    by (rule is_connected_eq_output_overlap[OF wfx wfy])
  have gap2: "Suc (highest_out x) < lowest_out y"
  proof -
    from nc e have nco: "\<not> (lowest_out x \<le> highest_out y \<and> lowest_out y \<le> highest_out x + 1)" by simp
    have loxhoy: "lowest_out x \<le> highest_out y" using wfxlo hoxloy wfylo by linarith
    from nco loxhoy have "\<not> (lowest_out y \<le> highest_out x + 1)" by blast
    thus ?thesis by simp
  qed
  have ih: "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) (y # rest)"
  proof (rule "3.hyps")
    show "\<forall>x\<in>set (y#rest). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using "3.prems"(1) by simp
    show "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (y#rest)" using "3.prems"(2) by simp
    show "\<not> overlap (y#rest) Temporal.Past" using "3.prems"(3) by simp
    show "wf_obs_seq obs" using "3.prems"(4) .
  qed
  have "\<forall>w\<in>set (y#rest). Suc (highest_out x) < lowest_out w"
  proof
    fix w assume "w \<in> set (y#rest)"
    then consider "w = y" | "w \<in> set rest" by auto
    thus "Suc (highest_out x) < lowest_out w"
    proof cases
      case 1 thus ?thesis using gap2 by simp
    next
      case 2
      have "Suc (highest_out y) < lowest_out w" using ih 2 by auto
      thus ?thesis using gap2 wfylo by linarith
    qed
  qed
  with ih show ?case by simp
qed

(* ---- once the symmetric connection bit turns off (rightward) it stays off ---- *)
lemma conn_false_stays_right:
  assumes wfall: "\<forall>x\<in>set (a#b#cs). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      and wfnw:  "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v nw"
      and sord:  "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (a#b#cs)"
      and ca:    "is_connected Temporal.Past nw a \<or> is_connected Temporal.Past a nw"
      and ncb:   "\<not> (is_connected Temporal.Past nw b \<or> is_connected Temporal.Past b nw)"
  shows "\<forall>c\<in>set (b#cs). \<not> (is_connected Temporal.Past nw c \<or> is_connected Temporal.Past c nw)"
proof
  fix c assume cin: "c \<in> set (b#cs)"
  have wfa: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v a" using wfall by simp
  have wfb: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v b" using wfall by simp
  have wfc: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v c" using wfall cin by auto
  have lob: "lowest_out b \<le> highest_out b" using wfb by (auto simp: wf_Sat_Past_unfold)
  have hoa_lob: "highest_out a < lowest_out b" using sord by simp
  have nwa: "lowest_out nw \<le> highest_out a + 1" using conn_band[OF wfnw wfa ca] by simp
  have nwb: "highest_out nw + 1 < lowest_out b"
  proof -
    from nonconn_dichotomy[OF wfnw wfb ncb]
    have "highest_out b + 1 < lowest_out nw \<or> highest_out nw + 1 < lowest_out b" .
    moreover have "\<not> (highest_out b + 1 < lowest_out nw)" using nwa hoa_lob lob by linarith
    ultimately show ?thesis by blast
  qed
  have lobc: "lowest_out b \<le> lowest_out c"
  proof (cases "c = b")
    case True thus ?thesis by simp
  next
    case False
    hence "c \<in> set cs" using cin by simp
    hence "highest_out b < lowest_out c" using sord by auto
    thus ?thesis using lob by simp
  qed
  show "\<not> (is_connected Temporal.Past nw c \<or> is_connected Temporal.Past c nw)"
  proof
    assume "is_connected Temporal.Past nw c \<or> is_connected Temporal.Past c nw"
    from conn_band[OF wfnw wfc this] have "lowest_out c \<le> highest_out nw + 1" by simp
    with nwb lobc show False by linarith
  qed
qed

lemma takeWhile_mid_ne:
  "length bs = length ss \<Longrightarrow> (\<exists>b\<in>set bs. b) \<Longrightarrow>
   map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not> b) (zip bs ss))) \<noteq> []"
proof (induct bs arbitrary: ss)
  case Nil thus ?case by simp
next
  case (Cons b bs)
  from Cons.prems(1) obtain s ss' where ss: "ss = s # ss'" "length bs = length ss'"
    by (cases ss) auto
  show ?case
  proof (cases b)
    case True
    thus ?thesis using ss by simp
  next
    case False
    with Cons.prems(2) have "\<exists>b\<in>set bs. b" by simp
    with Cons.hyps ss have "map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not> b) (zip bs ss'))) \<noteq> []" by simp
    thus ?thesis using ss False by simp
  qed
qed

(* structural core of the active-list merge: result is sorted + \<not>overlapping + elements-wf,
   from element-wf + sorted + \<not>overlap + cc-wf (NO base coverage clause — usable under a
   changed ooov\<beta> where the freshly-inserted \<beta> breaks the old list's coverage). *)

(* ===== n-ary merge correctness (DIRECT, order-independent fold-fields): the chain-merge of a
   SINGLETON sat with connected xs is wf_Sat, where any covered \<beta> in a gap is absorbed (coverage).
   This is what the SINCE-Past \<beta>-insertion merge sub-case needs (fresh \<beta> at i may land interior). ===== *)
text \<open>Geometric core for the wf_Sats strengthening: for any wf_Sat Past sat whose highest_tp window
  is a non-empty Range a2 b2 that actively contributes (a2 \<le> highest_out), the highest output is pinned
  to min b2 (seq s).  Uses only the ABOVE-ht pure-\<alpha> run, so it needs NO seq=reach invariant — lets the
  merge inherit the ho-half of sat_endpoints_ok for free.\<close>
lemma wf_Sat_imp_ho:
  assumes wfobs: "wf_obs_seq obs"
      and wf:   "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      and aph:  "qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (seq s)) = Ranges.Range a2 b2"
      and a2ho: "a2 \<le> highest_out s"
  shows "highest_out s = min b2 (seq s)"
proof -
  let ?lt = "lowest_tp s" and ?ht = "highest_tp s" and ?lo = "lowest_out s" and ?ho = "highest_out s"
  have pre: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sat_def)
  from pre have P: "?lt \<le> ?ht" "?lo \<le> ?ho" "?ht \<le> ?ho" "?ho \<le> seq s" "(v, ?ht) \<in> ooov\<beta>"
      "\<forall>i\<in>{?ht + 1 .. seq s}. (proj v, i) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Past_unfold)
  have outeq: "{?lo .. ?ho} =
      {i. \<exists>j. (v,i,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> ?lt \<le> j \<and> j \<le> ?ht
              \<and> tp_qualifies I obs j i}"
    using wf by (simp add: wf_Sat_def)
  have ab2: "a2 \<le> b2" using qual_band_le[OF aph] .
  have b2mem: "in_range b2 (qual_band I obs ?ht (Ranges.Range ?lt (seq s)))"
    using aph ab2 by (simp add: in_range_def)
  have b2q: "tp_qualifies I obs ?ht b2" and b2r: "?lt \<le> b2" "b2 \<le> seq s"
    using qual_band_in_range[OF wfobs] b2mem by (auto simp: in_range_def)
  have a2mem: "in_range a2 (qual_band I obs ?ht (Ranges.Range ?lt (seq s)))"
    using aph ab2 by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs ?ht a2"
    using qual_band_in_range[OF wfobs] a2mem by auto
  have "?ho \<in> {?lo..?ho}" using P(2) by simp
  then obtain j where jh: "j \<le> ?ht" and tqj: "tp_qualifies I obs j ?ho" using outeq by fast
  have upper: "snd (approximate_ts ?ho obs) \<le> enat (fst (approximate_ts ?ht obs)) + right I"
  proof -
    have "snd (approximate_ts ?ho obs) \<le> enat (fst (approximate_ts j obs)) + right I"
      using tqj unfolding tp_qualifies_def by auto
    moreover have "enat (fst (approximate_ts j obs)) + right I \<le> enat (fst (approximate_ts ?ht obs)) + right I"
      using approximate_ts_mono_wf[OF wfobs, of j ?ht] jh by (auto simp: add_right_mono)
    ultimately show ?thesis by (meson order_trans)
  qed
  have lower: "left I = 0 \<or> snd (approximate_ts ?ht obs) + enat (left I) \<le> enat (fst (approximate_ts ?ho obs))"
  proof (cases "left I = 0")
    case True thus ?thesis by simp
  next
    case False
    have "snd (approximate_ts ?ht obs) + enat (left I) \<le> enat (fst (approximate_ts a2 obs))"
      using a2q False unfolding tp_qualifies_def by auto
    moreover have "enat (fst (approximate_ts a2 obs)) \<le> enat (fst (approximate_ts ?ho obs))"
      using approximate_ts_mono_wf[OF wfobs, of a2 ?ho] a2ho by auto
    ultimately show ?thesis by (meson order_trans)
  qed
  have tqht: "tp_qualifies I obs ?ht ?ho" unfolding tp_qualifies_def using lower upper by simp
  have ltho: "?lt \<le> ?ho" using P(1) P(3) by simp
  have "in_range ?ho (qual_band I obs ?ht (Ranges.Range ?lt (seq s)))"
    using qual_band_in_range[OF wfobs] tqht ltho P(4) by (auto simp: in_range_def)
  hence hob2: "?ho \<le> b2" using aph by (simp add: in_range_def)
  have htb2: "?ht \<le> b2" using P(3) hob2 by simp
  have seqb2: "(v,b2,?ht) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
    unfolding SEQ_def using htb2 P(5) P(6) b2r(2) by (auto simp: atLeastLessThanSuc_atLeastAtMost)
  have "b2 \<in> {?lo..?ho}" using outeq seqb2 P(1) b2q by auto
  hence b2ho: "b2 \<le> ?ho" by simp
  show ?thesis using hob2 b2ho b2r(2) by simp
qed
text \<open>Associativity of the merge in terms of its (order-independent) fold-fields: merging a block
  @{term ys} into an already-merged @{term \<open>chain_merge sat xs\<close>} yields the same Sat as merging the
  combined block @{term \<open>xs @ ys\<close>} into @{term sat}.  This is what lets the cluster-fold invariant
  treat each accumulator element as the merge of ALL inputs in its region: absorbing a later update
  just enlarges the cluster.  (The output accumulator differs, but the Sat — the @{const fst} — agrees.)\<close>
lemma chain_merge_assoc:
  "fst (chain_merge Temporal.Past (fst (chain_merge Temporal.Past sat xs a1)) ys a2)
   = fst (chain_merge Temporal.Past sat (xs @ ys) a3)"
  by (rule Sat.expand)
     (simp_all add: chain_merge_lowest_tp chain_merge_highest_tp chain_merge_seq
                    chain_merge_lowest_out chain_merge_highest_out)

text \<open>A merge contains each of its constituents: the fold-fields bound every element of
  @{term \<open>insert sat (set xs)\<close>}.  Gives the @{thm is_connected_mono}/@{thm is_connected_mono_snd}
  side-conditions (cc \<supseteq> y) when lifting "x connects to a constituent y" to "x connects to cc".\<close>
lemma chain_merge_contains:
  assumes ein: "y \<in> insert sat (set xs)"
  shows "lowest_tp (fst (chain_merge Temporal.Past sat xs acc)) \<le> lowest_tp y \<and>
         seq y \<le> seq (fst (chain_merge Temporal.Past sat xs acc)) \<and>
         lowest_out (fst (chain_merge Temporal.Past sat xs acc)) \<le> lowest_out y \<and>
         highest_out y \<le> highest_out (fst (chain_merge Temporal.Past sat xs acc))"
proof (intro conjI)
  show "lowest_tp (fst (chain_merge Temporal.Past sat xs acc)) \<le> lowest_tp y"
    unfolding chain_merge_lowest_tp
    using ein fold_min_le_base[of "map lowest_tp xs" "lowest_tp sat"]
              fold_min_le_elem[of y xs lowest_tp "lowest_tp sat"] by auto
next
  show "seq y \<le> seq (fst (chain_merge Temporal.Past sat xs acc))"
    unfolding chain_merge_seq
    using ein fold_max_ge_base[of "seq sat" "map seq xs"]
              fold_max_ge_elem[of y xs seq "seq sat"] by auto
next
  show "lowest_out (fst (chain_merge Temporal.Past sat xs acc)) \<le> lowest_out y"
    unfolding chain_merge_lowest_out
    using ein fold_min_le_base[of "map lowest_out xs" "lowest_out sat"]
              fold_min_le_elem[of y xs lowest_out "lowest_out sat"] by auto
next
  show "highest_out y \<le> highest_out (fst (chain_merge Temporal.Past sat xs acc))"
    unfolding chain_merge_highest_out
    using ein fold_max_ge_base[of "highest_out sat" "map highest_out xs"]
              fold_max_ge_elem[of y xs highest_out "highest_out sat"] by auto
qed

text \<open>Flatten a merged sub-cluster inside a chain_merge: merging the already-merged block (the cmerge
  of c # cs) is the same Sat as merging its constituents c # cs directly.  Lets the cluster-fold rewrite
  an accumulator element (= merge of its cluster) back to its raw inputs, so the final element is
  chain_merge of a FLAT input list — the shape the cluster-merge wf lemma needs.\<close>
lemma chain_merge_flatten:
  "fst (chain_merge Temporal.Past sat (fst (chain_merge Temporal.Past c cs []) # ys) a)
 = fst (chain_merge Temporal.Past sat (c # cs @ ys) a)"
  by (rule Sat.expand)
     (simp_all add: chain_merge_lowest_tp chain_merge_highest_tp chain_merge_seq
                    chain_merge_lowest_out chain_merge_highest_out
                    fold_min_base_min fold_max_base_max
              del: chain_merge.simps)

text \<open>Iterated @{thm chain_merge_flatten}: merging a list of already-merged clusters equals merging
  the concatenation of their raw inputs.  This is the merge-case workhorse of the cluster-fold —
  @{const insert_into_active_inner} merges the new update with a block of accumulator elements (each a
  cluster-merge), and the result is the merge of the new update with all those clusters' inputs.\<close>
lemma chain_merge_flatten_concat:
  "(\<forall>cl\<in>set css. cl \<noteq> []) \<Longrightarrow>
   fst (chain_merge Temporal.Past sat (map (\<lambda>cl. fst (chain_merge Temporal.Past (hd cl) (tl cl) [])) css) a)
 = fst (chain_merge Temporal.Past sat (concat css) a)"
proof (induction css arbitrary: sat a)
  case Nil thus ?case by simp
next
  case (Cons cl rest)
  have cl_ne: "cl \<noteq> []" using Cons.prems by simp
  have rest_ne: "\<forall>cl\<in>set rest. cl \<noteq> []" using Cons.prems by simp
  let ?cm = "\<lambda>cl. fst (chain_merge Temporal.Past (hd cl) (tl cl) [])"
  let ?sat' = "fst (chain_merge Temporal.Past sat (hd cl # tl cl) [])"
  have "fst (chain_merge Temporal.Past sat (map ?cm (cl # rest)) a)
      = fst (chain_merge Temporal.Past sat (?cm cl # map ?cm rest) a)" by simp
  also have "... = fst (chain_merge Temporal.Past sat ((hd cl # tl cl) @ map ?cm rest) a)"
    using chain_merge_flatten[of sat "hd cl" "tl cl" "map ?cm rest" a] by simp
  also have "... = fst (chain_merge Temporal.Past ?sat' (map ?cm rest) [])"
    by (metis chain_merge_assoc)
  also have "... = fst (chain_merge Temporal.Past ?sat' (concat rest) [])"
    using Cons.IH[OF rest_ne] by blast
  also have "... = fst (chain_merge Temporal.Past sat ((hd cl # tl cl) @ concat rest) a)"
    by (metis chain_merge_assoc)
  also have "... = fst (chain_merge Temporal.Past sat (concat (cl # rest)) a)"
    using cl_ne by simp
  finally show ?case .
qed

text \<open>The Sat obtained by merging a finite nonempty set of Sats: each field is the Min/Max of the
  corresponding field over the set.  This is the order-independent "merge of a cluster" used by the
  cluster-fold invariant — union of clusters merges by Min/Max-of-union, no list bookkeeping.\<close>
definition set_merge :: "Sat set \<Rightarrow> Sat" where
  "set_merge S = Sat (Min (lowest_tp ` S)) (Max (highest_tp ` S)) (Max (seq ` S))
                     (Min (lowest_out ` S)) (Max (highest_out ` S))"

lemma set_merge_sel:
  "lowest_tp (set_merge S) = Min (lowest_tp ` S)"
  "highest_tp (set_merge S) = Max (highest_tp ` S)"
  "seq (set_merge S) = Max (seq ` S)"
  "lowest_out (set_merge S) = Min (lowest_out ` S)"
  "highest_out (set_merge S) = Max (highest_out ` S)"
  by (simp_all add: set_merge_def)

text \<open>Bridge: @{const chain_merge} of a nonempty list = @{const set_merge} of its element-set
  (the fold-fields are exactly the Min/Max over the set).  Lets the cluster-fold work with the
  order-independent @{const set_merge} and convert back to @{const chain_merge} for the cluster-wf lemma.\<close>
lemma chain_merge_eq_set_merge:
  "fst (chain_merge Temporal.Past c cs []) = set_merge (set (c # cs))"
  by (rule Sat.expand)
     (simp only: set_merge_def Sat.sel chain_merge_lowest_tp chain_merge_highest_tp chain_merge_seq
                 chain_merge_lowest_out chain_merge_highest_out min_image_eq_fold max_image_eq_fold)

lemma set_merge_singleton: "set_merge {x} = x"
  by (rule Sat.expand) (simp_all add: set_merge_def)

text \<open>Flattening for @{const set_merge}: merging the cluster-merges equals merging the flat union
  (Min of per-cluster Mins = Min of the union).  This is the @{const set_merge} analogue of
  @{thm chain_merge_flatten_concat}, used by the cluster-fold's merge step.\<close>
lemma set_merge_flatten:
  assumes A: "finite \<C>" "\<C> \<noteq> {}" and S: "\<And>S. S \<in> \<C> \<Longrightarrow> finite S \<and> S \<noteq> {}"
  shows "set_merge (set_merge ` \<C>) = set_merge (\<Union> \<C>)"
proof -
  have lt: "Min (lowest_tp ` set_merge ` \<C>) = Min (lowest_tp ` \<Union>\<C>)"
  proof -
    have "Min (lowest_tp ` set_merge ` \<C>) = Min ((\<lambda>S. Min (lowest_tp ` S)) ` \<C>)"
      by (simp add: image_image set_merge_def)
    also have "\<dots> = Min (\<Union> ((\<lambda>S. lowest_tp ` S) ` \<C>))"
      by (rule Min_Union_image[symmetric]) (use A S in auto)
    also have "\<dots> = Min (lowest_tp ` \<Union>\<C>)" by (simp add: image_Union)
    finally show ?thesis .
  qed
  have ht: "Max (highest_tp ` set_merge ` \<C>) = Max (highest_tp ` \<Union>\<C>)"
  proof -
    have "Max (highest_tp ` set_merge ` \<C>) = Max ((\<lambda>S. Max (highest_tp ` S)) ` \<C>)"
      by (simp add: image_image set_merge_def)
    also have "\<dots> = Max (\<Union> ((\<lambda>S. highest_tp ` S) ` \<C>))"
      by (rule Max_Union_image[symmetric]) (use A S in auto)
    also have "\<dots> = Max (highest_tp ` \<Union>\<C>)" by (simp add: image_Union)
    finally show ?thesis .
  qed
  have sq: "Max (seq ` set_merge ` \<C>) = Max (seq ` \<Union>\<C>)"
  proof -
    have "Max (seq ` set_merge ` \<C>) = Max ((\<lambda>S. Max (seq ` S)) ` \<C>)"
      by (simp add: image_image set_merge_def)
    also have "\<dots> = Max (\<Union> ((\<lambda>S. seq ` S) ` \<C>))"
      by (rule Max_Union_image[symmetric]) (use A S in auto)
    also have "\<dots> = Max (seq ` \<Union>\<C>)" by (simp add: image_Union)
    finally show ?thesis .
  qed
  have lo: "Min (lowest_out ` set_merge ` \<C>) = Min (lowest_out ` \<Union>\<C>)"
  proof -
    have "Min (lowest_out ` set_merge ` \<C>) = Min ((\<lambda>S. Min (lowest_out ` S)) ` \<C>)"
      by (simp add: image_image set_merge_def)
    also have "\<dots> = Min (\<Union> ((\<lambda>S. lowest_out ` S) ` \<C>))"
      by (rule Min_Union_image[symmetric]) (use A S in auto)
    also have "\<dots> = Min (lowest_out ` \<Union>\<C>)" by (simp add: image_Union)
    finally show ?thesis .
  qed
  have ho: "Max (highest_out ` set_merge ` \<C>) = Max (highest_out ` \<Union>\<C>)"
  proof -
    have "Max (highest_out ` set_merge ` \<C>) = Max ((\<lambda>S. Max (highest_out ` S)) ` \<C>)"
      by (simp add: image_image set_merge_def)
    also have "\<dots> = Max (\<Union> ((\<lambda>S. highest_out ` S) ` \<C>))"
      by (rule Max_Union_image[symmetric]) (use A S in auto)
    also have "\<dots> = Max (highest_out ` \<Union>\<C>)" by (simp add: image_Union)
    finally show ?thesis .
  qed
  show ?thesis by (simp only: set_merge_def lt ht sq lo ho)
qed

text \<open>The cluster-fold's merge step: inserting @{term u} into a result list whose elements are the
  cluster-merges @{term \<open>map set_merge Css\<close>} and merging the connected block @{term Css} produces the
  @{const set_merge} of @{term u} unioned with the flattened clusters.  Combines
  @{thm chain_merge_eq_set_merge}, @{thm set_merge_singleton}, @{thm set_merge_flatten}.\<close>
lemma chain_merge_clusters_eq_set_merge:
  assumes "\<And>S. S \<in> set Css \<Longrightarrow> finite S \<and> S \<noteq> {}"
  shows "fst (chain_merge Temporal.Past u (map set_merge Css) []) = set_merge (insert u (\<Union> (set Css)))"
proof -
  have "fst (chain_merge Temporal.Past u (map set_merge Css) []) = set_merge (set (u # map set_merge Css))"
    by (rule chain_merge_eq_set_merge)
  also have "\<dots> = set_merge (insert u (set_merge ` set Css))" by simp
  also have "\<dots> = set_merge (set_merge ` insert {u} (set Css))"
    by (simp add: set_merge_singleton)
  also have "\<dots> = set_merge (\<Union> (insert {u} (set Css)))"
    by (rule set_merge_flatten) (use assms in auto)
  also have "\<dots> = set_merge (insert u (\<Union> (set Css)))" by simp
  finally show ?thesis .
qed

text \<open>Structural bridge: a Sat connecting to a cluster's @{const set_merge} (in either direction)
  output-overlaps the cluster's output hull @{term \<open>[Min (lowest_out`S), Max (highest_out`S)]\<close>}
  (with mutual +1 slack).  Proven from @{const past_overlap_pair} arithmetic alone — does NOT need
  @{term \<open>set_merge S\<close>} to be @{const wf_Sat} (which is unavailable mid-fold).  This is the first
  half of the hull\<rightarrow>element connectivity translation the cluster-fold needs.\<close>
lemma is_connected_set_merge_outD:
  assumes ne: "S \<noteq> {}" and fin: "finite S"
      and Swf: "\<And>e. e \<in> S \<Longrightarrow> lowest_out e \<le> highest_out e"
      and uwf: "lowest_out u \<le> highest_out u"
      and conn: "is_connected Temporal.Past u (set_merge S) \<or> is_connected Temporal.Past (set_merge S) u"
  shows "lowest_out u \<le> Max (highest_out ` S) + 1 \<and> Min (lowest_out ` S) \<le> highest_out u + 1"
proof -
  have nemin: "Min (lowest_out ` S) \<le> Max (highest_out ` S)"
  proof -
    obtain e where e: "e \<in> S" using ne by blast
    have "Min (lowest_out ` S) \<le> lowest_out e" using e fin by (simp)
    also have "\<dots> \<le> highest_out e" using Swf e by simp
    also have "\<dots> \<le> Max (highest_out ` S)" using e fin by (simp)
    finally show ?thesis .
  qed
  show ?thesis using conn uwf nemin
    by (auto simp: is_connected_def past_overlap_pair_def wf_overlapping_def set_merge_sel min_def max_def)
qed

text \<open>Second half of hull\<rightarrow>element connectivity: if @{term u} output-overlaps the cluster's output
  hull (with +1 slack) and the cluster is output-convex (its tiles @{term \<open>[lowest_out e, highest_out e]\<close>}
  cover every hull point — the @{term tile} hypothesis), then @{term u} connects to SOME cluster element.
  Witness = the hull point @{term \<open>max Mn (min (lowest_out u) Mx)\<close>} (clamp of @{term u}'s left output
  into the hull); one of @{thm is_connected_eq_output_overlap}'s two directions then fires.\<close>
lemma output_hull_overlap_imp_elem:
  assumes ne: "S \<noteq> {}" and fin: "finite S"
      and Swf: "\<And>e. e \<in> S \<Longrightarrow> wf_Sat Temporal.Past proj I obs ooov\<alpha> B v e"
      and uwf: "wf_Sat Temporal.Past proj I obs ooov\<alpha> B v u"
      and tile: "\<And>p. Min (lowest_out`S) \<le> p \<Longrightarrow> p \<le> Max (highest_out`S) \<Longrightarrow> \<exists>e\<in>S. lowest_out e \<le> p \<and> p \<le> highest_out e"
      and ov1: "lowest_out u \<le> Max (highest_out`S) + 1"
      and ov2: "Min (lowest_out`S) \<le> highest_out u + 1"
  shows "\<exists>e\<in>S. is_connected Temporal.Past u e \<or> is_connected Temporal.Past e u"
proof -
  define Mn where "Mn = Min (lowest_out`S)"
  define Mx where "Mx = Max (highest_out`S)"
  define p where "p = max Mn (min (lowest_out u) Mx)"
  have lou_hou: "lowest_out u \<le> highest_out u" using uwf by (auto simp: wf_Sat_Past_unfold)
  have minmax: "Mn \<le> Mx"
  proof -
    obtain e where e: "e \<in> S" using ne by blast
    have "Mn \<le> lowest_out e" using e fin by (simp add: Mn_def)
    also have "\<dots> \<le> highest_out e" using Swf[OF e] by (auto simp: wf_Sat_Past_unfold)
    also have "\<dots> \<le> Mx" using e fin by (simp add: Mx_def)
    finally show ?thesis .
  qed
  have p1: "Mn \<le> p" by (simp add: p_def)
  have p2: "p \<le> Mx" using minmax by (simp add: p_def)
  obtain e where e: "e \<in> S" and elo: "lowest_out e \<le> p" and eho: "p \<le> highest_out e"
    using tile[of p] p1 p2 unfolding Mn_def Mx_def by blast
  have ewf: "wf_Sat Temporal.Past proj I obs ooov\<alpha> B v e" using Swf[OF e] .
  have eho_e: "lowest_out e \<le> highest_out e" using ewf by (auto simp: wf_Sat_Past_unfold)
  have lou_le: "lowest_out u \<le> min (lowest_out u) Mx + 1" using ov1 by (simp add: min_def Mx_def)
  have c1: "lowest_out u \<le> highest_out e + 1" using lou_le eho by (simp add: p_def)
  have minle: "min (lowest_out u) Mx \<le> highest_out u + 1" using lou_hou min.cobounded1[of "lowest_out u" Mx] by linarith
  have p_le: "p \<le> highest_out u + 1" using ov2 minle by (simp add: p_def Mn_def)
  have c2: "lowest_out e \<le> highest_out u + 1" using elo p_le by linarith
  show ?thesis
  proof (cases "lowest_out u \<le> highest_out e")
    case True
    with c2 have "is_connected Temporal.Past u e" using is_connected_eq_output_overlap[OF uwf ewf] by simp
    thus ?thesis using e by blast
  next
    case False
    hence "lowest_out e \<le> highest_out u" using eho_e lou_hou by linarith
    with c1 have "is_connected Temporal.Past e u" using is_connected_eq_output_overlap[OF ewf uwf] by simp
    thus ?thesis using e by blast
  qed
qed

text \<open>Hull\<rightarrow>element connectivity (the fold's interface): if @{term u} connects to a cluster's
  @{const set_merge} (the conn-bitmask test against a result element), then it connects to some
  actual element of the cluster.  Composition of @{thm is_connected_set_merge_outD} (extract output
  hull overlap) and @{thm output_hull_overlap_imp_elem} (convexity \<Longrightarrow> a tile is hit).\<close>
lemma connected_set_merge_imp_elem:
  assumes ne: "S \<noteq> {}" and fin: "finite S"
      and Swf: "\<And>e. e \<in> S \<Longrightarrow> wf_Sat Temporal.Past proj I obs ooov\<alpha> B v e"
      and uwf: "wf_Sat Temporal.Past proj I obs ooov\<alpha> B v u"
      and tile: "\<And>p. Min (lowest_out`S) \<le> p \<Longrightarrow> p \<le> Max (highest_out`S) \<Longrightarrow> \<exists>e\<in>S. lowest_out e \<le> p \<and> p \<le> highest_out e"
      and conn: "is_connected Temporal.Past u (set_merge S) \<or> is_connected Temporal.Past (set_merge S) u"
  shows "\<exists>e\<in>S. is_connected Temporal.Past u e \<or> is_connected Temporal.Past e u"
proof -
  have luho: "\<And>e. e \<in> S \<Longrightarrow> lowest_out e \<le> highest_out e" using Swf by (auto simp: wf_Sat_Past_unfold)
  have uho: "lowest_out u \<le> highest_out u" using uwf by (auto simp: wf_Sat_Past_unfold)
  from is_connected_set_merge_outD[OF ne fin luho uho conn]
  have ov1: "lowest_out u \<le> Max (highest_out ` S) + 1" and ov2: "Min (lowest_out ` S) \<le> highest_out u + 1" by auto
  show ?thesis by (rule output_hull_overlap_imp_elem[OF ne fin Swf uwf tile ov1 ov2])
qed

lemma eok_lowest_out_mono:
  assumes wfobs: "wf_obs_seq obs"
      and eok_a: "sat_endpoints_ok I obs a"
      and eok_b: "sat_endpoints_ok I obs b"
      and tp_le: "lowest_tp a \<le> lowest_tp b"
  shows "lowest_out a \<le> lowest_out b"
proof -
  from eok_a obtain a1 b1 a2 b2 :: nat where
      ra: "qual_band I obs (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a)) = Ranges.Range a1 b1"
    and loa: "lowest_out a = max a1 (lowest_tp a)" unfolding sat_endpoints_ok_def by blast
  from eok_b obtain a1' b1' a2' b2' :: nat where
      rb: "qual_band I obs (lowest_tp b) (Ranges.Range (lowest_tp b) (seq b)) = Ranges.Range a1' b1'"
    and lob: "lowest_out b = max a1' (lowest_tp b)" unfolding sat_endpoints_ok_def by blast
  note mwf = approximate_ts_mono_wf[OF wfobs]
  have ab1: "a1 \<le> b1" using qual_band_le[OF ra] .
  have a1mem: "in_range a1 (qual_band I obs (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a)))"
    using ra ab1 by (simp add: in_range_def)
  have a1q: "tp_qualifies I obs (lowest_tp a) a1" and a1run: "lowest_tp a \<le> a1" "a1 \<le> seq a"
    using qual_band_in_range[OF wfobs] a1mem by (auto simp: in_range_def)
  have ab1': "a1' \<le> b1'" using qual_band_le[OF rb] .
  have a1'mem: "in_range a1' (qual_band I obs (lowest_tp b) (Ranges.Range (lowest_tp b) (seq b)))"
    using rb ab1' by (simp add: in_range_def)
  have a1'q: "tp_qualifies I obs (lowest_tp b) a1'" and a1'run: "lowest_tp b \<le> a1'"
    using qual_band_in_range[OF wfobs] a1'mem by (auto simp: in_range_def)
  let ?m = "max a1' (lowest_tp b)"
  have mge: "a1' \<le> ?m" "lowest_tp b \<le> ?m" by simp_all
  have a1m: "a1 \<le> ?m"
  proof (rule ccontr)
    assume "\<not> a1 \<le> ?m"
    hence mlt: "?m < a1" by (simp add: not_le)
    have mseq: "?m \<le> seq a" using mlt a1run(2) by simp
    have mlo: "lowest_tp a \<le> ?m" using tp_le mge(2) by simp
    have low: "left I = 0 \<or> snd (approximate_ts (lowest_tp a) obs) + enat (left I) \<le> enat (fst (approximate_ts ?m obs))"
    proof (cases "left I = 0")
      case True thus ?thesis by simp
    next
      case False
      have "snd (approximate_ts (lowest_tp b) obs) + enat (left I) \<le> enat (fst (approximate_ts a1' obs))"
        using a1'q False unfolding tp_qualifies_def by auto
      moreover have "snd (approximate_ts (lowest_tp a) obs) \<le> snd (approximate_ts (lowest_tp b) obs)"
        using mwf[of "lowest_tp a" "lowest_tp b"] tp_le by auto
      moreover have "enat (fst (approximate_ts a1' obs)) \<le> enat (fst (approximate_ts ?m obs))"
        using mwf[of a1' ?m] mge(1) by auto
      ultimately show ?thesis by (meson add_right_mono order_trans)
    qed
    have up: "snd (approximate_ts ?m obs) \<le> enat (fst (approximate_ts (lowest_tp a) obs)) + right I"
    proof -
      have "snd (approximate_ts ?m obs) \<le> snd (approximate_ts a1 obs)"
        using mwf[of ?m a1] mlt by auto
      moreover have "snd (approximate_ts a1 obs) \<le> enat (fst (approximate_ts (lowest_tp a) obs)) + right I"
        using a1q unfolding tp_qualifies_def by auto
      ultimately show ?thesis by (meson order_trans)
    qed
    have mq: "tp_qualifies I obs (lowest_tp a) ?m" unfolding tp_qualifies_def using low up by simp
    have "in_range ?m (qual_band I obs (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a)))"
      using qual_band_in_range[OF wfobs] mq mlo mseq by (auto simp: in_range_def)
    hence "a1 \<le> ?m" using ra by (simp add: in_range_def)
    with mlt show False by linarith
  qed
  show ?thesis unfolding loa lob using a1m tp_le by simp
qed

text \<open>Output-convexity of a cluster: its output tiles @{term \<open>[lowest_out e, highest_out e]\<close>} cover
  every point of the output hull (no internal gap).  This is exactly the @{term tile} hypothesis of
  @{thm connected_set_merge_imp_elem} / @{thm output_hull_overlap_imp_elem}; it is the invariant the
  cluster-fold maintains (a merge's new element @{term u} bridges the gaps between the merged sub-clusters).\<close>
definition output_convex :: "Sat set \<Rightarrow> bool" where
  "output_convex S \<longleftrightarrow> (\<forall>p. Min (lowest_out ` S) \<le> p \<longrightarrow> p \<le> Max (highest_out ` S)
                          \<longrightarrow> (\<exists>e\<in>S. lowest_out e \<le> p \<and> p \<le> highest_out e))"

lemma output_convex_singleton: "output_convex {x}"
  by (auto simp: output_convex_def)

text \<open>Base case of the cluster-fold: a @{const overlap}-free active list is its own partition into
  singleton clusters (each @{term \<open>{a}\<close>} merges to @{term a}).\<close>
lemma map_set_merge_singletons: "map set_merge (map (\<lambda>a. {a}) A) = A"
  by (induct A) (auto simp: set_merge_singleton)

text \<open>Convexity maintenance (the cluster-fold's merge-step obligation): merging a family @{term \<S>}
  of output-convex clusters with a new element @{term u} that connects to each (so @{term u}'s output
  touch-overlaps each cluster's output hull) yields an output-convex set.  @{term u} bridges every gap
  between sub-cluster hulls: a hull point @{term p} is covered by @{term u} (if u's output covers p)
  else by the sub-cluster whose hull straddles @{term p} — and @{thm is_connected_set_merge_outD}
  forces that sub-cluster's hull to reach @{term p} (no gap survives).\<close>
lemma output_convex_insert_connected:
  assumes finS: "finite \<S>" and Sne: "\<S> \<noteq> {}"
      and Sprop: "\<And>S. S \<in> \<S> \<Longrightarrow> finite S \<and> S \<noteq> {} \<and> output_convex S \<and> (\<forall>e\<in>S. wf_Sat Temporal.Past proj I obs ooov\<alpha> B v e)"
      and uwf: "wf_Sat Temporal.Past proj I obs ooov\<alpha> B v u"
      and uconn: "\<And>S. S \<in> \<S> \<Longrightarrow> is_connected Temporal.Past u (set_merge S) \<or> is_connected Temporal.Past (set_merge S) u"
  shows "output_convex (insert u (\<Union>\<S>))"
proof (unfold output_convex_def, intro allI impI)
  fix p assume pge: "Min (lowest_out ` insert u (\<Union>\<S>)) \<le> p"
            and ple: "p \<le> Max (highest_out ` insert u (\<Union>\<S>))"
  have finU: "finite (\<Union>\<S>)" using finS Sprop by auto
  have neU: "\<Union>\<S> \<noteq> {}" using Sne Sprop by auto
  have uho: "lowest_out u \<le> highest_out u" using uwf by (auto simp: wf_Sat_Past_unfold)
  have fi1: "finite (lowest_out`\<Union>\<S>)" and fi2: "lowest_out`\<Union>\<S> \<noteq> {}"
   and fi3: "finite (highest_out`\<Union>\<S>)" and fi4: "highest_out`\<Union>\<S> \<noteq> {}" using finU neU by auto
  have minins: "Min (lowest_out ` insert u (\<Union>\<S>)) = min (lowest_out u) (Min (lowest_out`\<Union>\<S>))"
    using fi1 fi2 by (simp)
  have maxins: "Max (highest_out ` insert u (\<Union>\<S>)) = max (highest_out u) (Max (highest_out`\<Union>\<S>))"
    using fi3 fi4 by (simp)
  consider (mid) "lowest_out u \<le> p \<and> p \<le> highest_out u" | (hi) "highest_out u < p" | (lo) "p < lowest_out u"
    by linarith
  then show "\<exists>e\<in>insert u (\<Union>\<S>). lowest_out e \<le> p \<and> p \<le> highest_out e"
  proof cases
    case mid thus ?thesis by blast
  next
    case hi
    have hiMax: "p \<le> Max (highest_out`\<Union>\<S>)" using ple hi unfolding maxins by simp
    have "Max (highest_out`\<Union>\<S>) \<in> highest_out`\<Union>\<S>" using fi3 fi4 by (simp)
    then obtain e1 where e1: "e1 \<in> \<Union>\<S>" and e1m: "highest_out e1 = Max (highest_out`\<Union>\<S>)" by (metis imageE)
    from e1 obtain S1 where S1: "S1 \<in> \<S>" and e1S1: "e1 \<in> S1" by auto
    have finS1: "finite S1" and neS1: "S1 \<noteq> {}" and convS1: "output_convex S1"
     and S1wf: "\<And>e. e \<in> S1 \<Longrightarrow> wf_Sat Temporal.Past proj I obs ooov\<alpha> B v e" using Sprop[OF S1] by auto
    have S1lh: "\<And>e. e \<in> S1 \<Longrightarrow> lowest_out e \<le> highest_out e" using S1wf by (auto simp: wf_Sat_Past_unfold)
    have outD: "lowest_out u \<le> Max (highest_out`S1) + 1 \<and> Min (lowest_out`S1) \<le> highest_out u + 1"
      using is_connected_set_merge_outD[OF neS1 finS1 S1lh uho uconn[OF S1]] .
    have pMin: "Min (lowest_out`S1) \<le> p" using outD hi by linarith
    have pMax: "p \<le> Max (highest_out`S1)"
    proof -
      have "p \<le> highest_out e1" using hiMax e1m by simp
      also have "\<dots> \<le> Max (highest_out`S1)" using e1S1 finS1 by (simp)
      finally show ?thesis .
    qed
    from convS1[unfolded output_convex_def, rule_format, OF pMin pMax]
    obtain e where "e \<in> S1" "lowest_out e \<le> p" "p \<le> highest_out e" by blast
    thus ?thesis using S1 by auto
  next
    case lo
    have loMin: "Min (lowest_out`\<Union>\<S>) \<le> p" using pge lo unfolding minins by simp
    have "Min (lowest_out`\<Union>\<S>) \<in> lowest_out`\<Union>\<S>" using fi1 fi2 by (simp)
    then obtain e2 where e2: "e2 \<in> \<Union>\<S>" and e2m: "lowest_out e2 = Min (lowest_out`\<Union>\<S>)" by (metis imageE)
    from e2 obtain S2 where S2: "S2 \<in> \<S>" and e2S2: "e2 \<in> S2" by auto
    have finS2: "finite S2" and neS2: "S2 \<noteq> {}" and convS2: "output_convex S2"
     and S2wf: "\<And>e. e \<in> S2 \<Longrightarrow> wf_Sat Temporal.Past proj I obs ooov\<alpha> B v e" using Sprop[OF S2] by auto
    have S2lh: "\<And>e. e \<in> S2 \<Longrightarrow> lowest_out e \<le> highest_out e" using S2wf by (auto simp: wf_Sat_Past_unfold)
    have outD: "lowest_out u \<le> Max (highest_out`S2) + 1 \<and> Min (lowest_out`S2) \<le> highest_out u + 1"
      using is_connected_set_merge_outD[OF neS2 finS2 S2lh uho uconn[OF S2]] .
    have pMax: "p \<le> Max (highest_out`S2)" using outD lo by linarith
    have pMin: "Min (lowest_out`S2) \<le> p"
    proof -
      have "Min (lowest_out`S2) \<le> lowest_out e2" using e2S2 finS2 by (simp)
      also have "\<dots> = Min (lowest_out`\<Union>\<S>)" using e2m by simp
      also have "\<dots> \<le> p" using loMin .
      finally show ?thesis .
    qed
    from convS2[unfolded output_convex_def, rule_format, OF pMin pMax]
    obtain e where "e \<in> S2" "lowest_out e \<le> p" "p \<le> highest_out e" by blast
    thus ?thesis using S2 by auto
  qed
qed

text \<open>Endpoint connectivity (completes the story): a TP-sorted, output-convex cluster of wf+eok Sats
  is output-index-connected — the connectivity hypothesis of the cluster-wf lemma.  By
  @{thm eok_lowest_out_mono}, @{const lowest_out} is non-decreasing along the TP-sorted list; so for
  @{term \<open>cl!i\<close>}, the point @{term \<open>lowest_out (cl!i) - 1\<close>} (or a tie at the minimum) is covered (convexity)
  by an EARLIER element whose output touch-overlaps @{term \<open>cl!i\<close>} (@{thm is_connected_eq_output_overlap}).\<close>
lemma convex_sorted_imp_index_connected:
  assumes wfobs: "wf_obs_seq obs"
      and sorted: "sorted_wrt (\<lambda>a b. highest_tp a < lowest_tp b) cl"
      and wfeok: "\<forall>x\<in>set cl. wf_Sat Temporal.Past proj I obs ooov\<alpha> B v x \<and> sat_endpoints_ok I obs x"
      and conv: "output_convex (set cl)"
  shows "\<forall>i. 0 < i \<longrightarrow> i < length cl \<longrightarrow> (\<exists>j. j < i \<and> (is_connected Temporal.Past (cl!i) (cl!j) \<or> is_connected Temporal.Past (cl!j) (cl!i)))"
proof (intro allI impI)
  fix i assume i0: "0 < i" and ilen: "i < length cl"
  have lo_mono: "\<And>j k. j \<le> k \<Longrightarrow> k < length cl \<Longrightarrow> lowest_out (cl!j) \<le> lowest_out (cl!k)"
  proof -
    fix j k assume jk: "j \<le> k" and k: "k < length cl"
    have jl: "j < length cl" using jk k by linarith
    show "lowest_out (cl!j) \<le> lowest_out (cl!k)"
    proof (cases "j = k")
      case True thus ?thesis by simp
    next
      case False hence jk': "j < k" using jk by simp
      have "highest_tp (cl!j) < lowest_tp (cl!k)" using sorted_wrt_nth_less[OF sorted jk' k] by simp
      moreover have "lowest_tp (cl!j) \<le> highest_tp (cl!j)" using wfeok jl by (auto simp: wf_Sat_Past_unfold)
      ultimately have ltle: "lowest_tp (cl!j) \<le> lowest_tp (cl!k)" by linarith
      have ej: "sat_endpoints_ok I obs (cl!j)" using wfeok jl by simp
      have ek: "sat_endpoints_ok I obs (cl!k)" using wfeok k by simp
      show ?thesis by (rule eok_lowest_out_mono[OF wfobs ej ek ltle])
    qed
  qed
  have iin: "cl!i \<in> set cl" using ilen by simp
  have i0len: "0 < length cl" using ilen i0 by linarith
  have wii: "wf_Sat Temporal.Past proj I obs ooov\<alpha> B v (cl!i)" using wfeok iin by simp
  have loi_hoi: "lowest_out (cl!i) \<le> highest_out (cl!i)" using wii by (auto simp: wf_Sat_Past_unfold)
  have minle: "Min (lowest_out`set cl) \<le> lowest_out (cl!i)" using iin by (simp)
  show "\<exists>j. j < i \<and> (is_connected Temporal.Past (cl!i) (cl!j) \<or> is_connected Temporal.Past (cl!j) (cl!i))"
  proof (cases "Min (lowest_out`set cl) = lowest_out (cl!i)")
    case True
    have "lowest_out (cl!0) \<le> lowest_out (cl!i)" using lo_mono[of 0 i] i0 ilen by simp
    moreover have "Min (lowest_out`set cl) \<le> lowest_out (cl!0)" using i0len by (simp)
    ultimately have lo0: "lowest_out (cl!0) = lowest_out (cl!i)" using True by simp
    have w0: "wf_Sat Temporal.Past proj I obs ooov\<alpha> B v (cl!0)" using wfeok i0len by simp
    have w0lh: "lowest_out (cl!0) \<le> highest_out (cl!0)" using w0 by (auto simp: wf_Sat_Past_unfold)
    have "is_connected Temporal.Past (cl!i) (cl!0) \<or> is_connected Temporal.Past (cl!0) (cl!i)"
      using is_connected_eq_output_overlap[OF wii w0] lo0 loi_hoi w0lh by simp
    thus ?thesis using i0 by blast
  next
    case False
    hence loi_gt: "Min (lowest_out`set cl) < lowest_out (cl!i)" using minle by simp
    have pge: "Min (lowest_out`set cl) \<le> lowest_out (cl!i) - 1" using loi_gt by simp
    have ple: "lowest_out (cl!i) - 1 \<le> Max (highest_out`set cl)"
    proof -
      have "lowest_out (cl!i) - 1 \<le> highest_out (cl!i)" using loi_hoi by simp
      also have "\<dots> \<le> Max (highest_out`set cl)" using iin by (simp)
      finally show ?thesis .
    qed
    from conv[unfolded output_convex_def, rule_format, OF pge ple]
    obtain e where e: "e \<in> set cl" and elo: "lowest_out e \<le> lowest_out (cl!i) - 1"
                and eho: "lowest_out (cl!i) - 1 \<le> highest_out e" by blast
    have eloi: "lowest_out e < lowest_out (cl!i)" using elo loi_gt by simp
    from e obtain j where j: "j < length cl" and clj: "cl!j = e" by (metis in_set_conv_nth)
    have jlti: "j < i"
    proof (rule ccontr)
      assume "\<not> j < i" hence "i \<le> j" by simp
      hence "lowest_out (cl!i) \<le> lowest_out (cl!j)" using lo_mono[of i j] j by simp
      thus False using eloi clj by simp
    qed
    have we: "wf_Sat Temporal.Past proj I obs ooov\<alpha> B v e" using wfeok e by simp
    have ge1: "1 \<le> lowest_out (cl!i)" using loi_gt by simp
    have c_lo: "lowest_out e \<le> highest_out (cl!i)" using elo loi_hoi ge1 by linarith
    have c_hi: "lowest_out (cl!i) \<le> highest_out e + 1" using eho ge1 by linarith
    have "is_connected Temporal.Past e (cl!i)"
      using is_connected_eq_output_overlap[OF we wii] c_lo c_hi by simp
    hence "is_connected Temporal.Past (cl!j) (cl!i)" using clj by simp
    thus ?thesis using jlti by blast
  qed
qed

text \<open>Cluster-level separation \<Longrightarrow> structural sortedness/\<not>overlap of the merged result @{term \<open>map set_merge Css\<close>},
  WITHOUT needing the merges to be @{const wf_Sat} (unavailable mid-fold).  The fold tracks these
  cluster-level separations directly (each merge keeps the new cluster between its non-connected neighbours).\<close>
lemma cluster_sep_imp_sorted:
  assumes "\<forall>i j. i < j \<longrightarrow> j < length Css \<longrightarrow> Max (highest_tp`(Css!i)) < Min (lowest_tp`(Css!j))"
  shows "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (map set_merge Css)"
proof -
  have "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (map set_merge Css)
        = sorted_wrt (\<lambda>S T. Max (highest_tp`S) < Min (lowest_tp`T)) Css"
    by (simp add: sorted_wrt_map set_merge_sel)
  also have "\<dots> = (\<forall>i j. i < j \<longrightarrow> j < length Css \<longrightarrow> Max (highest_tp`(Css!i)) < Min (lowest_tp`(Css!j)))"
    by (simp add: sorted_wrt_iff_nth_less)
  finally show ?thesis using assms by simp
qed

lemma not_overlap_nth:
  "(\<not> overlap xs Temporal.Past) = (\<forall>i. Suc i < length xs \<longrightarrow> \<not> is_connected Temporal.Past (xs!i) (xs!(Suc i)))"
proof (induct xs)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  note IH = Cons.hyps
  show ?case
  proof (cases xs)
    case Nil thus ?thesis by simp
  next
    case (Cons y zs)
    hence xseq: "xs = y # zs" by simp
    have "(\<not> overlap (x # xs) Temporal.Past) = (\<not> is_connected Temporal.Past x y \<and> \<not> overlap xs Temporal.Past)"
      by (simp add: xseq)
    also have "\<dots> = (\<not> is_connected Temporal.Past x y \<and> (\<forall>i. Suc i < length xs \<longrightarrow> \<not> is_connected Temporal.Past (xs!i) (xs!(Suc i))))"
      using IH by simp
    also have "\<dots> = (\<forall>i. Suc i < length (x # xs) \<longrightarrow> \<not> is_connected Temporal.Past ((x # xs)!i) ((x # xs)!(Suc i)))"
      by (auto simp: xseq nth_Cons' less_Suc_eq_0_disj)
    finally show ?thesis .
  qed
qed

lemma cluster_sep_imp_noverlap:
  assumes Sprop: "\<And>S. S \<in> set Css \<Longrightarrow> finite S \<and> S \<noteq> {} \<and> (\<forall>x\<in>S. lowest_out x \<le> highest_out x)"
      and outsep: "\<forall>i. Suc i < length Css \<longrightarrow> Suc (Max (highest_out`(Css!i))) < Min (lowest_out`(Css!(Suc i)))"
  shows "\<not> overlap (map set_merge Css) Temporal.Past"
proof (unfold not_overlap_nth, intro allI impI)
  fix i assume i: "Suc i < length (map set_merge Css)"
  hence i': "Suc i < length Css" by simp
  have iS: "Css!i \<in> set Css" and i1S: "Css!(Suc i) \<in> set Css" using i' by auto
  have neI: "lowest_out`(Css!i) \<noteq> {}" "finite (lowest_out`(Css!i))"
        and neI1: "lowest_out`(Css!(Suc i)) \<noteq> {}" "finite (lowest_out`(Css!(Suc i)))"
        and hoI: "highest_out`(Css!i) \<noteq> {}" "finite (highest_out`(Css!i))"
    using Sprop[OF iS] Sprop[OF i1S] by auto
  have ilt: "i < length Css" using i' by simp
  have minle_k: "\<And>k. k < length Css \<Longrightarrow> Min (lowest_out`(Css!k)) \<le> Max (highest_out`(Css!k))"
  proof -
    fix k assume k: "k < length Css"
    hence kS: "Css!k \<in> set Css" by simp
    obtain e where e: "e \<in> Css!k" using Sprop[OF kS] by blast
    have "Min (lowest_out`(Css!k)) \<le> lowest_out e" using e Sprop[OF kS] by (simp)
    also have "\<dots> \<le> highest_out e" using e Sprop[OF kS] by simp
    also have "\<dots> \<le> Max (highest_out`(Css!k))" using e Sprop[OF kS] by (simp)
    finally show "Min (lowest_out`(Css!k)) \<le> Max (highest_out`(Css!k))" .
  qed
  from outsep i' have gap: "Suc (Max (highest_out`(Css!i))) < Min (lowest_out`(Css!(Suc i)))" by simp
  have nout: "\<not> wf_overlapping (Min (lowest_out`(Css!i))) (Max (highest_out`(Css!i))+1)
                               (Min (lowest_out`(Css!(Suc i)))) (Max (highest_out`(Css!(Suc i))))"
    using minle_k[OF ilt] minle_k[OF i'] gap by (simp add: wf_overlapping_def min_def max_def)
  show "\<not> is_connected Temporal.Past (map set_merge Css ! i) (map set_merge Css ! (Suc i))"
    using nout ilt i' by (simp add: is_connected_def past_overlap_pair_def set_merge_sel)
qed

text \<open>Positional correspondence helpers: @{const merge_sat_into_active}'s takeWhile/dropWhile over
  @{term \<open>zip conn (map set_merge Css)\<close>} (with @{term \<open>conn = map (g \<circ> set_merge) Css\<close>}) factors through
  @{term Css} — so the pre/mid/post blocks of the result are @{term set_merge}-images of @{term Css}
  sublists.  These let the per-step fold name the merged sub-clusters.\<close>
text \<open>The cluster-fold invariant: @{term Css} is a list of clusters whose @{const set_merge}s form the
  current active list.  Each cluster is finite, nonempty, output-convex, and all-wf+eok; clusters are
  TP-ordered+separated (\<Longrightarrow> sorted result) and output-separated (\<Longrightarrow> \<not>overlap result).  C1/C5/C6 of the
  MERGES are recovered only at the endpoint; mid-fold they may under-claim.\<close>
definition cl_inv where
  "cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css \<longleftrightarrow>
     (\<forall>S\<in>set Css. finite S \<and> S \<noteq> {} \<and> output_convex S
        \<and> (\<forall>x\<in>S. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok I obs x)) \<and>
     (\<forall>i j. i < j \<longrightarrow> j < length Css \<longrightarrow> Max (highest_tp`(Css!i)) < Min (lowest_tp`(Css!j))) \<and>
     (\<forall>i. Suc i < length Css \<longrightarrow> Suc (Max (highest_out`(Css!i))) < Min (lowest_out`(Css!(Suc i))))"

lemma cl_inv_imp_sorted: "cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css \<Longrightarrow> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (map set_merge Css)"
  by (rule cluster_sep_imp_sorted) (auto simp: cl_inv_def)

lemma cl_inv_imp_noverlap: "cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css \<Longrightarrow> \<not> overlap (map set_merge Css) Temporal.Past"
  by (rule cluster_sep_imp_noverlap) (auto simp: cl_inv_def wf_Sat_Past_unfold)

text \<open>Base case of the cluster-fold: an @{const overlap}-free, TP-sorted, all-wf+eok active list @{term A}
  is the partition into singleton clusters @{term \<open>map (\<lambda>a. {a}) A\<close>}.  TP-separation from @{thm sorted_wrt_nth_less};
  output-separation from @{thm active_output_gap}.\<close>
lemma cl_inv_singletons:
  assumes wfobs: "wf_obs_seq obs"
      and c1: "\<forall>a\<in>set A. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v a"
      and c2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) A"
      and c4: "\<not> overlap A Temporal.Past"
      and c6: "\<forall>a\<in>set A. sat_endpoints_ok I obs a"
  shows "cl_inv proj I obs ooov\<alpha> ooov\<beta> v (map (\<lambda>a. {a}) A)"
proof (unfold cl_inv_def, intro conjI)
  show "\<forall>S\<in>set (map (\<lambda>a. {a}) A). finite S \<and> S \<noteq> {} \<and> output_convex S
          \<and> (\<forall>x\<in>S. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok I obs x)"
    using c1 c6 by (auto simp: output_convex_singleton)
next
  show "\<forall>i j. i < j \<longrightarrow> j < length (map (\<lambda>a. {a}) A)
              \<longrightarrow> Max (highest_tp`((map (\<lambda>a. {a}) A)!i)) < Min (lowest_tp`((map (\<lambda>a. {a}) A)!j))"
  proof (intro allI impI)
    fix i j assume ij: "i < j" and jl': "j < length (map (\<lambda>a. {a}) A)"
    have jl: "j < length A" using jl' by simp
    have il: "i < length A" using ij jl by linarith
    have "highest_tp (A!i) < lowest_tp (A!j)" using sorted_wrt_nth_less[OF c2 ij jl] by simp
    thus "Max (highest_tp`((map (\<lambda>a. {a}) A)!i)) < Min (lowest_tp`((map (\<lambda>a. {a}) A)!j))"
      using il jl by (simp)
  qed
next
  show "\<forall>i. Suc i < length (map (\<lambda>a. {a}) A)
            \<longrightarrow> Suc (Max (highest_out`((map (\<lambda>a. {a}) A)!i))) < Min (lowest_out`((map (\<lambda>a. {a}) A)!(Suc i)))"
  proof (intro allI impI)
    fix i assume si': "Suc i < length (map (\<lambda>a. {a}) A)"
    have si: "Suc i < length A" using si' by simp
    have il: "i < length A" using si by linarith
    have gap: "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) A"
      by (rule active_output_gap[OF c1 c2 c4 wfobs])
    have "Suc (highest_out (A!i)) < lowest_out (A!(Suc i))" using sorted_wrt_nth_less[OF gap lessI si] by simp
    thus "Suc (Max (highest_out`((map (\<lambda>a. {a}) A)!i))) < Min (lowest_out`((map (\<lambda>a. {a}) A)!(Suc i)))"
      using il si by (simp)
  qed
qed

text \<open>Merge-branch core: the new cluster @{term \<open>insert u (\<Union> (set mid))\<close>} formed by merging the
  connected sub-clusters @{term mid} with @{term u} is again finite, nonempty, output-convex, and
  all-wf+eok — the per-cluster part of @{const cl_inv} maintenance.  Convexity is @{thm output_convex_insert_connected}.\<close>
lemma merge_new_cluster_props:
  assumes midne: "mid \<noteq> []"
      and midprop: "\<forall>S\<in>set mid. finite S \<and> S \<noteq> {} \<and> output_convex S
                       \<and> (\<forall>x\<in>S. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok I obs x)"
      and wfu: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v u"
      and eoku: "sat_endpoints_ok I obs u"
      and uconn: "\<forall>S\<in>set mid. is_connected Temporal.Past u (set_merge S) \<or> is_connected Temporal.Past (set_merge S) u"
  shows "finite (insert u (\<Union> (set mid))) \<and> insert u (\<Union> (set mid)) \<noteq> {} \<and> output_convex (insert u (\<Union> (set mid)))
         \<and> (\<forall>x\<in>insert u (\<Union> (set mid)). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok I obs x)"
proof -
  have fin: "finite (insert u (\<Union> (set mid)))" using midprop by auto
  have ne: "insert u (\<Union> (set mid)) \<noteq> {}" by auto
  have conv: "output_convex (insert u (\<Union> (set mid)))"
  proof (rule output_convex_insert_connected)
    show "finite (set mid)" by simp
    show "set mid \<noteq> {}" using midne by simp
    show "\<And>S. S \<in> set mid \<Longrightarrow> finite S \<and> S \<noteq> {} \<and> output_convex S \<and> (\<forall>e\<in>S. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v e)"
      using midprop by blast
    show "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v u" by (rule wfu)
    show "\<And>S. S \<in> set mid \<Longrightarrow> is_connected Temporal.Past u (set_merge S) \<or> is_connected Temporal.Past (set_merge S) u"
      using uconn by blast
  qed
  have wfeok: "\<forall>x\<in>insert u (\<Union> (set mid)). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok I obs x"
    using wfu eoku midprop by auto
  show ?thesis using fin ne conv wfeok by blast
qed

text \<open>Adjacent gap-separation + each element's f\<le>g \<Longrightarrow> all-pairs gap-separation (the @{const cl_inv}
  output-gap is stored adjacent; the per-step's conn-contiguity argument needs it for all pairs).\<close>
lemma cl_inv_imp_out_gap:
  assumes inv: "cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css"
  shows "i < j \<Longrightarrow> j < length (map set_merge Css)
         \<Longrightarrow> Suc (highest_out (map set_merge Css ! i)) < lowest_out (map set_merge Css ! j)"
proof -
  assume ij: "i < j" and jl: "j < length (map set_merge Css)"
  have adj: "\<forall>i. Suc i < length (map set_merge Css)
                 \<longrightarrow> Suc (highest_out (map set_merge Css ! i)) < lowest_out (map set_merge Css ! (Suc i))"
    using inv by (auto simp: cl_inv_def set_merge_sel)
  have le: "\<forall>k. k < length (map set_merge Css) \<longrightarrow> lowest_out (map set_merge Css ! k) \<le> highest_out (map set_merge Css ! k)"
  proof (intro allI impI)
    fix k assume k: "k < length (map set_merge Css)"
    hence kS: "Css!k \<in> set Css" by simp
    have fin: "finite (Css!k)" and ne: "Css!k \<noteq> {}"
     and lh: "\<forall>x\<in>Css!k. lowest_out x \<le> highest_out x"
      using inv kS by (auto simp: cl_inv_def wf_Sat_Past_unfold)
    obtain e where e: "e \<in> Css!k" using ne by blast
    have "lowest_out (map set_merge Css ! k) = Min (lowest_out`(Css!k))" using k by (simp add: set_merge_sel)
    also have "\<dots> \<le> lowest_out e" using e fin by (simp)
    also have "\<dots> \<le> highest_out e" using lh e by simp
    also have "\<dots> \<le> Max (highest_out`(Css!k))" using e fin by (simp)
    also have "\<dots> = highest_out (map set_merge Css ! k)" using k by (simp add:set_merge_sel)
    finally show "lowest_out (map set_merge Css ! k) \<le> highest_out (map set_merge Css ! k)" .
  qed
  show ?thesis by (rule sorted_wrt_gap_from_adj[OF adj le ij jl])
qed

text \<open>@{const set_merge} of a cluster of field-ordered Sats is itself field-ordered (lt\<le>lo\<le>ho\<le>seq) —
  the @{thm wf_Sat_Past_unfold} facts that @{thm is_connected_eq_output_overlap} needs, available for
  the MERGES mid-fold (where full @{const wf_Sat} is not).\<close>
lemma set_merge_field_bounds:
  assumes fin: "finite S" and ne: "S \<noteq> {}"
      and ford: "\<forall>x\<in>S. lowest_tp x \<le> lowest_out x \<and> lowest_out x \<le> highest_out x \<and> highest_out x \<le> seq x"
  shows "lowest_tp (set_merge S) \<le> lowest_out (set_merge S)
       \<and> lowest_out (set_merge S) \<le> highest_out (set_merge S)
       \<and> highest_out (set_merge S) \<le> seq (set_merge S)"
proof -
  have lt_lo: "Min (lowest_tp`S) \<le> Min (lowest_out`S)"
  proof (rule Min.boundedI)
    show "finite (lowest_out`S)" using fin by simp
    show "lowest_out`S \<noteq> {}" using ne by simp
    fix y assume "y \<in> lowest_out`S"
    then obtain x where x: "x\<in>S" and y: "y = lowest_out x" by auto
    have "Min (lowest_tp`S) \<le> lowest_tp x" using x fin by (simp)
    also have "\<dots> \<le> lowest_out x" using x ford by auto
    finally show "Min (lowest_tp`S) \<le> y" using y by simp
  qed
  have lo_ho: "Min (lowest_out`S) \<le> Max (highest_out`S)"
  proof -
    obtain x where x: "x\<in>S" using ne by blast
    have "Min (lowest_out`S) \<le> lowest_out x" using x fin by (simp)
    also have "\<dots> \<le> highest_out x" using x ford by auto
    also have "\<dots> \<le> Max (highest_out`S)" using x fin by (simp)
    finally show ?thesis .
  qed
  have ho_seq: "Max (highest_out`S) \<le> Max (seq`S)"
  proof (rule Max.boundedI)
    show "finite (highest_out`S)" using fin by simp
    show "highest_out`S \<noteq> {}" using ne by simp
    fix y assume "y \<in> highest_out`S"
    then obtain x where x: "x\<in>S" and y: "y = highest_out x" by auto
    have "highest_out x \<le> seq x" using x ford by auto
    also have "\<dots> \<le> Max (seq`S)" using x fin by (simp)
    finally show "y \<le> Max (seq`S)" using y by simp
  qed
  show ?thesis using lt_lo lo_ho ho_seq by (simp add: set_merge_sel)
qed

text \<open>Field-level (@{const wf_Sat_pre}) version of @{thm is_connected_eq_output_overlap}: connectivity
  = output-interval overlap, needing only the field-ordering bounds (not full @{const wf_Sat}).  Holds
  for the cluster MERGES mid-fold via @{thm set_merge_field_bounds}.\<close>
lemma is_connected_eq_output_overlap_pre:
  assumes "lowest_tp a \<le> lowest_out a" "highest_out a \<le> seq a" "lowest_tp a \<le> seq a" "lowest_out a \<le> highest_out a"
      and "lowest_tp b \<le> lowest_out b" "highest_out b \<le> seq b" "lowest_tp b \<le> seq b" "lowest_out b \<le> highest_out b"
  shows "is_connected Temporal.Past a b = (lowest_out a \<le> highest_out b \<and> lowest_out b \<le> highest_out a + 1)"
  using assms by (auto simp: is_connected_def past_overlap_pair_def wf_overlapping_def min_def max_def)

lemma is_connected_set_merge_eq_out:
  assumes finA: "finite A" and neA: "A \<noteq> {}"
      and fordA: "\<forall>x\<in>A. lowest_tp x \<le> lowest_out x \<and> lowest_out x \<le> highest_out x \<and> highest_out x \<le> seq x"
      and finB: "finite B" and neB: "B \<noteq> {}"
      and fordB: "\<forall>x\<in>B. lowest_tp x \<le> lowest_out x \<and> lowest_out x \<le> highest_out x \<and> highest_out x \<le> seq x"
  shows "is_connected Temporal.Past (set_merge A) (set_merge B)
         = (lowest_out (set_merge A) \<le> highest_out (set_merge B) \<and> lowest_out (set_merge B) \<le> highest_out (set_merge A) + 1)"
proof -
  have a: "lowest_tp (set_merge A) \<le> lowest_out (set_merge A)" "lowest_out (set_merge A) \<le> highest_out (set_merge A)"
        "highest_out (set_merge A) \<le> seq (set_merge A)" using set_merge_field_bounds[OF finA neA] fordA by auto
  have b: "lowest_tp (set_merge B) \<le> lowest_out (set_merge B)" "lowest_out (set_merge B) \<le> highest_out (set_merge B)"
        "highest_out (set_merge B) \<le> seq (set_merge B)" using set_merge_field_bounds[OF finB neB] fordB by auto
  show ?thesis
    by (rule is_connected_eq_output_overlap_pre) (use a b in linarith)+
qed

text \<open>@{term u} connects to @{term x} (either direction) iff their output intervals touch-overlap —
  the symmetric form, from field bounds only.\<close>
lemma conn_iff_OV:
  assumes uf: "lowest_tp u \<le> lowest_out u \<and> lowest_out u \<le> highest_out u \<and> highest_out u \<le> seq u"
      and xf: "lowest_tp x \<le> lowest_out x \<and> lowest_out x \<le> highest_out x \<and> highest_out x \<le> seq x"
  shows "(is_connected Temporal.Past u x \<or> is_connected Temporal.Past x u)
         = (lowest_out u \<le> highest_out x + 1 \<and> lowest_out x \<le> highest_out u + 1)"
proof -
  from uf have u1: "lowest_tp u \<le> lowest_out u" and u2: "highest_out u \<le> seq u" and u4: "lowest_out u \<le> highest_out u" by auto
  have u3: "lowest_tp u \<le> seq u" using uf by linarith
  from xf have x1: "lowest_tp x \<le> lowest_out x" and x2: "highest_out x \<le> seq x" and x4: "lowest_out x \<le> highest_out x" by auto
  have x3: "lowest_tp x \<le> seq x" using xf by linarith
  have 1: "is_connected Temporal.Past u x = (lowest_out u \<le> highest_out x \<and> lowest_out x \<le> highest_out u + 1)"
    by (rule is_connected_eq_output_overlap_pre[OF u1 u2 u3 u4 x1 x2 x3 x4])
  have 2: "is_connected Temporal.Past x u = (lowest_out x \<le> highest_out u \<and> lowest_out u \<le> highest_out x + 1)"
    by (rule is_connected_eq_output_overlap_pre[OF x1 x2 x3 x4 u1 u2 u3 u4])
  show ?thesis using 1 2 u4 x4 by (auto; linarith)
qed

text \<open>Connectivity-convexity: when @{term Rs} is output-gap-ordered, the elements connecting to @{term u}
  form a contiguous block (if @{term u} connects to indices a and c, it connects to every b between).
  This is the per-step's conn-contiguity (\<Longrightarrow> @{const merge_sat_into_active}'s post-block is all non-connected).\<close>
lemma conn_convex:
  assumes outord: "\<forall>i j. i < j \<longrightarrow> j < length Rs \<longrightarrow> Suc (highest_out (Rs!i)) < lowest_out (Rs!j)"
      and ford: "\<forall>x\<in>set Rs. lowest_tp x \<le> lowest_out x \<and> lowest_out x \<le> highest_out x \<and> highest_out x \<le> seq x"
      and uf: "lowest_tp u \<le> lowest_out u \<and> lowest_out u \<le> highest_out u \<and> highest_out u \<le> seq u"
      and ab: "a \<le> b" and bc: "b \<le> c" and cl: "c < length Rs"
      and conna: "is_connected Temporal.Past u (Rs!a) \<or> is_connected Temporal.Past (Rs!a) u"
      and connc: "is_connected Temporal.Past u (Rs!c) \<or> is_connected Temporal.Past (Rs!c) u"
  shows "is_connected Temporal.Past u (Rs!b) \<or> is_connected Temporal.Past (Rs!b) u"
proof -
  have bl: "b < length Rs" using bc cl by linarith
  have al: "a < length Rs" using ab bl by linarith
  have fa: "lowest_tp (Rs!a) \<le> lowest_out (Rs!a) \<and> lowest_out (Rs!a) \<le> highest_out (Rs!a) \<and> highest_out (Rs!a) \<le> seq (Rs!a)"
    using ford al by simp
  have fb: "lowest_tp (Rs!b) \<le> lowest_out (Rs!b) \<and> lowest_out (Rs!b) \<le> highest_out (Rs!b) \<and> highest_out (Rs!b) \<le> seq (Rs!b)"
    using ford bl by simp
  have fc: "lowest_tp (Rs!c) \<le> lowest_out (Rs!c) \<and> lowest_out (Rs!c) \<le> highest_out (Rs!c) \<and> highest_out (Rs!c) \<le> seq (Rs!c)"
    using ford cl by simp
  have OVa: "lowest_out u \<le> highest_out (Rs!a) + 1 \<and> lowest_out (Rs!a) \<le> highest_out u + 1"
    using conna conn_iff_OV[OF uf fa] by simp
  have OVc: "lowest_out u \<le> highest_out (Rs!c) + 1 \<and> lowest_out (Rs!c) \<le> highest_out u + 1"
    using connc conn_iff_OV[OF uf fc] by simp
  have hoab: "highest_out (Rs!a) \<le> highest_out (Rs!b)"
  proof (cases "a = b")
    case True thus ?thesis by simp
  next
    case False hence "a < b" using ab by simp
    hence "Suc (highest_out (Rs!a)) < lowest_out (Rs!b)" using outord bl by blast
    thus ?thesis using fb by linarith
  qed
  have lobc: "lowest_out (Rs!b) \<le> lowest_out (Rs!c)"
  proof (cases "b = c")
    case True thus ?thesis by simp
  next
    case False hence "b < c" using bc by simp
    hence "Suc (highest_out (Rs!b)) < lowest_out (Rs!c)" using outord cl by blast
    thus ?thesis using fb by linarith
  qed
  have "lowest_out u \<le> highest_out (Rs!b) + 1 \<and> lowest_out (Rs!b) \<le> highest_out u + 1"
    using OVa OVc hoab lobc by linarith
  thus ?thesis using conn_iff_OV[OF uf fb] by simp
qed

text \<open>Per-step separation cores (element-level, NO set_merge_eok needed): a cluster whose output is
  entirely below @{term u} is entirely TP-before @{term u} — because for eok Sats, output-below +
  tp-after is contradictory (@{thm eok_lowest_out_mono}: tp-after \<Longrightarrow> output \<ge>, but output-below says <).
  Plus @{term tpdisj} rules out tp-overlap.  Dual for output-above.  These discharge the
  (pre_last, N) / (N, post_first) TP-separations of the per-step's Css'.\<close>
lemma cluster_outbelow_imp_tpbefore:
  assumes wfobs: "wf_obs_seq obs"
      and Swf: "\<forall>e\<in>S. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v e \<and> sat_endpoints_ok I obs e"
      and uwf: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v u"
      and ueok: "sat_endpoints_ok I obs u"
      and below: "Max (highest_out ` S) < lowest_out u"
      and fin: "finite S" and ne: "S \<noteq> {}"
      and tpdisj: "\<forall>e\<in>S. highest_tp e < lowest_tp u \<or> highest_tp u < lowest_tp e"
  shows "Max (highest_tp ` S) < lowest_tp u"
proof -
  have utp: "lowest_tp u \<le> highest_tp u" using uwf by (auto simp: wf_Sat_Past_unfold)
  have all: "\<forall>e\<in>S. highest_tp e < lowest_tp u"
  proof
    fix e assume e: "e \<in> S"
    have wfe: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v e" and eok: "sat_endpoints_ok I obs e" using Swf e by auto
    have elh: "lowest_out e \<le> highest_out e" using wfe by (auto simp: wf_Sat_Past_unfold)
    have hoe: "highest_out e < lowest_out u" using below e fin by (meson Max_ge finite_imageI imageI le_less_trans)
    have ltlt: "lowest_tp e < lowest_tp u"
    proof (rule ccontr)
      assume "\<not> lowest_tp e < lowest_tp u" hence "lowest_tp u \<le> lowest_tp e" by simp
      from eok_lowest_out_mono[OF wfobs ueok eok this] have "lowest_out u \<le> lowest_out e" .
      thus False using elh hoe by linarith
    qed
    show "highest_tp e < lowest_tp u" using tpdisj e ltlt utp by force
  qed
  obtain e0 where "e0 \<in> S" and "Max (highest_tp ` S) = highest_tp e0" using fin ne by (metis (mono_tags) Max_in finite_imageI imageE image_is_empty)
  thus ?thesis using all by auto
qed

lemma cluster_outabove_imp_tpafter:
  assumes wfobs: "wf_obs_seq obs"
      and Swf: "\<forall>e\<in>S. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v e \<and> sat_endpoints_ok I obs e"
      and uwf: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v u"
      and ueok: "sat_endpoints_ok I obs u"
      and above: "highest_out u < Min (lowest_out ` S)"
      and fin: "finite S" and ne: "S \<noteq> {}"
      and tpdisj: "\<forall>e\<in>S. highest_tp e < lowest_tp u \<or> highest_tp u < lowest_tp e"
  shows "highest_tp u < Min (lowest_tp ` S)"
proof -
  have uoo: "lowest_out u \<le> highest_out u" using uwf by (auto simp: wf_Sat_Past_unfold)
  have all: "\<forall>e\<in>S. highest_tp u < lowest_tp e"
  proof
    fix e assume e: "e \<in> S"
    have wfe: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v e" and eok: "sat_endpoints_ok I obs e" using Swf e by auto
    have eht: "lowest_tp e \<le> highest_tp e" using wfe by (auto simp: wf_Sat_Past_unfold)
    have loe: "highest_out u < lowest_out e" using above e fin by (meson Min_le finite_imageI imageI less_le_trans)
    have ltlt: "lowest_tp u < lowest_tp e"
    proof (rule ccontr)
      assume "\<not> lowest_tp u < lowest_tp e" hence "lowest_tp e \<le> lowest_tp u" by simp
      from eok_lowest_out_mono[OF wfobs eok ueok this] have "lowest_out e \<le> lowest_out u" .
      thus False using loe uoo by linarith
    qed
    show "highest_tp u < lowest_tp e" using tpdisj e ltlt eht by force
  qed
  have "Min (lowest_tp ` S) \<in> lowest_tp ` S" using fin ne by (simp)
  then obtain e0 where "e0 \<in> S" and "Min (lowest_tp ` S) = lowest_tp e0" by auto
  thus ?thesis using all by auto
qed

text \<open>Cluster-level @{const sorted_wrt} projections of @{const cl_inv} (so the per-step can use
  @{thm sorted_wrt_append} on @{term \<open>Css_pre @ [N] @ Css_post\<close>}).\<close>
lemma cl_inv_imp_clsorted_tp:
  "cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css \<Longrightarrow> sorted_wrt (\<lambda>S T. Max (highest_tp`S) < Min (lowest_tp`T)) Css"
  unfolding cl_inv_def sorted_wrt_iff_nth_less by blast

lemma cl_inv_imp_clsorted_out:
  assumes inv: "cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css"
  shows "sorted_wrt (\<lambda>S T. Suc (Max (highest_out`S)) < Min (lowest_out`T)) Css"
proof -
  have adj: "\<forall>i. Suc i < length Css \<longrightarrow> Suc (Max (highest_out`(Css!i))) < Min (lowest_out`(Css!(Suc i)))"
    using inv unfolding cl_inv_def by blast
  have le: "\<forall>k. k < length Css \<longrightarrow> Min (lowest_out`(Css!k)) \<le> Max (highest_out`(Css!k))"
  proof (intro allI impI)
    fix k assume k: "k < length Css"
    hence kS: "Css!k \<in> set Css" by simp
    have fin: "finite (Css!k)" and ne: "Css!k \<noteq> {}" and lh: "\<forall>x\<in>Css!k. lowest_out x \<le> highest_out x"
      using inv kS by (auto simp: cl_inv_def wf_Sat_Past_unfold)
    obtain e where e: "e \<in> Css!k" using ne by blast
    have "Min (lowest_out`(Css!k)) \<le> lowest_out e" using e fin by (simp)
    also have "\<dots> \<le> highest_out e" using lh e by simp
    also have "\<dots> \<le> Max (highest_out`(Css!k))" using e fin by (simp)
    finally show "Min (lowest_out`(Css!k)) \<le> Max (highest_out`(Css!k))" .
  qed
  have "\<forall>i j. i < j \<longrightarrow> j < length Css \<longrightarrow> Suc (Max (highest_out`(Css!i))) < Min (lowest_out`(Css!j))"
    using sorted_wrt_gap_from_adj[OF adj le] by blast
  thus ?thesis by (simp add: sorted_wrt_iff_nth_less)
qed

text \<open>@{const sort_key} commutes with @{const map}: sorting the @{term g}-images by @{term f} equals
  sorting by @{term \<open>f \<circ> g\<close>} and mapping.  The per-step's sort branch needs this to express
  the no-overlap result @{term \<open>sort_key highest_tp (map set_merge Css @ [u])\<close>} as a @{const set_merge}-image.\<close>
text \<open>A distinct list sorted by key @{term H} with pairwise gap (@{term \<open>H x < L y \<or> H y < L x\<close>}) and
  @{term \<open>L x \<le> H x\<close>} is strictly gap-sorted @{term \<open>sorted_wrt (\<lambda>x y. H x < L y)\<close>}.  Reconstructs the
  per-step sort branch's @{const cl_inv} ordering from @{const sort_key}'s by-key sortedness + pairwise separation.\<close>
text \<open>Cluster\<leftrightarrow>cluster alignment: if @{term S} is TP-before @{term T} and they are output-gap-separated
  (either way), the gap goes S-before-T.  (tp-before + output-after is contradictory for eok clusters,
  via @{thm eok_lowest_out_mono} on the max-ht elt of @{term S} and min-lt elt of @{term T}.)  Makes the
  result list's output-order follow its TP-order in the per-step.\<close>
lemma cluster_pair_align:
  assumes wfobs: "wf_obs_seq obs"
      and Swf: "\<forall>e\<in>S. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v e \<and> sat_endpoints_ok I obs e"
      and Twf: "\<forall>e\<in>T. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v e \<and> sat_endpoints_ok I obs e"
      and Sf: "finite S" "S \<noteq> {}" and Tf: "finite T" "T \<noteq> {}"
      and tpb: "Max (highest_tp`S) < Min (lowest_tp`T)"
      and outgap: "Suc (Max (highest_out`S)) < Min (lowest_out`T) \<or> Suc (Max (highest_out`T)) < Min (lowest_out`S)"
  shows "Suc (Max (highest_out`S)) < Min (lowest_out`T)"
proof (rule ccontr)
  assume "\<not> Suc (Max (highest_out`S)) < Min (lowest_out`T)"
  with outgap have ob: "Suc (Max (highest_out`T)) < Min (lowest_out`S)" by simp
  obtain e where e: "e \<in> S" and emaxht: "highest_tp e = Max (highest_tp`S)"
    using Sf by (metis (mono_tags) Max_in finite_imageI imageE image_is_empty)
  obtain f where f: "f \<in> T" and fminlt: "lowest_tp f = Min (lowest_tp`T)"
    using Tf by (metis (mono_tags) Min_in finite_imageI imageE image_is_empty)
  have wfe: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v e" and eoke: "sat_endpoints_ok I obs e" using Swf e by auto
  have wff: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v f" and eokf: "sat_endpoints_ok I obs f" using Twf f by auto
  have "lowest_tp e \<le> highest_tp e" using wfe by (auto simp: wf_Sat_Past_unfold)
  hence "lowest_tp e \<le> lowest_tp f" using emaxht fminlt tpb by linarith
  from eok_lowest_out_mono[OF wfobs eoke eokf this] have leo: "lowest_out e \<le> lowest_out f" .
  have m1: "Min (lowest_out`S) \<le> lowest_out e" using e Sf by (simp)
  have m2: "lowest_out f \<le> highest_out f" using wff by (auto simp: wf_Sat_Past_unfold)
  have m3: "highest_out f \<le> Max (highest_out`T)" using f Tf by (simp)
  show False using ob leo m1 m2 m3 by linarith
qed

text \<open>Early copy of the saturation linchpin (region-overlap \<Longrightarrow> connected) so the cluster-fold steps below
  can DROP their tp-disjointness preconditions and derive separation from output-disconnectedness instead.
  Identical to wf_Sat_region_overlap_imp_connected (which stays later for merge_block_region_sep).\<close>
lemma wf_Sat_region_overlap_imp_connected_E:
  assumes wf1: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s1"
      and wf2: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s2"
      and eok1: "sat_endpoints_ok I obs s1"
      and eok2: "sat_endpoints_ok I obs s2"
      and reg:  "\<not> (highest_tp s1 < lowest_tp s2 \<or> highest_tp s2 < lowest_tp s1)"
      and wfobs: "wf_obs_seq obs"
  shows "is_connected Temporal.Past s1 s2 \<or> is_connected Temporal.Past s2 s1"
proof -
  have key: "\<And>a b. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v a \<Longrightarrow>
                   wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v b \<Longrightarrow>
                   sat_endpoints_ok I obs a \<Longrightarrow>
                   highest_tp a \<le> highest_tp b \<Longrightarrow> lowest_tp b \<le> highest_tp a \<Longrightarrow>
                   is_connected Temporal.Past a b"
  proof -
    fix a b
    assume wfa: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v a"
       and wfb: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v b"
       and eoka: "sat_endpoints_ok I obs a"
       and tabh: "highest_tp a \<le> highest_tp b"
       and tlbh: "lowest_tp b \<le> highest_tp a"
    from eoka obtain a1 b1 a2 b2 :: nat where
        apx: "qual_band I obs (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)) = Ranges.Range a2 b2"
      and hoa: "highest_out a = min b2 (seq a)"
      and a2le: "a2 \<le> highest_out a"
      unfolding sat_endpoints_ok_def by blast
    have ht\<beta>: "(v, highest_tp a) \<in> ooov\<beta>"
     and run: "\<forall>i\<in>{highest_tp a + 1..seq a}. (proj v, i) \<in> ooov\<alpha>"
     and hoge: "highest_tp a \<le> highest_out a"
     and hole: "highest_out a \<le> seq a"
     and loahoa: "lowest_out a \<le> highest_out a"
      using wfa by (auto simp: wf_Sat_Past_unfold)
    have seqmem: "(v, highest_out a, highest_tp a) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
      unfolding SEQ_def using ht\<beta> hoge run hole by auto
    have ab2: "a2 \<le> b2" using qual_band_le[OF apx] .
    have b2mem: "in_range b2 (qual_band I obs (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))"
      using apx ab2 by (simp add: in_range_def)
    have b2q: "tp_qualifies I obs (highest_tp a) b2" and b2le: "b2 \<le> seq a"
      using qual_band_in_range[OF wfobs] b2mem by (auto simp: in_range_def)
    have tq: "tp_qualifies I obs (highest_tp a) (highest_out a)"
      using hoa b2le b2q by simp
    have bouteq: "{lowest_out b..highest_out b} =
        {i. \<exists>j. (v,i,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp b \<le> j \<and> j \<le> highest_tp b
                \<and> tp_qualifies I obs j i}"
      using wfb by (simp add: wf_Sat_def)
    have hoin: "highest_out a \<in> {lowest_out b..highest_out b}"
      unfolding bouteq using seqmem tq tlbh tabh by fast
    have "lowest_out a \<le> highest_out b \<and> lowest_out b \<le> highest_out a + 1"
      using hoin loahoa by auto
    thus "is_connected Temporal.Past a b"
      using is_connected_eq_output_overlap[OF wfa wfb] by simp
  qed
  from reg have r1: "lowest_tp s2 \<le> highest_tp s1" and r2: "lowest_tp s1 \<le> highest_tp s2" by auto
  show ?thesis
  proof (cases "highest_tp s1 \<le> highest_tp s2")
    case True
    from key[OF wf1 wf2 eok1 True r1] show ?thesis by simp
  next
    case False
    hence "highest_tp s2 \<le> highest_tp s1" by simp
    from key[OF wf2 wf1 eok2 this r2] show ?thesis by simp
  qed
qed

lemma noconn_imp_tpdisj_E:
  assumes uwf: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v u"
      and ueok: "sat_endpoints_ok I obs u"
      and fin: "finite x" and ne: "x \<noteq> {}"
      and xwf: "\<forall>e\<in>x. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v e \<and> sat_endpoints_ok I obs e"
      and noconn: "\<not> is_connected Temporal.Past u (set_merge x) \<and> \<not> is_connected Temporal.Past (set_merge x) u"
      and wfobs: "wf_obs_seq obs"
  shows "\<forall>e\<in>x. highest_tp e < lowest_tp u \<or> highest_tp u < lowest_tp e"
proof
  fix e assume e: "e \<in> x"
  have ewf: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v e"
   and eeok: "sat_endpoints_ok I obs e" using xwf e by auto
  have uflds: "lowest_tp u \<le> lowest_out u \<and> lowest_out u \<le> highest_out u \<and> highest_out u \<le> seq u"
    using uwf by (auto simp: wf_Sat_Past_unfold)
  have eflds: "lowest_tp e \<le> lowest_out e \<and> lowest_out e \<le> highest_out e \<and> highest_out e \<le> seq e"
    using ewf by (auto simp: wf_Sat_Past_unfold)
  have xflds: "\<forall>d\<in>x. lowest_tp d \<le> lowest_out d \<and> lowest_out d \<le> highest_out d \<and> highest_out d \<le> seq d"
    using xwf by (auto simp: wf_Sat_Past_unfold)
  have smflds: "lowest_tp (set_merge x) \<le> lowest_out (set_merge x) \<and> lowest_out (set_merge x) \<le> highest_out (set_merge x) \<and> highest_out (set_merge x) \<le> seq (set_merge x)"
    using set_merge_field_bounds[OF fin ne] xflds by blast
  show "highest_tp e < lowest_tp u \<or> highest_tp u < lowest_tp e"
  proof (rule ccontr)
    assume "\<not> (highest_tp e < lowest_tp u \<or> highest_tp u < lowest_tp e)"
    hence reg: "\<not> (highest_tp e < lowest_tp u \<or> highest_tp u < lowest_tp e)" .
    have "is_connected Temporal.Past e u \<or> is_connected Temporal.Past u e"
      by (rule wf_Sat_region_overlap_imp_connected_E[OF ewf uwf eeok ueok reg wfobs])
    hence OV_ue: "lowest_out u \<le> highest_out e + 1 \<and> lowest_out e \<le> highest_out u + 1"
      using conn_iff_OV[OF uflds eflds] by auto
    have lo_le: "lowest_out (set_merge x) \<le> lowest_out e"
      using e fin unfolding set_merge_sel by (meson Min_le finite_imageI imageI)
    have ho_ge: "highest_out e \<le> highest_out (set_merge x)"
      using e fin unfolding set_merge_sel by (meson Max_ge finite_imageI imageI)
    have "lowest_out u \<le> highest_out (set_merge x) + 1 \<and> lowest_out (set_merge x) \<le> highest_out u + 1"
      using OV_ue lo_le ho_ge by linarith
    hence "is_connected Temporal.Past u (set_merge x) \<or> is_connected Temporal.Past (set_merge x) u"
      using conn_iff_OV[OF uflds smflds] by auto
    thus False using noconn by simp
  qed
qed

text \<open>Per-step, NO-OVERLAP branch: when @{term u} connects to no cluster, the sorted insertion of the
  singleton cluster @{term \<open>{u}\<close>} maintains @{const cl_inv}.  TP/output separations from the singleton's
  output-disjointness (@{thm cluster_outbelow_imp_tpbefore}/@{thm cluster_outabove_imp_tpafter}) and
  cluster\<leftrightarrow>cluster alignment (@{thm cluster_pair_align}).\<close>
lemma cluster_step_noconn:
  assumes wfobs: "wf_obs_seq obs"
      and inv: "cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css"
      and uwf: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v u"
      and ueok: "sat_endpoints_ok I obs u"
      and tpdisj: "\<forall>S\<in>set Css. \<forall>e\<in>S. highest_tp e < lowest_tp u \<or> highest_tp u < lowest_tp e"
      and noconn: "\<forall>S\<in>set Css. \<not> is_connected Temporal.Past u (set_merge S) \<and> \<not> is_connected Temporal.Past (set_merge S) u"
  shows "\<exists>Css'. sort_key highest_tp (map set_merge Css @ [u]) = map set_merge Css'
              \<and> cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css' \<and> \<Union> (set Css') = insert u (\<Union> (set Css))"
proof -
  define K  where "K  = (\<lambda>S::Sat set. Max (highest_tp ` S))"
  define Cs where "Cs = Css @ [{u}]"
  define Css' where "Css' = sort_key K Cs"
  have uV: "finite {u} \<and> {u} \<noteq> {} \<and> output_convex {u} \<and> (\<forall>x\<in>{u}. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok I obs x)"
    using uwf ueok by (simp add: output_convex_singleton)
  have CV: "\<forall>S\<in>set Css. finite S \<and> S \<noteq> {} \<and> output_convex S \<and> (\<forall>x\<in>S. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok I obs x)"
    using inv by (simp add: cl_inv_def)
  have lhcl: "\<And>S. S \<in> set Cs \<Longrightarrow> Min (lowest_tp`S) \<le> Max (highest_tp`S)"
  proof -
    fix S assume "S \<in> set Cs"
    hence S: "finite S" "S \<noteq> {}" "\<forall>x\<in>S. lowest_tp x \<le> highest_tp x"
      using CV uV by (auto simp: Cs_def wf_Sat_Past_unfold)
    obtain e where e: "e\<in>S" using S(2) by blast
    have "Min (lowest_tp`S) \<le> lowest_tp e" using e S(1) by simp
    also have "\<dots> \<le> highest_tp e" using S(3) e by simp
    also have "\<dots> \<le> Max (highest_tp`S)" using e S(1) by simp
    finally show "Min (lowest_tp`S) \<le> Max (highest_tp`S)" .
  qed
  (* set / distinct *)
  have unotin: "{u} \<notin> set Css"
  proof
    assume "{u} \<in> set Css"
    hence "highest_tp u < lowest_tp u" using tpdisj by force
    moreover have "lowest_tp u \<le> highest_tp u" using uwf by (auto simp: wf_Sat_Past_unfold)
    ultimately show False by simp
  qed
  have setCs: "set Cs = insert {u} (set Css)" by (simp add: Cs_def)
  have setCss': "set Css' = insert {u} (set Css)" by (simp add: Css'_def setCs)
  have CsV: "\<forall>S\<in>set Cs. finite S \<and> S \<noteq> {} \<and> output_convex S \<and> (\<forall>x\<in>S. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok I obs x)"
    using CV uV by (auto simp: setCs)
  (* pairwise tp / out gaps over set Cs *)
  have gtp: "\<forall>S\<in>set Cs. \<forall>T\<in>set Cs. S \<noteq> T \<longrightarrow> Max (highest_tp`S) < Min (lowest_tp`T) \<or> Max (highest_tp`T) < Min (lowest_tp`S)"
  proof (intro ballI impI)
    fix S T assume S: "S\<in>set Cs" and T: "T\<in>set Cs" and ne: "S\<noteq>T"
    show "Max (highest_tp`S) < Min (lowest_tp`T) \<or> Max (highest_tp`T) < Min (lowest_tp`S)"
    proof (cases "S\<in>set Css \<and> T\<in>set Css")
      case True thus ?thesis using sorted_wrt_pair[OF cl_inv_imp_clsorted_tp[OF inv] _ _ ne] by blast
    next
      case False
      have ulr: "\<And>S0. S0 \<in> set Css \<Longrightarrow> Max (highest_tp`S0) < lowest_tp u \<or> highest_tp u < Min (lowest_tp`S0)"
      proof -
        fix S0 assume S0: "S0 \<in> set Css"
        have f0: "finite S0" "S0 \<noteq> {}" and w0: "\<forall>e\<in>S0. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v e \<and> sat_endpoints_ok I obs e"
          using CV S0 by auto
        have ufu: "lowest_tp u \<le> lowest_out u \<and> lowest_out u \<le> highest_out u \<and> highest_out u \<le> seq u" using uwf by (auto simp: wf_Sat_Past_unfold)
        have ford0: "\<forall>e\<in>S0. lowest_tp e \<le> lowest_out e \<and> lowest_out e \<le> highest_out e \<and> highest_out e \<le> seq e" using w0 by (auto simp: wf_Sat_Past_unfold)
        have nc: "\<not> (is_connected Temporal.Past u (set_merge S0) \<or> is_connected Temporal.Past (set_merge S0) u)"
          using noconn S0 by simp
        have ov: "\<not> (lowest_out u \<le> Max (highest_out`S0) + 1 \<and> Min (lowest_out`S0) \<le> highest_out u + 1)"
          using nc conn_iff_OV[OF ufu set_merge_field_bounds[OF f0(1) f0(2) ford0]] by (simp add: set_merge_sel)
        consider "highest_out u + 1 < Min (lowest_out`S0)" | "Max (highest_out`S0) + 1 < lowest_out u" using ov by linarith
        thus "Max (highest_tp`S0) < lowest_tp u \<or> highest_tp u < Min (lowest_tp`S0)"
        proof cases
          case 1 hence "highest_out u < Min (lowest_out`S0)" by simp
          from cluster_outabove_imp_tpafter[OF wfobs w0 uwf ueok this f0(1) f0(2)] tpdisj S0
          show ?thesis by auto
        next
          case 2 hence "Max (highest_out`S0) < lowest_out u" by simp
          from cluster_outbelow_imp_tpbefore[OF wfobs w0 uwf ueok this f0(1) f0(2)] tpdisj S0
          show ?thesis by auto
        qed
      qed
      from False S T setCs ne consider "S\<in>set Css \<and> T={u}" | "S={u} \<and> T\<in>set Css" by auto
      thus ?thesis using ulr by (cases) auto
    qed
  qed
  have gout: "\<forall>S\<in>set Cs. \<forall>T\<in>set Cs. S \<noteq> T \<longrightarrow> Suc (Max (highest_out`S)) < Min (lowest_out`T) \<or> Suc (Max (highest_out`T)) < Min (lowest_out`S)"
  proof (intro ballI impI)
    fix S T assume S: "S\<in>set Cs" and T: "T\<in>set Cs" and ne: "S\<noteq>T"
    show "Suc (Max (highest_out`S)) < Min (lowest_out`T) \<or> Suc (Max (highest_out`T)) < Min (lowest_out`S)"
    proof (cases "S\<in>set Css \<and> T\<in>set Css")
      case True thus ?thesis using sorted_wrt_pair[OF cl_inv_imp_clsorted_out[OF inv] _ _ ne] by blast
    next
      case False
      have ulr: "\<And>S0. S0 \<in> set Css \<Longrightarrow> Suc (Max (highest_out`S0)) < lowest_out u \<or> Suc (highest_out u) < Min (lowest_out`S0)"
      proof -
        fix S0 assume S0: "S0 \<in> set Css"
        have f0: "finite S0" "S0 \<noteq> {}" and w0: "\<forall>e\<in>S0. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v e \<and> sat_endpoints_ok I obs e"
          using CV S0 by auto
        have ufu: "lowest_tp u \<le> lowest_out u \<and> lowest_out u \<le> highest_out u \<and> highest_out u \<le> seq u" using uwf by (auto simp: wf_Sat_Past_unfold)
        have ford0: "\<forall>e\<in>S0. lowest_tp e \<le> lowest_out e \<and> lowest_out e \<le> highest_out e \<and> highest_out e \<le> seq e" using w0 by (auto simp: wf_Sat_Past_unfold)
        have nc: "\<not> (is_connected Temporal.Past u (set_merge S0) \<or> is_connected Temporal.Past (set_merge S0) u)"
          using noconn S0 by simp
        have ov: "\<not> (lowest_out u \<le> Max (highest_out`S0) + 1 \<and> Min (lowest_out`S0) \<le> highest_out u + 1)"
          using nc conn_iff_OV[OF ufu set_merge_field_bounds[OF f0(1) f0(2) ford0]] by (simp add: set_merge_sel)
        thus "Suc (Max (highest_out`S0)) < lowest_out u \<or> Suc (highest_out u) < Min (lowest_out`S0)" by linarith
      qed
      from False S T setCs ne consider "S\<in>set Css \<and> T={u}" | "S={u} \<and> T\<in>set Css" by auto
      thus ?thesis using ulr by (cases) auto
    qed
  qed
  (* map equation *)
  have mapeq: "sort_key highest_tp (map set_merge Css @ [u]) = map set_merge Css'"
  proof -
    have "map set_merge Cs = map set_merge Css @ [u]" by (simp add: Cs_def set_merge_singleton)
    moreover have "sort_key highest_tp (map set_merge Cs) = map set_merge (sort_key (highest_tp \<circ> set_merge) Cs)"
      by (rule sort_key_map')
    moreover have "(highest_tp \<circ> set_merge) = K" by (auto simp: K_def set_merge_sel comp_def)
    ultimately show ?thesis by (simp add: Css'_def)
  qed
  (* distinctness of Css' *)
  have distCs: "distinct Cs"
  proof -
    have lhk: "\<And>k. k < length Css \<Longrightarrow> Min (lowest_tp`(Css!k)) \<le> Max (highest_tp`(Css!k))"
    proof -
      fix k assume k: "k < length Css"
      hence "Css!k \<in> set Cs" by (auto simp: Cs_def)
      thus "Min (lowest_tp`(Css!k)) \<le> Max (highest_tp`(Css!k))" by (rule lhcl)
    qed
    have tpij: "\<And>a b. a < b \<Longrightarrow> b < length Css \<Longrightarrow> Max (highest_tp`(Css!a)) < Min (lowest_tp`(Css!b))"
      using inv unfolding cl_inv_def by blast
    have "distinct Css"
    proof (subst distinct_conv_nth, intro allI impI)
      fix i j assume i: "i < length Css" and j: "j < length Css" and ij: "i \<noteq> j"
      show "Css!i \<noteq> Css!j"
      proof (cases "i < j")
        case True
        have "Max (highest_tp`(Css!i)) < Min (lowest_tp`(Css!j))" using tpij[OF True j] .
        moreover have "Min (lowest_tp`(Css!j)) \<le> Max (highest_tp`(Css!j))" using lhk[OF j] .
        ultimately have "Max (highest_tp`(Css!i)) < Max (highest_tp`(Css!j))" by linarith
        thus ?thesis by auto
      next
        case False hence ji: "j < i" using ij by simp
        have "Max (highest_tp`(Css!j)) < Min (lowest_tp`(Css!i))" using tpij[OF ji i] .
        moreover have "Min (lowest_tp`(Css!i)) \<le> Max (highest_tp`(Css!i))" using lhk[OF i] .
        ultimately have "Max (highest_tp`(Css!j)) < Max (highest_tp`(Css!i))" by linarith
        thus ?thesis by auto
      qed
    qed
    thus ?thesis using unotin by (simp add: Cs_def)
  qed
  have distCss': "distinct Css'" using distCs by (simp add: Css'_def)
  (* sorted by K *)
  have srtK: "sorted_wrt (\<lambda>S T. Max (highest_tp`S) \<le> Max (highest_tp`T)) Css'"
  proof -
    have "sorted (map (\<lambda>S. Max (highest_tp`S)) Css')" unfolding Css'_def K_def by (rule sorted_sort_key)
    thus ?thesis by (simp add: sorted_map)
  qed
  (* gaps transported to Css' *)
  have gtp': "\<forall>S\<in>set Css'. \<forall>T\<in>set Css'. S\<noteq>T \<longrightarrow> Max(highest_tp`S)<Min(lowest_tp`T) \<or> Max(highest_tp`T)<Min(lowest_tp`S)"
    using gtp by (simp add: setCss' setCs)
  have gout': "\<forall>S\<in>set Css'. \<forall>T\<in>set Css'. S\<noteq>T \<longrightarrow> Suc(Max(highest_out`S))<Min(lowest_out`T) \<or> Suc(Max(highest_out`T))<Min(lowest_out`S)"
    using gout by (simp add: setCss' setCs)
  have bndK: "\<forall>S\<in>set Css'. Min (lowest_tp`S) \<le> K S" using lhcl by (auto simp: setCss' setCs K_def Cs_def)
  (* tp-sep *)
  have tpsep: "sorted_wrt (\<lambda>S T. Max (highest_tp`S) < Min (lowest_tp`T)) Css'"
  proof (rule sorted_byH_gap_imp_strict[where H="\<lambda>S. Max (highest_tp`S)" and L="\<lambda>S. Min (lowest_tp`S)"])
    show "sorted_wrt (\<lambda>S T. Max (highest_tp`S) \<le> Max (highest_tp`T)) Css'" by (rule srtK)
    show "distinct Css'" by (rule distCss')
    show "\<forall>x\<in>set Css'. Min (lowest_tp`x) \<le> Max (highest_tp`x)" using bndK by (simp add: K_def)
    show "\<forall>x\<in>set Css'. \<forall>y\<in>set Css'. x\<noteq>y \<longrightarrow> Max (highest_tp`x) < Min (lowest_tp`y) \<or> Max (highest_tp`y) < Min (lowest_tp`x)" by (rule gtp')
  qed
  (* cluster validity *)
  have clV: "\<forall>S\<in>set Css'. finite S \<and> S \<noteq> {} \<and> output_convex S \<and> (\<forall>x\<in>S. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok I obs x)"
    using CsV by (simp add: Css'_def)
  (* out-sep adjacent, via tp-before + cluster_pair_align *)
  have outsep: "\<forall>i. Suc i < length Css' \<longrightarrow> Suc (Max (highest_out`(Css'!i))) < Min (lowest_out`(Css'!(Suc i)))"
  proof (intro allI impI)
    fix i assume si: "Suc i < length Css'"
    have iS: "Css'!i \<in> set Css'" and i1S: "Css'!(Suc i) \<in> set Css'" using si by auto
    have tpb: "Max (highest_tp`(Css'!i)) < Min (lowest_tp`(Css'!(Suc i)))"
      using tpsep[unfolded sorted_wrt_iff_nth_less] si by simp
    have og: "Suc (Max (highest_out`(Css'!i))) < Min (lowest_out`(Css'!(Suc i))) \<or> Suc (Max (highest_out`(Css'!(Suc i)))) < Min (lowest_out`(Css'!i))"
      using gout' iS i1S distCss' si nth_eq_iff_index_eq by (metis Suc_lessD lessI less_irrefl_nat)
    have fS: "finite (Css'!i)" "Css'!i \<noteq> {}" and wS: "\<forall>e\<in>Css'!i. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v e \<and> sat_endpoints_ok I obs e"
         and fT: "finite (Css'!(Suc i))" "Css'!(Suc i) \<noteq> {}" and wT: "\<forall>e\<in>Css'!(Suc i). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v e \<and> sat_endpoints_ok I obs e"
      using clV iS i1S by auto
    show "Suc (Max (highest_out`(Css'!i))) < Min (lowest_out`(Css'!(Suc i)))"
      by (rule cluster_pair_align[OF wfobs wS wT fS fT tpb og])
  qed
  have invCss': "cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css'"
    using clV tpsep[unfolded sorted_wrt_iff_nth_less] outsep by (simp add: cl_inv_def)
  have partCss': "\<Union> (set Css') = insert u (\<Union> (set Css))" by (simp add: setCss')
  show ?thesis using mapeq invCss' partCss' by blast
qed

text \<open>If a predicate @{term P} is "convex" along @{term xs} (true on indices a and c \<Longrightarrow> true between),
  then after dropping the leading \<not>P-run and the following P-run, everything left is \<not>P — i.e.
  @{const merge_sat_into_active}'s post-block is all non-connected (the True-block was contiguous).\<close>
text \<open>Per-step, MERGE branch: when @{term u} connects to some cluster, @{const merge_sat_into_active}
  merges the connected band into one cluster @{term \<open>insert u (\<Union> (set Css_mid))\<close>}, maintaining @{const cl_inv}.
  Positional split via the zip helpers; new-cluster validity via @{thm merge_new_cluster_props};
  post-block all-non-connected via @{thm dropWhile_post_neg}+@{thm conn_convex}; separations via the
  cluster/u alignment lemmas + @{thm sorted_wrt_append}.\<close>
lemma cluster_step_merge:
  assumes wfobs: "wf_obs_seq obs"
      and inv: "cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css"
      and uwf: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v u"
      and ueok: "sat_endpoints_ok I obs u"
      and connex: "\<exists>S\<in>set Css. is_connected Temporal.Past u (set_merge S) \<or> is_connected Temporal.Past (set_merge S) u"
  shows "\<exists>Css'. fst (merge_sat_into_active Temporal.Past u
                       (map (\<lambda>sa. is_connected Temporal.Past u sa \<or> is_connected Temporal.Past sa u) (map set_merge Css))
                       (map set_merge Css)) = map set_merge Css'
              \<and> cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css' \<and> \<Union> (set Css') = insert u (\<Union> (set Css))"
proof -
  define gc where "gc = (\<lambda>S::Sat set. is_connected Temporal.Past u (set_merge S) \<or> is_connected Temporal.Past (set_merge S) u)"
  define Css_pre  where "Css_pre  = takeWhile (\<lambda>S. \<not> gc S) Css"
  define Css_mid  where "Css_mid  = takeWhile gc (dropWhile (\<lambda>S. \<not> gc S) Css)"
  define Css_post where "Css_post = dropWhile gc (dropWhile (\<lambda>S. \<not> gc S) Css)"
  define N where "N = insert u (\<Union> (set Css_mid))"
  let ?conn = "map (\<lambda>sa. is_connected Temporal.Past u sa \<or> is_connected Temporal.Past sa u) (map set_merge Css)"
  have conn_eq: "?conn = map gc Css" by (simp add: gc_def comp_def)
  have CV: "\<forall>S\<in>set Css. finite S \<and> S \<noteq> {} \<and> output_convex S \<and> (\<forall>x\<in>S. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok I obs x)"
    using inv by (simp add: cl_inv_def)
  have uflds: "lowest_tp u \<le> lowest_out u \<and> lowest_out u \<le> highest_out u \<and> highest_out u \<le> seq u" using uwf by (auto simp: wf_Sat_Past_unfold)
  (* decomposition of Css *)
  have decomp: "Css = Css_pre @ Css_mid @ Css_post"
    by (simp add: Css_pre_def Css_mid_def Css_post_def)
  have setCss: "set Css = set Css_pre \<union> set Css_mid \<union> set Css_post" by (metis decomp set_append sup_assoc)
  (* positional equalities for the merge result *)
  have prefix_eq: "map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (map set_merge Css))) = map set_merge Css_pre"
    unfolding conn_eq Css_pre_def by (rule map_snd_takeWhile_zip_neg)
  have mid_eq: "map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (map set_merge Css)))) = map set_merge Css_mid"
    unfolding conn_eq Css_mid_def by (simp add: dropWhile_zip_neg map_snd_takeWhile_zip_pos)
  have post_eq: "map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (map set_merge Css)))) = map set_merge Css_post"
    unfolding conn_eq Css_post_def by (simp add: dropWhile_zip_neg map_snd_dropWhile_zip_pos)
  (* mid is non-empty and all connected; cc = set_merge N *)
  have mid_conn: "\<forall>S\<in>set Css_mid. gc S" 
    by (auto simp add: Css_mid_def) (metis set_takeWhileD)
  have mid_sub: "set Css_mid \<subseteq> set Css" using decomp by (metis Un_iff set_append subsetI)
  have post_sub: "set Css_post \<subseteq> set Css" using decomp by (metis Un_iff set_append subsetI)
  have pre_sub: "set Css_pre \<subseteq> set Css" using decomp by (metis Un_iff set_append subsetI)
  have mid_ne: "Css_mid \<noteq> []"
  proof -
    have ex: "\<exists>S\<in>set Css. gc S" using connex by (auto simp: gc_def)
    hence dwne: "dropWhile (\<lambda>S. \<not> gc S) Css \<noteq> []" by (auto)
    obtain D Ds where DD: "dropWhile (\<lambda>S. \<not> gc S) Css = D # Ds"
      using dwne by (cases "dropWhile (\<lambda>S. \<not> gc S) Css") auto
    have gcD: "gc D" using hd_dropWhile[of "\<lambda>S. \<not> gc S" Css] dwne DD by simp
    show ?thesis unfolding Css_mid_def DD using gcD by simp
  qed
  have midprop: "\<forall>S\<in>set Css_mid. finite S \<and> S \<noteq> {} \<and> output_convex S \<and> (\<forall>x\<in>S. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok I obs x)"
    using CV mid_sub by blast
  have uconn_mid: "\<forall>S\<in>set Css_mid. is_connected Temporal.Past u (set_merge S) \<or> is_connected Temporal.Past (set_merge S) u"
    using mid_conn by (simp add: gc_def)
  have Nprops: "finite N \<and> N \<noteq> {} \<and> output_convex N \<and> (\<forall>x\<in>N. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok I obs x)"
    unfolding N_def using merge_new_cluster_props[OF mid_ne midprop uwf ueok uconn_mid] .
  have ccN: "fst (chain_merge Temporal.Past u (map set_merge Css_mid) []) = set_merge N"
    unfolding N_def using chain_merge_clusters_eq_set_merge[where u=u and Css=Css_mid] midprop by blast
  (* the merge result equals map set_merge (Css_pre @ [N] @ Css_post) *)
  have meq0: "fst (merge_sat_into_active Temporal.Past u ?conn (map set_merge Css))
              = map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (map set_merge Css)))
                @ [fst (chain_merge Temporal.Past u (map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (map set_merge Css))))) [])]
                @ map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (map set_merge Css))))"
    by (simp del: map_map add: merge_sat_into_active_def Let_def split: prod.split)
  have meq: "fst (merge_sat_into_active Temporal.Past u ?conn (map set_merge Css))
             = map set_merge Css_pre @ [set_merge N] @ map set_merge Css_post"
    by (simp only: meq0 prefix_eq mid_eq post_eq ccN)
  define Css' where "Css' = Css_pre @ [N] @ Css_post"
  have mapeq: "fst (merge_sat_into_active Temporal.Past u ?conn (map set_merge Css)) = map set_merge Css'"
    using meq by (simp add: Css'_def)
  (* partition *)
  have partition: "\<Union> (set Css') = insert u (\<Union> (set Css))"
    using setCss by (auto simp: Css'_def N_def)
  (* === cl_inv Css' === *)
  (* cluster validity *)
  have clV: "\<forall>S\<in>set Css'. finite S \<and> S \<noteq> {} \<and> output_convex S \<and> (\<forall>x\<in>S. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok I obs x)"
    using CV Nprops pre_sub post_sub by (auto simp: Css'_def)
  (* field bounds for set_merges (for conn_convex / cluster_outbelow etc.) *)
  have ford_R: "\<forall>x\<in>set (map set_merge Css). lowest_tp x \<le> lowest_out x \<and> lowest_out x \<le> highest_out x \<and> highest_out x \<le> seq x"
  proof
    fix x assume "x\<in>set (map set_merge Css)"
    then obtain S where S: "S\<in>set Css" and xS: "x = set_merge S" by auto
    have "finite S" "S\<noteq>{}" "\<forall>e\<in>S. lowest_tp e \<le> lowest_out e \<and> lowest_out e \<le> highest_out e \<and> highest_out e \<le> seq e"
      using CV S by (auto simp: wf_Sat_Past_unfold)
    thus "lowest_tp x \<le> lowest_out x \<and> lowest_out x \<le> highest_out x \<and> highest_out x \<le> seq x"
      using xS set_merge_field_bounds by blast
  qed
  (* conn-convexity over Css (so post is all \<not>gc) *)
  have convex: "\<And>a b c. a \<le> b \<Longrightarrow> b \<le> c \<Longrightarrow> c < length Css \<Longrightarrow> gc (Css!a) \<Longrightarrow> gc (Css!c) \<Longrightarrow> gc (Css!b)"
  proof -
    fix a b c assume ab: "a\<le>b" and bc: "b\<le>c" and cl: "c<length Css" and ga: "gc (Css!a)" and gcc: "gc (Css!c)"
    have outo: "\<forall>i j. i<j \<longrightarrow> j<length (map set_merge Css) \<longrightarrow> Suc (highest_out (map set_merge Css!i)) < lowest_out (map set_merge Css!j)"
      using cl_inv_imp_out_gap[OF inv] by blast
    have "is_connected Temporal.Past u (map set_merge Css!b) \<or> is_connected Temporal.Past (map set_merge Css!b) u"
    proof (rule conn_convex[where Rs="map set_merge Css" and u=u and a=a and b=b and c=c])
      show "\<forall>i j. i<j \<longrightarrow> j<length (map set_merge Css) \<longrightarrow> Suc (highest_out (map set_merge Css!i)) < lowest_out (map set_merge Css!j)" by (rule outo)
      show "\<forall>x\<in>set (map set_merge Css). lowest_tp x \<le> lowest_out x \<and> lowest_out x \<le> highest_out x \<and> highest_out x \<le> seq x" by (rule ford_R)
      show "lowest_tp u \<le> lowest_out u \<and> lowest_out u \<le> highest_out u \<and> highest_out u \<le> seq u" by (rule uflds)
      show "a \<le> b" by (rule ab)
      show "b \<le> c" by (rule bc)
      show "c < length (map set_merge Css)" using cl by simp
      show "is_connected Temporal.Past u (map set_merge Css!a) \<or> is_connected Temporal.Past (map set_merge Css!a) u"
        using ga cl ab bc by (simp add: gc_def)
      show "is_connected Temporal.Past u (map set_merge Css!c) \<or> is_connected Temporal.Past (map set_merge Css!c) u"
        using gcc cl by (simp add: gc_def)
    qed
    thus "gc (Css!b)" using cl ab bc by (simp add: gc_def)
  qed
  have post_noconn: "\<forall>S\<in>set Css_post. \<not> gc S"
    using dropWhile_post_neg[where P=gc and xs=Css, OF convex] 
    unfolding Css_post_def by fast
  (* pre/post are \<not>gc *)
  have pre_noconn: "\<forall>S\<in>set Css_pre. \<not> gc S"
  proof
    fix S assume a: "S \<in> set Css_pre"
    have "S \<in> set (takeWhile (\<lambda>S. \<not> gc S) Css)" using a by (simp add: Css_pre_def)
    from set_takeWhileD[OF this] show "\<not> gc S" by simp
  qed
  show ?thesis
  proof (intro exI conjI)
    show "fst (merge_sat_into_active Temporal.Past u ?conn (map set_merge Css)) = map set_merge Css'" by (rule mapeq)
    show "\<Union> (set Css') = insert u (\<Union> (set Css))" by (rule partition)
    show "cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css'"
    proof -
      let ?tp = "\<lambda>S T. Max (highest_tp`S) < Min (lowest_tp`T)"
      let ?ou = "\<lambda>S T. Suc (Max (highest_out`S)) < Min (lowest_out`T)"
      (* cluster output lo \<le> ho *)
      have cl_oo: "\<And>S. S \<in> set Css \<Longrightarrow> Min (lowest_out`S) \<le> Max (highest_out`S)"
      proof -
        fix S assume S: "S \<in> set Css"
        have fin: "finite S" and ne: "S \<noteq> {}" and lh: "\<forall>e\<in>S. lowest_out e \<le> highest_out e"
          using CV S by (auto simp: wf_Sat_Past_unfold)
        obtain e where e: "e \<in> S" using ne by blast
        have "Min (lowest_out`S) \<le> lowest_out e" using e fin by simp
        also have "\<dots> \<le> highest_out e" using lh e by simp
        also have "\<dots> \<le> Max (highest_out`S)" using e fin by simp
        finally show "Min (lowest_out`S) \<le> Max (highest_out`S)" .
      qed
      (* full output and tp orders on Css *)
      have outQ: "sorted_wrt ?ou Css" by (rule cl_inv_imp_clsorted_out[OF inv])
      have tpR: "sorted_wrt ?tp Css" by (rule cl_inv_imp_clsorted_tp[OF inv])
      (* gc characterization via output overlap *)
      have gc_iff: "\<And>S. S \<in> set Css \<Longrightarrow> gc S = (lowest_out u \<le> Max (highest_out`S) + 1 \<and> Min (lowest_out`S) \<le> highest_out u + 1)"
      proof -
        fix S assume S: "S \<in> set Css"
        have sf: "lowest_tp (set_merge S) \<le> lowest_out (set_merge S) \<and> lowest_out (set_merge S) \<le> highest_out (set_merge S) \<and> highest_out (set_merge S) \<le> seq (set_merge S)"
          using ford_R S by auto
        have "gc S = (is_connected Temporal.Past u (set_merge S) \<or> is_connected Temporal.Past (set_merge S) u)"
          by (simp add: gc_def)
        also have "\<dots> = (lowest_out u \<le> highest_out (set_merge S) + 1 \<and> lowest_out (set_merge S) \<le> highest_out u + 1)"
          by (rule conn_iff_OV[OF uflds sf])
        also have "\<dots> = (lowest_out u \<le> Max (highest_out`S) + 1 \<and> Min (lowest_out`S) \<le> highest_out u + 1)"
          by (simp add: set_merge_sel)
        finally show "gc S = (lowest_out u \<le> Max (highest_out`S) + 1 \<and> Min (lowest_out`S) \<le> highest_out u + 1)" .
      qed
      (* append-derived order facts *)
      have tpR_pre: "sorted_wrt ?tp Css_pre"
        and tpR_midpost: "sorted_wrt ?tp (Css_mid @ Css_post)"
        and tpR_pre_rest: "\<forall>x\<in>set Css_pre. \<forall>z\<in>set (Css_mid @ Css_post). ?tp x z"
        using tpR[unfolded decomp] by (auto simp: sorted_wrt_append)
      from tpR_midpost have tpR_post: "sorted_wrt ?tp Css_post"
        and tpR_mid_post: "\<forall>x\<in>set Css_mid. \<forall>y\<in>set Css_post. ?tp x y"
        by (auto simp: sorted_wrt_append)
      have tpR_pre_mid: "\<forall>x\<in>set Css_pre. \<forall>z\<in>set Css_mid. ?tp x z" using tpR_pre_rest by auto
      have tpR_pre_post: "\<forall>x\<in>set Css_pre. \<forall>y\<in>set Css_post. ?tp x y" using tpR_pre_rest by auto
      have outQ_pre: "sorted_wrt ?ou Css_pre"
        and outQ_midpost: "sorted_wrt ?ou (Css_mid @ Css_post)"
        and outQ_pre_rest: "\<forall>x\<in>set Css_pre. \<forall>z\<in>set (Css_mid @ Css_post). ?ou x z"
        using outQ[unfolded decomp] by (auto simp: sorted_wrt_append)
      from outQ_midpost have outQ_post: "sorted_wrt ?ou Css_post"
        and outQ_mid_post: "\<forall>x\<in>set Css_mid. \<forall>y\<in>set Css_post. ?ou x y"
        by (auto simp: sorted_wrt_append)
      have outQ_pre_mid: "\<forall>x\<in>set Css_pre. \<forall>z\<in>set Css_mid. ?ou x z" using outQ_pre_rest by auto
      have outQ_pre_post: "\<forall>x\<in>set Css_pre. \<forall>y\<in>set Css_post. ?ou x y" using outQ_pre_rest by auto
      (* a witness mid cluster, connected to u *)
      obtain T0 where T0: "T0 \<in> set Css_mid" using mid_ne by (cases Css_mid) auto
      have T0Css: "T0 \<in> set Css" using T0 mid_sub by auto
      have gcT0: "lowest_out u \<le> Max (highest_out`T0) + 1 \<and> Min (lowest_out`T0) \<le> highest_out u + 1"
        using mid_conn T0 gc_iff[OF T0Css] by auto
      (* pre clusters strictly output-below u *)
      have pre_below: "\<And>x. x \<in> set Css_pre \<Longrightarrow> Suc (Max (highest_out`x)) < lowest_out u"
      proof -
        fix x assume xin: "x \<in> set Css_pre"
        have xCss: "x \<in> set Css" using xin pre_sub by auto
        have ng: "\<not> gc x" using pre_noconn xin by auto
        have xT0: "Suc (Max (highest_out`x)) < Min (lowest_out`T0)" using outQ_pre_mid xin T0 by auto
        have xoo: "Min (lowest_out`x) \<le> Max (highest_out`x)" using cl_oo xCss by simp
        from ng gc_iff[OF xCss]
        have "\<not> (lowest_out u \<le> Max (highest_out`x) + 1 \<and> Min (lowest_out`x) \<le> highest_out u + 1)" by simp
        hence "Max (highest_out`x) + 1 < lowest_out u \<or> highest_out u + 1 < Min (lowest_out`x)" by auto
        thus "Suc (Max (highest_out`x)) < lowest_out u"
        proof
          assume "Max (highest_out`x) + 1 < lowest_out u" thus ?thesis by linarith
        next
          assume "highest_out u + 1 < Min (lowest_out`x)"
          thus ?thesis using xT0 xoo gcT0 by linarith
        qed
      qed
      (* post clusters strictly output-above u *)
      have post_above: "\<And>y. y \<in> set Css_post \<Longrightarrow> Suc (highest_out u) < Min (lowest_out`y)"
      proof -
        fix y assume yin: "y \<in> set Css_post"
        have yCss: "y \<in> set Css" using yin post_sub by auto
        have ng: "\<not> gc y" using post_noconn yin by auto
        have T0y: "Suc (Max (highest_out`T0)) < Min (lowest_out`y)" using outQ_mid_post T0 yin by auto
        have yoo: "Min (lowest_out`y) \<le> Max (highest_out`y)" using cl_oo yCss by simp
        from ng gc_iff[OF yCss]
        have "\<not> (lowest_out u \<le> Max (highest_out`y) + 1 \<and> Min (lowest_out`y) \<le> highest_out u + 1)" by simp
        hence "Max (highest_out`y) + 1 < lowest_out u \<or> highest_out u + 1 < Min (lowest_out`y)" by auto
        thus "Suc (highest_out u) < Min (lowest_out`y)"
        proof
          assume "Max (highest_out`y) + 1 < lowest_out u"
          thus ?thesis using T0y yoo gcT0 by linarith
        next
          assume "highest_out u + 1 < Min (lowest_out`y)" thus ?thesis by linarith
        qed
      qed
      (* N membership and finiteness *)
      have Nmem: "\<And>z. z \<in> N \<Longrightarrow> z = u \<or> (\<exists>S\<in>set Css_mid. z \<in> S)" by (auto simp: N_def)
      have finN: "finite N" and neN: "N \<noteq> {}" using Nprops by auto
      (* tp before u for pre, after u for post *)
      have pre_tp_u: "\<And>x. x \<in> set Css_pre \<Longrightarrow> Max (highest_tp`x) < lowest_tp u"
      proof -
        fix x assume xin: "x \<in> set Css_pre"
        have xCss: "x \<in> set Css" using xin pre_sub by auto
        have Swf: "\<forall>e\<in>x. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v e \<and> sat_endpoints_ok I obs e" using CV xCss by auto
        have fin: "finite x" and ne: "x \<noteq> {}" using CV xCss by auto
        have below: "Max (highest_out`x) < lowest_out u" using pre_below[OF xin] by linarith
        have td: "\<forall>e\<in>x. highest_tp e < lowest_tp u \<or> highest_tp u < lowest_tp e"
        proof (rule noconn_imp_tpdisj_E[OF uwf ueok fin ne Swf _ wfobs])
          show "\<not> is_connected Temporal.Past u (set_merge x) \<and> \<not> is_connected Temporal.Past (set_merge x) u"
            using pre_noconn xin by (auto simp: gc_def)
        qed
        show "Max (highest_tp`x) < lowest_tp u"
          by (rule cluster_outbelow_imp_tpbefore[OF wfobs Swf uwf ueok below fin ne td])
      qed
      have post_tp_u: "\<And>y. y \<in> set Css_post \<Longrightarrow> highest_tp u < Min (lowest_tp`y)"
      proof -
        fix y assume yin: "y \<in> set Css_post"
        have yCss: "y \<in> set Css" using yin post_sub by auto
        have Swf: "\<forall>e\<in>y. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v e \<and> sat_endpoints_ok I obs e" using CV yCss by auto
        have fin: "finite y" and ne: "y \<noteq> {}" using CV yCss by auto
        have above: "highest_out u < Min (lowest_out`y)" using post_above[OF yin] by linarith
        have td: "\<forall>e\<in>y. highest_tp e < lowest_tp u \<or> highest_tp u < lowest_tp e"
        proof (rule noconn_imp_tpdisj_E[OF uwf ueok fin ne Swf _ wfobs])
          show "\<not> is_connected Temporal.Past u (set_merge y) \<and> \<not> is_connected Temporal.Past (set_merge y) u"
            using post_noconn yin by (auto simp: gc_def)
        qed
        show "highest_tp u < Min (lowest_tp`y)"
          by (rule cluster_outabove_imp_tpafter[OF wfobs Swf uwf ueok above fin ne td])
      qed
      (* cross facts F1,F2,G1,G2 *)
      have F1: "\<forall>x\<in>set Css_pre. Max (highest_tp`x) < Min (lowest_tp`N)"
      proof
        fix x assume xin: "x \<in> set Css_pre"
        have inner: "\<forall>z\<in>N. Max (highest_tp`x) < lowest_tp z"
        proof
          fix z assume z: "z \<in> N"
          from Nmem[OF z] show "Max (highest_tp`x) < lowest_tp z"
          proof
            assume "z = u" thus ?thesis using pre_tp_u[OF xin] by simp
          next
            assume "\<exists>S\<in>set Css_mid. z \<in> S"
            then obtain S where S: "S \<in> set Css_mid" and zS: "z \<in> S" by blast
            have finS: "finite S" using midprop S by auto
            have "Max (highest_tp`x) < Min (lowest_tp`S)" using tpR_pre_mid xin S by auto
            also have "\<dots> \<le> lowest_tp z" using zS finS by simp
            finally show ?thesis .
          qed
        qed
        obtain z0 where z0: "z0 \<in> N" and z0min: "Min (lowest_tp`N) = lowest_tp z0"
          using finN neN by (metis (mono_tags) Min_in finite_imageI imageE image_is_empty)
        show "Max (highest_tp`x) < Min (lowest_tp`N)" using inner z0 z0min by auto
      qed
      have F2: "\<forall>y\<in>set Css_post. Max (highest_tp`N) < Min (lowest_tp`y)"
      proof
        fix y assume yin: "y \<in> set Css_post"
        have inner: "\<forall>z\<in>N. highest_tp z < Min (lowest_tp`y)"
        proof
          fix z assume z: "z \<in> N"
          from Nmem[OF z] show "highest_tp z < Min (lowest_tp`y)"
          proof
            assume "z = u" thus ?thesis using post_tp_u[OF yin] by simp
          next
            assume "\<exists>S\<in>set Css_mid. z \<in> S"
            then obtain S where S: "S \<in> set Css_mid" and zS: "z \<in> S" by blast
            have finS: "finite S" using midprop S by auto
            have "highest_tp z \<le> Max (highest_tp`S)" using zS finS by simp
            also have "\<dots> < Min (lowest_tp`y)" using tpR_mid_post S yin by auto
            finally show ?thesis .
          qed
        qed
        obtain z0 where z0: "z0 \<in> N" and z0max: "Max (highest_tp`N) = highest_tp z0"
          using finN neN by (metis (mono_tags) Max_in finite_imageI imageE image_is_empty)
        show "Max (highest_tp`N) < Min (lowest_tp`y)" using inner z0 z0max by auto
      qed
      have G1: "\<forall>x\<in>set Css_pre. Suc (Max (highest_out`x)) < Min (lowest_out`N)"
      proof
        fix x assume xin: "x \<in> set Css_pre"
        have inner: "\<forall>z\<in>N. Suc (Max (highest_out`x)) < lowest_out z"
        proof
          fix z assume z: "z \<in> N"
          from Nmem[OF z] show "Suc (Max (highest_out`x)) < lowest_out z"
          proof
            assume "z = u" thus ?thesis using pre_below[OF xin] by simp
          next
            assume "\<exists>S\<in>set Css_mid. z \<in> S"
            then obtain S where S: "S \<in> set Css_mid" and zS: "z \<in> S" by blast
            have finS: "finite S" using midprop S by auto
            have "Suc (Max (highest_out`x)) < Min (lowest_out`S)" using outQ_pre_mid xin S by auto
            also have "\<dots> \<le> lowest_out z" using zS finS by simp
            finally show ?thesis .
          qed
        qed
        obtain z0 where z0: "z0 \<in> N" and z0min: "Min (lowest_out`N) = lowest_out z0"
          using finN neN by (metis (mono_tags) Min_in finite_imageI imageE image_is_empty)
        show "Suc (Max (highest_out`x)) < Min (lowest_out`N)" using inner z0 z0min by auto
      qed
      have G2: "\<forall>y\<in>set Css_post. Suc (Max (highest_out`N)) < Min (lowest_out`y)"
      proof
        fix y assume yin: "y \<in> set Css_post"
        have inner: "\<forall>z\<in>N. Suc (highest_out z) < Min (lowest_out`y)"
        proof
          fix z assume z: "z \<in> N"
          from Nmem[OF z] show "Suc (highest_out z) < Min (lowest_out`y)"
          proof
            assume "z = u" thus ?thesis using post_above[OF yin] by simp
          next
            assume "\<exists>S\<in>set Css_mid. z \<in> S"
            then obtain S where S: "S \<in> set Css_mid" and zS: "z \<in> S" by blast
            have finS: "finite S" using midprop S by auto
            have "highest_out z \<le> Max (highest_out`S)" using zS finS by simp
            hence "Suc (highest_out z) \<le> Suc (Max (highest_out`S))" by simp
            also have "\<dots> < Min (lowest_out`y)" using outQ_mid_post S yin by auto
            finally show ?thesis .
          qed
        qed
        obtain z0 where z0: "z0 \<in> N" and z0max: "Max (highest_out`N) = highest_out z0"
          using finN neN by (metis (mono_tags) Max_in finite_imageI imageE image_is_empty)
        show "Suc (Max (highest_out`N)) < Min (lowest_out`y)" using inner z0 z0max by auto
      qed
      (* assemble tp-sorted and out-sorted on Css' *)
      have tp_sorted: "sorted_wrt ?tp Css'"
        unfolding Css'_def
        using tpR_pre tpR_post F1 F2 tpR_pre_post by (auto simp: sorted_wrt_append)
      have out_sorted: "sorted_wrt ?ou Css'"
        unfolding Css'_def
        using outQ_pre outQ_post G1 G2 outQ_pre_post by (auto simp: sorted_wrt_append)
      (* conclude cl_inv *)
      show "cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css'"
        unfolding cl_inv_def
      proof (intro conjI)
        show "\<forall>S\<in>set Css'. finite S \<and> S \<noteq> {} \<and> output_convex S \<and> (\<forall>x\<in>S. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok I obs x)"
          by (rule clV)
        show "\<forall>i j. i < j \<longrightarrow> j < length Css' \<longrightarrow> Max (highest_tp`(Css'!i)) < Min (lowest_tp`(Css'!j))"
          using tp_sorted[unfolded sorted_wrt_iff_nth_less] by blast
        show "\<forall>i. Suc i < length Css' \<longrightarrow> Suc (Max (highest_out`(Css'!i))) < Min (lowest_out`(Css'!(Suc i)))"
          using out_sorted[unfolded sorted_wrt_iff_nth_less] by blast
      qed
    qed
  qed
qed

text \<open>Per-step cluster maintenance: one @{const insert_into_active_inner} step on the @{const set_merge}-image
  of a @{const cl_inv} partition @{term Css} (inserting a wf+eok, tp-disjoint @{term u}) again yields the
  @{const set_merge}-image of a @{const cl_inv} partition with point-set @{term \<open>insert u (\<Union> (set Css))\<close>}.
  Case split on @{term \<open>list_all Not connecting\<close>}: SORT branch @{thm cluster_step_noconn}, MERGE branch
  @{thm cluster_step_merge}.\<close>
lemma insert_into_active_inner_cluster:
  assumes wfobs: "wf_obs_seq obs"
      and inv: "cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css"
      and uwf: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v u"
      and ueok: "sat_endpoints_ok I obs u"
  shows "\<exists>Css'. fst (insert_into_active_inner Temporal.Past (map set_merge Css) u init_f) = map set_merge Css'
              \<and> cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css' \<and> \<Union> (set Css') = insert u (\<Union> (set Css))"
proof -
  let ?conn = "map (\<lambda>sa. is_connected Temporal.Past u sa \<or> is_connected Temporal.Past sa u) (map set_merge Css)"
  show ?thesis
  proof (cases "list_all Not ?conn")
    case True
    have noconn: "\<forall>S\<in>set Css. \<not> is_connected Temporal.Past u (set_merge S) \<and> \<not> is_connected Temporal.Past (set_merge S) u"
      using True by (auto simp: list_all_iff)
    have CV: "\<forall>S\<in>set Css. finite S \<and> S \<noteq> {} \<and> output_convex S \<and> (\<forall>x\<in>S. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok I obs x)"
      using inv by (simp add: cl_inv_def)
    have tpdisj: "\<forall>S\<in>set Css. \<forall>e\<in>S. highest_tp e < lowest_tp u \<or> highest_tp u < lowest_tp e"
    proof (rule ballI)
      fix S assume S: "S \<in> set Css"
      have finS: "finite S" and neS: "S \<noteq> {}"
        and xwfS: "\<forall>e\<in>S. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v e \<and> sat_endpoints_ok I obs e"
        using CV S by auto
      have ncS: "\<not> is_connected Temporal.Past u (set_merge S) \<and> \<not> is_connected Temporal.Past (set_merge S) u"
        using noconn S by auto
      show "\<forall>e\<in>S. highest_tp e < lowest_tp u \<or> highest_tp u < lowest_tp e"
        by (rule noconn_imp_tpdisj_E[OF uwf ueok finS neS xwfS ncS wfobs])
    qed
    obtain Css' where Cs': "sort_key highest_tp (map set_merge Css @ [u]) = map set_merge Css'"
      and clinv: "cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css'" and un: "\<Union> (set Css') = insert u (\<Union> (set Css))"
      using cluster_step_noconn[OF wfobs inv uwf ueok tpdisj noconn] by blast
    have "fst (insert_into_active_inner Temporal.Past (map set_merge Css) u init_f) = sort_key highest_tp (map set_merge Css @ [u])"
      using True by (simp add: insert_into_active_inner_def Let_def del: map_map)
    hence "fst (insert_into_active_inner Temporal.Past (map set_merge Css) u init_f) = map set_merge Css'" using Cs' by simp
    thus ?thesis using clinv un by blast
  next
    case False
    have connex: "\<exists>S\<in>set Css. is_connected Temporal.Past u (set_merge S) \<or> is_connected Temporal.Past (set_merge S) u"
      using False by (auto simp: list_all_iff)
    obtain Css' where Cs': "fst (merge_sat_into_active Temporal.Past u ?conn (map set_merge Css)) = map set_merge Css'"
      and clinv: "cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css'" and un: "\<Union> (set Css') = insert u (\<Union> (set Css))"
      using cluster_step_merge[OF wfobs inv uwf ueok connex] by blast
    have "fst (insert_into_active_inner Temporal.Past (map set_merge Css) u init_f) = fst (merge_sat_into_active Temporal.Past u ?conn (map set_merge Css))"
      using False by (simp add: insert_into_active_inner_def Let_def del: map_map)
    hence "fst (insert_into_active_inner Temporal.Past (map set_merge Css) u init_f) = map set_merge Css'" using Cs' by simp
    thus ?thesis using clinv un by blast
  qed
qed

text \<open>Cluster-fold: folding @{const insert_into_active_inner} over a list of pairwise tp-disjoint, wf+eok
  updates (each also tp-disjoint from the initial clusters) preserves the @{const set_merge}-image of a
  @{const cl_inv} partition, with point-set the union.  This is the GAPFREE-FREE replacement for the
  gapfree-based @{const apply_updates_list} fold: the per-step is @{thm insert_into_active_inner_cluster}
  (geometric, no gapfree), and the tp-disjointness invariant is what threads cleanly through the fold.\<close>
lemma cluster_fold:
  assumes wfobs: "wf_obs_seq obs"
  shows "cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css \<Longrightarrow>
         (\<forall>x\<in>set updates. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok I obs x) \<Longrightarrow>
         \<exists>Css'. foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Past A x False)) (map set_merge Css) updates = map set_merge Css'
              \<and> cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css' \<and> \<Union> (set Css') = \<Union> (set Css) \<union> set updates"
proof (induction updates arbitrary: Css)
  case Nil
  show ?case using Nil.prems(1) by auto
next
  case (Cons x xs)
  have wfx: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" and eokx: "sat_endpoints_ok I obs x"
    using Cons.prems(2) by auto
  obtain Css1 where C1eq: "fst (insert_into_active_inner Temporal.Past (map set_merge Css) x False) = map set_merge Css1"
    and inv1: "cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css1" and un1: "\<Union> (set Css1) = insert x (\<Union> (set Css))"
    using insert_into_active_inner_cluster[where init_f=False, OF wfobs Cons.prems(1) wfx eokx] by blast
  have m2: "\<forall>y\<in>set xs. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v y \<and> sat_endpoints_ok I obs y"
    using Cons.prems(2) by auto
  obtain Css' where F: "foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Past A x False)) (map set_merge Css1) xs = map set_merge Css'"
    and inv': "cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css'" and un': "\<Union> (set Css') = \<Union> (set Css1) \<union> set xs"
    using Cons.IH[OF inv1 m2] by blast
  have eqf: "foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Past A x False)) (map set_merge Css) (x # xs) = map set_merge Css'"
    using F by (simp add: C1eq)
  have "\<Union> (set Css') = \<Union> (set Css) \<union> set (x # xs)" using un' un1 by auto
  thus ?case using eqf inv' by blast
qed

text \<open>A finite set of pairwise tp-disjoint Sats can be listed strictly tp-region-sorted.  Sort the
  (distinct) element list by lowest_tp; tp-disjointness upgrades the lowest_tp-sortedness to the strict
  region gap.  This is the list representation a cluster needs to feed \<open>chain_cluster_wf\<close> at the
  endpoint (the cluster's elements are pairwise tp-disjoint, inherited from the tp-disjoint fold inputs).\<close>
lemma tpdisj_finite_sorted_list:
  assumes fin:  "finite S"
      and disj: "\<forall>a\<in>S. \<forall>b\<in>S. a \<noteq> b \<longrightarrow> highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a"
      and bnd:  "\<forall>a\<in>S. lowest_tp a \<le> highest_tp a"
  shows "\<exists>cl. set cl = S \<and> distinct cl \<and> sorted_wrt (\<lambda>a b. highest_tp a < lowest_tp b) cl"
proof -
  obtain xs where xs: "set xs = S" "distinct xs" using fin finite_distinct_list by blast
  let ?cl = "sort_key lowest_tp xs"
  have setcl: "set ?cl = S" using xs by simp
  have distcl: "distinct ?cl" using xs by simp
  have "sorted_wrt (\<lambda>a b. highest_tp a < lowest_tp b) ?cl"
    unfolding sorted_wrt_iff_nth_less
  proof (intro allI impI)
    fix i j assume ij: "i < j" and jl: "j < length ?cl"
    have il: "i < length ?cl" using ij jl by linarith
    have ne: "?cl!i \<noteq> ?cl!j" using distcl il jl ij nth_eq_iff_index_eq 
      apply auto using distcl il jl by blast
    have memi: "?cl!i \<in> S" using setcl il nth_mem by metis
    have memj: "?cl!j \<in> S" using setcl jl nth_mem by metis
    have lel: "lowest_tp (?cl!i) \<le> lowest_tp (?cl!j)"
    proof -
      have "sorted (map lowest_tp ?cl)" by (rule sorted_sort_key)
      from sorted_nth_mono[OF this] have "map lowest_tp ?cl ! i \<le> map lowest_tp ?cl ! j"
        using ij jl by simp
      thus ?thesis using il jl by simp
    qed
    have d: "highest_tp (?cl!i) < lowest_tp (?cl!j) \<or> highest_tp (?cl!j) < lowest_tp (?cl!i)"
      using disj memi memj ne by blast
    have bj: "lowest_tp (?cl!j) \<le> highest_tp (?cl!j)" using bnd memj by blast
    show "highest_tp (?cl!i) < lowest_tp (?cl!j)" using d bj lel by (elim disjE) linarith+
  qed
  thus ?thesis using setcl distcl by blast
qed

lemma chain_merge_wf_cov:
  assumes wf_sat:  "wf_Sat Temporal.Past proj I obs ooov\<alpha> B v sat"
      and wf_xs:   "\<forall>x\<in>set xs. wf_Sat Temporal.Past proj I obs ooov\<alpha> B v x"
      and conn:    "\<forall>x\<in>set xs. is_connected Temporal.Past sat x \<or> is_connected Temporal.Past x sat"
      and cover:   "\<forall>j q. fold min (map lowest_tp xs) (lowest_tp sat) \<le> j
                          \<and> j \<le> fold max (map highest_tp xs) (highest_tp sat)
                          \<and> (v,q,j) \<in> SEQ proj ooov\<alpha> B \<and> tp_qualifies I obs j q
                        \<longrightarrow> (\<exists>e\<in>insert sat (set xs). lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
      and wfobs:   "wf_obs_seq obs"
  shows "wf_Sat Temporal.Past proj I obs ooov\<alpha> B v (fst (chain_merge Temporal.Past sat xs acc))"
proof -
  let ?cc = "fst (chain_merge Temporal.Past sat xs acc)"
  let ?L = "fold min (map lowest_tp xs) (lowest_tp sat)"
  let ?H = "fold max (map highest_tp xs) (highest_tp sat)"
  let ?S = "fold max (map seq xs) (seq sat)"
  let ?LO = "fold min (map lowest_out xs) (lowest_out sat)"
  let ?HO = "fold max (map highest_out xs) (highest_out sat)"
  have fL: "lowest_tp ?cc = ?L" by (rule chain_merge_lowest_tp)
  have fH: "highest_tp ?cc = ?H" by (rule chain_merge_highest_tp)
  have fS: "seq ?cc = ?S" by (rule chain_merge_seq)
  have fLO: "lowest_out ?cc = ?LO" by (rule chain_merge_lowest_out)
  have fHO: "highest_out ?cc = ?HO" by (rule chain_merge_highest_out)
  have wfp: "\<And>e. e \<in> insert sat (set xs) \<Longrightarrow> wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> B v e"
    using wf_sat wf_xs wf_Sat_imp_pre by blast
  have eb: "\<And>e. e \<in> insert sat (set xs) \<Longrightarrow>
       lowest_tp e \<le> highest_tp e \<and> lowest_out e \<le> highest_out e \<and>
       lowest_tp e \<le> seq e \<and> lowest_tp e \<le> lowest_out e \<and>
       highest_tp e \<le> highest_out e \<and> highest_out e \<le> seq e \<and>
       (v, lowest_tp e) \<in> B \<and> (v, highest_tp e) \<in> B \<and>
       (\<forall>m\<in>{lowest_tp e+1..highest_tp e-1}. (proj v,m)\<in>ooov\<alpha> \<or> (v,m)\<in>B) \<and>
       (\<forall>m\<in>{highest_tp e+1..seq e}. (proj v,m)\<in>ooov\<alpha>)"
    using wfp by (simp add: wf_Sat_pre_Past_unfold)
  have cb: "\<And>x. x \<in> set xs \<Longrightarrow>
       lowest_tp x \<le> seq sat + 1 \<and> lowest_tp sat \<le> seq x + 1
       \<and> lowest_out x \<le> highest_out sat + 1 \<and> lowest_out sat \<le> highest_out x + 1"
  proof -
    fix x assume xin: "x \<in> set xs"
    have wfx: "wf_Sat Temporal.Past proj I obs ooov\<alpha> B v x" using wf_xs xin by blast
    from conn xin have "is_connected Temporal.Past sat x \<or> is_connected Temporal.Past x sat" by blast
    thus "lowest_tp x \<le> seq sat + 1 \<and> lowest_tp sat \<le> seq x + 1
          \<and> lowest_out x \<le> highest_out sat + 1 \<and> lowest_out sat \<le> highest_out x + 1"
    proof
      assume "is_connected Temporal.Past sat x"
      from is_connected_PastD[OF wf_sat wfx this] show ?thesis by auto
    next
      assume "is_connected Temporal.Past x sat"
      from is_connected_PastD[OF wfx wf_sat this] show ?thesis by auto
    qed
  qed
  have pre: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> B v ?cc"
    unfolding wf_Sat_pre_Past_unfold fL fH fS fLO fHO
  proof (intro conjI)
    show "?L \<le> ?H"
      using fold_min_le_base[of "map lowest_tp xs" "lowest_tp sat"]
            fold_max_ge_base[of "highest_tp sat" "map highest_tp xs"] eb[OF insertI1] by linarith
    show "?LO \<le> ?HO"
      using fold_min_le_base[of "map lowest_out xs" "lowest_out sat"]
            fold_max_ge_base[of "highest_out sat" "map highest_out xs"] eb[OF insertI1] by linarith
    show "?L \<le> ?S"
      using fold_min_le_base[of "map lowest_tp xs" "lowest_tp sat"]
            fold_max_ge_base[of "seq sat" "map seq xs"] eb[OF insertI1] by linarith
    show "?L \<le> ?LO"
      unfolding le_fold_min_iff
    proof (intro conjI ballI)
      show "?L \<le> lowest_out sat"
        using fold_min_le_base[of "map lowest_tp xs" "lowest_tp sat"] eb[OF insertI1] by linarith
    next
      fix y assume "y \<in> set (map lowest_out xs)"
      then obtain x where xin: "x\<in>set xs" and yx: "y = lowest_out x" by auto
      thus "?L \<le> y" using fold_min_le_elem[OF xin, of lowest_tp "lowest_tp sat"] eb[OF insertI2[OF xin]] by linarith
    qed
    show "?H \<le> ?HO"
      unfolding fold_max_le_iff
    proof (intro conjI ballI)
      show "highest_tp sat \<le> ?HO"
        using fold_max_ge_base[of "highest_out sat" "map highest_out xs"] eb[OF insertI1] by linarith
    next
      fix y assume "y \<in> set (map highest_tp xs)"
      then obtain x where xin: "x\<in>set xs" and yx: "y = highest_tp x" by auto
      thus "y \<le> ?HO" using fold_max_ge_elem[OF xin, of highest_out "highest_out sat"] eb[OF insertI2[OF xin]] by linarith
    qed
    show "?HO \<le> ?S"
      unfolding fold_max_le_iff
    proof (intro conjI ballI)
      show "highest_out sat \<le> ?S"
        using fold_max_ge_base[of "seq sat" "map seq xs"] eb[OF insertI1] by linarith
    next
      fix y assume "y \<in> set (map highest_out xs)"
      then obtain x where xin: "x\<in>set xs" and yx: "y = highest_out x" by auto
      thus "y \<le> ?S" using fold_max_ge_elem[OF xin, of seq "seq sat"] eb[OF insertI2[OF xin]] by linarith
    qed
    show "(v, ?L) \<in> B"
    proof -
      have "\<exists>e0\<in>insert sat (set xs). lowest_tp e0 = ?L"
        using fold_min_in[of lowest_tp xs "lowest_tp sat"] by auto
      then obtain e0 where e0in: "e0\<in>insert sat (set xs)" and e0L: "lowest_tp e0 = ?L" by blast
      from eb[OF e0in] have "(v, lowest_tp e0) \<in> B" by blast
      thus ?thesis using e0L by simp
    qed
    show "(v, ?H) \<in> B"
    proof -
      have "\<exists>e1\<in>insert sat (set xs). highest_tp e1 = ?H"
        using fold_max_in[of highest_tp xs "highest_tp sat"] by auto
      then obtain e1 where e1in: "e1\<in>insert sat (set xs)" and e1H: "highest_tp e1 = ?H" by blast
      from eb[OF e1in] have "(v, highest_tp e1) \<in> B" by blast
      thus ?thesis using e1H by simp
    qed
    show "\<forall>k\<in>{?L+1..?H-1}. (proj v,k) \<in> ooov\<alpha> \<or> (v,k) \<in> B"
    proof
      fix k assume kin: "k \<in> {?L+1..?H-1}"
      hence kL: "?L < k" and kH: "k < ?H" by auto
      show "(proj v,k) \<in> ooov\<alpha> \<or> (v,k) \<in> B"
      proof (cases "\<exists>e\<in>insert sat (set xs). lowest_tp e \<le> k \<and> k \<le> highest_tp e")
        case True
        then obtain e where ein: "e\<in>insert sat (set xs)" and ek1: "lowest_tp e \<le> k" and ek2: "k \<le> highest_tp e" by blast
        have eint: "\<forall>m\<in>{lowest_tp e+1..highest_tp e-1}. (proj v,m)\<in>ooov\<alpha> \<or> (v,m)\<in>B"
          and eB1: "(v, lowest_tp e)\<in>B" and eB2: "(v, highest_tp e)\<in>B" using eb[OF ein] by blast+
        show ?thesis
        proof (cases "k = lowest_tp e \<or> k = highest_tp e")
          case True thus ?thesis using eB1 eB2 by auto
        next
          case False
          with ek1 ek2 have "k \<in> {lowest_tp e+1..highest_tp e-1}" by auto
          thus ?thesis using eint by blast
        qed
      next
        case False
        hence nogap: "\<forall>e\<in>insert sat (set xs). \<not>(lowest_tp e \<le> k \<and> k \<le> highest_tp e)" by blast
        show ?thesis
        proof (cases "k < lowest_tp sat")
          case True
          have "\<exists>e0\<in>insert sat (set xs). lowest_tp e0 = ?L"
            using fold_min_in[of lowest_tp xs "lowest_tp sat"] by auto
          then obtain e0 where e0in: "e0\<in>insert sat (set xs)" and e0L: "lowest_tp e0 = ?L" by blast
          have e0xs: "e0 \<in> set xs"
          proof (cases "e0 = sat")
            case True
            hence "lowest_tp sat = ?L" using e0L by simp
            with kL \<open>k < lowest_tp sat\<close> have False by linarith
            thus ?thesis ..
          next
            case False thus ?thesis using e0in by simp
          qed
          have e0_below: "highest_tp e0 < k" using nogap e0in e0L kL by force
          have "lowest_tp sat \<le> seq e0 + 1" using cb[OF e0xs] by blast
          hence e0_seq: "k \<le> seq e0" using \<open>k < lowest_tp sat\<close> by linarith
          have "k \<in> {highest_tp e0+1..seq e0}" using e0_below e0_seq by simp
          with eb[OF e0in] have "(proj v,k)\<in>ooov\<alpha>" by blast
          thus ?thesis by simp
        next
          case False
          have ki: "highest_tp sat < k"
          proof -
            have a: "lowest_tp sat \<le> k" using False by simp
            have "\<not>(lowest_tp sat \<le> k \<and> k \<le> highest_tp sat)" using nogap by blast
            with a show ?thesis by auto
          qed
          have "\<exists>e1\<in>insert sat (set xs). highest_tp e1 = ?H"
            using fold_max_in[of highest_tp xs "highest_tp sat"] by auto
          then obtain e1 where e1in: "e1\<in>insert sat (set xs)" and e1H: "highest_tp e1 = ?H" by blast
          have e1xs: "e1 \<in> set xs"
          proof (cases "e1 = sat")
            case True
            hence "highest_tp sat = ?H" using e1H by simp
            with kH ki have False by linarith
            thus ?thesis ..
          next
            case False thus ?thesis using e1in by simp
          qed
          have e1_above: "k < lowest_tp e1" using nogap e1in e1H kH by force
          have "lowest_tp e1 \<le> seq sat + 1" using cb[OF e1xs] by blast
          hence "k \<le> seq sat" using e1_above by linarith
          hence "k \<in> {highest_tp sat+1..seq sat}" using ki by simp
          with eb[OF insertI1] have "(proj v,k)\<in>ooov\<alpha>" by blast
          thus ?thesis by simp
        qed
      qed
    qed
    show "\<forall>k\<in>{?H+1..?S}. (proj v,k) \<in> ooov\<alpha>"
    proof
      fix k assume kin: "k \<in> {?H+1..?S}"
      hence kH: "?H < k" and kS: "k \<le> ?S" by auto
      have "\<exists>es\<in>insert sat (set xs). seq es = ?S"
        using fold_max_in[of seq xs "seq sat"] by auto
      then obtain es where esin: "es\<in>insert sat (set xs)" and esS: "seq es = ?S" by blast
      have "highest_tp es \<le> ?H"
      proof (cases "es = sat")
        case True thus ?thesis using fold_max_ge_base[of "highest_tp sat" "map highest_tp xs"] by simp
      next
        case False
        hence esx: "es\<in>set xs" using esin by simp
        show ?thesis using fold_max_ge_elem[OF esx, of highest_tp "highest_tp sat"] by simp
      qed
      hence "highest_tp es < k" using kH by linarith
      moreover have "k \<le> seq es" using kS esS by simp
      ultimately have "k \<in> {highest_tp es+1..seq es}" by simp
      with eb[OF esin] show "(proj v,k)\<in>ooov\<alpha>" by blast
    qed
  qed
  have fmin_le: "\<And>(f::Sat\<Rightarrow>nat) e. e\<in>insert sat (set xs) \<Longrightarrow> fold min (map f xs) (f sat) \<le> f e"
  proof -
    fix f :: "Sat\<Rightarrow>nat" and e assume ein: "e\<in>insert sat (set xs)"
    show "fold min (map f xs) (f sat) \<le> f e"
      using fold_min_le_base[of "map f xs" "f sat"] fold_min_le_elem[of e xs f "f sat"] ein by auto
  qed
  have fmax_ge: "\<And>(f::Sat\<Rightarrow>nat) e. e\<in>insert sat (set xs) \<Longrightarrow> f e \<le> fold max (map f xs) (f sat)"
  proof -
    fix f :: "Sat\<Rightarrow>nat" and e assume ein: "e\<in>insert sat (set xs)"
    show "f e \<le> fold max (map f xs) (f sat)"
      using fold_max_ge_base[of "f sat" "map f xs"] fold_max_ge_elem[of e xs f "f sat"] ein by auto
  qed
  have eout: "\<And>e. e\<in>insert sat (set xs) \<Longrightarrow>
       {lowest_out e..highest_out e} =
       {q. \<exists>j. (v,q,j)\<in>SEQ proj ooov\<alpha> B \<and> lowest_tp e\<le>j \<and> j\<le>highest_tp e
               \<and> tp_qualifies I obs j q}"
  proof -
    fix e assume "e\<in>insert sat (set xs)"
    hence "wf_Sat Temporal.Past proj I obs ooov\<alpha> B v e" using wf_sat wf_xs by auto
    thus "{lowest_out e..highest_out e} =
          {q. \<exists>j. (v,q,j)\<in>SEQ proj ooov\<alpha> B \<and> lowest_tp e\<le>j \<and> j\<le>highest_tp e
                  \<and> tp_qualifies I obs j q}"
      by (simp add: wf_Sat_Past_unfold)
  qed
  have contig: "{?LO..?HO} \<subseteq> (\<Union>e\<in>insert sat (set xs). {lowest_out e..highest_out e})"
  proof
    fix q assume "q \<in> {?LO..?HO}"
    hence qlo: "?LO \<le> q" and qho: "q \<le> ?HO" by auto
    show "q \<in> (\<Union>e\<in>insert sat (set xs). {lowest_out e..highest_out e})"
    proof (cases "q < lowest_out sat")
      case True
      from fold_min_map_le_cases[OF qlo] have "lowest_out sat \<le> q \<or> (\<exists>x\<in>set xs. lowest_out x \<le> q)" .
      with True obtain x where xin: "x\<in>set xs" and lx: "lowest_out x \<le> q" by auto
      have "lowest_out sat \<le> highest_out x + 1" using cb[OF xin] by blast
      hence "q \<le> highest_out x" using True by linarith
      with lx have "q \<in> {lowest_out x..highest_out x}" by simp
      with xin show ?thesis by blast
    next
      case False
      show ?thesis
      proof (cases "q \<le> highest_out sat")
        case True
        hence "q \<in> {lowest_out sat..highest_out sat}" using False by simp
        thus ?thesis by blast
      next
        case False
        from le_fold_max_map_cases[OF qho] have "q \<le> highest_out sat \<or> (\<exists>x\<in>set xs. q \<le> highest_out x)" .
        with False obtain x where xin: "x\<in>set xs" and hx: "q \<le> highest_out x" by auto
        have "lowest_out x \<le> highest_out sat + 1" using cb[OF xin] by blast
        hence "lowest_out x \<le> q" using False by linarith
        with hx have "q \<in> {lowest_out x..highest_out x}" by simp
        with xin show ?thesis by blast
      qed
    qed
  qed
  have out: "{lowest_out ?cc .. highest_out ?cc} =
      {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> B \<and> lowest_tp ?cc \<le> j \<and> j \<le> highest_tp ?cc
              \<and> tp_qualifies I obs j q}"
    unfolding fLO fHO fL fH
  proof (rule set_eqI, rule iffI)
    fix q assume "q \<in> {?LO..?HO}"
    with contig obtain e where ein: "e\<in>insert sat (set xs)" and qe: "q\<in>{lowest_out e..highest_out e}" by blast
    from qe eout[OF ein] obtain j where j1: "(v,q,j)\<in>SEQ proj ooov\<alpha> B" and j2: "lowest_tp e\<le>j"
       and j3: "j\<le>highest_tp e" and j4: "tp_qualifies I obs j q" by auto
    have "?L \<le> j" using fmin_le[where f=lowest_tp, OF ein] j2 by linarith
    moreover have "j \<le> ?H" using fmax_ge[where f=highest_tp, OF ein] j3 by linarith
    ultimately show "q \<in> {q. \<exists>j. (v,q,j)\<in>SEQ proj ooov\<alpha> B \<and> ?L\<le>j \<and> j\<le>?H
                                 \<and> tp_qualifies I obs j q}"
      using j1 j4 by blast
  next
    fix q assume "q \<in> {q. \<exists>j. (v,q,j)\<in>SEQ proj ooov\<alpha> B \<and> ?L\<le>j \<and> j\<le>?H
                              \<and> tp_qualifies I obs j q}"
    then obtain j where j1: "(v,q,j)\<in>SEQ proj ooov\<alpha> B" and jL: "?L\<le>j" and jH: "j\<le>?H"
       and j4: "tp_qualifies I obs j q" by blast
    have "\<exists>e\<in>insert sat (set xs). lowest_tp e \<le> j \<and> j \<le> highest_tp e"
      using cover jL jH j1 j4 by blast
    then obtain e where ein: "e\<in>insert sat (set xs)" and ej1: "lowest_tp e\<le>j" and ej2: "j\<le>highest_tp e" by blast
    have "q \<in> {lowest_out e..highest_out e}" using eout[OF ein] j1 ej1 ej2 j4 by blast
    hence "lowest_out e \<le> q" and "q \<le> highest_out e" by auto
    moreover have "?LO \<le> lowest_out e" using fmin_le[where f=lowest_out, OF ein] by simp
    moreover have "highest_out e \<le> ?HO" using fmax_ge[where f=highest_out, OF ein] by simp
    ultimately show "q \<in> {?LO..?HO}" by simp
  qed
  have rs: "region_subsumes proj I obs ooov\<alpha> v ?cc"
    unfolding region_subsumes_def fL fH fLO fHO
  proof (intro allI impI, elim conjE)
    fix tp q
    assume tlo: "?L \<le> tp" and thi: "tp \<le> ?H" and tq: "tp \<le> q"
       and ir: "tp_qualifies I obs tp q"
       and al: "\<forall>k\<in>{tp+1..<q+1}. (proj v,k)\<in>ooov\<alpha>"
    show "?LO \<le> q \<and> q \<le> ?HO"
    proof (cases "\<exists>e\<in>insert sat (set xs). lowest_tp e \<le> tp \<and> tp \<le> highest_tp e")
      case True
      then obtain e where ein: "e\<in>insert sat (set xs)" and et1: "lowest_tp e\<le>tp" and et2: "tp\<le>highest_tp e" by auto
      have ers: "region_subsumes proj I obs ooov\<alpha> v e" using wf_sat wf_xs ein by (auto simp: wf_Sat_Past_unfold)
      have "lowest_out e \<le> q \<and> q \<le> highest_out e"
        using ers et1 et2 tq ir al by (auto simp: region_subsumes_def)
      moreover have "?LO \<le> lowest_out e" using fmin_le[where f=lowest_out, OF ein] by simp
      moreover have "highest_out e \<le> ?HO" using fmax_ge[where f=highest_out, OF ein] by simp
      ultimately show ?thesis by simp
    next
      case False
      hence nogap: "\<forall>e\<in>insert sat (set xs). \<not>(lowest_tp e\<le>tp \<and> tp\<le>highest_tp e)" by blast
      show ?thesis
      proof (cases "tp < lowest_tp sat")
        case True
        have "\<exists>e0\<in>insert sat (set xs). lowest_tp e0 = ?L" using fold_min_in[of lowest_tp xs "lowest_tp sat"] by auto
        then obtain e0 where e0in: "e0\<in>insert sat (set xs)" and e0L: "lowest_tp e0 = ?L" by blast
        have e0xs: "e0 \<in> set xs"
        proof (cases "e0 = sat")
          case True hence "lowest_tp sat = ?L" using e0L by simp
          with tlo \<open>tp < lowest_tp sat\<close> have False by linarith
          thus ?thesis ..
        next
          case False thus ?thesis using e0in by simp
        qed
        have e0_below: "highest_tp e0 < tp" using nogap e0in e0L tlo by force
        have wfe0: "wf_Sat Temporal.Past proj I obs ooov\<alpha> B v e0" using wf_xs e0xs by blast
        have rch: "tp \<le> seq e0"
        proof - have "lowest_tp sat \<le> seq e0 + 1" using cb[OF e0xs] by blast
          thus ?thesis using \<open>tp < lowest_tp sat\<close> by linarith qed
        have seam: "lowest_out sat \<le> highest_out e0 + 1" using cb[OF e0xs] by blast
        have "(lowest_out e0 \<le> q \<and> q \<le> highest_out e0) \<or> (lowest_out sat \<le> q \<and> q \<le> highest_out sat)"
          using gap_subsume_dir[OF wfe0 wf_sat wfobs
                  e0_below \<open>tp < lowest_tp sat\<close> rch seam tq ir al] by blast
        then show ?thesis
        proof
          assume "lowest_out e0 \<le> q \<and> q \<le> highest_out e0"
          thus ?thesis using fmin_le[where f=lowest_out, OF e0in] fmax_ge[where f=highest_out, OF e0in] by simp
        next
          assume "lowest_out sat \<le> q \<and> q \<le> highest_out sat"
          thus ?thesis using fmin_le[where f=lowest_out, OF insertI1] fmax_ge[where f=highest_out, OF insertI1] by simp
        qed
      next
        case False
        have ti': "highest_tp sat < tp"
        proof -
          have "lowest_tp sat \<le> tp" using False by simp
          moreover have "\<not>(lowest_tp sat\<le>tp \<and> tp\<le>highest_tp sat)" using nogap by blast
          ultimately show ?thesis by auto
        qed
        have "\<exists>e1\<in>insert sat (set xs). highest_tp e1 = ?H" using fold_max_in[of highest_tp xs "highest_tp sat"] by auto
        then obtain e1 where e1in: "e1\<in>insert sat (set xs)" and e1H: "highest_tp e1 = ?H" by blast
        have e1xs: "e1 \<in> set xs"
        proof (cases "e1 = sat")
          case True hence "highest_tp sat = ?H" using e1H by simp
          with thi ti' have False by linarith
          thus ?thesis ..
        next
          case False thus ?thesis using e1in by simp
        qed
        have e1_above: "tp < lowest_tp e1" using nogap e1in e1H thi by force
        have wfe1: "wf_Sat Temporal.Past proj I obs ooov\<alpha> B v e1" using wf_xs e1xs by blast
        have rch: "tp \<le> seq sat"
        proof - have "lowest_tp e1 \<le> seq sat + 1" using cb[OF e1xs] by blast
          thus ?thesis using e1_above by linarith qed
        have seam: "lowest_out e1 \<le> highest_out sat + 1" using cb[OF e1xs] by blast
        have "(lowest_out sat \<le> q \<and> q \<le> highest_out sat) \<or> (lowest_out e1 \<le> q \<and> q \<le> highest_out e1)"
          using gap_subsume_dir[OF wf_sat wfe1 wfobs
                  ti' e1_above rch seam tq ir al] by blast
        then show ?thesis
        proof
          assume "lowest_out sat \<le> q \<and> q \<le> highest_out sat"
          thus ?thesis using fmin_le[where f=lowest_out, OF insertI1] fmax_ge[where f=highest_out, OF insertI1] by simp
        next
          assume "lowest_out e1 \<le> q \<and> q \<le> highest_out e1"
          thus ?thesis using fmin_le[where f=lowest_out, OF e1in] fmax_ge[where f=highest_out, OF e1in] by simp
        qed
      qed
    qed
  qed
  show ?thesis using pre out rs by (rule wf_Sat_pre_imp_wf)  (* assemble *)
qed

(* region-separation core (no cc_wf): the non-connecting pre/post blocks lie region-OUTSIDE the
   merged block cc.  Factored from wf_Sats_insert_into_active_merge_struct's internal derivation;
   used to discharge the `cover` obligation of chain_merge_wf_cov at the \<beta>-insertion merge. *)
text \<open>Merge preserves sat_endpoints_ok: the chain_merge result's output endpoints are pinned by the
  leftmost component (min lt, hence min lo by output-ordering \<Rightarrow> lo = max a1 lt) and the rightmost
  (max ht, hence max ho \<Rightarrow> a2 \<le> ho); the ho = min b2 seq half is then free via wf_Sat_imp_ho on the
  merged Sat (which is wf_Sat by chain_merge_wf_cov).  NO seq=reach / reach_mono needed.\<close>
lemma chain_merge_endpoints:
  assumes wfobs:   "wf_obs_seq obs"
      and cc_wf:   "wf_Sat Temporal.Past proj I obs ooov\<alpha> B v (fst (chain_merge Temporal.Past sat xs acc))"
      and eok:     "\<forall>e\<in>insert sat (set xs). sat_endpoints_ok I obs e"
  shows "sat_endpoints_ok I obs (fst (chain_merge Temporal.Past sat xs acc))"
proof -
  let ?cc = "fst (chain_merge Temporal.Past sat xs acc)"
  let ?L = "fold min (map lowest_tp xs) (lowest_tp sat)"
  let ?H = "fold max (map highest_tp xs) (highest_tp sat)"
  let ?LO = "fold min (map lowest_out xs) (lowest_out sat)"
  let ?HO = "fold max (map highest_out xs) (highest_out sat)"
  have fL: "lowest_tp ?cc = ?L" by (rule chain_merge_lowest_tp)
  have fH: "highest_tp ?cc = ?H" by (rule chain_merge_highest_tp)
  have fLO: "lowest_out ?cc = ?LO" by (rule chain_merge_lowest_out)
  have fHO: "highest_out ?cc = ?HO" by (rule chain_merge_highest_out)
  have ord_lo: "\<forall>a\<in>insert sat (set xs). \<forall>b\<in>insert sat (set xs).
                  lowest_tp a \<le> lowest_tp b \<longrightarrow> lowest_out a \<le> lowest_out b"
  proof (intro ballI impI)
    fix a b assume aI: "a \<in> insert sat (set xs)" and bI: "b \<in> insert sat (set xs)"
       and lab: "lowest_tp a \<le> lowest_tp b"
    from eok aI have ea: "sat_endpoints_ok I obs a" by blast
    from eok bI have eb: "sat_endpoints_ok I obs b" by blast
    show "lowest_out a \<le> lowest_out b" by (rule eok_lowest_out_mono[OF wfobs ea eb lab])
  qed
  then obtain e0 where e0in: "e0 \<in> insert sat (set xs)" and e0L: "lowest_tp e0 = ?L"
    by auto (metis (mono_tags, opaque_lifting) fold_min_in imageE insert_iff)
  have e0min: "\<And>x. x \<in> insert sat (set xs) \<Longrightarrow> lowest_tp e0 \<le> lowest_tp x"
  proof -
    fix x assume "x \<in> insert sat (set xs)"
    thus "lowest_tp e0 \<le> lowest_tp x" unfolding e0L
      using fold_min_le_base[of "map lowest_tp xs" "lowest_tp sat"]
            fold_min_le_elem[of x xs lowest_tp "lowest_tp sat"] by auto
  qed
  have lo_e0: "?LO = lowest_out e0"
  proof (rule le_antisym)
    show "?LO \<le> lowest_out e0"
    proof (cases "e0 = sat")
      case True thus ?thesis using fold_min_le_base[of "map lowest_out xs" "lowest_out sat"] by simp
    next
      case False hence "e0 \<in> set xs" using e0in by simp
      thus ?thesis using fold_min_le_elem[of e0 xs lowest_out "lowest_out sat"] by simp
    qed
    show "lowest_out e0 \<le> ?LO" unfolding le_fold_min_iff
      using ord_lo e0in e0min by auto
  qed
  have "\<exists>e1\<in>insert sat (set xs). highest_tp e1 = ?H"
    using fold_max_in[of highest_tp xs "highest_tp sat"] by (auto simp: image_iff)
  then obtain e1 where e1in: "e1 \<in> insert sat (set xs)" and e1H: "highest_tp e1 = ?H" by blast
  have e1max: "\<And>x. x \<in> insert sat (set xs) \<Longrightarrow> highest_tp x \<le> highest_tp e1"
  proof -
    fix x assume "x \<in> insert sat (set xs)"
    thus "highest_tp x \<le> highest_tp e1" unfolding e1H
      using fold_max_ge_base[of "highest_tp sat" "map highest_tp xs"]
            fold_max_ge_elem[of x xs highest_tp "highest_tp sat"] by auto
  qed
  have hoe1: "highest_out e1 \<le> ?HO"
  proof (cases "e1 = sat")
    case True thus ?thesis using fold_max_ge_base[of "highest_out sat" "map highest_out xs"] by simp
  next
    case False hence "e1 \<in> set xs" using e1in by simp
    thus ?thesis using fold_max_ge_elem[of e1 xs highest_out "highest_out sat"] by simp
  qed
  from eok e0in have eoke0: "sat_endpoints_ok I obs e0" by blast
  then obtain a1 b1 where e0a: "qual_band I obs (lowest_tp e0) (Ranges.Range (lowest_tp e0) (seq e0)) = Ranges.Range a1 b1"
    and e0lo: "lowest_out e0 = max a1 (lowest_tp e0)" by (auto simp: sat_endpoints_ok_def)
  from eok e1in have eoke1: "sat_endpoints_ok I obs e1" by blast
  then obtain a2 b2 where e1a: "qual_band I obs (highest_tp e1) (Ranges.Range (lowest_tp e1) (seq e1)) = Ranges.Range a2 b2"
    and e1a2: "a2 \<le> highest_out e1" by (auto simp: sat_endpoints_ok_def)
  have seqe0: "seq e0 \<le> seq ?cc" using chain_merge_contains[OF e0in] by blast
  have seqe1: "seq e1 \<le> seq ?cc" using chain_merge_contains[OF e1in] by blast
  have lte1: "lowest_tp ?cc \<le> lowest_tp e1" using fL e0L e0min[OF e1in] by simp
  have e0a': "qual_band I obs (lowest_tp ?cc) (Ranges.Range (lowest_tp ?cc) (seq e0)) = Ranges.Range a1 b1"
    using e0a fL e0L by simp
  from qual_band_extend_up[OF e0a' seqe0] obtain b1' where
    apl_cc: "qual_band I obs (lowest_tp ?cc) (Ranges.Range (lowest_tp ?cc) (seq ?cc)) = Ranges.Range a1 b1'" by blast
  have e1a': "qual_band I obs (highest_tp ?cc) (Ranges.Range (lowest_tp e1) (seq e1)) = Ranges.Range a2 b2"
    using e1a fH e1H by simp
  from qual_band_run_mono[OF e1a' lte1 seqe1] obtain a2' b2' where
    aph_cc: "qual_band I obs (highest_tp ?cc) (Ranges.Range (lowest_tp ?cc) (seq ?cc)) = Ranges.Range a2' b2'"
    and a2'le: "a2' \<le> a2" by blast
  have lo_cc: "lowest_out ?cc = max a1 (lowest_tp ?cc)" using fLO lo_e0 e0lo e0L fL by simp
  have a2_cc: "a2' \<le> highest_out ?cc" using fHO hoe1 e1a2 a2'le by linarith
  have ho_cc: "highest_out ?cc = min b2' (seq ?cc)" by (rule wf_Sat_imp_ho[OF wfobs cc_wf aph_cc a2_cc])
  show ?thesis unfolding sat_endpoints_ok_def using apl_cc aph_cc lo_cc ho_cc a2_cc by blast
qed

text \<open>Saturation linchpin (uses that an active Sat only holds \<beta>-tps that DO produce output, captured by
  @{const sat_endpoints_ok}: @{term \<open>highest_out = min b2 (seq)\<close>} with @{term \<open>a2 \<le> highest_out\<close>} for the
  @{const highest_tp}-window @{term \<open>Range a2 b2\<close>}).  If two active Sats' \<beta>-regions overlap, the one with
  the smaller @{const highest_tp} fires its own @{const highest_out} from its top \<beta>-tp (over the pure-\<alpha> run
  above @{const highest_tp}), and that output tp lies in the other Sat's output too — so their outputs
  overlap and they are @{const is_connected}.  Hence \<open>\<not> connected \<Longrightarrow> region-disjoint\<close>.\<close>
lemma wf_Sat_region_overlap_imp_connected:
  assumes wf1: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s1"
      and wf2: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s2"
      and eok1: "sat_endpoints_ok I obs s1"
      and eok2: "sat_endpoints_ok I obs s2"
      and reg:  "\<not> (highest_tp s1 < lowest_tp s2 \<or> highest_tp s2 < lowest_tp s1)"
      and wfobs: "wf_obs_seq obs"
  shows "is_connected Temporal.Past s1 s2 \<or> is_connected Temporal.Past s2 s1"
proof -
  have key: "\<And>a b. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v a \<Longrightarrow>
                   wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v b \<Longrightarrow>
                   sat_endpoints_ok I obs a \<Longrightarrow>
                   highest_tp a \<le> highest_tp b \<Longrightarrow> lowest_tp b \<le> highest_tp a \<Longrightarrow>
                   is_connected Temporal.Past a b"
  proof -
    fix a b
    assume wfa: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v a"
       and wfb: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v b"
       and eoka: "sat_endpoints_ok I obs a"
       and tabh: "highest_tp a \<le> highest_tp b"
       and tlbh: "lowest_tp b \<le> highest_tp a"
    from eoka obtain a1 b1 a2 b2 :: nat where
        apx: "qual_band I obs (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)) = Ranges.Range a2 b2"
      and hoa: "highest_out a = min b2 (seq a)"
      and a2le: "a2 \<le> highest_out a"
      unfolding sat_endpoints_ok_def by blast
    have ht\<beta>: "(v, highest_tp a) \<in> ooov\<beta>"
     and run: "\<forall>i\<in>{highest_tp a + 1..seq a}. (proj v, i) \<in> ooov\<alpha>"
     and hoge: "highest_tp a \<le> highest_out a"
     and hole: "highest_out a \<le> seq a"
     and loahoa: "lowest_out a \<le> highest_out a"
      using wfa by (auto simp: wf_Sat_Past_unfold)
    have seqmem: "(v, highest_out a, highest_tp a) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
      unfolding SEQ_def using ht\<beta> hoge run hole by auto
    have ab2: "a2 \<le> b2" using qual_band_le[OF apx] .
    have b2mem: "in_range b2 (qual_band I obs (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))"
      using apx ab2 by (simp add: in_range_def)
    have b2q: "tp_qualifies I obs (highest_tp a) b2" and b2le: "b2 \<le> seq a"
      using qual_band_in_range[OF wfobs] b2mem by (auto simp: in_range_def)
    have tq: "tp_qualifies I obs (highest_tp a) (highest_out a)"
      using hoa b2le b2q by simp
    have bouteq: "{lowest_out b..highest_out b} =
        {i. \<exists>j. (v,i,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp b \<le> j \<and> j \<le> highest_tp b
                \<and> tp_qualifies I obs j i}"
      using wfb by (simp add: wf_Sat_def)
    have hoin: "highest_out a \<in> {lowest_out b..highest_out b}"
      unfolding bouteq using seqmem tq tlbh tabh by fast
    have "lowest_out a \<le> highest_out b \<and> lowest_out b \<le> highest_out a + 1"
      using hoin loahoa by auto
    thus "is_connected Temporal.Past a b"
      using is_connected_eq_output_overlap[OF wfa wfb] by simp
  qed
  from reg have r1: "lowest_tp s2 \<le> highest_tp s1" and r2: "lowest_tp s1 \<le> highest_tp s2" by auto
  show ?thesis
  proof (cases "highest_tp s1 \<le> highest_tp s2")
    case True
    from key[OF wf1 wf2 eok1 True r1] show ?thesis by simp
  next
    case False
    hence "highest_tp s2 \<le> highest_tp s1" by simp
    from key[OF wf2 wf1 eok2 this r2] show ?thesis by simp
  qed
qed

lemma chain_cluster_wf:
  assumes wfobs: "wf_obs_seq obs"
  shows "cl \<noteq> [] \<Longrightarrow>
         (\<forall>x\<in>set cl. wf_Sat Temporal.Past proj I obs ooov\<alpha> B v x) \<Longrightarrow>
         sorted_wrt (\<lambda>a b. highest_tp a < lowest_tp b) cl \<Longrightarrow>
         (\<forall>i. 0 < i \<longrightarrow> i < length cl \<longrightarrow>
            (\<exists>j. j < i \<and> (is_connected Temporal.Past (cl!i) (cl!j) \<or> is_connected Temporal.Past (cl!j) (cl!i)))) \<Longrightarrow>
         (\<forall>j q. lowest_tp (hd cl) \<le> j \<longrightarrow> j \<le> highest_tp (last cl) \<longrightarrow> (v,q,j) \<in> SEQ proj ooov\<alpha> B
                \<longrightarrow> tp_qualifies I obs j q
                \<longrightarrow> (\<exists>e\<in>set cl. lowest_tp e \<le> j \<and> j \<le> highest_tp e)) \<Longrightarrow>
         wf_Sat Temporal.Past proj I obs ooov\<alpha> B v (fst (chain_merge Temporal.Past (hd cl) (tl cl) acc))"
proof (induction cl arbitrary: acc rule: rev_induct)
  case Nil thus ?case by simp
next
  case (snoc x xs)
  show ?case
  proof (cases "xs = []")
    case True
    have "wf_Sat Temporal.Past proj I obs ooov\<alpha> B v x" using snoc.prems(2) by simp
    thus ?thesis using True by simp
  next
    case False
    let ?cc = "fst (chain_merge Temporal.Past (hd xs) (tl xs) acc)"
    have xs_cons: "xs = hd xs # tl xs" using False by simp
    have wf_all: "\<forall>y\<in>set (xs @ [x]). wf_Sat Temporal.Past proj I obs ooov\<alpha> B v y" using snoc.prems(2) .
    have wf_x: "wf_Sat Temporal.Past proj I obs ooov\<alpha> B v x" using wf_all by simp
    have wf_xs: "\<forall>y\<in>set xs. wf_Sat Temporal.Past proj I obs ooov\<alpha> B v y" using wf_all by auto
    have srt_full: "sorted_wrt (\<lambda>a b. highest_tp a < lowest_tp b) (xs @ [x])" using snoc.prems(3) .
    have srt_xs: "sorted_wrt (\<lambda>a b. highest_tp a < lowest_tp b) xs" using srt_full by (simp add: sorted_wrt_append)
    have x_after: "\<forall>y\<in>set xs. highest_tp y < lowest_tp x" using srt_full by (auto simp: sorted_wrt_append)
    have bnd: "\<forall>y\<in>set (xs @ [x]). lowest_tp y \<le> highest_tp y \<and> lowest_tp y \<le> seq y \<and> lowest_out y \<le> highest_out y"
      using wf_all by (auto simp: wf_Sat_def wf_Sat_pre_def)
    have hd_before: "\<forall>e\<in>set (tl xs). highest_tp (hd xs) < lowest_tp e"
      using srt_xs xs_cons by (metis sorted_wrt.simps(2))
    have hd_bnd: "lowest_tp (hd xs) \<le> highest_tp (hd xs)" using bnd xs_cons by (metis list.set_intros(1) Un_iff set_append)
    (* hull-field facts for the merged prefix cc *)
    have cc_lt: "lowest_tp ?cc = fold min (map lowest_tp (tl xs)) (lowest_tp (hd xs))" by (rule chain_merge_lowest_tp)
    have cc_ht: "highest_tp ?cc = fold max (map highest_tp (tl xs)) (highest_tp (hd xs))" by (rule chain_merge_highest_tp)
    have lt_cc_ge: "lowest_tp (hd xs) \<le> lowest_tp ?cc"
      unfolding cc_lt le_fold_min_iff using hd_before hd_bnd by fastforce
    have xbnd: "lowest_tp x \<le> highest_tp x" using bnd by simp
    have all_le: "\<forall>e\<in>set xs. highest_tp e \<le> highest_tp x"
    proof
      fix e assume "e \<in> set xs"
      hence "highest_tp e < lowest_tp x" using x_after by simp
      thus "highest_tp e \<le> highest_tp x" using xbnd by linarith
    qed
    have ht_cc_le_x: "highest_tp ?cc \<le> highest_tp x"
    proof -
      have a: "highest_tp (hd xs) \<le> highest_tp x" using all_le by (metis xs_cons list.set_intros(1))
      have b: "\<forall>l\<in>set (map highest_tp (tl xs)). l \<le> highest_tp x"
      proof
        fix l assume "l \<in> set (map highest_tp (tl xs))"
        then obtain e where e: "e \<in> set (tl xs)" "l = highest_tp e" by auto
        hence "e \<in> set xs" using xs_cons by (metis list.set_intros(2))
        thus "l \<le> highest_tp x" using all_le e(2) by auto
      qed
      show ?thesis unfolding cc_ht fold_max_le_iff using a b by blast
    qed
    (* IH for the prefix *)
    have conn_xs: "\<forall>i. 0 < i \<longrightarrow> i < length xs \<longrightarrow>
            (\<exists>j. j < i \<and> (is_connected Temporal.Past (xs!i) (xs!j) \<or> is_connected Temporal.Past (xs!j) (xs!i)))"
    proof (intro allI impI)
      fix i assume i0: "0 < i" and il: "i < length xs"
      hence "i < length (xs @ [x])" by simp
      from snoc.prems(4) i0 this obtain j where ji: "j < i"
          and jc: "is_connected Temporal.Past ((xs@[x])!i) ((xs@[x])!j) \<or> is_connected Temporal.Past ((xs@[x])!j) ((xs@[x])!i)" by blast
      have "(xs@[x])!i = xs!i" using il by (simp add: nth_append)
      moreover have "(xs@[x])!j = xs!j" using ji il by (simp add: nth_append)
      ultimately show "\<exists>j. j < i \<and> (is_connected Temporal.Past (xs!i) (xs!j) \<or> is_connected Temporal.Past (xs!j) (xs!i))"
        using ji jc by auto
    qed
    have cover_xs: "\<forall>j q. lowest_tp (hd xs) \<le> j \<longrightarrow> j \<le> highest_tp (last xs) \<longrightarrow> (v,q,j) \<in> SEQ proj ooov\<alpha> B
            \<longrightarrow> tp_qualifies I obs j q \<longrightarrow> (\<exists>e\<in>set xs. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    proof (intro allI impI)
      fix j q assume L: "lowest_tp (hd xs) \<le> j" and U: "j \<le> highest_tp (last xs)"
                 and S: "(v,q,j) \<in> SEQ proj ooov\<alpha> B" and R: "tp_qualifies I obs j q"
      have lasth: "highest_tp (last xs) < lowest_tp x" using x_after False by simp
      have "lowest_tp (hd (xs@[x])) \<le> j" using L False by simp
      moreover have "j \<le> highest_tp (last (xs@[x]))" using U lasth bnd by auto
      ultimately obtain e where ein: "e\<in>set (xs@[x])" and e1: "lowest_tp e \<le> j" and e2: "j \<le> highest_tp e"
        using snoc.prems(5) S R by blast
      have "e \<noteq> x" using e1 U lasth by (cases "e = x") auto
      thus "\<exists>e\<in>set xs. lowest_tp e \<le> j \<and> j \<le> highest_tp e" using ein e1 e2 by auto
    qed
    have cc_wf: "wf_Sat Temporal.Past proj I obs ooov\<alpha> B v ?cc"
      using snoc.IH[OF False wf_xs srt_xs conn_xs cover_xs] .
    (* x connects to some cluster element y, hence to cc *)
    have x_conn: "\<exists>y\<in>set xs. is_connected Temporal.Past x y \<or> is_connected Temporal.Past y x"
    proof -
      have l0: "0 < length xs" using False by auto
      have ll: "length xs < length (xs@[x])" by simp
      from snoc.prems(4) l0 ll obtain j where jl: "j < length xs"
          and jc: "is_connected Temporal.Past ((xs@[x])!length xs) ((xs@[x])!j) \<or> is_connected Temporal.Past ((xs@[x])!j) ((xs@[x])!length xs)" by blast
      have "(xs@[x])!length xs = x" by (simp add: nth_append)
      moreover have "(xs@[x])!j = xs!j" using jl by (simp add: nth_append)
      ultimately have "is_connected Temporal.Past x (xs!j) \<or> is_connected Temporal.Past (xs!j) x" using jc by auto
      moreover have "xs!j \<in> set xs" using jl by auto
      ultimately show ?thesis by auto
    qed
    then obtain y where y_in: "y \<in> set xs" and y_conn: "is_connected Temporal.Past x y \<or> is_connected Temporal.Past y x" by auto
    have y_in': "y \<in> insert (hd xs) (set (tl xs))" using y_in xs_cons by (metis list.simps(15))
    from chain_merge_contains[OF y_in']
    have CCy: "lowest_tp ?cc \<le> lowest_tp y" "seq y \<le> seq ?cc" "lowest_out ?cc \<le> lowest_out y" "highest_out y \<le> highest_out ?cc" by auto
    have y_bnd: "lowest_tp y \<le> seq y" "lowest_out y \<le> highest_out y" using y_in wf_xs by (auto simp: wf_Sat_def wf_Sat_pre_def)
    have cc_conn: "is_connected Temporal.Past ?cc x \<or> is_connected Temporal.Past x ?cc"
      using y_conn
    proof
      assume "is_connected Temporal.Past x y"
      from is_connected_mono_snd[OF this y_bnd(1) y_bnd(2) CCy(1) CCy(2) CCy(3) CCy(4)] show ?thesis by simp
    next
      assume "is_connected Temporal.Past y x"
      from is_connected_mono[OF this y_bnd(1) y_bnd(2) CCy(1) CCy(2) CCy(3) CCy(4)] show ?thesis by simp
    qed
    (* coverage for the 1-element star (cc, [x]) *)
    have cover_step: "\<forall>j q. fold min (map lowest_tp [x]) (lowest_tp ?cc) \<le> j
            \<and> j \<le> fold max (map highest_tp [x]) (highest_tp ?cc)
            \<and> (v,q,j) \<in> SEQ proj ooov\<alpha> B \<and> tp_qualifies I obs j q
          \<longrightarrow> (\<exists>e\<in>insert ?cc (set [x]). lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    proof (intro allI impI)
      fix j q assume H: "fold min (map lowest_tp [x]) (lowest_tp ?cc) \<le> j
            \<and> j \<le> fold max (map highest_tp [x]) (highest_tp ?cc)
            \<and> (v,q,j) \<in> SEQ proj ooov\<alpha> B \<and> tp_qualifies I obs j q"
      have jlo: "min (lowest_tp x) (lowest_tp ?cc) \<le> j" using H by simp
      have jhi: "j \<le> max (highest_tp x) (highest_tp ?cc)" using H by simp
      have Sj: "(v,q,j) \<in> SEQ proj ooov\<alpha> B" using H by simp
      have Rj: "tp_qualifies I obs j q" using H by simp
      have hdcl: "lowest_tp (hd (xs@[x])) = lowest_tp (hd xs)" using False by simp
      have lastcl: "highest_tp (last (xs@[x])) = highest_tp x" by simp
      have ltx: "lowest_tp (hd xs) \<le> lowest_tp x"
      proof -
        have "highest_tp (hd xs) < lowest_tp x" using x_after xs_cons by (metis list.set_intros(1))
        thus ?thesis using hd_bnd by linarith
      qed
      have "lowest_tp (hd xs) \<le> min (lowest_tp x) (lowest_tp ?cc)" using ltx lt_cc_ge by simp
      hence jL: "lowest_tp (hd (xs@[x])) \<le> j" using jlo hdcl by linarith
      have jU: "j \<le> highest_tp (last (xs@[x]))" using jhi ht_cc_le_x lastcl by (simp add: max_absorb1)
      from jL jU obtain e where ein: "e\<in>set (xs@[x])" and e1: "lowest_tp e \<le> j" and e2: "j \<le> highest_tp e"
        using snoc.prems(5) Sj Rj by blast
      from ein have "e = x \<or> e \<in> set xs" by auto
      thus "\<exists>e\<in>insert ?cc (set [x]). lowest_tp e \<le> j \<and> j \<le> highest_tp e"
      proof
        assume "e = x" thus ?thesis using e1 e2 by auto
      next
        assume exs: "e \<in> set xs"
        hence ein': "e \<in> insert (hd xs) (set (tl xs))" using xs_cons by (metis list.simps(15))
        from chain_merge_contains[OF ein'] have "lowest_tp ?cc \<le> lowest_tp e" by simp
        hence cc1: "lowest_tp ?cc \<le> j" using e1 by simp
        have "highest_tp e \<le> highest_tp ?cc"
        proof -
          from exs xs_cons have "e = hd xs \<or> e \<in> set (tl xs)" by (metis set_ConsD)
          thus ?thesis
          proof
            assume "e = hd xs"
            thus ?thesis unfolding cc_ht using fold_max_ge_base[of "highest_tp (hd xs)" "map highest_tp (tl xs)"] by simp
          next
            assume "e \<in> set (tl xs)"
            thus ?thesis unfolding cc_ht using fold_max_ge_elem[of e "tl xs" highest_tp "highest_tp (hd xs)"] by simp
          qed
        qed
        hence cc2: "j \<le> highest_tp ?cc" using e2 by simp
        from cc1 cc2 show ?thesis by auto
      qed
    qed
    have wf_step: "wf_Sat Temporal.Past proj I obs ooov\<alpha> B v (fst (chain_merge Temporal.Past ?cc [x] acc))"
      by (rule chain_merge_wf_cov[OF cc_wf _ _ cover_step wfobs]) (use wf_x cc_conn in auto)
    have goal_eq: "fst (chain_merge Temporal.Past (hd (xs@[x])) (tl (xs@[x])) acc)
                 = fst (chain_merge Temporal.Past ?cc [x] acc)"
    proof -
      have "tl (xs @ [x]) = tl xs @ [x]" using False by (cases xs) auto
      hence "fst (chain_merge Temporal.Past (hd (xs@[x])) (tl (xs@[x])) acc)
           = fst (chain_merge Temporal.Past (hd xs) (tl xs @ [x]) acc)" using False by simp
      also have "... = fst (chain_merge Temporal.Past ?cc [x] acc)"
        using chain_merge_assoc[of "hd xs" "tl xs" acc "[x]" acc acc] by simp
      finally show ?thesis .
    qed
    show ?thesis using wf_step goal_eq by simp
  qed
qed

text \<open>A tp-contained Sat's output window nests inside its container's, directly from clause 11: the
  container's output is the union over j\<in>[lt,ht] of the in-range SEQ-images, and [lt_x,ht_x]\<subseteq>[lt_e,ht_e],
  so the contained Sat's output (the narrower-j slice) is a subset, hence [lo_x,ho_x]\<subseteq>[lo_e,ho_e].  This is
  the output half of "nested elements are inert" — a contained element shifts no Min lo / Max ho of a set_merge.\<close>
lemma nested_output_dom:
  assumes wfe: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v e"
      and wfx: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      and lec: "lowest_tp e \<le> lowest_tp x"
      and hec: "highest_tp x \<le> highest_tp e"
  shows "lowest_out e \<le> lowest_out x \<and> highest_out x \<le> highest_out e"
proof -
  have eset: "{lowest_out e .. highest_out e} =
        {i. \<exists>j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp e \<le> j \<and> j \<le> highest_tp e
                \<and> tp_qualifies I obs j i}"
    using wfe by (simp add: wf_Sat_Past_unfold)
  have xset: "{lowest_out x .. highest_out x} =
        {i. \<exists>j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp x \<le> j \<and> j \<le> highest_tp x
                \<and> tp_qualifies I obs j i}"
    using wfx by (simp add: wf_Sat_Past_unfold)
  have sub: "{lowest_out x .. highest_out x} \<subseteq> {lowest_out e .. highest_out e}"
    unfolding eset xset using lec hec by force
  have ne: "lowest_out x \<le> highest_out x" using wfx by (simp add: wf_Sat_Past_unfold)
  have h1: "lowest_out x \<in> {lowest_out x .. highest_out x}" using ne by simp
  have h2: "highest_out x \<in> {lowest_out x .. highest_out x}" using ne by simp
  from subsetD[OF sub h1] subsetD[OF sub h2] show ?thesis by simp
qed

text \<open>Bumping a wf Sat's seq upward, when the extended reach {ht+1..s'} is all \<alpha>, preserves wf_Sat:
  seq enters only the reach-region clause and the ho\<le>seq bound — clause 11 and region_subsumes are
  seq-free (region_subsumes_def mentions only lt/ht/lo/ho).  This is the seq half of "nested elements are
  inert": a contained element can only raise Max seq of a set_merge, and the raised reach is \<alpha> by that
  element's own reach (its ht \<le> the merge's ht).\<close>
lemma wf_Sat_seq_bump:
  assumes wf: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      and ge: "seq s \<le> s'"
      and reach: "\<forall>k\<in>{highest_tp s + 1 .. s'}. (proj v, k) \<in> ooov\<alpha>"
  shows "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (Sat (lowest_tp s) (highest_tp s) s' (lowest_out s) (highest_out s))"
proof -
  have W: "lowest_tp s \<le> highest_tp s" "lowest_out s \<le> highest_out s"
          "lowest_tp s \<le> seq s" "lowest_tp s \<le> lowest_out s"
          "highest_tp s \<le> highest_out s" "highest_out s \<le> seq s"
          "(v, lowest_tp s) \<in> ooov\<beta>" "(v, highest_tp s) \<in> ooov\<beta>"
          "\<forall>i\<in>{lowest_tp s + 1 .. highest_tp s - 1}. (proj v, i) \<in> ooov\<alpha> \<or> (v, i) \<in> ooov\<beta>"
          "{lowest_out s .. highest_out s} = {i. \<exists>j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j i}"
          "region_subsumes proj I obs ooov\<alpha> v s"
    using wf by (simp_all add: wf_Sat_Past_unfold)
  have b1: "lowest_tp s \<le> s'" using W(3) ge by linarith
  have b2: "highest_out s \<le> s'" using W(6) ge by linarith
  show ?thesis
    unfolding wf_Sat_Past_unfold Sat.sel
    using W b1 b2 reach by (simp add: region_subsumes_def)
qed

text \<open>Endpoint C1 (per cluster): the set_merge of a cluster S that is finite, nonempty, output-convex,
  all-wf+eok, with pairwise tp-disjoint elements, and COVERED (within its tp-span every in-range
  SEQ-firing sits in one of its elements) is itself wf_Sat.  List the cluster tp-sorted
  (tpdisj_finite_sorted_list), get index-connectivity from convexity (convex_sorted_imp_index_connected),
  apply chain_cluster_wf, and rewrite chain_merge to set_merge (chain_merge_eq_set_merge).  The COVER's
  Min/Max bounds dominate chain_cluster_wf's hd/last bounds (hd,last are in S), so no extreme-equality is needed.\<close>
lemma cl_inv_cluster_set_merge_wf:
  assumes wfobs: "wf_obs_seq obs"
      and fin: "finite S" and ne: "S \<noteq> {}"
      and conv: "output_convex S"
      and wfeok: "\<forall>x\<in>S. wf_Sat Temporal.Past proj I obs ooov\<alpha> B v x \<and> sat_endpoints_ok I obs x"
      and tpdisj: "\<forall>a\<in>S. \<forall>b\<in>S. a \<noteq> b \<longrightarrow> highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a"
      and cover: "\<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v,q,j) \<in> SEQ proj ooov\<alpha> B
                        \<longrightarrow> tp_qualifies I obs j q \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
  shows "wf_Sat Temporal.Past proj I obs ooov\<alpha> B v (set_merge S)"
proof -
  have bnd: "\<forall>a\<in>S. lowest_tp a \<le> highest_tp a" using wfeok by (auto simp: wf_Sat_Past_unfold)
  obtain cl where setcl: "set cl = S" and distcl: "distinct cl"
    and srt: "sorted_wrt (\<lambda>a b. highest_tp a < lowest_tp b) cl"
    using tpdisj_finite_sorted_list[OF fin tpdisj bnd] by blast
  have clne: "cl \<noteq> []" using setcl ne by auto
  have wfeok_cl: "\<forall>x\<in>set cl. wf_Sat Temporal.Past proj I obs ooov\<alpha> B v x \<and> sat_endpoints_ok I obs x"
    using wfeok setcl by simp
  have wf_cl: "\<forall>x\<in>set cl. wf_Sat Temporal.Past proj I obs ooov\<alpha> B v x" using wfeok_cl by simp
  have conv_cl: "output_convex (set cl)" using conv setcl by simp
  have idx: "\<forall>i. 0 < i \<longrightarrow> i < length cl \<longrightarrow> (\<exists>j. j < i \<and> (is_connected Temporal.Past (cl!i) (cl!j) \<or> is_connected Temporal.Past (cl!j) (cl!i)))"
    by (rule convex_sorted_imp_index_connected[OF wfobs srt wfeok_cl conv_cl])
  have hdin: "hd cl \<in> S" using clne setcl by (metis hd_in_set)
  have lastin: "last cl \<in> S" using clne setcl by (metis last_in_set)
  have cover': "\<forall>j q. lowest_tp (hd cl) \<le> j \<longrightarrow> j \<le> highest_tp (last cl) \<longrightarrow> (v,q,j) \<in> SEQ proj ooov\<alpha> B
                      \<longrightarrow> tp_qualifies I obs j q \<longrightarrow> (\<exists>e\<in>set cl. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
  proof (intro allI impI)
    fix j q assume a1: "lowest_tp (hd cl) \<le> j" and a2: "j \<le> highest_tp (last cl)"
       and a3: "(v,q,j) \<in> SEQ proj ooov\<alpha> B" and a4: "tp_qualifies I obs j q"
    have "Min (lowest_tp ` S) \<le> lowest_tp (hd cl)" using hdin fin by simp
    hence b1: "Min (lowest_tp ` S) \<le> j" using a1 by linarith
    have "highest_tp (last cl) \<le> Max (highest_tp ` S)" using lastin fin by simp
    hence b2: "j \<le> Max (highest_tp ` S)" using a2 by linarith
    have "\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e" using cover b1 b2 a3 a4 by blast
    thus "\<exists>e\<in>set cl. lowest_tp e \<le> j \<and> j \<le> highest_tp e" using setcl by simp
  qed
  have w: "wf_Sat Temporal.Past proj I obs ooov\<alpha> B v (fst (chain_merge Temporal.Past (hd cl) (tl cl) []))"
    by (rule chain_cluster_wf[OF wfobs clne wf_cl srt idx cover'])
  have eq: "fst (chain_merge Temporal.Past (hd cl) (tl cl) []) = set_merge S"
    using clne setcl by (metis chain_merge_eq_set_merge list.exhaust_sel)
  show ?thesis using w eq by simp
qed

lemma set_merge_wf_general:
  assumes wfobs: "wf_obs_seq obs"
  shows "finite S \<Longrightarrow> S \<noteq> {} \<Longrightarrow> output_convex S \<Longrightarrow>
         (\<forall>x\<in>S. wf_Sat Temporal.Past proj I obs ooov\<alpha> B v x \<and> sat_endpoints_ok I obs x) \<Longrightarrow>
         (\<forall>a\<in>S. \<forall>b\<in>S. highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
              \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
              \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)) \<Longrightarrow>
         (\<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v,q,j) \<in> SEQ proj ooov\<alpha> B
                \<longrightarrow> tp_qualifies I obs j q \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e)) \<Longrightarrow>
         wf_Sat Temporal.Past proj I obs ooov\<alpha> B v (set_merge S)"
proof (induct S rule: measure_induct_rule[where f = card])
  case (less S)
  note fin = less.prems(1) and ne = less.prems(2) and conv = less.prems(3)
   and wfeok = less.prems(4) and nopart = less.prems(5) and cover = less.prems(6)
  show ?case
  proof (cases "\<exists>x\<in>S. \<exists>e\<in>S. e \<noteq> x \<and> lowest_tp e \<le> lowest_tp x \<and> highest_tp x \<le> highest_tp e")
    case False
    have tpdisj: "\<forall>a\<in>S. \<forall>b\<in>S. a \<noteq> b \<longrightarrow> highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a"
    proof (intro ballI impI)
      fix a b assume a: "a\<in>S" and b: "b\<in>S" and ab: "a\<noteq>b"
      have n1: "\<not>(lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)" using False a b ab by blast
      have n2: "\<not>(lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)" using False a b ab by auto
      from nopart a b have "highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
              \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
              \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)" by blast
      thus "highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a" using n1 n2 by blast
    qed
    show ?thesis by (rule cl_inv_cluster_set_merge_wf[OF wfobs fin ne conv wfeok tpdisj cover])
  next
    case True
    then obtain x e where xS: "x\<in>S" and eS: "e\<in>S" and ex: "e\<noteq>x"
      and lec: "lowest_tp e \<le> lowest_tp x" and hec: "highest_tp x \<le> highest_tp e" by blast
    define S' where "S' = S - {x}"
    have eS': "e \<in> S'" using eS ex by (simp add: S'_def)
    have ne': "S' \<noteq> {}" using eS' by auto
    have fin': "finite S'" using fin by (simp add: S'_def)
    have cardlt: "card S' < card S" using card_Diff1_less[OF fin xS] by (simp add: S'_def)
    have Sins: "S = insert x S'" using xS by (auto simp: S'_def)
    have wfx: "wf_Sat Temporal.Past proj I obs ooov\<alpha> B v x" using wfeok xS by blast
    have wfe: "wf_Sat Temporal.Past proj I obs ooov\<alpha> B v e" using wfeok eS by blast
    have dom: "lowest_out e \<le> lowest_out x \<and> highest_out x \<le> highest_out e"
      by (rule nested_output_dom[OF wfe wfx lec hec])
    have wfeok': "\<forall>y\<in>S'. wf_Sat Temporal.Past proj I obs ooov\<alpha> B v y \<and> sat_endpoints_ok I obs y"
      using wfeok by (simp add: S'_def)
    have nopart': "\<forall>a\<in>S'. \<forall>b\<in>S'. highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
              \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
              \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)"
      using nopart by (simp add: S'_def)
    \<comment> \<open>x is inert (dominated by e \<in> S'): 4-field agreement S vs S'\<close>
    have dlo: "lowest_out e \<le> lowest_out x" and dho: "highest_out x \<le> highest_out e" using dom by auto
    have blt: "Min (lowest_tp ` S) = Min (lowest_tp ` S')"
    proof -
      have "Min (lowest_tp ` S') \<le> lowest_tp x"
        using eS' fin' lec by (meson Min_le finite_imageI imageI le_trans)
      thus ?thesis using Sins fin' ne' by simp
    qed
    have bht: "Max (highest_tp ` S) = Max (highest_tp ` S')"
    proof -
      have "highest_tp x \<le> Max (highest_tp ` S')"
        using eS' fin' hec by (meson Max_ge finite_imageI imageI le_trans)
      thus ?thesis using Sins fin' ne' by simp
    qed
    have blo: "Min (lowest_out ` S) = Min (lowest_out ` S')"
    proof -
      have "Min (lowest_out ` S') \<le> lowest_out x"
        using eS' fin' dlo by (meson Min_le finite_imageI imageI le_trans)
      thus ?thesis using Sins fin' ne' by simp
    qed
    have bho: "Max (highest_out ` S) = Max (highest_out ` S')"
    proof -
      have "highest_out x \<le> Max (highest_out ` S')"
        using eS' fin' dho by (meson Max_ge finite_imageI imageI le_trans)
      thus ?thesis using Sins fin' ne' by simp
    qed
    have conv': "output_convex S'"
      unfolding output_convex_def
    proof (intro allI impI)
      fix p assume p1: "Min (lowest_out ` S') \<le> p" and p2: "p \<le> Max (highest_out ` S')"
      have a: "Min (lowest_out ` S) \<le> p" using p1 blo by simp
      have b: "p \<le> Max (highest_out ` S)" using p2 bho by simp
      have "\<exists>e0\<in>S. lowest_out e0 \<le> p \<and> p \<le> highest_out e0"
        using conv a b by (auto simp: output_convex_def)
      then obtain e0 where e0S: "e0\<in>S" and e0p: "lowest_out e0 \<le> p \<and> p \<le> highest_out e0" by blast
      show "\<exists>e0\<in>S'. lowest_out e0 \<le> p \<and> p \<le> highest_out e0"
      proof (cases "e0 = x")
        case True
        have "lowest_out e \<le> p \<and> p \<le> highest_out e" using e0p dlo dho True by auto
        thus ?thesis using eS' by blast
      next
        case False thus ?thesis using e0S e0p by (auto simp: S'_def)
      qed
    qed
    have cover': "\<forall>j q. Min (lowest_tp ` S') \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S') \<longrightarrow> (v,q,j) \<in> SEQ proj ooov\<alpha> B
                  \<longrightarrow> tp_qualifies I obs j q \<longrightarrow> (\<exists>e\<in>S'. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    proof (intro allI impI)
      fix j q assume j1: "Min (lowest_tp ` S') \<le> j" and j2: "j \<le> Max (highest_tp ` S')"
         and sq: "(v,q,j) \<in> SEQ proj ooov\<alpha> B" and ir: "tp_qualifies I obs j q"
      have a: "Min (lowest_tp ` S) \<le> j" using j1 blt by simp
      have b: "j \<le> Max (highest_tp ` S)" using j2 bht by simp
      have "\<exists>e0\<in>S. lowest_tp e0 \<le> j \<and> j \<le> highest_tp e0" using cover a b sq ir by blast
      then obtain e0 where e0S: "e0\<in>S" and e0j: "lowest_tp e0 \<le> j \<and> j \<le> highest_tp e0" by blast
      show "\<exists>e\<in>S'. lowest_tp e \<le> j \<and> j \<le> highest_tp e"
      proof (cases "e0 = x")
        case True
        have "lowest_tp e \<le> j \<and> j \<le> highest_tp e" using e0j lec hec True by auto
        thus ?thesis using eS' by blast
      next
        case False thus ?thesis using e0S e0j by (auto simp: S'_def)
      qed
    qed
    have IH: "wf_Sat Temporal.Past proj I obs ooov\<alpha> B v (set_merge S')"
      by (rule less.hyps[OF cardlt fin' ne' conv' wfeok' nopart' cover'])
    \<comment> \<open>seq self-heals: bump set_merge S' up to Max seq ` S (achieved by some element whose ht \<le> Max ht)\<close>
    have ge: "seq (set_merge S') \<le> Max (seq ` S)"
    proof -
      have "seq ` S = insert (seq x) (seq ` S')" using Sins by simp
      hence "Max (seq ` S) = max (seq x) (Max (seq ` S'))" using fin' ne' by simp
      thus ?thesis by (simp add: set_merge_def)
    qed
    have reach: "\<forall>k\<in>{highest_tp (set_merge S') + 1 .. Max (seq ` S)}. (proj v, k) \<in> ooov\<alpha>"
    proof
      fix k assume kin: "k \<in> {highest_tp (set_merge S') + 1 .. Max (seq ` S)}"
      have maxin: "Max (seq ` S) \<in> seq ` S" using fin ne by (intro Max_in finite_imageI) auto
      then obtain es where esS: "es \<in> S" and esseq: "seq es = Max (seq ` S)" by auto
      have wfes: "wf_Sat Temporal.Past proj I obs ooov\<alpha> B v es" using wfeok esS by blast
      have htes: "highest_tp es \<le> Max (highest_tp ` S)" using esS fin by (meson Max_ge finite_imageI imageI)
      have htm: "highest_tp (set_merge S') = Max (highest_tp ` S)" using bht by (simp add: set_merge_def)
      have R: "\<forall>i\<in>{highest_tp es + 1 .. seq es}. (proj v, i) \<in> ooov\<alpha>" using wfes by (simp add: wf_Sat_Past_unfold)
      have "k \<in> {highest_tp es + 1 .. seq es}" using kin esseq htes htm by auto
      thus "(proj v, k) \<in> ooov\<alpha>" using R by blast
    qed
    have seqbump: "wf_Sat Temporal.Past proj I obs ooov\<alpha> B v
        (Sat (lowest_tp (set_merge S')) (highest_tp (set_merge S')) (Max (seq ` S))
             (lowest_out (set_merge S')) (highest_out (set_merge S')))"
      by (rule wf_Sat_seq_bump[OF IH ge reach])
    have eqmerge: "set_merge S = Sat (lowest_tp (set_merge S')) (highest_tp (set_merge S')) (Max (seq ` S))
             (lowest_out (set_merge S')) (highest_out (set_merge S'))"
      using blt bht blo bho by (simp add: set_merge_def set_merge_sel)
    show ?thesis using seqbump eqmerge by simp
  qed
qed

text \<open>eok analogue of set_merge_wf_general, with NO tp-disjointness and NO peel: chain_merge_endpoints
  needs only wf_Sat of the merge (which set_merge_wf_general supplies) + element-eok, and is sortedness-free
  (it works on the order-independent fold-fields), so the seq-bump that complicates eok under peeling is a
  non-issue — the ho=min b2 seq clause comes straight from wf_Sat of the merge (wf_Sat_imp_ho).\<close>
lemma set_merge_eok_general:
  assumes wfobs: "wf_obs_seq obs"
      and fin: "finite S" and ne: "S \<noteq> {}"
      and cc_wf: "wf_Sat Temporal.Past proj I obs ooov\<alpha> B v (set_merge S)"
      and eok: "\<forall>x\<in>S. sat_endpoints_ok I obs x"
  shows "sat_endpoints_ok I obs (set_merge S)"
proof -
  obtain cl where setcl: "set cl = S" and distcl: "distinct cl"
    using fin finite_distinct_list by blast
  have clne: "cl \<noteq> []" using setcl ne by auto
  have eq: "fst (chain_merge Temporal.Past (hd cl) (tl cl) []) = set_merge S"
    using clne setcl by (metis chain_merge_eq_set_merge list.exhaust_sel)
  have cc_wf': "wf_Sat Temporal.Past proj I obs ooov\<alpha> B v (fst (chain_merge Temporal.Past (hd cl) (tl cl) []))"
    using cc_wf eq by simp
  have eok_cl: "\<forall>e\<in>insert (hd cl) (set (tl cl)). sat_endpoints_ok I obs e"
  proof -
    have "insert (hd cl) (set (tl cl)) = set cl" using clne by (metis list.exhaust_sel list.simps(15))
    thus ?thesis using eok setcl by auto
  qed
  have "sat_endpoints_ok I obs (fst (chain_merge Temporal.Past (hd cl) (tl cl) []))"
    by (rule chain_merge_endpoints[OF wfobs cc_wf' eok_cl])
  thus ?thesis using eq by simp
qed

lemma cl_inv_endpoint_active_wf_gen:
  assumes wfobs: "wf_obs_seq obs"
      and inv: "cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css"
      and nopart_pts: "\<forall>a\<in>\<Union> (set Css). \<forall>b\<in>\<Union> (set Css). highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
              \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
              \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)"
      and cover: "\<forall>S\<in>set Css. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>
                        \<longrightarrow> tp_qualifies I obs j q \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
  shows "(\<forall>s\<in>set (map set_merge Css). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (map set_merge Css)
       \<and> \<not> overlap (map set_merge Css) Temporal.Past
       \<and> (\<forall>s\<in>set (map set_merge Css). sat_endpoints_ok I obs s)"
proof -
  have CV: "\<forall>S\<in>set Css. finite S \<and> S \<noteq> {} \<and> output_convex S
              \<and> (\<forall>x\<in>S. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok I obs x)"
    using inv by (simp add: cl_inv_def)
  have perS: "\<And>S. S \<in> set Css \<Longrightarrow> wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (set_merge S)
                                \<and> sat_endpoints_ok I obs (set_merge S)"
  proof -
    fix S assume S: "S \<in> set Css"
    have fin: "finite S" and ne: "S \<noteq> {}" and conv: "output_convex S"
      and we: "\<forall>x\<in>S. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok I obs x"
      using CV S by auto
    have Ssub: "S \<subseteq> \<Union> (set Css)" using S by auto
    have np: "\<forall>a\<in>S. \<forall>b\<in>S. highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
              \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
              \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)"
      using nopart_pts Ssub by blast
    have cov: "\<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>
                     \<longrightarrow> tp_qualifies I obs j q \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
      using cover S by auto
    have wfm: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (set_merge S)"
      by (rule set_merge_wf_general[OF wfobs fin ne conv we np cov])
    have eokS: "\<forall>x\<in>S. sat_endpoints_ok I obs x" using we by simp
    have "sat_endpoints_ok I obs (set_merge S)"
      by (rule set_merge_eok_general[OF wfobs fin ne wfm eokS])
    with wfm show "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (set_merge S) \<and> sat_endpoints_ok I obs (set_merge S)" ..
  qed
  have C1: "\<forall>s\<in>set (map set_merge Css). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using perS by auto
  have C6: "\<forall>s\<in>set (map set_merge Css). sat_endpoints_ok I obs s" using perS by auto
  have C2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (map set_merge Css)" by (rule cl_inv_imp_sorted[OF inv])
  have C4: "\<not> overlap (map set_merge Css) Temporal.Past" by (rule cl_inv_imp_noverlap[OF inv])
  show ?thesis using C1 C2 C4 C6 by blast
qed

lemma merge_block_region_sep:
  assumes wf_act:    "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      and sorted_tp: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
      and nov:       "\<not> overlap (active sats) Temporal.Past"
      and wf_new:    "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v new_sat"
      and wfobs:     "wf_obs_seq obs"
      and conn_ex:   "\<exists>s\<in>set (active sats). is_connected Temporal.Past new_sat s \<or> is_connected Temporal.Past s new_sat"
      and eok_new:   "sat_endpoints_ok I obs new_sat"
      and eok_act:   "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s"
  shows "(\<forall>x\<in>set (map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip (map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)) (active sats)))).
            highest_tp x < lowest_tp (fst (chain_merge Temporal.Past new_sat (map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip (map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)) (active sats))))) [])))
       \<and> (\<forall>y\<in>set (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip (map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)) (active sats))))).
            highest_tp (fst (chain_merge Temporal.Past new_sat (map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip (map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)) (active sats))))) [])) < lowest_tp y)"
proof -
  let ?conn = "map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)"
  let ?z = "zip ?conn (active sats)"
  let ?pre  = "map snd (takeWhile (\<lambda>(b,s). \<not>b) ?z)"
  let ?mid  = "map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))"
  let ?post = "map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))"
  let ?cc   = "fst (chain_merge Temporal.Past new_sat ?mid [])"
  have split: "?pre @ ?mid @ ?post = active sats"
    using active_split3[of ?conn "active sats"] by simp
  have active_eq: "active sats = ?pre @ ?mid @ ?post" using split by simp
  have seteq: "set (active sats) = set ?pre \<union> set ?mid \<union> set ?post"
    by (metis active_eq append.assoc set_append)
  have wf_pre: "\<forall>x\<in>set ?pre. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_act seteq by auto
  have wf_mid: "\<forall>x\<in>set ?mid. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_act seteq by auto
  have wf_post: "\<forall>x\<in>set ?post. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_act seteq by auto
  have sorted_out: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (active sats)"
    by (rule sorted_wrt_output_ordered[OF wf_act sorted_tp nov wfobs])
  have gap_out: "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) (active sats)"
    by (rule active_output_gap[OF wf_act sorted_tp nov wfobs])
  have mid_conn: "\<forall>m\<in>set ?mid. is_connected Temporal.Past new_sat m \<or> is_connected Temporal.Past m new_sat"
  proof
    fix m assume "m \<in> set ?mid"
    then obtain b where bm: "(b,m) \<in> set (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))" by auto
    from set_takeWhileD[OF bm] have bt: "b" and ind: "(b,m) \<in> set (dropWhile (\<lambda>(b,s). \<not>b) ?z)" by auto
    from ind set_dropWhile_subset have "(b,m) \<in> set ?z" by fast
    then have "b = (is_connected Temporal.Past new_sat m \<or> is_connected Temporal.Past m new_sat)" by (rule in_zip_map_self)
    with bt show "is_connected Temporal.Past new_sat m \<or> is_connected Temporal.Past m new_sat" by simp
  qed
  have mid_ne: "?mid \<noteq> []"
  proof (rule takeWhile_mid_ne)
    show "length ?conn = length (active sats)" by simp
    show "\<exists>b\<in>set ?conn. b" using conn_ex by auto
  qed
  have cc_lt: "lowest_tp ?cc = fold min (map lowest_tp ?mid) (lowest_tp new_sat)" by (rule chain_merge_lowest_tp)
  have cc_ht: "highest_tp ?cc = fold max (map highest_tp ?mid) (highest_tp new_sat)" by (rule chain_merge_highest_tp)
  have sorted_tp': "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (?pre @ ?mid @ ?post)" unfolding split by (rule sorted_tp)
  have sorted_out': "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (?pre @ ?mid @ ?post)" unfolding split by (rule sorted_out)
  have gap_out': "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) (?pre @ ?mid @ ?post)" unfolding split by (rule gap_out)
  have tp_pre_mid: "\<forall>x\<in>set ?pre. \<forall>m\<in>set ?mid. highest_tp x < lowest_tp m"
    using sorted_tp' by (auto simp: sorted_wrt_append)
  have tp_mid_post: "\<forall>m\<in>set ?mid. \<forall>y\<in>set ?post. highest_tp m < lowest_tp y"
    using sorted_tp' by (auto simp: sorted_wrt_append)
  have gap_pre_mid: "\<forall>x\<in>set ?pre. \<forall>m\<in>set ?mid. Suc (highest_out x) < lowest_out m"
    using gap_out' by (auto simp: sorted_wrt_append)
  have gap_mid_post: "\<forall>m\<in>set ?mid. \<forall>y\<in>set ?post. Suc (highest_out m) < lowest_out y"
    using gap_out' by (auto simp: sorted_wrt_append)
  have pre_nonconn: "\<forall>x\<in>set ?pre. \<not> (is_connected Temporal.Past new_sat x \<or> is_connected Temporal.Past x new_sat)"
  proof
    fix x assume "x \<in> set ?pre"
    then obtain b where bx: "(b,x) \<in> set (takeWhile (\<lambda>(b,s). \<not>b) ?z)" by auto
    from set_takeWhileD[OF bx] have bf: "\<not>b" and inz: "(b,x) \<in> set ?z" by auto
    from inz have "b = (is_connected Temporal.Past new_sat x \<or> is_connected Temporal.Past x new_sat)" by (rule in_zip_map_self)
    with bf show "\<not> (is_connected Temporal.Past new_sat x \<or> is_connected Temporal.Past x new_sat)" by simp
  qed
  have post_nonconn: "\<forall>y\<in>set ?post. \<not> (is_connected Temporal.Past new_sat y \<or> is_connected Temporal.Past y new_sat)"
  proof (cases "?post = []")
    case True show ?thesis by (simp add: True)
  next
    case False
    have Dne: "dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z) \<noteq> []" using False by auto
    obtain bh sh ys where dwc: "dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z) = (bh, sh) # ys"
      using Dne by (cases "dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z)") auto
    from dwc have "\<not> (\<lambda>(b::bool,s::Sat). b) (bh, sh)" by (metis (no_types, lifting) dropWhile_eq_Cons_conv)
    hence bhF: "\<not> bh" by simp
    have hd_in: "(bh, sh) \<in> set ?z"
    proof -
      have "(bh,sh) \<in> set (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))" using dwc by simp
      thus ?thesis using set_dropWhile_subset by (meson subset_iff)
    qed
    from hd_in have "bh = (is_connected Temporal.Past new_sat sh \<or> is_connected Temporal.Past sh new_sat)" by (rule in_zip_map_self)
    with bhF have ncb: "\<not> (is_connected Temporal.Past new_sat sh \<or> is_connected Temporal.Past sh new_sat)" by simp
    have post_cons: "?post = sh # map snd ys" using dwc by simp
    have lm_in: "last ?mid \<in> set ?mid" by (rule last_in_set[OF mid_ne])
    have ca: "is_connected Temporal.Past new_sat (last ?mid) \<or> is_connected Temporal.Past (last ?mid) new_sat"
      using mid_conn lm_in by blast
    have wf_lmpost: "\<forall>x\<in>set ((last ?mid) # ?post). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      using wf_mid wf_post lm_in by auto
    have sordM: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (?mid @ ?post)"
      using sorted_out' by (auto simp: sorted_wrt_append)
    have sord_lmpost: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) ((last ?mid) # ?post)"
    proof -
      from sordM have sP: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) ?post"
        and mp: "\<forall>m\<in>set ?mid. \<forall>y\<in>set ?post. highest_out m < lowest_out y" by (auto simp: sorted_wrt_append)
      have "\<forall>y\<in>set ?post. highest_out (last ?mid) < lowest_out y" using mp lm_in by blast
      with sP show ?thesis by simp
    qed
    have "\<forall>c\<in>set (sh # map snd ys). \<not> (is_connected Temporal.Past new_sat c \<or> is_connected Temporal.Past c new_sat)"
    proof (rule conn_false_stays_right)
      show "\<forall>x\<in>set ((last ?mid) # sh # map snd ys). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
        using wf_lmpost post_cons by simp
      show "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v new_sat" by (rule wf_new)
      show "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) ((last ?mid) # sh # map snd ys)"
        using sord_lmpost post_cons by simp
      show "is_connected Temporal.Past new_sat (last ?mid) \<or> is_connected Temporal.Past (last ?mid) new_sat" by (rule ca)
      show "\<not> (is_connected Temporal.Past new_sat sh \<or> is_connected Temporal.Past sh new_sat)" by (rule ncb)
    qed
    thus ?thesis using post_cons by simp
  qed
  have hd_in_mid: "hd ?mid \<in> set ?mid" by (rule hd_in_set[OF mid_ne])
  have last_in_mid: "last ?mid \<in> set ?mid" by (rule last_in_set[OF mid_ne])
  have cl_out: "\<forall>x\<in>set ?pre. highest_out x + 1 < lowest_out new_sat"
  proof
    fix x assume xpre: "x \<in> set ?pre"
    have wfx: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_pre xpre by blast
    have ncx: "\<not> (is_connected Temporal.Past new_sat x \<or> is_connected Temporal.Past x new_sat)" using pre_nonconn xpre by blast
    have wfm: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (hd ?mid)" using wf_mid hd_in_mid by blast
    have cm: "is_connected Temporal.Past new_sat (hd ?mid) \<or> is_connected Temporal.Past (hd ?mid) new_sat" using mid_conn hd_in_mid by blast
    have loxhox: "lowest_out x \<le> highest_out x" using wfx by (auto simp: wf_Sat_Past_unfold)
    from conn_band[OF wf_new wfm cm] have m_le: "lowest_out (hd ?mid) \<le> highest_out new_sat + 1" by blast
    have gxm: "Suc (highest_out x) < lowest_out (hd ?mid)" using gap_pre_mid xpre hd_in_mid by blast
    from nonconn_dichotomy[OF wf_new wfx ncx]
    have "highest_out x + 1 < lowest_out new_sat \<or> highest_out new_sat + 1 < lowest_out x" .
    moreover have "\<not> (highest_out new_sat + 1 < lowest_out x)" using loxhox m_le gxm by linarith
    ultimately show "highest_out x + 1 < lowest_out new_sat" by auto
  qed
  have cl_tp: "\<forall>x\<in>set ?pre. highest_tp x < lowest_tp new_sat"
  proof
    fix x assume xpre: "x \<in> set ?pre"
    have wfx: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_pre xpre by blast
    have xact: "x \<in> set (active sats)" using xpre seteq by blast
    have "highest_out x + 1 < lowest_out new_sat" using cl_out xpre by blast
    hence outx: "highest_out x < lowest_out new_sat" by linarith
    have eokx: "sat_endpoints_ok I obs x" using eok_act xact by blast
    have disjx: "highest_tp x < lowest_tp new_sat \<or> highest_tp new_sat < lowest_tp x"
      using wf_Sat_region_overlap_imp_connected[OF wf_new wfx eok_new eokx] pre_nonconn xpre wfobs by blast
    show "highest_tp x < lowest_tp new_sat"
      by (rule wf_Sat_output_region_order[OF wfx wf_new wfobs disjx outx])
  qed
  have cr_out: "\<forall>y\<in>set ?post. highest_out new_sat + 1 < lowest_out y"
  proof
    fix y assume ypost: "y \<in> set ?post"
    have wfy: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v y" using wf_post ypost by blast
    have ncy: "\<not> (is_connected Temporal.Past new_sat y \<or> is_connected Temporal.Past y new_sat)" using post_nonconn ypost by blast
    have wfm: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (last ?mid)" using wf_mid last_in_mid by blast
    have cm: "is_connected Temporal.Past new_sat (last ?mid) \<or> is_connected Temporal.Past (last ?mid) new_sat" using mid_conn last_in_mid by blast
    have loyhoy: "lowest_out y \<le> highest_out y" using wfy by (auto simp: wf_Sat_Past_unfold)
    from conn_band[OF wf_new wfm cm] have m_le: "lowest_out new_sat \<le> highest_out (last ?mid) + 1" by blast
    have gmy: "Suc (highest_out (last ?mid)) < lowest_out y" using gap_mid_post last_in_mid ypost by blast
    from nonconn_dichotomy[OF wf_new wfy ncy]
    have "highest_out y + 1 < lowest_out new_sat \<or> highest_out new_sat + 1 < lowest_out y" .
    moreover have "\<not> (highest_out y + 1 < lowest_out new_sat)" using loyhoy m_le gmy by linarith
    ultimately show "highest_out new_sat + 1 < lowest_out y" by blast
  qed
  have cr_tp: "\<forall>y\<in>set ?post. highest_tp new_sat < lowest_tp y"
  proof
    fix y assume ypost: "y \<in> set ?post"
    have wfy: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v y" using wf_post ypost by blast
    have yact: "y \<in> set (active sats)" using ypost seteq by blast
    have "highest_out new_sat + 1 < lowest_out y" using cr_out ypost by blast
    hence outy: "highest_out new_sat < lowest_out y" by linarith
    have eoky: "sat_endpoints_ok I obs y" using eok_act yact by blast
    have disjy: "highest_tp new_sat < lowest_tp y \<or> highest_tp y < lowest_tp new_sat"
      using wf_Sat_region_overlap_imp_connected[OF wf_new wfy eok_new eoky] post_nonconn ypost wfobs by blast
    show "highest_tp new_sat < lowest_tp y"
      by (rule wf_Sat_output_region_order[OF wf_new wfy wfobs disjy outy])
  qed
  have pre_cc: "\<forall>x\<in>set ?pre. highest_tp x < lowest_tp ?cc"
  proof
    fix x assume xpre: "x \<in> set ?pre"
    have "highest_tp x < lowest_tp new_sat" using cl_tp xpre by blast
    moreover have "\<forall>z\<in>set (map lowest_tp ?mid). highest_tp x < z" using tp_pre_mid xpre by auto
    ultimately have "highest_tp x < fold min (map lowest_tp ?mid) (lowest_tp new_sat)" by (simp add: less_fold_min_iff)
    thus "highest_tp x < lowest_tp ?cc" using cc_lt by simp
  qed
  have cc_post: "\<forall>y\<in>set ?post. highest_tp ?cc < lowest_tp y"
  proof
    fix y assume ypost: "y \<in> set ?post"
    have "highest_tp new_sat < lowest_tp y" using cr_tp ypost by blast
    moreover have "\<forall>z\<in>set (map highest_tp ?mid). z < lowest_tp y" using tp_mid_post ypost by auto
    ultimately have "fold max (map highest_tp ?mid) (highest_tp new_sat) < lowest_tp y" by (simp add: fold_max_less_iff)
    thus "highest_tp ?cc < lowest_tp y" using cc_ht by simp
  qed
  from pre_cc cc_post show ?thesis by blast
qed
lemma wf_Sats_insert_into_active_merge_struct:
  assumes wf_act:    "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      and sorted_tp: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
      and nov:       "\<not> overlap (active sats) Temporal.Past"
      and cc_wf:     "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v
                        (fst (chain_merge Temporal.Past new_sat
                           (map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b)
                              (zip (map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)) (active sats))))) []))"
      and wf_new:    "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v new_sat"
      and wfobs:     "wf_obs_seq obs"
      and conn_ex:   "\<exists>s\<in>set (active sats). is_connected Temporal.Past new_sat s \<or> is_connected Temporal.Past s new_sat"
      and eok_new:   "sat_endpoints_ok I obs new_sat"
      and eok_act:   "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s"
  shows "(\<forall>s\<in>set (fst (merge_sat_into_active Temporal.Past new_sat (map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)) (active sats))). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (merge_sat_into_active Temporal.Past new_sat (map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)) (active sats)))
       \<and> \<not> overlap (fst (merge_sat_into_active Temporal.Past new_sat (map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)) (active sats))) Temporal.Past"
proof -
  let ?conn = "map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)"
  let ?z = "zip ?conn (active sats)"
  let ?pre  = "map snd (takeWhile (\<lambda>(b,s). \<not>b) ?z)"
  let ?mid  = "map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))"
  let ?post = "map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))"
  let ?cc   = "fst (chain_merge Temporal.Past new_sat ?mid [])"
  have meq: "fst (merge_sat_into_active Temporal.Past new_sat ?conn (active sats)) = ?pre @ [?cc] @ ?post"
    by (simp add: merge_sat_into_active_def Let_def split: prod.split)
  have split: "?pre @ ?mid @ ?post = active sats"
    using active_split3[of ?conn "active sats"] by simp
  have active_eq: "active sats = ?pre @ ?mid @ ?post" using split by simp
  have seteq: "set (active sats) = set ?pre \<union> set ?mid \<union> set ?post"
    by (metis active_eq append.assoc set_append)
  have wf_pre: "\<forall>x\<in>set ?pre. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_act seteq by auto
  have wf_mid: "\<forall>x\<in>set ?mid. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_act seteq by auto
  have wf_post: "\<forall>x\<in>set ?post. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_act seteq by auto
  have c1: "\<forall>s\<in>set (?pre @ [?cc] @ ?post). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
    using wf_pre wf_post cc_wf by auto
  have sorted_out: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (active sats)"
    by (rule sorted_wrt_output_ordered[OF wf_act sorted_tp nov wfobs])
  have gap_out: "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) (active sats)"
    by (rule active_output_gap[OF wf_act sorted_tp nov wfobs])
  have mid_conn: "\<forall>m\<in>set ?mid. is_connected Temporal.Past new_sat m \<or> is_connected Temporal.Past m new_sat"
  proof
    fix m assume "m \<in> set ?mid"
    then obtain b where bm: "(b,m) \<in> set (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))" by auto
    from set_takeWhileD[OF bm] have bt: "b" and ind: "(b,m) \<in> set (dropWhile (\<lambda>(b,s). \<not>b) ?z)" by auto
    from ind set_dropWhile_subset have "(b,m) \<in> set ?z" by fast
    then have "b = (is_connected Temporal.Past new_sat m \<or> is_connected Temporal.Past m new_sat)" by (rule in_zip_map_self)
    with bt show "is_connected Temporal.Past new_sat m \<or> is_connected Temporal.Past m new_sat" by simp
  qed
  have mid_ne: "?mid \<noteq> []"
  proof (rule takeWhile_mid_ne)
    show "length ?conn = length (active sats)" by simp
    show "\<exists>b\<in>set ?conn. b" using conn_ex by auto
  qed
  have cc_lt: "lowest_tp ?cc = fold min (map lowest_tp ?mid) (lowest_tp new_sat)" by (rule chain_merge_lowest_tp)
  have cc_ht: "highest_tp ?cc = fold max (map highest_tp ?mid) (highest_tp new_sat)" by (rule chain_merge_highest_tp)
  have cc_lo: "lowest_out ?cc = fold min (map lowest_out ?mid) (lowest_out new_sat)" by (rule chain_merge_lowest_out)
  have cc_ho: "highest_out ?cc = fold max (map highest_out ?mid) (highest_out new_sat)" by (rule chain_merge_highest_out)
  have sorted_tp': "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (?pre @ ?mid @ ?post)" unfolding split by (rule sorted_tp)
  have sorted_out': "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (?pre @ ?mid @ ?post)" unfolding split by (rule sorted_out)
  have gap_out': "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) (?pre @ ?mid @ ?post)" unfolding split by (rule gap_out)
  have tp_pre_mid: "\<forall>x\<in>set ?pre. \<forall>m\<in>set ?mid. highest_tp x < lowest_tp m"
    using sorted_tp' by (auto simp: sorted_wrt_append)
  have tp_pre_post: "\<forall>x\<in>set ?pre. \<forall>y\<in>set ?post. highest_tp x < lowest_tp y"
    using sorted_tp' by (auto simp: sorted_wrt_append)
  have tp_mid_post: "\<forall>m\<in>set ?mid. \<forall>y\<in>set ?post. highest_tp m < lowest_tp y"
    using sorted_tp' by (auto simp: sorted_wrt_append)
  have gap_pre_mid: "\<forall>x\<in>set ?pre. \<forall>m\<in>set ?mid. Suc (highest_out x) < lowest_out m"
    using gap_out' by (auto simp: sorted_wrt_append)
  have gap_mid_post: "\<forall>m\<in>set ?mid. \<forall>y\<in>set ?post. Suc (highest_out m) < lowest_out y"
    using gap_out' by (auto simp: sorted_wrt_append)
  have pre_nonconn: "\<forall>x\<in>set ?pre. \<not> (is_connected Temporal.Past new_sat x \<or> is_connected Temporal.Past x new_sat)"
  proof
    fix x assume "x \<in> set ?pre"
    then obtain b where bx: "(b,x) \<in> set (takeWhile (\<lambda>(b,s). \<not>b) ?z)" by auto
    from set_takeWhileD[OF bx] have bf: "\<not>b" and inz: "(b,x) \<in> set ?z" by auto
    from inz have "b = (is_connected Temporal.Past new_sat x \<or> is_connected Temporal.Past x new_sat)" by (rule in_zip_map_self)
    with bf show "\<not> (is_connected Temporal.Past new_sat x \<or> is_connected Temporal.Past x new_sat)" by simp
  qed
  have post_nonconn: "\<forall>y\<in>set ?post. \<not> (is_connected Temporal.Past new_sat y \<or> is_connected Temporal.Past y new_sat)"
  proof (cases "?post = []")
    case True show ?thesis by (simp add: True)
  next
    case False
    have Dne: "dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z) \<noteq> []" using False by auto
    obtain bh sh ys where dwc: "dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z) = (bh, sh) # ys"
      using Dne by (cases "dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z)") auto
    from dwc have "\<not> (\<lambda>(b::bool,s::Sat). b) (bh, sh)" by (metis (no_types, lifting) dropWhile_eq_Cons_conv)
    hence bhF: "\<not> bh" by simp
    have hd_in: "(bh, sh) \<in> set ?z"
    proof -
      have "(bh,sh) \<in> set (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))" using dwc by simp
      thus ?thesis using set_dropWhile_subset by (meson subset_iff)
    qed
    from hd_in have "bh = (is_connected Temporal.Past new_sat sh \<or> is_connected Temporal.Past sh new_sat)" by (rule in_zip_map_self)
    with bhF have ncb: "\<not> (is_connected Temporal.Past new_sat sh \<or> is_connected Temporal.Past sh new_sat)" by simp
    have post_cons: "?post = sh # map snd ys" using dwc by simp
    have lm_in: "last ?mid \<in> set ?mid" by (rule last_in_set[OF mid_ne])
    have ca: "is_connected Temporal.Past new_sat (last ?mid) \<or> is_connected Temporal.Past (last ?mid) new_sat"
      using mid_conn lm_in by blast
    have wf_lmpost: "\<forall>x\<in>set ((last ?mid) # ?post). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      using wf_mid wf_post lm_in by auto
    have sordM: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (?mid @ ?post)"
      using sorted_out' by (auto simp: sorted_wrt_append)
    have sord_lmpost: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) ((last ?mid) # ?post)"
    proof -
      from sordM have sP: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) ?post"
        and mp: "\<forall>m\<in>set ?mid. \<forall>y\<in>set ?post. highest_out m < lowest_out y" by (auto simp: sorted_wrt_append)
      have "\<forall>y\<in>set ?post. highest_out (last ?mid) < lowest_out y" using mp lm_in by blast
      with sP show ?thesis by simp
    qed
    have "\<forall>c\<in>set (sh # map snd ys). \<not> (is_connected Temporal.Past new_sat c \<or> is_connected Temporal.Past c new_sat)"
    proof (rule conn_false_stays_right)
      show "\<forall>x\<in>set ((last ?mid) # sh # map snd ys). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
        using wf_lmpost post_cons by simp
      show "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v new_sat" by (rule wf_new)
      show "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) ((last ?mid) # sh # map snd ys)"
        using sord_lmpost post_cons by simp
      show "is_connected Temporal.Past new_sat (last ?mid) \<or> is_connected Temporal.Past (last ?mid) new_sat" by (rule ca)
      show "\<not> (is_connected Temporal.Past new_sat sh \<or> is_connected Temporal.Past sh new_sat)" by (rule ncb)
    qed
    thus ?thesis using post_cons by simp
  qed
  have hd_in_mid: "hd ?mid \<in> set ?mid" by (rule hd_in_set[OF mid_ne])
  have last_in_mid: "last ?mid \<in> set ?mid" by (rule last_in_set[OF mid_ne])
  have cl_out: "\<forall>x\<in>set ?pre. highest_out x + 1 < lowest_out new_sat"
  proof
    fix x assume xpre: "x \<in> set ?pre"
    have wfx: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_pre xpre by blast
    have ncx: "\<not> (is_connected Temporal.Past new_sat x \<or> is_connected Temporal.Past x new_sat)" using pre_nonconn xpre by blast
    have wfm: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (hd ?mid)" using wf_mid hd_in_mid by blast
    have cm: "is_connected Temporal.Past new_sat (hd ?mid) \<or> is_connected Temporal.Past (hd ?mid) new_sat" using mid_conn hd_in_mid by blast
    have loxhox: "lowest_out x \<le> highest_out x" using wfx by (auto simp: wf_Sat_Past_unfold)
    from conn_band[OF wf_new wfm cm] have m_le: "lowest_out (hd ?mid) \<le> highest_out new_sat + 1" by blast
    have gxm: "Suc (highest_out x) < lowest_out (hd ?mid)" using gap_pre_mid xpre hd_in_mid by blast
    from nonconn_dichotomy[OF wf_new wfx ncx]
    have "highest_out x + 1 < lowest_out new_sat \<or> highest_out new_sat + 1 < lowest_out x" .
    moreover have "\<not> (highest_out new_sat + 1 < lowest_out x)" using loxhox m_le gxm by linarith
    ultimately show "highest_out x + 1 < lowest_out new_sat" by auto
  qed
  have cl_tp: "\<forall>x\<in>set ?pre. highest_tp x < lowest_tp new_sat"
  proof
    fix x assume xpre: "x \<in> set ?pre"
    have wfx: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_pre xpre by blast
    have xact: "x \<in> set (active sats)" using xpre seteq by blast
    have "highest_out x + 1 < lowest_out new_sat" using cl_out xpre by blast
    hence outx: "highest_out x < lowest_out new_sat" by linarith
    have eokx: "sat_endpoints_ok I obs x" using eok_act xact by blast
    have disjx: "highest_tp x < lowest_tp new_sat \<or> highest_tp new_sat < lowest_tp x"
      using wf_Sat_region_overlap_imp_connected[OF wf_new wfx eok_new eokx] pre_nonconn xpre wfobs by blast
    show "highest_tp x < lowest_tp new_sat"
      by (rule wf_Sat_output_region_order[OF wfx wf_new wfobs disjx outx])
  qed
  have cr_out: "\<forall>y\<in>set ?post. highest_out new_sat + 1 < lowest_out y"
  proof
    fix y assume ypost: "y \<in> set ?post"
    have wfy: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v y" using wf_post ypost by blast
    have ncy: "\<not> (is_connected Temporal.Past new_sat y \<or> is_connected Temporal.Past y new_sat)" using post_nonconn ypost by blast
    have wfm: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (last ?mid)" using wf_mid last_in_mid by blast
    have cm: "is_connected Temporal.Past new_sat (last ?mid) \<or> is_connected Temporal.Past (last ?mid) new_sat" using mid_conn last_in_mid by blast
    have loyhoy: "lowest_out y \<le> highest_out y" using wfy by (auto simp: wf_Sat_Past_unfold)
    from conn_band[OF wf_new wfm cm] have m_le: "lowest_out new_sat \<le> highest_out (last ?mid) + 1" by blast
    have gmy: "Suc (highest_out (last ?mid)) < lowest_out y" using gap_mid_post last_in_mid ypost by blast
    from nonconn_dichotomy[OF wf_new wfy ncy]
    have "highest_out y + 1 < lowest_out new_sat \<or> highest_out new_sat + 1 < lowest_out y" .
    moreover have "\<not> (highest_out y + 1 < lowest_out new_sat)" using loyhoy m_le gmy by linarith
    ultimately show "highest_out new_sat + 1 < lowest_out y" by blast
  qed
  have cr_tp: "\<forall>y\<in>set ?post. highest_tp new_sat < lowest_tp y"
  proof
    fix y assume ypost: "y \<in> set ?post"
    have wfy: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v y" using wf_post ypost by blast
    have yact: "y \<in> set (active sats)" using ypost seteq by blast
    have "highest_out new_sat + 1 < lowest_out y" using cr_out ypost by blast
    hence outy: "highest_out new_sat < lowest_out y" by linarith
    have eoky: "sat_endpoints_ok I obs y" using eok_act yact by blast
    have disjy: "highest_tp new_sat < lowest_tp y \<or> highest_tp y < lowest_tp new_sat"
      using wf_Sat_region_overlap_imp_connected[OF wf_new wfy eok_new eoky] post_nonconn ypost wfobs by blast
    show "highest_tp new_sat < lowest_tp y"
      by (rule wf_Sat_output_region_order[OF wf_new wfy wfobs disjy outy])
  qed
  have pre_cc: "\<forall>x\<in>set ?pre. highest_tp x < lowest_tp ?cc"
  proof
    fix x assume xpre: "x \<in> set ?pre"
    have "highest_tp x < lowest_tp new_sat" using cl_tp xpre by blast
    moreover have "\<forall>z\<in>set (map lowest_tp ?mid). highest_tp x < z" using tp_pre_mid xpre by auto
    ultimately have "highest_tp x < fold min (map lowest_tp ?mid) (lowest_tp new_sat)" by (simp add: less_fold_min_iff)
    thus "highest_tp x < lowest_tp ?cc" using cc_lt by simp
  qed
  have cc_post: "\<forall>y\<in>set ?post. highest_tp ?cc < lowest_tp y"
  proof
    fix y assume ypost: "y \<in> set ?post"
    have "highest_tp new_sat < lowest_tp y" using cr_tp ypost by blast
    moreover have "\<forall>z\<in>set (map highest_tp ?mid). z < lowest_tp y" using tp_mid_post ypost by auto
    ultimately have "fold max (map highest_tp ?mid) (highest_tp new_sat) < lowest_tp y" by (simp add: fold_max_less_iff)
    thus "highest_tp ?cc < lowest_tp y" using cc_ht by simp
  qed
  have sorted_pre: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?pre" using sorted_tp' by (auto simp: sorted_wrt_append)
  have sorted_post: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?post" using sorted_tp' by (auto simp: sorted_wrt_append)
  have c2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (?pre @ [?cc] @ ?post)"
    using sorted_pre sorted_post cc_post pre_cc tp_pre_post by (auto simp: sorted_wrt_append)
  have nov': "\<not> overlap (?pre @ ?mid @ ?post) Temporal.Past" using nov split by simp
  have nov_pre: "\<not> overlap ?pre Temporal.Past" using nov' by (rule not_overlap_append1)
  have nov_post: "\<not> overlap ?post Temporal.Past" using nov' not_overlap_append2 by blast
  have c4: "\<not> overlap (?pre @ [?cc] @ ?post) Temporal.Past"
  proof -
    have fmsl: "Suc (fold max XS (A::nat)) < B \<longleftrightarrow> Suc A < B \<and> (\<forall>x\<in>set XS. Suc x < B)" for XS A B
      by (induct XS arbitrary: A) (auto simp: max_def)
    have b3: "?pre = [] \<or> \<not> is_connected Temporal.Past (last ?pre) ?cc"
    proof (cases "?pre = []")
      case True thus ?thesis by simp
    next
      case False
      have lp: "last ?pre \<in> set ?pre" by (rule last_in_set[OF False])
      have wflp: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (last ?pre)" using wf_pre lp by blast
      have "highest_out (last ?pre) + 1 < lowest_out new_sat" using cl_out lp by blast
      moreover have "\<forall>m\<in>set ?mid. Suc (highest_out (last ?pre)) < lowest_out m" using gap_pre_mid lp by blast
      ultimately have "Suc (highest_out (last ?pre)) < fold min (map lowest_out ?mid) (lowest_out new_sat)"
        by (simp add: less_fold_min_iff)
      hence lt: "highest_out (last ?pre) + 1 < lowest_out ?cc" using cc_lo by simp
      have "\<not> is_connected Temporal.Past (last ?pre) ?cc"
        using is_connected_eq_output_overlap[OF wflp cc_wf] lt by simp
      thus ?thesis by blast
    qed
    have b4: "?post = [] \<or> \<not> is_connected Temporal.Past ?cc (hd ?post)"
    proof (cases "?post = []")
      case True thus ?thesis by simp
    next
      case False
      have hp: "hd ?post \<in> set ?post" by (rule hd_in_set[OF False])
      have wfhp: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (hd ?post)" using wf_post hp by blast
      have a4: "highest_out new_sat + 1 < lowest_out (hd ?post)" using cr_out hp by blast
      have b4m: "\<forall>m\<in>set ?mid. Suc (highest_out m) < lowest_out (hd ?post)" using gap_mid_post hp by blast
      have "Suc (fold max (map highest_out ?mid) (highest_out new_sat)) < lowest_out (hd ?post)"
        using a4 b4m by (simp add: fmsl)
      hence gt: "highest_out ?cc + 1 < lowest_out (hd ?post)" using cc_ho by simp
      have "\<not> is_connected Temporal.Past ?cc (hd ?post)"
        using is_connected_eq_output_overlap[OF cc_wf wfhp] gt by simp
      thus ?thesis by blast
    qed
    show ?thesis using nov_pre nov_post b3 b4 by (simp add: not_overlap_sandwich)
  qed
  show ?thesis unfolding meq using c1 c2 c4 by blast 
qed

lemma wf_Sats_insert_into_active_merge:
  assumes wf:      "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and wf_new:  "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v new_sat"
      and gapfree: "\<forall>a\<in>insert new_sat (set (active sats)). \<forall>b\<in>insert new_sat (set (active sats)).
                      \<forall>j. highest_tp a < j \<and> j < lowest_tp b \<and> active_beta proj ooov\<alpha> ooov\<beta> I obs v j \<longrightarrow> (v,j) \<notin> ooov\<beta>"
      and wfobs:   "wf_obs_seq obs"
      and conn_ex: "\<exists>s\<in>set (active sats). is_connected Temporal.Past new_sat s \<or> is_connected Temporal.Past s new_sat"
      and eok_new: "sat_endpoints_ok I obs new_sat"
      and live_new: "\<forall>k \<in> {lowest_tp new_sat + 1 .. lowest_out new_sat}. (proj v, k) \<in> ooov\<alpha>"
  shows "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v
           (Sats (fst (merge_sat_into_active Temporal.Past new_sat
                       (map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)) (active sats))) (parked sats))"
proof -
  let ?conn = "map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)"
  let ?z = "zip ?conn (active sats)"
  let ?pre  = "map snd (takeWhile (\<lambda>(b,s). \<not>b) ?z)"
  let ?mid  = "map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))"
  let ?post = "map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))"
  let ?cc   = "fst (chain_merge Temporal.Past new_sat ?mid [])"
  have meq: "fst (merge_sat_into_active Temporal.Past new_sat ?conn (active sats)) = ?pre @ [?cc] @ ?post"
    by (simp add: merge_sat_into_active_def Let_def split: prod.split)
  have split: "?pre @ ?mid @ ?post = active sats"
    using active_split3[of ?conn "active sats"] by simp
  have cc_wf: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v ?cc"
    using merge_connects_wf[OF wf[unfolded wf_Sats_def, THEN conjunct1] wf_new gapfree wfobs] .
  have c1: "\<forall>s\<in>set (?pre @ [?cc] @ ?post). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
    using merge_active_all_wf[OF wf cc_wf] by simp
  have c3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats)" using wf by (simp add: wf_Sats_def)
  (* --- unpack the input invariant --- *)
  have wf_act: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
    using wf by (simp add: wf_Sats_def)
  have sorted_tp: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
    using wf by (simp add: wf_Sats_def)
  have nov: "\<not> overlap (active sats) Temporal.Past" using wf by (simp add: wf_Sats_def)
  have eok_act: "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats_def)
  (* --- pre/mid/post are the three pieces of the sorted, \<not>overlapping active list --- *)
  have active_eq: "active sats = ?pre @ ?mid @ ?post" using split by simp
  have seteq: "set (active sats) = set ?pre \<union> set ?mid \<union> set ?post" 
    by (metis active_eq append.assoc set_append)
  have wf_pre: "\<forall>x\<in>set ?pre. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_act seteq by auto
  have wf_mid: "\<forall>x\<in>set ?mid. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_act seteq by auto
  have wf_post: "\<forall>x\<in>set ?post. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_act seteq by auto
  (* --- the active list is sorted (and gap-2 sorted) by output too --- *)
  have sorted_out: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (active sats)"
    by (rule sorted_wrt_output_ordered[OF wf_act sorted_tp nov wfobs])
  have gap_out: "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) (active sats)"
    by (rule active_output_gap[OF wf_act sorted_tp nov wfobs])
  (* --- every element of mid is connected to new_sat (symmetric bit) --- *)
  have mid_conn: "\<forall>m\<in>set ?mid. is_connected Temporal.Past new_sat m \<or> is_connected Temporal.Past m new_sat"
  proof
    fix m assume "m \<in> set ?mid"
    then obtain b where bm: "(b,m) \<in> set (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))" by auto
    from set_takeWhileD[OF bm] have bt: "b" and ind: "(b,m) \<in> set (dropWhile (\<lambda>(b,s). \<not>b) ?z)" by auto
    from ind set_dropWhile_subset have "(b,m) \<in> set ?z" by fast
    then have "b = (is_connected Temporal.Past new_sat m \<or> is_connected Temporal.Past m new_sat)" by (rule in_zip_map_self)
    with bt show "is_connected Temporal.Past new_sat m \<or> is_connected Temporal.Past m new_sat" by simp
  qed
  (* --- mid is nonempty (this is where conn_ex is needed) --- *)
  have mid_ne: "?mid \<noteq> []"
  proof (rule takeWhile_mid_ne)
    show "length ?conn = length (active sats)" by simp
    show "\<exists>b\<in>set ?conn. b" using conn_ex by auto
  qed
  (* --- the tp/output spans of the merged sat cc --- *)
  have cc_lt: "lowest_tp ?cc = fold min (map lowest_tp ?mid) (lowest_tp new_sat)" by (rule chain_merge_lowest_tp)
  have cc_ht: "highest_tp ?cc = fold max (map highest_tp ?mid) (highest_tp new_sat)" by (rule chain_merge_highest_tp)
  have cc_lo: "lowest_out ?cc = fold min (map lowest_out ?mid) (lowest_out new_sat)" by (rule chain_merge_lowest_out)
  have cc_ho: "highest_out ?cc = fold max (map highest_out ?mid) (highest_out new_sat)" by (rule chain_merge_highest_out)
  (* --- cross-list orderings derived from the sorted active list --- *)
  have sorted_tp': "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (?pre @ ?mid @ ?post)" unfolding split by (rule sorted_tp)
  have sorted_out': "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (?pre @ ?mid @ ?post)" unfolding split by (rule sorted_out)
  have gap_out': "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) (?pre @ ?mid @ ?post)" unfolding split by (rule gap_out)
  have tp_pre_mid: "\<forall>x\<in>set ?pre. \<forall>m\<in>set ?mid. highest_tp x < lowest_tp m"
    using sorted_tp' by (auto simp: sorted_wrt_append)
  have tp_pre_post: "\<forall>x\<in>set ?pre. \<forall>y\<in>set ?post. highest_tp x < lowest_tp y"
    using sorted_tp' by (auto simp: sorted_wrt_append)
  have tp_mid_post: "\<forall>m\<in>set ?mid. \<forall>y\<in>set ?post. highest_tp m < lowest_tp y"
    using sorted_tp' by (auto simp: sorted_wrt_append)
  have gap_pre_mid: "\<forall>x\<in>set ?pre. \<forall>m\<in>set ?mid. Suc (highest_out x) < lowest_out m"
    using gap_out' by (auto simp: sorted_wrt_append)
  have gap_mid_post: "\<forall>m\<in>set ?mid. \<forall>y\<in>set ?post. Suc (highest_out m) < lowest_out y"
    using gap_out' by (auto simp: sorted_wrt_append)
  (* --- pre elements are non-connectors --- *)
  have pre_nonconn: "\<forall>x\<in>set ?pre. \<not> (is_connected Temporal.Past new_sat x \<or> is_connected Temporal.Past x new_sat)"
  proof
    fix x assume "x \<in> set ?pre"
    then obtain b where bx: "(b,x) \<in> set (takeWhile (\<lambda>(b,s). \<not>b) ?z)" by auto
    from set_takeWhileD[OF bx] have bf: "\<not>b" and inz: "(b,x) \<in> set ?z" by auto
    from inz have "b = (is_connected Temporal.Past new_sat x \<or> is_connected Temporal.Past x new_sat)" by (rule in_zip_map_self)
    with bf show "\<not> (is_connected Temporal.Past new_sat x \<or> is_connected Temporal.Past x new_sat)" by simp
  qed
  (* --- post elements are non-connectors (rightward contiguity) --- *)
  have post_nonconn: "\<forall>y\<in>set ?post. \<not> (is_connected Temporal.Past new_sat y \<or> is_connected Temporal.Past y new_sat)"
  proof (cases "?post = []")
    case True show ?thesis by (simp add: True)
  next
    case False
    have Dne: "dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z) \<noteq> []" using False by auto
    obtain bh sh ys where dwc: "dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z) = (bh, sh) # ys"
      using Dne by (cases "dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z)") auto
    from dwc have "\<not> (\<lambda>(b::bool,s::Sat). b) (bh, sh)" by (metis (no_types, lifting) dropWhile_eq_Cons_conv)
    hence bhF: "\<not> bh" by simp
    have hd_in: "(bh, sh) \<in> set ?z"
    proof -
      have "(bh,sh) \<in> set (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))" using dwc by simp
      thus ?thesis using set_dropWhile_subset by (meson subset_iff)
    qed
    from hd_in have "bh = (is_connected Temporal.Past new_sat sh \<or> is_connected Temporal.Past sh new_sat)" by (rule in_zip_map_self)
    with bhF have ncb: "\<not> (is_connected Temporal.Past new_sat sh \<or> is_connected Temporal.Past sh new_sat)" by simp
    have post_cons: "?post = sh # map snd ys" using dwc by simp
    have lm_in: "last ?mid \<in> set ?mid" by (rule last_in_set[OF mid_ne])
    have ca: "is_connected Temporal.Past new_sat (last ?mid) \<or> is_connected Temporal.Past (last ?mid) new_sat"
      using mid_conn lm_in by blast
    have wf_lmpost: "\<forall>x\<in>set ((last ?mid) # ?post). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      using wf_mid wf_post lm_in by auto
    have sordM: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (?mid @ ?post)"
      using sorted_out' by (auto simp: sorted_wrt_append)
    have sord_lmpost: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) ((last ?mid) # ?post)"
    proof -
      from sordM have sP: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) ?post"
        and mp: "\<forall>m\<in>set ?mid. \<forall>y\<in>set ?post. highest_out m < lowest_out y" by (auto simp: sorted_wrt_append)
      have "\<forall>y\<in>set ?post. highest_out (last ?mid) < lowest_out y" using mp lm_in by blast
      with sP show ?thesis by simp
    qed
    have "\<forall>c\<in>set (sh # map snd ys). \<not> (is_connected Temporal.Past new_sat c \<or> is_connected Temporal.Past c new_sat)"
    proof (rule conn_false_stays_right)
      show "\<forall>x\<in>set ((last ?mid) # sh # map snd ys). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
        using wf_lmpost post_cons by simp
      show "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v new_sat" by (rule wf_new)
      show "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) ((last ?mid) # sh # map snd ys)"
        using sord_lmpost post_cons by simp
      show "is_connected Temporal.Past new_sat (last ?mid) \<or> is_connected Temporal.Past (last ?mid) new_sat" by (rule ca)
      show "\<not> (is_connected Temporal.Past new_sat sh \<or> is_connected Temporal.Past sh new_sat)" by (rule ncb)
    qed
    thus ?thesis using post_cons by simp
  qed
  have hd_in_mid: "hd ?mid \<in> set ?mid" by (rule hd_in_set[OF mid_ne])
  have last_in_mid: "last ?mid \<in> set ?mid" by (rule last_in_set[OF mid_ne])
  (* --- pre is strictly output-below and region-below new_sat --- *)
  have cl_out: "\<forall>x\<in>set ?pre. highest_out x + 1 < lowest_out new_sat"
  proof
    fix x assume xpre: "x \<in> set ?pre"
    have wfx: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_pre xpre by blast
    have ncx: "\<not> (is_connected Temporal.Past new_sat x \<or> is_connected Temporal.Past x new_sat)" using pre_nonconn xpre by blast
    have wfm: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (hd ?mid)" using wf_mid hd_in_mid by blast
    have cm: "is_connected Temporal.Past new_sat (hd ?mid) \<or> is_connected Temporal.Past (hd ?mid) new_sat" using mid_conn hd_in_mid by blast
    have loxhox: "lowest_out x \<le> highest_out x" using wfx by (auto simp: wf_Sat_Past_unfold)
    from conn_band[OF wf_new wfm cm] have m_le: "lowest_out (hd ?mid) \<le> highest_out new_sat + 1" by blast
    have gxm: "Suc (highest_out x) < lowest_out (hd ?mid)" using gap_pre_mid xpre hd_in_mid by blast
    from nonconn_dichotomy[OF wf_new wfx ncx]
    have "highest_out x + 1 < lowest_out new_sat \<or> highest_out new_sat + 1 < lowest_out x" .
    moreover have "\<not> (highest_out new_sat + 1 < lowest_out x)" using loxhox m_le gxm by linarith
    ultimately show "highest_out x + 1 < lowest_out new_sat" by auto
  qed
  have cl_tp: "\<forall>x\<in>set ?pre. highest_tp x < lowest_tp new_sat"
  proof
    fix x assume xpre: "x \<in> set ?pre"
    have wfx: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_pre xpre by blast
    have xact: "x \<in> set (active sats)" using xpre seteq by blast
    have "highest_out x + 1 < lowest_out new_sat" using cl_out xpre by blast
    hence outx: "highest_out x < lowest_out new_sat" by linarith
    have eokx: "sat_endpoints_ok I obs x" using eok_act xact by blast
    have disjx: "highest_tp x < lowest_tp new_sat \<or> highest_tp new_sat < lowest_tp x"
      using wf_Sat_region_overlap_imp_connected[OF wf_new wfx eok_new eokx] pre_nonconn xpre wfobs by blast
    show "highest_tp x < lowest_tp new_sat"
      by (rule wf_Sat_output_region_order[OF wfx wf_new wfobs disjx outx])
  qed
  (* --- post is strictly output-above and region-above new_sat --- *)
  have cr_out: "\<forall>y\<in>set ?post. highest_out new_sat + 1 < lowest_out y"
  proof
    fix y assume ypost: "y \<in> set ?post"
    have wfy: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v y" using wf_post ypost by blast
    have ncy: "\<not> (is_connected Temporal.Past new_sat y \<or> is_connected Temporal.Past y new_sat)" using post_nonconn ypost by blast
    have wfm: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (last ?mid)" using wf_mid last_in_mid by blast
    have cm: "is_connected Temporal.Past new_sat (last ?mid) \<or> is_connected Temporal.Past (last ?mid) new_sat" using mid_conn last_in_mid by blast
    have loyhoy: "lowest_out y \<le> highest_out y" using wfy by (auto simp: wf_Sat_Past_unfold)
    from conn_band[OF wf_new wfm cm] have m_le: "lowest_out new_sat \<le> highest_out (last ?mid) + 1" by blast
    have gmy: "Suc (highest_out (last ?mid)) < lowest_out y" using gap_mid_post last_in_mid ypost by blast
    from nonconn_dichotomy[OF wf_new wfy ncy]
    have "highest_out y + 1 < lowest_out new_sat \<or> highest_out new_sat + 1 < lowest_out y" .
    moreover have "\<not> (highest_out y + 1 < lowest_out new_sat)" using loyhoy m_le gmy by linarith
    ultimately show "highest_out new_sat + 1 < lowest_out y" by blast
  qed
  have cr_tp: "\<forall>y\<in>set ?post. highest_tp new_sat < lowest_tp y"
  proof
    fix y assume ypost: "y \<in> set ?post"
    have wfy: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v y" using wf_post ypost by blast
    have yact: "y \<in> set (active sats)" using ypost seteq by blast
    have "highest_out new_sat + 1 < lowest_out y" using cr_out ypost by blast
    hence outy: "highest_out new_sat < lowest_out y" by linarith
    have eoky: "sat_endpoints_ok I obs y" using eok_act yact by blast
    have disjy: "highest_tp new_sat < lowest_tp y \<or> highest_tp y < lowest_tp new_sat"
      using wf_Sat_region_overlap_imp_connected[OF wf_new wfy eok_new eoky] post_nonconn ypost wfobs by blast
    show "highest_tp new_sat < lowest_tp y"
      by (rule wf_Sat_output_region_order[OF wf_new wfy wfobs disjy outy])
  qed
  (* --- cc sits, region-wise, strictly between pre and post --- *)
  have pre_cc: "\<forall>x\<in>set ?pre. highest_tp x < lowest_tp ?cc"
  proof
    fix x assume xpre: "x \<in> set ?pre"
    have "highest_tp x < lowest_tp new_sat" using cl_tp xpre by blast
    moreover have "\<forall>z\<in>set (map lowest_tp ?mid). highest_tp x < z" using tp_pre_mid xpre by auto
    ultimately have "highest_tp x < fold min (map lowest_tp ?mid) (lowest_tp new_sat)" by (simp add: less_fold_min_iff)
    thus "highest_tp x < lowest_tp ?cc" using cc_lt by simp
  qed
  have cc_post: "\<forall>y\<in>set ?post. highest_tp ?cc < lowest_tp y"
  proof
    fix y assume ypost: "y \<in> set ?post"
    have "highest_tp new_sat < lowest_tp y" using cr_tp ypost by blast
    moreover have "\<forall>z\<in>set (map highest_tp ?mid). z < lowest_tp y" using tp_mid_post ypost by auto
    ultimately have "fold max (map highest_tp ?mid) (highest_tp new_sat) < lowest_tp y" by (simp add: fold_max_less_iff)
    thus "highest_tp ?cc < lowest_tp y" using cc_ht by simp
  qed
  have sorted_pre: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?pre" using sorted_tp' by (auto simp: sorted_wrt_append)
  have sorted_post: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?post" using sorted_tp' by (auto simp: sorted_wrt_append)
  have c2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (?pre @ [?cc] @ ?post)"
    using sorted_pre sorted_post cc_post pre_cc tp_pre_post by (auto simp: sorted_wrt_append)
  have nov': "\<not> overlap (?pre @ ?mid @ ?post) Temporal.Past" using nov split by simp
  have nov_pre: "\<not> overlap ?pre Temporal.Past" using nov' by (rule not_overlap_append1)
  have nov_post: "\<not> overlap ?post Temporal.Past" using nov' not_overlap_append2 by blast
  have c4: "\<not> overlap (?pre @ [?cc] @ ?post) Temporal.Past"
  proof -
    have fmsl: "Suc (fold max XS (A::nat)) < B \<longleftrightarrow> Suc A < B \<and> (\<forall>x\<in>set XS. Suc x < B)" for XS A B
      by (induct XS arbitrary: A) (auto simp: max_def)
    have b3: "?pre = [] \<or> \<not> is_connected Temporal.Past (last ?pre) ?cc"
    proof (cases "?pre = []")
      case True thus ?thesis by simp
    next
      case False
      have lp: "last ?pre \<in> set ?pre" by (rule last_in_set[OF False])
      have wflp: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (last ?pre)" using wf_pre lp by blast
      have "highest_out (last ?pre) + 1 < lowest_out new_sat" using cl_out lp by blast
      moreover have "\<forall>m\<in>set ?mid. Suc (highest_out (last ?pre)) < lowest_out m" using gap_pre_mid lp by blast
      ultimately have "Suc (highest_out (last ?pre)) < fold min (map lowest_out ?mid) (lowest_out new_sat)"
        by (simp add: less_fold_min_iff)
      hence lt: "highest_out (last ?pre) + 1 < lowest_out ?cc" using cc_lo by simp
      have "\<not> is_connected Temporal.Past (last ?pre) ?cc"
        using is_connected_eq_output_overlap[OF wflp cc_wf] lt by simp
      thus ?thesis by blast
    qed
    have b4: "?post = [] \<or> \<not> is_connected Temporal.Past ?cc (hd ?post)"
    proof (cases "?post = []")
      case True thus ?thesis by simp
    next
      case False
      have hp: "hd ?post \<in> set ?post" by (rule hd_in_set[OF False])
      have wfhp: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (hd ?post)" using wf_post hp by blast
      have a4: "highest_out new_sat + 1 < lowest_out (hd ?post)" using cr_out hp by blast
      have b4m: "\<forall>m\<in>set ?mid. Suc (highest_out m) < lowest_out (hd ?post)" using gap_mid_post hp by blast
      have "Suc (fold max (map highest_out ?mid) (highest_out new_sat)) < lowest_out (hd ?post)"
        using a4 b4m by (simp add: fmsl)
      hence gt: "highest_out ?cc + 1 < lowest_out (hd ?post)" using cc_ho by simp
      have "\<not> is_connected Temporal.Past ?cc (hd ?post)"
        using is_connected_eq_output_overlap[OF cc_wf wfhp] gt by simp
      thus ?thesis by blast
    qed
    show ?thesis using nov_pre nov_post b3 b4 by (simp add: not_overlap_sandwich)
  qed
  have c6_orig: "\<forall>i j. (v,i,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow>
              (if \<exists>i'. (v,i',j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'
               then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
               else \<exists>s\<in>set (parked sats). beta_tp s = j)"
    using wf unfolding wf_Sats_def by blast
  have c6: "\<forall>i j. (v,i,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow>
              (if \<exists>i'. (v,i',j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'
               then \<exists>s\<in>set (?pre @ [?cc] @ ?post). j \<in> {lowest_tp s..highest_tp s}
               else \<exists>s\<in>set (parked sats). beta_tp s = j)"
  proof (intro allI impI)
    fix i j assume ij: "(v,i,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
    have key: "if (\<exists>i'. (v,i',j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i')
               then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
               else \<exists>s\<in>set (parked sats). beta_tp s = j"
      using c6_orig ij by blast
    show "if (\<exists>i'. (v,i',j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i')
          then \<exists>s\<in>set (?pre @ [?cc] @ ?post). j \<in> {lowest_tp s..highest_tp s}
          else \<exists>s\<in>set (parked sats). beta_tp s = j"
    proof (cases "\<exists>i'. (v,i',j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'")
      case True
      from key True have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" by simp
      then obtain s where s_in: "s \<in> set (active sats)" and js: "j \<in> {lowest_tp s..highest_tp s}" by blast
      have "\<exists>s\<in>set (?pre @ [?cc] @ ?post). j \<in> {lowest_tp s..highest_tp s}"
      proof -
        from s_in seteq have "s \<in> set ?pre \<or> s \<in> set ?mid \<or> s \<in> set ?post" by blast
        thus ?thesis
        proof (elim disjE)
          assume "s \<in> set ?pre" thus ?thesis using js by auto
        next
          assume sm: "s \<in> set ?mid"
          have "lowest_tp ?cc \<le> lowest_tp s" using cc_lt fold_min_le_elem[OF sm] by simp
          moreover have "highest_tp s \<le> highest_tp ?cc" using cc_ht fold_max_ge_elem[OF sm] by simp
          ultimately have "j \<in> {lowest_tp ?cc..highest_tp ?cc}" using js by auto
          thus ?thesis by auto
        next
          assume "s \<in> set ?post" thus ?thesis using js by auto
        qed
      qed
      with True show ?thesis by simp
    next
      case False
      from key False have "\<exists>s\<in>set (parked sats). beta_tp s = j" by simp
      with False show ?thesis by argo
    qed
  qed
  have eok_act: "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats_def)
  have run_park: "\<forall>s\<in>set (parked sats). \<forall>k\<in>{beta_tp s + 1..sequence s}. (proj v, k) \<in> ooov\<alpha>"
    using wf by (simp add: wf_Sats_def)
  have eok_mid: "\<forall>e\<in>insert new_sat (set ?mid). sat_endpoints_ok I obs e"
    using eok_new eok_act seteq by auto
  have eok_cc: "sat_endpoints_ok I obs ?cc"
    by (rule chain_merge_endpoints[OF wfobs cc_wf eok_mid])
  have c_eok: "\<forall>s\<in>set (?pre @ [?cc] @ ?post). sat_endpoints_ok I obs s"
    using eok_act eok_cc seteq by auto
  have c8: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" using wf by (simp add: wf_Sats_def)
  have live_act: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats_def)
  have live_mid: "\<forall>s\<in>set ?mid. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" using live_act seteq by auto
  have live_cc: "\<forall>k\<in>{lowest_tp ?cc + 1 .. lowest_out ?cc}. (proj v, k) \<in> ooov\<alpha>"
    by (rule chain_merge_run_covered[where proj=proj and v=v, OF live_new live_mid])
  have c9: "\<forall>s\<in>set (?pre @ [?cc] @ ?post). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
    using live_act live_cc seteq by auto
  show ?thesis
    unfolding meq wf_Sats_def Sats.sel using c1 c2 c3 c4 c_eok run_park c8 c6 c9 by blast
qed

(* ============ combined insert_into_active: dispatch sort vs merge ============ *)
lemma wf_Sats_insert_into_active:
  assumes wf:      "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and wf_new:  "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v new_sat"
      and gapfree: "\<forall>a\<in>insert new_sat (set (active sats)). \<forall>b\<in>insert new_sat (set (active sats)).
                      \<forall>j. highest_tp a < j \<and> j < lowest_tp b \<and> active_beta proj ooov\<alpha> ooov\<beta> I obs v j \<longrightarrow> (v,j) \<notin> ooov\<beta>"
      and wfobs:   "wf_obs_seq obs"
      and eok_new: "sat_endpoints_ok I obs new_sat"
      and live_new: "\<forall>k \<in> {lowest_tp new_sat + 1 .. lowest_out new_sat}. (proj v, k) \<in> ooov\<alpha>"
  shows "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v
           (fst (insert_into_active Temporal.Past sats new_sat init_f))"
proof -
  let ?conn = "map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)"
  show ?thesis
  proof (cases "list_all Not ?conn")
    case True
    have no_conn: "\<forall>s\<in>set (active sats). \<not> is_connected Temporal.Past new_sat s \<and> \<not> is_connected Temporal.Past s new_sat"
      using True by (auto simp: list_all_iff)
    have eq: "fst (insert_into_active Temporal.Past sats new_sat init_f)
              = Sats (sort_key highest_tp (active sats @ [new_sat])) (parked sats)"
      using True by (simp add: insert_into_active_def insert_into_active_inner_def Let_def split: prod.split)
    have wf_act: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_def)
    have eok_act: "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats_def)
    have disjoint_reg: "\<forall>s\<in>set (active sats). highest_tp new_sat < lowest_tp s \<or> highest_tp s < lowest_tp new_sat"
    proof
      fix s assume sin: "s \<in> set (active sats)"
      have wfs: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf_act sin by blast
      have eoks: "sat_endpoints_ok I obs s" using eok_act sin by blast
      have nc: "\<not> (is_connected Temporal.Past new_sat s \<or> is_connected Temporal.Past s new_sat)" using no_conn sin by blast
      from wf_Sat_region_overlap_imp_connected[OF wf_new wfs eok_new eoks] nc wfobs
      show "highest_tp new_sat < lowest_tp s \<or> highest_tp s < lowest_tp new_sat" by blast
    qed
    show ?thesis unfolding eq by (rule wf_Sats_insert_into_active_no_overlap[OF wf wf_new no_conn disjoint_reg eok_new live_new])
  next
    case False
    have conn_ex: "\<exists>s\<in>set (active sats). is_connected Temporal.Past new_sat s \<or> is_connected Temporal.Past s new_sat"
      using False by (auto simp: list_all_iff)
    have eq: "fst (insert_into_active Temporal.Past sats new_sat init_f)
              = Sats (fst (merge_sat_into_active Temporal.Past new_sat ?conn (active sats))) (parked sats)"
      using False by (simp add: insert_into_active_def insert_into_active_inner_def Let_def split: prod.split)
    show ?thesis unfolding eq by (rule wf_Sats_insert_into_active_merge[OF wf wf_new gapfree wfobs conn_ex eok_new live_new])
  qed
qed

(* Unconditional \<beta>-insert preservation for a single active Sat: off_region covers
   tp outside [lt,ht], in_region covers tp inside.  Together they need NO disjoint_reg,
   so they replace the disjoint_reg-based wf_act' in the heart's Inr branch. *)
lemma wf_Sat_insert_beta_any:
  assumes wf: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
  shows "wf_Sat Temporal.Past proj I obs ooov\<alpha> (insert (v, tp) ooov\<beta>) v s"
proof (cases "tp < lowest_tp s \<or> highest_tp s < tp")
  case True
  show ?thesis by (rule wf_Sat_insert_beta_off_region[OF wf True])
next
  case False
  hence le1: "lowest_tp s \<le> tp" and le2: "tp \<le> highest_tp s" by auto
  show ?thesis by (rule wf_Sat_insert_beta_in_region[OF wf le1 le2])
qed

(* No-overlap branch helper: a single-tp firing Sat that does NOT output-connect to an
   active Sat is tp-disjoint from it (region_output_overlap: a single-tp Sat inside a
   region would output-overlap = connect).  Lets the no_overlap branch derive disjoint_reg
   from \<not>is_connected instead of assuming it. *)
lemma no_conn_single_imp_off_region:
  assumes wf_s:    "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      and wf_lone: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v lone"
      and single:  "highest_tp lone = lowest_tp lone"
      and ncon:    "\<not> is_connected Temporal.Past lone s"
  shows "highest_tp lone < lowest_tp s \<or> highest_tp s < lowest_tp lone"
proof (rule ccontr)
  assume "\<not> (highest_tp lone < lowest_tp s \<or> highest_tp s < lowest_tp lone)"
  hence reg1: "lowest_tp s \<le> lowest_tp lone" and reg2: "lowest_tp lone \<le> highest_tp s"
    using single by auto
  from region_output_overlap[OF wf_s wf_lone single reg1 reg2]
  have "lowest_out lone \<le> highest_out s \<and> lowest_out s \<le> highest_out lone + 1" .
  hence "is_connected Temporal.Past lone s"
    using is_connected_eq_output_overlap[OF wf_lone wf_s] by simp
  with ncon show False ..
qed

lemma wf_Sats_insert_beta_in_sats:                (* on-key \<beta>: this is the heart *)
  assumes wf:       "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and pseq_inv: "set pseq = {j. (proj v, j) \<in> ooov\<alpha>}"
      and pseq_dst: "distinct pseq"
      and wfobs:    "wf_obs_seq obs"
  shows "wf_Sats Temporal.Past proj I obs ooov\<alpha> (insert (v, i) ooov\<beta>) v
           (fst (insert_beta_in_sats sats Temporal.Past i I obs pseq))"
proof -
  let ?\<beta>' = "insert (v, i) ooov\<beta>"
  obtain res ov where cs: "compute_sat Temporal.Past i I obs pseq = (res, ov)"
    by (cases "compute_sat Temporal.Past i I obs pseq") auto

  (* unpack base wf_Sats *)
  have wf_act: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
    using wf by (simp add: wf_Sats_def)
  have sorted_tp: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
    using wf by (simp add: wf_Sats_def)
  have sorted_p: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats)"
    using wf by (simp add: wf_Sats_def)
  have nov: "\<not> overlap (active sats) Temporal.Past" using wf by (simp add: wf_Sats_def)
  have park_beta\<beta>_base: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" using wf by (simp add: wf_Sats_def)
  have park_beta\<beta>': "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ?\<beta>'" using park_beta\<beta>_base by blast
  have c6_base:
    "\<forall>i' j. (v,i',j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow>
       (if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k
        then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
        else \<exists>s\<in>set (parked sats). beta_tp s = j)"
    using wf apply (simp add: wf_Sats_def)
    by (metis atLeastAtMost_iff)
  have wf_act': "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ?\<beta>' v s"
    using wf_act wf_Sat_insert_beta_any by blast
  have seq_eq_off: "\<And>i' j. j \<noteq> i \<Longrightarrow>
      ((v,i',j) \<in> SEQ proj ooov\<alpha> ?\<beta>') = ((v,i',j) \<in> SEQ proj ooov\<alpha> ooov\<beta>)"
    by (auto simp: SEQ_def)

  show ?thesis
  proof (cases res)
    case (Inl seq_val)
    have ov_empty: "ov = Empty" using cs Inl by (auto simp: compute_sat_def Let_def split: if_splits)
    have seq_eq: "seq_val = Seq i (up (get_pseq Temporal.Past i pseq))"
      using cs Inl by (auto simp: compute_sat_def Let_def split: if_splits)
    have beta_seq: "beta_tp seq_val = i" using seq_eq by simp
    let ?parked' = "sort_key beta_tp (parked sats @ [seq_val])"
    show ?thesis
    proof (cases "list_ex (\<lambda>s. beta_tp s = beta_tp seq_val) (parked sats)")
      case True
      then obtain s0 where s0: "s0 \<in> set (parked sats)" "beta_tp s0 = beta_tp seq_val"
        by (auto simp: list_ex_iff)
      have in\<beta>: "(v, i) \<in> ooov\<beta>" using park_beta\<beta>_base s0 beta_seq by metis
      have skip: "fst (insert_beta_in_sats sats Temporal.Past i I obs pseq) = sats"
        using cs Inl True by (simp add: insert_beta_in_sats_def insert_into_parked_def Let_def split: prod.split)
      show ?thesis unfolding skip insert_absorb[OF in\<beta>] by (rule wf)
    next
      case False
      have nd0: "\<not> list_ex (\<lambda>s. beta_tp s = beta_tp seq_val) (parked sats)"
        using False by simp
    have result_eq: "fst (insert_beta_in_sats sats Temporal.Past i I obs pseq)
                   = Sats (active sats) ?parked'"
      using cs Inl by (simp add: insert_beta_in_sats_def insert_into_parked_def nd0 Let_def split: prod.split)
    (* c3: parked' is strict-sorted by beta_tp *)
    have fresh': "\<forall>s\<in>set (parked sats). beta_tp s \<noteq> beta_tp seq_val"
      using nd0 by (auto simp: list_ex_iff)
    have d_p: "distinct (map beta_tp (parked sats))"
      using sorted_p
      apply (induct "parked sats")
       apply auto
      using sorted_wrt_map_mono strict_sorted_iff by blast
    let ?ys = "parked sats @ [seq_val]"
    have d_y: "distinct (map beta_tp ?ys)" using d_p fresh' by auto
    have d_z: "distinct (map beta_tp ?parked')"
      by (metis (no_types, lifting) d_y length_map length_sort set_sort
            card_distinct distinct_card set_map)
    have s_z: "sorted (map beta_tp ?parked')" by (rule sorted_sort_key)
    have c3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) ?parked'"
      using sorted_distinct_imp_strict_by_key[OF s_z d_z] .
    (* c6: coverage over ?\<beta>' *)
    have set_parked'_eq: "set ?parked' = insert seq_val (set (parked sats))" by simp
    have cs_Inl: "compute_sat Temporal.Past i I obs pseq = (Inl seq_val, ov)" using cs Inl by simp
    have no_out_i: "\<not> (\<exists>k. (v,k,i) \<in> SEQ proj ooov\<alpha> ?\<beta>'
                         \<and> tp_qualifies I obs i k)"
      using compute_sat_Inl_no_out[where proj=proj and v=v, OF cs_Inl wfobs pseq_inv pseq_dst] by simp
    have c6: "\<forall>i' j. (v,i',j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<longrightarrow>
                (if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k
                 then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                 else \<exists>s\<in>set ?parked'. beta_tp s = j)"
    proof (intro allI impI)
      fix i' j assume seqj: "(v,i',j) \<in> SEQ proj ooov\<alpha> ?\<beta>'"
      show "(if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k
             then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
             else \<exists>s\<in>set ?parked'. beta_tp s = j)"
      proof (cases "j = i")
        case True
        have nocond: "\<not> (\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k)"
          using no_out_i True by simp
        have "seq_val \<in> set ?parked' \<and> beta_tp seq_val = j"
          using set_parked'_eq beta_seq True by simp
        hence "\<exists>s\<in>set ?parked'. beta_tp s = j" by blast
        thus ?thesis by (simp add: if_not_P[OF nocond])
      next
        case False
        have eq_tuple: "(v,i',j) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
          using seqj seq_eq_off[OF False] by simp
        have cond_eq: "(\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k)
                     = (\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k)"
          using seq_eq_off[OF False] by blast
        from c6_base eq_tuple
        have base: "(if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k
                     then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                     else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
        show ?thesis
        proof (cases "\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k")
          case True
          with base have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" by simp
          thus ?thesis using True cond_eq by simp
        next
          case False
          with base have "\<exists>s\<in>set (parked sats). beta_tp s = j" by simp
          hence wpark': "\<exists>s\<in>set ?parked'. beta_tp s = j" using set_parked'_eq by auto
          have ncond': "\<not> (\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k)"
            using False cond_eq by simp
          from wpark' show ?thesis by (simp add: if_not_P[OF ncond'])
        qed
      qed
    qed
    have eok_act': "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats_def)
    have run_park': "\<forall>s\<in>set (parked sats). \<forall>k\<in>{beta_tp s + 1..sequence s}. (proj v, k) \<in> ooov\<alpha>"
      using wf by (simp add: wf_Sats_def)
    have run_seqval: "\<forall>k\<in>{beta_tp seq_val + 1..sequence seq_val}. (proj v, k) \<in> ooov\<alpha>"
    proof -
      have sq: "seq_val = Seq i (up (get_pseq Temporal.Past i pseq))"
        using cs_Inl by (auto simp: compute_sat_def Let_def split: if_splits)
      show ?thesis unfolding sq Seq.sel using get_pseq_run_alpha[where proj=proj and v=v, OF pseq_inv]
        by (auto simp: Suc_le_eq)
    qed
    have c_run: "\<forall>s\<in>set ?parked'. \<forall>k\<in>{beta_tp s + 1..sequence s}. (proj v, k) \<in> ooov\<alpha>"
      using run_park' run_seqval set_parked'_eq by auto
    have c8_inl: "\<forall>s\<in>set ?parked'. (v, beta_tp s) \<in> ?\<beta>'"
      using park_beta\<beta>' set_parked'_eq beta_seq by auto
    have c9inl: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats_def)
    show ?thesis
      unfolding result_eq wf_Sats_def Sats.sel
      using wf_act' sorted_tp c3 nov eok_act' c_run c8_inl c6 c9inl by blast
    qed
  next
    case (Inr lone)
    have cs_Inr: "compute_sat Temporal.Past i I obs pseq = (Inr lone, ov)" using cs Inr by simp
    have wf_lone': "wf_Sat Temporal.Past proj I obs ooov\<alpha> ?\<beta>' v lone"
      using compute_sat_Inr_wf_Sat[where proj=proj and v=v, OF cs_Inr wfobs pseq_inv pseq_dst] by simp
    from compute_sat_Inr_shape[OF cs_Inr]
    have lone_shape: "lone = Sat i i (up (get_pseq Temporal.Past i pseq)) (low ov) (up ov)" by simp
    have lone_lt: "lowest_tp lone = i" and lone_ht: "highest_tp lone = i" by (simp_all add: lone_shape)
    have single': "highest_tp lone = lowest_tp lone" using lone_lt lone_ht by simp
    have eok_lone: "sat_endpoints_ok I obs lone"
    proof -
      let ?S = "up (get_pseq Temporal.Past i pseq)"
      from compute_sat_Inr_shape[OF cs_Inr]
      have ov_eq: "ov = qual_band I obs i (get_pseq Temporal.Past i pseq)" and lohi: "low ov \<le> up ov" by auto
      have gp: "get_pseq Temporal.Past i pseq = Range i ?S" by (simp add: get_pseq_def)
      have ne: "ov \<noteq> Empty" using cs_Inr by (auto simp: compute_sat_def Let_def split: if_splits)
      obtain lo hi where ov_R: "ov = Range lo hi" using ne by (cases ov) auto
      have qb: "qual_band I obs i (Ranges.Range i ?S) = Ranges.Range lo hi" using ov_eq gp ov_R by simp
      have lomem: "in_range lo (qual_band I obs i (Ranges.Range i ?S))"
        using qb qual_band_le[OF qb] by (simp add: in_range_def)
      have himem: "in_range hi (qual_band I obs i (Ranges.Range i ?S))"
        using qb qual_band_le[OF qb] by (simp add: in_range_def)
      have loi: "i \<le> lo" and hiS: "hi \<le> ?S"
        using qual_band_in_range[OF wfobs] lomem himem by (auto simp: in_range_def)
      show ?thesis unfolding sat_endpoints_ok_def lone_shape Sat.sel
        using qb ov_R loi hiS lohi by auto
    qed
    have eok_act'': "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats_def)
    have run_park'': "\<forall>s\<in>set (parked sats). \<forall>k\<in>{beta_tp s + 1..sequence s}. (proj v, k) \<in> ooov\<alpha>"
      using wf by (simp add: wf_Sats_def)
    have live_act: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
      using wf by (simp add: wf_Sats_def)
    have live_lone: "\<forall>k\<in>{lowest_tp lone + 1 .. lowest_out lone}. (proj v, k) \<in> ooov\<alpha>"
    proof -
      have ho_seq: "lowest_out lone \<le> up (get_pseq Temporal.Past i pseq)"
        using wf_lone' lone_shape by (auto simp: wf_Sat_def wf_Sat_pre_def)
      show ?thesis using lone_lt ho_seq get_pseq_run_alpha[where proj=proj and v=v, OF pseq_inv] by (auto simp: Suc_le_eq)
    qed
    (* lone produces output exactly at tp i: active_beta over ?\<beta>' holds at i *)
    have lone_out: "{lowest_out lone..highest_out lone}
          = {q. \<exists>j'. (v,q,j') \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> lowest_tp lone \<le> j' \<and> j' \<le> highest_tp lone
                     \<and> tp_qualifies I obs j' q}"
      using wf_lone' by (simp add: wf_Sat_def)
    have lone_lohi: "lowest_out lone \<le> highest_out lone"
      using wf_lone' by (simp add: wf_Sat_def wf_Sat_pre_def)
    have cond_i: "\<exists>k. (v,k,i) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs i k"
    proof -
      have "lowest_out lone \<in> {lowest_out lone..highest_out lone}" using lone_lohi by simp
      with lone_out obtain j' where
        H: "(v, lowest_out lone, j') \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> lowest_tp lone \<le> j' \<and> j' \<le> highest_tp lone
            \<and> tp_qualifies I obs j' (lowest_out lone)" by blast
      have "j' = i" using H lone_lt lone_ht by simp
      with H show ?thesis by auto
    qed
    have result_eq: "fst (insert_beta_in_sats sats Temporal.Past i I obs pseq)
                   = Sats (fst (insert_into_active_inner Temporal.Past (active sats) lone True)) (parked sats)"
      using cs_Inr
      by (simp add: insert_beta_in_sats_def insert_into_active_def Let_def split: prod.split)
    let ?conn = "map (\<lambda>sa. is_connected Temporal.Past lone sa \<or> is_connected Temporal.Past sa lone) (active sats)"
    show ?thesis
    proof (cases "list_all Not ?conn")
      case True
      have no_conn: "\<forall>s\<in>set (active sats). \<not> is_connected Temporal.Past lone s \<and> \<not> is_connected Temporal.Past s lone"
        using True by (auto simp: list_all_iff)
      have inner_eq: "fst (insert_into_active_inner Temporal.Past (active sats) lone True)
                    = sort_key highest_tp (active sats @ [lone])"
        using True by (simp add: insert_into_active_inner_def Let_def)
      have set_act'_eq: "set (sort_key highest_tp (active sats @ [lone])) = insert lone (set (active sats))" by simp
      have dr': "\<forall>s\<in>set (active sats). highest_tp lone < lowest_tp s \<or> highest_tp s < lowest_tp lone"
      proof
        fix s assume s_in: "s \<in> set (active sats)"
        have wfs': "wf_Sat Temporal.Past proj I obs ooov\<alpha> ?\<beta>' v s" using wf_act' s_in by blast
        have nc: "\<not> is_connected Temporal.Past lone s" using no_conn s_in by blast
        show "highest_tp lone < lowest_tp s \<or> highest_tp s < lowest_tp lone"
          by (rule no_conn_single_imp_off_region[OF wfs' wf_lone' single' nc])
      qed
      from wf_Sats_insert_into_active_no_overlap_struct[OF wf_act' sorted_tp nov wf_lone' no_conn dr']
      have c1: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). wf_Sat Temporal.Past proj I obs ooov\<alpha> ?\<beta>' v s"
        and c2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (sort_key highest_tp (active sats @ [lone]))"
        and c4: "\<not> overlap (sort_key highest_tp (active sats @ [lone])) Temporal.Past" by auto
      have c6: "\<forall>i' j. (v,i',j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<longrightarrow>
                  (if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k
                   then \<exists>s\<in>set (sort_key highest_tp (active sats @ [lone])). j \<in> {lowest_tp s..highest_tp s}
                   else \<exists>s\<in>set (parked sats). beta_tp s = j)"
      proof (intro allI impI)
        fix i' j assume seqj: "(v,i',j) \<in> SEQ proj ooov\<alpha> ?\<beta>'"
        show "(if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k
               then \<exists>s\<in>set (sort_key highest_tp (active sats @ [lone])). j \<in> {lowest_tp s..highest_tp s}
               else \<exists>s\<in>set (parked sats). beta_tp s = j)"
        proof (cases "j = i")
          case True
          have condj: "\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k"
            using cond_i True by simp
          have "lone \<in> set (sort_key highest_tp (active sats @ [lone])) \<and> j \<in> {lowest_tp lone..highest_tp lone}"
            using set_act'_eq lone_lt lone_ht True by simp
          hence "\<exists>s\<in>set (sort_key highest_tp (active sats @ [lone])). j \<in> {lowest_tp s..highest_tp s}" by blast
          thus ?thesis using condj by simp
        next
          case False
          have eq_tuple: "(v,i',j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using seqj seq_eq_off[OF False] by simp
          have cond_eq: "(\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k)
                       = (\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k)"
            using seq_eq_off[OF False] by blast
          from c6_base eq_tuple
          have base: "(if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k
                       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
          show ?thesis
          proof (cases "\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k")
            case True
            with base have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" by simp
            hence "\<exists>s\<in>set (sort_key highest_tp (active sats @ [lone])). j \<in> {lowest_tp s..highest_tp s}"
              using set_act'_eq by auto
            thus ?thesis using True cond_eq by simp
          next
            case False
            with base have wpark: "\<exists>s\<in>set (parked sats). beta_tp s = j" by simp
            have ncond': "\<not> (\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k)"
              using False cond_eq by simp
            from wpark show ?thesis by (simp add: if_not_P[OF ncond'])
          qed
        qed
      qed
      have c_eok: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). sat_endpoints_ok I obs s"
        using eok_act'' eok_lone set_act'_eq by auto
      have c9no: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
        using live_act live_lone set_act'_eq by auto
      show ?thesis
        unfolding result_eq inner_eq wf_Sats_def Sats.sel
        using c1 c2 sorted_p c4 c_eok run_park'' park_beta\<beta>' c6 c9no by blast
    next
      case False
      have conn_ex: "\<exists>s\<in>set (active sats). is_connected Temporal.Past lone s \<or> is_connected Temporal.Past s lone"
        using False by (auto simp: list_all_iff)
      have inner_eq: "fst (insert_into_active_inner Temporal.Past (active sats) lone True)
                    = fst (merge_sat_into_active Temporal.Past lone ?conn (active sats))"
        using False by (simp add: insert_into_active_inner_def Let_def)
      let ?mid = "map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))"
      have mid_sub: "set ?mid \<subseteq> set (active sats)"
      proof
        fix m assume "m \<in> set ?mid"
        then obtain b where "(b,m) \<in> set (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))" by auto
        hence "(b,m) \<in> set (zip ?conn (active sats))"
          by (meson set_dropWhileD set_takeWhileD)
        thus "m \<in> set (active sats)" by (rule set_zip_rightD)
      qed
      have wf_mid': "\<forall>x\<in>set ?mid. wf_Sat Temporal.Past proj I obs ooov\<alpha> ?\<beta>' v x"
        using wf_act' mid_sub by blast
      have conn_mid: "\<forall>x\<in>set ?mid. is_connected Temporal.Past lone x \<or> is_connected Temporal.Past x lone"
      proof
        fix m assume "m \<in> set ?mid"
        then obtain b where bm: "(b,m) \<in> set (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))" by auto
        from set_takeWhileD[OF bm] have bt: "b" and ind: "(b,m) \<in> set (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))" by auto
        from ind set_dropWhile_subset have "(b,m) \<in> set (zip ?conn (active sats))" by fast
        then have "b = (is_connected Temporal.Past lone m \<or> is_connected Temporal.Past m lone)" by (rule in_zip_map_self)
        with bt show "is_connected Temporal.Past lone m \<or> is_connected Temporal.Past m lone" by simp
      qed
      have single': "lowest_tp lone = highest_tp lone" using lone_lt lone_ht by simp
      have cover': "\<forall>j q. fold min (map lowest_tp ?mid) (lowest_tp lone) \<le> j
                          \<and> j \<le> fold max (map highest_tp ?mid) (highest_tp lone)
                          \<and> (v,q,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j q
                        \<longrightarrow> (\<exists>e\<in>insert lone (set ?mid). lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
      proof (intro allI impI, elim conjE)
        fix j q
        assume jL: "fold min (map lowest_tp ?mid) (lowest_tp lone) \<le> j"
           and jH: "j \<le> fold max (map highest_tp ?mid) (highest_tp lone)"
           and seqj: "(v,q,j) \<in> SEQ proj ooov\<alpha> ?\<beta>'"
           and irq: "tp_qualifies I obs j q"
        show "\<exists>e\<in>insert lone (set ?mid). lowest_tp e \<le> j \<and> j \<le> highest_tp e"
        proof (cases "j = i")
          case True
          have "lowest_tp lone \<le> j \<and> j \<le> highest_tp lone" using lone_lt lone_ht True by simp
          thus ?thesis by blast
        next
          case False
          have seq\<beta>: "(v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using seqj seq_eq_off[OF False] by simp
          have cond: "\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k"
            using seq\<beta> irq by blast
          have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}"
          proof -
            from c6_base seq\<beta>
            have "if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k
                  then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                  else \<exists>s\<in>set (parked sats). beta_tp s = j" by blast
            thus ?thesis using cond by simp
          qed
          then obtain s where sin: "s\<in>set (active sats)" and sj1: "lowest_tp s \<le> j" and sj2: "j \<le> highest_tp s" by auto
          have sep: "(\<forall>x\<in>set (map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))).
                        highest_tp x < lowest_tp (fst (chain_merge Temporal.Past lone ?mid [])))
                   \<and> (\<forall>y\<in>set (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))).
                        highest_tp (fst (chain_merge Temporal.Past lone ?mid [])) < lowest_tp y)"
            by (rule merge_block_region_sep[OF wf_act' sorted_tp nov wf_lone' wfobs conn_ex eok_lone eok_act''])
          have cclt: "lowest_tp (fst (chain_merge Temporal.Past lone ?mid [])) = fold min (map lowest_tp ?mid) (lowest_tp lone)"
            by (rule chain_merge_lowest_tp)
          have ccht: "highest_tp (fst (chain_merge Temporal.Past lone ?mid [])) = fold max (map highest_tp ?mid) (highest_tp lone)"
            by (rule chain_merge_highest_tp)
          have split3: "(map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))) @ ?mid
                      @ (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))) = active sats"
            using active_split3[of ?conn "active sats"] by simp
          have "s \<in> set ?mid"
          proof -
            have "s \<in> set (map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))
                \<or> s \<in> set ?mid
                \<or> s \<in> set (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))))"
              using sin split3 by auto (metis (no_types, lifting) Un_iff list.set_map set_append)
            moreover have "s \<notin> set (map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))"
            proof
              assume "s \<in> set (map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))"
              hence "highest_tp s < lowest_tp (fst (chain_merge Temporal.Past lone ?mid []))" using sep by blast
              with cclt jL sj2 show False by linarith
            qed
            moreover have "s \<notin> set (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))))"
            proof
              assume "s \<in> set (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))))"
              hence "highest_tp (fst (chain_merge Temporal.Past lone ?mid [])) < lowest_tp s" using sep by blast
              with ccht jH sj1 show False by linarith
            qed
            ultimately show ?thesis by blast
          qed
          thus ?thesis using sj1 sj2 by blast
        qed
      qed
      have cc_wf: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ?\<beta>' v (fst (chain_merge Temporal.Past lone ?mid []))"
        by (rule chain_merge_wf_cov[OF wf_lone' wf_mid' conn_mid cover' wfobs])
      from wf_Sats_insert_into_active_merge_struct[OF wf_act' sorted_tp nov cc_wf wf_lone' wfobs conn_ex eok_lone eok_act'']
      have c1: "\<forall>s\<in>set (fst (merge_sat_into_active Temporal.Past lone ?conn (active sats))).
                  wf_Sat Temporal.Past proj I obs ooov\<alpha> ?\<beta>' v s"
        and c2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (merge_sat_into_active Temporal.Past lone ?conn (active sats)))"
        and c4: "\<not> overlap (fst (merge_sat_into_active Temporal.Past lone ?conn (active sats))) Temporal.Past" by auto
      let ?res = "fst (merge_sat_into_active Temporal.Past lone ?conn (active sats))"
      let ?cc = "fst (chain_merge Temporal.Past lone ?mid [])"
      have meq: "?res = (map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))
                        @ [?cc]
                        @ (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))))"
        by (simp add: merge_sat_into_active_def Let_def split: prod.split)
      have split3: "(map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))) @ ?mid
                  @ (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))) = active sats"
        using active_split3[of ?conn "active sats"] by simp
      have cc_lt: "lowest_tp ?cc = fold min (map lowest_tp ?mid) (lowest_tp lone)" by (rule chain_merge_lowest_tp)
      have cc_ht: "highest_tp ?cc = fold max (map highest_tp ?mid) (highest_tp lone)" by (rule chain_merge_highest_tp)
      have cc_in: "?cc \<in> set ?res" using meq by simp
      have reg_lift: "\<And>j. (\<exists>s\<in>set (active sats). lowest_tp s \<le> j \<and> j \<le> highest_tp s) \<or> j = i
                      \<Longrightarrow> \<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}"
      proof -
        fix j assume "(\<exists>s\<in>set (active sats). lowest_tp s \<le> j \<and> j \<le> highest_tp s) \<or> j = i"
        thus "\<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}"
        proof
          assume "\<exists>s\<in>set (active sats). lowest_tp s \<le> j \<and> j \<le> highest_tp s"
          then obtain s where sin: "s\<in>set (active sats)" and sj: "lowest_tp s \<le> j" "j \<le> highest_tp s" by blast
          from sin have "s \<in> set (map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))
                       \<or> s \<in> set ?mid
                       \<or> s \<in> set (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))))"
            using split3 by auto (metis (no_types, lifting) Un_iff list.set_map set_append)
          thus ?thesis
          proof (elim disjE)
            assume "s \<in> set (map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))"
            hence "s \<in> set ?res" using meq by simp
            thus ?thesis using sj by auto
          next
            assume smid: "s \<in> set ?mid"
            have "lowest_tp ?cc \<le> lowest_tp s"
              using cc_lt fold_min_le_elem[OF smid, of lowest_tp "lowest_tp lone"] by simp
            moreover have "highest_tp s \<le> highest_tp ?cc"
              using cc_ht fold_max_ge_elem[OF smid, of highest_tp "highest_tp lone"] by simp
            ultimately have "j \<in> {lowest_tp ?cc..highest_tp ?cc}" using sj by simp
            thus ?thesis using cc_in by blast
          next
            assume "s \<in> set (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))))"
            hence "s \<in> set ?res" using meq by simp
            thus ?thesis using sj by auto
          qed
        next
          assume "j = i"
          have "lowest_tp ?cc \<le> i"
            using cc_lt lone_lt fold_min_le_base[of "map lowest_tp ?mid" "lowest_tp lone"] by simp
          moreover have "i \<le> highest_tp ?cc"
            using cc_ht lone_ht fold_max_ge_base[of "highest_tp lone" "map highest_tp ?mid"] by simp
          ultimately have "j \<in> {lowest_tp ?cc..highest_tp ?cc}" using \<open>j = i\<close> by simp
          thus ?thesis using cc_in by blast
        qed
      qed
      have c6: "\<forall>i' j. (v,i',j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<longrightarrow>
                  (if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k
                   then \<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}
                   else \<exists>s\<in>set (parked sats). beta_tp s = j)"
      proof (intro allI impI)
        fix i' j assume seqj: "(v,i',j) \<in> SEQ proj ooov\<alpha> ?\<beta>'"
        show "(if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k
               then \<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}
               else \<exists>s\<in>set (parked sats). beta_tp s = j)"
        proof (cases "j = i")
          case True
          have condj: "\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k"
            using cond_i True by simp
          have "\<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}" using reg_lift True by blast
          thus ?thesis using condj by simp
        next
          case False
          have eq_tuple: "(v,i',j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using seqj seq_eq_off[OF False] by simp
          have cond_eq: "(\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k)
                       = (\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k)"
            using seq_eq_off[OF False] by blast
          from c6_base eq_tuple
          have base: "(if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k
                       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
          show ?thesis
          proof (cases "\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k")
            case True
            with base have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" by simp
            hence "\<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}" using reg_lift by auto
            thus ?thesis using True cond_eq by simp
          next
            case False
            with base have wpark: "\<exists>s\<in>set (parked sats). beta_tp s = j" by simp
            have ncond': "\<not> (\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k)"
              using False cond_eq by simp
            from wpark show ?thesis by (simp add: if_not_P[OF ncond'])
          qed
        qed
      qed
      have eok_mid: "\<forall>e\<in>insert lone (set ?mid). sat_endpoints_ok I obs e"
        using eok_lone eok_act'' mid_sub by auto
      have eok_cc: "sat_endpoints_ok I obs ?cc"
        by (rule chain_merge_endpoints[OF wfobs cc_wf eok_mid])
      have c_eok: "\<forall>s\<in>set ?res. sat_endpoints_ok I obs s"
        unfolding meq using eok_act'' eok_cc
        by (auto dest!: set_zip_rightD set_takeWhileD set_dropWhile_subset[THEN subsetD])
      have c9mrg: "\<forall>s\<in>set (fst (merge_sat_into_active Temporal.Past lone ?conn (active sats))). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
      proof -
        let ?preM = "map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))"
        let ?postM = "map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))"
        have meq_h: "fst (merge_sat_into_active Temporal.Past lone ?conn (active sats)) = ?preM @ [fst (chain_merge Temporal.Past lone ?mid [])] @ ?postM"
          by (simp add: merge_sat_into_active_def Let_def split: prod.split)
        have sp: "?preM @ ?mid @ ?postM = active sats" using active_split3[of ?conn "active sats"] by simp
        have pre_sub: "set ?preM \<subseteq> set (active sats)"
        proof -
          have "set ?preM \<subseteq> set (?preM @ ?mid @ ?postM)" by auto
          thus ?thesis using sp by simp
        qed
        have post_sub: "set ?postM \<subseteq> set (active sats)"
        proof -
          have "set ?postM \<subseteq> set (?preM @ ?mid @ ?postM)" by auto
          thus ?thesis using sp by simp
        qed
        have live_mid: "\<forall>s\<in>set ?mid. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" using live_act mid_sub by blast
        have live_cc: "\<forall>k\<in>{lowest_tp (fst (chain_merge Temporal.Past lone ?mid [])) + 1 .. lowest_out (fst (chain_merge Temporal.Past lone ?mid []))}. (proj v, k) \<in> ooov\<alpha>"
          by (rule chain_merge_run_covered[where proj=proj and v=v, OF live_lone live_mid])
        show ?thesis unfolding meq_h using live_act live_cc pre_sub post_sub by auto
      qed
      show ?thesis
        unfolding result_eq inner_eq wf_Sats_def Sats.sel
        using c1 c2 sorted_p c4 c_eok run_park'' park_beta\<beta>' c6 c9mrg by blast
    qed
  qed
qed  






(* ============ \<alpha>-path (insert_alpha) per-Sat correctness toolkit ============ *)

lemma SEQ_mono_alpha: "A \<subseteq> A' \<Longrightarrow> SEQ proj A B \<subseteq> SEQ proj A' B"
  by (auto simp: SEQ_def)

text \<open>active_beta (\<beta> fires) is monotone in the \<alpha>-set: more \<alpha> \<Longrightarrow> more/longer runs \<Longrightarrow> a firing \<beta> keeps
  firing.  Key for the batch-C5 coverage: a \<beta> active over @{term ooov\<alpha>} stays active over @{term ooov\<alpha>'}.\<close>
lemma active_beta_mono:
  assumes "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and "active_beta proj ooov\<alpha> ooov\<beta> I obs v i"
  shows "active_beta proj ooov\<alpha>' ooov\<beta> I obs v i"
proof -
  from assms(2) obtain i' where "(v, i', i) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
    and "tp_qualifies I obs i i'" by (auto simp: active_beta_def)
  thus ?thesis using SEQ_mono_alpha[OF assms(1)] by (auto simp: active_beta_def)
qed

text \<open>@{const pseq_fn_sat} (Past, fixed: recompute from @{const highest_tp}) preserves the
  Sat skeleton over the grown \<alpha>-set: it only extends @{const seq} along the top \<beta>'s \<alpha>-run.\<close>
lemma pseq_fn_sat_pre:
  assumes pre:  "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>'}"
      and sub:  "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v (pseq_fn_sat Temporal.Past sat pseq')"
proof -
  let ?ht = "highest_tp sat"
  let ?s' = "up (get_pseq Temporal.Past ?ht pseq')"
  have res: "pseq_fn_sat Temporal.Past sat pseq'
             = Sat (lowest_tp sat) ?ht (max (seq sat) ?s') (lowest_out sat) (highest_out sat)"
    by (simp add: pseq_fn_sat_def Let_def)
  from pre have P:
        "lowest_tp sat \<le> ?ht" "lowest_out sat \<le> highest_out sat"
        "lowest_tp sat \<le> seq sat" "lowest_tp sat \<le> lowest_out sat"
        "?ht \<le> highest_out sat" "highest_out sat \<le> seq sat"
        "(v, lowest_tp sat) \<in> ooov\<beta>" "(v, ?ht) \<in> ooov\<beta>"
        "\<forall>k\<in>{lowest_tp sat + 1 .. ?ht - 1}. (proj v, k) \<in> ooov\<alpha> \<or> (v, k) \<in> ooov\<beta>"
        "\<forall>k\<in>{?ht + 1 .. seq sat}. (proj v, k) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Past_unfold)
  have ext: "\<forall>k\<in>{?ht + 1 .. max (seq sat) ?s'}. (proj v, k) \<in> ooov\<alpha>'"
  proof
    fix k assume k: "k \<in> {?ht + 1 .. max (seq sat) ?s'}"
    show "(proj v, k) \<in> ooov\<alpha>'"
    proof (cases "k \<le> seq sat")
      case True thus ?thesis using P(10) k sub by auto
    next
      case False
      hence "?ht < k" "k \<le> ?s'" using k by auto
      thus ?thesis using get_pseq_run_alpha[where proj=proj and v=v, OF inv'] by blast
    qed
  qed
  show ?thesis
    unfolding res wf_Sat_pre_Past_unfold Sat.sel using P sub ext by auto
qed

text \<open>The \<alpha>-run reach @{term "up (get_pseq Temporal.Past tp pseq)"} is monotone in the start tp:
  a run from a lower tp reaches no further than from a higher tp (it either bridges through or
  stops earlier).\<close>
lemma reach_mono:
  assumes inv: "set pseq = {l. (proj v, l) \<in> A}" and dist: "distinct pseq" and jk: "j \<le> k"
  shows "up (get_pseq Temporal.Past j pseq) \<le> up (get_pseq Temporal.Past k pseq)"
proof (cases "up (get_pseq Temporal.Past j pseq) \<le> k")
  case True
  thus ?thesis using up_get_pseq_Past_ge[of k pseq] by simp
next
  case False
  have "\<forall>l. k < l \<and> l \<le> up (get_pseq Temporal.Past j pseq) \<longrightarrow> (proj v, l) \<in> A"
  proof (intro allI impI, elim conjE)
    fix l assume kl: "k < l" and lj: "l \<le> up (get_pseq Temporal.Past j pseq)"
    have "j < l" using kl jk by simp
    thus "(proj v, l) \<in> A" using lj get_pseq_run_alpha[where proj=proj and v=v, OF inv] by blast
  qed
  thus ?thesis using get_pseq_run_complete[where proj=proj and v=v, OF inv dist] by blast
qed

text \<open>For an active Sat the output endpoints are pinned by the extreme \<beta> windows: the lowest
  output is the (reachable) bottom of @{term "lowest_tp"}'s window, the highest the binding
  top of @{term "highest_tp"}'s window/reach.  Maintained by @{const compute_sat}/merge.\<close>
(* sat_endpoints_ok: definition MOVED UP to just before wf_Sats (so wf_Sats can reference it) *)

text \<open>Keystone: the per-Sat \<alpha>-update (extend @{const seq} via @{const pseq_fn_sat}, then
  recompute the output via @{const update_sat}) preserves @{const wf_Sat} over the grown \<alpha>-set.
  obs is fixed (the \<alpha>-path), so the windows are unchanged; only the top reach extends.\<close>
lemma update_sat_alpha_wf:
  assumes wfobs: "wf_obs_seq obs"
      and old:  "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:  "sat_endpoints_ok I obs sat"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:  "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v
           (fst (update_sat Temporal.Past (pseq_fn_sat Temporal.Past sat pseq')
                   (qual_band I obs (lowest_tp sat)
                      (Ranges.Range (lowest_tp sat) (seq (pseq_fn_sat Temporal.Past sat pseq'))))
                   (qual_band I obs (highest_tp sat)
                      (Ranges.Range (lowest_tp sat) (seq (pseq_fn_sat Temporal.Past sat pseq'))))))"
proof -
  let ?lt = "lowest_tp sat" let ?ht = "highest_tp sat"
  from eok obtain a1 b1 a2 b2 where
       apl: "qual_band I obs ?lt (Ranges.Range ?lt (seq sat)) = Ranges.Range a1 b1"
   and aph: "qual_band I obs ?ht (Ranges.Range ?lt (seq sat)) = Ranges.Range a2 b2"
   and lo_eq: "lowest_out sat = max a1 ?lt"
   and ho_eq: "highest_out sat = min b2 (seq sat)"
   and a2ho: "a2 \<le> highest_out sat"
    by (auto simp: sat_endpoints_ok_def)
  define R where "R \<equiv> up (get_pseq Temporal.Past ?ht pseq')"
  have a1lo: "a1 \<le> lowest_out sat" using lo_eq by simp
  have preo: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat" using old by (rule wf_Sat_imp_pre)
  from preo have P:
      "?lt \<le> ?ht" "lowest_out sat \<le> highest_out sat"
      "?lt \<le> seq sat" "?lt \<le> lowest_out sat" "?ht \<le> highest_out sat" "highest_out sat \<le> seq sat"
      "(v, ?lt) \<in> ooov\<beta>" "(v, ?ht) \<in> ooov\<beta>"
      "\<forall>k\<in>{?lt + 1 .. ?ht - 1}. (proj v, k) \<in> ooov\<alpha> \<or> (v, k) \<in> ooov\<beta>"
      "\<forall>k\<in>{?ht + 1 .. seq sat}. (proj v, k) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Past_unfold)
  have outo: "{lowest_out sat .. highest_out sat} =
      {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> ?lt \<le> j \<and> j \<le> ?ht \<and> tp_qualifies I obs j q}"
    using old by (simp add: wf_Sat_def)
  have seqR: "seq sat \<le> R"
  proof -
    have "\<forall>k. ?ht < k \<and> k \<le> seq sat \<longrightarrow> (proj v, k) \<in> ooov\<alpha>'" using P(10) sub by auto
    thus ?thesis unfolding R_def by (rule get_pseq_run_complete[where proj=proj and v=v, OF inv' dist'])
  qed
  have Smax: "max (seq sat) R = R" by (rule max.absorb2[OF seqR])
  have extR: "\<And>k. ?ht < k \<Longrightarrow> k \<le> R \<Longrightarrow> (proj v, k) \<in> ooov\<alpha>'"
    unfolding R_def using get_pseq_run_alpha[where proj=proj and v=v, OF inv'] by blast
  have s'eq: "pseq_fn_sat Temporal.Past sat pseq' = Sat ?lt ?ht R (lowest_out sat) (highest_out sat)"
    by (simp add: pseq_fn_sat_def Let_def R_def[symmetric] Smax)
  let ?prevB = "qual_band I obs ?lt (Ranges.Range ?lt R)"
  let ?currB = "qual_band I obs ?ht (Ranges.Range ?lt R)"
  from qual_band_extend_up[OF apl seqR] obtain b1' where
    apl': "?prevB = Ranges.Range a1 b1'" by blast
  from qual_band_extend_up[OF aph seqR] obtain b2' where
    aph': "?currB = Ranges.Range a2 b2'" and b2b2': "b2 \<le> b2'" by blast
  have hob2': "highest_out sat \<le> b2'" using ho_eq b2b2' by simp
  have b2'mem: "in_range b2' ?currB" using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have b2'q: "tp_qualifies I obs ?ht b2'" and b2'R: "b2' \<le> R"
    using qual_band_in_range[OF wfobs] b2'mem by (auto simp: in_range_def)
  have a2mem: "in_range a2 ?currB" using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs ?ht a2" using qual_band_in_range[OF wfobs] a2mem by auto
  note mwf = approximate_ts_mono_wf[OF wfobs]
  let ?res = "Sat ?lt ?ht R (lowest_out sat) b2'"
  have res_eq: "fst (update_sat Temporal.Past (pseq_fn_sat Temporal.Past sat pseq') ?prevB ?currB) = ?res"
  proof -
    have e1: "max (min a1 (lowest_out sat)) ?lt = lowest_out sat"
      using a1lo lo_eq by simp
    have e2: "min (max b2' (highest_out sat)) R = b2'"
      using hob2' b2'R by simp
    show ?thesis by (simp add: update_sat_def Let_def s'eq apl' aph' e1 e2)
  qed
  have bound: "\<And>q tp. ?lt \<le> tp \<Longrightarrow> tp \<le> ?ht \<Longrightarrow> tp \<le> q \<Longrightarrow>
                 tp_qualifies I obs tp q \<Longrightarrow>
                 (\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>') \<Longrightarrow>
                 lowest_out sat \<le> q \<and> q \<le> b2'"
  proof -
    fix q tp assume jlt: "?lt \<le> tp" and jht: "tp \<le> ?ht" and jq: "tp \<le> q"
       and irj: "tp_qualifies I obs tp q"
       and runq: "\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>'"
    have qR: "q \<le> R"
    proof -
      have "\<forall>k. tp < k \<and> k \<le> q \<longrightarrow> (proj v,k) \<in> ooov\<alpha>'" using runq by auto
      hence "q \<le> up (get_pseq Temporal.Past tp pseq')"
        by (rule get_pseq_run_complete[where proj=proj and v=v, OF inv' dist'])
      also have "\<dots> \<le> R" unfolding R_def using inv' dist' jht by (rule reach_mono)
      finally show ?thesis .
    qed
    have qmem: "in_range q (qual_band I obs tp (Ranges.Range ?lt R))"
      using qual_band_in_range[OF wfobs] irj jlt jq qR by (auto simp: in_range_def)
    then obtain atp btp where qtp: "qual_band I obs tp (Ranges.Range ?lt R) = Ranges.Range atp btp"
      by (cases "qual_band I obs tp (Ranges.Range ?lt R)") (auto simp: in_range_def)
    have qbnd: "atp \<le> q" "q \<le> btp" using qmem qtp by (auto simp: in_range_def)
    have qge: "lowest_out sat \<le> q"
    proof -
      have "a1 \<le> atp" using qual_band_min_anchor_mono[OF wfobs jlt apl' qtp] .
      hence "a1 \<le> q" using qbnd(1) by simp
      moreover have "?lt \<le> q" using jlt jq by simp
      ultimately show ?thesis using lo_eq by simp
    qed
    have qle: "q \<le> b2'"
    proof -
      have "btp \<le> b2'" using qual_band_max_anchor_mono[OF wfobs jht qtp aph'] .
      thus ?thesis using qbnd(2) by simp
    qed
    from qge qle show "lowest_out sat \<le> q \<and> q \<le> b2'" by simp
  qed
  have outeq: "{lowest_out ?res .. highest_out ?res} =
      {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> ?lt \<le> j \<and> j \<le> ?ht \<and> tp_qualifies I obs j q}"
      (is "?L = ?Rt")
  proof (rule set_eqI, rule iffI)
    fix q assume "q \<in> ?L"
    hence ql: "lowest_out sat \<le> q" "q \<le> b2'" by simp_all
    show "q \<in> ?Rt"
    proof (cases "q \<le> highest_out sat")
      case True
      hence "q \<in> {lowest_out sat .. highest_out sat}" using ql(1) by simp
      then obtain j where "(v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" "?lt \<le> j" "j \<le> ?ht"
        "tp_qualifies I obs j q" using outo by blast
      thus ?thesis using SEQ_mono_alpha[OF sub] by blast
    next
      case False
      hence qgt: "highest_out sat < q" by simp
      have "(v,q,?ht) \<in> SEQ proj ooov\<alpha>' ooov\<beta>"
      proof -
        have "?ht \<le> q" using qgt P(5) by simp
        moreover have "\<forall>k\<in>{?ht+1..<q+1}. (proj v,k) \<in> ooov\<alpha>'"
        proof
          fix k assume "k \<in> {?ht+1..<q+1}"
          hence k: "?ht < k" "k \<le> q" by auto
          show "(proj v,k) \<in> ooov\<alpha>'"
          proof (cases "k \<le> seq sat")
            case True thus ?thesis using P(10) sub k(1) by auto
          next
            case False thus ?thesis using extR k ql(2) b2'R by simp
          qed
        qed
        ultimately show ?thesis using P(8) by (auto simp: SEQ_def)
      qed
      moreover have "tp_qualifies I obs ?ht q"
      proof -
        have up: "snd (approximate_ts q obs) \<le> enat (fst (approximate_ts ?ht obs)) + right I"
        proof -
          have "snd (approximate_ts q obs) \<le> snd (approximate_ts b2' obs)"
            using mwf[of q b2'] ql(2) by auto
          moreover have "snd (approximate_ts b2' obs) \<le> enat (fst (approximate_ts ?ht obs)) + right I"
            using b2'q unfolding tp_qualifies_def by auto
          ultimately show ?thesis by (meson order_trans)
        qed
        have low: "left I = 0 \<or> snd (approximate_ts ?ht obs) + enat (left I) \<le> enat (fst (approximate_ts q obs))"
        proof (cases "left I = 0")
          case True thus ?thesis by simp
        next
          case False
          have "snd (approximate_ts ?ht obs) + enat (left I) \<le> enat (fst (approximate_ts a2 obs))"
            using a2q False unfolding tp_qualifies_def by auto
          moreover have "enat (fst (approximate_ts a2 obs)) \<le> enat (fst (approximate_ts q obs))"
            using mwf[of a2 q] a2ho qgt by auto
          ultimately show ?thesis by (meson order_trans)
        qed
        show ?thesis unfolding tp_qualifies_def using low up by simp
      qed
      ultimately show ?thesis using P(1) by auto
    qed
  next
    fix q assume "q \<in> ?Rt"
    then obtain j where sq: "(v,q,j) \<in> SEQ proj ooov\<alpha>' ooov\<beta>" and jl: "?lt \<le> j" and jh: "j \<le> ?ht"
       and ir: "tp_qualifies I obs j q" by blast
    have "j \<le> q" "\<forall>k\<in>{j+1..<q+1}. (proj v,k) \<in> ooov\<alpha>'" using sq by (auto simp: SEQ_def)
    thus "q \<in> ?L" using bound[OF jl jh] ir by auto
  qed
  have rs: "region_subsumes proj I obs ooov\<alpha>' v ?res"
    unfolding region_subsumes_def Sat.sel
  proof (intro allI impI, elim conjE)
    fix tp q assume t1: "?lt \<le> tp" and t2: "tp \<le> ?ht" and t3: "tp \<le> q"
       and ir: "tp_qualifies I obs tp q"
       and run: "\<forall>k\<in>{tp + 1..<q + 1}. (proj v, k) \<in> ooov\<alpha>'"
    show "lowest_out sat \<le> q \<and> q \<le> b2'"
      using bound[OF t1 t2 t3 ir run] by simp
  qed
  have pre': "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v ?res"
    unfolding wf_Sat_pre_Past_unfold Sat.sel
  proof (intro conjI)
    show "?lt \<le> ?ht" by (rule P(1))
    show "lowest_out sat \<le> b2'" using P(2) hob2' by simp
    show "?lt \<le> R" using P(3) seqR by simp
    show "?lt \<le> lowest_out sat" by (rule P(4))
    show "?ht \<le> b2'" using P(5) hob2' by simp
    show "b2' \<le> R" by (rule b2'R)
    show "(v, ?lt) \<in> ooov\<beta>" by (rule P(7))
    show "(v, ?ht) \<in> ooov\<beta>" by (rule P(8))
    show "\<forall>k\<in>{?lt + 1 .. ?ht - 1}. (proj v, k) \<in> ooov\<alpha>' \<or> (v, k) \<in> ooov\<beta>" using P(9) sub by auto
    show "\<forall>k\<in>{?ht + 1 .. R}. (proj v, k) \<in> ooov\<alpha>'" using extR by auto
  qed
  have "wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v ?res"
    using pre' outeq rs by (simp add: wf_Sat_def)
  thus ?thesis using res_eq s'eq by simp
qed

lemma update_sat_alpha_step_wf:
  assumes wfobs: "wf_obs_seq obs"
      and old:  "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:  "sat_endpoints_ok I obs sat"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:  "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v
           (let s' = pseq_fn_sat Temporal.Past sat pseq';
                prev = qual_band I obs (lowest_tp s') (Ranges.Range (lowest_tp s') (seq s'));
                curr = qual_band I obs (highest_tp s') (Ranges.Range (lowest_tp s') (seq s'))
            in if new_output s' prev \<or> new_output s' curr
               then fst (update_sat Temporal.Past s' prev curr) else s')"
proof -
  let ?lt = "lowest_tp sat" and ?ht = "highest_tp sat"
  let ?s' = "pseq_fn_sat Temporal.Past sat pseq'"
  note key = update_sat_alpha_wf[OF wfobs old eok inv' dist' sub]
  from eok obtain a1 b1 a2 b2 where
       apl: "qual_band I obs ?lt (Ranges.Range ?lt (seq sat)) = Ranges.Range a1 b1"
   and aph: "qual_band I obs ?ht (Ranges.Range ?lt (seq sat)) = Ranges.Range a2 b2"
   and lo_eq: "lowest_out sat = max a1 ?lt"
   and ho_eq: "highest_out sat = min b2 (seq sat)"
   and a2ho: "a2 \<le> highest_out sat"
    by (auto simp: sat_endpoints_ok_def)
  define R where "R \<equiv> up (get_pseq Temporal.Past ?ht pseq')"
  have a1lo: "a1 \<le> lowest_out sat" using lo_eq by simp
  have preo: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat" using old by (rule wf_Sat_imp_pre)
  from preo have P:
      "?lt \<le> ?ht" "?lt \<le> lowest_out sat" "lowest_out sat \<le> highest_out sat" "highest_out sat \<le> seq sat"
      "\<forall>k\<in>{?ht + 1 .. seq sat}. (proj v, k) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Past_unfold)
  have seqR: "seq sat \<le> R"
  proof -
    have "\<forall>k. ?ht < k \<and> k \<le> seq sat \<longrightarrow> (proj v, k) \<in> ooov\<alpha>'" using P(5) sub by auto
    thus ?thesis unfolding R_def by (rule get_pseq_run_complete[where proj=proj and v=v, OF inv' dist'])
  qed
  have Smax: "max (seq sat) R = R" by (rule max.absorb2[OF seqR])
  have s'eq: "?s' = Sat ?lt ?ht R (lowest_out sat) (highest_out sat)"
    by (simp add: pseq_fn_sat_def Let_def R_def[symmetric] Smax)
  let ?prevB = "qual_band I obs ?lt (Ranges.Range ?lt R)"
  let ?currB = "qual_band I obs ?ht (Ranges.Range ?lt R)"
  from qual_band_extend_up[OF apl seqR] obtain b1' where
    apl': "?prevB = Ranges.Range a1 b1'" by blast
  from qual_band_extend_up[OF aph seqR] obtain b2' where
    aph': "?currB = Ranges.Range a2 b2'" by blast
  have lets: "(let s' = ?s';
                prev = qual_band I obs (lowest_tp s') (Ranges.Range (lowest_tp s') (seq s'));
                curr = qual_band I obs (highest_tp s') (Ranges.Range (lowest_tp s') (seq s'))
            in if new_output s' prev \<or> new_output s' curr
               then fst (update_sat Temporal.Past s' prev curr) else s')
          = (if new_output ?s' ?prevB \<or> new_output ?s' ?currB
             then fst (update_sat Temporal.Past ?s' ?prevB ?currB) else ?s')"
    by (simp add: Let_def s'eq)
  show ?thesis
  proof (cases "new_output ?s' ?prevB \<or> new_output ?s' ?currB")
    case True
    show ?thesis unfolding lets using True key by (simp add: s'eq)
  next
    case False
    hence ncurr: "\<not> new_output ?s' ?currB" by simp
    have a2mem: "in_range a2 ?currB" using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
    have a2lt: "?lt \<le> a2" using qual_band_in_range[OF wfobs] a2mem by (auto simp: in_range_def)
    have b2'mem: "in_range b2' ?currB" using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
    have b2'R: "b2' \<le> R" using qual_band_in_range[OF wfobs] b2'mem by (auto simp: in_range_def)
    have ovc: "overlapping (Ranges.Range a2 b2') (Ranges.Range ?lt R) = Ranges.Range a2 b2'"
      using a2lt b2'R qual_band_le[OF aph']
      by (simp add: overlapping_def Let_def Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
    have nb: "b2' \<le> highest_out sat"
      using ncurr by (simp add: new_output_def s'eq aph' ovc)
    have hoR: "highest_out sat \<le> R" using P(4) seqR by simp
    have res_id: "fst (update_sat Temporal.Past ?s' ?prevB ?currB) = ?s'"
    proof -
      have e1: "max (min a1 (lowest_out sat)) ?lt = lowest_out sat"
        using a1lo lo_eq by simp
      have e2: "min (max b2' (highest_out sat)) R = highest_out sat"
        using nb hoR by simp
      show ?thesis using s'eq apl' aph' e1 e2 by (simp add: update_sat_def Let_def)
    qed
    have wfs': "wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v ?s'"
      using key res_id by (simp add: s'eq)
    show ?thesis unfolding lets using False wfs' by simp
  qed
qed
 
lemma update_sat_alpha_eok:
  assumes wfobs: "wf_obs_seq obs"
      and old:  "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:  "sat_endpoints_ok I obs sat"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:  "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "sat_endpoints_ok I obs
           (fst (update_sat Temporal.Past (pseq_fn_sat Temporal.Past sat pseq')
                   (qual_band I obs (lowest_tp sat)
                      (Ranges.Range (lowest_tp sat) (seq (pseq_fn_sat Temporal.Past sat pseq'))))
                   (qual_band I obs (highest_tp sat)
                      (Ranges.Range (lowest_tp sat) (seq (pseq_fn_sat Temporal.Past sat pseq'))))))"
proof -
  let ?lt = "lowest_tp sat" let ?ht = "highest_tp sat"
  from eok obtain a1 b1 a2 b2 where
       apl: "qual_band I obs ?lt (Ranges.Range ?lt (seq sat)) = Ranges.Range a1 b1"
   and aph: "qual_band I obs ?ht (Ranges.Range ?lt (seq sat)) = Ranges.Range a2 b2"
   and lo_eq: "lowest_out sat = max a1 ?lt"
   and ho_eq: "highest_out sat = min b2 (seq sat)"
   and a2ho: "a2 \<le> highest_out sat"
    by (auto simp: sat_endpoints_ok_def)
  define R where "R \<equiv> up (get_pseq Temporal.Past ?ht pseq')"
  have a1lo: "a1 \<le> lowest_out sat" using lo_eq by simp
  have preo: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat" using old by (rule wf_Sat_imp_pre)
  from preo have P:
      "?lt \<le> ?ht" "?lt \<le> lowest_out sat" "lowest_out sat \<le> highest_out sat" "highest_out sat \<le> seq sat"
      "\<forall>k\<in>{?ht + 1 .. seq sat}. (proj v, k) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Past_unfold)
  have seqR: "seq sat \<le> R"
  proof -
    have "\<forall>k. ?ht < k \<and> k \<le> seq sat \<longrightarrow> (proj v, k) \<in> ooov\<alpha>'" using P(5) sub by auto
    thus ?thesis unfolding R_def by (rule get_pseq_run_complete[where proj=proj and v=v, OF inv' dist'])
  qed
  have Smax: "max (seq sat) R = R" by (rule max.absorb2[OF seqR])
  have s'eq: "pseq_fn_sat Temporal.Past sat pseq' = Sat ?lt ?ht R (lowest_out sat) (highest_out sat)"
    by (simp add: pseq_fn_sat_def Let_def R_def[symmetric] Smax)
  let ?prevB = "qual_band I obs ?lt (Ranges.Range ?lt R)"
  let ?currB = "qual_band I obs ?ht (Ranges.Range ?lt R)"
  from qual_band_extend_up[OF apl seqR] obtain b1' where
    apl': "?prevB = Ranges.Range a1 b1'" by blast
  from qual_band_extend_up[OF aph seqR] obtain b2' where
    aph': "?currB = Ranges.Range a2 b2'" and b2b2': "b2 \<le> b2'" by blast
  have hob2': "highest_out sat \<le> b2'" using ho_eq b2b2' by simp
  have b2'mem: "in_range b2' ?currB" using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have b2'R: "b2' \<le> R"
    using qual_band_in_range[OF wfobs] b2'mem by (auto simp: in_range_def)
  have res_eq: "fst (update_sat Temporal.Past (pseq_fn_sat Temporal.Past sat pseq') ?prevB ?currB)
                = Sat ?lt ?ht R (lowest_out sat) b2'"
  proof -
    have e1: "max (min a1 (lowest_out sat)) ?lt = lowest_out sat"
      using a1lo lo_eq by simp
    have e2: "min (max b2' (highest_out sat)) R = b2'"
      using hob2' b2'R by simp
    show ?thesis by (simp add: update_sat_def Let_def s'eq apl' aph' e1 e2)
  qed
  have a2le: "a2 \<le> b2'" using a2ho hob2' by simp
  have minb2': "min b2' R = b2'" using b2'R by simp
  show ?thesis
    using res_eq s'eq apl' aph' lo_eq a2le minb2'
    unfolding sat_endpoints_ok_def
    by auto
qed

lemma update_sat_alpha_step_eok:
  assumes wfobs: "wf_obs_seq obs"
      and old:  "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:  "sat_endpoints_ok I obs sat"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:  "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "sat_endpoints_ok I obs
           (let s' = pseq_fn_sat Temporal.Past sat pseq';
                prev = qual_band I obs (lowest_tp s') (Ranges.Range (lowest_tp s') (seq s'));
                curr = qual_band I obs (highest_tp s') (Ranges.Range (lowest_tp s') (seq s'))
            in if new_output s' prev \<or> new_output s' curr
               then fst (update_sat Temporal.Past s' prev curr) else s')"
proof -
  let ?lt = "lowest_tp sat" and ?ht = "highest_tp sat"
  let ?s' = "pseq_fn_sat Temporal.Past sat pseq'"
  note keyeok = update_sat_alpha_eok[OF wfobs old eok inv' dist' sub]
  from eok obtain a1 b1 a2 b2 where
       apl: "qual_band I obs ?lt (Ranges.Range ?lt (seq sat)) = Ranges.Range a1 b1"
   and aph: "qual_band I obs ?ht (Ranges.Range ?lt (seq sat)) = Ranges.Range a2 b2"
   and lo_eq: "lowest_out sat = max a1 ?lt"
   and ho_eq: "highest_out sat = min b2 (seq sat)"
   and a2ho: "a2 \<le> highest_out sat"
    by (auto simp: sat_endpoints_ok_def)
  define R where "R \<equiv> up (get_pseq Temporal.Past ?ht pseq')"
  have a1lo: "a1 \<le> lowest_out sat" using lo_eq by simp
  have preo: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat" using old by (rule wf_Sat_imp_pre)
  from preo have P:
      "?lt \<le> ?ht" "?lt \<le> lowest_out sat" "lowest_out sat \<le> highest_out sat" "highest_out sat \<le> seq sat"
      "\<forall>k\<in>{?ht + 1 .. seq sat}. (proj v, k) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Past_unfold)
  have seqR: "seq sat \<le> R"
  proof -
    have "\<forall>k. ?ht < k \<and> k \<le> seq sat \<longrightarrow> (proj v, k) \<in> ooov\<alpha>'" using P(5) sub by auto
    thus ?thesis unfolding R_def by (rule get_pseq_run_complete[where proj=proj and v=v, OF inv' dist'])
  qed
  have Smax: "max (seq sat) R = R" by (rule max.absorb2[OF seqR])
  have s'eq: "?s' = Sat ?lt ?ht R (lowest_out sat) (highest_out sat)"
    by (simp add: pseq_fn_sat_def Let_def R_def[symmetric] Smax)
  let ?prevB = "qual_band I obs ?lt (Ranges.Range ?lt R)"
  let ?currB = "qual_band I obs ?ht (Ranges.Range ?lt R)"
  from qual_band_extend_up[OF apl seqR] obtain b1' where
    apl': "?prevB = Ranges.Range a1 b1'" by blast
  from qual_band_extend_up[OF aph seqR] obtain b2' where
    aph': "?currB = Ranges.Range a2 b2'" and b2b2': "b2 \<le> b2'" by blast
  have hob2': "highest_out sat \<le> b2'" using ho_eq b2b2' by simp
  have b2'mem: "in_range b2' ?currB" using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have b2'R: "b2' \<le> R"
    using qual_band_in_range[OF wfobs] b2'mem by (auto simp: in_range_def)
  have lets: "(let s' = ?s';
                prev = qual_band I obs (lowest_tp s') (Ranges.Range (lowest_tp s') (seq s'));
                curr = qual_band I obs (highest_tp s') (Ranges.Range (lowest_tp s') (seq s'))
            in if new_output s' prev \<or> new_output s' curr
               then fst (update_sat Temporal.Past s' prev curr) else s')
          = (if new_output ?s' ?prevB \<or> new_output ?s' ?currB
             then fst (update_sat Temporal.Past ?s' ?prevB ?currB) else ?s')"
    by (simp add: Let_def s'eq)
  show ?thesis
  proof (cases "new_output ?s' ?prevB \<or> new_output ?s' ?currB")
    case True
    show ?thesis unfolding lets using True keyeok by (simp add: s'eq)
  next
    case False
    hence ncurr: "\<not> new_output ?s' ?currB" by simp
    have a2mem: "in_range a2 ?currB" using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
    have a2lt: "?lt \<le> a2" using qual_band_in_range[OF wfobs] a2mem by (auto simp: in_range_def)
    have ovc: "overlapping (Ranges.Range a2 b2') (Ranges.Range ?lt R) = Ranges.Range a2 b2'"
      using a2lt b2'R qual_band_le[OF aph']
      by (simp add: overlapping_def Let_def Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
    have nb: "b2' \<le> highest_out sat"
      using ncurr by (simp add: new_output_def s'eq aph' ovc)
    have hoeq': "highest_out sat = b2'" using nb hob2' by simp
    have minb2': "min b2' R = b2'" using b2'R by simp
    have "sat_endpoints_ok I obs ?s'"
      unfolding sat_endpoints_ok_def s'eq Sat.sel
      using apl' aph' lo_eq hoeq' minb2' a2ho by auto
    thus ?thesis unfolding lets using False by simp
  qed
qed

text \<open>The set of Sats produced by @{const split_on_opt_time_active} (kept @{term old} \<union> updated
  @{term new}) is exactly the per-element transform applied to every input Sat, plus the initial
  accumulators.  Order-/accumulator-independent, no @{const wf_Sat} needed.\<close>
lemma split_active_set:
  "set (fst (split_on_opt_time_active Temporal.Past xs old new acc obs I))
     \<union> set (fst (snd (split_on_opt_time_active Temporal.Past xs old new acc obs I)))
   = (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
              \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
          then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                              (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
          else e) ` set xs \<union> set old \<union> set new"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons e es)
  show ?case
  proof (cases "new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))")
    case True
    have sp: "split_on_opt_time_active Temporal.Past (e#es) old new acc obs I
          = split_on_opt_time_active Temporal.Past es old
              (fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                              (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) # new)
              (remdups (snd (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                              (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) @ acc)) obs I"
      using True by (simp add: Let_def case_prod_beta)
    show ?thesis unfolding sp using Cons.IH True by auto
  next
    case False
    have sp: "split_on_opt_time_active Temporal.Past (e#es) old new acc obs I
          = split_on_opt_time_active Temporal.Past es (old @ [e]) new acc obs I"
      using False by (simp add: Let_def)
    show ?thesis unfolding sp using Cons.IH[of "old @ [e]" new acc] False by auto
  qed
qed

text \<open>After the split-order fix (kept accumulated by @{term "old @ [e]"}), the KEPT-active list is
  exactly @{term old} followed by the in-order filter of the non-firing input Sats.  Hence with
  @{term "old = []"} it is a sublist of the input, so it INHERITS sortedness and non-overlap.\<close>
lemma split_active_filter:
  "fst (split_on_opt_time_active Temporal.Past xs old new acc obs I)
     = old @ filter (\<lambda>e. \<not> (new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                            \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))) xs"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons e es)
  show ?case
  proof (cases "new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))")
    case True
    have sp: "split_on_opt_time_active Temporal.Past (e#es) old new acc obs I
          = split_on_opt_time_active Temporal.Past es old
              (fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                              (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) # new)
              (remdups (snd (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                              (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) @ acc)) obs I"
      using True by (simp add: Let_def case_prod_beta)
    show ?thesis unfolding sp using Cons.IH True by simp
  next
    case False
    have sp: "split_on_opt_time_active Temporal.Past (e#es) old new acc obs I
          = split_on_opt_time_active Temporal.Past es (old @ [e]) new acc obs I"
      using False by (simp add: Let_def)
    show ?thesis unfolding sp using Cons.IH[of "old @ [e]" new acc] False by simp
  qed
qed

lemma split_active_kept_sublist:
  "fst (split_on_opt_time_active Temporal.Past xs [] new acc obs I)
     = filter (\<lambda>e. \<not> (new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                      \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))) xs"
  by (simp add: split_active_filter)

text \<open>@{const pseq_fn_sat} only rewrites the @{const seq} (reach) field; it preserves all four
  GEOMETRIC fields (tp-region endpoints and output hull), so mapping it over the active list keeps
  C2 region-sortedness and the output hull verbatim.  @{const pseq_fn_seq} keeps @{const beta_tp}.\<close>
lemma pseq_fn_sat_geom:
  "lowest_tp  (pseq_fn_sat mode s p) = lowest_tp s"
  "highest_tp (pseq_fn_sat mode s p) = highest_tp s"
  "lowest_out (pseq_fn_sat mode s p) = lowest_out s"
  "highest_out(pseq_fn_sat mode s p) = highest_out s"
  by (simp_all add: pseq_fn_sat_def Let_def)

lemma pseq_fn_seq_beta_tp:
  "beta_tp (pseq_fn_seq mode s p) = beta_tp s"
  by (simp add: pseq_fn_seq_def Let_def)

lemma sorted_map_pseq_fn_sat:
  "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) xs \<Longrightarrow>
   sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (map (\<lambda>s. pseq_fn_sat mode s p) xs)"
  by (induction xs) (auto simp: pseq_fn_sat_geom)

text \<open>C4 for the kept-active base: the split's kept output on the pseq_fn_sat-mapped active list is a
  filter of that mapped list (split_active_kept_sublist).  The strict output gap of the original active
  list (out_gap_sorted) is preserved by the output-fixing map and by filter, and (with the kept Sats wf
  over the grown alpha-set) re-yields non-overlap via out_gap_imp_no_overlap.\<close>
lemma no_overlap_kept_active:
  assumes wfa:    "\<forall>x\<in>set acts. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      and srt:    "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) acts"
      and nov:    "\<not> overlap acts Temporal.Past"
      and wfobs:  "wf_obs_seq obs"
      and keptwf: "\<forall>x\<in>set (fst (split_on_opt_time_active Temporal.Past
                       (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts) [] [] [] obs I)).
                   wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v x"
  shows "\<not> overlap (fst (split_on_opt_time_active Temporal.Past
                     (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts) [] [] [] obs I)) Temporal.Past"
proof -
  let ?Q = "\<lambda>e. \<not> (new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                   \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))"
  have keq: "fst (split_on_opt_time_active Temporal.Past
               (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts) [] [] [] obs I)
           = filter ?Q (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts)"
    by (rule split_active_kept_sublist)
  have ga: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) acts"
    by (rule out_gap_sorted[OF wfa srt nov wfobs])
  have gm: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts)"
    using ga by (simp add: sorted_wrt_map pseq_fn_sat_geom)
  have gf: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b)
              (filter ?Q (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts))"
    by (rule sorted_wrt_filter_keep[OF gm])
  show ?thesis unfolding keq
    by (rule out_gap_imp_no_overlap[OF keptwf[unfolded keq] gf])
qed

text \<open>C2 for the kept-active base: region-sortedness survives the output-preserving pseq_fn map and the filter.\<close>
lemma sorted_kept_active:
  assumes "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) acts"
  shows "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y)
           (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts) [] [] [] obs I))"
proof -
  have "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts)"
    by (rule sorted_map_pseq_fn_sat[OF assms])
  hence "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y)
           (filter (\<lambda>e. \<not> (new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                           \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))))
            (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts))"
    by (rule sorted_wrt_filter_keep)
  thus ?thesis unfolding split_active_kept_sublist .
qed

text \<open>\<alpha>-path active fold: every produced Sat (kept or updated) is @{const wf_Sat} over the grown
  \<alpha>-set, given each ORIGINAL active Sat is @{const wf_Sat} (over the old \<alpha>-set) + @{const sat_endpoints_ok},
  and the accumulators start well-formed.  Per-element via @{thm update_sat_alpha_step_wf}.\<close>
lemma split_active_alpha_wf:
  assumes wfobs: "wf_obs_seq obs"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub: "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and sats0wf: "\<forall>s\<in>set sats0. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs s"
      and keptwf: "\<forall>s\<in>set kept. wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
      and updwf:  "\<forall>s\<in>set upd.  wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Past
                          (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) kept upd acc obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past
                          (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) kept upd acc obs I))).
         wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
proof
  fix s
  assume "s \<in> set (fst (split_on_opt_time_active Temporal.Past
                          (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) kept upd acc obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past
                          (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) kept upd acc obs I)))"
  hence "s \<in> (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                      \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                      (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                  else e) ` set (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) \<union> set kept \<union> set upd"
    using split_active_set by blast
  thus "wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
  proof (elim UnE)
    assume "s \<in> (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                         \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                     then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                         (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                     else e) ` set (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0)"
    then obtain s0 where s0in: "s0 \<in> set sats0"
      and seq: "s = (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                             \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                         then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                             (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                         else e) (pseq_fn_sat Temporal.Past s0 pseq')"
      by auto
    have sw: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s0"
     and se: "sat_endpoints_ok I obs s0" using sats0wf s0in by auto
    have s_eq: "s = (let s' = pseq_fn_sat Temporal.Past s0 pseq';
                         prev = qual_band I obs (lowest_tp s') (Ranges.Range (lowest_tp s') (seq s'));
                         curr = qual_band I obs (highest_tp s') (Ranges.Range (lowest_tp s') (seq s'))
                     in if new_output s' prev \<or> new_output s' curr
                        then fst (update_sat Temporal.Past s' prev curr) else s')"
      using seq by (simp add: Let_def)
    show "wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
      unfolding s_eq by (rule update_sat_alpha_step_wf[OF wfobs sw se inv' dist' sub])
  next
    assume "s \<in> set kept" thus ?thesis using keptwf by blast
  next
    assume "s \<in> set upd" thus ?thesis using updwf by blast
  qed
qed

text \<open>C6 companion of @{thm split_active_alpha_wf}: the same fold also preserves @{const sat_endpoints_ok}
  for every produced Sat — per-element via @{thm update_sat_alpha_step_eok}, accumulators by hypothesis.\<close>
lemma split_active_alpha_eok:
  assumes wfobs: "wf_obs_seq obs"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub: "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and sats0wf: "\<forall>s\<in>set sats0. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs s"
      and kept_eok: "\<forall>s\<in>set kept. sat_endpoints_ok I obs s"
      and upd_eok:  "\<forall>s\<in>set upd.  sat_endpoints_ok I obs s"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Past
                          (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) kept upd acc obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past
                          (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) kept upd acc obs I))).
         sat_endpoints_ok I obs s"
proof
  fix s
  assume "s \<in> set (fst (split_on_opt_time_active Temporal.Past
                          (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) kept upd acc obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past
                          (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) kept upd acc obs I)))"
  hence "s \<in> (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                      \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                      (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                  else e) ` set (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) \<union> set kept \<union> set upd"
    using split_active_set by blast
  thus "sat_endpoints_ok I obs s"
  proof (elim UnE)
    assume "s \<in> (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                         \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                     then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                         (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                     else e) ` set (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0)"
    then obtain s0 where s0in: "s0 \<in> set sats0"
      and seq: "s = (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                             \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                         then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                             (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                         else e) (pseq_fn_sat Temporal.Past s0 pseq')"
      by auto
    have sw: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s0"
     and se: "sat_endpoints_ok I obs s0" using sats0wf s0in by auto
    have s_eq: "s = (let s' = pseq_fn_sat Temporal.Past s0 pseq';
                         prev = qual_band I obs (lowest_tp s') (Ranges.Range (lowest_tp s') (seq s'));
                         curr = qual_band I obs (highest_tp s') (Ranges.Range (lowest_tp s') (seq s'))
                     in if new_output s' prev \<or> new_output s' curr
                        then fst (update_sat Temporal.Past s' prev curr) else s')"
      using seq by (simp add: Let_def)
    show "sat_endpoints_ok I obs s"
      unfolding s_eq by (rule update_sat_alpha_step_eok[OF wfobs sw se inv' dist' sub])
  next
    assume "s \<in> set kept" thus ?thesis using kept_eok by blast
  next
    assume "s \<in> set upd" thus ?thesis using upd_eok by blast
  qed
qed

text \<open>@{const collect_seq} over a contiguous block starting at @{term \<open>Suc tp\<close>} collects all of it.\<close>
lemma collect_seq_upt:
  "collect_seq Temporal.Past tp [Suc tp ..< Suc tp + n] (\<lambda>i x. i + 1 = x) acc
   = acc @ [Suc tp ..< Suc tp + n]"
proof (induction n arbitrary: tp acc)
  case 0 thus ?case by simp
next
  case (Suc n)
  have hd: "[Suc tp ..< Suc tp + Suc n] = Suc tp # [Suc (Suc tp) ..< Suc (Suc tp) + n]"
    by (simp add: upt_conv_Cons)
  have "collect_seq Temporal.Past tp [Suc tp ..< Suc tp + Suc n] (\<lambda>i x. i + 1 = x) acc
        = collect_seq Temporal.Past (Suc tp) [Suc (Suc tp) ..< Suc (Suc tp) + n] (\<lambda>i x. i + 1 = x) (acc @ [Suc tp])"
    unfolding hd by simp
  also have "... = (acc @ [Suc tp]) @ [Suc (Suc tp) ..< Suc (Suc tp) + n]" by (rule Suc.IH)
  also have "... = acc @ [Suc tp ..< Suc tp + Suc n]" unfolding hd by simp
  finally show ?case .
qed

text \<open>Bridge: @{const get_pseq} of a contiguous range is the obvious @{const Range}.  Lets
  @{const compute_sat} on the parked-Seq range be matched to the real \<alpha>-pseq once the
  @{const sequence} field equals the reach.\<close>
lemma get_pseq_upt:
  assumes "tp \<le> S"
  shows "get_pseq Temporal.Past tp [tp ..< Suc S] = Range tp S"
proof -
  have srt: "sort [tp ..< Suc S] = [tp ..< Suc S]" by (rule sorted_sort_id[OF sorted_upt])
  have flt: "filter (\<lambda>i. tp < i) [tp ..< Suc S] = [Suc tp ..< Suc S]"
    using assms by (simp add: upt_conv_Cons del: upt_Suc)
  have rw: "[Suc tp ..< Suc S] = [Suc tp ..< Suc tp + (S - tp)]" using assms by simp
  have len: "length (collect_seq Temporal.Past tp [Suc tp ..< Suc S] (\<lambda>i x. i + 1 = x) []) = S - tp"
    unfolding rw using collect_seq_upt[where tp=tp and n="S - tp" and acc="[]"] by (simp del: upt_Suc)
  show ?thesis using assms len by (simp add: get_pseq_def srt flt del: upt_Suc)
qed

text \<open>\<alpha>-path passive fold: every Sat UNPARKED by @{const split_on_opt_time_passive} (the @{const Inr}
  results of @{const compute_sat}) is @{const wf_Sat} over the grown \<alpha>-set.  Each input parked Seq
  carries the SEQ-REACH invariant @{term \<open>sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')\<close>}
  (its run reaches the ooov\<alpha>'-reach; established by @{const pseq_fn_seq}) and sits at a genuine \<beta>.
  Bridge @{thm get_pseq_upt} matches @{const compute_sat} on the stored range to the real \<alpha>-pseq,
  then @{thm compute_sat_Inr_wf_Sat_mem} applies.  Kept (@{const Inl}) Seqs carry no per-Seq wf
  obligation (their correctness is the C5 completeness clause, handled at compose time).\<close>
lemma split_passive_new_wf:
  assumes wfobs: "wf_obs_seq obs"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
  shows "(\<forall>s\<in>set xs. (v, beta_tp s) \<in> ooov\<beta>
            \<and> sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')) \<Longrightarrow>
         (\<forall>s\<in>set new. wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s) \<Longrightarrow>
         (\<forall>s \<in> set (fst (snd (split_on_opt_time_passive Temporal.Past xs old new acc obs I))).
            wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s)"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons s xs)
  from Cons.prems(1) have beta\<beta>: "(v, beta_tp s) \<in> ooov\<beta>"
    and seqr: "sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')" by auto
  from Cons.prems(1) have restinv: "\<forall>s'\<in>set xs. (v, beta_tp s') \<in> ooov\<beta>
            \<and> sequence s' = up (get_pseq Temporal.Past (beta_tp s') pseq')" by auto
  have tpS: "beta_tp s \<le> sequence s" using seqr by (simp add: up_get_pseq_Past_ge)
  have gp_eq: "get_pseq Temporal.Past (beta_tp s) [beta_tp s ..< Suc (sequence s)]
             = get_pseq Temporal.Past (beta_tp s) pseq'"
  proof -
    have "get_pseq Temporal.Past (beta_tp s) [beta_tp s ..< Suc (sequence s)] = Range (beta_tp s) (sequence s)"
      by (rule get_pseq_upt[OF tpS])
    also have "... = Range (beta_tp s) (up (get_pseq Temporal.Past (beta_tp s) pseq'))" using seqr by simp
    also have "... = get_pseq Temporal.Past (beta_tp s) pseq'" by (simp add: get_pseq_def)
    finally show ?thesis .
  qed
  have cs_eq: "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)]
             = compute_sat Temporal.Past (beta_tp s) I obs pseq'"
    by (simp add: compute_sat_def gp_eq del: upt_Suc)
  obtain seq_sat out where cs: "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)] = (seq_sat, out)"
    by (cases "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)]") auto
  show ?case
  proof (cases seq_sat)
    case (Inr sat_val)
    have cs_pseq: "compute_sat Temporal.Past (beta_tp s) I obs pseq' = (Inr sat_val, out)"
      using cs cs_eq Inr by simp
    have wfval: "wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v sat_val"
      using cs_pseq inv' dist' beta\<beta> by (simp add: compute_sat_Inr_wf_Sat_mem wfobs)
    have new': "\<forall>s\<in>set (sat_val # new). wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
      using wfval Cons.prems(2) by auto
    show ?thesis using Cons.IH[OF restinv new'] cs Inr by (simp add: Let_def)
  next
    case (Inl seq_val)
    show ?thesis using Cons.IH[OF restinv Cons.prems(2)] cs Inl by (simp add: Let_def)
  qed
qed

text \<open>Add-on for the @{const wf_Sats} strengthening: the singleton Sat produced by
  @{const compute_sat} (Inr) satisfies @{const sat_endpoints_ok} (lt=ht=i, both windows are the
  same non-empty @{const Range}, output endpoints pinned to it).  No pseq-invariant needed.\<close>
lemma compute_sat_Inr_endpoints:
  assumes cs: "compute_sat Temporal.Past i I obs pseq = (Inr lone, ov)"
  shows "sat_endpoints_ok I obs lone"
proof -
  let ?S = "up (get_pseq Temporal.Past i pseq)"
  from compute_sat_Inr_shape[OF cs]
  have lone_eq: "lone = Sat i i ?S (low ov) (up ov)"
   and ov_eq:   "ov = qual_band I obs i (get_pseq Temporal.Past i pseq)"
   and lohi:    "low ov \<le> up ov" by auto
  have gp: "get_pseq Temporal.Past i pseq = Range i ?S" by (simp add: get_pseq_def)
  have ne: "ov \<noteq> Empty" using cs by (auto simp: compute_sat_def Let_def split: if_splits)
  obtain lo hi where ov_R: "ov = Range lo hi" using ne by (cases ov) auto
  have qb: "qual_band I obs i (Ranges.Range i ?S) = Ranges.Range lo hi" using ov_eq gp ov_R by simp
  let ?Q = "{k \<in> {i..?S}. tp_qualifies I obs i k}"
  have fin: "finite ?Q" by auto
  have Qne: "?Q \<noteq> {}" and lo_eq2: "lo = Min ?Q" and hi_eq2: "hi = Max ?Q"
    using qb by (auto simp: qual_band_def Let_def split: if_splits)
  have loQ: "lo \<in> ?Q" using lo_eq2 Min_in[OF fin Qne] by simp
  have hiQ: "hi \<in> ?Q" using hi_eq2 Max_in[OF fin Qne] by simp
  have ilo: "i \<le> lo" and hiS: "hi \<le> ?S" using loQ hiQ by auto
  show ?thesis
    unfolding sat_endpoints_ok_def lone_eq Sat.sel
    using qb ov_R ilo hiS lohi by auto
qed

text \<open>C6 companion of @{thm split_passive_new_wf}: the unparked Sats (Inr / @{const compute_sat}) all
  satisfy @{const sat_endpoints_ok} — each via compute_sat_Inr_endpoints (no pseq-invariant needed).\<close>
lemma split_passive_new_eok:
  shows "(\<forall>s\<in>set new. sat_endpoints_ok I obs s) \<Longrightarrow>
         (\<forall>s \<in> set (fst (snd (split_on_opt_time_passive Temporal.Past xs old new acc obs I))).
            sat_endpoints_ok I obs s)"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons s xs)
  obtain seq_sat out where cs: "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)] = (seq_sat, out)"
    by (cases "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)]") auto
  show ?case
  proof (cases seq_sat)
    case (Inr sat_val)
    have eokval: "sat_endpoints_ok I obs sat_val"
      by (rule compute_sat_Inr_endpoints[OF cs[unfolded Inr]])
    have new': "\<forall>s\<in>set (sat_val # new). sat_endpoints_ok I obs s" using eokval Cons.prems by auto
    show ?thesis using Cons.IH[OF new'] cs Inr by (simp add: Let_def case_prod_beta)
  next
    case (Inl seq_val)
    show ?thesis using Cons.IH[OF Cons.prems] cs Inl by (simp add: Let_def case_prod_beta)
  qed
qed

text \<open>The still-parked output (Inl) of @{const split_on_opt_time_passive} has, as its beta_tp list,
  exactly the beta_tps of the still-parked inputs (compute_sat keeps tp = beta_tp), so C3 (sortedness
  by beta_tp) is inherited from the input.\<close>
lemma split_passive_old_beta:
  "map beta_tp (fst (split_on_opt_time_passive Temporal.Past xs old new acc obs I))
   = map beta_tp old @ map beta_tp (filter (\<lambda>s. isl (fst (compute_sat Temporal.Past (beta_tp s) I obs
                                          [beta_tp s ..< Suc (sequence s)]))) xs)"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons s xs)
  obtain seq_sat out where cs: "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)] = (seq_sat, out)"
    by (cases "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)]") auto
  show ?case
  proof (cases seq_sat)
    case (Inl seq_val)
    have bt: "beta_tp seq_val = beta_tp s"
      using cs Inl by (auto simp: compute_sat_def Let_def split: if_splits)
    show ?thesis using Cons.IH cs Inl bt by (simp add: Let_def case_prod_beta)
  next
    case (Inr sat_val)
    show ?thesis using Cons.IH cs Inr by (simp add: Let_def case_prod_beta)
  qed
qed

text \<open>C3 for the still-parked base: region-sortedness by beta_tp survives the passive split.\<close>
lemma sorted_parked_still:
  assumes "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) xs"
  shows "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y)
           (fst (split_on_opt_time_passive Temporal.Past xs [] new acc obs I))"
proof -
  let ?P = "\<lambda>s. isl (fst (compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)]))"
  have e: "map beta_tp (fst (split_on_opt_time_passive Temporal.Past xs [] new acc obs I)) = map beta_tp (filter ?P xs)"
    using split_passive_old_beta[of xs "[]" new acc obs I] by simp
  have "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (filter ?P xs)"
    by (rule sorted_wrt_filter_keep[OF assms])
  hence "sorted_wrt (<) (map beta_tp (filter ?P xs))" by (simp add: sorted_wrt_map)
  hence "sorted_wrt (<) (map beta_tp (fst (split_on_opt_time_passive Temporal.Past xs [] new acc obs I)))"
    using e by simp
  thus ?thesis by (simp add: sorted_wrt_map)
qed

text \<open>C7 lift through the passive split: the still-parked Inl Seqs keep their run (compute_sat on the
  contiguous range [beta_tp .. sequence] reproduces the input Seq, given beta_tp \<le> sequence), so the
  run-in-ooov\<alpha>' property carries over from the inputs to the kept-parked output.\<close>
lemma split_passive_old_run:
  shows "(\<forall>s\<in>set old. \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>') \<Longrightarrow>
         (\<forall>s\<in>set xs. beta_tp s \<le> sequence s \<and> (\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>')) \<Longrightarrow>
         (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past xs old new acc obs I)).
            \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>')"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons s xs)
  obtain seq_sat out where cs: "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)] = (seq_sat, out)"
    by (cases "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)]") auto
  from Cons.prems(2) have sP1: "beta_tp s \<le> sequence s"
    and sP2: "\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>'" by auto
  from Cons.prems(2) have restP: "\<forall>s'\<in>set xs. beta_tp s' \<le> sequence s'
            \<and> (\<forall>k\<in>{beta_tp s' + 1 .. sequence s'}. (proj v, k) \<in> ooov\<alpha>')" by auto
  show ?case
  proof (cases seq_sat)
    case (Inl seq_val)
    have sv_eq: "seq_val = Seq (beta_tp s) (sequence s)"
    proof -
      have a: "seq_val = Seq (beta_tp s) (up (get_pseq Temporal.Past (beta_tp s) [beta_tp s ..< Suc (sequence s)]))"
        using cs Inl by (auto simp: compute_sat_def Let_def split: if_splits)
      have b: "get_pseq Temporal.Past (beta_tp s) [beta_tp s ..< Suc (sequence s)] = Range (beta_tp s) (sequence s)"
        by (rule get_pseq_upt[OF sP1])
      show ?thesis using a b by simp
    qed
    have sv_run: "\<forall>k\<in>{beta_tp seq_val + 1 .. sequence seq_val}. (proj v, k) \<in> ooov\<alpha>'"
      using sv_eq sP2 by simp
    have old': "\<forall>s'\<in>set (old @ [seq_val]). \<forall>k\<in>{beta_tp s' + 1 .. sequence s'}. (proj v, k) \<in> ooov\<alpha>'"
      using Cons.prems(1) sv_run by auto
    show ?thesis using Cons.IH[OF old' restP] cs Inl by (simp add: Let_def case_prod_beta)
  next
    case (Inr sat_val)
    show ?thesis using Cons.IH[OF Cons.prems(1) restP] cs Inr by (simp add: Let_def case_prod_beta)
  qed
qed

text \<open>C8 for the still-parked base: every kept-parked Seq carries a real \<beta> @{term \<open>(v, beta_tp s) \<in> ooov\<beta>\<close>}.
  The kept-parked @{const beta_tp}s are a sub-multiset of @{term old} \<union> @{term xs} (@{thm split_passive_old_beta}),
  both of which carry real \<beta>s by hypothesis.\<close>
lemma split_passive_old_beta\<beta>:
  assumes "\<forall>s\<in>set old. (v, beta_tp s) \<in> ooov\<beta>"
      and "\<forall>s\<in>set xs. (v, beta_tp s) \<in> ooov\<beta>"
  shows "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past xs old new acc obs I)). (v, beta_tp s) \<in> ooov\<beta>"
proof
  fix s assume s: "s \<in> set (fst (split_on_opt_time_passive Temporal.Past xs old new acc obs I))"
  hence "beta_tp s \<in> set (map beta_tp (fst (split_on_opt_time_passive Temporal.Past xs old new acc obs I)))" by simp
  also have "set (map beta_tp (fst (split_on_opt_time_passive Temporal.Past xs old new acc obs I)))
             \<subseteq> beta_tp ` set old \<union> beta_tp ` set xs"
    unfolding split_passive_old_beta by auto
  finally have "beta_tp s \<in> beta_tp ` set old \<union> beta_tp ` set xs" .
  thus "(v, beta_tp s) \<in> ooov\<beta>" using assms by auto
qed

text \<open>Exact characterization of the unparked (firing) output of the passive split: it is the prior
  accumulator @{term new} plus every input Seq whose stored-range @{const compute_sat} fires (Inr).
  Companion to @{thm split_passive_old_beta}; the basis for the batch-C5 parked\<rightarrow>active promotion.\<close>
lemma split_passive_new_set:
  "set (fst (snd (split_on_opt_time_passive Temporal.Past xs old new acc obs I)))
   = set new \<union> {sv. \<exists>s\<in>set xs. \<exists>ov. compute_sat Temporal.Past (beta_tp s) I obs
                                       [beta_tp s ..< Suc (sequence s)] = (Inr sv, ov)}"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons s xs)
  obtain seq_sat out where cs: "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)] = (seq_sat, out)"
    by (cases "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)]") auto
  show ?case
  proof (cases seq_sat)
    case (Inl seq_val)
    have nofire: "{sv. \<exists>s'\<in>set (s # xs). \<exists>ov. compute_sat Temporal.Past (beta_tp s') I obs [beta_tp s' ..< Suc (sequence s')] = (Inr sv, ov)}
                = {sv. \<exists>s'\<in>set xs. \<exists>ov. compute_sat Temporal.Past (beta_tp s') I obs [beta_tp s' ..< Suc (sequence s')] = (Inr sv, ov)}"
      using cs Inl by auto
    show ?thesis using Cons.IH cs Inl nofire by (simp add: Let_def case_prod_beta)
  next
    case (Inr sat_val)
    have fire: "{sv. \<exists>s'\<in>set (s # xs). \<exists>ov. compute_sat Temporal.Past (beta_tp s') I obs [beta_tp s' ..< Suc (sequence s')] = (Inr sv, ov)}
              = insert sat_val {sv. \<exists>s'\<in>set xs. \<exists>ov. compute_sat Temporal.Past (beta_tp s') I obs [beta_tp s' ..< Suc (sequence s')] = (Inr sv, ov)}"
      using cs Inr by auto
    show ?thesis using Cons.IH cs Inr fire by (simp add: Let_def case_prod_beta)
  qed
qed

text \<open>Corollary: a firing input Seq's @{const compute_sat} Sat lands in the unparked output.  With
  @{thm compute_sat_Inr_shape} (the Sat has region @{term \<open>{beta_tp s .. beta_tp s}\<close>}) this gives the
  batch-C5 promotion: a parked \<beta> that fires over the grown \<alpha>-set is covered by the new active list.\<close>
lemma split_passive_new_covers:
  assumes "s \<in> set xs"
      and "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)] = (Inr sat_val, ov)"
  shows "sat_val \<in> set (fst (snd (split_on_opt_time_passive Temporal.Past xs old new acc obs I)))"
  using assms unfolding split_passive_new_set by blast

text \<open>Every unparked (firing) Sat is a POINT: its tp-region is @{term \<open>{beta_tp s .. beta_tp s}\<close>} (a
  promoted parked \<beta> fires a singleton @{const compute_sat} Sat, @{thm compute_sat_Inr_shape}).  This is the
  fact that makes promoted \<beta>s "disjoint-or-nested" w.r.t. the (tp-disjoint) refreshed actives — the NOPART
  hypothesis of fold_preserves_active_wf.\<close>
lemma split_passive_new_points:
  assumes "\<forall>t\<in>set new. lowest_tp t = highest_tp t"
  shows "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past xs old new acc obs I))). lowest_tp s = highest_tp s"
proof
  fix s assume "s \<in> set (fst (snd (split_on_opt_time_passive Temporal.Past xs old new acc obs I)))"
  hence "s \<in> set new \<or> (\<exists>s0\<in>set xs. \<exists>ov. compute_sat Temporal.Past (beta_tp s0) I obs [beta_tp s0 ..< Suc (sequence s0)] = (Inr s, ov))"
    unfolding split_passive_new_set by blast
  thus "lowest_tp s = highest_tp s"
  proof
    assume "s \<in> set new" thus ?thesis using assms by blast
  next
    assume "\<exists>s0\<in>set xs. \<exists>ov. compute_sat Temporal.Past (beta_tp s0) I obs [beta_tp s0 ..< Suc (sequence s0)] = (Inr s, ov)"
    then obtain s0 ov where cs: "compute_sat Temporal.Past (beta_tp s0) I obs [beta_tp s0 ..< Suc (sequence s0)] = (Inr s, ov)" by blast
    from compute_sat_Inr_shape[OF cs] show ?thesis by simp
  qed
qed

text \<open>C7 for one pseq_fn_seq-extended parked run: the extended run (max of the old run and the new
  pseq'-reach) stays inside ooov\<alpha>' — old part via ooov\<alpha> \<subseteq> ooov\<alpha>', new part via get_pseq_run_alpha.\<close>
lemma pseq_fn_seq_run:
  assumes inv': "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and sub: "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and s0run: "\<forall>k\<in>{beta_tp s0 + 1 .. sequence s0}. (proj v, k) \<in> ooov\<alpha>"
  shows "\<forall>k\<in>{beta_tp (pseq_fn_seq Temporal.Past s0 pseq') + 1 .. sequence (pseq_fn_seq Temporal.Past s0 pseq')}.
           (proj v, k) \<in> ooov\<alpha>'"
proof -
  let ?b = "beta_tp s0"
  let ?R = "up (get_pseq Temporal.Past ?b pseq')"
  have seq_eq: "pseq_fn_seq Temporal.Past s0 pseq' = Seq ?b (max (sequence s0) ?R)"
    by (simp add: pseq_fn_seq_def Let_def)
  show ?thesis
    unfolding seq_eq Seq.sel
  proof (intro ballI)
    fix k assume k: "k \<in> {?b + 1 .. max (sequence s0) ?R}"
    hence kb: "?b < k" and kmax: "k \<le> max (sequence s0) ?R" by auto
    show "(proj v, k) \<in> ooov\<alpha>'"
    proof (cases "k \<le> sequence s0")
      case True
      hence "k \<in> {?b + 1 .. sequence s0}" using kb by auto
      thus ?thesis using s0run sub by blast
    next
      case False
      hence kR: "k \<le> ?R" using kmax by simp
      show ?thesis by (rule get_pseq_run_alpha[where proj=proj and v=v, OF inv' kb kR])
    qed
  qed
qed

text \<open>The pseq_fn_seq-extended parked Seq is "ready" for the passive split: its sequence equals the
  full pseq'-reach.  Derivable from C7 (old run \<subseteq> ooov\<alpha> \<subseteq> ooov\<alpha>', so old seq \<le> new reach via
  get_pseq_run_complete) + pseq_fn_seq's max collapsing to the new reach.  (No extra invariant needed.)\<close>
lemma pseq_fn_seq_ready:
  assumes inv': "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and run:   "\<forall>k\<in>{beta_tp s0 + 1 .. sequence s0}. (proj v, k) \<in> ooov\<alpha>"
  shows "sequence (pseq_fn_seq Temporal.Past s0 pseq') = up (get_pseq Temporal.Past (beta_tp s0) pseq')"
proof -
  let ?b = "beta_tp s0"
  let ?R = "up (get_pseq Temporal.Past ?b pseq')"
  have run': "\<forall>m. ?b < m \<and> m \<le> sequence s0 \<longrightarrow> (proj v, m) \<in> ooov\<alpha>'" using run sub by auto
  have "sequence s0 \<le> ?R"
    using run' by (rule get_pseq_run_complete[where proj=proj and v=v, OF inv' dist'])
  hence "max (sequence s0) ?R = ?R" by simp
  thus ?thesis by (simp add: pseq_fn_seq_def Let_def)
qed

text \<open>The recomputed parked list (after the pseq_fn_seq remap onto pseq') satisfies the hypotheses of
  @{thm split_passive_new_wf}: every entry carries a real \<beta> (from C8) and its sequence equals the full
  pseq'-reach (via @{thm pseq_fn_seq_ready} from C7).  This is the bridge letting the unparked Sats be
  wf over the grown \<alpha>-set ooov\<alpha>' in the insert_alpha assembly.\<close>
lemma update_alpha_parked'_ready:
  assumes wf:    "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "\<forall>s\<in>set (map (\<lambda>sat. pseq_fn_seq Temporal.Past sat pseq') (parked sats)).
           (v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
proof
  fix s assume "s \<in> set (map (\<lambda>sat. pseq_fn_seq Temporal.Past sat pseq') (parked sats))"
  then obtain s0 where s0: "s0 \<in> set (parked sats)"
    and s_eq: "s = pseq_fn_seq Temporal.Past s0 pseq'" by auto
  have btp: "beta_tp s = beta_tp s0" using s_eq by (simp add: pseq_fn_seq_beta_tp)
  have C8: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" using wf by (simp add: wf_Sats_def)
  have C7: "\<forall>s\<in>set (parked sats). \<forall>k\<in>{beta_tp s + 1..sequence s}. (proj v, k) \<in> ooov\<alpha>"
    using wf by (simp add: wf_Sats_def)
  have mem: "(v, beta_tp s0) \<in> ooov\<beta>" using C8 s0 by blast
  have run: "\<forall>k\<in>{beta_tp s0 + 1 .. sequence s0}. (proj v, k) \<in> ooov\<alpha>" using C7 s0 by blast
  have seq: "sequence s = up (get_pseq Temporal.Past (beta_tp s0) pseq')"
    using s_eq pseq_fn_seq_ready[where proj=proj and v=v, OF inv' dist' sub run] by simp
  show "(v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
    using mem btp seq by simp
qed

text \<open>Parked side of the \<alpha>-path @{const update_alpha_sats}: the still-parked output (kept Inl Seqs of
  the passive split on the @{const pseq_fn_seq}-remapped parked list) satisfies the parked @{const wf_Sats}
  invariants C3 (\<beta>-sorted), C7 (run \<subseteq> grown \<alpha>-set), C8 (real \<beta>).  Composes @{thm sorted_parked_still},
  @{thm split_passive_old_run}, @{thm split_passive_old_beta\<beta>} with the per-element @{const pseq_fn_seq}
  facts (@{thm pseq_fn_seq_beta_tp}, @{thm pseq_fn_seq_run}, @{thm pseq_fn_seq_ready}, @{thm up_get_pseq_Past_ge}).\<close>
lemma update_alpha_sats_parked_wf:
  assumes wf:    "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  defines parked'_def: "parked' \<equiv> map (\<lambda>sat. pseq_fn_seq Temporal.Past sat pseq') (parked sats)"
  shows "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (fst (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I))
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I)). \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>')
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I)). (v, beta_tp s) \<in> ooov\<beta>)"
proof -
  have pC3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats)" using wf by (simp add: wf_Sats_def)
  have pC7: "\<forall>s\<in>set (parked sats). \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats_def)
  have pC8: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" using wf by (simp add: wf_Sats_def)
  have parked'_sorted: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) parked'"
    using pC3 by (simp add: parked'_def sorted_wrt_map pseq_fn_seq_beta_tp)
  have C3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (fst (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I))"
    by (rule sorted_parked_still[OF parked'_sorted])
  have parked'_ready: "\<forall>s\<in>set parked'. beta_tp s \<le> sequence s \<and> (\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>')"
  proof
    fix s assume "s \<in> set parked'"
    then obtain s0 where s0: "s0 \<in> set (parked sats)" and s_eq: "s = pseq_fn_seq Temporal.Past s0 pseq'"
      by (auto simp: parked'_def)
    have s0run: "\<forall>k\<in>{beta_tp s0 + 1 .. sequence s0}. (proj v, k) \<in> ooov\<alpha>" using pC7 s0 by blast
    have run': "\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>'"
      using s_eq pseq_fn_seq_run[where proj=proj and v=v, OF inv' sub s0run] by simp
    have ready: "sequence s = up (get_pseq Temporal.Past (beta_tp s0) pseq')"
      using s_eq pseq_fn_seq_ready[where proj=proj and v=v, OF inv' dist' sub s0run] by simp
    have bt: "beta_tp s = beta_tp s0" using s_eq by (simp add: pseq_fn_seq_beta_tp)
    have "beta_tp s \<le> sequence s" using ready bt up_get_pseq_Past_ge[of "beta_tp s0" pseq'] by simp
    thus "beta_tp s \<le> sequence s \<and> (\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>')" using run' by blast
  qed
  have C7: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I)). \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>'"
    by (rule split_passive_old_run) (simp_all add: parked'_ready)
  have parked'_beta: "\<forall>s\<in>set parked'. (v, beta_tp s) \<in> ooov\<beta>"
  proof
    fix s assume "s \<in> set parked'"
    then obtain s0 where s0: "s0 \<in> set (parked sats)" and s_eq: "s = pseq_fn_seq Temporal.Past s0 pseq'"
      by (auto simp: parked'_def)
    have "(v, beta_tp s0) \<in> ooov\<beta>" using pC8 s0 by blast
    thus "(v, beta_tp s) \<in> ooov\<beta>" using s_eq by (simp add: pseq_fn_seq_beta_tp)
  qed
  have C8: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I)). (v, beta_tp s) \<in> ooov\<beta>"
    by (rule split_passive_old_beta\<beta>) (simp_all add: parked'_beta)
  show ?thesis using C3 C7 C8 by blast
qed

text \<open>Active-side base of the \<alpha>-path @{const update_alpha_sats}: the kept-active output of the active split
  on the @{const pseq_fn_sat}-remapped active list satisfies C1 (wf over grown \<alpha>-set), C2 (tp-sorted),
  C4 (\<not>overlap), C6 (eok) — exactly the @{term A}-hypotheses that
  needs for the re-insertion fold.  Composes @{thm split_active_alpha_wf}/@{thm split_active_alpha_eok}
  (restricted to the kept component) with @{thm sorted_kept_active} and @{thm no_overlap_kept_active}.\<close>
lemma update_alpha_sats_kept_wf:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  defines active'_def: "active' \<equiv> map (\<lambda>sat. pseq_fn_sat Temporal.Past sat pseq') (active sats)"
  shows "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)). wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))
       \<and> \<not> overlap (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)) Temporal.Past
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)). sat_endpoints_ok I obs s)"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_def)
  have aC2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)" using wf by (simp add: wf_Sats_def)
  have aC4: "\<not> overlap (active sats) Temporal.Past" using wf by (simp add: wf_Sats_def)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats_def)
  have sats0wf: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs s"
    using aC1 aC6 by blast
  have keptupd_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)) \<union> set (fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))). wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
    unfolding active'_def
    by (rule split_active_alpha_wf[where proj=proj and v=v, OF wfobs inv' dist' sub sats0wf]) auto
  have kept_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)). wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
    using keptupd_wf by blast
  have keptupd_eok: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)) \<union> set (fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))). sat_endpoints_ok I obs s"
    unfolding active'_def
    by (rule split_active_alpha_eok[where proj=proj and v=v, OF wfobs inv' dist' sub sats0wf]) auto
  have kept_eok: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)). sat_endpoints_ok I obs s"
    using keptupd_eok by blast
  have kept_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))"
    unfolding active'_def by (rule sorted_kept_active[OF aC2])
  have kept_nov: "\<not> overlap (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)) Temporal.Past"
    unfolding active'_def by (rule no_overlap_kept_active[OF aC1 aC2 aC4 wfobs]) (rule kept_wf[unfolded active'_def])
  show ?thesis using kept_wf kept_sorted kept_nov kept_eok by blast
qed

text \<open>Updates side of the \<alpha>-path @{const update_alpha_sats}: the batch re-inserted by
  @{const apply_updates_list} is @{term \<open>unparked @ updated\<close>} — the firing parked Seqs promoted to Sats
  (@{const split_on_opt_time_passive} new-component) plus the firing active Sats (@{const split_on_opt_time_active}
  new-component).  Every one is @{const wf_Sat} over the grown \<alpha>-set and @{const sat_endpoints_ok}: updated via
  @{thm split_active_alpha_wf}/@{thm split_active_alpha_eok}, unparked via @{thm split_passive_new_wf}
  (hyps from @{thm update_alpha_parked'_ready}) / @{thm split_passive_new_eok}.  These are the @{term updates}
  hypotheses of the re-insertion fold lemma.\<close>
lemma update_alpha_sats_updates_wf:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  defines active'_def: "active' \<equiv> map (\<lambda>sat. pseq_fn_sat Temporal.Past sat pseq') (active sats)"
      and parked'_def: "parked' \<equiv> map (\<lambda>sat. pseq_fn_seq Temporal.Past sat pseq') (parked sats)"
  shows "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I))
               @ fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))).
           wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s \<and> sat_endpoints_ok I obs s"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_def)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats_def)
  have sats0wf: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs s"
    using aC1 aC6 by blast
  (* updated: firing-active new component *)
  have updated_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))). wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
    unfolding active'_def
    using split_active_alpha_wf[where proj=proj and v=v, OF wfobs inv' dist' sub sats0wf, of "[]" "[]" "[]"] by auto
  have updated_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))). sat_endpoints_ok I obs s"
    unfolding active'_def
    using split_active_alpha_eok[where proj=proj and v=v, OF wfobs inv' dist' sub sats0wf, of "[]" "[]" "[]"] by auto
  (* unparked: firing-parked promoted component *)
  have ready': "\<forall>s\<in>set parked'. (v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
    unfolding parked'_def by (rule update_alpha_parked'_ready[OF wf inv' dist' sub])
  have unparked_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I))). wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
    by (rule split_passive_new_wf[where proj=proj and v=v, OF wfobs inv' dist' ready']) simp
  have unparked_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I))). sat_endpoints_ok I obs s"
    by (rule split_passive_new_eok) simp
  show ?thesis using updated_wf updated_eok unparked_wf unparked_eok by auto
qed

text \<open>Coverage bridge (promotion trigger): a parked Seq @{term s} carrying the full ooov\<alpha>'-reach
  (@{term \<open>sequence s = up (get_pseq Past (beta_tp s) pseq')\<close>}) whose \<beta> at @{term \<open>beta_tp s\<close>} is ACTIVE
  over the grown \<alpha>-set FIRES — @{const compute_sat} on its stored range returns @{const Inr}.  From
  @{const active_beta} we get an in-range @{term i'} reachable by the ooov\<alpha>'-run, so @{thm get_pseq_run_complete}
  gives @{term \<open>i' \<le> sequence s\<close>} and @{thm get_pseq_upt} makes the stored range @{term \<open>Range (beta_tp s) (sequence s)\<close>},
  which therefore overlaps the approximation at @{term i'}.  Underlies the batch-C5 coverage / gapfree
  discharge: an active parked \<beta> is promoted (@{thm split_passive_new_covers}) hence covered post-fold.\<close>
lemma active_beta_imp_fires:
  assumes inv': "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and seqr: "sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
      and act:  "active_beta proj ooov\<alpha>' ooov\<beta> I obs v (beta_tp s)"
      and wfobs: "wf_obs_seq obs"
  shows "\<exists>sat_val ov. compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)] = (Inr sat_val, ov)"
proof -
  let ?b = "beta_tp s"
  from act obtain i' where seqt: "(v, i', ?b) \<in> SEQ proj ooov\<alpha>' ooov\<beta>"
    and inr': "tp_qualifies I obs ?b i'" by (auto simp: active_beta_def)
  from seqt have bi': "?b \<le> i'" and run: "\<forall>k\<in>{?b+1..<i'+1}. (proj v, k) \<in> ooov\<alpha>'" by (auto simp: SEQ_def)
  have run': "\<forall>k. ?b < k \<and> k \<le> i' \<longrightarrow> (proj v, k) \<in> ooov\<alpha>'" using run by auto
  have "i' \<le> up (get_pseq Temporal.Past ?b pseq')"
    by (rule get_pseq_run_complete[where proj=proj and v=v, OF inv' dist' run'])
  hence i'seq: "i' \<le> sequence s" using seqr by simp
  have bseq: "?b \<le> sequence s" using bi' i'seq by simp
  have gp: "get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)] = Range ?b (sequence s)" by (rule get_pseq_upt[OF bseq])
  have "in_range i' (qual_band I obs ?b (get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)]))"
    unfolding gp using qual_band_in_range[OF wfobs] inr' bi' i'seq by (auto simp: in_range_def)
  hence ne: "qual_band I obs ?b (get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)]) \<noteq> Empty"
    by (cases "qual_band I obs ?b (get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)])") (auto simp: in_range_def)
  thus ?thesis by (auto simp: compute_sat_def Let_def)
qed

lemma wf_Sats_empty_off:  "v \<notin> fst ` ooov\<beta> \<Longrightarrow> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (Sats [] [])"
  by (auto simp: wf_Sats_def SEQ_def image_iff)

(* ============ \<alpha>-path compose layer: apply_updates_list ============ *)
text \<open>@{const apply_updates_list} threads only the OUTPUT accumulator in its second component;
  its active-list result is an order-faithful @{const foldl} of @{const insert_into_active_inner}.\<close>
lemma apply_updates_list_fst:
  "fst (apply_updates_list mode A updates res)
     = foldl (\<lambda>A x. fst (insert_into_active_inner mode A x False)) A updates"
  by (induction updates arbitrary: A res) (auto simp: case_prod_beta)

text \<open>Route-(ii) active-list bridge: re-inserting a batch of wf+eok, distinct @{term updates} into a wf+eok,
  tp-sorted, \<not>overlapping @{term kept} active list (via @{const apply_updates_list}) yields a wf+eok, tp-sorted,
  \<not>overlapping active list — GIVEN only that the union point-set is pairwise disjoint-or-nested (NOPART) and the
  fold-result clusters are COVERED.  NO tp-disjointness of the updates from kept needed (the relaxed
  @{thm cluster_fold} absorbs tp-nested updates).  Compose: kept\<rightarrow>singleton clusters (@{thm cl_inv_singletons}),
  fold the updates (@{thm cluster_fold}), endpoint (@{thm cl_inv_endpoint_active_wf_gen}), bridge foldl\<leftrightarrow>apply_updates_list
  (@{thm apply_updates_list_fst}).  This is the \<alpha>-path's C1/C2/C4/C6 producer for the new active list.\<close>
lemma fold_preserves_active_wf:
  assumes wfobs: "wf_obs_seq obs"
      and kc1: "\<forall>a\<in>set kept. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v a"
      and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
      and kc4: "\<not> overlap kept Temporal.Past"
      and kc6: "\<forall>a\<in>set kept. sat_endpoints_ok I obs a"
      and uwf: "\<forall>x\<in>set updates. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok I obs x"
      and nopart: "\<forall>a\<in>set kept \<union> set updates. \<forall>b\<in>set kept \<union> set updates.
                     highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
                   \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
                   \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)"
      and cover: "\<And>Css'. cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css' \<Longrightarrow> \<Union> (set Css') = set kept \<union> set updates \<Longrightarrow>
                    (\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>
                        \<longrightarrow> tp_qualifies I obs j q \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e))"
  shows "(\<forall>s\<in>set (fst (apply_updates_list Temporal.Past kept updates [])). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (apply_updates_list Temporal.Past kept updates []))
       \<and> \<not> overlap (fst (apply_updates_list Temporal.Past kept updates [])) Temporal.Past
       \<and> (\<forall>s\<in>set (fst (apply_updates_list Temporal.Past kept updates [])). sat_endpoints_ok I obs s)"
proof -
  have inv0: "cl_inv proj I obs ooov\<alpha> ooov\<beta> v (map (\<lambda>a. {a}) kept)"
    by (rule cl_inv_singletons[OF wfobs kc1 kc2 kc4 kc6])
  obtain Css' where F: "foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Past A x False)) (map set_merge (map (\<lambda>a. {a}) kept)) updates = map set_merge Css'"
    and inv': "cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css'" and un': "\<Union> (set Css') = \<Union> (set (map (\<lambda>a. {a}) kept)) \<union> set updates"
    using cluster_fold[OF wfobs inv0 uwf] by blast
  have msingle: "map set_merge (map (\<lambda>a. {a}) kept) = kept" by (simp add: set_merge_singleton comp_def)
  have un'': "\<Union> (set Css') = set kept \<union> set updates" using un' by auto
  have npp: "\<forall>a\<in>\<Union> (set Css'). \<forall>b\<in>\<Union> (set Css').
              highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
            \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
            \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)"
    using nopart un'' by simp
  have cov': "\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>
                  \<longrightarrow> tp_qualifies I obs j q \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    by (rule cover[OF inv' un''])
  have endpt: "(\<forall>s\<in>set (map set_merge Css'). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (map set_merge Css')
       \<and> \<not> overlap (map set_merge Css') Temporal.Past
       \<and> (\<forall>s\<in>set (map set_merge Css'). sat_endpoints_ok I obs s)"
    by (rule cl_inv_endpoint_active_wf_gen[OF wfobs inv' npp cov'])
  have bridge: "fst (apply_updates_list Temporal.Past kept updates []) = map set_merge Css'"
    using F msingle by (simp add: apply_updates_list_fst)
  show ?thesis using endpt bridge by simp
qed

lemma cover_per_cluster_from_union:
  assumes inv: "cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css'"
      and ucov: "\<forall>j q. (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> tp_qualifies I obs j q
                  \<longrightarrow> (\<exists>e\<in>\<Union> (set Css'). lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
  shows "\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>
            \<longrightarrow> tp_qualifies I obs j q \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
proof (intro ballI allI impI)
  fix S j q assume S: "S \<in> set Css'" and jlo: "Min (lowest_tp ` S) \<le> j" and jhi: "j \<le> Max (highest_tp ` S)"
     and sq: "(v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" and ir: "tp_qualifies I obs j q"
  from ucov sq ir obtain e where eU: "e \<in> \<Union> (set Css')" and je: "lowest_tp e \<le> j \<and> j \<le> highest_tp e" by blast
  from eU obtain S' where S': "S' \<in> set Css'" and eS': "e \<in> S'" by blast
  have finS': "finite S'" using inv S' by (auto simp: cl_inv_def)
  have jlo': "Min (lowest_tp ` S') \<le> j" using eS' finS' je by (meson Min_le finite_imageI imageI le_trans)
  have jhi': "j \<le> Max (highest_tp ` S')" using eS' finS' je by (meson Max_ge finite_imageI imageI le_trans)
  have tpsep: "\<forall>a b. a < b \<longrightarrow> b < length Css' \<longrightarrow> Max (highest_tp`(Css'!a)) < Min (lowest_tp`(Css'!b))"
    using inv unfolding cl_inv_def by blast
  have "S = S'"
  proof (rule ccontr)
    assume ne: "S \<noteq> S'"
    obtain i where i: "i < length Css'" and iS: "Css'!i = S" using S by (meson in_set_conv_nth)
    obtain k where k: "k < length Css'" and kS: "Css'!k = S'" using S' by (meson in_set_conv_nth)
    have ik: "i \<noteq> k" using ne iS kS by auto
    show False
    proof (cases "i < k")
      case True
      have "Max (highest_tp`S) < Min (lowest_tp`S')" using tpsep True k iS kS by auto
      thus False using jhi jlo' by linarith
    next
      case False hence "k < i" using ik by linarith
      have "Max (highest_tp`S') < Min (lowest_tp`S)" using tpsep \<open>k<i\<close> i iS kS by auto
      thus False using jhi' jlo by linarith
    qed
  qed
  thus "\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e" using eS' je by blast
qed

text \<open>Inserting into the active list of a @{const Sats} leaves @{const parked} untouched, so the
  bare-list @{const insert_into_active_inner} is exactly the active component of the @{const Sats}-level
  @{const insert_into_active}.  This lets the @{const foldl} above be discharged by the
  @{const Sats}-level producer @{thm wf_Sats_insert_into_active} one step at a time.\<close>
lemma fst_insert_into_active_Sats:
  "fst (insert_into_active mode (Sats A P) x f) = Sats (fst (insert_into_active_inner mode A x f)) P"
  by (simp add: insert_into_active_def case_prod_beta)

(* wf_Sat_region_overlap_imp_connected moved up (before merge_block_region_sep) to avoid a forward reference — verified *)

text \<open>Re-inserting a batch of region-disjoint, gapfree updates into a @{const wf_Sats} active list
  (the @{const foldl} from @{thm apply_updates_list_fst}) preserves @{const wf_Sats}.  Each step is the
  @{const Sats}-level producer @{thm wf_Sats_insert_into_active}; the two MAINTENANCE leaves —
  that after one merging insert the remaining updates stay region-disjoint from, and gapfree with, the
  new (possibly merged) active list — are the engulfing-prevention facts (a merge only fuses an
  output-connected, hence region-contiguous, cluster, so it cannot swallow a region-distant update;
  any \<beta> inside a bridged gap would violate @{term gapfree}).  Provable from @{thm merge_block_region_sep}
  + the outputs-ordered/region-separation toolkit; now dischargeable via
  @{thm wf_Sat_region_overlap_imp_connected} (region-overlap \<Longrightarrow> connected).\<close>
text \<open>Every Sat in @{const insert_into_active_inner}'s result has its @{const highest_tp} and
  @{const lowest_tp} ACHIEVED by some input in @{term \<open>insert new (set A)\<close>}: originals are themselves;
  the merge hull is a @{const chain_merge}, whose tps are fold-max/fold-min over the cluster (via
  @{thm fold_max_in}/@{thm fold_min_in}), hence achieved by a cluster member.  This lets a gap-pair in
  the fold result map back to a gap-pair of the inputs, so the gapfree precondition shrinks (m5).\<close>
lemma insert_into_active_inner_tp_achieved:
  assumes "e \<in> set (fst (insert_into_active_inner Temporal.Past A new f))"
  shows "(\<exists>e'\<in>insert new (set A). highest_tp e' = highest_tp e)
       \<and> (\<exists>e'\<in>insert new (set A). lowest_tp e' = lowest_tp e)"
proof -
  let ?conn = "map (\<lambda>sa. is_connected Temporal.Past new sa \<or> is_connected Temporal.Past sa new) A"
  show ?thesis
  proof (cases "list_all Not ?conn")
    case True
    hence "e \<in> insert new (set A)" using assms
      by (auto simp: insert_into_active_inner_def Let_def)
    thus ?thesis by auto
  next
    case False
    let ?pre  = "map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn A))"
    let ?mid  = "map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn A)))"
    let ?post = "map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn A)))"
    let ?cc   = "fst (chain_merge Temporal.Past new ?mid [])"
    have meq: "fst (insert_into_active_inner Temporal.Past A new f) = ?pre @ [?cc] @ ?post"
      using False by (simp add: insert_into_active_inner_def merge_sat_into_active_def Let_def split: prod.split)
    have split3: "?pre @ ?mid @ ?post = A" using active_split3[of ?conn A] by simp
    have setA: "set ?pre \<union> set ?mid \<union> set ?post = set A" by (metis split3 set_append Un_assoc)
    from assms meq have ecase: "e \<in> set ?pre \<union> {?cc} \<union> set ?post" by auto
    have htcc: "\<exists>e'\<in>insert new (set A). highest_tp e' = highest_tp ?cc"
    proof -
      have "highest_tp ?cc = fold max (map highest_tp ?mid) (highest_tp new)" by (rule chain_merge_highest_tp)
      moreover have "fold max (map highest_tp ?mid) (highest_tp new) \<in> insert (highest_tp new) (highest_tp ` set ?mid)"
        by (rule fold_max_in)
      moreover have mid_A: "set ?mid \<subseteq> set A" using setA by blast
      ultimately have "highest_tp ?cc \<in> insert (highest_tp new) (highest_tp ` set A)"
        using image_mono[OF mid_A] by auto
      thus ?thesis by auto
    qed
    have ltcc: "\<exists>e'\<in>insert new (set A). lowest_tp e' = lowest_tp ?cc"
    proof -
      have "lowest_tp ?cc = fold min (map lowest_tp ?mid) (lowest_tp new)" by (rule chain_merge_lowest_tp)
      moreover have "fold min (map lowest_tp ?mid) (lowest_tp new) \<in> insert (lowest_tp new) (lowest_tp ` set ?mid)"
        by (rule fold_min_in)
      moreover have mid_A: "set ?mid \<subseteq> set A" using setA by blast
      ultimately have "lowest_tp ?cc \<in> insert (lowest_tp new) (lowest_tp ` set A)"
        using image_mono[OF mid_A] by auto
      thus ?thesis by auto
    qed
    from ecase show ?thesis
    proof (elim UnE)
      assume "e \<in> set ?pre" thus ?thesis using setA by auto
    next
      assume "e \<in> {?cc}" hence "e = ?cc" by simp
      thus ?thesis using htcc ltcc by auto
    next
      assume "e \<in> set ?post" thus ?thesis using setA by auto
    qed
  qed
qed

text \<open>Region-coverage per merge step: a tp covered by some input Sat's region stays covered by some
  output Sat's region.  Sort leaves all regions intact; merge folds the mid block together with new into a single cc
  whose tp-hull (@{thm chain_merge_lowest_tp}/@{thm chain_merge_highest_tp}) contains each element's region.\<close>
lemma insert_into_active_inner_covers:
  assumes ein: "e \<in> insert new (set A)"
      and jin: "j \<in> {lowest_tp e .. highest_tp e}"
  shows "\<exists>e'\<in>set (fst (insert_into_active_inner Temporal.Past A new f)). j \<in> {lowest_tp e' .. highest_tp e'}"
proof -
  let ?conn = "map (\<lambda>sa. is_connected Temporal.Past new sa \<or> is_connected Temporal.Past sa new) A"
  show ?thesis
  proof (cases "list_all Not ?conn")
    case True
    hence eq: "fst (insert_into_active_inner Temporal.Past A new f) = sort_key highest_tp (A @ [new])"
      by (simp add: insert_into_active_inner_def Let_def)
    have "e \<in> set (fst (insert_into_active_inner Temporal.Past A new f))" using ein eq by auto
    thus ?thesis using jin by blast
  next
    case False
    let ?pre  = "map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn A))"
    let ?mid  = "map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn A)))"
    let ?post = "map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn A)))"
    let ?cc   = "fst (chain_merge Temporal.Past new ?mid [])"
    have meq: "fst (insert_into_active_inner Temporal.Past A new f) = ?pre @ [?cc] @ ?post"
      using False by (simp add: insert_into_active_inner_def merge_sat_into_active_def Let_def split: prod.split)
    have split3: "?pre @ ?mid @ ?post = A" using active_split3[of ?conn A] by simp
    have setA: "set ?pre \<union> set ?mid \<union> set ?post = set A" by (metis split3 set_append Un_assoc)
    have cc_lt: "lowest_tp ?cc = fold min (map lowest_tp ?mid) (lowest_tp new)" by (rule chain_merge_lowest_tp)
    have cc_ht: "highest_tp ?cc = fold max (map highest_tp ?mid) (highest_tp new)" by (rule chain_merge_highest_tp)
    have cc_in: "?cc \<in> set (fst (insert_into_active_inner Temporal.Past A new f))" using meq by simp
    have cc_cov_new: "{lowest_tp new .. highest_tp new} \<subseteq> {lowest_tp ?cc .. highest_tp ?cc}"
    proof -
      have "lowest_tp ?cc \<le> lowest_tp new"
        using cc_lt fold_min_le_base[of "map lowest_tp ?mid" "lowest_tp new"] by simp
      moreover have "highest_tp new \<le> highest_tp ?cc"
        using cc_ht fold_max_ge_base[of "highest_tp new" "map highest_tp ?mid"] by simp
      ultimately show ?thesis by auto
    qed
    have cc_cov_mid: "\<And>m. m\<in>set ?mid \<Longrightarrow> {lowest_tp m .. highest_tp m} \<subseteq> {lowest_tp ?cc .. highest_tp ?cc}"
    proof -
      fix m assume em: "m \<in> set ?mid"
      have "lowest_tp ?cc \<le> lowest_tp m" using cc_lt fold_min_le_elem[OF em] by simp
      moreover have "highest_tp m \<le> highest_tp ?cc" using cc_ht fold_max_ge_elem[OF em] by simp
      ultimately show "{lowest_tp m .. highest_tp m} \<subseteq> {lowest_tp ?cc .. highest_tp ?cc}" by auto
    qed
    from ein have "e = new \<or> e \<in> set A" by auto
    thus ?thesis
    proof
      assume "e = new"
      hence "j \<in> {lowest_tp ?cc .. highest_tp ?cc}" using jin cc_cov_new by auto
      thus ?thesis using cc_in by blast
    next
      assume "e \<in> set A"
      with setA have "e \<in> set ?pre \<or> e \<in> set ?mid \<or> e \<in> set ?post" by blast
      thus ?thesis
      proof (elim disjE)
        assume "e \<in> set ?pre" thus ?thesis using jin meq by auto
      next
        assume em: "e \<in> set ?mid"
        hence "j \<in> {lowest_tp ?cc .. highest_tp ?cc}" using jin cc_cov_mid[OF em] by auto
        thus ?thesis using cc_in by blast
      next
        assume "e \<in> set ?post" thus ?thesis using jin meq by auto
      qed
    qed
  qed
qed

text \<open>Fold of @{thm insert_into_active_inner_covers}: every region covered by the active base or by the
  updates list stays covered after the @{const apply_updates_list} merge-fold.  Batch-C5 active side:
  a firing \<beta> whose tp lies in some pre-merge Sat region is still covered in the post-merge active list.\<close>
lemma apply_updates_list_covers:
  "e \<in> set A \<union> set updates \<Longrightarrow> j \<in> {lowest_tp e .. highest_tp e} \<Longrightarrow>
   \<exists>e'\<in>set (foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Past A x False)) A updates).
       j \<in> {lowest_tp e' .. highest_tp e'}"
proof (induction updates arbitrary: A e)
  case Nil thus ?case by auto
next
  case (Cons x xs)
  let ?A' = "fst (insert_into_active_inner Temporal.Past A x False)"
  from Cons.prems(1) have "e \<in> insert x (set A) \<or> e \<in> set xs" by auto
  thus ?case
  proof
    assume "e \<in> insert x (set A)"
    from insert_into_active_inner_covers[OF this Cons.prems(2)]
    obtain e' where e': "e' \<in> set ?A'" and je': "j \<in> {lowest_tp e' .. highest_tp e'}" by blast
    have "e' \<in> set ?A' \<union> set xs" using e' by auto
    from Cons.IH[OF this je'] show ?thesis by simp
  next
    assume "e \<in> set xs"
    hence "e \<in> set ?A' \<union> set xs" by auto
    from Cons.IH[OF this Cons.prems(2)] show ?thesis by simp
  qed
qed

text \<open>@{const update_sat} preserves the tp-region (and seq): it only rewrites the output endpoints.
  So the @{const split_on_opt_time_active} image (id-or-update_sat) preserves every Sat's region —
  the active-side companion to @{thm pseq_fn_sat_geom} for batch-C5 region tracking.\<close>
lemma update_sat_geom:
  "lowest_tp (fst (update_sat mode s p c)) = lowest_tp s"
  "highest_tp (fst (update_sat mode s p c)) = highest_tp s"
  by (simp_all add: update_sat_def Let_def split: Ranges.split prod.split)

text \<open>Every Sat in the active split's kept\<union>updated output carries the tp-region of some INPUT Sat
  (id or @{const update_sat}, both region-preserving — split_active_set + @{thm update_sat_geom}).
  With C2 (input tp-sorted) this gives kept\<union>updated pairwise tp-disjoint — the active half of NOPART.\<close>
lemma split_active_region_active':
  "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past xs [] [] [] obs I))
        \<union> set (fst (snd (split_on_opt_time_active Temporal.Past xs [] [] [] obs I))).
     \<exists>a\<in>set xs. lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
proof
  fix s assume "s \<in> set (fst (split_on_opt_time_active Temporal.Past xs [] [] [] obs I))
                    \<union> set (fst (snd (split_on_opt_time_active Temporal.Past xs [] [] [] obs I)))"
  hence "s \<in> (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                      \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                      (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                  else e) ` set xs"
    using split_active_set[of xs "[]" "[]" "[]" obs I] by simp
  then obtain a where a: "a \<in> set xs"
    and s_eq: "s = (if new_output a (qual_band I obs (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a)))
                        \<or> new_output a (qual_band I obs (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))
                    then fst (update_sat Temporal.Past a (qual_band I obs (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a)))
                                                        (qual_band I obs (highest_tp a) (Ranges.Range (lowest_tp a) (seq a))))
                    else a)" by blast
  have "lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
    using s_eq by (auto simp: update_sat_geom split: if_splits)
  thus "\<exists>a\<in>set xs. lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a" using a by blast
qed

text \<open>Generic NOPART assembler: a batch built from (kept\<union>updated) — each carrying the tp-region of some
  element of a tp-SORTED source — plus (unparked) — all POINTS — is pairwise disjoint-or-nested.  Two
  region-carriers map to distinct sorted-source elts (\<Longrightarrow> tp-disjoint) or the same (\<Longrightarrow> equal region \<Longrightarrow> nested);
  any point is disjoint-from-or-nested-in any region by trichotomy.  This discharges the NOPART hypothesis
  of fold_preserves_active_wf for the \<alpha>-path (src = active', kept/updated = active split, unparked = points).\<close>
lemma nopart_from_pieces:
  assumes ku_reg: "\<forall>s\<in>set kept \<union> set updated. \<exists>a\<in>set src. lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
      and src_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) src"
      and unp_pts: "\<forall>s\<in>set unparked. lowest_tp s = highest_tp s"
      and wf_lh: "\<forall>s\<in>set kept \<union> set updated \<union> set unparked. lowest_tp s \<le> highest_tp s"
  shows "\<forall>a\<in>set kept \<union> set (unparked @ updated). \<forall>b\<in>set kept \<union> set (unparked @ updated).
           highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
         \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
         \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)"
proof (intro ballI)
  fix a b assume aS: "a \<in> set kept \<union> set (unparked @ updated)" and bS: "b \<in> set kept \<union> set (unparked @ updated)"
  have aU: "a \<in> set kept \<union> set updated \<union> set unparked" using aS by auto
  have bU: "b \<in> set kept \<union> set updated \<union> set unparked" using bS by auto
  have lha: "lowest_tp a \<le> highest_tp a" using wf_lh aU by blast
  have lhb: "lowest_tp b \<le> highest_tp b" using wf_lh bU by blast
  show "highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a) \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)"
  proof (cases "a \<in> set unparked \<or> b \<in> set unparked")
    case True
    then consider (au) "a \<in> set unparked" | (bu) "b \<in> set unparked" by blast
    thus ?thesis
    proof cases
      case au hence "lowest_tp a = highest_tp a" using unp_pts by blast
      thus ?thesis using lhb by linarith
    next
      case bu hence "lowest_tp b = highest_tp b" using unp_pts by blast
      thus ?thesis using lha by linarith
    qed
  next
    case False
    hence aKU: "a \<in> set kept \<union> set updated" and bKU: "b \<in> set kept \<union> set updated" using aU bU by auto
    from ku_reg aKU obtain a0 where a0: "a0 \<in> set src" and a0r: "lowest_tp a = lowest_tp a0 \<and> highest_tp a = highest_tp a0" by blast
    from ku_reg bKU obtain b0 where b0: "b0 \<in> set src" and b0r: "lowest_tp b = lowest_tp b0 \<and> highest_tp b = highest_tp b0" by blast
    show ?thesis
    proof (cases "a0 = b0")
      case True thus ?thesis using a0r b0r by auto
    next
      case False
      obtain i where i: "i < length src" and iS: "src!i = a0" using a0 by (meson in_set_conv_nth)
      obtain k where k: "k < length src" and kS: "src!k = b0" using b0 by (meson in_set_conv_nth)
      have ik: "i \<noteq> k" using False iS kS by auto
      have srt: "\<forall>p q. p < q \<longrightarrow> q < length src \<longrightarrow> highest_tp (src!p) < lowest_tp (src!q)"
        using src_sorted unfolding sorted_wrt_iff_nth_less by blast
      show ?thesis
      proof (cases "i < k")
        case True have "highest_tp a0 < lowest_tp b0" using srt True k iS kS by auto
        thus ?thesis using a0r b0r by auto
      next
        case False hence "k < i" using ik by linarith
        have "highest_tp b0 < lowest_tp a0" using srt \<open>k<i\<close> i iS kS by auto
        thus ?thesis using a0r b0r by auto
      qed
    qed
  qed
qed

text \<open>Structural insert: maintains the C1/C2/C4/C6 part of @{const wf_Sats} (NO C5-completeness),
  from a structural base.  This is what the @{const update_sats_time} fold needs, since its kept-active
  base is C5-incomplete; C5 is re-established as a batch afterwards from collective coverage.\<close>
lemma wf_Sats_insert_into_active_struct:
  assumes c1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      and c2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
      and c4: "\<not> overlap (active sats) Temporal.Past"
      and c6: "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s"
      and wf_new: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v new_sat"
      and eok_new: "sat_endpoints_ok I obs new_sat"
      and gapfree: "\<forall>a\<in>insert new_sat (set (active sats)). \<forall>b\<in>insert new_sat (set (active sats)).
                      \<forall>j. highest_tp a < j \<and> j < lowest_tp b \<and> active_beta proj ooov\<alpha> ooov\<beta> I obs v j \<longrightarrow> (v,j) \<notin> ooov\<beta>"
      and wfobs: "wf_obs_seq obs"
  shows "(\<forall>s\<in>set (active (fst (insert_into_active Temporal.Past sats new_sat f))). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active (fst (insert_into_active Temporal.Past sats new_sat f)))
       \<and> \<not> overlap (active (fst (insert_into_active Temporal.Past sats new_sat f))) Temporal.Past
       \<and> (\<forall>s\<in>set (active (fst (insert_into_active Temporal.Past sats new_sat f))). sat_endpoints_ok I obs s)"
proof -
  let ?conn = "map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)"
  show ?thesis
  proof (cases "list_all Not ?conn")
    case True
    have no_conn: "\<forall>s\<in>set (active sats). \<not> is_connected Temporal.Past new_sat s \<and> \<not> is_connected Temporal.Past s new_sat"
      using True by (auto simp: list_all_iff)
    have disjoint_reg: "\<forall>s\<in>set (active sats). highest_tp new_sat < lowest_tp s \<or> highest_tp s < lowest_tp new_sat"
    proof
      fix s assume sin: "s \<in> set (active sats)"
      have wfs: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using c1 sin by blast
      have eoks: "sat_endpoints_ok I obs s" using c6 sin by blast
      have nc: "\<not> (is_connected Temporal.Past new_sat s \<or> is_connected Temporal.Past s new_sat)" using no_conn sin by blast
      from wf_Sat_region_overlap_imp_connected[OF wf_new wfs eok_new eoks] nc wfobs
      show "highest_tp new_sat < lowest_tp s \<or> highest_tp s < lowest_tp new_sat" by blast
    qed
    have eq: "active (fst (insert_into_active Temporal.Past sats new_sat f)) = sort_key highest_tp (active sats @ [new_sat])"
      using True by (simp add: insert_into_active_def insert_into_active_inner_def Let_def split: prod.split)
    have struct: "(\<forall>s\<in>set (sort_key highest_tp (active sats @ [new_sat])). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s)
                \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (sort_key highest_tp (active sats @ [new_sat]))
                \<and> \<not> overlap (sort_key highest_tp (active sats @ [new_sat])) Temporal.Past"
      by (rule wf_Sats_insert_into_active_no_overlap_struct[OF c1 c2 c4 wf_new no_conn disjoint_reg])
    have c6res: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [new_sat])). sat_endpoints_ok I obs s"
      using c6 eok_new by auto
    show ?thesis unfolding eq using struct c6res by blast
  next
    case False
    let ?z = "zip ?conn (active sats)"
    let ?mid  = "map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))"
    let ?pre  = "map snd (takeWhile (\<lambda>(b,s). \<not>b) ?z)"
    let ?post = "map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))"
    let ?cc   = "fst (chain_merge Temporal.Past new_sat ?mid [])"
    have conn_ex: "\<exists>s\<in>set (active sats). is_connected Temporal.Past new_sat s \<or> is_connected Temporal.Past s new_sat"
      using False by (auto simp: list_all_iff)
    have eq: "active (fst (insert_into_active Temporal.Past sats new_sat f))
              = fst (merge_sat_into_active Temporal.Past new_sat ?conn (active sats))"
      using False by (simp add: insert_into_active_def insert_into_active_inner_def Let_def split: prod.split)
    have cc_wf: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v ?cc"
      using merge_connects_wf[OF c1 wf_new gapfree wfobs] .
    have struct: "(\<forall>s\<in>set (fst (merge_sat_into_active Temporal.Past new_sat ?conn (active sats))). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s)
                \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (merge_sat_into_active Temporal.Past new_sat ?conn (active sats)))
                \<and> \<not> overlap (fst (merge_sat_into_active Temporal.Past new_sat ?conn (active sats))) Temporal.Past"
      by (rule wf_Sats_insert_into_active_merge_struct[OF c1 c2 c4 cc_wf wf_new wfobs conn_ex eok_new c6])
    have meq: "fst (merge_sat_into_active Temporal.Past new_sat ?conn (active sats)) = ?pre @ [?cc] @ ?post"
      by (simp add: merge_sat_into_active_def Let_def split: prod.split)
    have mid_sub: "set ?mid \<subseteq> set (active sats)"
    proof
      fix m assume "m \<in> set ?mid"
      then obtain b where "(b,m) \<in> set (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))" by auto
      hence "(b,m) \<in> set ?z" by (meson set_takeWhileD set_dropWhile_subset subsetD)
      thus "m \<in> set (active sats)" by (rule set_zip_rightD)
    qed
    have eok_mid: "\<forall>e\<in>insert new_sat (set ?mid). sat_endpoints_ok I obs e" using eok_new c6 mid_sub by auto
    have eok_cc: "sat_endpoints_ok I obs ?cc" by (rule chain_merge_endpoints[OF wfobs cc_wf eok_mid])
    have c6res: "\<forall>s\<in>set (?pre @ [?cc] @ ?post). sat_endpoints_ok I obs s"
      using c6 eok_cc by (auto dest!: set_zip_rightD set_takeWhileD set_dropWhile_subset[THEN subsetD])
    show ?thesis unfolding eq meq using struct[unfolded meq] c6res by blast
  qed
qed

text \<open>Coverage-based per-step structural insert (the \<alpha>-path replacement for the gapfree-based
  @{thm wf_Sats_insert_into_active_struct}): merge correctness comes from @{thm chain_merge_wf_cov}
  (coverage), discharged from the GLOBAL coverage "every firing \<beta> is covered by @{term \<open>insert new_sat (set (active sats))\<close>}"
  via @{thm merge_block_region_sep} (pre/post lie outside the cc-hull, so a covered \<beta> inside the hull
  is covered by an element of the merge block).  Also needs @{term disjoint_reg} (new_sat's tp-region
  disjoint from the active regions — true on the \<alpha>-path, the regions there are pairwise disjoint).\<close>
lemma wf_Sats_insert_into_active_struct_cov:
  assumes c1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      and c2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
      and c4: "\<not> overlap (active sats) Temporal.Past"
      and c6: "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s"
      and wf_new: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v new_sat"
      and eok_new: "sat_endpoints_ok I obs new_sat"
      and disjoint_reg: "\<forall>s\<in>set (active sats). highest_tp new_sat < lowest_tp s \<or> highest_tp s < lowest_tp new_sat"
      and cover: "\<forall>j q. (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j q
                       \<longrightarrow> (\<exists>e\<in>insert new_sat (set (active sats)). lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
      and wfobs: "wf_obs_seq obs"
  shows "(\<forall>s\<in>set (active (fst (insert_into_active Temporal.Past sats new_sat f))). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active (fst (insert_into_active Temporal.Past sats new_sat f)))
       \<and> \<not> overlap (active (fst (insert_into_active Temporal.Past sats new_sat f))) Temporal.Past
       \<and> (\<forall>s\<in>set (active (fst (insert_into_active Temporal.Past sats new_sat f))). sat_endpoints_ok I obs s)"
proof -
  let ?conn = "map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)"
  show ?thesis
  proof (cases "list_all Not ?conn")
    case True
    have no_conn: "\<forall>s\<in>set (active sats). \<not> is_connected Temporal.Past new_sat s \<and> \<not> is_connected Temporal.Past s new_sat"
      using True by (auto simp: list_all_iff)
    have eq: "active (fst (insert_into_active Temporal.Past sats new_sat f)) = sort_key highest_tp (active sats @ [new_sat])"
      using True by (simp add: insert_into_active_def insert_into_active_inner_def Let_def split: prod.split)
    have struct: "(\<forall>s\<in>set (sort_key highest_tp (active sats @ [new_sat])). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s)
                \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (sort_key highest_tp (active sats @ [new_sat]))
                \<and> \<not> overlap (sort_key highest_tp (active sats @ [new_sat])) Temporal.Past"
      by (rule wf_Sats_insert_into_active_no_overlap_struct[OF c1 c2 c4 wf_new no_conn disjoint_reg])
    have c6res: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [new_sat])). sat_endpoints_ok I obs s"
      using c6 eok_new by auto
    show ?thesis unfolding eq using struct c6res by blast
  next
    case False
    let ?z = "zip ?conn (active sats)"
    let ?mid  = "map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))"
    let ?pre  = "map snd (takeWhile (\<lambda>(b,s). \<not>b) ?z)"
    let ?post = "map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))"
    let ?cc   = "fst (chain_merge Temporal.Past new_sat ?mid [])"
    have conn_ex: "\<exists>s\<in>set (active sats). is_connected Temporal.Past new_sat s \<or> is_connected Temporal.Past s new_sat"
      using False by (auto simp: list_all_iff)
    have eq: "active (fst (insert_into_active Temporal.Past sats new_sat f))
              = fst (merge_sat_into_active Temporal.Past new_sat ?conn (active sats))"
      using False by (simp add: insert_into_active_def insert_into_active_inner_def Let_def split: prod.split)
    have split: "?pre @ ?mid @ ?post = active sats" using active_split3[of ?conn "active sats"] by simp
    have seteq: "set (active sats) = set ?pre \<union> set ?mid \<union> set ?post" by (metis split append.assoc set_append)
    have mid_sub: "set ?mid \<subseteq> set (active sats)"
    proof
      fix m assume "m \<in> set ?mid"
      then obtain b where "(b,m) \<in> set (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))" by auto
      hence "(b,m) \<in> set ?z" by (meson set_takeWhileD set_dropWhile_subset subsetD)
      thus "m \<in> set (active sats)" by (rule set_zip_rightD)
    qed
    have wf_mid: "\<forall>x\<in>set ?mid. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using c1 mid_sub by auto
    have conn_mid: "\<forall>m\<in>set ?mid. is_connected Temporal.Past new_sat m \<or> is_connected Temporal.Past m new_sat"
    proof
      fix m assume "m \<in> set ?mid"
      then obtain b where bm: "(b,m) \<in> set (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))" by auto
      from set_takeWhileD[OF bm] have bt: "b" and ind: "(b,m) \<in> set (dropWhile (\<lambda>(b,s). \<not>b) ?z)" by auto
      from ind set_dropWhile_subset have "(b,m) \<in> set ?z" by fast
      then have "b = (is_connected Temporal.Past new_sat m \<or> is_connected Temporal.Past m new_sat)" by (rule in_zip_map_self)
      with bt show "is_connected Temporal.Past new_sat m \<or> is_connected Temporal.Past m new_sat" by simp
    qed
    have sep: "(\<forall>x\<in>set ?pre. highest_tp x < lowest_tp ?cc) \<and> (\<forall>y\<in>set ?post. highest_tp ?cc < lowest_tp y)"
      using merge_block_region_sep[OF c1 c2 c4 wf_new wfobs conn_ex eok_new c6] .
    have cc_lt: "lowest_tp ?cc = fold min (map lowest_tp ?mid) (lowest_tp new_sat)" by (rule chain_merge_lowest_tp)
    have cc_ht: "highest_tp ?cc = fold max (map highest_tp ?mid) (highest_tp new_sat)" by (rule chain_merge_highest_tp)
    have local_cover: "\<forall>j q. fold min (map lowest_tp ?mid) (lowest_tp new_sat) \<le> j
                            \<and> j \<le> fold max (map highest_tp ?mid) (highest_tp new_sat)
                            \<and> (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j q
                          \<longrightarrow> (\<exists>e\<in>insert new_sat (set ?mid). lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    proof (intro allI impI)
      fix j q assume H: "fold min (map lowest_tp ?mid) (lowest_tp new_sat) \<le> j
                            \<and> j \<le> fold max (map highest_tp ?mid) (highest_tp new_sat)
                            \<and> (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j q"
      hence jL: "lowest_tp ?cc \<le> j" and jH: "j \<le> highest_tp ?cc" using cc_lt cc_ht by auto
      from H have seqj: "(v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" and irq: "tp_qualifies I obs j q" by auto
      from cover seqj irq obtain e where ein: "e \<in> insert new_sat (set (active sats))"
        and ej1: "lowest_tp e \<le> j" and ej2: "j \<le> highest_tp e" by blast
      from ein have "e = new_sat \<or> e \<in> set ?pre \<or> e \<in> set ?mid \<or> e \<in> set ?post" using seteq by auto
      thus "\<exists>e\<in>insert new_sat (set ?mid). lowest_tp e \<le> j \<and> j \<le> highest_tp e"
      proof (elim disjE)
        assume "e = new_sat" thus ?thesis using ej1 ej2 by auto
      next
        assume "e \<in> set ?pre"
        with sep have "highest_tp e < lowest_tp ?cc" by blast
        with ej2 jL have False by linarith
        thus ?thesis ..
      next
        assume "e \<in> set ?mid" thus ?thesis using ej1 ej2 by auto
      next
        assume "e \<in> set ?post"
        with sep have "highest_tp ?cc < lowest_tp e" by blast
        with ej1 jH have False by linarith
        thus ?thesis ..
      qed
    qed
    have cc_wf: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v ?cc"
      by (rule chain_merge_wf_cov[OF wf_new wf_mid conn_mid local_cover wfobs])
    have struct: "(\<forall>s\<in>set (fst (merge_sat_into_active Temporal.Past new_sat ?conn (active sats))). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s)
                \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (merge_sat_into_active Temporal.Past new_sat ?conn (active sats)))
                \<and> \<not> overlap (fst (merge_sat_into_active Temporal.Past new_sat ?conn (active sats))) Temporal.Past"
      by (rule wf_Sats_insert_into_active_merge_struct[OF c1 c2 c4 cc_wf wf_new wfobs conn_ex eok_new c6])
    have meq: "fst (merge_sat_into_active Temporal.Past new_sat ?conn (active sats)) = ?pre @ [?cc] @ ?post"
      by (simp add: merge_sat_into_active_def Let_def split: prod.split)
    have eok_mid: "\<forall>e\<in>insert new_sat (set ?mid). sat_endpoints_ok I obs e" using eok_new c6 mid_sub by auto
    have eok_cc: "sat_endpoints_ok I obs ?cc" by (rule chain_merge_endpoints[OF wfobs cc_wf eok_mid])
    have c6res: "\<forall>s\<in>set (?pre @ [?cc] @ ?post). sat_endpoints_ok I obs s"
      using c6 eok_cc by (auto dest!: set_zip_rightD set_takeWhileD set_dropWhile_subset[THEN subsetD])
    show ?thesis unfolding eq meq using struct[unfolded meq] c6res by blast
  qed
qed

(* ============ map-level \<beta>-content preservation (wraps #4) ============ *)
lemma wf_sats_content_insert_beta:
  fixes sats_seqs :: "'a \<alpha>_\<beta>_mapping" and sats_op pseq_op
  assumes sats_op_def: "sats_op = (case sats_seqs \<alpha>_key of
              Some (inner, _) \<Rightarrow> (case inner \<beta>_key of Some s \<Rightarrow> s | None \<Rightarrow> Sats [] [])
            | None \<Rightarrow> Sats [] [])"
      and pseq_op_def: "pseq_op = (case sats_seqs \<alpha>_key of Some (_, p) \<Rightarrow> p | None \<Rightarrow> [])"
      and wf:    "wf_sats_content proj I obs ooov\<alpha> ooov\<beta> sats_seqs"
      and key:   "\<alpha>_key = proj \<beta>_key"
      and none:  "sats_seqs \<alpha>_key = None \<Longrightarrow> (\<forall>b. proj b = \<alpha>_key \<longrightarrow> b \<notin> fst ` ooov\<beta>)"
      and pseq_inv: "set pseq_op = {j. (\<alpha>_key, j) \<in> ooov\<alpha>}"
      and wfobs:  "wf_obs_seq obs"
    shows "wf_sats_content proj I obs ooov\<alpha> (insert (\<beta>_key, tp) ooov\<beta>)
             (fst (insert_beta Temporal.Past \<alpha>_key \<beta>_key tp I obs sats_seqs))"
proof -
  let ?\<beta>' = "insert (\<beta>_key, tp) ooov\<beta>"
  let ?ns = "fst (insert_beta_in_sats sats_op Temporal.Past tp I obs pseq_op)"
  define inner_base where
    "inner_base = (case sats_seqs \<alpha>_key of Some (inner, _) \<Rightarrow> inner | None \<Rightarrow> Map.empty)"
  have dst_op: "distinct pseq_op"
  proof (cases "sats_seqs \<alpha>_key")
    case None thus ?thesis by (simp add: pseq_op_def)
  next
    case (Some a)
    then obtain inner pseq where sq: "sats_seqs \<alpha>_key = Some (inner, pseq)" by (cases a) auto
    thus ?thesis using wf unfolding wf_sats_content_def by (auto simp: pseq_op_def)
  qed
  have sats_op_wf: "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats_op"
  proof (cases "sats_seqs \<alpha>_key")
    case None
    then have "sats_op = Sats [] []" by (simp add: sats_op_def)
    moreover have "\<beta>_key \<notin> fst ` ooov\<beta>" using none[OF None] key by metis
    ultimately show ?thesis by (simp add: wf_Sats_empty_off)
  next
    case (Some a)
    then obtain inner pseq where sq: "sats_seqs \<alpha>_key = Some (inner, pseq)" by (cases a) auto
    show ?thesis
    proof (cases "inner \<beta>_key")
      case None
      then have "sats_op = Sats [] []" using sq by (simp add: sats_op_def)
      moreover have "\<beta>_key \<notin> fst ` ooov\<beta>"
      proof -
        from wf sq have "case inner \<beta>_key of None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key
            | Some ss \<Rightarrow> \<alpha>_key = proj \<beta>_key \<and> \<beta>_key \<in> fst ` ooov\<beta>
                          \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key ss"
          unfolding wf_sats_content_def by blast
        then show ?thesis using None key by simp
      qed
      ultimately show ?thesis by (simp add: wf_Sats_empty_off)
    next
      case (Some s)
      then have "sats_op = s" using sq by (simp add: sats_op_def)
      moreover have "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key s"
      proof -
        from wf sq have "case inner \<beta>_key of None \<Rightarrow> \<beta>_key \<notin> fst ` ooov\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key
            | Some ss \<Rightarrow> \<alpha>_key = proj \<beta>_key \<and> \<beta>_key \<in> fst ` ooov\<beta>
                          \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_key ss"
          unfolding wf_sats_content_def by blast
        then show ?thesis using Some by simp
      qed
      ultimately show ?thesis by simp
    qed
  qed
  have new_wf: "wf_Sats Temporal.Past proj I obs ooov\<alpha> ?\<beta>' \<beta>_key ?ns"
    by (rule wf_Sats_insert_beta_in_sats[OF sats_op_wf pseq_inv[unfolded key] dst_op wfobs])
  have cong: "\<And>\<beta>_k s. \<beta>_k \<noteq> \<beta>_key \<Longrightarrow>
      wf_Sats Temporal.Past proj I obs ooov\<alpha> ?\<beta>' \<beta>_k s
        = wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_k s"
    by (rule wf_Sats_cong; force)
  have memb: "\<And>\<beta>_k. \<beta>_k \<noteq> \<beta>_key \<Longrightarrow> (\<beta>_k \<in> fst ` ?\<beta>') = (\<beta>_k \<in> fst ` ooov\<beta>)"
    by (force simp: image_iff)
  have nm: "fst (insert_beta Temporal.Past \<alpha>_key \<beta>_key tp I obs sats_seqs)
            = sats_seqs(\<alpha>_key \<mapsto> (inner_base(\<beta>_key \<mapsto> ?ns), pseq_op))"
    by (auto simp: insert_beta_def sats_op_def pseq_op_def inner_base_def Let_def case_prod_beta
             split: option.splits prod.splits)
  show ?thesis
    unfolding nm wf_sats_content_def
  proof (intro allI impI)
    fix \<alpha>_k inner' pseq'
    assume A: "(sats_seqs(\<alpha>_key \<mapsto> (inner_base(\<beta>_key \<mapsto> ?ns), pseq_op))) \<alpha>_k = Some (inner', pseq')"
    show "distinct pseq' \<and>
          (\<alpha>_k \<in> fst ` ooov\<alpha> \<longrightarrow> set pseq' = {i. (\<alpha>_k, i) \<in> ooov\<alpha>}) \<and>
          (\<forall>\<beta>_k. case inner' \<beta>_k of
              None \<Rightarrow> \<beta>_k \<notin> fst ` ?\<beta>' \<or> proj \<beta>_k \<noteq> \<alpha>_k
            | Some sats \<Rightarrow> \<alpha>_k = proj \<beta>_k \<and> \<beta>_k \<in> fst ` ?\<beta>'
                            \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ?\<beta>' \<beta>_k sats)"
    proof (cases "\<alpha>_k = \<alpha>_key")
      case True
      have ie: "inner' = inner_base(\<beta>_key \<mapsto> ?ns)" using A \<open>\<alpha>_k = \<alpha>_key\<close> by auto
      have pe: "pseq' = pseq_op" using A \<open>\<alpha>_k = \<alpha>_key\<close> by auto
      have c12: "distinct pseq' \<and> (\<alpha>_k \<in> fst ` ooov\<alpha> \<longrightarrow> set pseq' = {i. (\<alpha>_k, i) \<in> ooov\<alpha>})"
        using dst_op pseq_inv \<open>\<alpha>_k = \<alpha>_key\<close> unfolding pe by simp
      have c3: "\<forall>\<beta>_k. case inner' \<beta>_k of
              None \<Rightarrow> \<beta>_k \<notin> fst ` ?\<beta>' \<or> proj \<beta>_k \<noteq> \<alpha>_k
            | Some sats \<Rightarrow> \<alpha>_k = proj \<beta>_k \<and> \<beta>_k \<in> fst ` ?\<beta>'
                            \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ?\<beta>' \<beta>_k sats"
      proof
        fix \<beta>_k
        show "case inner' \<beta>_k of
              None \<Rightarrow> \<beta>_k \<notin> fst ` ?\<beta>' \<or> proj \<beta>_k \<noteq> \<alpha>_k
            | Some sats \<Rightarrow> \<alpha>_k = proj \<beta>_k \<and> \<beta>_k \<in> fst ` ?\<beta>'
                            \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ?\<beta>' \<beta>_k sats"
        proof (cases "\<beta>_k = \<beta>_key")
          case True
          have "inner' \<beta>_k = Some ?ns" unfolding ie using \<open>\<beta>_k = \<beta>_key\<close> by simp
          then show ?thesis
            using key new_wf \<open>\<alpha>_k = \<alpha>_key\<close> \<open>\<beta>_k = \<beta>_key\<close> by simp
        next
          case False
          have ib: "inner' \<beta>_k = inner_base \<beta>_k" unfolding ie using \<open>\<beta>_k \<noteq> \<beta>_key\<close> by simp
          show ?thesis
          proof (cases "sats_seqs \<alpha>_key")
            case None
            then have inN: "inner' \<beta>_k = None" using ib by (simp add: inner_base_def)
            show ?thesis
            proof (cases "proj \<beta>_k = \<alpha>_k")
              case True
              then have "proj \<beta>_k = \<alpha>_key" using \<open>\<alpha>_k = \<alpha>_key\<close> by simp
              then have "\<beta>_k \<notin> fst ` ooov\<beta>" using none[OF None] by blast
              then have "\<beta>_k \<notin> fst ` ?\<beta>'" using memb[OF \<open>\<beta>_k \<noteq> \<beta>_key\<close>] by simp
              then show ?thesis using inN by simp
            next
              case False thus ?thesis using inN by simp
            qed
          next
            case (Some a)
            then obtain inner pseq where sq: "sats_seqs \<alpha>_key = Some (inner, pseq)"
              by (cases a) auto
            then have ibe: "inner' \<beta>_k = inner \<beta>_k" using ib by (simp add: inner_base_def)
            have wfk: "case inner \<beta>_k of
                None \<Rightarrow> \<beta>_k \<notin> fst ` ooov\<beta> \<or> proj \<beta>_k \<noteq> \<alpha>_key
              | Some ss \<Rightarrow> \<alpha>_key = proj \<beta>_k \<and> \<beta>_k \<in> fst ` ooov\<beta>
                            \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_k ss"
              using wf sq unfolding wf_sats_content_def by fastforce
            show ?thesis
            proof (cases "inner \<beta>_k")
              case None
              then show ?thesis using ibe wfk memb[OF \<open>\<beta>_k \<noteq> \<beta>_key\<close>] \<open>\<alpha>_k = \<alpha>_key\<close> by auto
            next
              case (Some ss)
              then show ?thesis
                using ibe wfk memb[OF \<open>\<beta>_k \<noteq> \<beta>_key\<close>] cong[OF \<open>\<beta>_k \<noteq> \<beta>_key\<close>] \<open>\<alpha>_k = \<alpha>_key\<close>
                by (auto simp: image_iff)
            qed
          qed
        qed
      qed
      from c12 c3 show ?thesis by blast
    next
      case False
      have look: "sats_seqs \<alpha>_k = Some (inner', pseq')" using A \<open>\<alpha>_k \<noteq> \<alpha>_key\<close> by simp
      have base: "distinct pseq' \<and> (\<alpha>_k \<in> fst ` ooov\<alpha> \<longrightarrow> set pseq' = {i. (\<alpha>_k, i) \<in> ooov\<alpha>}) \<and>
        (\<forall>\<beta>_k. case inner' \<beta>_k of
            None \<Rightarrow> \<beta>_k \<notin> fst ` ooov\<beta> \<or> proj \<beta>_k \<noteq> \<alpha>_k
          | Some sats \<Rightarrow> \<alpha>_k = proj \<beta>_k \<and> \<beta>_k \<in> fst ` ooov\<beta>
                          \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_k sats)"
        using wf look unfolding wf_sats_content_def by fastforce
      have c3: "\<forall>\<beta>_k. case inner' \<beta>_k of
              None \<Rightarrow> \<beta>_k \<notin> fst ` ?\<beta>' \<or> proj \<beta>_k \<noteq> \<alpha>_k
            | Some sats \<Rightarrow> \<alpha>_k = proj \<beta>_k \<and> \<beta>_k \<in> fst ` ?\<beta>'
                            \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ?\<beta>' \<beta>_k sats"
      proof
        fix \<beta>_k
        have bk: "case inner' \<beta>_k of
            None \<Rightarrow> \<beta>_k \<notin> fst ` ooov\<beta> \<or> proj \<beta>_k \<noteq> \<alpha>_k
          | Some sats \<Rightarrow> \<alpha>_k = proj \<beta>_k \<and> \<beta>_k \<in> fst ` ooov\<beta>
                          \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_k sats"
          using base by blast
        show "case inner' \<beta>_k of
              None \<Rightarrow> \<beta>_k \<notin> fst ` ?\<beta>' \<or> proj \<beta>_k \<noteq> \<alpha>_k
            | Some sats \<Rightarrow> \<alpha>_k = proj \<beta>_k \<and> \<beta>_k \<in> fst ` ?\<beta>'
                            \<and> wf_Sats Temporal.Past proj I obs ooov\<alpha> ?\<beta>' \<beta>_k sats"
        proof (cases "inner' \<beta>_k")
          case None
          with bk have d: "\<beta>_k \<notin> fst ` ooov\<beta> \<or> proj \<beta>_k \<noteq> \<alpha>_k" by simp
          show ?thesis
          proof (cases "proj \<beta>_k = \<alpha>_k")
            case False thus ?thesis using None by simp
          next
            case True
            with d have nb: "\<beta>_k \<notin> fst ` ooov\<beta>" by simp
            have "\<beta>_k \<noteq> \<beta>_key" using True \<open>\<alpha>_k \<noteq> \<alpha>_key\<close> key by auto
            with nb have "\<beta>_k \<notin> fst ` ?\<beta>'" using memb by simp
            with None show ?thesis by simp
          qed
        next
          case (Some s)
          with bk have h1: "\<alpha>_k = proj \<beta>_k" and h2: "\<beta>_k \<in> fst ` ooov\<beta>"
            and h3: "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> \<beta>_k s" by simp_all
          have bne: "\<beta>_k \<noteq> \<beta>_key" using h1 \<open>\<alpha>_k \<noteq> \<alpha>_key\<close> key by auto
          have "\<beta>_k \<in> fst ` ?\<beta>'" using h2 by (auto simp: image_iff)
          moreover have "wf_Sats Temporal.Past proj I obs ooov\<alpha> ?\<beta>' \<beta>_k s"
            using h3 cong[OF bne] by simp
          ultimately show ?thesis using Some h1 by simp
        qed
      qed
      from base c3 show ?thesis by blast
    qed
  qed
qed


lemma back_index_all_beta_iff: "
distinct (back_index_all_\<alpha> back_index) \<Longrightarrow>
    (\<alpha>_key, bs) \<in> set back_index \<Longrightarrow>
    \<beta>_key \<in> set bs \<Longrightarrow>
    \<beta>_key \<in> set (back_index_all_\<beta> \<alpha>_key back_index)"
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
         \<beta>_key \<in> set bs3 \<Longrightarrow> \<beta>_key \<in> fst ` ooov\<beta>"
  by (auto simp: back_index_all_beta_iff) 

lemma chain_merge_out_set:
  "set (snd (chain_merge mode sat block acc)) = (\<Union>x\<in>set block. {lowest_out x .. highest_out x}) \<union> set acc"
proof (induction block arbitrary: sat acc)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  obtain sat' out' where m: "merge_sat mode sat x = (sat', out')"
    by (cases "merge_sat mode sat x") auto
  have out': "set out' = {lowest_out x .. highest_out x}"
    using m by (auto simp: merge_sat_def Let_def)
  have "chain_merge mode sat (x # xs) acc = chain_merge mode sat' xs (List.union out' acc)"
    by (simp add: m Let_def)
  hence "set (snd (chain_merge mode sat (x # xs) acc))
       = (\<Union>y\<in>set xs. {lowest_out y .. highest_out y}) \<union> set (List.union out' acc)"
    by (simp add: Cons.IH)
  also have "\<dots> = (\<Union>y\<in>set (x # xs). {lowest_out y .. highest_out y}) \<union> set acc"
    using out' by auto
  finally show ?case .
qed

lemma chain_merge_out_super:
  "highest_out sat \<le> highest_out (fst (chain_merge mode sat block acc))
 \<and> lowest_out (fst (chain_merge mode sat block acc)) \<le> lowest_out sat
 \<and> (\<forall>x\<in>set block. lowest_out (fst (chain_merge mode sat block acc)) \<le> lowest_out x
                 \<and> highest_out x \<le> highest_out (fst (chain_merge mode sat block acc)))"
proof (induction block arbitrary: sat acc)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  obtain sat' out' where m: "merge_sat mode sat x = (sat', out')" by (cases "merge_sat mode sat x") auto
  have lo': "lowest_out sat' = min (lowest_out sat) (lowest_out x)"
    and ho': "highest_out sat' = max (highest_out sat) (highest_out x)"
    using m by (auto simp: merge_sat_def Let_def)
  have cm: "chain_merge mode sat (x # xs) acc = chain_merge mode sat' xs (List.union out' acc)"
    by (simp add: m Let_def)
  from Cons.IH[of sat' "List.union out' acc"]
  have IH1: "lowest_out (fst (chain_merge mode sat' xs (List.union out' acc))) \<le> lowest_out sat'"
    and IH2: "highest_out sat' \<le> highest_out (fst (chain_merge mode sat' xs (List.union out' acc)))"
    and IH3: "\<forall>y\<in>set xs. lowest_out (fst (chain_merge mode sat' xs (List.union out' acc))) \<le> lowest_out y
                       \<and> highest_out y \<le> highest_out (fst (chain_merge mode sat' xs (List.union out' acc)))"
    by auto
  show ?case using cm lo' ho' IH1 IH2 IH3 by auto
qed

text \<open>A single insert covers (in output range) every existing Sat and the inserted Sat: non-connecting
  \<Longrightarrow> appended; connecting \<Longrightarrow> absorbed into the merged cluster (@{thm chain_merge_out_super}).\<close>
lemma insert_into_active_inner_reach_super:
  "(\<Union>s\<in>set sats. {lowest_out s..highest_out s}) \<union> {lowest_out sat..highest_out sat}
   \<subseteq> (\<Union>s\<in>set (fst (insert_into_active_inner mode sats sat f)). {lowest_out s..highest_out s})"
proof (cases "list_all Not (map (\<lambda>sa. is_connected mode sat sa \<or> is_connected mode sa sat) sats)")
  case True
  hence "set (fst (insert_into_active_inner mode sats sat f)) = insert sat (set sats)"
    by (auto simp: insert_into_active_inner_def Let_def)
  thus ?thesis by auto
next
  case False
  define conn where "conn = (\<lambda>sa. is_connected mode sat sa \<or> is_connected mode sa sat)"
  define prefix' where "prefix' = map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip (map conn sats) sats))"
  define connects' where "connects' = map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip (map conn sats) sats)))"
  define postfix' where "postfix' = map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip (map conn sats) sats)))"
  let ?cc = "fst (chain_merge mode sat connects' [])"
  have fst_eq: "fst (insert_into_active_inner mode sats sat f) = prefix' @ [?cc] @ postfix'"
    using False by (simp add: insert_into_active_inner_def merge_sat_into_active_def Let_def conn_def
                              prefix'_def connects'_def postfix'_def split: prod.split)
  have part: "sats = prefix' @ connects' @ postfix'"
  proof -
    have "sats = map snd (zip (map conn sats) sats)" by simp
    also have "\<dots> = prefix' @ connects' @ postfix'"
      unfolding prefix'_def connects'_def postfix'_def
      by (metis (no_types) map_append takeWhile_dropWhile_id)
    finally show ?thesis .
  qed
  have ccsuper: "(\<Union>s\<in>set connects'. {lowest_out s..highest_out s}) \<union> {lowest_out sat..highest_out sat}
                 \<subseteq> {lowest_out ?cc..highest_out ?cc}"
    using chain_merge_out_super[where mode=mode and sat=sat and block=connects' and acc="[]"] by auto
  have "(\<Union>s\<in>set sats. {lowest_out s..highest_out s}) \<union> {lowest_out sat..highest_out sat}
        \<subseteq> (\<Union>s\<in>set prefix'. {lowest_out s..highest_out s}) \<union> {lowest_out ?cc..highest_out ?cc}
          \<union> (\<Union>s\<in>set postfix'. {lowest_out s..highest_out s})"
    using part ccsuper by auto
  also have "\<dots> = (\<Union>s\<in>set (fst (insert_into_active_inner mode sats sat f)). {lowest_out s..highest_out s})"
    using fst_eq by auto
  finally show ?thesis .
qed

text \<open>Fold lift: @{const apply_updates_list} covers (in output range) the base and every update.\<close>
lemma apply_updates_list_reach_super:
  "(\<Union>s\<in>set A. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set updates. {lowest_out s..highest_out s})
   \<subseteq> (\<Union>s\<in>set (fst (apply_updates_list mode A updates res)). {lowest_out s..highest_out s})"
proof (induction updates arbitrary: A res)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  obtain A' res' where step: "insert_into_active_inner mode A x False = (A', res')"
    by (cases "insert_into_active_inner mode A x False") auto
  have rec: "apply_updates_list mode A (x # xs) res = apply_updates_list mode A' xs (res @ res')"
    by (simp add: step)
  have super1: "(\<Union>s\<in>set A. {lowest_out s..highest_out s}) \<union> {lowest_out x..highest_out x}
                \<subseteq> (\<Union>s\<in>set A'. {lowest_out s..highest_out s})"
    using insert_into_active_inner_reach_super[where sats=A and sat=x and mode=mode and f=False] step by simp
  have IH: "(\<Union>s\<in>set A'. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set xs. {lowest_out s..highest_out s})
            \<subseteq> (\<Union>s\<in>set (fst (apply_updates_list mode A' xs (res @ res'))). {lowest_out s..highest_out s})"
    using Cons.IH[of A' "res @ res'"] by simp
  show ?case unfolding rec using super1 IH by auto fastforce
qed

lemma insert_into_active_inner_out_in_sat:
  "set (snd (insert_into_active_inner mode sats sat f)) \<subseteq> {lowest_out sat..highest_out sat}"
proof (cases "list_all Not (map (\<lambda>sa. is_connected mode sat sa \<or> is_connected mode sa sat) sats)")
  case True thus ?thesis by (auto simp: insert_into_active_inner_def Let_def)
next
  case False thus ?thesis
    by (auto simp: insert_into_active_inner_def merge_sat_into_active_def Let_def novel_output_def split: prod.split)
qed

text \<open>\<dots> hence inside the result's output reach (the inserted Sat is absorbed).\<close>
lemma insert_into_active_inner_out_sound:
  "set (snd (insert_into_active_inner mode sats sat f))
   \<subseteq> (\<Union>s\<in>set (fst (insert_into_active_inner mode sats sat f)). {lowest_out s..highest_out s})"
  using insert_into_active_inner_out_in_sat[of mode sats sat f]
        insert_into_active_inner_reach_super[where sats=sats and sat=sat and mode=mode and f=f] by blast

text \<open>Fold lift: every point @{const apply_updates_list} emits is in @{term res} or the result's reach.\<close>
lemma apply_updates_list_out_sound:
  "set (snd (apply_updates_list mode A updates res))
   \<subseteq> set res \<union> (\<Union>s\<in>set (fst (apply_updates_list mode A updates res)). {lowest_out s..highest_out s})"
proof (induction updates arbitrary: A res)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  obtain A' res' where step: "insert_into_active_inner mode A x False = (A', res')"
    by (cases "insert_into_active_inner mode A x False") auto
  have rec: "apply_updates_list mode A (x # xs) res = apply_updates_list mode A' xs (res @ res')"
    by (simp add: step)
  have res'sub: "set res' \<subseteq> (\<Union>s\<in>set A'. {lowest_out s..highest_out s})"
    using insert_into_active_inner_out_sound[where sats=A and sat=x and mode=mode and f=False] step by simp
  have A'sub: "(\<Union>s\<in>set A'. {lowest_out s..highest_out s})
               \<subseteq> (\<Union>s\<in>set (fst (apply_updates_list mode A' xs (res @ res'))). {lowest_out s..highest_out s})"
    using apply_updates_list_reach_super[where A=A' and updates=xs and mode=mode and res="res @ res'"] by auto
  have IH: "set (snd (apply_updates_list mode A' xs (res @ res')))
            \<subseteq> set (res @ res') \<union> (\<Union>s\<in>set (fst (apply_updates_list mode A' xs (res @ res'))). {lowest_out s..highest_out s})"
    using Cons.IH[of A' "res @ res'"] by simp
  show ?case using rec res'sub A'sub IH by auto
qed

text \<open>@{const update_sat} only emits points inside the updated Sat's output range.\<close>
lemma update_sat_out_in_sat:
  "set (snd (update_sat mode sat prev_r curr_r))
   \<subseteq> {lowest_out (fst (update_sat mode sat prev_r curr_r))..highest_out (fst (update_sat mode sat prev_r curr_r))}"
  by (auto simp: update_sat_def Let_def split: Ranges.split)

lemma pseq_fn_sat_out:
  "lowest_out (pseq_fn_sat mode sat pseq) = lowest_out sat \<and> highest_out (pseq_fn_sat mode sat pseq) = highest_out sat"
  by (simp add: pseq_fn_sat_def Let_def)

lemma update_sat_seq: "seq (fst (update_sat mode sat p c)) = seq sat"
  by (simp add: update_sat_def Let_def split: prod.splits Ranges.splits)

lemma approximate_ts_insert_exact:
  assumes wf: "wf_obs_seq obs"
    and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
    and tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
    and tshi: "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    and exact: "snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
  shows "approximate_ts m (insert_into_obsseq tp ts obs) = approximate_ts m obs"
proof -
  let ?obs' = "insert_into_obsseq tp ts obs"
  have wf': "wf_obs_seq ?obs'" by (rule wf_obs_seq_insert_into_obsseq[OF wf notlit tslo tshi])
  define e' where "e' = the (find (inside_tp m) ?obs')"
  have fm': "find (inside_tp m) ?obs' = Some e'" using wf_obs_seq_find[OF wf'] by (simp add: e'_def obs_cover_def)
  have e'_mem: "e' \<in> set ?obs'" using fm' by (metis find_Some_iff nth_mem)
  have insm': "inside_tp m e'" using fm' by (metis find_Some_iff)
  have am': "approximate_ts m ?obs' = to_ts_range e'" by (rule approximate_ts_cover[OF wf' insm' e'_mem])
  from insert_into_obsseq_refines[OF wf notlit tslo tshi e'_mem] obtain e where
      e_obs: "e \<in> set obs" and cov: "\<And>j. inside_tp j e' \<Longrightarrow> inside_tp j e"
    and le1: "fst (to_ts_range e) \<le> fst (to_ts_range e')"
    and le2: "snd (to_ts_range e') \<le> snd (to_ts_range e)" by blast
  have insme: "inside_tp m e" using cov[OF insm'] .
  have am: "approximate_ts m obs = to_ts_range e" by (rule approximate_ts_cover[OF wf insme e_obs])
  have wfo': "wf_obs e'" using wf' e'_mem by (auto simp: wf_obs_seq_def list_all_iff)
  have b1: "enat (fst (to_ts_range e')) \<le> snd (to_ts_range e')" by (rule wf_obs_ts_le[OF wfo'])
  have exE: "snd (to_ts_range e) = enat (fst (to_ts_range e))" using exact am by simp
  have f1: "enat (fst (to_ts_range e)) \<le> enat (fst (to_ts_range e'))" using le1 by simp
  have f2: "snd (to_ts_range e') \<le> enat (fst (to_ts_range e))" using le2 exE by simp
  have back_: "enat (fst (to_ts_range e')) \<le> enat (fst (to_ts_range e))" using b1 f2 by (rule order_trans)
  have "enat (fst (to_ts_range e')) = enat (fst (to_ts_range e))" using back_ f1 by (rule order_antisym)
  hence eqf: "fst (to_ts_range e') = fst (to_ts_range e)" by simp
  have ge: "enat (fst (to_ts_range e)) \<le> snd (to_ts_range e')" using b1 eqf by simp
  have "snd (to_ts_range e') = enat (fst (to_ts_range e))" using f2 ge by (rule order_antisym)
  hence eqs: "snd (to_ts_range e') = snd (to_ts_range e)" using exE by simp
  have "to_ts_range e' = to_ts_range e" using eqf eqs by (metis prod.collapse)
  thus ?thesis using am' am by simp
qed

lemma insert_into_obsseq_mem_preserve:
  assumes wf: "wf_obs_seq obs" and mem: "e \<in> set obs" and ne: "\<not> inside_tp tp e" and tpne: "tp \<noteq> 0"
  shows "e \<in> set (insert_into_obsseq tp ts obs)"
proof -
  let ?i = "find_index_obs tp compare_tp obs"
  have il: "?i < length obs" and instp: "inside_tp tp (obs ! ?i)" using find_index_obs_inside[OF wf] by auto
  have neI: "e \<noteq> obs ! ?i" using ne instp by auto
  have "e \<in> set (take ?i obs @ obs ! ?i # drop (Suc ?i) obs)" using mem id_take_nth_drop[OF il] by simp
  hence e_in: "e \<in> set (take ?i obs) \<union> set (drop (Suc ?i) obs)" using neI by auto
  have suf_gen: "\<And>k. k < length obs \<Longrightarrow> (if k + 1 = length obs then [] else rev (take (length obs - k - 1) (rev obs))) = drop (Suc k) obs"
  proof -
    fix k assume kl: "k < length obs"
    show "(if k + 1 = length obs then [] else rev (take (length obs - k - 1) (rev obs))) = drop (Suc k) obs"
    proof (cases "k + 1 = length obs")
      case True thus ?thesis by simp
    next
      case neq: False
      have le: "Suc k \<le> length obs" using kl by simp
      have e1: "length obs - k - 1 = length obs - Suc k" by simp
      have e2: "length obs - (length obs - Suc k) = Suc k" using le by (rule diff_diff_cancel)
      have "rev (take (length obs - k - 1) (rev obs)) = drop (Suc k) obs" by (simp add: take_rev e1 e2)
      thus ?thesis using neq by simp
    qed
  qed
  have suf: "(if ?i + 1 = length obs then [] else rev (take (length obs - ?i - 1) (rev obs))) = drop (Suc ?i) obs"
    by (rule suf_gen[OF il])
  show "e \<in> set (insert_into_obsseq tp ts obs)"
    using e_in tpne suf unfolding insert_into_obsseq_def Let_def by (auto split: obs.splits if_splits)
qed

lemma insert_preserves_lit_cover:
  assumes wf: "wf_obs_seq obs"
    and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
    and tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
    and tshi: "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    and tpne: "tp \<noteq> 0"
    and lit_p: "find (inside_tp p) obs = Some (Literal p tsp)"
  shows "find (inside_tp p) (insert_into_obsseq tp ts obs) = Some (Literal p tsp)"
proof -
  let ?obs' = "insert_into_obsseq tp ts obs"
  have wf': "wf_obs_seq ?obs'" by (rule wf_obs_seq_insert_into_obsseq[OF wf notlit tslo tshi])
  have memp: "Literal p tsp \<in> set obs" using lit_p by (metis find_Some_iff nth_mem)
  have insp: "inside_tp p (Literal p tsp)" by simp
  let ?i = "find_index_obs tp compare_tp obs"
  have il: "?i < length obs" and instp: "inside_tp tp (obs ! ?i)" using find_index_obs_inside[OF wf] by auto
  have memi: "obs ! ?i \<in> set obs" using il by simp
  have pne: "p \<noteq> tp"
  proof
    assume eq: "p = tp"
    have itp: "inside_tp tp (Literal p tsp)" using insp eq by simp
    have "obs ! ?i = Literal p tsp" by (rule cover_entry_unique[OF wf memi memp instp itp])
    thus False using notlit eq by auto
  qed
  have notin: "\<not> inside_tp tp (Literal p tsp)" using pne by simp
  have memp': "Literal p tsp \<in> set ?obs'" by (rule insert_into_obsseq_mem_preserve[OF wf memp notin tpne])
  have fp': "find (inside_tp p) ?obs' = Some (obs_cover p ?obs')" by (rule wf_obs_seq_find[OF wf'])
  have covmem: "obs_cover p ?obs' \<in> set ?obs'" using fp' by (metis find_Some_iff nth_mem)
  have covins: "inside_tp p (obs_cover p ?obs')" using fp' by (metis find_Some_iff)
  have "obs_cover p ?obs' = Literal p tsp" by (rule cover_entry_unique[OF wf' covmem memp' covins insp])
  thus ?thesis using fp' by simp
qed

definition obs_after :: "obs_seq \<Rightarrow> ('k, 'a) input list \<Rightarrow> obs_seq" where
  "obs_after obs ins = foldl (\<lambda>ob ip. case ip of input.TS tp ts \<Rightarrow> insert_into_obsseq tp ts ob | _ \<Rightarrow> ob) obs ins"

lemma obs_after_Nil[simp]: "obs_after obs [] = obs"
  by (simp add: obs_after_def)

lemma obs_after_Cons[simp]:
  "obs_after obs (input.Val k i v # ins) = obs_after obs ins"
  "obs_after obs (input.Adv k i # ins) = obs_after obs ins"
  "obs_after obs (input.TS tp ts # ins) = obs_after (insert_into_obsseq tp ts obs) ins"
  by (simp_all add: obs_after_def)

definition obs_reflects_trace where
  "obs_reflects_trace \<pi> obs \<longleftrightarrow>
     (\<forall>k t. ooo\<tau> \<pi> k = Some t \<longrightarrow> find (inside_tp k) obs = Some (Literal k t)) \<and>
     (\<forall>k t. find (inside_tp k) obs = Some (Literal k t) \<longrightarrow> ooo\<tau> \<pi> k = Some t) \<and>
     (\<forall>k. approximate_ts k obs = oooTsInterval \<pi> k)"

lemma tp_qualifies_window:
  assumes refl: "obs_reflects_trace \<pi> obs"
  shows "tp_qualifies I obs j i \<longleftrightarrow>
         (\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow>
                 ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I)"
proof -
  have ats: "\<And>k. approximate_ts k obs = (ooolower \<pi> k, oooupper \<pi> k)"
    using refl unfolding obs_reflects_trace_def by (simp add: oooTsInterval_def)
  have q_alt: "tp_qualifies I obs j i \<longleftrightarrow>
     (left I = 0 \<or> oooupper \<pi> j + enat (left I) \<le> enat (ooolower \<pi> i))
     \<and> oooupper \<pi> i \<le> enat (ooolower \<pi> j) + right I"
    unfolding tp_qualifies_def ats by simp
  have nei: "enat (ooolower \<pi> i) \<le> oooupper \<pi> i" by (metis ooolower_le_oooupper)
  have nej: "enat (ooolower \<pi> j) \<le> oooupper \<pi> j" by (metis ooolower_le_oooupper)
  show ?thesis
  proof
    assume q: "tp_qualifies I obs j i"
    show "\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow>
                 ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I"
    proof (intro allI impI)
      fix \<tau> \<tau>' assume ti: "ooolower \<pi> i \<le> \<tau>" and tiu: "enat \<tau> \<le> oooupper \<pi> i"
        and tj: "ooolower \<pi> j \<le> \<tau>'" and tju: "enat \<tau>' \<le> oooupper \<pi> j"
      have R: "enat (\<tau> - \<tau>') \<le> right I"
      proof -
        have "enat \<tau> \<le> enat (ooolower \<pi> j) + right I" using tiu q q_alt by auto
        hence "enat (\<tau> - ooolower \<pi> j) \<le> right I" by (cases "right I") auto
        moreover have "\<tau> - \<tau>' \<le> \<tau> - ooolower \<pi> j" using tj by (simp add: diff_le_mono2)
        ultimately show ?thesis by (meson enat_ord_simps(1) order_trans)
      qed
      have L: "left I \<le> \<tau> - \<tau>'"
      proof (cases "left I = 0")
        case True thus ?thesis by simp
      next
        case False
        hence "oooupper \<pi> j + enat (left I) \<le> enat (ooolower \<pi> i)" using q q_alt by auto
        then obtain u where uj: "oooupper \<pi> j = enat u" and ul: "u + left I \<le> ooolower \<pi> i"
          by (cases "oooupper \<pi> j") auto
        have "\<tau>' \<le> u" using tju uj by simp
        thus ?thesis using ul ti by simp
      qed
      show "mem (\<tau> - \<tau>') I" using L R by simp
    qed
  next
    assume W: "\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow>
                 ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I"
    have R: "oooupper \<pi> i \<le> enat (ooolower \<pi> j) + right I"
    proof (rule ccontr)
      assume nr: "\<not> oooupper \<pi> i \<le> enat (ooolower \<pi> j) + right I"
      then obtain r where rI: "right I = enat r" by (cases "right I") auto
      have "\<exists>\<tau>. ooolower \<pi> i \<le> \<tau> \<and> enat \<tau> \<le> oooupper \<pi> i \<and> ooolower \<pi> j + r < \<tau>"
      proof (cases "oooupper \<pi> i")
        case (enat u)
        have "ooolower \<pi> j + r < u" using nr rI enat by simp
        moreover have "ooolower \<pi> i \<le> u" using nei enat by simp
        ultimately show ?thesis using enat by (intro exI[of _ u]) simp
      next
        case infinity
        show ?thesis
          by (intro exI[of _ "max (ooolower \<pi> i) (ooolower \<pi> j + r + 1)"]) (simp add: infinity)
      qed
      then obtain \<tau> where t1: "ooolower \<pi> i \<le> \<tau>" and t2: "enat \<tau> \<le> oooupper \<pi> i"
        and t3: "ooolower \<pi> j + r < \<tau>" by blast
      have "mem (\<tau> - ooolower \<pi> j) I" using W[rule_format, OF t1 t2 order_refl nej] .
      hence "\<tau> - ooolower \<pi> j \<le> r" using rI by simp
      thus False using t3 by simp
    qed
    have L: "left I = 0 \<or> oooupper \<pi> j + enat (left I) \<le> enat (ooolower \<pi> i)"
    proof (cases "left I = 0")
      case True thus ?thesis by simp
    next
      case False
      have "oooupper \<pi> j + enat (left I) \<le> enat (ooolower \<pi> i)"
      proof (cases "oooupper \<pi> j")
        case infinity
        let ?t = "max (ooolower \<pi> j) (ooolower \<pi> i)"
        have "mem (ooolower \<pi> i - ?t) I"
          using W[rule_format, OF order_refl nei, of ?t] by (simp add: infinity)
        hence "left I \<le> ooolower \<pi> i - ?t" by simp
        hence "left I = 0" by simp
        thus ?thesis using False by simp
      next
        case (enat u)
        have lju: "ooolower \<pi> j \<le> u" using nej enat by simp
        have "mem (ooolower \<pi> i - u) I"
          using W[rule_format, OF order_refl nei lju] enat by simp
        hence "left I \<le> ooolower \<pi> i - u" by simp
        hence "u + left I \<le> ooolower \<pi> i" using False by simp
        thus ?thesis using enat by simp
      qed
      thus ?thesis by simp
    qed
    show "tp_qualifies I obs j i" using L R q_alt by simp
  qed
qed

lemma obs_cover_mem_inside:
  assumes wf: "wf_obs_seq obs"
  shows "obs_cover k obs \<in> set obs" and "inside_tp k (obs_cover k obs)"
  using wf_obs_seq_find[OF wf, of k] by (metis find_Some_iff nth_mem) (metis find_Some_iff wf wf_obs_seq_find)

fun valid_ts where
  "valid_ts f obs [] = True"
| "valid_ts f obs (input.Val k i v # is) = valid_ts f obs is"
| "valid_ts f obs (input.Adv k i # is) = ((\<forall>p < i. \<exists>t. find (inside_tp p) obs = Some (Literal p t)) \<and> valid_ts (f(k := i)) obs is)"
| "valid_ts f obs (input.TS tp ts # is) =
     (min (f 1) (f 2) \<le> tp \<and>
      (\<forall>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t) \<and>
      fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts \<and>
      enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<and>
      valid_ts f (insert_into_obsseq tp ts obs) is)"


text \<open>=== relocated from Since.thy: generic map / alive / tp_qualifies helpers, shared by the GC cleaner and the negative operators ===\<close>

definition alive_tp where
  \<comment> \<open>buffer-survival at a single time-point tp (= clean_up_sats' Past drop-complement, generic over tp).
     Unifies cond_active (tp = highest_tp) and cond_passive (tp = beta_tp), and is the coverage-anchor predicate.\<close>
  "alive_tp fr I obs tp \<longleftrightarrow>
     \<not> (tp < fr \<and> enat (fst (approximate_ts tp obs)) + right I < enat (fst (approximate_ts fr obs)))"

definition alive_act where "alive_act fr I obs s \<longleftrightarrow> alive_tp fr I obs (highest_tp s)"

definition alive_park where "alive_park fr I obs s \<longleftrightarrow> alive_tp fr I obs (beta_tp s)"

lemma map_of_clean_lookup:
  \<comment> \<open>A Some-lookup in map_of (map the (filter (\<noteq>None) (map f xs))) traces back to some f a = Some (k,v).\<close>
  assumes "map_of (map the (filter (\<lambda>i. i \<noteq> None) (map f xs))) k = Some v"
  shows "\<exists>a\<in>set xs. f a = Some (k, v)"
  using map_of_SomeD[OF assms] by (fastforce simp: image_iff split: option.splits)

lemma map_of_fst_strip:
  \<comment> \<open>strip the key-projection map (\<lambda>((a,_),x).(a,x)) from a map_of Some-lookup.\<close>
  assumes "map_of (map (\<lambda>((a,_),x). (a, x)) ys) k = Some w"
  shows "\<exists>bs. ((k, bs), w) \<in> set ys"
proof -
  from assms have "(k, w) \<in> set (map (\<lambda>((a,_),x). (a, x)) ys)" by (rule map_of_SomeD)
  thus ?thesis by (fastforce split: prod.splits)
qed

lemma some_in_clean:
  \<comment> \<open>an element of (map the (filter (\<noteq>None) ys)) came from a Some in ys.\<close>
  assumes "x \<in> set (map the (filter (\<lambda>i. i \<noteq> None) ys))"
  shows "Some x \<in> set ys"
  using assms by (auto simp: image_iff split: option.splits)

lemma back_index_dom_helper:
  "fst ` set (map fst m3) = dom (map_of (map (\<lambda>((a,_),x). (a, x)) m3))"
proof -
  have "fst ` set (map fst m3) = (\<lambda>e. fst (fst e)) ` set m3" by (simp add: image_image)
  moreover have "dom (map_of (map (\<lambda>((a,_),x). (a, x)) m3)) = (\<lambda>e. fst (fst e)) ` set m3"
  proof -
    have feq: "fst \<circ> (\<lambda>((a,_),x). (a, x)) = (\<lambda>e. fst (fst e))"
      by (auto simp: fun_eq_iff split: prod.splits)
    have "dom (map_of (map (\<lambda>((a,_),x). (a, x)) m3)) = fst ` set (map (\<lambda>((a,_),x). (a, x)) m3)"
      by (rule dom_map_of_conv_image_fst)
    also have "\<dots> = (\<lambda>e. fst (fst e)) ` set m3" by force
    finally show ?thesis .
  qed
  ultimately show ?thesis by simp
qed

lemma map_clean_fst_some:
  \<comment> \<open>generic (abstract ys): an element of the keys of (map the (filter (\<noteq>None) ys)) came from a Some in ys.\<close>
  assumes "x \<in> set (map (\<lambda>(\<beta>,_). \<beta>) (map the (filter (\<lambda>i. i \<noteq> None) ys)))"
  shows "\<exists>e. Some e \<in> set ys \<and> x = fst e"
  using assms by (auto simp: case_prod_beta image_iff split: option.splits)

lemma fst_map_mem: "y \<in> set (map fst zs) \<Longrightarrow> \<exists>e\<in>set zs. y = fst e"
  by auto

lemma map_fstfst_clean_eq_filter:
  \<comment> \<open>if a per-key function f tags each surviving key \<alpha> with key \<alpha> (fst\<circ>fst (the (f \<alpha>)) = \<alpha>), the cleaned
     key-list reduces to a filter of the input — used to inherit distinctness.\<close>
  assumes "\<And>\<alpha>. \<alpha> \<in> set \<alpha>s \<Longrightarrow> f \<alpha> \<noteq> None \<Longrightarrow> fst (fst (the (f \<alpha>))) = \<alpha>"
  shows "map (\<lambda>e. fst (fst e)) (map the (filter (\<lambda>i. i \<noteq> None) (map f \<alpha>s))) = filter (\<lambda>\<alpha>. f \<alpha> \<noteq> None) \<alpha>s"
  using assms by (induct \<alpha>s) auto

lemma clean_up_sats_alive_survives:
  \<comment> \<open>if a Sat has an alive (non-expired-at-f_tp) active or parked component, clean_up_sats keeps it (\<noteq>None):
     the inline cond_active/cond_passive ARE alive_act/alive_park, so a witness keeps the corresponding filter nonempty.\<close>
  assumes "(\<exists>s\<in>set (active sats). alive_act f_tp I obs s) \<or> (\<exists>s\<in>set (parked sats). alive_park f_tp I obs s)"
  shows "\<exists>sats'. clean_up_sats Temporal.Past f_tp I obs \<beta> sats = Some (\<beta>, sats')"
proof -
  have "filter (\<lambda>sat. let tp = highest_tp sat; (tp_ts, _) = approximate_ts tp obs; (f_ts, _) = approximate_ts f_tp obs
                      in \<not> (tp < f_tp \<and> enat tp_ts + right I < enat f_ts)) (active sats) \<noteq> []
      \<or> filter (\<lambda>sat. let tp = beta_tp sat; (tp_ts, _) = approximate_ts tp obs; (f_ts, _) = approximate_ts f_tp obs
                      in \<not> (tp < f_tp \<and> enat tp_ts + right I < enat f_ts)) (parked sats) \<noteq> []"
    using assms by (auto simp: filter_empty_conv alive_act_def alive_park_def alive_tp_def case_prod_beta Let_def)
  thus ?thesis by (auto simp: clean_up_sats_def Let_def case_prod_beta)
qed

lemma tp_qualifies_insert_det:
  assumes wf: "wf_obs_seq obs"
    and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
    and tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
    and tshi: "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    and exact_j: "snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
    and exact_i: "snd (approximate_ts i obs) = enat (fst (approximate_ts i obs))"
  shows "tp_qualifies I (insert_into_obsseq tp ts obs) j i = tp_qualifies I obs j i"
proof -
  have wj: "approximate_ts j (insert_into_obsseq tp ts obs) = approximate_ts j obs"
    by (rule approximate_ts_insert_exact[OF wf notlit tslo tshi exact_j])
  have wi: "approximate_ts i (insert_into_obsseq tp ts obs) = approximate_ts i obs"
    by (rule approximate_ts_insert_exact[OF wf notlit tslo tshi exact_i])
  show ?thesis unfolding tp_qualifies_def wj wi ..
qed

lemma back_index_all_\<beta>_mem:
  \<comment> \<open>a member of back_index_all_\<beta> a back_index comes from an (a, vals) entry of back_index. For L42.\<close>
  assumes "b \<in> set (back_index_all_\<beta> a back_index)"
  shows "\<exists>vals. (a, vals) \<in> set back_index \<and> b \<in> set vals"
proof (cases "find (\<lambda>(val, _). val = a) back_index")
  case None thus ?thesis using assms by (simp add: back_index_all_\<beta>_def)
next
  case (Some z)
  obtain val' vals where z: "z = (val', vals)" by (cases z)
  with Some have fv: "find (\<lambda>(val, _). val = a) back_index = Some (val', vals)" by simp
  from assms Some z have bvals: "b \<in> set vals" by (simp add: back_index_all_\<beta>_def)
  from fv have "(val', vals) \<in> set back_index" and "val' = a"
     by (metis find_Some_iff nth_mem) (metis (mono_tags, lifting) Some case_prodD find_Some_iff2 z)
  thus ?thesis using bvals by auto
qed

lemma back_index_all_\<beta>_distinct_eq:
  \<comment> \<open>under distinct \<alpha>-keys, back_index_all_\<beta> reads back the \<beta>-list of the (unique) entry for a.
     Identifies back_index_all_\<beta> \<alpha> back_index' with the clean_up \<beta>s', for the wf_sincei' G1 conjunct.\<close>
  assumes "(a, bs) \<in> set bi" and "distinct (back_index_all_\<alpha> bi)"
  shows "back_index_all_\<beta> a bi = bs"
  using assms unfolding back_index_all_\<beta>_def back_index_all_\<alpha>_def
proof (induct bi)
  case Nil thus ?case by simp
next
  case (Cons p ps)
  obtain a' bs' where p: "p = (a', bs')" by (cases p)
  show ?case
  proof (cases "a' = a")
    case True
    have "a \<notin> set (map (\<lambda>(val, _). val) ps)" using Cons.prems(2) p True by auto
    hence notin: "(a, bs) \<notin> set ps" by (force simp: case_prod_beta image_iff)
    have "bs' = bs" using Cons.prems(1) p True notin by auto
    thus ?thesis using p True by simp
  next
    case False
    have m: "(a, bs) \<in> set ps" using Cons.prems(1) p False by auto
    have d: "distinct (map (\<lambda>(val, _). val) ps)" using Cons.prems(2) by simp
    from Cons.hyps[OF m d] p False show ?thesis by simp
  qed
qed

end
