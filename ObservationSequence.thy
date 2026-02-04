theory ObservationSequence
  imports Main 
          "HOL.List" 
          "HOL-Library.Code_Target_Nat"
          "HOL-Library.Extended_Nat"
begin

type_synonym tp = "nat"
type_synonym ts = "nat"

datatype obs = Literal tp ts | Interval tp ts tp ts | InfInterval tp ts
type_synonym obs_seq = "obs list"

fun inside_tp :: "tp \<Rightarrow> obs \<Rightarrow> bool" where
  "inside_tp tp interval = (case interval of
          Literal a b \<Rightarrow> (a = tp)
        | Interval a b x y \<Rightarrow> (tp \<ge> a \<and> tp \<le> b)
        | InfInterval a b \<Rightarrow> (tp \<ge> a))"

datatype order = less | equal | greater
fun compare_ts :: "obs \<Rightarrow> tp \<Rightarrow> order" where
 "compare_ts interval ts = (case interval of
       Literal x a \<Rightarrow> if ts < a then less else if ts > a then greater else equal
     | Interval x y a b \<Rightarrow> if ts < a then less else if ts > b then greater else equal
     | InfInterval x a \<Rightarrow> if ts < a then less else equal)"

type_synonym comp =  "obs \<Rightarrow> tp \<Rightarrow> order"

fun find_index_helper :: "nat \<Rightarrow> nat \<Rightarrow> comp \<Rightarrow> obs_seq \<Rightarrow> nat" where
  "find_index_helper tp index compare [] = index"
| "find_index_helper tp index compare (x#[]) = (if compare x tp = greater then index+1 else index)"
| "find_index_helper tp index compare (x#xs) = (let comp = compare x tp in 
    if comp = greater then find_index_helper tp (index+1) compare xs else if comp=less then index-1 else index)"
fun find_index_obs :: "nat \<Rightarrow> comp \<Rightarrow> obs_seq \<Rightarrow> nat" where
  "find_index_obs tp compare pseq = find_index_helper tp 0 compare pseq"



definition compare_tp :: "obs \<Rightarrow> tp \<Rightarrow> order" where
 "compare_tp interval tp = (case interval of
       Literal a _ \<Rightarrow> if tp < a then less else if tp > a then greater else equal
     | Interval a _ b _ \<Rightarrow> if tp < a then less else if tp > b then greater else equal
     | InfInterval a _ \<Rightarrow> if tp < a then less else equal)"


function bin_search :: "tp \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> obs_seq \<Rightarrow> nat" where
 "bin_search tp start end obs = 
      (if start < end then 
        let mid = (start+end) div 2 in 
          (case compare_tp (nth obs mid) tp of 
                equal \<Rightarrow>  mid 
              | greater \<Rightarrow> bin_search tp (mid+1) end obs
              | less \<Rightarrow> bin_search tp start (mid-1) obs)
      else end)"
  by(auto)
termination
  apply(relation "measure (\<lambda>(tp, start, end, obs). end-start)")
    apply(auto)
  done

declare bin_search.simps[simp del]


definition approximate_ts :: "tp \<Rightarrow> obs_seq \<Rightarrow> (nat \<times> enat)" where
  "approximate_ts tp obs = 
        (let res = nth obs (bin_search tp 0 (length obs-1) obs) in
        (case res of 
              Literal _ ts \<Rightarrow> (ts, ts)
            | Interval _ ts_a _ ts_b \<Rightarrow> (ts_a, ts_b)
            | InfInterval _ ts_a \<Rightarrow> (ts_a, \<infinity>))    
)"


definition actual_look_up_ts_implementation :: "tp \<Rightarrow> obs_seq \<Rightarrow> obs" where
  "actual_look_up_ts_implementation tp obs = nth obs (bin_search tp 0 (length obs-1) obs)"

definition lookup_obs :: "tp \<Rightarrow> obs_seq \<Rightarrow> obs" where 
 "lookup_obs tp obs = the (find (\<lambda>i. (case i of
    Literal tp' _ \<Rightarrow> tp = tp' | Interval l _ u _ \<Rightarrow> tp \<in> {l .. u} | InfInterval l _ \<Rightarrow> tp \<ge> l)) obs)"

(* 
   find the first literal below or equal low_ts 
   find the last literal greater or equal
*)

fun find_and_break_lower :: "ts \<Rightarrow> ts \<Rightarrow> obs_seq \<Rightarrow> tp option" where
  "find_and_break_lower low up [] = None"
| "find_and_break_lower low up (x#xs) = (
    case x of
      Literal tp ts \<Rightarrow> (if ts \<ge> low \<and> ts \<le> up then Some tp else find_and_break_lower low up xs)
    | Interval a b c d \<Rightarrow> find_and_break_lower low up xs
    | e \<Rightarrow> None
)"


fun find_and_break_upper :: "ts \<Rightarrow> ts \<Rightarrow> tp option \<Rightarrow> obs_seq \<Rightarrow> tp option" where
  "find_and_break_upper low up opt [] = opt"
| "find_and_break_upper low up opt (x#xs) = (
   case x of 
      Literal tp ts \<Rightarrow> (if ts \<ge> low \<and> ts \<le> up then find_and_break_upper low up (Some tp) xs else find_and_break_upper low up opt xs)
    | Interval _ _ _ _ \<Rightarrow> find_and_break_upper low up opt xs
    | _ \<Rightarrow> opt
)"

definition find_upper :: "ts \<Rightarrow> enat \<Rightarrow> tp option \<Rightarrow> obs_seq \<Rightarrow> tp option" where
  "find_upper low up opt obs = 
    (case up of
      \<infinity> \<Rightarrow> (case last obs of InfInterval a _ \<Rightarrow> Some a | _ \<Rightarrow> None)     
      | enat up \<Rightarrow> find_and_break_upper low up opt obs)"

definition between :: "enat \<Rightarrow> enat \<Rightarrow> nat \<Rightarrow> bool" where
  "between low up val \<equiv> (case low of \<infinity> \<Rightarrow> False | enat m \<Rightarrow> val \<ge> m) \<and> (case up of \<infinity> \<Rightarrow> True | enat n \<Rightarrow> val \<le> n)"

definition acc_merge :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) option \<Rightarrow> (nat \<times> nat) option" where
  "acc_merge low up acc = (case acc of
      None \<Rightarrow> Some (low, up)
    | Some (l, u) \<Rightarrow> Some (min low l, max u up)    
)"

fun find_assoc_tps_inner :: "enat \<Rightarrow> enat \<Rightarrow> obs_seq \<Rightarrow> (nat \<times> nat) option \<Rightarrow> (nat \<times> nat) option" where
  "find_assoc_tps_inner low up [] acc = acc"
| "find_assoc_tps_inner low up (x#xs) acc = (case x of 
    Literal tp ts \<Rightarrow> 
      find_assoc_tps_inner low up xs (if between low up ts then acc_merge tp tp acc else acc)
  | Interval l_tp l_ts u_tp u_ts \<Rightarrow> find_assoc_tps_inner low up xs (if between low up l_ts \<and> between low up u_ts 
                     then acc_merge l_tp u_tp acc else acc)
  | InfInterval tp ts \<Rightarrow> find_assoc_tps_inner low up xs (if between low up ts then acc_merge tp tp acc else acc))"

definition associated_time_points :: "enat \<Rightarrow> enat \<Rightarrow> obs_seq \<Rightarrow> (nat \<times> nat) option" where
  "associated_time_points low up obs = find_assoc_tps_inner low up obs None"


definition ts_to_tp :: "ts \<Rightarrow> ts \<Rightarrow> obs_seq \<Rightarrow> obs" where 
 "ts_to_tp low up obs_seq = (
    case (find_and_break_lower low up obs_seq, find_and_break_upper low up None obs_seq) of
      (Some (l_tp), Some (u_tp)) \<Rightarrow> (if l_tp = u_tp then Literal l_tp l_tp else Interval l_tp l_tp u_tp u_tp)
    | (Some (l_tp), None) \<Rightarrow> Literal l_tp l_tp
    | (None, Some (l_tp)) \<Rightarrow> Literal l_tp l_tp
    | (None, None) \<Rightarrow> InfInterval 0 0
)"

value "ts_to_tp 0 3 [Literal 0 0, Literal 1 1, Literal 2 2, Literal 3 3, InfInterval 4 3]"
value "ts_to_tp 3 3 [Literal 0 0, Interval 1 0 2 3, Literal 3 3, InfInterval 4 3]"

value "(let 
 obs =  [Literal 0 0, Literal 1 1, Literal 2 2, Literal 3 3, InfInterval 4 4];
 lower = find_and_break_lower 0 3 obs;
 upper = find_and_break_upper 0 4 None obs
in
 (lower, upper))"

definition has_tp :: "tp \<Rightarrow> obs_seq \<Rightarrow> bool" where
 "has_tp tp obs = (\<not>(Option.is_none (find (\<lambda>ob. case ob of Literal tp' _ \<Rightarrow> tp'=tp | _ \<Rightarrow> False) obs)))"

definition is_literal :: "nat \<Rightarrow> obs_seq \<Rightarrow> bool" where
 "is_literal index obs = (case obs ! index of Literal _ _ \<Rightarrow> True | _ \<Rightarrow> False)"

definition insert_into_obsseq :: "tp \<Rightarrow> ts \<Rightarrow> obs_seq \<Rightarrow> obs_seq" where
 "insert_into_obsseq tp ts obs = (if has_tp tp obs then obs else
    (if tp=0 then 
     (let elems = (case (obs ! 0) of
         Literal tp ts \<Rightarrow> [Literal tp ts] 
       | Interval tp' ts' tp'' ts'' \<Rightarrow> [Literal tp ts, Interval (tp+1) ts tp'' ts'']
       | InfInterval tp' ts' \<Rightarrow> [Literal tp ts, InfInterval (tp+1) ts] )
     in
      elems @ (if length obs > 1 then rev (butlast (rev obs)) else []))
    else
     (let index = find_index_obs tp compare_tp obs; 
        elems = case nth obs index of
        Literal tp' ts' \<Rightarrow> (if tp'< tp then [Literal tp' ts', Literal tp ts] else [Literal tp ts, Literal tp' ts']) 
      | Interval tp' ts' tp'' ts'' \<Rightarrow> (if tp'=tp then if tp'=tp'' then [Literal tp ts] else [Literal tp ts, Interval (tp+1) ts tp'' ts''] 
                                     else if tp''=tp+1 then [Interval tp' ts' (tp-1) ts, Literal tp ts, Interval (tp+1) ts tp'' ts'']
                                     else if tp''=tp then [Interval tp' ts' (tp-1) ts , Literal tp ts]
                                     else [Interval tp' ts' (tp-1) ts, Literal tp ts, Interval (tp+1) ts tp'' ts''])
      | InfInterval tp' ts' \<Rightarrow> (if tp'=tp then [Literal tp ts, InfInterval (tp+1) ts] else [Interval tp' ts' (tp-1) ts, Literal tp ts, InfInterval (tp+1) ts]);
      prefix = take index obs;
      suffix = (if index+1 = length obs then [] else  rev (take (length obs - index -1) (rev obs)))
     in 
      prefix @ elems @ suffix
)))"

value "insert_into_obsseq 1 1 [InfInterval 0 0]"
value "insert_into_obsseq 4 5 [InfInterval 0 0]"
value "insert_into_obsseq 0 0 [InfInterval 0 0]"
value "insert_into_obsseq 4 4 [Literal 0 0, Interval 1 0 4 5, Literal 5 5, InfInterval 6 5]"
value "insert_into_obsseq 2 2 [Literal 0 0, Interval 1 0 3 4, Literal 4 4, Literal 5 5, InfInterval 6 5]"
value "insert_into_obsseq 3 3 [Literal 0 0, Interval 1 0 1 2, Literal 2 2, Interval 3 2 3 4, Literal 4 4, Literal 5 5, InfInterval 6 5]"


end