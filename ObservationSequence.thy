theory ObservationSequence
  imports "HOL-Library.Extended_Nat"
begin

type_synonym tp = "nat"
type_synonym ts = "nat"

datatype obs = Literal tp ts | Interval tp ts tp ts | InfInterval tp ts
type_synonym obs_seq = "obs list"

fun to_ts_range :: "obs \<Rightarrow> nat \<times> enat" where
  "to_ts_range (Literal _ ts)     = (ts, ts)"
| "to_ts_range (Interval _ a _ b) = (a, b)"
| "to_ts_range (InfInterval _ a)  = (a, \<infinity>)"

fun inside_tp :: "tp \<Rightarrow> obs \<Rightarrow> bool" where
  "inside_tp tp interval = (case interval of
          Literal a x \<Rightarrow> (a = tp)
        | Interval a x b y \<Rightarrow> (tp \<ge> a \<and> tp \<le> b)
        | InfInterval a x \<Rightarrow> (tp \<ge> a))"

definition approximate_ts :: "tp \<Rightarrow> obs_seq \<Rightarrow> (nat \<times> enat)" where
  "approximate_ts tp obs = to_ts_range (the (find (\<lambda>ob. inside_tp tp ob) obs))"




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

(* used *)
definition associated_time_points :: "enat \<Rightarrow> enat \<Rightarrow> obs_seq \<Rightarrow> (nat \<times> nat) option" where
  "associated_time_points low up obs = find_assoc_tps_inner low up obs None"




(* used*)
datatype order = less | equal | greater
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

definition insert_into_obsseq :: "tp \<Rightarrow> ts \<Rightarrow> obs_seq \<Rightarrow> obs_seq" where
 "insert_into_obsseq tp ts obs = (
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