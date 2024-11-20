theory ObservationSequence
  imports Main "HOL.List"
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

fun get_first :: "obs_seq \<Rightarrow> obs" where 
   "get_first [] = undefined"
 | "get_first (x#xs) = x"
fun get_last :: "obs_seq \<Rightarrow> obs" where 
   "get_last [] = undefined"
 | "get_last (x#[]) = x"
 | "get_last (x#xs) = get_last xs"
fun get_at :: "nat \<Rightarrow> obs_seq \<Rightarrow> obs" where
  "get_at index [] = undefined" 
| "get_at index (x#xs) = (if index=0 then x else get_at (index-1) xs)"
fun get_elem :: "nat \<Rightarrow> obs_seq \<Rightarrow> obs" where
  "get_elem 0 pseq = get_first pseq"
| "get_elem index pseq = (if index\<ge>(length pseq) then get_last pseq else get_at index pseq)"

datatype order = less | equal | greater
fun compare_ts :: "obs \<Rightarrow> tp \<Rightarrow> order" where
 "compare_ts interval ts = (case interval of
       Literal x a \<Rightarrow> if ts < a then less else if ts > a then greater else equal
     | Interval x y a b \<Rightarrow> if ts < a then less else if ts > b then greater else equal
     | InfInterval x a \<Rightarrow> if ts < a then less else equal)"

type_synonym comp =  "obs \<Rightarrow> tp \<Rightarrow> order"

fun find_index_helper :: "nat \<Rightarrow> nat \<Rightarrow> comp \<Rightarrow> obs_seq \<Rightarrow> nat option" where
  "find_index_helper tp index compare [] = None"
| "find_index_helper tp index compare (x#[]) = (if compare x tp = greater then Some (index+1) else Some index)"
| "find_index_helper tp index compare (x#xs) = (let comp = compare x tp in 
    if comp = greater then find_index_helper tp (index+1) compare xs else if comp=less then Some (index-1) else Some index)"
fun find_index_obs :: "nat \<Rightarrow> comp \<Rightarrow> obs_seq \<Rightarrow> nat option" where
  "find_index_obs tp compare pseq = find_index_helper tp 0 compare pseq"

fun linear_search_helper :: "nat \<Rightarrow> nat \<Rightarrow> comp \<Rightarrow> obs_seq \<Rightarrow> nat option" where
  "linear_search_helper tp index compare [] = None"
| "linear_search_helper tp index compare (x#[]) = (if compare x tp = greater then None else Some index)"
| "linear_search_helper tp index compare (x#xs) = (let comp = compare x tp in 
    if comp = greater then linear_search_helper tp (index+1) compare xs else if comp=less then Some (index-1) else Some index)"
fun linear_search :: "nat \<Rightarrow> comp \<Rightarrow> obs_seq \<Rightarrow> nat option" where
  "linear_search tp compare pseq = linear_search_helper tp 0 compare pseq"

fun iter_lowest_inner :: "obs_seq \<Rightarrow> nat \<Rightarrow> ts \<Rightarrow> ts \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> (nat \<times> bool)" where
  "iter_lowest_inner [] ind low_ts up_ts last_literal last_set = (last_literal, last_set)"
| "iter_lowest_inner (x#xs) ind low_ts up_ts last_literal last_set = 
    (let comp = compare_ts x low_ts in (
      if comp = less \<or> comp = equal then 
       (let (new_lit, new_set) = (case x of 
          Literal x tmp_ts \<Rightarrow> (if tmp_ts \<ge> low_ts \<and> tmp_ts \<le> up_ts then (ind,True) else (last_literal, last_set))
        | _ => (last_literal, last_set)) in iter_lowest_inner xs (ind-1) low_ts up_ts new_lit new_set)
      else 
       (last_literal, last_set)))"

fun iter_lowest ::  "obs_seq \<Rightarrow> nat \<Rightarrow> ts \<Rightarrow> ts \<Rightarrow> ts option" where
  "iter_lowest [] index low_ts up_ts = None"
| "iter_lowest obs j low_ts up_ts = 
     (let k = (if j+3 < length obs then j+2 else j+1); rev_obs = rev (take k obs);
     (last_literal, last_set) = iter_lowest_inner rev_obs k low_ts up_ts 0 False 
     in if last_set then Some last_literal else None)"

fun search_lowest :: "obs_seq \<Rightarrow> nat \<Rightarrow> ts \<Rightarrow> ts  \<Rightarrow> ts option" where
 "search_lowest obs index low_ts up_ts = (if index=0 then
    ((case (get_first obs) of 
         Literal x y \<Rightarrow> (let comp = (compare_ts (Literal x y) low_ts) in 
           if comp = equal \<or> comp = less then Some 0 else None)
      |  Interval x y a b \<Rightarrow> (if b \<ge> low_ts \<and> b \<le> up_ts then Some 1 else None)
      |  _ \<Rightarrow> None) )
   else iter_lowest obs index low_ts up_ts)"

fun iter_higest_inner :: "obs_seq \<Rightarrow> nat \<Rightarrow> ts \<Rightarrow> ts \<Rightarrow> bool \<Rightarrow>  nat \<Rightarrow> bool \<Rightarrow>(nat \<times> bool)" where
  "iter_higest_inner [] ind low_ts up_ts flag last_literal last_set = (last_literal, last_set)"
| "iter_higest_inner (x#xs) ind low_ts up_ts flag last_literal last_set = 
    (let comp = compare_ts x up_ts in (
      if comp = greater \<or> comp = equal then 
       (let (new_lit, new_set) = (case x of 
          Literal x tmp_ts \<Rightarrow> (if tmp_ts \<ge> low_ts \<and> tmp_ts \<le> up_ts then (ind,True) else (last_literal, last_set))
        | _ => (last_literal, last_set)) in if last_set \<and> flag  then (last_literal, last_set) else iter_higest_inner xs (ind-1) low_ts up_ts flag new_lit new_set )
      else 
       (last_literal, last_set)))"

fun iter_highest :: "obs_seq \<Rightarrow> nat \<Rightarrow> ts \<Rightarrow> ts \<Rightarrow> bool \<Rightarrow> ts option" where
  "iter_highest [] index low_ts up_ts flag= None"
| "iter_highest obs j low_ts up_ts flag = (let rev_obs = rev (take (j+1) obs);
        (last_literal, last_set) = iter_higest_inner rev_obs (j+1) low_ts up_ts flag 0 False
        in if last_set then Some last_literal else None)"

fun search_highest :: "obs_seq \<Rightarrow> nat \<Rightarrow> ts \<Rightarrow> ts \<Rightarrow> ts option" where
 "search_highest obs k low_ts up_ts =
    (if length obs = k+1 then  
       iter_highest obs k low_ts up_ts True
     else 
       iter_highest obs k low_ts up_ts False)"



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


definition actual_look_up_ts_implementation :: "tp \<Rightarrow> obs_seq \<Rightarrow> obs" where
  "actual_look_up_ts_implementation tp obs = nth obs (bin_search tp 0 (length obs-1) obs)"

definition lookup_obs :: "tp \<Rightarrow> obs_seq \<Rightarrow> obs" where 
 "lookup_obs tp obs = the (find (\<lambda>i. (case i of
    Literal tp' _ \<Rightarrow> tp = tp' | Interval l _ u _ \<Rightarrow> tp \<in> {l .. u} | InfInterval l _ \<Rightarrow> tp \<ge> l)) obs)"

end