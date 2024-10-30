theory ObservationSequence
  imports Main "HOL.List"
begin

type_synonym tp = "nat"
type_synonym ts = "nat"

datatype InternalIntervals = Literal "tp × ts" | Interval "tp × ts × tp × ts" | InfInterval "tp × ts"
datatype ReturnIntervals = ReturnLiteral "ts" | ReturnInterval "ts × ts" | ReturnEmpty
(* timepoint range*)
type_synonym obs_seq = "InternalIntervals list"

(* helper functions *) 
fun contains :: "(tp × ts) ⇒ obs_seq ⇒ bool" where 
  "contains tup [] = False"
| "contains (tp, ts) (x#xs) =
    (case x of Literal (i_tp,i_ts) ⇒ if tp=i_tp ∧ ts=i_ts then True else contains (tp,ts) xs
    | _ ⇒ contains (tp,ts) xs)"

fun inside_tp :: "tp ⇒ InternalIntervals ⇒ bool" where
  "inside_tp tp interval = (case interval of
          Literal (a,b) ⇒ (a = tp)
        | Interval (a, b,x,y) ⇒ (tp ≥ a ∧ tp ≤ b)
        | InfInterval (a,b) ⇒ (tp ≥ a))"

fun get_first :: "obs_seq ⇒ InternalIntervals" where 
   "get_first [] = undefined"
 | "get_first (x#xs) = x"
fun get_last :: "obs_seq ⇒ InternalIntervals" where 
   "get_last [] = undefined"
 | "get_last (x#[]) = x"
 | "get_last (x#xs) = get_last xs"
fun get_at :: "nat ⇒ obs_seq ⇒ InternalIntervals" where
  "get_at index [] = undefined" 
| "get_at index (x#xs) = (if index=0 then x else get_at (index-1) xs)"
fun get_elem :: "nat ⇒ obs_seq ⇒ InternalIntervals" where
  "get_elem 0 pseq = get_first pseq"
| "get_elem index pseq = (if index≥(length pseq) then get_last pseq else get_at index pseq)"

datatype order = less | equal | greater
fun compare_tp :: "InternalIntervals ⇒ tp ⇒ order" where
 "compare_tp interval tp = (case interval of
       Literal(a,x) ⇒ if tp < a then less else if tp > a then greater else equal
     | Interval(a,b,x,y) ⇒ if tp < a then less else if tp > b then greater else equal
     | InfInterval(a,x) ⇒ if tp < a then less else equal)"

fun compare_ts :: "InternalIntervals ⇒ tp ⇒ order" where
 "compare_ts interval ts = (case interval of
       Literal(x,a) ⇒ if ts < a then less else if ts > a then greater else equal
     | Interval(x,y,a,b) ⇒ if ts < a then less else if ts > b then greater else equal
     | InfInterval(x,a) ⇒ if ts < a then less else equal)"

type_synonym comp =  "InternalIntervals ⇒ tp ⇒ order"

fun find_index_helper :: "nat ⇒ nat ⇒ comp ⇒ obs_seq ⇒ nat option" where
  "find_index_helper tp index compare [] = None"
| "find_index_helper tp index compare (x#[]) = (if compare x tp = greater then Some (index+1) else Some index)"
| "find_index_helper tp index compare (x#xs) = (let comp = compare x tp in 
    if comp = greater then find_index_helper tp (index+1) compare xs else if comp=less then Some (index-1) else Some index)"
fun find_index_obs :: "nat ⇒ comp ⇒ obs_seq ⇒ nat option" where
  "find_index_obs tp compare pseq = find_index_helper tp 0 compare pseq"

fun linear_search_helper :: "nat ⇒ nat ⇒ comp ⇒ obs_seq ⇒ nat option" where
  "linear_search_helper tp index compare [] = None"
| "linear_search_helper tp index compare (x#[]) = (if compare x tp = greater then None else Some index)"
| "linear_search_helper tp index compare (x#xs) = (let comp = compare x tp in 
    if comp = greater then linear_search_helper tp (index+1) compare xs else if comp=less then Some (index-1) else Some index)"
fun linear_search :: "nat ⇒ comp ⇒ obs_seq ⇒ nat option" where
  "linear_search tp compare pseq = linear_search_helper tp 0 compare pseq"

fun iter_lowest_inner :: "obs_seq ⇒ nat ⇒ ts ⇒ ts ⇒ nat ⇒ bool ⇒ (nat × bool)" where
  "iter_lowest_inner [] ind low_ts up_ts last_literal last_set = (last_literal, last_set)"
| "iter_lowest_inner (x#xs) ind low_ts up_ts last_literal last_set = 
    (let comp = compare_ts x low_ts in (
      if comp = less ∨ comp = equal then 
       (let (new_lit, new_set) = (case x of 
          Literal (x, tmp_ts) ⇒ (if tmp_ts ≥ low_ts ∧ tmp_ts ≤ up_ts then (ind,True) else (last_literal, last_set))
        | _ => (last_literal, last_set)) in iter_lowest_inner xs (ind-1) low_ts up_ts new_lit new_set)
      else 
       (last_literal, last_set)))"

fun iter_lowest ::  "obs_seq ⇒ nat ⇒ ts ⇒ ts ⇒ ts option" where
  "iter_lowest [] index low_ts up_ts = None"
| "iter_lowest obs j low_ts up_ts = 
     (let k = (if j+3 < length obs then j+2 else j+1); rev_obs = rev (take k obs);
     (last_literal, last_set) = iter_lowest_inner rev_obs k low_ts up_ts 0 False 
     in if last_set then Some last_literal else None)"

fun search_lowest :: "obs_seq ⇒ nat ⇒ ts ⇒ ts  ⇒ ts option" where
 "search_lowest obs index low_ts up_ts = (if index=0 then
    ((case (get_first obs) of 
         Literal (x,y) ⇒ (let comp = (compare_ts (Literal (x,y)) low_ts) in 
           if comp = equal ∨ comp = less then Some 0 else None)
      |  Interval (x,y,a,b) ⇒ (if b ≥ low_ts ∧ b ≤ up_ts then Some 1 else None)
      |  _ ⇒ None) )
   else iter_lowest obs index low_ts up_ts)"

fun iter_higest_inner :: "obs_seq ⇒ nat ⇒ ts ⇒ ts ⇒ bool ⇒  nat ⇒ bool ⇒(nat × bool)" where
  "iter_higest_inner [] ind low_ts up_ts flag last_literal last_set = (last_literal, last_set)"
| "iter_higest_inner (x#xs) ind low_ts up_ts flag last_literal last_set = 
    (let comp = compare_ts x up_ts in (
      if comp = greater ∨ comp = equal then 
       (let (new_lit, new_set) = (case x of 
          Literal (x, tmp_ts) ⇒ (if tmp_ts ≥ low_ts ∧ tmp_ts ≤ up_ts then (ind,True) else (last_literal, last_set))
        | _ => (last_literal, last_set)) in if last_set ∧ flag  then (last_literal, last_set) else iter_higest_inner xs (ind-1) low_ts up_ts flag new_lit new_set )
      else 
       (last_literal, last_set)))"

fun iter_highest :: "obs_seq ⇒ nat ⇒ ts ⇒ ts ⇒ bool ⇒ ts option" where
  "iter_highest [] index low_ts up_ts flag= None"
| "iter_highest obs j low_ts up_ts flag = (let rev_obs = rev (take (j+1) obs);
        (last_literal, last_set) = iter_higest_inner rev_obs (j+1) low_ts up_ts flag 0 False
        in if last_set then Some last_literal else None)"

fun search_highest :: "obs_seq ⇒ nat ⇒ ts ⇒ ts ⇒ ts option" where
 "search_highest obs k low_ts up_ts =
    (if length obs = k+1 then  
       iter_highest obs k low_ts up_ts True
     else 
       iter_highest obs k low_ts up_ts False)"

(* 
  functions 
*)

(*
  obs_seq.associated_interval_tp
  obs_seq.associated_interval_ts_exact
  obs_seq.associated_interval_ts_inexact
*)

abbreviation "obs_seq_init ≡ [InfInterval(0,0)]"

fun internal_to_return :: "tp ⇒ InternalIntervals ⇒ (bool × ReturnIntervals)" where
 "internal_to_return tp  x = (case x of
     Literal(tmp_tp, tmp_ts) ⇒ (if tp=tmp_tp then (True, ReturnLiteral(tmp_ts)) else (False, ReturnEmpty))
   | Interval(l_tp, l_ts, u_tp, u_ts) ⇒ (if l_tp ≥ tp ∧ tp ≤ u_tp then (True, ReturnInterval(l_ts,u_ts)) else (False, ReturnEmpty))
   | InfInterval(_,_) ⇒ (True, ReturnEmpty))"

fun obs_seqs_look_up_ts :: "tp ⇒ obs_seq ⇒ ReturnIntervals" where 
 "obs_seqs_look_up_ts tp obs = snd (hd (filter (λ(a,b). a) (map (λinterval. internal_to_return tp interval) obs)))"

(*invar os σ ⇒ look_up_ts os l u*)
fun obs_seq_look_up_tp :: "obs_seq ⇒ ts ⇒ ts ⇒ ReturnIntervals" where
 "obs_seq_look_up_tp obs low_ts up_ts = (
    let opt_ind_lower = find_index_obs low_ts compare_ts obs;
        opt_ind_upper = find_index_obs up_ts compare_ts obs;
        new_ind_lower = case opt_ind_lower of None ⇒ None | Some x ⇒ search_lowest obs x low_ts up_ts;
        new_ind_upper = case opt_ind_upper of None ⇒ None | Some x ⇒ search_highest obs x low_ts up_ts in
      (case (new_ind_lower, new_ind_upper) of
          (Some(l_ind), Some(r_ind)) ⇒ (let lower = (case get_elem l_ind obs of Literal(a,b) ⇒ a | _ ⇒ 0);
                                             upper = (case get_elem r_ind obs of Literal(a,b) ⇒ a | _ ⇒ 0) in
                   if lower = upper then ReturnLiteral(lower) else ReturnInterval(lower,upper))
         | (Some(l_ind), None) ⇒ (case get_elem l_ind obs of 
                                    Literal (a,b) ⇒ ReturnLiteral(a)
                                  | Interval (a,b,x,y) ⇒ ReturnInterval(a,b)
                                  | _ ⇒ ReturnEmpty)
        | (None, Some(r_ind)) ⇒ (case get_elem r_ind obs of 
                                    Literal (a,b) ⇒ ReturnLiteral(a)
                                  | Interval (a,b,x,y) ⇒ ReturnInterval(a,b)
                                  | _ ⇒ ReturnEmpty)
        | (None, None) ⇒ ReturnEmpty
))"
end