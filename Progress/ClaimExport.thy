theory ClaimExport
  imports ClaimInstance "HOL-Library.Code_Target_Nat"
begin

section \<open>Code export of the claim network\<close>

text \<open>The interface a frontend needs, mirroring OOOMon's Export: @{const wf_tra} to gate
  policies, @{const fv_tra} for the column order of emitted tuples, @{const a_gbuild_c} to compile
  a policy into an operator, @{const step} to feed one token and collect the outputs,
  @{const steps} for batch runs, @{const interval} and @{const enat} to assemble windows, and
  the datatype constructors to assemble policies, tokens and CLAIMS.  The fact-selector and
  region constructors are the input protocol's granularity ladder, which is what distinguishes
  this tool's input language from the reference tool's whole-time-point ranges.\<close>

subsection \<open>Tail-recursive list combinators for the target\<close>

text \<open>The reference monitor keeps whole claims with no garbage collection, so the temporal
  sweep builds long but finite intermediate claim lists.  The default code equations for
  @{const List.maps} and @{const append} recurse to the length of their argument, which
  overflows the native stack on those lists.  Both have tail-recursive equivalents built from
  @{const fold} and @{const rev}, which the target maps to loops.  These are @{attribute code}
  equations, proved equal to the originals, so nothing about the verified functions changes.\<close>

lemma append_code_tr [code]: "xs @ ys = fold (#) (rev xs) ys"
  by (simp add: fold_Cons_rev)

lemma maps_code_tr [code]:
  "List.maps f xs = rev (foldl (\<lambda>acc x. fold (#) (f x) acc) [] xs)"
proof -
  have gen: "foldl (\<lambda>acc x. fold (#) (f x) acc) a xs = rev (concat (map f xs)) @ a"
    for a
  proof (induct xs arbitrary: a)
    case Nil thus ?case by simp
  next
    case (Cons x xs)
    have "fold (#) (f x) a = rev (f x) @ a" by (simp add: fold_Cons_rev)
    thus ?case using Cons[of "rev (f x) @ a"] by simp
  qed
  show ?thesis using gen[of "[]"] by simp
qed

export_code
  (* conversions of the target mapping *)
  nat_of_integer integer_of_nat
  (* window assembly *)
  enat interval
  (* event data *)
  EInt EFloat EString
  (* terms *)
  Formula.Var Formula.Const
  (* policy constructors *)
  tra.Pred Equality FilterEq ExtendEq Exists tra.Union Join AntiJoin
  Prev Next Since Until NegSince NegUntil
  (* the granularity ladder: input claims *)
  GFSel NAny NIs NNot AAny ACell ANot ACellNot CAny CIs CNot Region
  (* tokens and outputs *)
  GVal GAdv GTS GoVal GoAdv
  (* the monitor: the generic network at the tuple instance *)
  wf_tra fv_tra a_gbuild_c step steps
  in OCaml module_name TimelyMonClaim file_prefix "timelymon_claim"

end
