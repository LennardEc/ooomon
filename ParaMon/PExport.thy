theory PExport
  imports PMonW1 "HOL-Library.Code_Target_Nat"
begin

section \<open>Code export of the W1 monitor (wave W1, step 6)\<close>

text \<open>The interface the frontend needs: the policy constructors and the well-formedness gate,
  the free-variable order of emitted tuples, the raw tokens (facts, list fact diagrams as claims,
  timestamps, the two end modes), the monitor's initial state and step, the reports, and the
  constructors and projections a printer reads (verdict tokens, pair claims as trees, run sets).
  Everything between a parsed raw token and an output token runs the proven code.\<close>

subsection \<open>Tail-recursive list combinators for the target\<close>

text \<open>The default code equations for @{const append} and @{const List.maps} recurse to the length
  of their first argument, which overflows the native stack on long lists (for example the entries
  of a wide branch map).  These equivalents are built from @{const fold} and @{const rev}, which the
  target maps to loops; they are proved equal to the originals.\<close>

lemma p_append_code_tr [code]: "xs @ ys = fold (#) (rev xs) ys"
  by (simp add: fold_Cons_rev)

lemma p_maps_code_tr [code]:
  "List.maps f xs = rev (foldl (\<lambda>acc x. fold (#) (f x) acc) [] xs)"
proof -
  have gen: "foldl (\<lambda>acc x. fold (#) (f x) acc) a xs = rev (concat (map f xs)) @ a" for a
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
  (* event data and terms *)
  EInt EFloat EString Formula.Var Formula.Const
  (* policies: the W1 fragment is a single predicate *)
  PPred wf_ptra fv_ptra
  (* raw tokens; a claim is a list fact diagram *)
  RVal RAdv RTS REnd EPrefix EFinal CLeaf CNode runs_empty runs_ins runs_tail
  (* the monitor *)
  KClaims KPresence w1_init w1_step
  (* reports *)
  AAccepted AMaybeClipped AEmpty ASettledFact ADuplicate ADated AOutOfBox
  DConsistent DConflicting DUnknown
  (* what a printer reads *)
  OV OC PT et_rep TLeaf TNode RBT_Impl.entries Rep_runs
  in OCaml module_name ParaMon file_prefix "paramon"

end
