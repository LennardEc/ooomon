theory PExportNative
  imports PExport PNatNative
begin

section \<open>Code export of the W1 monitor with native checked naturals (decision D31)\<close>

text \<open>The same interface as the export in @{theory ParaMon.PExport}, printed with the native
  natural numbers of @{theory ParaMon.PNatNative}.  The Zarith export is kept as the cross-check
  build: on every input on which this build does not stop with \<open>NatNative.Overflow\<close>, the two
  print the same outputs.\<close>

export_code
  nat_of_integer integer_of_nat
  EInt EFloat EString Formula.Var Formula.Const
  PPred wf_ptra fv_ptra
  RVal RAdv RTS REnd EPrefix EFinal CLeaf CNode runs_empty runs_ins runs_tail
  KClaims KPresence w1_init w1_step
  AAccepted AMaybeClipped AEmpty ASettledFact ADuplicate ADated AOutOfBox
  DConsistent DConflicting DUnknown
  OV OC PT et_rep TLeaf TNode RBT_Impl.entries Rep_runs
  in OCaml module_name ParaMon file_prefix "paramon_native"

end
