theory ClaimExample
  imports ClaimInstance
begin

section \<open>A small executable run\<close>

text \<open>The formula is an anti-join, @{text "P(x) \<and> \<not> Q(x)"}.  Its verdict at a time-point needs
  the guard @{text Q} to be SETTLED there, and the input protocol can settle it at any rung of
  the granularity ladder.  The trace below uses a different rung at each of the first three
  time-points: the exact valuation, then the whole predicate, then the whole time-point.  The
  monitor releases the same verdict in all three cases, and the run is evaluated by the code
  generator, so the example executes rather than merely denotes.\<close>

abbreviation Pname :: Formula.name where "Pname \<equiv> STR ''P''"
abbreviation Qname :: Formula.name where "Qname \<equiv> STR ''Q''"

definition ex_phi :: tra where
  "ex_phi = AntiJoin (Pred Pname [Formula.Var 0]) (Pred Qname [Formula.Var 0])"

lemma ex_phi_wf: "wf_tra ex_phi"
  by (simp add: ex_phi_def)

abbreviation at_tp :: "nat \<Rightarrow> region" where
  "at_tp i \<equiv> Region 0 [(i, i)]"

text \<open>The three claims, in increasing coarseness.  Each names a set of FACTS and a set of
  time-points; what changes from one to the next is only how much of the fact space it covers.\<close>

abbreviation settle_valuation :: "event_data \<Rightarrow> nat \<Rightarrow> asel gfsel \<times> region" where
  "settle_valuation d i \<equiv> (GFSel (NIs Qname) (ACell [CIs d]), at_tp i)"

abbreviation settle_predicate :: "nat \<Rightarrow> asel gfsel \<times> region" where
  "settle_predicate i \<equiv> (GFSel (NIs Qname) AAny, at_tp i)"

abbreviation settle_timepoint :: "nat \<Rightarrow> asel gfsel \<times> region" where
  "settle_timepoint i \<equiv> (GFSel NAny AAny, at_tp i)"

definition ex_trace :: "asel gcpin list" where
  "ex_trace =
     [ GTS 0 10, GVal Pname 0 [EInt 1], GAdv [settle_valuation (EInt 1) 0],
       GTS 1 20, GVal Pname 1 [EInt 2], GAdv [settle_predicate 1],
       GTS 2 30, GVal Pname 2 [EInt 3], GAdv [settle_timepoint 2] ]"

definition verdicts :: "asel gcroutput list \<Rightarrow> (tp \<times> event_data list) list" where
  "verdicts out = List.map_filter (\<lambda>z. case z of GoVal i v \<Rightarrow> Some (i, v) | _ \<Rightarrow> None) out"

definition ex_run :: "(tp \<times> event_data list) list" where
  "ex_run = verdicts (fst (steps (a_gbuild_c ex_phi) ex_trace))"

text \<open>The run, evaluated by the code generator.  One verdict per time-point: the anti-join
  released @{text "P(x) \<and> \<not> Q(x)"} for the witness at each of the three, although the guard was
  settled by a different rung of the ladder each time.\<close>

lemma ex_run_value: "ex_run = [(0, [EInt 1]), (1, [EInt 2]), (2, [EInt 3])]"
  by eval

text \<open>The verdicts are genuinely gated on settledness, not on the witness alone: the same facts
  without any claim release nothing, because nothing rules out a later @{text Q}.\<close>

definition ex_trace_unsettled :: "asel gcpin list" where
  "ex_trace_unsettled =
     [ GTS 0 10, GVal Pname 0 [EInt 1],
       GTS 1 20, GVal Pname 1 [EInt 2],
       GTS 2 30, GVal Pname 2 [EInt 3] ]"

lemma ex_run_unsettled:
  "verdicts (fst (steps (a_gbuild_c ex_phi) ex_trace_unsettled)) = []"
  by eval

text \<open>And a guard that does arrive refutes its witness, even at the finest rung.\<close>

definition ex_trace_refuted :: "asel gcpin list" where
  "ex_trace_refuted =
     [ GTS 0 10, GVal Pname 0 [EInt 1], GVal Qname 0 [EInt 1],
       GAdv [settle_valuation (EInt 1) 0] ]"

lemma ex_run_refuted:
  "verdicts (fst (steps (a_gbuild_c ex_phi) ex_trace_refuted)) = []"
  by eval

text \<open>The same run as a standalone OCaml module, so the example is executable outside Isabelle
  as well as inside it.\<close>

export_code
  ex_run ex_phi ex_trace verdicts a_gbuild_c steps
  nat_of_integer integer_of_nat
  EInt EFloat EString GoVal GoAdv
  in OCaml module_name TimelyMonExample file_prefix "timelymon_example"

end
