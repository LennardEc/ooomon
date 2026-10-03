theory PClaim
  imports PEmbed
begin

section \<open>Abstract claim carriers (decision D17)\<close>

text \<open>Claims travel as values of two abstract types, each an exact copy of a set type: FACT
  claims enter through the input protocol, PAIR claims flow between stations.  Stations are
  written with lifted operations and proven on the denotations @{text fcset} and
  @{text pcset}.  The executable representation is attached separately by
  @{text code_datatype} (the column decision diagram of wave W1), so it can be swapped without
  touching any station proof.  A watermark is a fact claim that is neither finite nor cofinite,
  which is why HOL's own set code cannot carry claims.  Pair claims are over @{typ event_data}
  only: a code constructor must have the carrier's most general type, and the executable
  representation orders branch keys by the @{typ event_data} comparator.\<close>

typedef 'a fclaim = "UNIV :: ((Formula.name \<times> 'a list) \<times> nat) set set"
  morphisms fcset Abs_fclaim by simp

setup_lifting type_definition_fclaim

typedef pclaim = "UNIV :: (event_data list \<times> nat) set set"
  morphisms pcset Abs_pclaim by simp

setup_lifting type_definition_pclaim

lemma fcset_Abs_fclaim [simp]: "fcset (Abs_fclaim A) = A"
  by (simp add: Abs_fclaim_inverse)

lemma pcset_Abs_pclaim [simp]: "pcset (Abs_pclaim A) = A"
  by (simp add: Abs_pclaim_inverse)

subsection \<open>Generic pair-claim operations\<close>

lift_definition pc_empty :: pclaim is "{}" .

lift_definition pc_union :: "pclaim \<Rightarrow> pclaim \<Rightarrow> pclaim" is "(\<union>)" .

lift_definition pc_minus :: "pclaim \<Rightarrow> pclaim \<Rightarrow> pclaim" is "(-)" .

lemmas pc_ops_rep [simp] = pc_empty.rep_eq pc_union.rep_eq pc_minus.rep_eq

end
