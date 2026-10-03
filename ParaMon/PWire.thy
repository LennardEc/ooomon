theory PWire
  imports PSpec
begin

section \<open>Tokens between stations (decision D20)\<close>

text \<open>A verdict token is RANGED: @{text "OV lo hi t"} says that the tuple @{term t} holds at
  every time-point of @{text "[lo, hi)"}.  A claim token carries the exact set of newly settled
  (tuple, time-point) pairs, as a value of the abstract carrier @{typ pclaim}
  (decision D17) whose denotation is @{const pcset}.\<close>

datatype pout = OV nat nat "event_data list" | OC pclaim

fun pverds :: "pout list \<Rightarrow> (event_data list \<times> nat) set" where
  "pverds [] = {}"
| "pverds (OV lo hi t # os) = {(t, i) | i. lo \<le> i \<and> i < hi} \<union> pverds os"
| "pverds (OC C # os) = pverds os"

fun pclaims :: "pout list \<Rightarrow> (event_data list \<times> nat) set" where
  "pclaims [] = {}"
| "pclaims (OV lo hi t # os) = pclaims os"
| "pclaims (OC C # os) = pcset C \<union> pclaims os"

lemma pverds_append [simp]: "pverds (xs @ ys) = pverds xs \<union> pverds ys"
  by (induct xs rule: pverds.induct) auto

lemma pclaims_append [simp]: "pclaims (xs @ ys) = pclaims xs \<union> pclaims ys"
  by (induct xs rule: pclaims.induct) auto

text \<open>Legality, threaded through the batch: a verdict only at pairs not yet claimed and with
  the node's arity; a claim fresh against everything claimed so far and arity-pure.\<close>

fun pvalid_outputs :: "(event_data list \<times> nat) set \<Rightarrow> nat \<Rightarrow> pout list \<Rightarrow> bool" where
  "pvalid_outputs D n [] = True"
| "pvalid_outputs D n (OV lo hi t # os) =
     (length t = n \<and> (\<forall>i. lo \<le> i \<and> i < hi \<longrightarrow> (t, i) \<notin> D) \<and> pvalid_outputs D n os)"
| "pvalid_outputs D n (OC C # os) =
     (pcset C \<inter> D = {} \<and> (\<forall>(t, i) \<in> pcset C. length t = n) \<and> pvalid_outputs (D \<union> pcset C) n os)"

lemma pvalid_outputs_append_iff:
  "pvalid_outputs D n (xs @ ys) \<longleftrightarrow> pvalid_outputs D n xs \<and> pvalid_outputs (D \<union> pclaims xs) n ys"
  by (induct D n xs rule: pvalid_outputs.induct) (auto simp: Un_assoc)

lemma pvalid_outputs_verds_only:
  "(\<forall>x \<in> set os. \<exists>lo hi t. x = OV lo hi t) \<Longrightarrow>
   pvalid_outputs D n os \<longleftrightarrow> (\<forall>(t, i) \<in> pverds os. (t, i) \<notin> D) \<and>
     (\<forall>x \<in> set os. case x of OV lo hi t \<Rightarrow> length t = n | OC C \<Rightarrow> True)"
proof (induct os)
  case Nil thus ?case by simp
next
  case (Cons x os)
  then obtain lo hi t where x: "x = OV lo hi t" by auto
  show ?case using Cons by (auto simp: x)
qed

section \<open>The station contract (decision L1)\<close>

text \<open>Per input token, a station preserves its invariant; its verdict tokens denote EXACTLY
  the verdicts the step adds; its claim tokens denote EXACTLY the settled pairs the step adds;
  its outputs are legal against what it had claimed before; and neither verdicts nor settled
  pairs are ever retracted.  The operator's own retention property is part of its invariant
  (decision D49).  A LEAF station reads the input protocol directly.\<close>

definition pleaf_ok ::
  "((Formula.name \<times> event_data list) ptrace \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow>
   ((Formula.name \<times> event_data list) ptrace \<Rightarrow> (event_data list \<times> nat) set) \<Rightarrow>
   ((Formula.name \<times> event_data list) ptrace \<Rightarrow> (event_data list \<times> nat) set) \<Rightarrow>
   nat \<Rightarrow> ('s \<Rightarrow> event_data ppin \<Rightarrow> pout list \<times> 's) \<Rightarrow> bool" where
  "pleaf_ok Inv SS VV n stp \<longleftrightarrow> (\<forall>\<pi> \<pi>' x s out s'.
     Inv \<pi> s \<longrightarrow> pext x \<pi> = Some \<pi>' \<longrightarrow> stp s x = (out, s') \<longrightarrow>
       Inv \<pi>' s' \<and> pvalid_outputs (SS \<pi>) n out \<and>
       pverds out = VV \<pi>' - VV \<pi> \<and> pclaims out = SS \<pi>' - SS \<pi> \<and>
       VV \<pi> \<subseteq> VV \<pi>' \<and> SS \<pi> \<subseteq> SS \<pi>')"

lemma pleaf_okI:
  assumes "\<And>\<pi> \<pi>' x s out s'. Inv \<pi> s \<Longrightarrow> pext x \<pi> = Some \<pi>' \<Longrightarrow> stp s x = (out, s') \<Longrightarrow>
     Inv \<pi>' s' \<and> pvalid_outputs (SS \<pi>) n out \<and>
     pverds out = VV \<pi>' - VV \<pi> \<and> pclaims out = SS \<pi>' - SS \<pi> \<and>
     VV \<pi> \<subseteq> VV \<pi>' \<and> SS \<pi> \<subseteq> SS \<pi>'"
  shows "pleaf_ok Inv SS VV n stp"
  using assms unfolding pleaf_ok_def by blast

end
