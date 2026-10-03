theory PSpec
  imports PProtocol
begin

section \<open>Interval pass tests with the pass-side diagonal (decision D06)\<close>

text \<open>A candidate @{term j} for the anchor @{term i} PASSES the interval test once every pair of
  timestamps admissible in their boxes satisfies it, or on the diagonal @{term "i = j"} when the
  interval contains 0 (the elapsed time is then 0 in every completion, whatever the timestamp).
  The fail tests @{const pifail}/@{const pufail} (from @{text PTrace}) already carry the
  fail-side diagonal, so on the diagonal the two are complementary.\<close>

definition pitest :: "'a ptrace \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> \<I> \<Rightarrow> bool" where
  "pitest \<pi> i j I \<longleftrightarrow> (i = j \<and> mem 0 I) \<or>
    (\<forall>t t'. plower \<pi> i \<le> t \<longrightarrow> enat t \<le> pupper \<pi> i \<longrightarrow>
      plower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> pupper \<pi> j \<longrightarrow> mem (t - t') I)"

definition putest :: "'a ptrace \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> \<I> \<Rightarrow> bool" where
  "putest \<pi> i j I \<longleftrightarrow> (i = j \<and> mem 0 I) \<or>
    (\<forall>t t'. plower \<pi> i \<le> t \<longrightarrow> enat t \<le> pupper \<pi> i \<longrightarrow>
      plower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> pupper \<pi> j \<longrightarrow> mem (t' - t) I)"

section \<open>The semantics, parametric in the settled family\<close>

type_synonym 'a pfamily = "ptra \<Rightarrow> ((nat \<rightharpoonup> 'a) \<times> nat) set"

text \<open>Progress's @{const ooomon_rt}, transcribed onto @{typ ptra} and the open-tail trace, with
  the pass tests above in every temporal clause and two new clauses for @{text POnce} and
  @{text PEventually}.  The family is read at exactly the three gates: the negated child of
  @{text PAntiJoin} and the windows of @{text PNegSince}/@{text PNegUntil}.\<close>

primrec pmon ::
  "event_data pfamily \<Rightarrow> (Formula.name \<times> event_data list) ptrace \<Rightarrow>
   (nat \<rightharpoonup> event_data) \<Rightarrow> nat \<Rightarrow> ptra \<Rightarrow> bool" where
  "pmon S \<pi> v i (PPred r ts) = ((r, map (eval_trm v) ts) \<in> p\<Gamma> \<pi> i)"
| "pmon S \<pi> v i (PExtendEq \<alpha> x t) = (pmon S \<pi> v i \<alpha> \<and> the (v x) = eval_trm v t)"
| "pmon S \<pi> v i (PFilterEq \<alpha> neg t1 t2) = (pmon S \<pi> v i \<alpha> \<and> (if neg then Not else id) (eval_trm v t1 = eval_trm v t2))"
| "pmon S \<pi> v i (PEquality t1 t2) = (pknown \<pi> i \<and> eval_trm v t1 = eval_trm v t2)"
| "pmon S \<pi> v i (PUnion \<alpha> \<beta>) = (pmon S \<pi> v i \<alpha> \<or> pmon S \<pi> v i \<beta>)"
| "pmon S \<pi> v i (PJoin \<alpha> \<beta>) = (pmon S \<pi> v i \<alpha> \<and> pmon S \<pi> v i \<beta>)"
| "pmon S \<pi> v i (PAntiJoin \<alpha> \<beta>) = (pmon S \<pi> v i \<alpha> \<and> \<not> pmon S \<pi> v i \<beta> \<and> (v, i) \<in> S \<beta>)"
| "pmon S \<pi> v i (PExists \<alpha>) = (\<exists>z. pmon S \<pi> (case_nat (Some z) v) i \<alpha>)"
| "pmon S \<pi> v i (PNext I \<beta>) = (putest \<pi> i (Suc i) I \<and> pmon S \<pi> v (Suc i) \<beta>)"
| "pmon S \<pi> v i (PPrev I \<beta>) = (case i of 0 \<Rightarrow> False | Suc j \<Rightarrow> pitest \<pi> i j I \<and> pmon S \<pi> v j \<beta>)"
| "pmon S \<pi> v i (PSince \<alpha> I \<beta>) =
     (\<exists>j\<le>i. pitest \<pi> i j I \<and> pmon S \<pi> v j \<beta> \<and> (\<forall>k \<in> {j <.. i}. pmon S \<pi> v k \<alpha>))"
| "pmon S \<pi> v i (PUntil \<alpha> I \<beta>) =
     (\<exists>j\<ge>i. putest \<pi> i j I \<and> pmon S \<pi> v j \<beta> \<and> (\<forall>k \<in> {i ..< j}. pmon S \<pi> v k \<alpha>))"
| "pmon S \<pi> v i (PNegSince \<alpha> I \<beta>) =
     (\<exists>j\<le>i. pitest \<pi> i j I \<and> pmon S \<pi> v j \<beta> \<and>
        (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha> \<and> \<not> pmon S \<pi> v k \<alpha>))"
| "pmon S \<pi> v i (PNegUntil \<alpha> I \<beta>) =
     (\<exists>j\<ge>i. putest \<pi> i j I \<and> pmon S \<pi> v j \<beta> \<and>
        (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha> \<and> \<not> pmon S \<pi> v k \<alpha>))"
| "pmon S \<pi> v i (POnce I \<beta>) = (\<exists>j\<le>i. pitest \<pi> i j I \<and> pmon S \<pi> v j \<beta>)"
| "pmon S \<pi> v i (PEventually I \<beta>) = (\<exists>j\<ge>i. putest \<pi> i j I \<and> pmon S \<pi> v j \<beta>)"

section \<open>Escapes: what the data alone decides\<close>

definition pdec ::
  "(Formula.name \<times> event_data list) ptrace \<Rightarrow> (nat \<rightharpoonup> event_data) \<Rightarrow> nat \<Rightarrow> ptra \<Rightarrow> bool" where
  "pdec \<pi> v i \<alpha> \<longleftrightarrow> pmon (\<lambda>_. {}) \<pi> v i \<alpha>"

text \<open>The FALSE side, family-independent (decision F0-Q1).  A pair is DECIDED FALSE when the
  formula fails at it in every completion.  It mentions no settled family, so admitting it keeps
  the licence monotone in the family; it only grows as the trace grows, because a legal extension
  only removes completions.  Operators realise an under-approximation of it.\<close>

definition penv_agree :: "nat set \<Rightarrow> (nat \<rightharpoonup> event_data) \<Rightarrow> event_data list \<Rightarrow> bool" where
  "penv_agree X m v \<longleftrightarrow> (\<forall>x \<in> X. v ! x = the (m x))"

definition pdecF ::
  "(Formula.name \<times> event_data list) ptrace \<Rightarrow> (nat \<rightharpoonup> event_data) \<Rightarrow> nat \<Rightarrow> ptra \<Rightarrow> bool" where
  "pdecF \<pi> m j \<phi> \<longleftrightarrow> (\<forall>\<sigma> v. pembed \<pi> \<sigma> \<longrightarrow> penv_agree (FV_ptra \<phi>) m v \<longrightarrow> \<not> psat \<sigma> v j \<phi>)"

text \<open>When a window CANDIDATE is done.  A live candidate @{term j} for anchor @{term i} is done
  if its whole outcome is fixed: the interval test is determined to pass and both operands are
  settled along the window; or it is retired, because its witness operand is decided false, or a
  window operand rules it out (decided false for the positive operators, data-decided true for
  the negated ones).  Settled sets enter as arguments, so the same predicates serve the licence
  and its top.\<close>

definition pcand_since ::
  "(Formula.name \<times> event_data list) ptrace \<Rightarrow> ((nat \<rightharpoonup> event_data) \<times> nat) set \<Rightarrow>
   ((nat \<rightharpoonup> event_data) \<times> nat) set \<Rightarrow> (nat \<rightharpoonup> event_data) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> \<I> \<Rightarrow> ptra \<Rightarrow> ptra \<Rightarrow> bool" where
  "pcand_since \<pi> A B v i j I \<alpha> \<beta> \<longleftrightarrow>
     (pitest \<pi> i j I \<and> (v, j) \<in> B \<and> (\<forall>k \<in> {j <.. i}. (v, k) \<in> A)) \<or>
     pdecF \<pi> v j \<beta> \<or> (\<exists>k \<in> {j <.. i}. pdecF \<pi> v k \<alpha>)"

definition pcand_until ::
  "(Formula.name \<times> event_data list) ptrace \<Rightarrow> ((nat \<rightharpoonup> event_data) \<times> nat) set \<Rightarrow>
   ((nat \<rightharpoonup> event_data) \<times> nat) set \<Rightarrow> (nat \<rightharpoonup> event_data) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> \<I> \<Rightarrow> ptra \<Rightarrow> ptra \<Rightarrow> bool" where
  "pcand_until \<pi> A B v i j I \<alpha> \<beta> \<longleftrightarrow>
     (putest \<pi> i j I \<and> (v, j) \<in> B \<and> (\<forall>k \<in> {i ..< j}. (v, k) \<in> A)) \<or>
     pdecF \<pi> v j \<beta> \<or> (\<exists>k \<in> {i ..< j}. pdecF \<pi> v k \<alpha>)"

definition pcand_negsince ::
  "(Formula.name \<times> event_data list) ptrace \<Rightarrow> ((nat \<rightharpoonup> event_data) \<times> nat) set \<Rightarrow>
   ((nat \<rightharpoonup> event_data) \<times> nat) set \<Rightarrow> (nat \<rightharpoonup> event_data) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> \<I> \<Rightarrow> ptra \<Rightarrow> ptra \<Rightarrow> bool" where
  "pcand_negsince \<pi> A B v i j I \<alpha> \<beta> \<longleftrightarrow>
     (pitest \<pi> i j I \<and> (v, j) \<in> B \<and> (\<forall>k \<in> {j <.. i}. (v, k) \<in> A)) \<or>
     pdecF \<pi> v j \<beta> \<or> (\<exists>k \<in> {j <.. i}. pdec \<pi> v k \<alpha>)"

definition pcand_neguntil ::
  "(Formula.name \<times> event_data list) ptrace \<Rightarrow> ((nat \<rightharpoonup> event_data) \<times> nat) set \<Rightarrow>
   ((nat \<rightharpoonup> event_data) \<times> nat) set \<Rightarrow> (nat \<rightharpoonup> event_data) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> \<I> \<Rightarrow> ptra \<Rightarrow> ptra \<Rightarrow> bool" where
  "pcand_neguntil \<pi> A B v i j I \<alpha> \<beta> \<longleftrightarrow>
     (putest \<pi> i j I \<and> (v, j) \<in> B \<and> (\<forall>k \<in> {i ..< j}. (v, k) \<in> A)) \<or>
     pdecF \<pi> v j \<beta> \<or> (\<exists>k \<in> {i ..< j}. pdec \<pi> v k \<alpha>)"

definition pcand_once ::
  "(Formula.name \<times> event_data list) ptrace \<Rightarrow> ((nat \<rightharpoonup> event_data) \<times> nat) set \<Rightarrow>
   (nat \<rightharpoonup> event_data) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> \<I> \<Rightarrow> ptra \<Rightarrow> bool" where
  "pcand_once \<pi> B v i j I \<beta> \<longleftrightarrow> (pitest \<pi> i j I \<and> (v, j) \<in> B) \<or> pdecF \<pi> v j \<beta>"

definition pcand_eventually ::
  "(Formula.name \<times> event_data list) ptrace \<Rightarrow> ((nat \<rightharpoonup> event_data) \<times> nat) set \<Rightarrow>
   (nat \<rightharpoonup> event_data) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> \<I> \<Rightarrow> ptra \<Rightarrow> bool" where
  "pcand_eventually \<pi> B v i j I \<beta> \<longleftrightarrow> (putest \<pi> i j I \<and> (v, j) \<in> B) \<or> pdecF \<pi> v j \<beta>"

section \<open>The licence with box-determined (T3) temporal clauses (decision D03a)\<close>

text \<open>Progress's @{text coherent_rt} with two systematic edits.  Where a T2 clause demands a
  timestamp (@{term "r\<tau> \<pi> i \<noteq> None"} at the anchor and at every live candidate), the T3
  clause demands only that every live candidate is DONE: its interval outcome determined by the
  boxes and its operands settled, or the candidate retired by family-independent evidence.  An
  undated time-point whose outcome cannot depend on its timestamp no longer blocks.  The all-or-
  nothing kill escapes of Progress become per-candidate retirements.  Only family-independent
  escapes are admitted: the data-decided @{const pdec} and the semantic @{const pdecF}
  (decisions D03a, F0-Q1).\<close>

definition pcoh_Pred ::
  "(Formula.name \<times> event_data list) ptrace \<Rightarrow> event_data pfamily \<Rightarrow> bool" where
  "pcoh_Pred \<pi> S \<longleftrightarrow>
     (\<forall>r ts. S (PPred r ts) \<subseteq> {(v, i). ((r, map (eval_trm v) ts), i) \<in> psettled \<pi> \<or>
                                              (r, map (eval_trm v) ts) \<in> p\<Gamma> \<pi> i})"

definition pcoh_Equality ::
  "(Formula.name \<times> event_data list) ptrace \<Rightarrow> event_data pfamily \<Rightarrow> bool" where
  "pcoh_Equality \<pi> S \<longleftrightarrow>
     (\<forall>t1 t2. S (PEquality t1 t2) \<subseteq> {(v, i). pknown \<pi> i})"

definition pcoh_ExtendEq ::
  "(Formula.name \<times> event_data list) ptrace \<Rightarrow> event_data pfamily \<Rightarrow> bool" where
  "pcoh_ExtendEq \<pi> S \<longleftrightarrow>
     (\<forall>\<alpha> x t. S (PExtendEq \<alpha> x t) \<subseteq> S \<alpha>)"

definition pcoh_FilterEq ::
  "(Formula.name \<times> event_data list) ptrace \<Rightarrow> event_data pfamily \<Rightarrow> bool" where
  "pcoh_FilterEq \<pi> S \<longleftrightarrow>
     (\<forall>\<alpha> n a b. S (PFilterEq \<alpha> n a b) \<subseteq> S \<alpha>)"

definition pcoh_Union ::
  "(Formula.name \<times> event_data list) ptrace \<Rightarrow> event_data pfamily \<Rightarrow> bool" where
  "pcoh_Union \<pi> S \<longleftrightarrow>
     (\<forall>\<alpha> \<beta>. S (PUnion \<alpha> \<beta>) \<subseteq> (S \<alpha> \<inter> S \<beta>) \<union> {(v, i). pdec \<pi> v i (PUnion \<alpha> \<beta>)})"

definition pcoh_Join ::
  "(Formula.name \<times> event_data list) ptrace \<Rightarrow> event_data pfamily \<Rightarrow> bool" where
  "pcoh_Join \<pi> S \<longleftrightarrow>
     (\<forall>\<alpha> \<beta>. S (PJoin \<alpha> \<beta>) \<subseteq> S \<alpha> \<inter> S \<beta>)"

definition pcoh_AntiJoin ::
  "(Formula.name \<times> event_data list) ptrace \<Rightarrow> event_data pfamily \<Rightarrow> bool" where
  "pcoh_AntiJoin \<pi> S \<longleftrightarrow>
     (\<forall>\<alpha> \<beta>. S (PAntiJoin \<alpha> \<beta>) \<subseteq> (S \<alpha> \<inter> S \<beta>) \<union> {(v, i). pdec \<pi> v i \<beta>})"

definition pcoh_Exists ::
  "(Formula.name \<times> event_data list) ptrace \<Rightarrow> event_data pfamily \<Rightarrow> bool" where
  "pcoh_Exists \<pi> S \<longleftrightarrow>
     (\<forall>\<alpha>. S (PExists \<alpha>) \<subseteq> {(v, i). \<forall>z. (case_nat (Some z) v, i) \<in> S \<alpha>} \<union> {(v, i). pdec \<pi> v i (PExists \<alpha>)})"

definition pcoh_Prev ::
  "(Formula.name \<times> event_data list) ptrace \<Rightarrow> event_data pfamily \<Rightarrow> bool" where
  "pcoh_Prev \<pi> S \<longleftrightarrow>
     (\<forall>I \<beta>. S (PPrev I \<beta>) \<subseteq>
        {(v, i). \<forall>j. i = Suc j \<longrightarrow> pifail \<pi> i j I \<or> (pitest \<pi> i j I \<and> (v, j) \<in> S \<beta>) \<or> pdecF \<pi> v j \<beta>} \<union>
        {(v, i). pdec \<pi> v i (PPrev I \<beta>)})"

definition pcoh_Next ::
  "(Formula.name \<times> event_data list) ptrace \<Rightarrow> event_data pfamily \<Rightarrow> bool" where
  "pcoh_Next \<pi> S \<longleftrightarrow>
     (\<forall>I \<beta>. S (PNext I \<beta>) \<subseteq>
        {(v, i). pufail \<pi> i (Suc i) I \<or> (putest \<pi> i (Suc i) I \<and> (v, Suc i) \<in> S \<beta>) \<or> pdecF \<pi> v (Suc i) \<beta>} \<union>
        {(v, i). pdec \<pi> v i (PNext I \<beta>)})"

definition pcoh_Since ::
  "(Formula.name \<times> event_data list) ptrace \<Rightarrow> event_data pfamily \<Rightarrow> bool" where
  "pcoh_Since \<pi> S \<longleftrightarrow>
     (\<forall>\<alpha> I \<beta>. S (PSince \<alpha> I \<beta>) \<subseteq>
        {(v, i). \<forall>j \<in> pnreach_past \<pi> I i. pcand_since \<pi> (S \<alpha>) (S \<beta>) v i j I \<alpha> \<beta>} \<union>
        {(v, i). pdec \<pi> v i (PSince \<alpha> I \<beta>)})"

definition pcoh_NegSince ::
  "(Formula.name \<times> event_data list) ptrace \<Rightarrow> event_data pfamily \<Rightarrow> bool" where
  "pcoh_NegSince \<pi> S \<longleftrightarrow>
     (\<forall>\<alpha> I \<beta>. S (PNegSince \<alpha> I \<beta>) \<subseteq>
        {(v, i). \<forall>j \<in> pnreach_past \<pi> I i. pcand_negsince \<pi> (S \<alpha>) (S \<beta>) v i j I \<alpha> \<beta>} \<union>
        {(v, i). pdec \<pi> v i (PNegSince \<alpha> I \<beta>)})"

definition pcoh_Until ::
  "(Formula.name \<times> event_data list) ptrace \<Rightarrow> event_data pfamily \<Rightarrow> bool" where
  "pcoh_Until \<pi> S \<longleftrightarrow>
     (\<forall>\<alpha> I \<beta>. S (PUntil \<alpha> I \<beta>) \<subseteq>
        {(v, i). \<forall>j \<in> pnreach \<pi> I i. pcand_until \<pi> (S \<alpha>) (S \<beta>) v i j I \<alpha> \<beta>} \<union>
        {(v, i). pdec \<pi> v i (PUntil \<alpha> I \<beta>)})"

definition pcoh_NegUntil ::
  "(Formula.name \<times> event_data list) ptrace \<Rightarrow> event_data pfamily \<Rightarrow> bool" where
  "pcoh_NegUntil \<pi> S \<longleftrightarrow>
     (\<forall>\<alpha> I \<beta>. S (PNegUntil \<alpha> I \<beta>) \<subseteq>
        {(v, i). \<forall>j \<in> pnreach \<pi> I i. pcand_neguntil \<pi> (S \<alpha>) (S \<beta>) v i j I \<alpha> \<beta>} \<union>
        {(v, i). pdec \<pi> v i (PNegUntil \<alpha> I \<beta>)})"

definition pcoh_Once ::
  "(Formula.name \<times> event_data list) ptrace \<Rightarrow> event_data pfamily \<Rightarrow> bool" where
  "pcoh_Once \<pi> S \<longleftrightarrow>
     (\<forall>I \<beta>. S (POnce I \<beta>) \<subseteq>
        {(v, i). \<forall>j \<in> pnreach_past \<pi> I i. pcand_once \<pi> (S \<beta>) v i j I \<beta>} \<union>
        {(v, i). pdec \<pi> v i (POnce I \<beta>)})"

definition pcoh_Eventually ::
  "(Formula.name \<times> event_data list) ptrace \<Rightarrow> event_data pfamily \<Rightarrow> bool" where
  "pcoh_Eventually \<pi> S \<longleftrightarrow>
     (\<forall>I \<beta>. S (PEventually I \<beta>) \<subseteq>
        {(v, i). \<forall>j \<in> pnreach \<pi> I i. pcand_eventually \<pi> (S \<beta>) v i j I \<beta>} \<union>
        {(v, i). pdec \<pi> v i (PEventually I \<beta>)})"

definition pcoherent ::
  "(Formula.name \<times> event_data list) ptrace \<Rightarrow> event_data pfamily \<Rightarrow> bool" where
  "pcoherent \<pi> S \<longleftrightarrow>
     pcoh_Pred \<pi> S \<and>
     pcoh_Equality \<pi> S \<and>
     pcoh_ExtendEq \<pi> S \<and>
     pcoh_FilterEq \<pi> S \<and>
     pcoh_Union \<pi> S \<and>
     pcoh_Join \<pi> S \<and>
     pcoh_AntiJoin \<pi> S \<and>
     pcoh_Exists \<pi> S \<and>
     pcoh_Prev \<pi> S \<and>
     pcoh_Next \<pi> S \<and>
     pcoh_Since \<pi> S \<and>
     pcoh_NegSince \<pi> S \<and>
     pcoh_Until \<pi> S \<and>
     pcoh_NegUntil \<pi> S \<and>
     pcoh_Once \<pi> S \<and>
     pcoh_Eventually \<pi> S"

lemmas pcoh_defs = pcoh_Pred_def pcoh_Equality_def pcoh_ExtendEq_def pcoh_FilterEq_def pcoh_Union_def pcoh_Join_def pcoh_AntiJoin_def pcoh_Exists_def pcoh_Prev_def pcoh_Next_def pcoh_Since_def pcoh_NegSince_def pcoh_Until_def pcoh_NegUntil_def pcoh_Once_def pcoh_Eventually_def

section \<open>The top of the licence\<close>

primrec pfinest :: "(Formula.name \<times> event_data list) ptrace \<Rightarrow> event_data pfamily" where
  "pfinest \<pi> (PPred r ts) = {(v, i). ((r, map (eval_trm v) ts), i) \<in> psettled \<pi> \<or>
                                     (r, map (eval_trm v) ts) \<in> p\<Gamma> \<pi> i}"
| "pfinest \<pi> (PExtendEq \<alpha> x t) = pfinest \<pi> \<alpha>"
| "pfinest \<pi> (PFilterEq \<alpha> n t1 t2) = pfinest \<pi> \<alpha>"
| "pfinest \<pi> (PEquality t1 t2) = {(v, i). pknown \<pi> i}"
| "pfinest \<pi> (PUnion \<alpha> \<beta>) = (pfinest \<pi> \<alpha> \<inter> pfinest \<pi> \<beta>) \<union> {(v, i). pdec \<pi> v i (PUnion \<alpha> \<beta>)}"
| "pfinest \<pi> (PJoin \<alpha> \<beta>) = pfinest \<pi> \<alpha> \<inter> pfinest \<pi> \<beta>"
| "pfinest \<pi> (PAntiJoin \<alpha> \<beta>) = (pfinest \<pi> \<alpha> \<inter> pfinest \<pi> \<beta>) \<union> {(v, i). pdec \<pi> v i \<beta>}"
| "pfinest \<pi> (PExists \<alpha>) =
     {(v, i). \<forall>z. (case_nat (Some z) v, i) \<in> pfinest \<pi> \<alpha>} \<union> {(v, i). pdec \<pi> v i (PExists \<alpha>)}"
| "pfinest \<pi> (PNext I \<beta>) =
     {(v, i). pufail \<pi> i (Suc i) I \<or> (putest \<pi> i (Suc i) I \<and> (v, Suc i) \<in> pfinest \<pi> \<beta>) \<or> pdecF \<pi> v (Suc i) \<beta>} \<union>
     {(v, i). pdec \<pi> v i (PNext I \<beta>)}"
| "pfinest \<pi> (PPrev I \<beta>) =
     {(v, i). \<forall>j. i = Suc j \<longrightarrow> pifail \<pi> i j I \<or> (pitest \<pi> i j I \<and> (v, j) \<in> pfinest \<pi> \<beta>) \<or> pdecF \<pi> v j \<beta>} \<union>
     {(v, i). pdec \<pi> v i (PPrev I \<beta>)}"
| "pfinest \<pi> (PSince \<alpha> I \<beta>) =
     {(v, i). \<forall>j \<in> pnreach_past \<pi> I i. pcand_since \<pi> (pfinest \<pi> \<alpha>) (pfinest \<pi> \<beta>) v i j I \<alpha> \<beta>} \<union>
     {(v, i). pdec \<pi> v i (PSince \<alpha> I \<beta>)}"
| "pfinest \<pi> (PUntil \<alpha> I \<beta>) =
     {(v, i). \<forall>j \<in> pnreach \<pi> I i. pcand_until \<pi> (pfinest \<pi> \<alpha>) (pfinest \<pi> \<beta>) v i j I \<alpha> \<beta>} \<union>
     {(v, i). pdec \<pi> v i (PUntil \<alpha> I \<beta>)}"
| "pfinest \<pi> (PNegSince \<alpha> I \<beta>) =
     {(v, i). \<forall>j \<in> pnreach_past \<pi> I i. pcand_negsince \<pi> (pfinest \<pi> \<alpha>) (pfinest \<pi> \<beta>) v i j I \<alpha> \<beta>} \<union>
     {(v, i). pdec \<pi> v i (PNegSince \<alpha> I \<beta>)}"
| "pfinest \<pi> (PNegUntil \<alpha> I \<beta>) =
     {(v, i). \<forall>j \<in> pnreach \<pi> I i. pcand_neguntil \<pi> (pfinest \<pi> \<alpha>) (pfinest \<pi> \<beta>) v i j I \<alpha> \<beta>} \<union>
     {(v, i). pdec \<pi> v i (PNegUntil \<alpha> I \<beta>)}"
| "pfinest \<pi> (POnce I \<beta>) =
     {(v, i). \<forall>j \<in> pnreach_past \<pi> I i. pcand_once \<pi> (pfinest \<pi> \<beta>) v i j I \<beta>} \<union>
     {(v, i). pdec \<pi> v i (POnce I \<beta>)}"
| "pfinest \<pi> (PEventually I \<beta>) =
     {(v, i). \<forall>j \<in> pnreach \<pi> I i. pcand_eventually \<pi> (pfinest \<pi> \<beta>) v i j I \<beta>} \<union>
     {(v, i). pdec \<pi> v i (PEventually I \<beta>)}"

section \<open>The growing fragment (decision D54)\<close>

text \<open>Every theorem of the development is stated for formulas in the fragment @{term "pfrag K"},
  whose constructors all lie in @{term K}.  Each wave adds its constructor to @{text pdone} and
  discharges that constructor's cases, so the tree is sorry-free at the end of every wave.\<close>

datatype pctor = CPred | CExtendEq | CFilterEq | CEquality | CUnion | CJoin | CAntiJoin
  | CExists | CNext | CPrev | CSince | CUntil | CNegSince | CNegUntil | COnce | CEventually

primrec pctor_of :: "ptra \<Rightarrow> pctor" where
  "pctor_of (PPred r ts) = CPred"
| "pctor_of (PExtendEq \<alpha> x t) = CExtendEq"
| "pctor_of (PFilterEq \<alpha> n t1 t2) = CFilterEq"
| "pctor_of (PEquality t1 t2) = CEquality"
| "pctor_of (PUnion \<alpha> \<beta>) = CUnion"
| "pctor_of (PJoin \<alpha> \<beta>) = CJoin"
| "pctor_of (PAntiJoin \<alpha> \<beta>) = CAntiJoin"
| "pctor_of (PExists \<alpha>) = CExists"
| "pctor_of (PNext I \<beta>) = CNext"
| "pctor_of (PPrev I \<beta>) = CPrev"
| "pctor_of (PSince \<alpha> I \<beta>) = CSince"
| "pctor_of (PUntil \<alpha> I \<beta>) = CUntil"
| "pctor_of (PNegSince \<alpha> I \<beta>) = CNegSince"
| "pctor_of (PNegUntil \<alpha> I \<beta>) = CNegUntil"
| "pctor_of (POnce I \<beta>) = COnce"
| "pctor_of (PEventually I \<beta>) = CEventually"

primrec pfrag :: "pctor set \<Rightarrow> ptra \<Rightarrow> bool" where
  "pfrag K (PPred r ts) = (CPred \<in> K)"
| "pfrag K (PExtendEq \<alpha> x t) = (CExtendEq \<in> K \<and> pfrag K \<alpha>)"
| "pfrag K (PFilterEq \<alpha> n t1 t2) = (CFilterEq \<in> K \<and> pfrag K \<alpha>)"
| "pfrag K (PEquality t1 t2) = (CEquality \<in> K)"
| "pfrag K (PUnion \<alpha> \<beta>) = (CUnion \<in> K \<and> pfrag K \<alpha> \<and> pfrag K \<beta>)"
| "pfrag K (PJoin \<alpha> \<beta>) = (CJoin \<in> K \<and> pfrag K \<alpha> \<and> pfrag K \<beta>)"
| "pfrag K (PAntiJoin \<alpha> \<beta>) = (CAntiJoin \<in> K \<and> pfrag K \<alpha> \<and> pfrag K \<beta>)"
| "pfrag K (PExists \<alpha>) = (CExists \<in> K \<and> pfrag K \<alpha>)"
| "pfrag K (PNext I \<beta>) = (CNext \<in> K \<and> pfrag K \<beta>)"
| "pfrag K (PPrev I \<beta>) = (CPrev \<in> K \<and> pfrag K \<beta>)"
| "pfrag K (PSince \<alpha> I \<beta>) = (CSince \<in> K \<and> pfrag K \<alpha> \<and> pfrag K \<beta>)"
| "pfrag K (PUntil \<alpha> I \<beta>) = (CUntil \<in> K \<and> pfrag K \<alpha> \<and> pfrag K \<beta>)"
| "pfrag K (PNegSince \<alpha> I \<beta>) = (CNegSince \<in> K \<and> pfrag K \<alpha> \<and> pfrag K \<beta>)"
| "pfrag K (PNegUntil \<alpha> I \<beta>) = (CNegUntil \<in> K \<and> pfrag K \<alpha> \<and> pfrag K \<beta>)"
| "pfrag K (POnce I \<beta>) = (COnce \<in> K \<and> pfrag K \<beta>)"
| "pfrag K (PEventually I \<beta>) = (CEventually \<in> K \<and> pfrag K \<beta>)"

lemma pfrag_ctor: "pfrag K \<phi> \<Longrightarrow> pctor_of \<phi> \<in> K"
  by (cases \<phi>) auto

text \<open>The constructors whose cases are discharged: the predicate (wave W1).  Each later wave adds
  its own.\<close>

definition pdone :: "pctor set" where "pdone = {CPred}"

end
