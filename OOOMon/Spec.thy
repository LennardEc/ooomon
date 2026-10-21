(*  The reference semantics on observed traces: the completed sets compl_set and the verdicts
    ooomon.  AntiJoin licenses its negative conjunct by membership of i in the right child's
    completed set, so a verdict at i needs only i itself to be complete, not every time-point
    below it.
*)

theory Spec
  imports Base
begin

section \<open>The interval test on the timestamp bounds\<close>

text \<open>Whether the distance from the timestamp of \<open>j\<close> to that of a later \<open>i\<close> satisfies \<open>P\<close>.
  Timestamps need not be recorded yet, so the test quantifies over every pair admissible by the
  bounds; on the diagonal the distance is \<open>0\<close> outright, although the box quantifies the two
  timestamps independently.  Past operators measure from the witness up to the time-point, future
  ones the reverse.  The interval test is \<open>P = (\<lambda>d. mem d I)\<close>; \<open>P = (\<lambda>d. \<not> mem d I)\<close> tests
  for a determined failure.\<close>

definition all_gaps :: "'a rtrace \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "all_gaps \<pi> i j P \<longleftrightarrow> (i = j \<and> P 0) \<or>
    (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
      lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> P (t - t'))"

text \<open>The simplifier must not rewrite inside the test: the interval test is
  \<open>\<lambda>d. mem d I\<close> with \<open>mem\<close> an abbreviation, and normalising its body would make the test
  in a hypothesis and the same test in a definition clause look different to the classical
  reasoner.\<close>

lemma all_gaps_weak_cong [cong]:
  "\<pi> = \<pi>' \<Longrightarrow> i = i' \<Longrightarrow> j = j' \<Longrightarrow> all_gaps \<pi> i j P = all_gaps \<pi>' i' j' P"
  by simp

text \<open>A test and its negation are exclusive, because the admissible box is never empty.\<close>

lemma all_gaps_neg_False:
  assumes p: "all_gaps \<pi> i j P" and n: "all_gaps \<pi> i j (\<lambda>d. \<not> P d)" shows False
proof -
  have box: "Q (lower \<pi> i - lower \<pi> j)" if "all_gaps \<pi> i j Q" and "\<not> (i = j \<and> Q 0)" for Q
    using that lower_le_upper unfolding all_gaps_def by blast
  have diag: "Q 0" if "all_gaps \<pi> i i Q" for Q
    using that lower_le_upper[of \<pi> i] unfolding all_gaps_def by fastforce
  show False
  proof (cases "i = j")
    case True thus False using diag[of P] diag[of "\<lambda>d. \<not> P d"] p n by simp
  next
    case False thus False using box[OF p] box[OF n] by simp
  qed
qed

text \<open>Where both timestamps are recorded, the bounds pinch to them and the test is a plain
  statement about the recorded distance.\<close>

lemma all_gaps_dated:
  assumes s: "r\<tau> \<pi> i = Some s" and u: "r\<tau> \<pi> j = Some u"
  shows "all_gaps \<pi> i j P \<longleftrightarrow> P (s - u)"
proof (cases "i = j")
  case True
  hence "s = u" using s u by simp
  thus ?thesis using True bounds_collapse[where P = "\<lambda>x y. P (x - y)", OF s u]
    unfolding all_gaps_def by auto
next
  case False
  thus ?thesis using bounds_collapse[where P = "\<lambda>x y. P (x - y)", OF s u]
    unfolding all_gaps_def by simp
qed
section \<open>Which time-points a formula has decided\<close>

primrec compl_set :: "(Formula.name \<times> 'a list) rtrace \<Rightarrow> tra \<Rightarrow> nat set" where
  "compl_set \<pi> (Pred _ _) = dset \<pi>"
| "compl_set \<pi> (Equality _ _) = dset \<pi>"
| "compl_set \<pi> (ExtendEq \<alpha> _ _) = compl_set \<pi> \<alpha>"
| "compl_set \<pi> (FilterEq \<alpha> _ _ _) = compl_set \<pi> \<alpha>"
| "compl_set \<pi> (Union \<alpha> \<beta>) = compl_set \<pi> \<alpha> \<inter> compl_set \<pi> \<beta>"
| "compl_set \<pi> (Join \<alpha> \<beta>) = compl_set \<pi> \<alpha> \<inter> compl_set \<pi> \<beta>"
| "compl_set \<pi> (AntiJoin \<alpha> \<beta>) = compl_set \<pi> \<alpha> \<inter> compl_set \<pi> \<beta>"
| "compl_set \<pi> (Exists \<alpha>) = compl_set \<pi> \<alpha>"
| "compl_set \<pi> (Prev _ \<beta>) =
     {i \<in> compl_set \<pi> \<beta>. i = 0 \<or> (i - 1) \<in> compl_set \<pi> \<beta>}"
| "compl_set \<pi> (Next _ \<beta>) =
     {i \<in> compl_set \<pi> \<beta>. Suc i \<in> compl_set \<pi> \<beta>}"
| "compl_set \<pi> (Since \<alpha> I \<beta>) =
     {i. i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta> \<and>
         (\<forall>j\<le>i. \<not> all_gaps \<pi> i j (\<lambda>d. \<not> mem d I) \<longrightarrow>
            j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha>))}"
| "compl_set \<pi> (Until \<alpha> I \<beta>) =
     {i. i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta> \<and>
         (\<forall>j\<ge>i. \<not> all_gaps \<pi> j i (\<lambda>d. \<not> mem d I) \<longrightarrow>
            j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> \<alpha>))}"
| "compl_set \<pi> (NegSince \<alpha> I \<beta>) =
     {i. i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta> \<and>
         (\<forall>j\<le>i. \<not> all_gaps \<pi> i j (\<lambda>d. \<not> mem d I) \<longrightarrow>
            j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha>))}"
| "compl_set \<pi> (NegUntil \<alpha> I \<beta>) =
     {i. i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta> \<and>
         (\<forall>j\<ge>i. \<not> all_gaps \<pi> j i (\<lambda>d. \<not> mem d I) \<longrightarrow>
            j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> \<alpha>))}"

text \<open>The \<^const>\<open>Since\<close> clause has two conjuncts.  The window obligation: every candidate
  \<open>j \<le> i\<close> not determined to fail the interval must be decided by \<open>\<beta>\<close>, and \<open>{j <.. i}\<close>
  by \<open>\<alpha>\<close>.  Exempting determined failures lets one recorded timestamp retire an unbounded
  stretch of candidates.  The anchor \<open>i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta>\<close> matters when
  every candidate is determined to fail: without it \<open>i\<close> would be decided outside
  \<^const>\<open>dset\<close>, refuting \<open>compl_set_subset_dset\<close>.  \<^const>\<open>Until\<close> takes candidates
  \<open>j \<ge> i\<close> and the window \<open>{i ..< j}\<close>; an unbounded right endpoint makes its completed set
  empty, so the definition needs no case split on \<open>right I\<close>.  \<^const>\<open>NegSince\<close> and
  \<^const>\<open>NegUntil\<close> have the same clauses, since decidedness of the children does not depend on
  the polarity of the window conjunct.\<close>


text \<open>The \<^const>\<open>Prev\<close> and \<^const>\<open>Next\<close> clauses are stated on the child's completed set
  rather than on \<^const>\<open>dset\<close>, because an operator receives the trace's timestamps but not its
  completion claims.  Requiring the child at \<open>i\<close> as well as at the neighbour is stronger than
  needed (only the timestamp at \<open>i\<close> is), but it is computable and keeps the completed set
  inside \<^const>\<open>dset\<close>.\<close>

text \<open>Only the trace's own completed set can make a spatial formula decided, so every
  completed set is contained in it.  This is the fact that lets an operator justify a
  completion claim from its children's claims.\<close>

lemma compl_set_subset_dset: "compl_set \<pi> \<phi> \<subseteq> dset \<pi>"
  by (induct \<phi>) auto

text \<open>Three hypotheses, because the window clauses read the bounds as well as \<^const>\<open>dset\<close>: a
  timestamp can make an undated candidate a determined failure and so complete a time-point with
  \<^const>\<open>dset\<close> unchanged.\<close>

lemma compl_set_bounds_cong:
  assumes d: "dset \<pi>' = dset \<pi>"
      and lo: "\<And>k. lower \<pi>' k = lower \<pi> k"
      and up: "\<And>k. upper \<pi>' k = upper \<pi> k"
  shows "compl_set \<pi>' \<phi> = compl_set \<pi> \<phi>"
proof -
  have g_eq: "all_gaps \<pi>' i j P = all_gaps \<pi> i j P" for i j P
    unfolding all_gaps_def lo up by simp
  show ?thesis by (induct \<phi>) (simp_all add: d g_eq)
qed

section \<open>The semantics\<close>

text \<open>A time-point is HEARD OF once the trace has content at or above it: some fact, or some
  timestamp.  Unlike the length of the underlying list, this is determined by the observations
  alone, so it is preserved and computed by the token stream.  It is downward closed by
  construction, and a dated time-point is heard of in particular.\<close>

definition known :: "'a rtrace \<Rightarrow> nat \<Rightarrow> bool" where
  "known \<pi> i \<longleftrightarrow> (\<exists>j \<ge> i. r\<Gamma> \<pi> j \<noteq> {} \<or> r\<tau> \<pi> j \<noteq> None)"

lemma known_antimono: "known \<pi> j \<Longrightarrow> i \<le> j \<Longrightarrow> known \<pi> i"
  unfolding known_def by (meson order_trans)

lemma dated_known: "r\<tau> \<pi> i \<noteq> None \<Longrightarrow> known \<pi> i"
  unfolding known_def by blast

lemma known_rempty [simp]: "\<not> known rempty i"
  unfolding known_def by simp

text \<open>Valuations are lists indexed by de Bruijn variables, exactly as in \<^const>\<open>Formula.sat\<close>,
  so the specification and the reference semantics evaluate terms in the same way and meet on a
  single valuation.\<close>

primrec ooomon :: "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data list \<Rightarrow> nat \<Rightarrow> tra \<Rightarrow> bool" where
  "ooomon \<pi> v i (Pred r ts) = ((r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> i)"
| "ooomon \<pi> v i (Equality t1 t2) = (known \<pi> i \<and> Formula.eval_trm v t1 = Formula.eval_trm v t2)"
| "ooomon \<pi> v i (ExtendEq \<alpha> x t) = (ooomon \<pi> v i \<alpha> \<and> v ! x = Formula.eval_trm v t)"
| "ooomon \<pi> v i (FilterEq \<alpha> neg t1 t2) =
     (ooomon \<pi> v i \<alpha> \<and> (if neg then Not else id) (Formula.eval_trm v t1 = Formula.eval_trm v t2))"
| "ooomon \<pi> v i (Union \<alpha> \<beta>) = (ooomon \<pi> v i \<alpha> \<or> ooomon \<pi> v i \<beta>)"
| "ooomon \<pi> v i (Join \<alpha> \<beta>) = (ooomon \<pi> v i \<alpha> \<and> ooomon \<pi> v i \<beta>)"
| "ooomon \<pi> v i (AntiJoin \<alpha> \<beta>) =
     (ooomon \<pi> v i \<alpha> \<and> \<not> ooomon \<pi> v i \<beta> \<and> i \<in> compl_set \<pi> \<beta>)"
| "ooomon \<pi> v i (Exists \<alpha>) = (\<exists>z. ooomon \<pi> (z # v) i \<alpha>)"
| "ooomon \<pi> v i (Prev I \<beta>) = (case i of 0 \<Rightarrow> False | Suc j \<Rightarrow>
     all_gaps \<pi> i j (\<lambda>d. mem d I) \<and> ooomon \<pi> v j \<beta>)"
| "ooomon \<pi> v i (Next I \<beta>) =
     (all_gaps \<pi> (Suc i) i (\<lambda>d. mem d I) \<and> ooomon \<pi> v (Suc i) \<beta>)"
| "ooomon \<pi> v i (Since \<alpha> I \<beta>) = (\<exists>j\<le>i. all_gaps \<pi> i j (\<lambda>d. mem d I)
     \<and> ooomon \<pi> v j \<beta> \<and> (\<forall>k \<in> {j <.. i}. ooomon \<pi> v k \<alpha>))"
| "ooomon \<pi> v i (Until \<alpha> I \<beta>) = (\<exists>j\<ge>i. all_gaps \<pi> j i (\<lambda>d. mem d I)
     \<and> ooomon \<pi> v j \<beta> \<and> (\<forall>k \<in> {i ..< j}. ooomon \<pi> v k \<alpha>))"
| "ooomon \<pi> v i (NegSince \<alpha> I \<beta>) = (\<exists>j\<le>i. all_gaps \<pi> i j (\<lambda>d. mem d I)
     \<and> ooomon \<pi> v j \<beta>
     \<and> (\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha> \<and> \<not> ooomon \<pi> v k \<alpha>))"
| "ooomon \<pi> v i (NegUntil \<alpha> I \<beta>) = (\<exists>j\<ge>i. all_gaps \<pi> j i (\<lambda>d. mem d I)
     \<and> ooomon \<pi> v j \<beta>
     \<and> (\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> \<alpha> \<and> \<not> ooomon \<pi> v k \<alpha>))"

text \<open>The negated window conjunct is gated pointwise by \<open>k \<in> compl_set \<pi> \<alpha>\<close>, the
  \<^const>\<open>AntiJoin\<close> pattern at each window point, so a verdict needs only its own window to be
  decided by \<open>\<alpha>\<close>, not the whole prefix below \<open>i\<close>.  Hence a completion claim of \<open>\<alpha>\<close> can
  make new verdicts true, and the negated operators must emit verdicts on an \<open>\<alpha>\<close>-channel
  \<^const>\<open>Stl\<close>.\<close>

definition oooverdicts :: "(Formula.name \<times> event_data list) rtrace \<Rightarrow> tra \<Rightarrow> (event_data list \<times> nat) set" where
  "oooverdicts \<pi> \<alpha> = {(map (nth v) (fv_tra \<alpha>), i) | v i. ooomon \<pi> v i \<alpha>}"

lemma oooverdicts_length: "(w, j) \<in> oooverdicts \<pi> \<beta> \<Longrightarrow> length w = length (fv_tra \<beta>)"
  unfolding oooverdicts_def by auto

(*  step_ok (below) states the three obligations of one step:

      verdicts    the Val outputs are exactly the new verdicts of the formula
      completion  the Stl outputs are exactly the newly decided time-points of the formula
      legality    the output batch is a legal token stream

    Announcing exactly the delta of the completed set is what makes completion claims
    composable.
*)

section \<open>Operator types\<close>

type_synonym 'a poperator = "('a pinput, 'a output) op"
type_synonym ('k, 'a) operator = "(('k, 'a) input, 'a output) op"
type_synonym 'a unary_op = "((1, 'a) input, 'a output) op"
type_synonym 'a binary_op = "((2, 'a) input, 'a output) op"

section \<open>What a legal trace extension does\<close>

text \<open>Specified on the accessors rather than as a lifted function, keeping the completed set, the
  facts and the timestamps independent.  A completion claim changes neither facts nor timestamps,
  and \<^const>\<open>valid\<close> admits the other tokens only at time-points not yet complete, so a
  completed time-point is frozen.\<close>

definition extends ::
  "'a pinput \<Rightarrow> (Formula.name \<times> 'a list) rtrace \<Rightarrow> (Formula.name \<times> 'a list) rtrace \<Rightarrow> bool" where
  "extends ev \<pi> \<pi>' \<longleftrightarrow> valid ev \<pi> \<and> rlength \<pi> \<le> rlength \<pi>' \<and> (case ev of
      pVal p i v \<Rightarrow> dset \<pi>' = dset \<pi> \<and> (\<forall>j. r\<tau> \<pi>' j = r\<tau> \<pi> j) \<and>
                      (\<forall>j. r\<Gamma> \<pi>' j = (if j = i then insert (p, v) (r\<Gamma> \<pi> j) else r\<Gamma> \<pi> j))
    | pTS i t \<Rightarrow> dset \<pi>' = dset \<pi> \<and> (\<forall>j. r\<Gamma> \<pi>' j = r\<Gamma> \<pi> j) \<and>
                   (\<forall>j. r\<tau> \<pi>' j = (if j = i then Some t else r\<tau> \<pi> j))
    | pStl i \<Rightarrow> dset \<pi>' = insert i (dset \<pi>) \<and>
                      (\<forall>j. r\<Gamma> \<pi>' j = r\<Gamma> \<pi> j) \<and> (\<forall>j. r\<tau> \<pi>' j = r\<tau> \<pi> j))"

lemma extends_dset_mono: "extends ev \<pi> \<pi>' \<Longrightarrow> dset \<pi> \<subseteq> dset \<pi>'"
  unfolding extends_def by (cases ev) auto

lemma extends_\<Gamma>_mono: "extends ev \<pi> \<pi>' \<Longrightarrow> r\<Gamma> \<pi> j \<subseteq> r\<Gamma> \<pi>' j"
  unfolding extends_def by (cases ev) (auto split: if_splits)

text \<open>How one token moves the heard-of predicate: a fact or a timestamp at \<open>i\<close> makes
  everything up to \<open>i\<close> heard of, and a completion moves nothing, since its validity already
  demands the completed stretch dated.\<close>

lemma known_pVal:
  assumes "extends (pVal p i v) \<pi> \<pi>'"
  shows "known \<pi>' j \<longleftrightarrow> known \<pi> j \<or> j \<le> i"
proof -
  from assms have T: "\<And>k. r\<tau> \<pi>' k = r\<tau> \<pi> k"
    and G: "\<And>k. r\<Gamma> \<pi>' k = (if k = i then insert (p, v) (r\<Gamma> \<pi> k) else r\<Gamma> \<pi> k)"
    unfolding extends_def by auto
  show ?thesis
  proof
    assume "known \<pi>' j"
    then obtain k where k: "k \<ge> j" "r\<Gamma> \<pi>' k \<noteq> {} \<or> r\<tau> \<pi>' k \<noteq> None"
      unfolding known_def by blast
    thus "known \<pi> j \<or> j \<le> i"
      unfolding known_def using T G by (cases "k = i") auto
  next
    assume "known \<pi> j \<or> j \<le> i"
    thus "known \<pi>' j"
    proof
      assume "known \<pi> j"
      then obtain k where "k \<ge> j" "r\<Gamma> \<pi> k \<noteq> {} \<or> r\<tau> \<pi> k \<noteq> None"
        unfolding known_def by blast
      thus ?thesis unfolding known_def using T G by (intro exI[of _ k]) auto
    next
      assume "j \<le> i"
      thus ?thesis unfolding known_def using G by (intro exI[of _ i]) auto
    qed
  qed
qed

lemma known_pTS:
  assumes "extends (pTS i t) \<pi> \<pi>'"
  shows "known \<pi>' j \<longleftrightarrow> known \<pi> j \<or> j \<le> i"
proof -
  from assms have G: "\<And>k. r\<Gamma> \<pi>' k = r\<Gamma> \<pi> k"
    and T: "\<And>k. r\<tau> \<pi>' k = (if k = i then Some t else r\<tau> \<pi> k)"
    unfolding extends_def by auto
  show ?thesis
  proof
    assume "known \<pi>' j"
    then obtain k where k: "k \<ge> j" "r\<Gamma> \<pi>' k \<noteq> {} \<or> r\<tau> \<pi>' k \<noteq> None"
      unfolding known_def by blast
    thus "known \<pi> j \<or> j \<le> i"
      unfolding known_def using T G by (cases "k = i") auto
  next
    assume "known \<pi> j \<or> j \<le> i"
    thus "known \<pi>' j"
    proof
      assume "known \<pi> j"
      then obtain k where "k \<ge> j" "r\<Gamma> \<pi> k \<noteq> {} \<or> r\<tau> \<pi> k \<noteq> None"
        unfolding known_def by blast
      thus ?thesis unfolding known_def using T G by (intro exI[of _ k]) auto
    next
      assume "j \<le> i"
      thus ?thesis unfolding known_def using T by (intro exI[of _ i]) auto
    qed
  qed
qed

lemma known_pStl:
  assumes "extends (pStl c) \<pi> \<pi>'"
  shows "known \<pi>' j \<longleftrightarrow> known \<pi> j"
  using assms unfolding known_def extends_def by auto

lemma known_extends: "extends ev \<pi> \<pi>' \<Longrightarrow> known \<pi> j \<Longrightarrow> known \<pi>' j"
  by (cases ev) (auto simp: known_pVal known_pTS known_pStl)


section \<open>The obligations of one step\<close>

definition step_ok ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow>
   event_data output list \<Rightarrow> tra \<Rightarrow> bool" where
  "step_ok \<pi> \<pi>' out \<phi> \<longleftrightarrow>
     {(v, i). oVal i v \<in> set out} = oooverdicts \<pi>' \<phi> - oooverdicts \<pi> \<phi> \<and>
     announced out = compl_set \<pi>' \<phi> - compl_set \<pi> \<phi> \<and>
     valid_outputs (compl_set \<pi> \<phi>) (length (fv_tra \<phi>)) out"

section \<open>Announcing a set of newly decided time-points\<close>

text \<open>An operator must announce EXACTLY the set its formula just decided, one token per
  time-point.  Announcing more would claim time-points nobody has decided, and a downstream
  AntiJoin would then license a negative verdict on false authority.\<close>

definition settle :: "nat set \<Rightarrow> 'a output list" where
  "settle J = map oStl (sorted_list_of_set J)"

lemma announced_map_oStl: "announced (map oStl xs) = set xs"
  by (induct xs) auto

lemma announced_settle: "finite J \<Longrightarrow> announced (settle J) = J"
  unfolding settle_def announced_map_oStl by simp

lemma no_oVal_settle [simp]: "oVal i v \<notin> set (settle J)"
  unfolding settle_def by auto

lemma settle_empty [simp]: "settle {} = []"
  unfolding settle_def by simp

text \<open>The time-points a binary operator newly decides when channel \<open>k\<close> settles \<open>c\<close>: \<open>c\<close>
  itself if the OTHER channel has already decided it.  Nothing else can become jointly decided,
  since nothing else changed.\<close>

definition other :: "2 \<Rightarrow> 2" where
  "other k = (if k = 1 then 2 else 1)"

definition newly_joint_dn :: "2 \<Rightarrow> tp \<Rightarrow> (2 \<Rightarrow> tpset) \<Rightarrow> nat set" where
  "newly_joint_dn k c dn = {i \<in> {c}. covered (dn (other k)) i}"

lemma newly_joint_dn_finite: "finite (newly_joint_dn k c dn)"
  unfolding newly_joint_dn_def by simp

section \<open>Monotonicity of the specification along a legal extension\<close>

text \<open>A legal extension freezes everything at a time-point that is already complete.  This is
  the formal content of "a completion is irrevocable", and it is what the specification's
  monotonicity rests on.\<close>

lemma extends_\<Gamma>_frozen:
  assumes "extends ev \<pi> \<pi>'" and "i \<in> dset \<pi>"
  shows "r\<Gamma> \<pi>' i = r\<Gamma> \<pi> i"
  using assms unfolding extends_def by (cases ev) auto

lemma extends_\<tau>_frozen:
  assumes "extends ev \<pi> \<pi>'" and "i \<in> dset \<pi>"
  shows "r\<tau> \<pi>' i = r\<tau> \<pi> i"
  using assms unfolding extends_def by (cases ev) auto

text \<open>Timestamps are never revised: \<^const>\<open>valid\<close> admits a TS token only where none is
  recorded yet.  Unlike \<open>extends_\<tau>_frozen\<close> this holds at time-points that are not complete,
  such as the neighbour that \<^const>\<open>Prev\<close> and \<^const>\<open>Next\<close> read.\<close>

lemma extends_r\<tau>_mono:
  assumes "extends ev \<pi> \<pi>'" and "r\<tau> \<pi> i = Some t"
  shows "r\<tau> \<pi>' i = Some t"
  using assms unfolding extends_def by (cases ev) (auto split: if_splits)

text \<open>A token never shrinks the recorded extent.  The bounds need this to narrow:
  \<^const>\<open>upper\<close> minimises over the known timestamps at indices below \<^const>\<open>rlength\<close>.\<close>

lemma extends_rlength_mono: "extends ev \<pi> \<pi>' \<Longrightarrow> rlength \<pi> \<le> rlength \<pi>'"
  unfolding extends_def by simp

text \<open>Hence the bounds only ever tighten: the lower one rises, the upper one falls.  Both index
  sets grow with the extent, and known timestamps only accumulate.\<close>

lemma extends_lower_mono:
  assumes ext: "extends ev \<pi> \<pi>'"
  shows "lower \<pi> i \<le> lower \<pi>' i"
proof -
  have fin: "finite (insert 0 (Option.these (r\<tau> \<pi>' ` {x. x \<le> i})))"
    by (simp add: Option.these_def)
  have sub: "Option.these (r\<tau> \<pi> ` {x. x \<le> i}) \<subseteq> Option.these (r\<tau> \<pi>' ` {x. x \<le> i})"
  proof
    fix t assume "t \<in> Option.these (r\<tau> \<pi> ` {x. x \<le> i})"
    then obtain k where k: "k \<le> i" and kt: "r\<tau> \<pi> k = Some t"
      by (auto simp: Option.these_def)
    have "r\<tau> \<pi>' k = Some t" by (rule extends_r\<tau>_mono[OF ext kt])
    thus "t \<in> Option.these (r\<tau> \<pi>' ` {x. x \<le> i})" using k by (force simp: Option.these_def)
  qed
  show ?thesis unfolding lower_def using fin sub by (intro Max_mono) auto
qed

lemma extends_upper_mono:
  assumes ext: "extends ev \<pi> \<pi>'"
  shows "upper \<pi>' i \<le> upper \<pi> i"
proof -
  have len: "rlength \<pi> \<le> rlength \<pi>'" by (rule extends_rlength_mono[OF ext])
  have "{x. i \<le> x \<and> x < rlength \<pi>'} = {i ..< rlength \<pi>'}" by auto
  hence fin: "finite (insert \<infinity> (enat ` (Option.these
                 (r\<tau> \<pi>' ` {x. x \<ge> i \<and> x < rlength \<pi>'}))))"
    by (simp add: Option.these_def)
  have sub: "insert \<infinity> (enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> i \<and> x < rlength \<pi>})))
           \<subseteq> insert \<infinity> (enat ` (Option.these
                 (r\<tau> \<pi>' ` {x. x \<ge> i \<and> x < rlength \<pi>'})))"
  proof (rule insert_mono, rule image_mono)
    show "Option.these (r\<tau> \<pi> ` {x. x \<ge> i \<and> x < rlength \<pi>})
        \<subseteq> Option.these (r\<tau> \<pi>' ` {x. x \<ge> i \<and> x < rlength \<pi>'})"
    proof
      fix t assume "t \<in> Option.these (r\<tau> \<pi> ` {x. x \<ge> i \<and> x < rlength \<pi>})"
      then obtain k where k: "i \<le> k" "k < rlength \<pi>" and kt: "r\<tau> \<pi> k = Some t"
        by (auto simp: Option.these_def)
      have "r\<tau> \<pi>' k = Some t" by (rule extends_r\<tau>_mono[OF ext kt])
      thus "t \<in> Option.these (r\<tau> \<pi>' ` {x. x \<ge> i \<and> x < rlength \<pi>'})"
        using k len by (force simp: Option.these_def)
    qed
  qed
  show ?thesis unfolding upper_def by (rule Min_antimono[OF sub _ fin]) simp
qed

text \<open>A legal extension only NARROWS the admissible box, so a test that held for every admissible
  pair still holds for the fewer that survive.  For the interval test this is what makes the
  temporal clauses of \<^const>\<open>ooomon\<close> monotone; for the failure test it says that a determined
  failure stays one, so the guard \<open>\<not> all_gaps \<pi> i j (\<lambda>d. \<not> mem d I)\<close> only ever gets HARDER,
  which is the direction monotonicity of the completed set needs.\<close>

lemma all_gaps_mono:
  assumes ext: "extends ev \<pi> \<pi>'" and g: "all_gaps \<pi> i j P"
  shows "all_gaps \<pi>' i j P"
proof -
  { assume old: "\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
        lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> P (t - t')"
    have "\<forall>t t'. lower \<pi>' i \<le> t \<longrightarrow> enat t \<le> upper \<pi>' i \<longrightarrow>
        lower \<pi>' j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi>' j \<longrightarrow> P (t - t')"
    proof (intro allI impI)
      fix t t'
      assume a: "lower \<pi>' i \<le> t" and b: "enat t \<le> upper \<pi>' i"
        and c: "lower \<pi>' j \<le> t'" and d: "enat t' \<le> upper \<pi>' j"
      have "lower \<pi> i \<le> t" using a extends_lower_mono[OF ext] by (meson order_trans)
      moreover have "enat t \<le> upper \<pi> i" using b extends_upper_mono[OF ext] by (meson order_trans)
      moreover have "lower \<pi> j \<le> t'" using c extends_lower_mono[OF ext] by (meson order_trans)
      moreover have "enat t' \<le> upper \<pi> j" using d extends_upper_mono[OF ext] by (meson order_trans)
      ultimately show "P (t - t')" using old by blast
    qed }
  thus ?thesis using g unfolding all_gaps_def by blast
qed

text \<open>The converse fails in general, but not where both timestamps are already recorded: there
  the bounds are pinched at BOTH traces (\<open>all_gaps_dated\<close>), so the two tests are the same single
  instance and the implication runs backwards too.\<close>

lemma all_gaps_frozen:
  assumes ext: "extends ev \<pi> \<pi>'" and s: "r\<tau> \<pi> i = Some s" and u: "r\<tau> \<pi> j = Some u"
  shows "all_gaps \<pi>' i j P \<longleftrightarrow> all_gaps \<pi> i j P"
proof -
  have "r\<tau> \<pi>' i = Some s" and "r\<tau> \<pi>' j = Some u" using extends_r\<tau>_mono[OF ext] s u by auto
  thus ?thesis using all_gaps_dated[OF s u] all_gaps_dated by simp
qed

text \<open>The two facts the converse half of \<open>ooomon_mono_rev\<close> needs at a window witness: an
  interval test that holds at \<open>\<pi>'\<close> was no determined failure at \<open>\<pi>\<close>, so the window obligation
  fires there; and once both time-points are completed, the test itself transfers back.\<close>

lemma all_gaps_live_back:
  "extends ev \<pi> \<pi>' \<Longrightarrow> all_gaps \<pi>' i j (\<lambda>d. mem d I) \<Longrightarrow> \<not> all_gaps \<pi> i j (\<lambda>d. \<not> mem d I)"
  using all_gaps_neg_False all_gaps_mono by blast

lemma all_gaps_frozen_dset:
  "extends ev \<pi> \<pi>' \<Longrightarrow> i \<in> dset \<pi> \<Longrightarrow> j \<in> dset \<pi> \<Longrightarrow> all_gaps \<pi>' i j P \<longleftrightarrow> all_gaps \<pi> i j P"
  using all_gaps_frozen dset_complete_has_ts by fastforce

text \<open>A fact moves no completed set, since it changes neither \<^const>\<open>dset\<close> nor the bounds.  A
  timestamp can: it may turn a candidate of a window constructor into a determined failure.\<close>

lemma compl_set_pVal:
  assumes ext: "extends (pVal p i v) \<pi> \<pi>'"
  shows "compl_set \<pi>' \<alpha> = compl_set \<pi> \<alpha>"
proof -
  from ext have d: "dset \<pi>' = dset \<pi>" and t: "\<forall>j. r\<tau> \<pi>' j = r\<tau> \<pi> j"
    and l: "rlength \<pi> \<le> rlength \<pi>'" unfolding extends_def by auto
  show ?thesis
  proof (rule compl_set_bounds_cong[OF d])
    show "lower \<pi>' k = lower \<pi> k" for k by (rule lower_tau_cong[OF t[rule_format]])
    show "upper \<pi>' k = upper \<pi> k" for k by (rule upper_tau_cong[OF t[rule_format] l])
  qed
qed

text \<open>At the four window constructors the obligation SHRINKS along an extension, because the
  guard it is stated on only gets harder: a candidate determined to fail at \<open>\<pi>\<close> is still
  determined to fail at \<open>\<pi>'\<close> (\<open>all_gaps_mono\<close>).  So every obligation live at \<open>\<pi>'\<close> was already
  live at \<open>\<pi>\<close> and has been discharged there.  The argument reads only the guard and the
  children's completed sets, never the direction of the window or the polarity with which the
  window conjunct enters \<^const>\<open>ooomon\<close>, so one proof covers all four.\<close>

lemma compl_set_mono:
  assumes "extends ev \<pi> \<pi>'"
  shows "compl_set \<pi> \<phi> \<subseteq> compl_set \<pi>' \<phi>"
proof (induct \<phi>)
  case (Pred p ts) thus ?case using extends_dset_mono[OF assms] by simp
next
  case (Equality t1 t2) thus ?case using extends_dset_mono[OF assms] by simp
qed (use all_gaps_mono[OF assms] in \<open>auto 4 4\<close>)

text \<open>The converse half of \<open>ooomon_mono_rev\<close> at \<^const>\<open>Since\<close>, extracted so that the
  induction below reads as one line.  Both endpoints of the witnessing pair are pinned at
  \<open>\<pi>\<close>: the witness \<open>j\<close> by the window obligation, which fires because the
  witness cannot be a determined failure, and the time-point \<open>i\<close> itself by the ANCHOR.
  With both timestamps known the bounds collapse on BOTH traces, so the interval test transfers
  backwards; the two verdict conjuncts come from the converse induction hypotheses.\<close>

lemma ooomon_Since_frozen:
  assumes ext: "extends ev \<pi> \<pi>'"
      and ic: "i \<in> compl_set \<pi> (Since \<alpha> I \<beta>)"
      and cva: "\<And>w k. k \<in> compl_set \<pi> \<alpha> \<Longrightarrow> ooomon \<pi>' w k \<alpha> \<Longrightarrow> ooomon \<pi> w k \<alpha>"
      and cvb: "\<And>w k. k \<in> compl_set \<pi> \<beta> \<Longrightarrow> ooomon \<pi>' w k \<beta> \<Longrightarrow> ooomon \<pi> w k \<beta>"
      and m: "ooomon \<pi>' v i (Since \<alpha> I \<beta>)"
  shows "ooomon \<pi> v i (Since \<alpha> I \<beta>)"
proof -
  from m obtain j where ji: "j \<le> i" and it': "all_gaps \<pi>' i j (\<lambda>d. mem d I)"
    and mb': "ooomon \<pi>' v j \<beta>" and ma': "\<forall>k \<in> {j <.. i}. ooomon \<pi>' v k \<alpha>"
    by auto
  from ic ji all_gaps_live_back[OF ext it'] have jb: "j \<in> compl_set \<pi> \<beta>"
    and ka: "\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha>" by auto
  have "i \<in> dset \<pi>" "j \<in> dset \<pi>" using ic jb compl_set_subset_dset by auto
  hence it: "all_gaps \<pi> i j (\<lambda>d. mem d I)" using it' all_gaps_frozen_dset[OF ext] by blast
  show ?thesis using ji it cvb[OF jb mb'] ka ma' cva by auto
qed

text \<open>The same argument at \<^const>\<open>Until\<close>; only the argument order of \<^const>\<open>all_gaps\<close>
  changes.\<close>

lemma ooomon_Until_frozen:
  assumes ext: "extends ev \<pi> \<pi>'"
      and ic: "i \<in> compl_set \<pi> (Until \<alpha> I \<beta>)"
      and cva: "\<And>w k. k \<in> compl_set \<pi> \<alpha> \<Longrightarrow> ooomon \<pi>' w k \<alpha> \<Longrightarrow> ooomon \<pi> w k \<alpha>"
      and cvb: "\<And>w k. k \<in> compl_set \<pi> \<beta> \<Longrightarrow> ooomon \<pi>' w k \<beta> \<Longrightarrow> ooomon \<pi> w k \<beta>"
      and m: "ooomon \<pi>' v i (Until \<alpha> I \<beta>)"
  shows "ooomon \<pi> v i (Until \<alpha> I \<beta>)"
proof -
  from m obtain j where ji: "i \<le> j" and it': "all_gaps \<pi>' j i (\<lambda>d. mem d I)"
    and mb': "ooomon \<pi>' v j \<beta>" and ma': "\<forall>k \<in> {i ..< j}. ooomon \<pi>' v k \<alpha>"
    by auto
  from ic ji all_gaps_live_back[OF ext it'] have jb: "j \<in> compl_set \<pi> \<beta>"
    and ka: "\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> \<alpha>" by auto
  have "i \<in> dset \<pi>" "j \<in> dset \<pi>" using ic jb compl_set_subset_dset by auto
  hence it: "all_gaps \<pi> j i (\<lambda>d. mem d I)" using it' all_gaps_frozen_dset[OF ext] by blast
  show ?thesis using ji it cvb[OF jb mb'] ka ma' cva by auto
qed

text \<open>For the negated pair the window conjunct is antitone, so \<open>\<not> ooomon\<close> transfers backwards
  by the contrapositive of forward monotonicity: the negated child is taken with the ungated
  \<open>mva\<close>, the positive child with the gated converse \<open>cvb\<close>.  The gate
  \<open>k \<in> compl_set \<pi> \<alpha>\<close> in the conclusion comes from the window obligation \<open>ka\<close> at
  \<open>\<pi>\<close>, so no \<open>compl_set_mono\<close> is needed.\<close>

lemma ooomon_NegSince_frozen:
  assumes ext: "extends ev \<pi> \<pi>'"
      and ic: "i \<in> compl_set \<pi> (NegSince \<alpha> I \<beta>)"
      and mva: "\<And>w k. ooomon \<pi> w k \<alpha> \<Longrightarrow> ooomon \<pi>' w k \<alpha>"
      and cvb: "\<And>w k. k \<in> compl_set \<pi> \<beta> \<Longrightarrow> ooomon \<pi>' w k \<beta> \<Longrightarrow> ooomon \<pi> w k \<beta>"
      and m: "ooomon \<pi>' v i (NegSince \<alpha> I \<beta>)"
  shows "ooomon \<pi> v i (NegSince \<alpha> I \<beta>)"
proof -
  from m obtain j where ji: "j \<le> i" and it': "all_gaps \<pi>' i j (\<lambda>d. mem d I)"
    and mb': "ooomon \<pi>' v j \<beta>"
    and ma': "\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi>' \<alpha> \<and> \<not> ooomon \<pi>' v k \<alpha>"
    by auto
  from ic ji all_gaps_live_back[OF ext it'] have jb: "j \<in> compl_set \<pi> \<beta>"
    and ka: "\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha>" by auto
  have "i \<in> dset \<pi>" "j \<in> dset \<pi>" using ic jb compl_set_subset_dset by auto
  hence it: "all_gaps \<pi> i j (\<lambda>d. mem d I)" using it' all_gaps_frozen_dset[OF ext] by blast
  show ?thesis using ji it cvb[OF jb mb'] ka ma' by (auto dest: mva)
qed

lemma ooomon_NegUntil_frozen:
  assumes ext: "extends ev \<pi> \<pi>'"
      and ic: "i \<in> compl_set \<pi> (NegUntil \<alpha> I \<beta>)"
      and mva: "\<And>w k. ooomon \<pi> w k \<alpha> \<Longrightarrow> ooomon \<pi>' w k \<alpha>"
      and cvb: "\<And>w k. k \<in> compl_set \<pi> \<beta> \<Longrightarrow> ooomon \<pi>' w k \<beta> \<Longrightarrow> ooomon \<pi> w k \<beta>"
      and m: "ooomon \<pi>' v i (NegUntil \<alpha> I \<beta>)"
  shows "ooomon \<pi> v i (NegUntil \<alpha> I \<beta>)"
proof -
  from m obtain j where ji: "i \<le> j" and it': "all_gaps \<pi>' j i (\<lambda>d. mem d I)"
    and mb': "ooomon \<pi>' v j \<beta>"
    and ma': "\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi>' \<alpha> \<and> \<not> ooomon \<pi>' v k \<alpha>"
    by auto
  from ic ji all_gaps_live_back[OF ext it'] have jb: "j \<in> compl_set \<pi> \<beta>"
    and ka: "\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> \<alpha>" by auto
  have "i \<in> dset \<pi>" "j \<in> dset \<pi>" using ic jb compl_set_subset_dset by auto
  hence it: "all_gaps \<pi> j i (\<lambda>d. mem d I)" using it' all_gaps_frozen_dset[OF ext] by blast
  show ?thesis using ji it cvb[OF jb mb'] ka ma' by (auto dest: mva)
qed

section \<open>The specification is monotone, and reversible where the formula has decided\<close>

text \<open>Monotonicity of \<^const>\<open>ooomon\<close> is NOT free, and the reason is AntiJoin: its verdict has a
  NEGATIVE conjunct, so a naive induction needs \<open>\<not> ooomon \<pi> v i \<beta> \<Longrightarrow>
  \<not> ooomon \<pi>' v i \<beta>\<close>, which is the CONVERSE of the induction hypothesis.  The converse is
  false in general (a later fact can satisfy beta) but true exactly where beta has already been
  DECIDED, because then no fact can arrive there any more.  And AntiJoin only ever licenses a
  verdict at such a time-point.  So the two directions must be proved TOGETHER, and the second is
  guarded by membership in the formula's own completed set:

    forward   always
    converse  at every time-point the formula has decided

  That pairing is the theorem; neither half is provable alone.\<close>

lemma ooomon_mono_rev:
  assumes ext: "extends ev \<pi> \<pi>'"
  shows "(ooomon \<pi> v i \<phi> \<longrightarrow> ooomon \<pi>' v i \<phi>) \<and>
         (i \<in> compl_set \<pi> \<phi> \<longrightarrow> ooomon \<pi>' v i \<phi> \<longrightarrow> ooomon \<pi> v i \<phi>)"
proof (induct \<phi> arbitrary: v i)
  case (Pred p ts)
  show ?case
  proof (intro conjI impI)
    assume "ooomon \<pi> v i (Pred p ts)"
    thus "ooomon \<pi>' v i (Pred p ts)" using extends_\<Gamma>_mono[OF ext] by auto
  next
    assume "i \<in> compl_set \<pi> (Pred p ts)" and "ooomon \<pi>' v i (Pred p ts)"
    thus "ooomon \<pi> v i (Pred p ts)" using extends_\<Gamma>_frozen[OF ext] by simp
  qed
next
  case (Equality t1 t2)
  show ?case
  proof (intro conjI impI)
    assume "ooomon \<pi> v i (Equality t1 t2)"
    thus "ooomon \<pi>' v i (Equality t1 t2)" using known_extends[OF ext] by auto
  next
    assume "i \<in> compl_set \<pi> (Equality t1 t2)" and "ooomon \<pi>' v i (Equality t1 t2)"
    thus "ooomon \<pi> v i (Equality t1 t2)"
      using dated_known[OF dset_complete_has_ts] by auto
  qed
next
  case (ExtendEq \<alpha> x t) thus ?case by auto
next
  case (FilterEq \<alpha> neg t1 t2) thus ?case by auto
next
  case (Union \<alpha> \<beta>) thus ?case by auto
next
  case (Join \<alpha> \<beta>) thus ?case by auto
next
  case (AntiJoin \<alpha> \<beta>)
  show ?case
  proof (intro conjI impI)
    assume m: "ooomon \<pi> v i (AntiJoin \<alpha> \<beta>)"
    hence ma: "ooomon \<pi> v i \<alpha>" and nb: "\<not> ooomon \<pi> v i \<beta>"
      and ic: "i \<in> compl_set \<pi> \<beta>" by simp_all
    text \<open>The licence was given, so beta had decided \<open>i\<close>; hence the converse half applies
      to beta and the negative conjunct survives.\<close>
    have "\<not> ooomon \<pi>' v i \<beta>" using AntiJoin(2) ic nb by blast
    moreover have "ooomon \<pi>' v i \<alpha>" using AntiJoin(1) ma by blast
    moreover have "i \<in> compl_set \<pi>' \<beta>" using compl_set_mono[OF ext] ic by blast
    ultimately show "ooomon \<pi>' v i (AntiJoin \<alpha> \<beta>)" by simp
  next
    assume ic: "i \<in> compl_set \<pi> (AntiJoin \<alpha> \<beta>)" and m: "ooomon \<pi>' v i (AntiJoin \<alpha> \<beta>)"
    from ic have ica: "i \<in> compl_set \<pi> \<alpha>" and icb: "i \<in> compl_set \<pi> \<beta>" by simp_all
    from m have ma: "ooomon \<pi>' v i \<alpha>" and nb: "\<not> ooomon \<pi>' v i \<beta>" by simp_all
    have "ooomon \<pi> v i \<alpha>" using AntiJoin(1) ica ma by blast
    moreover have "\<not> ooomon \<pi> v i \<beta>" using AntiJoin(2) nb by blast
    ultimately show "ooomon \<pi> v i (AntiJoin \<alpha> \<beta>)" using icb by simp
  qed
next
  case (Exists \<alpha>) thus ?case by auto
next
  case (Prev I \<beta>)
  text \<open>Forward by \<open>all_gaps_mono\<close>; converse because the completed set dates both time-points,
    so \<open>all_gaps_frozen\<close> transfers the test back.\<close>
  show ?case
  proof (intro conjI impI)
    assume m: "ooomon \<pi> v i (Prev I \<beta>)"
    then obtain j where ij: "i = Suc j" by (cases i) auto
    from m[unfolded ij] have g: "all_gaps \<pi> (Suc j) j (\<lambda>d. mem d I)"
      and mb: "ooomon \<pi> v j \<beta>" by auto
    have "ooomon \<pi>' v j \<beta>" using Prev mb by blast
    thus "ooomon \<pi>' v i (Prev I \<beta>)" unfolding ij using all_gaps_mono[OF ext g] by auto
  next
    assume ic: "i \<in> compl_set \<pi> (Prev I \<beta>)" and m: "ooomon \<pi>' v i (Prev I \<beta>)"
    then obtain j where ij: "i = Suc j" by (cases i) auto
    from ic ij have ci: "i \<in> compl_set \<pi> \<beta>" and cb: "j \<in> compl_set \<pi> \<beta>" by auto
    have di: "i \<in> dset \<pi>" and dj: "j \<in> dset \<pi>"
      using ci cb compl_set_subset_dset by blast+
    obtain s where s: "r\<tau> \<pi> (Suc j) = Some s"
      using di[unfolded ij] dset_complete_has_ts by fastforce
    obtain u where u: "r\<tau> \<pi> j = Some u" using dj dset_complete_has_ts by fastforce
    from m[unfolded ij] have g': "all_gaps \<pi>' (Suc j) j (\<lambda>d. mem d I)"
      and mb: "ooomon \<pi>' v j \<beta>" by auto
    have g: "all_gaps \<pi> (Suc j) j (\<lambda>d. mem d I)" using g' all_gaps_frozen[OF ext s u] by simp
    have "ooomon \<pi> v j \<beta>" using Prev cb mb by blast
    thus "ooomon \<pi> v i (Prev I \<beta>)" unfolding ij using g by auto
  qed
next
  case (Next I \<beta>)
  show ?case
  proof (intro conjI impI)
    assume m: "ooomon \<pi> v i (Next I \<beta>)"
    from m have g: "all_gaps \<pi> (Suc i) i (\<lambda>d. mem d I)"
      and mb: "ooomon \<pi> v (Suc i) \<beta>" by auto
    have "ooomon \<pi>' v (Suc i) \<beta>" using Next mb by blast
    thus "ooomon \<pi>' v i (Next I \<beta>)" using all_gaps_mono[OF ext g] by auto
  next
    assume ic: "i \<in> compl_set \<pi> (Next I \<beta>)" and m: "ooomon \<pi>' v i (Next I \<beta>)"
    from ic have ci: "i \<in> compl_set \<pi> \<beta>" and cb: "Suc i \<in> compl_set \<pi> \<beta>" by auto
    have di: "i \<in> dset \<pi>" and dj: "Suc i \<in> dset \<pi>"
      using ci cb compl_set_subset_dset by blast+
    obtain s where s: "r\<tau> \<pi> i = Some s" using di dset_complete_has_ts by fastforce
    obtain u where u: "r\<tau> \<pi> (Suc i) = Some u" using dj dset_complete_has_ts by fastforce
    from m have g': "all_gaps \<pi>' (Suc i) i (\<lambda>d. mem d I)"
      and mb: "ooomon \<pi>' v (Suc i) \<beta>" by auto
    have g: "all_gaps \<pi> (Suc i) i (\<lambda>d. mem d I)" using g' all_gaps_frozen[OF ext u s] by simp
    have "ooomon \<pi> v (Suc i) \<beta>" using Next cb mb by blast
    thus "ooomon \<pi> v i (Next I \<beta>)" using g by auto
  qed
next
  case (Since a I b)
  text \<open>All conjuncts are positive, so the forward half needs no completion licence.  The
    converse half is \<open>ooomon_Since_frozen\<close> with the converse induction hypotheses as
    \<open>cva\<close>/\<open>cvb\<close>; \<open>arbitrary: v i\<close> is needed because it applies them at time-points
    other than \<open>i\<close>.\<close>
  show ?case
  proof (intro conjI impI)
    assume m: "ooomon \<pi> v i (Since a I b)"
    then obtain j where ji: "j \<le> i" and bnd: "all_gaps \<pi> i j (\<lambda>d. mem d I)"
      and mb: "ooomon \<pi> v j b" and ma: "\<forall>k \<in> {j <.. i}. ooomon \<pi> v k a" by auto
    have narrow: "all_gaps \<pi>' i j (\<lambda>d. mem d I)" by (rule all_gaps_mono[OF ext bnd])
    have mb': "ooomon \<pi>' v j b" using Since mb by blast
    have ma': "\<forall>k \<in> {j <.. i}. ooomon \<pi>' v k a"
    proof
      fix k assume "k \<in> {j <.. i}"
      hence "ooomon \<pi> v k a" using ma by blast
      thus "ooomon \<pi>' v k a" using Since by blast
    qed
    show "ooomon \<pi>' v i (Since a I b)" using ji narrow mb' ma' by auto
  next
    assume ic: "i \<in> compl_set \<pi> (Since a I b)" and m: "ooomon \<pi>' v i (Since a I b)"
    have cva: "\<And>w k. k \<in> compl_set \<pi> a \<Longrightarrow> ooomon \<pi>' w k a \<Longrightarrow> ooomon \<pi> w k a"
      using Since(1) by blast
    have cvb: "\<And>w k. k \<in> compl_set \<pi> b \<Longrightarrow> ooomon \<pi>' w k b \<Longrightarrow> ooomon \<pi> w k b"
      using Since(2) by blast
    show "ooomon \<pi> v i (Since a I b)" by (rule ooomon_Since_frozen[OF ext ic cva cvb m])
  qed
next
  case (Until a I b)
  text \<open>As for \<^const>\<open>Since\<close>, with the witness above \<open>i\<close>; the converse half is
    \<open>ooomon_Until_frozen\<close>.\<close>
  show ?case
  proof (intro conjI impI)
    assume m: "ooomon \<pi> v i (Until a I b)"
    then obtain j where ij: "i \<le> j" and bnd: "all_gaps \<pi> j i (\<lambda>d. mem d I)"
      and mb: "ooomon \<pi> v j b" and ma: "\<forall>k \<in> {i ..< j}. ooomon \<pi> v k a" by auto
    have narrow: "all_gaps \<pi>' j i (\<lambda>d. mem d I)" by (rule all_gaps_mono[OF ext bnd])
    have mb': "ooomon \<pi>' v j b" using Until mb by blast
    have ma': "\<forall>k \<in> {i ..< j}. ooomon \<pi>' v k a"
    proof
      fix k assume "k \<in> {i ..< j}"
      hence "ooomon \<pi> v k a" using ma by blast
      thus "ooomon \<pi>' v k a" using Until by blast
    qed
    show "ooomon \<pi>' v i (Until a I b)" using ij narrow mb' ma' by auto
  next
    assume ic: "i \<in> compl_set \<pi> (Until a I b)" and m: "ooomon \<pi>' v i (Until a I b)"
    have cva: "\<And>w k. k \<in> compl_set \<pi> a \<Longrightarrow> ooomon \<pi>' w k a \<Longrightarrow> ooomon \<pi> w k a"
      using Until(1) by blast
    have cvb: "\<And>w k. k \<in> compl_set \<pi> b \<Longrightarrow> ooomon \<pi>' w k b \<Longrightarrow> ooomon \<pi> w k b"
      using Until(2) by blast
    show "ooomon \<pi> v i (Until a I b)" by (rule ooomon_Until_frozen[OF ext ic cva cvb m])
  qed
next
  case (NegSince a I b)
  text \<open>The negated window conjunct is antitone and is preserved as at \<^const>\<open>AntiJoin\<close>: the
    verdict carries the licence \<open>k \<in> compl_set \<pi> a\<close>, under which the converse induction
    hypothesis applies, and \<open>compl_set_mono\<close> keeps the licence.  The converse half is
    \<open>ooomon_NegSince_frozen\<close>.\<close>
  show ?case
  proof (intro conjI impI)
    assume m: "ooomon \<pi> v i (NegSince a I b)"
    then obtain j where ji: "j \<le> i" and bnd: "all_gaps \<pi> i j (\<lambda>d. mem d I)"
      and mb: "ooomon \<pi> v j b"
      and ma: "\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> a \<and> \<not> ooomon \<pi> v k a" by auto
    have narrow: "all_gaps \<pi>' i j (\<lambda>d. mem d I)" by (rule all_gaps_mono[OF ext bnd])
    have mb': "ooomon \<pi>' v j b" using NegSince mb by blast
    have ma': "\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi>' a \<and> \<not> ooomon \<pi>' v k a"
    proof
      fix k assume kw: "k \<in> {j <.. i}"
      have kc: "k \<in> compl_set \<pi> a" and kn: "\<not> ooomon \<pi> v k a" using ma kw by blast+
      have kc': "k \<in> compl_set \<pi>' a" using kc compl_set_mono[OF ext] by blast
      have "\<not> ooomon \<pi>' v k a" using NegSince(1) kc kn by blast
      thus "k \<in> compl_set \<pi>' a \<and> \<not> ooomon \<pi>' v k a" using kc' by simp
    qed
    show "ooomon \<pi>' v i (NegSince a I b)" using ji narrow mb' ma' by auto
  next
    assume ic: "i \<in> compl_set \<pi> (NegSince a I b)" and m: "ooomon \<pi>' v i (NegSince a I b)"
    have mva: "\<And>w k. ooomon \<pi> w k a \<Longrightarrow> ooomon \<pi>' w k a"
      using NegSince(1) by blast
    have cvb: "\<And>w k. k \<in> compl_set \<pi> b \<Longrightarrow> ooomon \<pi>' w k b \<Longrightarrow> ooomon \<pi> w k b"
      using NegSince(2) by blast
    show "ooomon \<pi> v i (NegSince a I b)" by (rule ooomon_NegSince_frozen[OF ext ic mva cvb m])
  qed
next
  case (NegUntil a I b)
  text \<open>As for \<^const>\<open>NegSince\<close>; the converse half is \<open>ooomon_NegUntil_frozen\<close>.\<close>
  show ?case
  proof (intro conjI impI)
    assume m: "ooomon \<pi> v i (NegUntil a I b)"
    then obtain j where ji: "i \<le> j" and bnd: "all_gaps \<pi> j i (\<lambda>d. mem d I)"
      and mb: "ooomon \<pi> v j b"
      and ma: "\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> a \<and> \<not> ooomon \<pi> v k a" by auto
    have narrow: "all_gaps \<pi>' j i (\<lambda>d. mem d I)" by (rule all_gaps_mono[OF ext bnd])
    have mb': "ooomon \<pi>' v j b" using NegUntil mb by blast
    have ma': "\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi>' a \<and> \<not> ooomon \<pi>' v k a"
    proof
      fix k assume kw: "k \<in> {i ..< j}"
      have kc: "k \<in> compl_set \<pi> a" and kn: "\<not> ooomon \<pi> v k a" using ma kw by blast+
      have kc': "k \<in> compl_set \<pi>' a" using kc compl_set_mono[OF ext] by blast
      have "\<not> ooomon \<pi>' v k a" using NegUntil(1) kc kn by blast
      thus "k \<in> compl_set \<pi>' a \<and> \<not> ooomon \<pi>' v k a" using kc' by simp
    qed
    show "ooomon \<pi>' v i (NegUntil a I b)" using ji narrow mb' ma' by auto
  next
    assume ic: "i \<in> compl_set \<pi> (NegUntil a I b)" and m: "ooomon \<pi>' v i (NegUntil a I b)"
    have mva: "\<And>w k. ooomon \<pi> w k a \<Longrightarrow> ooomon \<pi>' w k a"
      using NegUntil(1) by blast
    have cvb: "\<And>w k. k \<in> compl_set \<pi> b \<Longrightarrow> ooomon \<pi>' w k b \<Longrightarrow> ooomon \<pi> w k b"
      using NegUntil(2) by blast
    show "ooomon \<pi> v i (NegUntil a I b)" by (rule ooomon_NegUntil_frozen[OF ext ic mva cvb m])
  qed
qed

lemma ooomon_mono: "extends ev \<pi> \<pi>' \<Longrightarrow> ooomon \<pi> v i \<phi> \<Longrightarrow> ooomon \<pi>' v i \<phi>"
  using ooomon_mono_rev by blast

lemma oooverdicts_mono:
  assumes "extends ev \<pi> \<pi>'"
  shows "oooverdicts \<pi> \<phi> \<subseteq> oooverdicts \<pi>' \<phi>"
  unfolding oooverdicts_def using ooomon_mono[OF assms] by blast

section \<open>Composing the obligation over consecutive steps\<close>

text \<open>The three obligations telescope: the verdict and completion halves are deltas, which
  concatenate, and legality threads the announced set, which is why \<^const>\<open>valid_outputs\<close>
  takes \<open>D\<close> as a parameter.\<close>

lemma valid_outputs_append:
  assumes "valid_outputs D n os" and "valid_outputs (D \<union> announced os) n os'"
  shows "valid_outputs D n (os @ os')"
  using assms
proof (induct os arbitrary: D)
  case Nil thus ?case by simp
next
  case (Cons a os)
  show ?case
  proof (cases a)
    case (oVal i v)
    with Cons show ?thesis by auto
  next
    case (oStl c)
    from Cons.prems(1) oStl have dj: "c \<notin> D" and rest: "valid_outputs (insert c D) n os"
      by simp_all
    from Cons.prems(2) oStl
    have "valid_outputs (insert c D \<union> announced os) n os'" by simp
    from Cons.hyps[OF rest this] show ?thesis using dj oStl by simp
  qed
qed

text \<open>Without \<open>B \<subseteq> C\<close> the equation fails: take \<open>A = C = {}\<close>, \<open>B = {x}\<close>.\<close>

lemma diff_chain_Un:
  assumes "A \<subseteq> B" and "B \<subseteq> C"
  shows "(B - A) \<union> (C - B) = C - A"
proof (intro equalityI subsetI)
  fix x assume "x \<in> (B - A) \<union> (C - B)"
  thus "x \<in> C - A" using assms by auto
next
  fix x assume x: "x \<in> C - A"
  show "x \<in> (B - A) \<union> (C - B)" using x by (cases "x \<in> B") auto
qed

lemma step_ok_trans:
  assumes s1: "step_ok \<pi> \<pi>' out \<phi>" and s2: "step_ok \<pi>' \<pi>'' out' \<phi>"
      and mv: "oooverdicts \<pi> \<phi> \<subseteq> oooverdicts \<pi>' \<phi>"
      and mc: "compl_set \<pi> \<phi> \<subseteq> compl_set \<pi>' \<phi>"
      and mv': "oooverdicts \<pi>' \<phi> \<subseteq> oooverdicts \<pi>'' \<phi>"
      and mc': "compl_set \<pi>' \<phi> \<subseteq> compl_set \<pi>'' \<phi>"
  shows "step_ok \<pi> \<pi>'' (out @ out') \<phi>"
proof -
  from s1 have v1: "{(v, i). oVal i v \<in> set out} = oooverdicts \<pi>' \<phi> - oooverdicts \<pi> \<phi>"
    and c1: "announced out = compl_set \<pi>' \<phi> - compl_set \<pi> \<phi>"
    and l1: "valid_outputs (compl_set \<pi> \<phi>) (length (fv_tra \<phi>)) out"
    unfolding step_ok_def by auto
  from s2 have v2: "{(v, i). oVal i v \<in> set out'} = oooverdicts \<pi>'' \<phi> - oooverdicts \<pi>' \<phi>"
    and c2: "announced out' = compl_set \<pi>'' \<phi> - compl_set \<pi>' \<phi>"
    and l2: "valid_outputs (compl_set \<pi>' \<phi>) (length (fv_tra \<phi>)) out'"
    unfolding step_ok_def by auto
  have cgrow: "compl_set \<pi> \<phi> \<union> announced out = compl_set \<pi>' \<phi>" using c1 mc by blast
  show ?thesis unfolding step_ok_def
  proof (intro conjI)
    show "{(v, i). oVal i v \<in> set (out @ out')}
        = oooverdicts \<pi>'' \<phi> - oooverdicts \<pi> \<phi>"
    proof -
      have "{(v, i). oVal i v \<in> set (out @ out')}
          = {(v, i). oVal i v \<in> set out} \<union> {(v, i). oVal i v \<in> set out'}" by auto
      also have "\<dots> = (oooverdicts \<pi>' \<phi> - oooverdicts \<pi> \<phi>)
                      \<union> (oooverdicts \<pi>'' \<phi> - oooverdicts \<pi>' \<phi>)" unfolding v1 v2 ..
      also have "\<dots> = oooverdicts \<pi>'' \<phi> - oooverdicts \<pi> \<phi>"
        by (rule diff_chain_Un[OF mv mv'])
      finally show ?thesis .
    qed
    show "announced (out @ out') = compl_set \<pi>'' \<phi> - compl_set \<pi> \<phi>"
      unfolding announced_append c1 c2 by (rule diff_chain_Un[OF mc mc'])
    show "valid_outputs (compl_set \<pi> \<phi>) (length (fv_tra \<phi>)) (out @ out')"
      by (rule valid_outputs_append[OF l1]) (use l2 cgrow in simp)
  qed
qed

section \<open>A legal sequence of extensions\<close>

text \<open>The list-level analogue of \<^const>\<open>extends\<close>, so a batch statement has something to say
  about the trace it ends at.\<close>

fun extends_list ::
  "'a pinput list \<Rightarrow> (Formula.name \<times> 'a list) rtrace \<Rightarrow> (Formula.name \<times> 'a list) rtrace \<Rightarrow> bool"
  where
  "extends_list [] \<pi> \<pi>' = (\<pi> = \<pi>')"
| "extends_list (ev # evs) \<pi> \<pi>'' = (\<exists>\<pi>'. extends ev \<pi> \<pi>' \<and> extends_list evs \<pi>' \<pi>'')"

section \<open>Monotonicity along a whole sequence of extensions\<close>

text \<open>The list-level monotonicity the batch statement needs: \<open>step_ok_trans\<close> asks for
  containment across BOTH steps it joins, so composing over a list needs containment across an
  arbitrary tail.\<close>

lemma oooverdicts_mono_list:
  "extends_list evs \<pi> \<pi>' \<Longrightarrow> oooverdicts \<pi> \<phi> \<subseteq> oooverdicts \<pi>' \<phi>"
proof (induct evs arbitrary: \<pi>)
  case Nil thus ?case by simp
next
  case (Cons ev evs)
  then obtain \<pi>\<^sub>1 where e: "extends ev \<pi> \<pi>\<^sub>1" and es: "extends_list evs \<pi>\<^sub>1 \<pi>'" by auto
  from oooverdicts_mono[OF e] Cons.hyps[OF es] show ?case by blast
qed

lemma compl_set_mono_list:
  "extends_list evs \<pi> \<pi>' \<Longrightarrow> compl_set \<pi> \<phi> \<subseteq> compl_set \<pi>' \<phi>"
proof (induct evs arbitrary: \<pi>)
  case Nil thus ?case by simp
next
  case (Cons ev evs)
  then obtain \<pi>\<^sub>1 where e: "extends ev \<pi> \<pi>\<^sub>1" and es: "extends_list evs \<pi>\<^sub>1 \<pi>'" by auto
  from compl_set_mono[OF e] Cons.hyps[OF es] show ?case by blast
qed

lemma step_ok_Nil: "step_ok \<pi> \<pi> [] \<phi>"
  unfolding step_ok_def by simp

(*  Connects ooomon to Formula.sat via ooosat: ooomon is sound on every trace the observation
    embeds in, and complete at the time-points in compl_set.
*)

section \<open>Embedding a range trace in a full trace\<close>

text \<open>\<open>\<pi>\<close> is a partial observation of \<open>\<sigma>\<close>: every fact and timestamp it records is real,
  and at a time-point in \<^const>\<open>dset\<close> it records every fact.\<close>

definition rembed :: "(Formula.name \<times> event_data list) rtrace \<Rightarrow>
                      (Formula.name \<times> event_data list) trace \<Rightarrow> bool" where
  "rembed \<pi> \<sigma> \<longleftrightarrow> (\<forall>i.
     (case r\<tau> \<pi> i of None \<Rightarrow> True | Some t \<Rightarrow> t = \<tau> \<sigma> i) \<and>
     r\<Gamma> \<pi> i \<subseteq> \<Gamma> \<sigma> i \<and>
     (i \<in> dset \<pi> \<longrightarrow> \<Gamma> \<sigma> i \<subseteq> r\<Gamma> \<pi> i))"

lemma r\<Gamma>_rembed: "x \<in> r\<Gamma> \<pi> i \<Longrightarrow> rembed \<pi> \<sigma> \<Longrightarrow> x \<in> \<Gamma> \<sigma> i"
  unfolding rembed_def by blast

lemma dset_rembed: "i \<in> dset \<pi> \<Longrightarrow> x \<in> \<Gamma> \<sigma> i \<Longrightarrow> rembed \<pi> \<sigma> \<Longrightarrow> x \<in> r\<Gamma> \<pi> i"
  unfolding rembed_def by blast

lemma r\<tau>_rembed: "r\<tau> \<pi> i = Some t \<Longrightarrow> rembed \<pi> \<sigma> \<Longrightarrow> \<tau> \<sigma> i = t"
  unfolding rembed_def by (auto split: option.splits)

section \<open>The real timestamp lies inside the recorded bounds\<close>

text \<open>These hold with no side condition, so the soundness half of the temporal cases below needs
  no known timestamp; the completeness half needs the bounds to pinch (\<open>bounds_collapse\<close>).\<close>

lemma rembed_rlower_le:
  assumes emb: "rembed \<pi> \<sigma>"
  shows "lower \<pi> i \<le> \<tau> \<sigma> i"
proof -
  have fin: "finite (Option.these (r\<tau> \<pi> ` {x. x \<le> i}))" by (simp add: Option.these_def)
  have bound: "t \<le> \<tau> \<sigma> i" if "t \<in> Option.these (r\<tau> \<pi> ` {x. x \<le> i})" for t
  proof -
    from that obtain k where k: "k \<le> i" and kt: "r\<tau> \<pi> k = Some t"
      by (auto simp: Option.these_def)
    have tk: "\<tau> \<sigma> k = t" using kt emb by (rule r\<tau>_rembed)
    have "\<tau> \<sigma> k \<le> \<tau> \<sigma> i" using k by simp
    thus ?thesis using tk by simp
  qed
  show ?thesis unfolding lower_def using fin bound by (subst Max_le_iff) auto
qed

lemma rembed_le_rupper:
  assumes emb: "rembed \<pi> \<sigma>"
  shows "enat (\<tau> \<sigma> i) \<le> upper \<pi> i"
proof -
  have "{x. i \<le> x \<and> x < rlength \<pi>} = {i ..< rlength \<pi>}" by auto
  hence fin: "finite (enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> i \<and> x < rlength \<pi>})))"
    by (simp add: Option.these_def)
  have bound: "enat (\<tau> \<sigma> i) \<le> t"
    if "t \<in> enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> i \<and> x < rlength \<pi>}))" for t
  proof -
    from that obtain k u where k: "i \<le> k" and ku: "r\<tau> \<pi> k = Some u" and tu: "t = enat u"
      by (auto simp: Option.these_def)
    have uk: "\<tau> \<sigma> k = u" using ku emb by (rule r\<tau>_rembed)
    have "\<tau> \<sigma> i \<le> \<tau> \<sigma> k" using k by simp
    thus ?thesis using uk tu by simp
  qed
  show ?thesis unfolding upper_def using fin bound by (subst Min_ge_iff) auto
qed

text \<open>The concrete timestamps are an admissible pair, and on the diagonal the distance is \<open>0\<close>
  outright.\<close>

lemma all_gaps_rembed:
  assumes emb: "rembed \<pi> \<sigma>" and g: "all_gaps \<pi> i j P"
  shows "P (\<tau> \<sigma> i - \<tau> \<sigma> j)"
proof (cases "i = j \<and> P 0")
  case True thus ?thesis by simp
next
  case False
  with g show ?thesis
    using rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] unfolding all_gaps_def by blast
qed

text \<open>At two completed time-points both boxes pinch, and the test is the concrete one.\<close>

lemma all_gaps_rembed_dset:
  assumes emb: "rembed \<pi> \<sigma>" and di: "i \<in> dset \<pi>" and dj: "j \<in> dset \<pi>"
  shows "all_gaps \<pi> i j P \<longleftrightarrow> P (\<tau> \<sigma> i - \<tau> \<sigma> j)"
proof -
  obtain s u where s: "r\<tau> \<pi> i = Some s" and u: "r\<tau> \<pi> j = Some u"
    using di dj dset_complete_has_ts by fastforce
  show ?thesis using all_gaps_dated[OF s u] r\<tau>_rembed[OF s emb] r\<tau>_rembed[OF u emb] by simp
qed

section \<open>The range specification is sound, and complete where it claims completion\<close>

text \<open>One induction proves both halves because they depend on each other: at \<^const>\<open>AntiJoin\<close>
  and at the negated temporal constructors, soundness needs completeness of the negated child at
  a time-point it has completed, and completeness needs its soundness, used contrapositively.\<close>

theorem ooomon_sound_complete:
  assumes emb: "rembed \<pi> \<sigma>"
  shows "(\<forall>v i. ooomon \<pi> v i \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha>) \<and>
         (\<forall>v i. i \<in> compl_set \<pi> \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha> \<longrightarrow> ooomon \<pi> v i \<alpha>)"
proof (induct \<alpha>)
  case (Pred r ts)
  show ?case
  proof (intro conjI allI impI)
    fix v i assume ooomon: "ooomon \<pi> v i (Pred r ts)"
    have "(r, map (Formula.eval_trm v) ts) \<in> \<Gamma> \<sigma> i" using ooomon emb by (auto dest: r\<Gamma>_rembed)
    thus "ooosat \<sigma> v i (Pred r ts)" unfolding ooosat_def by simp
  next
    fix v i assume s: "i \<in> compl_set \<pi> (Pred r ts)" and sat: "ooosat \<sigma> v i (Pred r ts)"
    have g: "(r, map (Formula.eval_trm v) ts) \<in> \<Gamma> \<sigma> i"
      using sat unfolding ooosat_def by simp
    have d: "i \<in> dset \<pi>" using s by simp
    show "ooomon \<pi> v i (Pred r ts)" using dset_rembed[OF d g emb] by simp
  qed
next
  case (ExtendEq a x t)
  show ?case
  proof (intro conjI allI impI)
    fix v i assume ooomon: "ooomon \<pi> v i (ExtendEq a x t)"
    show "ooosat \<sigma> v i (ExtendEq a x t)"
      using ExtendEq ooomon by (auto simp: ooosat_def)
  next
    fix v i assume s: "i \<in> compl_set \<pi> (ExtendEq a x t)" and sat: "ooosat \<sigma> v i (ExtendEq a x t)"
    have sa: "i \<in> compl_set \<pi> a" using s by simp
    show "ooomon \<pi> v i (ExtendEq a x t)"
      using ExtendEq sat sa by (auto simp: ooosat_def)
  qed
next
  case (FilterEq a neg t1 t2)
  show ?case
  proof (intro conjI allI impI)
    fix v i assume ooomon: "ooomon \<pi> v i (FilterEq a neg t1 t2)"
    show "ooosat \<sigma> v i (FilterEq a neg t1 t2)"
      using FilterEq ooomon by (auto simp: ooosat_def split: if_splits)
  next
    fix v i assume s: "i \<in> compl_set \<pi> (FilterEq a neg t1 t2)"
      and sat: "ooosat \<sigma> v i (FilterEq a neg t1 t2)"
    have sa: "i \<in> compl_set \<pi> a" using s by simp
    show "ooomon \<pi> v i (FilterEq a neg t1 t2)"
      using FilterEq sat sa by (auto simp: ooosat_def split: if_splits)
  qed
next
  case (Equality t1 t2)
  show ?case
  proof (intro conjI allI impI)
    fix v i assume ooomon: "ooomon \<pi> v i (Equality t1 t2)"
    show "ooosat \<sigma> v i (Equality t1 t2)" using ooomon by (auto simp: ooosat_def)
  next
    fix v i assume s: "i \<in> compl_set \<pi> (Equality t1 t2)" and sat: "ooosat \<sigma> v i (Equality t1 t2)"
    text \<open>A completed time-point has a timestamp and is in particular heard of: that is the one
      thing Equality needs from the trace, and it is a property of \<^const>\<open>dset\<close> alone.\<close>
    have d: "i \<in> dset \<pi>" using s by simp
    have "known \<pi> i" using dated_known[OF dset_complete_has_ts[OF d]] .
    thus "ooomon \<pi> v i (Equality t1 t2)" using sat by (auto simp: ooosat_def)
  qed
next
  case (Union a b)
  show ?case
  proof (intro conjI allI impI)
    fix v i assume ooomon: "ooomon \<pi> v i (tra.Union a b)"
    thus "ooosat \<sigma> v i (tra.Union a b)" using Union ooomon by (auto simp: ooosat_def)
  next
    fix v i assume s: "i \<in> compl_set \<pi> (tra.Union a b)" and sat: "ooosat \<sigma> v i (tra.Union a b)"
    thus "ooomon \<pi> v i (tra.Union a b)"
      using Union[THEN conjunct2, rule_format] sat s by (auto simp: ooosat_def)
  qed
next
  case (Join a b)
  show ?case
  proof (intro conjI allI impI)
    fix v i assume ooomon: "ooomon \<pi> v i (Join a b)"
    thus "ooosat \<sigma> v i (Join a b)" using Join ooomon by (auto simp: ooosat_def)
  next
    fix v i assume s: "i \<in> compl_set \<pi> (Join a b)" and sat: "ooosat \<sigma> v i (Join a b)"
    thus "ooomon \<pi> v i (Join a b)"
      using Join[THEN conjunct2, rule_format] sat s by (auto simp: ooosat_def)
  qed
next
  case (AntiJoin a b)
  text \<open>Soundness of the negative conjunct is completeness of \<open>b\<close>, available because
    \<^const>\<open>ooomon\<close> at AntiJoin carries \<open>i \<in> compl_set \<pi> b\<close> as a conjunct.\<close>
  show ?case
  proof (intro conjI allI impI)
    fix v i assume ooomon: "ooomon \<pi> v i (AntiJoin a b)"
    have sb: "i \<in> compl_set \<pi> b" using ooomon by simp
    have "ooosat \<sigma> v i a" using AntiJoin ooomon by (auto simp: ooosat_def)
    moreover have "\<not> ooosat \<sigma> v i b" using AntiJoin ooomon sb by auto
    ultimately show "ooosat \<sigma> v i (AntiJoin a b)" by (auto simp: ooosat_def)
  next
    fix v i assume s: "i \<in> compl_set \<pi> (AntiJoin a b)" and sat: "ooosat \<sigma> v i (AntiJoin a b)"
    have sa: "i \<in> compl_set \<pi> a" and sb: "i \<in> compl_set \<pi> b" using s by auto
    have "ooomon \<pi> v i a" using AntiJoin sat sa by (auto simp: ooosat_def)
    moreover have "\<not> ooomon \<pi> v i b" using AntiJoin sat by (auto simp: ooosat_def)
    ultimately show "ooomon \<pi> v i (AntiJoin a b)" using sb by auto
  qed
next
  case (Exists a)
  show ?case
  proof (intro conjI allI impI)
    fix v i assume ooomon: "ooomon \<pi> v i (Exists a)"
    from ooomon obtain z where z: "ooomon \<pi> (z # v) i a" by auto
    with Exists z have "ooosat \<sigma> (z # v) i a" by auto
    thus "ooosat \<sigma> v i (Exists a)" by (auto simp: ooosat_def)
  next
    fix v i assume s: "i \<in> compl_set \<pi> (Exists a)" and sat: "ooosat \<sigma> v i (Exists a)"
    from sat obtain z where z: "ooosat \<sigma> (z # v) i a" by (auto simp: ooosat_def)
    moreover have "i \<in> compl_set \<pi> a" using s by simp
    ultimately have "ooomon \<pi> (z # v) i a" using Exists[THEN conjunct2, rule_format] by blast
    thus "ooomon \<pi> v i (Exists a)" by auto
  qed
next
  case (Prev I a)
  text \<open>Soundness instantiates the bounds test at the concrete timestamps, which lie within the
    bounds, so no timestamp has to be known.  Completeness: the completed set dates both
    time-points, so \<open>all_gaps_dated\<close> pinches the bounds and the two tests agree.\<close>
  show ?case
  proof (intro conjI allI impI)
    fix v i assume ooomon: "ooomon \<pi> v i (Prev I a)"
    from ooomon obtain j where ij: "i = Suc j" by (cases i) auto
    from ooomon[unfolded ij] have bnd: "all_gaps \<pi> (Suc j) j (\<lambda>d. mem d I)"
      and mona: "ooomon \<pi> v j a" by auto
    have "mem (\<tau> \<sigma> (Suc j) - \<tau> \<sigma> j) I" by (rule all_gaps_rembed[OF emb bnd])
    hence "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I" unfolding ij .
    moreover have "ooosat \<sigma> v j a" using Prev mona by blast
    ultimately show "ooosat \<sigma> v i (Prev I a)" by (simp add: ooosat_def ij)
  next
    fix v i assume s: "i \<in> compl_set \<pi> (Prev I a)" and sat: "ooosat \<sigma> v i (Prev I a)"
    from sat obtain j where ij: "i = Suc j" by (cases i) (auto simp: ooosat_def)
    have ci: "i \<in> compl_set \<pi> a" and sa: "j \<in> compl_set \<pi> a" using s ij by auto
    have di: "i \<in> dset \<pi>" and dj: "j \<in> dset \<pi>"
      using ci sa compl_set_subset_dset by blast+
    have "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I" using sat ij by (simp add: ooosat_def)
    hence bnd: "all_gaps \<pi> (Suc j) j (\<lambda>d. mem d I)"
      using all_gaps_rembed_dset[OF emb di[unfolded ij] dj] unfolding ij by simp
    have "ooosat \<sigma> v j a" using sat ij by (simp add: ooosat_def)
    hence "ooomon \<pi> v j a" using Prev sa by blast
    thus "ooomon \<pi> v i (Prev I a)" unfolding ij using bnd by auto
  qed
next
  case (Next I a)
  show ?case
  proof (intro conjI allI impI)
    fix v i assume ooomon: "ooomon \<pi> v i (Next I a)"
    from ooomon have bnd: "all_gaps \<pi> (Suc i) i (\<lambda>d. mem d I)"
      and mona: "ooomon \<pi> v (Suc i) a" by auto
    have "mem (\<tau> \<sigma> (Suc i) - \<tau> \<sigma> i) I" by (rule all_gaps_rembed[OF emb bnd])
    moreover have "ooosat \<sigma> v (Suc i) a" using Next mona by blast
    ultimately show "ooosat \<sigma> v i (Next I a)" by (simp add: ooosat_def)
  next
    fix v i assume s: "i \<in> compl_set \<pi> (Next I a)" and sat: "ooosat \<sigma> v i (Next I a)"
    have ci: "i \<in> compl_set \<pi> a" and sa: "Suc i \<in> compl_set \<pi> a" using s by auto
    have di: "i \<in> dset \<pi>" and dj: "Suc i \<in> dset \<pi>"
      using ci sa compl_set_subset_dset by blast+
    have "mem (\<tau> \<sigma> (Suc i) - \<tau> \<sigma> i) I" using sat by (simp add: ooosat_def)
    hence bnd: "all_gaps \<pi> (Suc i) i (\<lambda>d. mem d I)" using all_gaps_rembed_dset[OF emb dj di] by simp
    have "ooosat \<sigma> v (Suc i) a" using sat by (simp add: ooosat_def)
    hence "ooomon \<pi> v (Suc i) a" using Next sa by blast
    thus "ooomon \<pi> v i (Next I a)" using bnd by auto
  qed
next
  case (Since a I b)
  text \<open>Soundness instantiates the interval test at the concrete timestamps, which lie within the
    bounds.  Completeness applies the window obligation at the satisfaction's witness, which cannot
    be a determined failure.\<close>
  show ?case
  proof (intro conjI allI impI)
    fix v i assume ooomon: "ooomon \<pi> v i (Since a I b)"
    from ooomon obtain j where ji: "j \<le> i"
      and bnd: "all_gaps \<pi> i j (\<lambda>d. mem d I)"
      and mb: "ooomon \<pi> v j b" and ma: "\<forall>k \<in> {j <.. i}. ooomon \<pi> v k a" by auto
    have mm: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I" by (rule all_gaps_rembed[OF emb bnd])
    have sb: "ooosat \<sigma> v j b" using Since mb by blast
    have sa: "\<forall>k \<in> {j <.. i}. ooosat \<sigma> v k a"
    proof
      fix k assume "k \<in> {j <.. i}"
      hence "ooomon \<pi> v k a" using ma by blast
      thus "ooosat \<sigma> v k a" using Since by blast
    qed
    have "\<exists>j\<le>i. mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I \<and> ooosat \<sigma> v j b
                \<and> (\<forall>k \<in> {j <.. i}. ooosat \<sigma> v k a)"
      using ji mm sb sa by blast
    thus "ooosat \<sigma> v i (Since a I b)" by (simp add: ooosat_def)
  next
    fix v i assume ic: "i \<in> compl_set \<pi> (Since a I b)"
      and sat: "ooosat \<sigma> v i (Since a I b)"
    from sat have "\<exists>j\<le>i. mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I \<and> ooosat \<sigma> v j b
                        \<and> (\<forall>k \<in> {j <.. i}. ooosat \<sigma> v k a)"
      by (simp add: ooosat_def)
    then obtain j where ji: "j \<le> i" and mm: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {j <.. i}. ooosat \<sigma> v k a" by blast
    text \<open>The witness cannot be a determined failure: the concrete timestamps are an admissible
      pair, so a determined failure would refute the interval fact the witness comes with.\<close>
    have nf: "\<not> all_gaps \<pi> i j (\<lambda>d. \<not> mem d I)"
      using all_gaps_rembed[OF emb, of i j "\<lambda>d. \<not> mem d I"] mm by blast
    from ic ji nf have jb: "j \<in> compl_set \<pi> b"
      and ka: "\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> a" by auto
    have mb: "ooomon \<pi> v j b" using Since(2) jb sb by blast
    have ma: "\<forall>k \<in> {j <.. i}. ooomon \<pi> v k a"
    proof
      fix k assume kw: "k \<in> {j <.. i}"
      have kc: "k \<in> compl_set \<pi> a" using ka kw by blast
      have ks: "ooosat \<sigma> v k a" using sa kw by blast
      show "ooomon \<pi> v k a" using Since(1) kc ks by blast
    qed
    text \<open>Both endpoints are dated: the witness by the window clause, the time-point itself by
      the ANCHOR.  So both boxes pinch and the concrete interval fact becomes the bounds form.\<close>
    have "i \<in> dset \<pi>" "j \<in> dset \<pi>" using ic jb compl_set_subset_dset by auto
    hence it: "all_gaps \<pi> i j (\<lambda>d. mem d I)" using all_gaps_rembed_dset[OF emb] mm by blast
    show "ooomon \<pi> v i (Since a I b)"
      using ji it mb ma by auto
  qed
next
  case (Until a I b)
  text \<open>As for \<^const>\<open>Since\<close>, with the witness above \<open>i\<close> and the difference taken the
    other way round.  A witness beyond the recorded prefix needs no extra argument: a candidate
    the concrete timestamps satisfy is never a determined failure.\<close>
  show ?case
  proof (intro conjI allI impI)
    fix v i assume ooomon: "ooomon \<pi> v i (Until a I b)"
    from ooomon obtain j where ij: "i \<le> j"
      and bnd: "all_gaps \<pi> j i (\<lambda>d. mem d I)"
      and mb: "ooomon \<pi> v j b" and ma: "\<forall>k \<in> {i ..< j}. ooomon \<pi> v k a" by auto
    have mm: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I" by (rule all_gaps_rembed[OF emb bnd])
    have sb: "ooosat \<sigma> v j b" using Until mb by blast
    have sa: "\<forall>k \<in> {i ..< j}. ooosat \<sigma> v k a"
    proof
      fix k assume "k \<in> {i ..< j}"
      hence "ooomon \<pi> v k a" using ma by blast
      thus "ooosat \<sigma> v k a" using Until by blast
    qed
    have "\<exists>j\<ge>i. mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I \<and> ooosat \<sigma> v j b
                \<and> (\<forall>k \<in> {i ..< j}. ooosat \<sigma> v k a)"
      using ij mm sb sa by blast
    thus "ooosat \<sigma> v i (Until a I b)" by (simp add: ooosat_def)
  next
    fix v i assume ic: "i \<in> compl_set \<pi> (Until a I b)"
      and sat: "ooosat \<sigma> v i (Until a I b)"
    from sat have "\<exists>j\<ge>i. mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I \<and> ooosat \<sigma> v j b
                        \<and> (\<forall>k \<in> {i ..< j}. ooosat \<sigma> v k a)"
      by (simp add: ooosat_def)
    then obtain j where ij: "i \<le> j" and mm: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {i ..< j}. ooosat \<sigma> v k a" by blast
    text \<open>The witness cannot be a determined failure: the concrete timestamps are an admissible
      pair, so a determined failure would refute the interval fact the witness comes with.  That
      the witness lies above \<open>i\<close> does not matter, as the real timestamp lies within the bounds
      at every time-point.\<close>
    have nf: "\<not> all_gaps \<pi> j i (\<lambda>d. \<not> mem d I)"
      using all_gaps_rembed[OF emb, of j i "\<lambda>d. \<not> mem d I"] mm by blast
    from ic ij nf have jb: "j \<in> compl_set \<pi> b"
      and ka: "\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> a" by auto
    have mb: "ooomon \<pi> v j b" using Until(2) jb sb by blast
    have ma: "\<forall>k \<in> {i ..< j}. ooomon \<pi> v k a"
    proof
      fix k assume kw: "k \<in> {i ..< j}"
      have kc: "k \<in> compl_set \<pi> a" using ka kw by blast
      have ks: "ooosat \<sigma> v k a" using sa kw by blast
      show "ooomon \<pi> v k a" using Until(1) kc ks by blast
    qed
    text \<open>Both endpoints are dated: the witness by the window clause, the time-point itself by
      the anchor.  So both boxes pinch and the concrete interval fact becomes the bounds form.\<close>
    have "i \<in> dset \<pi>" "j \<in> dset \<pi>" using ic jb compl_set_subset_dset by auto
    hence it: "all_gaps \<pi> j i (\<lambda>d. mem d I)" using all_gaps_rembed_dset[OF emb] mm by blast
    show "ooomon \<pi> v i (Until a I b)"
      using ij it mb ma by auto
  qed
next
  case (NegSince a I b)
  text \<open>Soundness of the negative conjunct is completeness of \<open>a\<close>, available at each
    window point because the verdict carries \<open>k \<in> compl_set \<pi> a\<close> there: the
    \<^const>\<open>AntiJoin\<close> step applied pointwise.\<close>
  show ?case
  proof (intro conjI allI impI)
    fix v i assume ooomon: "ooomon \<pi> v i (NegSince a I b)"
    from ooomon obtain j where ji: "j \<le> i"
      and bnd: "all_gaps \<pi> i j (\<lambda>d. mem d I)"
      and mb: "ooomon \<pi> v j b"
      and ma: "\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> a \<and> \<not> ooomon \<pi> v k a" by auto
    have mm: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I" by (rule all_gaps_rembed[OF emb bnd])
    have sb: "ooosat \<sigma> v j b" using NegSince mb by blast
    have sa: "\<forall>k \<in> {j <.. i}. \<not> ooosat \<sigma> v k a"
    proof
      fix k assume kw: "k \<in> {j <.. i}"
      have kc: "k \<in> compl_set \<pi> a" and kn: "\<not> ooomon \<pi> v k a" using ma kw by blast+
      show "\<not> ooosat \<sigma> v k a" using NegSince(1) kc kn by blast
    qed
    have "\<exists>j. j \<le> i \<and> mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I \<and> ooosat \<sigma> v j b
              \<and> (\<forall>k \<in> {j <.. i}. \<not> ooosat \<sigma> v k a)"
      using ji mm sb sa by blast
    thus "ooosat \<sigma> v i (NegSince a I b)" by (simp add: ooosat_def)
  next
    fix v i assume ic: "i \<in> compl_set \<pi> (NegSince a I b)"
      and sat: "ooosat \<sigma> v i (NegSince a I b)"
    text \<open>Completeness on the window clause, and the hypothesis split is CROSSED relative to
      \<^const>\<open>Since\<close>: to rebuild the NEGATED window conjunct from
      \<open>\<not> ooosat\<close> one needs SOUNDNESS of \<open>a\<close>, contrapositively, whereas the
      witness conjunct on \<open>b\<close> is rebuilt by the gated COMPLETENESS half exactly as
      before.  The gate \<open>k \<in> compl_set \<pi> a\<close> that \<^const>\<open>ooomon\<close> demands
      at each window point is delivered by the window obligation itself, not proved separately.\<close>
    from sat have "\<exists>j. j \<le> i \<and> mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I \<and> ooosat \<sigma> v j b
                      \<and> (\<forall>k \<in> {j <.. i}. \<not> ooosat \<sigma> v k a)"
      by (simp add: ooosat_def)
    then obtain j where ji: "j \<le> i" and mm: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {j <.. i}. \<not> ooosat \<sigma> v k a" by blast
    have nf: "\<not> all_gaps \<pi> i j (\<lambda>d. \<not> mem d I)"
      using all_gaps_rembed[OF emb, of i j "\<lambda>d. \<not> mem d I"] mm by blast
    from ic ji nf have jb: "j \<in> compl_set \<pi> b"
      and ka: "\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> a" by auto
    have mb: "ooomon \<pi> v j b" using NegSince(2) jb sb by blast
    have ma: "\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> a \<and> \<not> ooomon \<pi> v k a"
    proof
      fix k assume kw: "k \<in> {j <.. i}"
      have g: "k \<in> compl_set \<pi> a" using ka kw by blast
      have n: "\<not> ooomon \<pi> v k a"
      proof
        assume "ooomon \<pi> v k a"
        hence "ooosat \<sigma> v k a" using NegSince(1) by blast
        thus False using sa kw by blast
      qed
      show "k \<in> compl_set \<pi> a \<and> \<not> ooomon \<pi> v k a" using g n by blast
    qed
    have "i \<in> dset \<pi>" "j \<in> dset \<pi>" using ic jb compl_set_subset_dset by auto
    hence it: "all_gaps \<pi> i j (\<lambda>d. mem d I)" using all_gaps_rembed_dset[OF emb] mm by blast
    show "ooomon \<pi> v i (NegSince a I b)"
      using ji it mb ma by auto
  qed
next
  case (NegUntil a I b)
  text \<open>As at \<^const>\<open>NegSince\<close>, soundness of the negative conjunct is the
    \<^const>\<open>AntiJoin\<close> step applied at each window point.\<close>
  show ?case
  proof (intro conjI allI impI)
    fix v i assume ooomon: "ooomon \<pi> v i (NegUntil a I b)"
    from ooomon obtain j where ji: "i \<le> j"
      and bnd: "all_gaps \<pi> j i (\<lambda>d. mem d I)"
      and mb: "ooomon \<pi> v j b"
      and ma: "\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> a \<and> \<not> ooomon \<pi> v k a" by auto
    have mm: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I" by (rule all_gaps_rembed[OF emb bnd])
    have sb: "ooosat \<sigma> v j b" using NegUntil mb by blast
    have sa: "\<forall>k \<in> {i ..< j}. \<not> ooosat \<sigma> v k a"
    proof
      fix k assume kw: "k \<in> {i ..< j}"
      have kc: "k \<in> compl_set \<pi> a" and kn: "\<not> ooomon \<pi> v k a" using ma kw by blast+
      show "\<not> ooosat \<sigma> v k a" using NegUntil(1) kc kn by blast
    qed
    have "\<exists>j. i \<le> j \<and> mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I \<and> ooosat \<sigma> v j b
              \<and> (\<forall>k \<in> {i ..< j}. \<not> ooosat \<sigma> v k a)"
      using ji mm sb sa by blast
    thus "ooosat \<sigma> v i (NegUntil a I b)" by (simp add: ooosat_def)
  next
    fix v i assume ic: "i \<in> compl_set \<pi> (NegUntil a I b)"
      and sat: "ooosat \<sigma> v i (NegUntil a I b)"
    text \<open>The same crossed split as at \<^const>\<open>NegSince\<close>.\<close>
    from sat have "\<exists>j. i \<le> j \<and> mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I \<and> ooosat \<sigma> v j b
                      \<and> (\<forall>k \<in> {i ..< j}. \<not> ooosat \<sigma> v k a)"
      by (simp add: ooosat_def)
    then obtain j where ij: "i \<le> j" and mm: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {i ..< j}. \<not> ooosat \<sigma> v k a" by blast
    have nf: "\<not> all_gaps \<pi> j i (\<lambda>d. \<not> mem d I)"
      using all_gaps_rembed[OF emb, of j i "\<lambda>d. \<not> mem d I"] mm by blast
    from ic ij nf have jb: "j \<in> compl_set \<pi> b"
      and ka: "\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> a" by auto
    have mb: "ooomon \<pi> v j b" using NegUntil(2) jb sb by blast
    have ma: "\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> a \<and> \<not> ooomon \<pi> v k a"
    proof
      fix k assume kw: "k \<in> {i ..< j}"
      have g: "k \<in> compl_set \<pi> a" using ka kw by blast
      have n: "\<not> ooomon \<pi> v k a"
      proof
        assume "ooomon \<pi> v k a"
        hence "ooosat \<sigma> v k a" using NegUntil(1) by blast
        thus False using sa kw by blast
      qed
      show "k \<in> compl_set \<pi> a \<and> \<not> ooomon \<pi> v k a" using g n by blast
    qed
    have "i \<in> dset \<pi>" "j \<in> dset \<pi>" using ic jb compl_set_subset_dset by auto
    hence it: "all_gaps \<pi> j i (\<lambda>d. mem d I)" using all_gaps_rembed_dset[OF emb] mm by blast
    show "ooomon \<pi> v i (NegUntil a I b)"
      using ij it mb ma by auto
  qed
qed

theorem ooomon_sound: "ooomon \<pi> v i \<alpha> \<Longrightarrow> rembed \<pi> \<sigma> \<Longrightarrow> ooosat \<sigma> v i \<alpha>"
  using ooomon_sound_complete by blast

theorem ooomon_complete:
  "ooosat \<sigma> v i \<alpha> \<Longrightarrow> i \<in> compl_set \<pi> \<alpha> \<Longrightarrow> rembed \<pi> \<sigma> \<Longrightarrow> ooomon \<pi> v i \<alpha>"
  using ooomon_sound_complete by blast

section \<open>Lifted to the verdict set\<close>

text \<open>\<^const>\<open>oooverdicts\<close> is what the operators emit, so this is the form the end-to-end statement
  consumes: a reported tuple is a real satisfaction, and at a completed time-point every real
  satisfaction is reported.\<close>

lemma ooosat_fv_cong: "\<forall>x \<in> FV_tra \<alpha>. v ! x = v' ! x \<Longrightarrow> ooosat \<sigma> v i \<alpha> = ooosat \<sigma> v' i \<alpha>"
  unfolding ooosat_def by (rule Formula.sat_fv_cong) simp

theorem oooverdicts_sound:
  assumes emb: "rembed \<pi> \<sigma>"
      and o: "(t, i) \<in> oooverdicts \<pi> \<alpha>"
      and v: "\<forall>p < length (fv_tra \<alpha>). v ! (fv_tra \<alpha> ! p) = t ! p"
  shows "ooosat \<sigma> v i \<alpha>"
proof -
  from o obtain w where tw: "t = map (nth w) (fv_tra \<alpha>)" and ooomon: "ooomon \<pi> w i \<alpha>"
    unfolding oooverdicts_def by blast
  have "\<forall>x \<in> FV_tra \<alpha>. w ! x = v ! x"
  proof
    fix x assume "x \<in> FV_tra \<alpha>"
    then obtain p where p: "p < length (fv_tra \<alpha>)" and px: "fv_tra \<alpha> ! p = x"
      by (metis in_set_conv_nth)
    show "w ! x = v ! x" using v tw p px by auto
  qed
  then show ?thesis using ooomon_sound[OF ooomon emb] ooosat_fv_cong by blast
qed

theorem oooverdicts_complete:
  assumes emb: "rembed \<pi> \<sigma>"
      and cov: "i \<in> compl_set \<pi> \<alpha>"
      and sat: "ooosat \<sigma> v i \<alpha>"
  shows "(map (\<lambda>x. v ! x) (fv_tra \<alpha>), i) \<in> oooverdicts \<pi> \<alpha>"
  using ooomon_complete[OF sat cov emb] unfolding oooverdicts_def by blast

end
