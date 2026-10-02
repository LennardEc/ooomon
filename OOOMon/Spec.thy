(*  The reference semantics on the set-progress trace.

    Same shape as the prefix development's reference semantics, with one difference that is
    the whole point: AntiJoin licenses
    its negative conclusion by MEMBERSHIP in a completed set rather than by a frontier
    comparison.  A verdict at time-point i therefore needs only i itself to be complete, not
    every time-point below it.

    All four temporal constructors carry an honest WINDOW-QUANTIFIED completed set: a time-point is
    decided once every candidate witness that is not already determined to FAIL the interval test
    has been decided, plus an ANCHOR conjunct that keeps the containment in dset.  The NegSince and
    NegUntil clauses are character-identical to the Since and Until ones with only the constructor
    renamed, because per-candidate decidedness does not depend on the POLARITY with which the
    window conjunct enters the semantics.
*)

theory Spec
  imports RangeBase
begin

section \<open>The interval test, and its determined-to-fail form\<close>

text \<open>The interval conjunct of \<^const>\<open>Since\<close>, read off the BOUNDS rather than off a
  known timestamp, and its dual: the test is DETERMINED TO FAIL when no admissible pair of
  timestamps can satisfy the interval.  The completion clause below is guarded on the negation of
  the second, never on the first: failure survives bound-narrowing, so the obligation only ever
  shrinks under extension, which is the direction monotonicity needs.\<close>

definition itest :: "'a rtrace \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> \<I> \<Rightarrow> bool" where
  "itest \<pi> i j I \<longleftrightarrow> (i = j \<and> mem 0 I) \<or>
    (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
      lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I)"

definition ifail :: "'a rtrace \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> \<I> \<Rightarrow> bool" where
  "ifail \<pi> i j I \<longleftrightarrow> (i = j \<and> \<not> mem 0 I) \<or>
    (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
      lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> \<not> mem (t - t') I)"

text \<open>The same pair for \<^const>\<open>Until\<close>, where the elapsed time is measured from the
  time-point to the WITNESS rather than the other way round.  The argument order is deliberately
  unchanged -- \<open>i\<close> is the anchor and \<open>j\<close> the candidate in BOTH families -- so that
  only the subtraction distinguishes the future pair from the past one.\<close>

definition utest :: "'a rtrace \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> \<I> \<Rightarrow> bool" where
  "utest \<pi> i j I \<longleftrightarrow> (i = j \<and> mem 0 I) \<or>
    (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
      lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t' - t) I)"

definition ufail :: "'a rtrace \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> \<I> \<Rightarrow> bool" where
  "ufail \<pi> i j I \<longleftrightarrow> (i = j \<and> \<not> mem 0 I) \<or>
    (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
      lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> \<not> mem (t' - t) I)"

text \<open>The two forms are exclusive, because the admissible box is never empty.\<close>

lemma itest_ifail_False:
  assumes t: "itest \<pi> i j I" and f: "ifail \<pi> i j I" shows False
proof -
  from t show False unfolding itest_def
  proof (elim disjE)
    assume d: "i = j \<and> mem 0 I"
    from f show False unfolding ifail_def
    proof (elim disjE)
      assume "i = j \<and> \<not> mem 0 I" thus False using d by blast
    next
      assume a: "\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
          lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> \<not> mem (t - t') I"
      have "\<not> mem (lower \<pi> i - lower \<pi> j) I" using a lower_le_upper by blast
      thus False using d by auto
    qed
  next
    assume a: "\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
        lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I"
    have m: "mem (lower \<pi> i - lower \<pi> j) I" using a lower_le_upper by blast
    from f show False unfolding ifail_def
    proof (elim disjE)
      assume "i = j \<and> \<not> mem 0 I" thus False using m by auto
    next
      assume "\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
          lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> \<not> mem (t - t') I"
      thus False using m lower_le_upper by blast
    qed
  qed
qed

lemma utest_ufail_False:
  assumes t: "utest \<pi> i j I" and f: "ufail \<pi> i j I" shows False
proof -
  from t show False unfolding utest_def
  proof (elim disjE)
    assume d: "i = j \<and> mem 0 I"
    from f show False unfolding ufail_def
    proof (elim disjE)
      assume "i = j \<and> \<not> mem 0 I" thus False using d by blast
    next
      assume a: "\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
          lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> \<not> mem (t' - t) I"
      have "\<not> mem (lower \<pi> j - lower \<pi> i) I" using a lower_le_upper by blast
      thus False using d by auto
    qed
  next
    assume a: "\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
        lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t' - t) I"
    have m: "mem (lower \<pi> j - lower \<pi> i) I" using a lower_le_upper by blast
    from f show False unfolding ufail_def
    proof (elim disjE)
      assume "i = j \<and> \<not> mem 0 I" thus False using m by auto
    next
      assume "\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
          lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> \<not> mem (t' - t) I"
      thus False using m lower_le_upper by blast
    qed
  qed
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
         (\<forall>j\<le>i. \<not> ifail \<pi> i j I \<longrightarrow>
            j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha>))}"
| "compl_set \<pi> (Until \<alpha> I \<beta>) =
     {i. i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta> \<and>
         (\<forall>j\<ge>i. \<not> ufail \<pi> i j I \<longrightarrow>
            j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> \<alpha>))}"
| "compl_set \<pi> (NegSince \<alpha> I \<beta>) =
     {i. i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta> \<and>
         (\<forall>j\<le>i. \<not> ifail \<pi> i j I \<longrightarrow>
            j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha>))}"
| "compl_set \<pi> (NegUntil \<alpha> I \<beta>) =
     {i. i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta> \<and>
         (\<forall>j\<ge>i. \<not> ufail \<pi> i j I \<longrightarrow>
            j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> \<alpha>))}"

text \<open>The \<^const>\<open>Since\<close> clause is WINDOW-QUANTIFIED, and it has two halves.  The second
  is the window obligation proper: every candidate witness \<open>j \<le> i\<close> that could still
  satisfy the interval must have been decided by \<open>\<beta>\<close>, and the whole stretch above it
  decided by \<open>\<alpha>\<close>.  A candidate that is DETERMINED TO FAIL the interval carries no
  obligation, which is what keeps the clause sparse rather than prefix-shaped: one recorded
  timestamp can retire an unbounded stretch of candidates at once.  The guard is stated on
  \<^const>\<open>ifail\<close> and never on \<^const>\<open>itest\<close> because failure is preserved by
  bound-narrowing, so the obligation only ever shrinks along an extension.

  The first half is the ANCHOR, \<open>i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta>\<close>.
  It is redundant whenever some candidate survives the guard, and it is load-bearing exactly on the
  vacuous branch where every candidate is determined to fail: without it a time-point with no live
  candidate would be declared decided while nothing at all had been recorded there, and the
  containment in \<^const>\<open>dset\<close> below would be REFUTED.  It is also what pins \<open>i\<close>'s
  own timestamp in both the frozen and the completeness arguments.

  The \<^const>\<open>Until\<close> clause is the future-facing twin, with three deltas and no others:
  the candidates run \<open>j \<ge> i\<close> rather than \<open>j \<le> i\<close>, the window between them is
  \<open>{i ..< j}\<close> rather than \<open>{j <.. i}\<close>, and the guard is stated on
  \<^const>\<open>ufail\<close>, whose subtraction runs from the time-point to the witness.  The anchor
  conjunct is character-identical and load-bearing for the same reason.

  Two things about it are worth stating because they are NOT visible in the clause.  First, the
  candidates lie ABOVE \<open>i\<close>, so a prefix floor completes nothing here by itself; what
  retires an unbounded stretch of future candidates in one step is a recorded timestamp far enough
  ABOVE \<open>i\<close> that the interval is already overshot.  Second, there is deliberately no
  \<open>if\<close> on \<open>right I\<close> in the definition even though an unbounded right endpoint
  makes the set empty: that collapse is a THEOREM
  (\<open>compl_set_Until_right_infinite\<close> below), not a definitional case, so the operator's
  finite/infinite split is licensed rather than assumed.

  \<^const>\<open>NegSince\<close> and \<^const>\<open>NegUntil\<close> carry the SAME two clauses, with
  only the constructor renamed.  That is not an approximation and not a coincidence: per-candidate
  decidedness is a statement about the CHILDREN, and it does not depend on the polarity with which
  the window conjunct enters the semantics.  A window point that \<open>\<alpha>\<close> has decided is
  frozen in BOTH directions, so it settles a negated window conjunct exactly as it settles a
  positive one, and the witness obligation on \<open>\<beta>\<close> is untouched by the negation.
  Consequently \<open>compl_set \<pi> (NegSince \<alpha> I \<beta>) = compl_set \<pi> (Since \<alpha> I \<beta>)\<close>,
  and likewise for the future pair; nothing below depends on that identity, but the operator layer
  is free to exploit it.\<close>


text \<open>\<^const>\<open>Prev\<close> and \<^const>\<open>Next\<close> are LOCAL: they read one neighbouring time-point,
  never a window.  \<^const>\<open>Since\<close> and \<^const>\<open>Until\<close> quantify over a range, but
  neither falls back to a prefix: the failure guard means a decided time-point can sit arbitrarily
  far above an undecided one, so the set-valued benefit survives the temporal constructors too.

  Both are phrased on the CHILD's completed set and never on \<^const>\<open>dset\<close> directly, because
  an internal operator cannot see the trace's completion: the wire broadcasts only timestamps
  (\<open>ii (pTS i t) = [TS i t]\<close>, everything else \<open>[]\<close>).  Asking for
  \<open>i \<in> dset \<pi>\<close> would state a claim no operator could ever justify.  Requiring the
  child at \<open>i\<close> as well as at the neighbour is marginally conservative -- only the
  timestamp at \<open>i\<close> is really needed -- but it is what the operator can actually compute, and
  it keeps the containment in \<^const>\<open>dset\<close> that licenses a completion claim.

  Note also that a completed set may only be widened in step with \<open>ooomon\<close> (defined below):
  a constructor that claims completion while its semantics is still a stub would make the
  completeness half of \<open>ooomon_sound_complete\<close> FALSE.\<close>

text \<open>Only the trace's own completed set can make a spatial formula decided, so every
  completed set is contained in it.  This is the fact that lets an operator justify a
  completion claim from its children's claims.\<close>

lemma compl_set_subset_dset: "compl_set \<pi> \<phi> \<subseteq> dset \<pi>"
  by (induct \<phi>) auto

text \<open>Beyond the recorded prefix the upper bound is vacuous: no recorded timestamp caps a
  time-point that has not been reached yet.  This is what makes an unbounded
  \<^const>\<open>Until\<close> hopeless and a bounded one reachable.\<close>



text \<open>With a right-unbounded interval every time-point beyond the recorded prefix stays a live
  candidate forever, and every live candidate must be a DECIDED one, which the finite recorded
  prefix cannot supply.  So the completed set collapses to the empty set on its own; no
  \<open>if\<close> on the interval is needed in the definition, and the operator's finite/infinite
  case split is a THEOREM rather than a definitional case.\<close>


text \<open>The window clause reads the trace through \<^const>\<open>dset\<close> AND through the two
  timestamp bounds.  So the honest congruence has three hypotheses, not one: a TIMESTAMP token can
  collapse an undated candidate's admissible box into a determined failure and thereby UNBLOCK a
  completion, with \<^const>\<open>dset\<close> untouched.  Only a token that moves neither the completed
  time-points nor the bounds -- a fact -- leaves every completed set alone.\<close>

lemma compl_set_bounds_cong:
  assumes d: "dset \<pi>' = dset \<pi>"
      and lo: "\<And>k. lower \<pi>' k = lower \<pi> k"
      and up: "\<And>k. upper \<pi>' k = upper \<pi> k"
  shows "compl_set \<pi>' \<phi> = compl_set \<pi> \<phi>"
proof -
  have if_eq: "ifail \<pi>' i j I = ifail \<pi> i j I" for i j I
    unfolding ifail_def lo up by simp
  have uf_eq: "ufail \<pi>' i j I = ufail \<pi> i j I" for i j I
    unfolding ufail_def lo up by simp
  show ?thesis by (induct \<phi>) (simp_all add: d if_eq uf_eq)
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

primrec ooomon :: "(Formula.name \<times> event_data list) rtrace \<Rightarrow> (nat \<rightharpoonup> event_data) \<Rightarrow> nat \<Rightarrow> tra \<Rightarrow> bool" where
  "ooomon \<pi> v i (Pred r ts) = ((r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> i)"
| "ooomon \<pi> v i (Equality t1 t2) = (known \<pi> i \<and> eval_trm v t1 = eval_trm v t2)"
| "ooomon \<pi> v i (ExtendEq \<alpha> x t) = (ooomon \<pi> v i \<alpha> \<and> the (v x) = eval_trm v t)"
| "ooomon \<pi> v i (FilterEq \<alpha> neg t1 t2) =
     (ooomon \<pi> v i \<alpha> \<and> (if neg then Not else id) (eval_trm v t1 = eval_trm v t2))"
| "ooomon \<pi> v i (Union \<alpha> \<beta>) = (ooomon \<pi> v i \<alpha> \<or> ooomon \<pi> v i \<beta>)"
| "ooomon \<pi> v i (Join \<alpha> \<beta>) = (ooomon \<pi> v i \<alpha> \<and> ooomon \<pi> v i \<beta>)"
| "ooomon \<pi> v i (AntiJoin \<alpha> \<beta>) =
     (ooomon \<pi> v i \<alpha> \<and> \<not> ooomon \<pi> v i \<beta> \<and> i \<in> compl_set \<pi> \<beta>)"
| "ooomon \<pi> v i (Exists \<alpha>) = (\<exists>z. ooomon \<pi> (case_nat (Some z) v) i \<alpha>)"
| "ooomon \<pi> v i (Prev I \<beta>) = (case i of 0 \<Rightarrow> False | Suc j \<Rightarrow>
     (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
              lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I)
     \<and> ooomon \<pi> v j \<beta>)"
| "ooomon \<pi> v i (Next I \<beta>) =
     ((\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
               lower \<pi> (Suc i) \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> (Suc i) \<longrightarrow> mem (t' - t) I)
      \<and> ooomon \<pi> v (Suc i) \<beta>)"
| "ooomon \<pi> v i (Since \<alpha> I \<beta>) = (\<exists>j\<le>i.
     ((i = j \<and> mem 0 I) \<or>
      (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
              lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I))
     \<and> ooomon \<pi> v j \<beta> \<and> (\<forall>k \<in> {j <.. i}. ooomon \<pi> v k \<alpha>))"
| "ooomon \<pi> v i (Until \<alpha> I \<beta>) = (\<exists>j\<ge>i.
     ((i = j \<and> mem 0 I) \<or>
      (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
              lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t' - t) I))
     \<and> ooomon \<pi> v j \<beta> \<and> (\<forall>k \<in> {i ..< j}. ooomon \<pi> v k \<alpha>))"
| "ooomon \<pi> v i (NegSince \<alpha> I \<beta>) = (\<exists>j\<le>i.
     ((i = j \<and> mem 0 I) \<or>
      (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
              lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I))
     \<and> ooomon \<pi> v j \<beta>
     \<and> (\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha> \<and> \<not> ooomon \<pi> v k \<alpha>))"
| "ooomon \<pi> v i (NegUntil \<alpha> I \<beta>) = (\<exists>j\<ge>i.
     ((i = j \<and> mem 0 I) \<or>
      (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
              lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t' - t) I))
     \<and> ooomon \<pi> v j \<beta>
     \<and> (\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> \<alpha> \<and> \<not> ooomon \<pi> v k \<alpha>))"

text \<open>The \<^const>\<open>Since\<close> and \<^const>\<open>Until\<close> clauses repackaged on
  \<^const>\<open>itest\<close> and \<^const>\<open>utest\<close>, which is the form the frozen and completeness
  arguments assemble their conclusion through.  Deliberately NOT \<open>simp\<close> rules: the bounds
  form is what the operator proofs match on.\<close>

lemma ooomon_Since_itest:
  "ooomon \<pi> v i (Since \<alpha> I \<beta>) =
     (\<exists>j\<le>i. itest \<pi> i j I \<and> ooomon \<pi> v j \<beta> \<and> (\<forall>k \<in> {j <.. i}. ooomon \<pi> v k \<alpha>))"
  by (simp add: itest_def)

lemma ooomon_Until_utest:
  "ooomon \<pi> v i (Until \<alpha> I \<beta>) =
     (\<exists>j\<ge>i. utest \<pi> i j I \<and> ooomon \<pi> v j \<beta> \<and> (\<forall>k \<in> {i ..< j}. ooomon \<pi> v k \<alpha>))"
  by (simp add: utest_def)

text \<open>The same repackaging for the negated pair.  The window conjunct keeps its gate
  \<open>k \<in> compl_set \<pi> \<alpha>\<close>, which is what the frozen and completeness arguments
  consume at each window point; only the interval conjunct is rewritten.  Again deliberately NOT
  \<open>simp\<close> rules.\<close>

lemma ooomon_NegSince_itest:
  "ooomon \<pi> v i (NegSince \<alpha> I \<beta>) =
     (\<exists>j\<le>i. itest \<pi> i j I \<and> ooomon \<pi> v j \<beta> \<and>
        (\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha> \<and> \<not> ooomon \<pi> v k \<alpha>))"
  by (simp add: itest_def)

lemma ooomon_NegUntil_utest:
  "ooomon \<pi> v i (NegUntil \<alpha> I \<beta>) =
     (\<exists>j\<ge>i. utest \<pi> i j I \<and> ooomon \<pi> v j \<beta> \<and>
        (\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> \<alpha> \<and> \<not> ooomon \<pi> v k \<alpha>))"
  by (simp add: utest_def)

text \<open>\<^bold>\<open>This is what the range token was built for.\<close>  The prefix development gates the
  negative conjunct on a WATERMARK, \<open>k < wm \<pi> \<alpha>\<close> (RangeBase.thy): absence of an
  alpha-verdict counts as falsity only below a scalar frontier, so a NegSince verdict waits for the
  whole PREFIX under \<open>i\<close> to be settled.  Here the gate is POINTWISE MEMBERSHIP,
  \<open>k \<in> compl_set \<pi> \<alpha>\<close>, which is the \<^const>\<open>AntiJoin\<close> pattern applied
  at each window point.  A verdict therefore fires as soon as its OWN window \<open>{j<..i}\<close> is
  alpha-settled, which can be unboundedly earlier than the prefix floor reaching \<open>i\<close>, and is
  the out-of-order benefit the whole set-valued redesign exists to deliver.

  Soundness of the gate is the \<^const>\<open>AntiJoin\<close> argument per window point: at a settled
  \<open>k\<close> the COMPLETENESS half of \<open>ooomon_sound_complete\<close> applies to \<open>\<alpha>\<close>,
  so \<open>\<not> ooomon\<close> there really does mean \<open>\<not> ooosat\<close>.  Monotonicity survives for
  the same reason the AntiJoin case does: the verdict carries its own licence, so the antitone
  conjunct is preserved by the CONVERSE induction hypothesis under that licence, and the licence
  itself is preserved by \<open>compl_set_mono\<close>.

  \<^bold>\<open>The operator consequence is new.\<close>  An alpha CLAIM settles window points, so it is
  exactly the event that makes NegSince verdicts newly derivable: the negated operator must EMIT
  verdicts from its alpha-channel \<^const>\<open>Cmp\<close> branch.  Every operator built so far only
  announces or collects on a claim; this is the first whose \<open>oooverdicts\<close> genuinely
  grows there.\<close>

definition oooverdicts :: "(Formula.name \<times> event_data list) rtrace \<Rightarrow> tra \<Rightarrow> (event_data list \<times> nat) set" where
  "oooverdicts \<pi> \<alpha> = {(map (the o v) (fv_tra \<alpha>), i) | v i. ooomon \<pi> v i \<alpha> \<and> FV_tra \<alpha> \<subseteq> dom v}"

lemma oooverdicts_length: "(w, j) \<in> oooverdicts \<pi> \<beta> \<Longrightarrow> length w = length (fv_tra \<beta>)"
  unfolding oooverdicts_def by auto

(*  The composite correctness statement, written BEFORE the operators.

    The point of putting this first is that it states what an operator owes, so the operator
    bodies are forced rather than guessed.  Three obligations per step:

      verdicts    the Val outputs are exactly the new verdicts of the formula
      completion  the Cmp outputs are exactly the newly decided time-points of the formula
      legality    the output batch is a legal token stream

    The middle one is new: in the prefix development an operator emitted a watermark, a
    scalar that could only move forward, and "exactly" was the Max algebra.  Here it must
    announce a SET, and announcing exactly the delta is what makes the claims composable.
    That single requirement is what dictates every Cmp handler below.
*)

section \<open>Operator types\<close>

type_synonym 'a poperator = "('a pinput, 'a output) op"
type_synonym ('k, 'a) operator = "(('k, 'a) input, 'a output) op"
type_synonym 'a unary_op = "((1, 'a) input, 'a output) op"
type_synonym 'a binary_op = "((2, 'a) input, 'a output) op"

section \<open>What a legal trace extension does\<close>

text \<open>Specified on the accessors rather than as a lifted function: this is all the operator
  proofs consult, and it keeps the completed set, the facts and the timestamps visibly
  independent of one another.  Note the third case: a completion claim touches ONLY the
  completed set.  That is the formal content of "a completion adds no information about
  facts", and it is what makes a completed time-point frozen.\<close>

definition extends ::
  "'a pinput \<Rightarrow> (Formula.name \<times> 'a list) rtrace \<Rightarrow> (Formula.name \<times> 'a list) rtrace \<Rightarrow> bool" where
  "extends ev \<pi> \<pi>' \<longleftrightarrow> valid ev \<pi> \<and> rlength \<pi> \<le> rlength \<pi>' \<and> (case ev of
      pVal p i v \<Rightarrow> dset \<pi>' = dset \<pi> \<and> (\<forall>j. r\<tau> \<pi>' j = r\<tau> \<pi> j) \<and>
                      (\<forall>j. r\<Gamma> \<pi>' j = (if j = i then insert (p, v) (r\<Gamma> \<pi> j) else r\<Gamma> \<pi> j))
    | pTS i t \<Rightarrow> dset \<pi>' = dset \<pi> \<and> (\<forall>j. r\<Gamma> \<pi>' j = r\<Gamma> \<pi> j) \<and>
                   (\<forall>j. r\<tau> \<pi>' j = (if j = i then Some t else r\<tau> \<pi> j))
    | pCmp lo hi \<Rightarrow> dset \<pi>' = dset \<pi> \<union> {lo ..< hi} \<and>
                      (\<forall>j. r\<Gamma> \<pi>' j = r\<Gamma> \<pi> j) \<and> (\<forall>j. r\<tau> \<pi>' j = r\<tau> \<pi> j))"

lemma extends_dset_mono: "extends ev \<pi> \<pi>' \<Longrightarrow> dset \<pi> \<subseteq> dset \<pi>'"
  unfolding extends_def by (cases ev) auto

text \<open>A fact can only newly appear at a time-point that was not complete, and no fact ever
  disappears.  Both are immediate here, where in the prefix development they needed the
  representation to be unfolded.\<close>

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

lemma known_pCmp:
  assumes "extends (pCmp lo hi) \<pi> \<pi>'"
  shows "known \<pi>' j \<longleftrightarrow> known \<pi> j"
  using assms unfolding known_def extends_def by auto

lemma known_extends: "extends ev \<pi> \<pi>' \<Longrightarrow> known \<pi> j \<Longrightarrow> known \<pi>' j"
  by (cases ev) (auto simp: known_pVal known_pTS known_pCmp)


section \<open>The obligations of one step\<close>

definition step_ok ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow>
   event_data output list \<Rightarrow> tra \<Rightarrow> bool" where
  "step_ok \<pi> \<pi>' out \<phi> \<longleftrightarrow>
     {(v, i). oVal i v \<in> set out} = oooverdicts \<pi>' \<phi> - oooverdicts \<pi> \<phi> \<and>
     announced out = compl_set \<pi>' \<phi> - compl_set \<pi> \<phi> \<and>
     valid_outputs (compl_set \<pi> \<phi>) (length (fv_tra \<phi>)) out"

text \<open>Immediately: the announced claims of a correct step are a legal valid_Cmp batch against
  the formula's own completed set, so operators compose.\<close>



section \<open>Announcing a set of newly decided time-points\<close>

text \<open>An operator must announce EXACTLY the set its formula just decided.  When that set is
  an interval one token carries it, which is the common case and the one the old Adv token
  covered.  When it is gapped the claim is split into points rather than widened to the
  convex hull: widening would claim time-points nobody has decided, and a downstream AntiJoin
  would then license a negative verdict on false authority.  This is the precise cost of the
  range token, and it is paid only when progress really is gapped.\<close>

definition joint_claim :: "nat set \<Rightarrow> tp \<Rightarrow> tp \<Rightarrow> 'a output list" where
  "joint_claim joint lo hi =
     (if joint = {} then []
      else if joint = {lo ..< hi} then [oCmp lo hi]
      else map (\<lambda>i. oCmp i (Suc i)) (sorted_list_of_set joint))"

lemma announced_map_points: "announced (map (\<lambda>i. oCmp i (Suc i)) xs) = set xs"
  by (induct xs) auto

lemma announced_joint_claim:
  assumes "finite joint"
  shows "announced (joint_claim joint lo hi) = joint"
proof (cases "joint = {}")
  case True thus ?thesis by (simp add: joint_claim_def)
next
  case ne: False
  show ?thesis
  proof (cases "joint = {lo ..< hi}")
    case True thus ?thesis using ne by (simp add: joint_claim_def)
  next
    case False
    have eq: "joint_claim joint lo hi = map (\<lambda>i. oCmp i (Suc i)) (sorted_list_of_set joint)"
      using ne False by (simp add: joint_claim_def)
    show ?thesis unfolding eq announced_map_points using assms by simp
  qed
qed

text \<open>The time-points a binary operator newly decides when channel \<open>k\<close> claims
  \<open>[lo, hi)\<close>: those in the claim that the OTHER channel has already decided.  Nothing
  outside the claim can become jointly decided, since nothing else changed.\<close>

definition other :: "2 \<Rightarrow> 2" where
  "other k = (if k = 1 then 2 else 1)"

definition newly_joint_dn :: "2 \<Rightarrow> tp \<Rightarrow> tp \<Rightarrow> (2 \<Rightarrow> tpset) \<Rightarrow> nat set" where
  "newly_joint_dn k lo hi dn = {i \<in> {lo ..< hi}. covered (dn (other k)) i}"

lemma newly_joint_dn_finite: "finite (newly_joint_dn k lo hi dn)"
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
  recorded yet, so a known timestamp survives every extension.  The spatial operators never needed
  this -- only \<^const>\<open>Equality\<close> reads \<^const>\<open>r\<tau>\<close>, and only at a time-point already
  frozen -- but \<^const>\<open>Prev\<close> and \<^const>\<open>Next\<close> read it at a NEIGHBOUR, which need not be
  frozen, so the general form is needed now.\<close>

lemma extends_r\<tau>_mono:
  assumes "extends ev \<pi> \<pi>'" and "r\<tau> \<pi> i = Some t"
  shows "r\<tau> \<pi>' i = Some t"
  using assms unfolding extends_def by (cases ev) (auto split: if_splits)

text \<open>A token never RETRACTS the recorded extent.  This was missing: the three cases below pin
  \<^const>\<open>dset\<close>, \<^const>\<open>r\<Gamma>\<close> and \<^const>\<open>r\<tau>\<close> but said nothing
  about \<^const>\<open>rlength\<close>, so nothing ruled out a token that shrinks the trace and makes
  previously recorded time-points read back as empty.  It is needed for the timestamp BOUNDS to
  narrow: \<^const>\<open>upper\<close> minimises over the known timestamps at indices below
  \<^const>\<open>rlength\<close>, so a shrinking extent would let that bound grow again.\<close>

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

text \<open>A legal extension only NARROWS the admissible box, so a determined failure stays one.
  Contrapositively the guard \<open>\<not> ifail\<close> only ever gets HARDER, which is the direction
  monotonicity of the completed set needs.\<close>

lemma ifail_mono:
  assumes ext: "extends ev \<pi> \<pi>'" and f: "ifail \<pi> i j I"
  shows "ifail \<pi>' i j I"
proof -
  { assume old: "\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
        lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> \<not> mem (t - t') I"
    have "\<forall>t t'. lower \<pi>' i \<le> t \<longrightarrow> enat t \<le> upper \<pi>' i \<longrightarrow>
        lower \<pi>' j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi>' j \<longrightarrow> \<not> mem (t - t') I"
    proof (intro allI impI)
      fix t t'
      assume a: "lower \<pi>' i \<le> t" and b: "enat t \<le> upper \<pi>' i"
        and c: "lower \<pi>' j \<le> t'" and d: "enat t' \<le> upper \<pi>' j"
      have "lower \<pi> i \<le> t" using a extends_lower_mono[OF ext] by (meson order_trans)
      moreover have "enat t \<le> upper \<pi> i" using b extends_upper_mono[OF ext] by (meson order_trans)
      moreover have "lower \<pi> j \<le> t'" using c extends_lower_mono[OF ext] by (meson order_trans)
      moreover have "enat t' \<le> upper \<pi> j" using d extends_upper_mono[OF ext] by (meson order_trans)
      ultimately show "\<not> mem (t - t') I" using old by blast
    qed }
  thus ?thesis using f unfolding ifail_def by blast
qed

lemma ufail_mono:
  assumes ext: "extends ev \<pi> \<pi>'" and f: "ufail \<pi> i j I"
  shows "ufail \<pi>' i j I"
proof -
  { assume old: "\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
        lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> \<not> mem (t' - t) I"
    have "\<forall>t t'. lower \<pi>' i \<le> t \<longrightarrow> enat t \<le> upper \<pi>' i \<longrightarrow>
        lower \<pi>' j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi>' j \<longrightarrow> \<not> mem (t' - t) I"
    proof (intro allI impI)
      fix t t'
      assume a: "lower \<pi>' i \<le> t" and b: "enat t \<le> upper \<pi>' i"
        and c: "lower \<pi>' j \<le> t'" and d: "enat t' \<le> upper \<pi>' j"
      have "lower \<pi> i \<le> t" using a extends_lower_mono[OF ext] by (meson order_trans)
      moreover have "enat t \<le> upper \<pi> i" using b extends_upper_mono[OF ext] by (meson order_trans)
      moreover have "lower \<pi> j \<le> t'" using c extends_lower_mono[OF ext] by (meson order_trans)
      moreover have "enat t' \<le> upper \<pi> j" using d extends_upper_mono[OF ext] by (meson order_trans)
      ultimately show "\<not> mem (t' - t) I" using old by blast
    qed }
  thus ?thesis using f unfolding ufail_def by blast
qed

text \<open>Diagonal-aware helpers.  The windowed clauses carry the disjunction of the
  diagonal case and the bounds quantifier; the three consumers are narrowing along an
  extension, collapse at exact stamps, and collapse through an embedding.  Each
  discharges the diagonal first and defers to the bounds argument otherwise.\<close>

lemma diag_bnd_mono_past:
  assumes ext: "extends ev \<pi> \<pi>'"
    and b: "(i = j \<and> mem 0 I) \<or>
      (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
              lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I)"
  shows "(i = j \<and> mem 0 I) \<or>
      (\<forall>t t'. lower \<pi>' i \<le> t \<longrightarrow> enat t \<le> upper \<pi>' i \<longrightarrow>
              lower \<pi>' j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi>' j \<longrightarrow> mem (t - t') I)"
proof (cases "i = j \<and> mem 0 I")
  case True thus ?thesis by blast
next
  case False
  with b have old: "\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
      lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I" by blast
  have "\<forall>t t'. lower \<pi>' i \<le> t \<longrightarrow> enat t \<le> upper \<pi>' i \<longrightarrow>
      lower \<pi>' j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi>' j \<longrightarrow> mem (t - t') I"
  proof (intro allI impI)
    fix t t'
    assume a1: "lower \<pi>' i \<le> t" and a2: "enat t \<le> upper \<pi>' i"
      and a3: "lower \<pi>' j \<le> t'" and a4: "enat t' \<le> upper \<pi>' j"
    have "lower \<pi> i \<le> t" using a1 extends_lower_mono[OF ext] by (meson order_trans)
    moreover have "enat t \<le> upper \<pi> i" using a2 extends_upper_mono[OF ext] by (meson order_trans)
    moreover have "lower \<pi> j \<le> t'" using a3 extends_lower_mono[OF ext] by (meson order_trans)
    moreover have "enat t' \<le> upper \<pi> j" using a4 extends_upper_mono[OF ext] by (meson order_trans)
    ultimately show "mem (t - t') I" using old by blast
  qed
  thus ?thesis by blast
qed

lemma diag_bnd_mono_fut:
  assumes ext: "extends ev \<pi> \<pi>'"
    and b: "(i = j \<and> mem 0 I) \<or>
      (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
              lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t' - t) I)"
  shows "(i = j \<and> mem 0 I) \<or>
      (\<forall>t t'. lower \<pi>' i \<le> t \<longrightarrow> enat t \<le> upper \<pi>' i \<longrightarrow>
              lower \<pi>' j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi>' j \<longrightarrow> mem (t' - t) I)"
proof (cases "i = j \<and> mem 0 I")
  case True thus ?thesis by blast
next
  case False
  with b have old: "\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
      lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t' - t) I" by blast
  have "\<forall>t t'. lower \<pi>' i \<le> t \<longrightarrow> enat t \<le> upper \<pi>' i \<longrightarrow>
      lower \<pi>' j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi>' j \<longrightarrow> mem (t' - t) I"
  proof (intro allI impI)
    fix t t'
    assume a1: "lower \<pi>' i \<le> t" and a2: "enat t \<le> upper \<pi>' i"
      and a3: "lower \<pi>' j \<le> t'" and a4: "enat t' \<le> upper \<pi>' j"
    have "lower \<pi> i \<le> t" using a1 extends_lower_mono[OF ext] by (meson order_trans)
    moreover have "enat t \<le> upper \<pi> i" using a2 extends_upper_mono[OF ext] by (meson order_trans)
    moreover have "lower \<pi> j \<le> t'" using a3 extends_lower_mono[OF ext] by (meson order_trans)
    moreover have "enat t' \<le> upper \<pi> j" using a4 extends_upper_mono[OF ext] by (meson order_trans)
    ultimately show "mem (t' - t) I" using old by blast
  qed
  thus ?thesis by blast
qed

lemma diag_test_exact_past:
  assumes s: "r\<tau> \<pi> i = Some s" and u: "r\<tau> \<pi> j = Some u"
    and t: "itest \<pi> i j I"
  shows "mem (s - u) I"
proof (cases "i = j \<and> mem 0 I")
  case True
  hence "s = u" using s u by auto
  thus ?thesis using True by auto
next
  case False
  with t have old: "\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
      lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I"
    unfolding itest_def by blast
  thus ?thesis
    using bounds_collapse[where P = "\<lambda>x y. mem (x - y) I", OF s u] by simp
qed

lemma diag_test_exact_fut:
  assumes s: "r\<tau> \<pi> i = Some s" and u: "r\<tau> \<pi> j = Some u"
    and t: "utest \<pi> i j I"
  shows "mem (u - s) I"
proof (cases "i = j \<and> mem 0 I")
  case True
  hence "s = u" using s u by auto
  thus ?thesis using True by auto
next
  case False
  with t have old: "\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
      lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t' - t) I"
    unfolding utest_def by blast
  thus ?thesis
    using bounds_collapse[where P = "\<lambda>x y. mem (y - x) I", OF s u] by simp
qed

text \<open>Immediately: a completion claim OR a timestamp moves a completed set, and nothing else
  does.  The timestamp case is genuinely new with the window clause: a recorded timestamp can
  collapse a candidate's admissible box into a determined failure and thereby discharge a window
  obligation, so the earlier claim that only a \<^const>\<open>pCmp\<close> matters is FALSE for all four
  of \<^const>\<open>Since\<close>, \<^const>\<open>Until\<close>, \<^const>\<open>NegSince\<close> and
  \<^const>\<open>NegUntil\<close>.  A FACT still moves nothing, since it touches neither
  \<^const>\<open>dset\<close> nor the bounds.\<close>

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

lemma compl_set_mono:
  assumes "extends ev \<pi> \<pi>'"
  shows "compl_set \<pi> \<phi> \<subseteq> compl_set \<pi>' \<phi>"
proof (induct \<phi>)
  case (Pred p ts) thus ?case using extends_dset_mono[OF assms] by simp
next
  case (Equality t1 t2) thus ?case using extends_dset_mono[OF assms] by simp
next
  case (Prev I \<beta>) thus ?case by auto
next
  case (Next I \<beta>) thus ?case by auto
next
  case (Since \<alpha> I \<beta>)
  text \<open>The window obligation SHRINKS along an extension, because the guard it is stated on
    only gets harder: a candidate determined to fail at \<open>\<pi>\<close> is still determined to
    fail at \<open>\<pi>'\<close>.  So every obligation live at \<open>\<pi>'\<close> was already live at
    \<open>\<pi>\<close> and has been discharged there.\<close>
  show ?case
  proof
    fix i assume i: "i \<in> compl_set \<pi> (Since \<alpha> I \<beta>)"
    have anch: "i \<in> compl_set \<pi>' \<alpha> \<union> compl_set \<pi>' \<beta>" using i Since by auto
    have "j \<in> compl_set \<pi>' \<beta> \<and> (\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi>' \<alpha>)"
      if ji: "j \<le> i" and nf: "\<not> ifail \<pi>' i j I" for j
    proof -
      have "\<not> ifail \<pi> i j I" using nf ifail_mono[OF assms] by blast
      hence "j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha>)"
        using i ji by auto
      thus ?thesis using Since by auto
    qed
    thus "i \<in> compl_set \<pi>' (Since \<alpha> I \<beta>)" using anch by auto
  qed
next
  case (Until \<alpha> I \<beta>)
  text \<open>The future-facing twin, and the guard behaves identically: a candidate determined to
    fail at \<open>\<pi>\<close> is still determined to fail at \<open>\<pi>'\<close>, so every obligation
    live at \<open>\<pi>'\<close> was already live and discharged at \<open>\<pi>\<close>.  That the
    candidates now lie ABOVE \<open>i\<close> never enters: monotonicity reads only the guard, not the
    direction of the window.\<close>
  show ?case
  proof
    fix i assume i: "i \<in> compl_set \<pi> (Until \<alpha> I \<beta>)"
    have anch: "i \<in> compl_set \<pi>' \<alpha> \<union> compl_set \<pi>' \<beta>" using i Until by auto
    have "j \<in> compl_set \<pi>' \<beta> \<and> (\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi>' \<alpha>)"
      if ji: "i \<le> j" and nf: "\<not> ufail \<pi>' i j I" for j
    proof -
      have "\<not> ufail \<pi> i j I" using nf ufail_mono[OF assms] by blast
      hence "j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> \<alpha>)"
        using i ji by auto
      thus ?thesis using Until by auto
    qed
    thus "i \<in> compl_set \<pi>' (Until \<alpha> I \<beta>)" using anch by auto
  qed
next
  case (NegSince \<alpha> I \<beta>)
  text \<open>The clause is the \<^const>\<open>Since\<close> one with the constructor renamed, and so is
    the argument: monotonicity reads only the GUARD and the children's completed sets, never the
    polarity with which the window conjunct enters \<^const>\<open>ooomon\<close>.\<close>
  show ?case
  proof
    fix i assume i: "i \<in> compl_set \<pi> (NegSince \<alpha> I \<beta>)"
    have anch: "i \<in> compl_set \<pi>' \<alpha> \<union> compl_set \<pi>' \<beta>" using i NegSince by auto
    have "j \<in> compl_set \<pi>' \<beta> \<and> (\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi>' \<alpha>)"
      if ji: "j \<le> i" and nf: "\<not> ifail \<pi>' i j I" for j
    proof -
      have "\<not> ifail \<pi> i j I" using nf ifail_mono[OF assms] by blast
      hence "j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha>)"
        using i ji by auto
      thus ?thesis using NegSince by auto
    qed
    thus "i \<in> compl_set \<pi>' (NegSince \<alpha> I \<beta>)" using anch by auto
  qed
next
  case (NegUntil \<alpha> I \<beta>)
  text \<open>And the future-facing twin, on \<^const>\<open>ufail\<close>.\<close>
  show ?case
  proof
    fix i assume i: "i \<in> compl_set \<pi> (NegUntil \<alpha> I \<beta>)"
    have anch: "i \<in> compl_set \<pi>' \<alpha> \<union> compl_set \<pi>' \<beta>" using i NegUntil by auto
    have "j \<in> compl_set \<pi>' \<beta> \<and> (\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi>' \<alpha>)"
      if ji: "i \<le> j" and nf: "\<not> ufail \<pi>' i j I" for j
    proof -
      have "\<not> ufail \<pi> i j I" using nf ufail_mono[OF assms] by blast
      hence "j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> \<alpha>)"
        using i ji by auto
      thus ?thesis using NegUntil by auto
    qed
    thus "i \<in> compl_set \<pi>' (NegUntil \<alpha> I \<beta>)" using anch by auto
  qed
qed auto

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
  from m obtain j where ji: "j \<le> i" and it': "itest \<pi>' i j I"
    and mb': "ooomon \<pi>' v j \<beta>" and ma': "\<forall>k \<in> {j <.. i}. ooomon \<pi>' v k \<alpha>"
    unfolding ooomon_Since_itest by blast
  have nf: "\<not> ifail \<pi> i j I"
  proof
    assume "ifail \<pi> i j I"
    hence f': "ifail \<pi>' i j I" by (rule ifail_mono[OF ext])
    show False by (rule itest_ifail_False[OF it' f'])
  qed
  from ic ji nf have jb: "j \<in> compl_set \<pi> \<beta>"
    and ka: "\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha>" by auto
  have mb: "ooomon \<pi> v j \<beta>" by (rule cvb[OF jb mb'])
  have ma: "\<forall>k \<in> {j <.. i}. ooomon \<pi> v k \<alpha>" using ka ma' cva by blast
  have "i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta>" using ic by simp
  hence di: "i \<in> dset \<pi>" using compl_set_subset_dset by blast
  obtain s where s: "r\<tau> \<pi> i = Some s" using di dset_complete_has_ts by fastforce
  obtain u where u: "r\<tau> \<pi> j = Some u"
    using jb compl_set_subset_dset dset_complete_has_ts by fastforce
  have s': "r\<tau> \<pi>' i = Some s" and u': "r\<tau> \<pi>' j = Some u"
    using extends_r\<tau>_mono[OF ext] s u by auto
  have mm: "mem (s - u) I" by (rule diag_test_exact_past[OF s' u' it'])
  have it: "itest \<pi> i j I"
    using bounds_collapse[where P = "\<lambda>x y. mem (x - y) I", OF s u] mm
    unfolding itest_def by simp
  show ?thesis unfolding ooomon_Since_itest using ji it mb ma by blast
qed

text \<open>The same extraction at \<^const>\<open>Until\<close>.  Nothing in the argument cares that the
  witness now lies ABOVE the time-point: the window obligation still fires at it, the anchor still
  pins the time-point's own timestamp, and the bounds still collapse on both traces.  Only the
  direction of the subtraction changes, and it changes inside
  \<^const>\<open>utest\<close> rather than in the shape of the proof.\<close>

lemma ooomon_Until_frozen:
  assumes ext: "extends ev \<pi> \<pi>'"
      and ic: "i \<in> compl_set \<pi> (Until \<alpha> I \<beta>)"
      and cva: "\<And>w k. k \<in> compl_set \<pi> \<alpha> \<Longrightarrow> ooomon \<pi>' w k \<alpha> \<Longrightarrow> ooomon \<pi> w k \<alpha>"
      and cvb: "\<And>w k. k \<in> compl_set \<pi> \<beta> \<Longrightarrow> ooomon \<pi>' w k \<beta> \<Longrightarrow> ooomon \<pi> w k \<beta>"
      and m: "ooomon \<pi>' v i (Until \<alpha> I \<beta>)"
  shows "ooomon \<pi> v i (Until \<alpha> I \<beta>)"
proof -
  from m obtain j where ji: "i \<le> j" and it': "utest \<pi>' i j I"
    and mb': "ooomon \<pi>' v j \<beta>" and ma': "\<forall>k \<in> {i ..< j}. ooomon \<pi>' v k \<alpha>"
    unfolding ooomon_Until_utest by blast
  have nf: "\<not> ufail \<pi> i j I"
  proof
    assume "ufail \<pi> i j I"
    hence f': "ufail \<pi>' i j I" by (rule ufail_mono[OF ext])
    show False by (rule utest_ufail_False[OF it' f'])
  qed
  from ic ji nf have jb: "j \<in> compl_set \<pi> \<beta>"
    and ka: "\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> \<alpha>" by auto
  have mb: "ooomon \<pi> v j \<beta>" by (rule cvb[OF jb mb'])
  have ma: "\<forall>k \<in> {i ..< j}. ooomon \<pi> v k \<alpha>" using ka ma' cva by blast
  have "i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta>" using ic by simp
  hence di: "i \<in> dset \<pi>" using compl_set_subset_dset by blast
  obtain s where s: "r\<tau> \<pi> i = Some s" using di dset_complete_has_ts by fastforce
  obtain u where u: "r\<tau> \<pi> j = Some u"
    using jb compl_set_subset_dset dset_complete_has_ts by fastforce
  have s': "r\<tau> \<pi>' i = Some s" and u': "r\<tau> \<pi>' j = Some u"
    using extends_r\<tau>_mono[OF ext] s u by auto
  have mm: "mem (u - s) I" by (rule diag_test_exact_fut[OF s' u' it'])
  have it: "utest \<pi> i j I"
    using bounds_collapse[where P = "\<lambda>x y. mem (y - x) I", OF s u] mm
    unfolding utest_def by simp
  show ?thesis unfolding ooomon_Until_utest using ji it mb ma by blast
qed

text \<open>The same extraction for the negated pair, and its hypothesis signature is
  \<^bold>\<open>not\<close> the one above.  The window conjunct is now ANTITONE, and preserving
  \<open>\<not> ooomon\<close> BACKWARDS along the extension is the contrapositive of FORWARD
  monotonicity, which needs no completion licence at all.  So the negated child is taken with
  \<open>mva\<close>, the ungated forward hypothesis, while the positive child keeps the gated converse
  \<open>cvb\<close>.  Both are conjuncts of the single conjoined induction of
  \<open>ooomon_mono_rev\<close>, so the crossing costs that induction nothing.

  One detail is worth naming because it is easy to get backwards: the gate
  \<open>k \<in> compl_set \<pi> \<alpha>\<close> in the CONCLUSION comes from \<open>ka\<close>, the window
  obligation read at the SMALL trace, and never from the verdict at \<open>\<pi>'\<close>, whose own
  membership conjunct is at \<open>\<pi>'\<close> and is discarded.  That is why no
  \<open>compl_set_mono\<close> appears here, unlike in the forward half.\<close>

lemma ooomon_NegSince_frozen:
  assumes ext: "extends ev \<pi> \<pi>'"
      and ic: "i \<in> compl_set \<pi> (NegSince \<alpha> I \<beta>)"
      and mva: "\<And>w k. ooomon \<pi> w k \<alpha> \<Longrightarrow> ooomon \<pi>' w k \<alpha>"
      and cvb: "\<And>w k. k \<in> compl_set \<pi> \<beta> \<Longrightarrow> ooomon \<pi>' w k \<beta> \<Longrightarrow> ooomon \<pi> w k \<beta>"
      and m: "ooomon \<pi>' v i (NegSince \<alpha> I \<beta>)"
  shows "ooomon \<pi> v i (NegSince \<alpha> I \<beta>)"
proof -
  from m obtain j where ji: "j \<le> i" and it': "itest \<pi>' i j I"
    and mb': "ooomon \<pi>' v j \<beta>"
    and ma': "\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi>' \<alpha> \<and> \<not> ooomon \<pi>' v k \<alpha>"
    unfolding ooomon_NegSince_itest by blast
  have nf: "\<not> ifail \<pi> i j I"
  proof
    assume "ifail \<pi> i j I"
    hence f': "ifail \<pi>' i j I" by (rule ifail_mono[OF ext])
    show False by (rule itest_ifail_False[OF it' f'])
  qed
  from ic ji nf have jb: "j \<in> compl_set \<pi> \<beta>"
    and ka: "\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha>" by auto
  have mb: "ooomon \<pi> v j \<beta>" by (rule cvb[OF jb mb'])
  have ma: "\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha> \<and> \<not> ooomon \<pi> v k \<alpha>"
  proof
    fix k assume kw: "k \<in> {j <.. i}"
    have g: "k \<in> compl_set \<pi> \<alpha>" using ka kw by blast
    have n': "\<not> ooomon \<pi>' v k \<alpha>" using ma' kw by blast
    have n: "\<not> ooomon \<pi> v k \<alpha>" using mva n' by blast
    show "k \<in> compl_set \<pi> \<alpha> \<and> \<not> ooomon \<pi> v k \<alpha>" using g n by blast
  qed
  have "i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta>" using ic by simp
  hence di: "i \<in> dset \<pi>" using compl_set_subset_dset by blast
  obtain s where s: "r\<tau> \<pi> i = Some s" using di dset_complete_has_ts by fastforce
  obtain u where u: "r\<tau> \<pi> j = Some u"
    using jb compl_set_subset_dset dset_complete_has_ts by fastforce
  have s': "r\<tau> \<pi>' i = Some s" and u': "r\<tau> \<pi>' j = Some u"
    using extends_r\<tau>_mono[OF ext] s u by auto
  have mm: "mem (s - u) I" by (rule diag_test_exact_past[OF s' u' it'])
  have it: "itest \<pi> i j I"
    using bounds_collapse[where P = "\<lambda>x y. mem (x - y) I", OF s u] mm
    unfolding itest_def by simp
  show ?thesis unfolding ooomon_NegSince_itest using ji it mb ma by blast
qed

lemma ooomon_NegUntil_frozen:
  assumes ext: "extends ev \<pi> \<pi>'"
      and ic: "i \<in> compl_set \<pi> (NegUntil \<alpha> I \<beta>)"
      and mva: "\<And>w k. ooomon \<pi> w k \<alpha> \<Longrightarrow> ooomon \<pi>' w k \<alpha>"
      and cvb: "\<And>w k. k \<in> compl_set \<pi> \<beta> \<Longrightarrow> ooomon \<pi>' w k \<beta> \<Longrightarrow> ooomon \<pi> w k \<beta>"
      and m: "ooomon \<pi>' v i (NegUntil \<alpha> I \<beta>)"
  shows "ooomon \<pi> v i (NegUntil \<alpha> I \<beta>)"
proof -
  from m obtain j where ji: "i \<le> j" and it': "utest \<pi>' i j I"
    and mb': "ooomon \<pi>' v j \<beta>"
    and ma': "\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi>' \<alpha> \<and> \<not> ooomon \<pi>' v k \<alpha>"
    unfolding ooomon_NegUntil_utest by blast
  have nf: "\<not> ufail \<pi> i j I"
  proof
    assume "ufail \<pi> i j I"
    hence f': "ufail \<pi>' i j I" by (rule ufail_mono[OF ext])
    show False by (rule utest_ufail_False[OF it' f'])
  qed
  from ic ji nf have jb: "j \<in> compl_set \<pi> \<beta>"
    and ka: "\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> \<alpha>" by auto
  have mb: "ooomon \<pi> v j \<beta>" by (rule cvb[OF jb mb'])
  have ma: "\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> \<alpha> \<and> \<not> ooomon \<pi> v k \<alpha>"
  proof
    fix k assume kw: "k \<in> {i ..< j}"
    have g: "k \<in> compl_set \<pi> \<alpha>" using ka kw by blast
    have n': "\<not> ooomon \<pi>' v k \<alpha>" using ma' kw by blast
    have n: "\<not> ooomon \<pi> v k \<alpha>" using mva n' by blast
    show "k \<in> compl_set \<pi> \<alpha> \<and> \<not> ooomon \<pi> v k \<alpha>" using g n by blast
  qed
  have "i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta>" using ic by simp
  hence di: "i \<in> dset \<pi>" using compl_set_subset_dset by blast
  obtain s where s: "r\<tau> \<pi> i = Some s" using di dset_complete_has_ts by fastforce
  obtain u where u: "r\<tau> \<pi> j = Some u"
    using jb compl_set_subset_dset dset_complete_has_ts by fastforce
  have s': "r\<tau> \<pi>' i = Some s" and u': "r\<tau> \<pi>' j = Some u"
    using extends_r\<tau>_mono[OF ext] s u by auto
  have mm: "mem (u - s) I" by (rule diag_test_exact_fut[OF s' u' it'])
  have it: "utest \<pi> i j I"
    using bounds_collapse[where P = "\<lambda>x y. mem (y - x) I", OF s u] mm
    unfolding utest_def by simp
  show ?thesis unfolding ooomon_NegUntil_utest using ji it mb ma by blast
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
  text \<open>FORWARD: the bounds only ever NARROW as the trace grows, so a condition that held for
    every timestamp still admissible at \<open>\<pi>\<close> holds a fortiori for the fewer still
    admissible at \<open>\<pi>'\<close>.  This is the whole content of \<open>extends_lower_mono\<close> and
    \<open>extends_upper_mono\<close>, and it is why the bounds form is monotone at all.

    CONVERSE: narrowing is not reversible in general, so this half genuinely needs the completed
    set.  It says both time-points are known already at \<open>\<pi>\<close>, and there the bounds are
    pinched to a point at BOTH traces -- so the two conditions are the same single instance of the
    test and the implication runs backwards too.\<close>
  show ?case
  proof (intro conjI impI)
    assume m: "ooomon \<pi> v i (Prev I \<beta>)"
    then obtain j where ij: "i = Suc j" by (cases i) auto
    from m[unfolded ij] have bnd: "\<forall>t t'. lower \<pi> (Suc j) \<le> t \<longrightarrow>
        enat t \<le> upper \<pi> (Suc j) \<longrightarrow> lower \<pi> j \<le> t' \<longrightarrow>
        enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I"
      and mb: "ooomon \<pi> v j \<beta>" by auto
    have narrow: "\<forall>t t'. lower \<pi>' (Suc j) \<le> t \<longrightarrow> enat t \<le> upper \<pi>' (Suc j) \<longrightarrow>
        lower \<pi>' j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi>' j \<longrightarrow> mem (t - t') I"
    proof (intro allI impI)
      fix t t'
      assume a: "lower \<pi>' (Suc j) \<le> t" and b: "enat t \<le> upper \<pi>' (Suc j)"
        and c: "lower \<pi>' j \<le> t'" and d: "enat t' \<le> upper \<pi>' j"
      have "lower \<pi> (Suc j) \<le> t" using a extends_lower_mono[OF ext] by (meson order_trans)
      moreover have "enat t \<le> upper \<pi> (Suc j)"
        using b extends_upper_mono[OF ext] by (meson order_trans)
      moreover have "lower \<pi> j \<le> t'" using c extends_lower_mono[OF ext] by (meson order_trans)
      moreover have "enat t' \<le> upper \<pi> j"
        using d extends_upper_mono[OF ext] by (meson order_trans)
      ultimately show "mem (t - t') I" using bnd by blast
    qed
    have "ooomon \<pi>' v j \<beta>" using Prev mb by blast
    thus "ooomon \<pi>' v i (Prev I \<beta>)" unfolding ij using narrow by auto
  next
    assume ic: "i \<in> compl_set \<pi> (Prev I \<beta>)" and m: "ooomon \<pi>' v i (Prev I \<beta>)"
    then obtain j where ij: "i = Suc j" by (cases i) auto
    from ic ij have ci: "i \<in> compl_set \<pi> \<beta>" and cb: "j \<in> compl_set \<pi> \<beta>" by auto
    have di: "i \<in> dset \<pi>" and dj: "j \<in> dset \<pi>"
      using ci cb compl_set_subset_dset by blast+
    obtain s where s: "r\<tau> \<pi> (Suc j) = Some s"
      using di[unfolded ij] dset_complete_has_ts by fastforce
    obtain u where u: "r\<tau> \<pi> j = Some u" using dj dset_complete_has_ts by fastforce
    have s': "r\<tau> \<pi>' (Suc j) = Some s" and u': "r\<tau> \<pi>' j = Some u"
      using extends_r\<tau>_mono[OF ext] s u by auto
    from m[unfolded ij] have bnd': "\<forall>t t'. lower \<pi>' (Suc j) \<le> t \<longrightarrow>
        enat t \<le> upper \<pi>' (Suc j) \<longrightarrow> lower \<pi>' j \<le> t' \<longrightarrow>
        enat t' \<le> upper \<pi>' j \<longrightarrow> mem (t - t') I"
      and mb: "ooomon \<pi>' v j \<beta>" by auto
    have mm: "mem (s - u) I"
      using bnd' bounds_collapse[where P = "\<lambda>x y. mem (x - y) I", OF s' u'] by simp
    have bnd: "\<forall>t t'. lower \<pi> (Suc j) \<le> t \<longrightarrow> enat t \<le> upper \<pi> (Suc j) \<longrightarrow>
        lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I"
      using bounds_collapse[where P = "\<lambda>x y. mem (x - y) I", OF s u] mm by simp
    have "ooomon \<pi> v j \<beta>" using Prev cb mb by blast
    thus "ooomon \<pi> v i (Prev I \<beta>)" unfolding ij using bnd by auto
  qed
next
  case (Next I \<beta>)
  show ?case
  proof (intro conjI impI)
    assume m: "ooomon \<pi> v i (Next I \<beta>)"
    from m have bnd: "\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
        lower \<pi> (Suc i) \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> (Suc i) \<longrightarrow> mem (t' - t) I"
      and mb: "ooomon \<pi> v (Suc i) \<beta>" by auto
    have narrow: "\<forall>t t'. lower \<pi>' i \<le> t \<longrightarrow> enat t \<le> upper \<pi>' i \<longrightarrow>
        lower \<pi>' (Suc i) \<le> t' \<longrightarrow> enat t' \<le> upper \<pi>' (Suc i) \<longrightarrow> mem (t' - t) I"
    proof (intro allI impI)
      fix t t'
      assume a: "lower \<pi>' i \<le> t" and b: "enat t \<le> upper \<pi>' i"
        and c: "lower \<pi>' (Suc i) \<le> t'" and d: "enat t' \<le> upper \<pi>' (Suc i)"
      have "lower \<pi> i \<le> t" using a extends_lower_mono[OF ext] by (meson order_trans)
      moreover have "enat t \<le> upper \<pi> i" using b extends_upper_mono[OF ext]
        by (meson order_trans)
      moreover have "lower \<pi> (Suc i) \<le> t'"
        using c extends_lower_mono[OF ext] by (meson order_trans)
      moreover have "enat t' \<le> upper \<pi> (Suc i)"
        using d extends_upper_mono[OF ext] by (meson order_trans)
      ultimately show "mem (t' - t) I" using bnd by blast
    qed
    have "ooomon \<pi>' v (Suc i) \<beta>" using Next mb by blast
    thus "ooomon \<pi>' v i (Next I \<beta>)" using narrow by auto
  next
    assume ic: "i \<in> compl_set \<pi> (Next I \<beta>)" and m: "ooomon \<pi>' v i (Next I \<beta>)"
    from ic have ci: "i \<in> compl_set \<pi> \<beta>" and cb: "Suc i \<in> compl_set \<pi> \<beta>" by auto
    have di: "i \<in> dset \<pi>" and dj: "Suc i \<in> dset \<pi>"
      using ci cb compl_set_subset_dset by blast+
    obtain s where s: "r\<tau> \<pi> i = Some s" using di dset_complete_has_ts by fastforce
    obtain u where u: "r\<tau> \<pi> (Suc i) = Some u" using dj dset_complete_has_ts by fastforce
    have s': "r\<tau> \<pi>' i = Some s" and u': "r\<tau> \<pi>' (Suc i) = Some u"
      using extends_r\<tau>_mono[OF ext] s u by auto
    from m have bnd': "\<forall>t t'. lower \<pi>' i \<le> t \<longrightarrow> enat t \<le> upper \<pi>' i \<longrightarrow>
        lower \<pi>' (Suc i) \<le> t' \<longrightarrow> enat t' \<le> upper \<pi>' (Suc i) \<longrightarrow> mem (t' - t) I"
      and mb: "ooomon \<pi>' v (Suc i) \<beta>" by auto
    have mm: "mem (u - s) I"
      using bnd' bounds_collapse[where P = "\<lambda>x y. mem (y - x) I", OF s' u'] by simp
    have bnd: "\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
        lower \<pi> (Suc i) \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> (Suc i) \<longrightarrow> mem (t' - t) I"
      using bounds_collapse[where P = "\<lambda>x y. mem (y - x) I", OF s u] mm by simp
    have "ooomon \<pi> v (Suc i) \<beta>" using Next cb mb by blast
    thus "ooomon \<pi> v i (Next I \<beta>)" using bnd by auto
  qed
next
  case (Since a I b)
  text \<open>Every conjunct of \<^const>\<open>Since\<close> is POSITIVE, so unlike
    \<^const>\<open>AntiJoin\<close> nothing here needs a completion licence: the forward induction
    hypothesis carries \<open>b\<close> at the witness and \<open>a\<close> at each window point directly.
    Only the interval test needs an argument, and it is the same one as
    \<^const>\<open>Prev\<close>: the bounds NARROW, so a condition holding for every admissible pair at
    \<open>\<pi>\<close> holds for the fewer that survive at \<open>\<pi>'\<close>.

    The converse half is no longer vacuous: it is \<open>ooomon_Since_frozen\<close> above, whose two
    assumptions \<open>cva\<close>/\<open>cvb\<close> are exactly the CONVERSE conjuncts of the two induction
    hypotheses, repackaged.  Note that \<open>arbitrary: v i\<close> on the induction is what makes the
    repackaging possible: the frozen lemma applies the hypotheses at time-points other than
    \<open>i\<close>.\<close>
  show ?case
  proof (intro conjI impI)
    assume m: "ooomon \<pi> v i (Since a I b)"
    then obtain j where ji: "j \<le> i"
      and bnd: "(i = j \<and> mem 0 I) \<or>
        (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
                 lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I)"
      and mb: "ooomon \<pi> v j b" and ma: "\<forall>k \<in> {j <.. i}. ooomon \<pi> v k a" by auto
    have narrow: "(i = j \<and> mem 0 I) \<or>
        (\<forall>t t'. lower \<pi>' i \<le> t \<longrightarrow> enat t \<le> upper \<pi>' i \<longrightarrow>
                 lower \<pi>' j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi>' j \<longrightarrow> mem (t - t') I)"
      by (rule diag_bnd_mono_past[OF ext bnd])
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
  text \<open>The future-facing twin of the case above, and it is the same argument
    read in the other direction: the witness is now ABOVE \<open>i\<close> and the window is
    \<open>{i ..< j}\<close> rather than \<open>{j <.. i}\<close>, but every conjunct is still POSITIVE, so
    the forward induction hypotheses carry \<open>b\<close> at the witness and \<open>a\<close> at each
    window point with no completion licence anywhere.  Only the interval test needs an argument, and
    it is bounds-narrowing again, unchanged except that the difference is taken the other way
    round.

    The converse half is no longer vacuous either: it is \<open>ooomon_Until_frozen\<close> above, whose
    two assumptions \<open>cva\<close>/\<open>cvb\<close> are exactly the CONVERSE conjuncts of the two
    induction hypotheses, repackaged.  As at \<^const>\<open>Since\<close>, \<open>arbitrary: v i\<close> on
    the induction is what makes the repackaging possible: the frozen lemma applies the hypotheses at
    time-points other than \<open>i\<close>, here at the witness above it and across the window below
    that.\<close>
  show ?case
  proof (intro conjI impI)
    assume m: "ooomon \<pi> v i (Until a I b)"
    then obtain j where ij: "i \<le> j"
      and bnd: "(i = j \<and> mem 0 I) \<or>
        (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
                 lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t' - t) I)"
      and mb: "ooomon \<pi> v j b" and ma: "\<forall>k \<in> {i ..< j}. ooomon \<pi> v k a" by auto
    have narrow: "(i = j \<and> mem 0 I) \<or>
        (\<forall>t t'. lower \<pi>' i \<le> t \<longrightarrow> enat t \<le> upper \<pi>' i \<longrightarrow>
                 lower \<pi>' j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi>' j \<longrightarrow> mem (t' - t) I)"
      by (rule diag_bnd_mono_fut[OF ext bnd])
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
  text \<open>The payoff case.  The negative conjunct is ANTITONE, so it is saved exactly as in
    \<^const>\<open>AntiJoin\<close>: the verdict carries its own licence \<open>k \<in> compl_set\<close> at
    every window point, the CONVERSE induction hypothesis applies under that licence, and the licence
    itself survives by \<open>compl_set_mono\<close>.  The interval conjunct narrows as for
    \<^const>\<open>Since\<close>.

    The converse half is \<open>ooomon_NegSince_frozen\<close>, and its hypotheses CROSS relative to
    \<^const>\<open>Since\<close>: the negated child is taken with the FORWARD conjunct of its
    induction hypothesis, used contrapositively, and only the positive child keeps the gated
    converse.  Both conjuncts are available for both children out of the same conjoined
    induction.\<close>
  show ?case
  proof (intro conjI impI)
    assume m: "ooomon \<pi> v i (NegSince a I b)"
    then obtain j where ji: "j \<le> i"
      and bnd: "(i = j \<and> mem 0 I) \<or>
        (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
                 lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I)"
      and mb: "ooomon \<pi> v j b"
      and ma: "\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> a \<and> \<not> ooomon \<pi> v k a" by auto
    have narrow: "(i = j \<and> mem 0 I) \<or>
        (\<forall>t t'. lower \<pi>' i \<le> t \<longrightarrow> enat t \<le> upper \<pi>' i \<longrightarrow>
                 lower \<pi>' j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi>' j \<longrightarrow> mem (t - t') I)"
      by (rule diag_bnd_mono_past[OF ext bnd])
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
  text \<open>The payoff case.  The negative conjunct is ANTITONE, so it is saved exactly as in
    \<^const>\<open>AntiJoin\<close>: the verdict carries its own licence \<open>k \<in> compl_set\<close> at
    every window point, the CONVERSE induction hypothesis applies under that licence, and the licence
    itself survives by \<open>compl_set_mono\<close>.  The interval conjunct narrows as for
    \<^const>\<open>Until\<close>.

    The converse half is \<open>ooomon_NegUntil_frozen\<close>, with the same crossed hypotheses as at
    \<^const>\<open>NegSince\<close>: FORWARD for the negated child, gated converse for the positive
    one.\<close>
  show ?case
  proof (intro conjI impI)
    assume m: "ooomon \<pi> v i (NegUntil a I b)"
    then obtain j where ji: "i \<le> j"
      and bnd: "(i = j \<and> mem 0 I) \<or>
        (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
                 lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t' - t) I)"
      and mb: "ooomon \<pi> v j b"
      and ma: "\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> a \<and> \<not> ooomon \<pi> v k a" by auto
    have narrow: "(i = j \<and> mem 0 I) \<or>
        (\<forall>t t'. lower \<pi>' i \<le> t \<longrightarrow> enat t \<le> upper \<pi>' i \<longrightarrow>
                 lower \<pi>' j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi>' j \<longrightarrow> mem (t' - t) I)"
      by (rule diag_bnd_mono_fut[OF ext bnd])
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

text \<open>What makes a batch-of-steps statement possible: the three obligations telescope.  The verdict
  and completion halves are deltas, so consecutive deltas concatenate; legality threads the
  announced set, which is why \<^const>\<open>valid_outputs\<close> carries \<open>D\<close> as a parameter rather
  than fixing it.  Pure algebra of the obligation, so it belongs beside the obligation and not in
  any operator.\<close>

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
    case (oCmp lo hi)
    from Cons.prems(1) oCmp have le: "lo \<le> hi" and dj: "{lo ..< hi} \<inter> D = {}"
      and rest: "valid_outputs (D \<union> {lo ..< hi}) n os" by simp_all
    from Cons.prems(2) oCmp
    have "valid_outputs ((D \<union> {lo ..< hi}) \<union> announced os) n os'" by (simp add: Un_assoc)
    from Cons.hyps[OF rest this] show ?thesis using le dj oCmp by simp
  qed
qed

text \<open>A chain of three sets telescopes only when it IS a chain.  The two \<open>by timeout\<close>
  markers here were pointing at an under-specified lemma rather than a slow tactic: without the
  SECOND monotonicity step the equation is false (take \<open>A = C = {}\<close>, \<open>B = {x}\<close>).\<close>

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

text \<open>The obligation is trivially met by an empty batch, which is the base case of the batch
  statement: no verdicts, no announcements, nothing to be legal about.\<close>

lemma step_ok_Nil: "step_ok \<pi> \<pi> [] \<phi>"
  unfolding step_ok_def by simp

(*  What the range specification MEANS: ooomon is sound, and complete where it claims completion.

    This is the layer that makes the range development say something about satisfaction rather
    than only about itself.  Everything above it (the operators, step_correct) is stated in terms
    of verdicts; this file is what connects verdicts to Formula.sat via ooosat.

    The range version is SIMPLER than the refined one (Progress/RefinedTruth.thy).  There the
    settledness family S is a PARAMETER and its coherence has to be assumed (coherent_rt).  Here
    compl_set is DEFINED structurally from the trace's own dset, so every coherence side
    condition is a definitional unfolding instead of a hypothesis.
*)

section \<open>Embedding a range trace in a full trace\<close>

text \<open>The range trace is a prefix-like observation of a real trace: every fact it carries is real,
  every timestamp it carries is the real one, and at a time-point it has declared COMPLETE it
  carries every fact.  The third clause is the range analogue of the refined development's
  per-fact \<open>rsettled\<close> condition: completion here is per time-point, so the condition is
  \<^const>\<open>r\<Gamma>\<close>-equality at that time-point rather than membership of a settled pair.\<close>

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

section \<open>Every range trace has a completion\<close>

text \<open>The soundness and completeness theorems below are implications over completions, and this
  section shows there is always at least one, for every range trace and with no hypothesis.  The
  witness keeps the trace's facts and gives each time-point the greatest known timestamp at or
  below it, which is its own timestamp where one is recorded; past the recorded length it adds one
  per step, so the timestamps grow without bound.  Keeping exactly the trace's facts makes both
  fact clauses of the embedding equalities, including at completed time-points.\<close>

lemma lower_mono_tp:
  assumes "j \<le> j'"
  shows "lower \<pi> j \<le> lower \<pi> j'"
proof -
  have "insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> j}))
        \<subseteq> insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> j'}))"
    using assms by (force simp: Option.these_def)
  moreover have "finite (insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> j'})))"
    by (simp add: Option.these_def)
  ultimately show ?thesis unfolding lower_def by (intro Max_mono) auto
qed

definition rwit_stamp :: "'a rtrace \<Rightarrow> nat \<Rightarrow> nat" where
  "rwit_stamp \<pi> i = lower \<pi> i + (i - rlength \<pi>)"

lemma rwit_stamp_mono: "i \<le> j \<Longrightarrow> rwit_stamp \<pi> i \<le> rwit_stamp \<pi> j"
  unfolding rwit_stamp_def using lower_mono_tp[of i j \<pi>] by (intro add_mono) auto

lemma rwit_stamp_unbounded: "\<exists>i. x < rwit_stamp \<pi> i"
  by (rule exI[of _ "rlength \<pi> + Suc x"]) (simp add: rwit_stamp_def)

lift_definition rwit :: "'a rtrace \<Rightarrow> 'a trace" is
  "\<lambda>\<pi>. smap (\<lambda>i. (r\<Gamma> \<pi> i, rwit_stamp \<pi> i)) nats"
  by (simp add: ssorted_iff_mono sincreasing_def stream.map_comp o_def
      rwit_stamp_mono rwit_stamp_unbounded)

lemma \<Gamma>_rwit [simp]: "\<Gamma> (rwit \<pi>) i = r\<Gamma> \<pi> i"
  by transfer simp

lemma \<tau>_rwit [simp]: "\<tau> (rwit \<pi>) i = rwit_stamp \<pi> i"
  by transfer simp

lemma rembed_rwit: "rembed \<pi> (rwit \<pi>)"
  unfolding rembed_def
  by (auto split: option.splits simp: rwit_stamp_def lower_eq_known
        intro: less_imp_le[OF r\<tau>_rlength])

theorem rembed_exists: "\<exists>\<sigma>. rembed \<pi> \<sigma>"
  using rembed_rwit by blast

section \<open>The real timestamp lies inside the recorded bounds\<close>

text \<open>Transferred from the refined development: the proofs read
  only the \<^const>\<open>r\<tau>\<close> clause of \<^const>\<open>rembed\<close>, which this one has
  identically.  These bridge the operator's bounds test to the specification, and they hold with no
  side condition at all: the concrete timestamp always lies inside the recorded bounds, whether or
  not the trace has recorded it yet.  That is what makes the SOUNDNESS half of the
  \<^const>\<open>Prev\<close> and \<^const>\<open>Next\<close> cases below go through without knowing any
  timestamp.  The converse direction needs the bounds to pinch, which is a different fact and lives
  with the trace itself (\<open>bounds_collapse\<close>, Base).\<close>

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

text \<open>The diagonal-aware collapse THROUGH the embedding: the concrete timestamps
  are an admissible pair, and on the diagonal the delay is 0 outright.\<close>

lemma diag_bnd_emb_past:
  assumes emb: "rembed \<pi> \<sigma>"
    and b: "(i = j \<and> mem 0 I) \<or>
      (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
              lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I)"
  shows "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I"
proof (cases "i = j \<and> mem 0 I")
  case True thus ?thesis by auto
next
  case False
  with b have old: "\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
      lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I" by blast
  show ?thesis using old rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by blast
qed

lemma diag_bnd_emb_fut:
  assumes emb: "rembed \<pi> \<sigma>"
    and b: "(i = j \<and> mem 0 I) \<or>
      (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
              lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t' - t) I)"
  shows "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I"
proof (cases "i = j \<and> mem 0 I")
  case True thus ?thesis by auto
next
  case False
  with b have old: "\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
      lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t' - t) I" by blast
  show ?thesis using old rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by blast
qed

lemma diag_fail_emb_past:
  assumes emb: "rembed \<pi> \<sigma>" and f: "ifail \<pi> i j I"
  shows "\<not> mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I"
proof -
  from f consider (diag) "i = j" "\<not> mem 0 I"
    | (bnd) "\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
        lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> \<not> mem (t - t') I"
    unfolding ifail_def by blast
  thus ?thesis
  proof cases
    case diag thus ?thesis by simp
  next
    case bnd thus ?thesis
      using rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by blast
  qed
qed

lemma diag_fail_emb_fut:
  assumes emb: "rembed \<pi> \<sigma>" and f: "ufail \<pi> i j I"
  shows "\<not> mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I"
proof -
  from f consider (diag) "i = j" "\<not> mem 0 I"
    | (bnd) "\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
        lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> \<not> mem (t' - t) I"
    unfolding ufail_def by blast
  thus ?thesis
  proof cases
    case diag thus ?thesis by simp
  next
    case bnd thus ?thesis
      using rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by blast
  qed
qed

text \<open>And where the trace records a timestamp the bounds PINCH to it, which is what will make the
  completeness half go through: at a completed time-point the bounds test and the exact test agree.\<close>



section \<open>Agreement between a partial environment and a valuation list\<close>

text \<open>\<^const>\<open>ooomon\<close> works with a partial map, \<^const>\<open>ooosat\<close> with a list; the two meet on the
  free variables of the formula.  Same definition as the refined development, restated here so this
  theory does not depend on it.\<close>

definition env_agree :: "nat set \<Rightarrow> (nat \<rightharpoonup> event_data) \<Rightarrow> event_data list \<Rightarrow> bool" where
  "env_agree X m v \<longleftrightarrow> (\<forall>x \<in> X. v ! x = the (m x))"


lemma eval_trm_env_agree:
  "env_agree (Formula.fv_trm t) m v \<Longrightarrow> eval_trm m t = Formula.eval_trm v t"
  unfolding env_agree_def by (induct t) auto

lemma env_agree_Exists:
  "env_agree (FV_tra (Exists \<alpha>)) m v \<Longrightarrow> env_agree (FV_tra \<alpha>) (case_nat (Some z) m) (z # v)"
  unfolding env_agree_def by (auto simp: fvi_Suc split: nat.splits)

section \<open>The range specification is sound, and complete where it claims completion\<close>

text \<open>One induction proving both halves, because they are mutually dependent: soundness at
  \<^const>\<open>AntiJoin\<close> needs the NEGATIVE conjunct to be trustworthy, which is completeness of the
  right child at a time-point that child has completed.  That is precisely the gated form of the
  second half, and it is why the two cannot be separated.

  Both halves hold for the WHOLE datatype, temporal constructors included.  Soundness is real
  everywhere.  Completeness is real at \<^const>\<open>Since\<close> and at \<^const>\<open>Until\<close>,
  where the window clause is what supplies the two things the argument needs and cannot get anywhere
  else: the witness delivered by the \<^const>\<open>ooosat\<close> satisfaction is not a determined
  failure -- the concrete timestamps lie inside the recorded bounds -- so the window obligation
  fires there and hands over both the child's completion licence at the witness and the anchor's
  licence at \<open>i\<close>.  It is real at \<^const>\<open>NegSince\<close> and
  \<^const>\<open>NegUntil\<close> too, on the identical window clause, with the hypothesis split
  CROSSED: the negated child is consumed through the SOUNDNESS half, contrapositively, and only the
  positive child through the gated completeness half.  Both halves are available for both children
  out of this one induction, which is the second reason the two cannot be separated.\<close>

theorem ooomon_sound_complete:
  assumes emb: "rembed \<pi> \<sigma>"
  shows "(\<forall>m v i. env_agree (FV_tra \<alpha>) m v \<longrightarrow> ooomon \<pi> m i \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha>) \<and>
         (\<forall>m v i. env_agree (FV_tra \<alpha>) m v \<longrightarrow> i \<in> compl_set \<pi> \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha> \<longrightarrow>
                  ooomon \<pi> m i \<alpha>)"
proof (induct \<alpha>)
  case (Pred r ts)
  have eq: "map (eval_trm m) ts = map (Formula.eval_trm v) ts"
    if "env_agree (FV_tra (Pred r ts)) m v" for m v
    using that by (intro map_cong[OF refl] eval_trm_env_agree) (force simp: env_agree_def)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Pred r ts)) m v"
      and ooomon: "ooomon \<pi> m i (Pred r ts)"
    have "(r, map (eval_trm m) ts) \<in> \<Gamma> \<sigma> i" using ooomon emb by (auto dest: r\<Gamma>_rembed)
    thus "ooosat \<sigma> v i (Pred r ts)" unfolding ooosat_def by (simp add: eq[OF ag])
  next
    fix m v i assume ag: "env_agree (FV_tra (Pred r ts)) m v"
      and s: "i \<in> compl_set \<pi> (Pred r ts)" and sat: "ooosat \<sigma> v i (Pred r ts)"
    have g: "(r, map (eval_trm m) ts) \<in> \<Gamma> \<sigma> i"
      using sat unfolding ooosat_def by (simp add: eq[OF ag])
    have d: "i \<in> dset \<pi>" using s by simp
    show "ooomon \<pi> m i (Pred r ts)" using dset_rembed[OF d g emb] by simp
  qed
next
  case (ExtendEq a x t)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (ExtendEq a x t)) m v"
      and ooomon: "ooomon \<pi> m i (ExtendEq a x t)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have et: "eval_trm m t = Formula.eval_trm v t"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have vx: "v ! x = the (m x)" using ag by (auto simp: env_agree_def)
    show "ooosat \<sigma> v i (ExtendEq a x t)"
      using ExtendEq ooomon aga et vx by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (ExtendEq a x t)) m v"
      and s: "i \<in> compl_set \<pi> (ExtendEq a x t)" and sat: "ooosat \<sigma> v i (ExtendEq a x t)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have sa: "i \<in> compl_set \<pi> a" using s by simp
    have et: "eval_trm m t = Formula.eval_trm v t"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have vx: "v ! x = the (m x)" using ag by (auto simp: env_agree_def)
    show "ooomon \<pi> m i (ExtendEq a x t)"
      using ExtendEq sat sa aga et vx by (auto simp: ooosat_def)
  qed
next
  case (FilterEq a neg t1 t2)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (FilterEq a neg t1 t2)) m v"
      and ooomon: "ooomon \<pi> m i (FilterEq a neg t1 t2)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have e1: "eval_trm m t1 = Formula.eval_trm v t1"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have e2: "eval_trm m t2 = Formula.eval_trm v t2"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    show "ooosat \<sigma> v i (FilterEq a neg t1 t2)"
      using FilterEq ooomon aga e1 e2 by (auto simp: ooosat_def split: if_splits)
  next
    fix m v i assume ag: "env_agree (FV_tra (FilterEq a neg t1 t2)) m v"
      and s: "i \<in> compl_set \<pi> (FilterEq a neg t1 t2)"
      and sat: "ooosat \<sigma> v i (FilterEq a neg t1 t2)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have sa: "i \<in> compl_set \<pi> a" using s by simp
    have e1: "eval_trm m t1 = Formula.eval_trm v t1"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have e2: "eval_trm m t2 = Formula.eval_trm v t2"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    show "ooomon \<pi> m i (FilterEq a neg t1 t2)"
      using FilterEq sat sa aga e1 e2 by (auto simp: ooosat_def split: if_splits)
  qed
next
  case (Equality t1 t2)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Equality t1 t2)) m v"
      and ooomon: "ooomon \<pi> m i (Equality t1 t2)"
    have e1: "eval_trm m t1 = Formula.eval_trm v t1"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have e2: "eval_trm m t2 = Formula.eval_trm v t2"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    show "ooosat \<sigma> v i (Equality t1 t2)" using ooomon e1 e2 by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Equality t1 t2)) m v"
      and s: "i \<in> compl_set \<pi> (Equality t1 t2)" and sat: "ooosat \<sigma> v i (Equality t1 t2)"
    have e1: "eval_trm m t1 = Formula.eval_trm v t1"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have e2: "eval_trm m t2 = Formula.eval_trm v t2"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    text \<open>A completed time-point has a timestamp and is in particular heard of: that is the one
      thing Equality needs from the trace, and it is a property of \<^const>\<open>dset\<close> alone.\<close>
    have d: "i \<in> dset \<pi>" using s by simp
    have "known \<pi> i" using dated_known[OF dset_complete_has_ts[OF d]] .
    thus "ooomon \<pi> m i (Equality t1 t2)" using sat e1 e2 by (auto simp: ooosat_def)
  qed
next
  case (Union a b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (tra.Union a b)) m v"
      and ooomon: "ooomon \<pi> m i (tra.Union a b)"
    have "env_agree (FV_tra a) m v" and "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    thus "ooosat \<sigma> v i (tra.Union a b)" using Union ooomon by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (tra.Union a b)) m v"
      and s: "i \<in> compl_set \<pi> (tra.Union a b)" and sat: "ooosat \<sigma> v i (tra.Union a b)"
    have "env_agree (FV_tra a) m v" and "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    thus "ooomon \<pi> m i (tra.Union a b)" using Union sat s by (auto simp: ooosat_def)
  qed
next
  case (Join a b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Join a b)) m v"
      and ooomon: "ooomon \<pi> m i (Join a b)"
    have "env_agree (FV_tra a) m v" and "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    thus "ooosat \<sigma> v i (Join a b)" using Join ooomon by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Join a b)) m v"
      and s: "i \<in> compl_set \<pi> (Join a b)" and sat: "ooosat \<sigma> v i (Join a b)"
    have "env_agree (FV_tra a) m v" and "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    thus "ooomon \<pi> m i (Join a b)" using Join sat s by (auto simp: ooosat_def)
  qed
next
  case (AntiJoin a b)
  text \<open>The case the whole induction exists for.  Soundness of the negative conjunct is
    completeness of \<open>b\<close>, available exactly because \<^const>\<open>ooomon\<close> at AntiJoin carries
    \<open>i \<in> compl_set \<pi> b\<close> as a conjunct -- the range token's membership test is
    what discharges it, where the prefix development needed a watermark above \<open>i\<close>.\<close>
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (AntiJoin a b)) m v"
      and ooomon: "ooomon \<pi> m i (AntiJoin a b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    have sb: "i \<in> compl_set \<pi> b" using ooomon by simp
    have "ooosat \<sigma> v i a" using AntiJoin ooomon aga by (auto simp: ooosat_def)
    moreover have "\<not> ooosat \<sigma> v i b" using AntiJoin ooomon agb sb by auto
    ultimately show "ooosat \<sigma> v i (AntiJoin a b)" by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (AntiJoin a b)) m v"
      and s: "i \<in> compl_set \<pi> (AntiJoin a b)" and sat: "ooosat \<sigma> v i (AntiJoin a b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    have sa: "i \<in> compl_set \<pi> a" and sb: "i \<in> compl_set \<pi> b" using s by auto
    have "ooomon \<pi> m i a" using AntiJoin sat sa aga by (auto simp: ooosat_def)
    moreover have "\<not> ooomon \<pi> m i b" using AntiJoin sat agb by (auto simp: ooosat_def)
    ultimately show "ooomon \<pi> m i (AntiJoin a b)" using sb by auto
  qed
next
  case (Exists a)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Exists a)) m v"
      and ooomon: "ooomon \<pi> m i (Exists a)"
    from ooomon obtain z where z: "ooomon \<pi> (case_nat (Some z) m) i a" by auto
    have "env_agree (FV_tra a) (case_nat (Some z) m) (z # v)" using ag by (rule env_agree_Exists)
    with Exists z have "ooosat \<sigma> (z # v) i a" by auto
    thus "ooosat \<sigma> v i (Exists a)" by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Exists a)) m v"
      and s: "i \<in> compl_set \<pi> (Exists a)" and sat: "ooosat \<sigma> v i (Exists a)"
    from sat obtain z where z: "ooosat \<sigma> (z # v) i a" by (auto simp: ooosat_def)
    have "env_agree (FV_tra a) (case_nat (Some z) m) (z # v)" using ag by (rule env_agree_Exists)
    moreover have "i \<in> compl_set \<pi> a" using s by simp
    ultimately have "ooomon \<pi> (case_nat (Some z) m) i a" using Exists z by auto
    thus "ooomon \<pi> m i (Exists a)" by auto
  qed
next
  case (Prev I a)
  text \<open>The first temporal case to carry content, and the two halves use the bounds form from
    opposite ends.  SOUNDNESS instantiates the \<open>\<forall>\<close> at the concrete
    \<open>\<tau> \<sigma>\<close>, which is licensed unconditionally by the sandwich
    \<open>lower \<le> \<tau> \<sigma> \<le> upper\<close>: no timestamp has to be known, which is exactly the
    early-decision the bounds form was introduced for.  COMPLETENESS goes the other way, and there
    the completed set does guarantee both timestamps, so \<open>bounds_collapse\<close> pinches
    the bounds back to a point and the two forms of the test agree.\<close>
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Prev I a)) m v"
      and ooomon: "ooomon \<pi> m i (Prev I a)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    from ooomon obtain j where ij: "i = Suc j" by (cases i) auto
    from ooomon[unfolded ij] have bnd: "\<forall>t t'. lower \<pi> (Suc j) \<le> t \<longrightarrow>
        enat t \<le> upper \<pi> (Suc j) \<longrightarrow> lower \<pi> j \<le> t' \<longrightarrow>
        enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I"
      and mona: "ooomon \<pi> m j a" by auto
    have "mem (\<tau> \<sigma> (Suc j) - \<tau> \<sigma> j) I"
      using bnd rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by blast
    hence "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I" unfolding ij .
    moreover have "ooosat \<sigma> v j a" using Prev mona aga by blast
    ultimately show "ooosat \<sigma> v i (Prev I a)" by (simp add: ooosat_def ij)
  next
    fix m v i assume ag: "env_agree (FV_tra (Prev I a)) m v"
      and s: "i \<in> compl_set \<pi> (Prev I a)" and sat: "ooosat \<sigma> v i (Prev I a)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    from sat obtain j where ij: "i = Suc j" by (cases i) (auto simp: ooosat_def)
    have ci: "i \<in> compl_set \<pi> a" and sa: "j \<in> compl_set \<pi> a" using s ij by auto
    have di: "i \<in> dset \<pi>" and dj: "j \<in> dset \<pi>"
      using ci sa compl_set_subset_dset by blast+
    obtain t where t: "r\<tau> \<pi> (Suc j) = Some t"
      using di[unfolded ij] dset_complete_has_ts by fastforce
    obtain t' where t': "r\<tau> \<pi> j = Some t'" using dj dset_complete_has_ts by fastforce
    have "\<tau> \<sigma> (Suc j) = t" and "\<tau> \<sigma> j = t'" using r\<tau>_rembed[OF _ emb] t t' by auto
    moreover have "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I" using sat ij by (simp add: ooosat_def)
    ultimately have mm: "mem (t - t') I" unfolding ij by simp
    have bnd: "\<forall>t0 t0'. lower \<pi> (Suc j) \<le> t0 \<longrightarrow> enat t0 \<le> upper \<pi> (Suc j) \<longrightarrow>
        lower \<pi> j \<le> t0' \<longrightarrow> enat t0' \<le> upper \<pi> j \<longrightarrow> mem (t0 - t0') I"
      using bounds_collapse[where P = "\<lambda>x y. mem (x - y) I", OF t t'] mm by simp
    have "ooosat \<sigma> v j a" using sat ij by (simp add: ooosat_def)
    hence "ooomon \<pi> m j a" using Prev sa aga by blast
    thus "ooomon \<pi> m i (Prev I a)" unfolding ij using bnd by auto
  qed
next
  case (Next I a)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Next I a)) m v"
      and ooomon: "ooomon \<pi> m i (Next I a)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    from ooomon have bnd: "\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
        lower \<pi> (Suc i) \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> (Suc i) \<longrightarrow> mem (t' - t) I"
      and mona: "ooomon \<pi> m (Suc i) a" by auto
    have "mem (\<tau> \<sigma> (Suc i) - \<tau> \<sigma> i) I"
      using bnd rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by blast
    moreover have "ooosat \<sigma> v (Suc i) a" using Next mona aga by blast
    ultimately show "ooosat \<sigma> v i (Next I a)" by (simp add: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Next I a)) m v"
      and s: "i \<in> compl_set \<pi> (Next I a)" and sat: "ooosat \<sigma> v i (Next I a)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have ci: "i \<in> compl_set \<pi> a" and sa: "Suc i \<in> compl_set \<pi> a" using s by auto
    have di: "i \<in> dset \<pi>" and dj: "Suc i \<in> dset \<pi>"
      using ci sa compl_set_subset_dset by blast+
    obtain t where t: "r\<tau> \<pi> i = Some t" using di dset_complete_has_ts by fastforce
    obtain t' where t': "r\<tau> \<pi> (Suc i) = Some t'" using dj dset_complete_has_ts by fastforce
    have "\<tau> \<sigma> i = t" and "\<tau> \<sigma> (Suc i) = t'" using r\<tau>_rembed[OF _ emb] t t' by auto
    moreover have "mem (\<tau> \<sigma> (Suc i) - \<tau> \<sigma> i) I" using sat by (simp add: ooosat_def)
    ultimately have mm: "mem (t' - t) I" by simp
    have bnd: "\<forall>t0 t0'. lower \<pi> i \<le> t0 \<longrightarrow> enat t0 \<le> upper \<pi> i \<longrightarrow>
        lower \<pi> (Suc i) \<le> t0' \<longrightarrow> enat t0' \<le> upper \<pi> (Suc i) \<longrightarrow> mem (t0' - t0) I"
      using bounds_collapse[where P = "\<lambda>x y. mem (y - x) I", OF t t'] mm by simp
    have "ooosat \<sigma> v (Suc i) a" using sat by (simp add: ooosat_def)
    hence "ooomon \<pi> m (Suc i) a" using Next sa aga by blast
    thus "ooomon \<pi> m i (Next I a)" using bnd by auto
  qed
next
  case (Since a I b)
  text \<open>SOUNDNESS.  The interval test is instantiated at the CONCRETE timestamps, which is
    licensed with no side condition by the sandwich \<open>lower \<le> \<tau> \<sigma> \<le> upper\<close>:
    no timestamp has to be known, which is the early decision the bounds form exists for.  The two
    verdict conjuncts are the induction hypotheses at the witness and at each window point.

    COMPLETENESS, and this is the case the window clause was introduced for.  The satisfaction
    hands over a witness \<open>j\<close> together with a CONCRETE interval fact at
    \<open>\<tau> \<sigma>\<close>.  The same sandwich, read the other way, says that witness cannot be a
    determined failure: \<^const>\<open>ifail\<close> quantifies over every admissible pair and the
    concrete pair is admissible.  So the window obligation at \<open>j\<close> is live and fires,
    giving \<open>j \<in> compl_set \<pi> b\<close> and the whole stretch above it in
    \<open>compl_set \<pi> a\<close>, which is exactly the gate each induction hypothesis needs.  Both
    endpoints are then dated -- the witness by that obligation, \<open>i\<close> itself by the ANCHOR
    -- so \<open>bounds_collapse\<close> pinches both boxes and the concrete interval fact becomes the
    bounds form the semantics is stated in.  This is the only place \<^const>\<open>rembed\<close> enters
    the completion argument, and it enters exactly once, to rule the witness in.\<close>
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Since a I b)) m v"
      and ooomon: "ooomon \<pi> m i (Since a I b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from ooomon obtain j where ji: "j \<le> i"
      and bnd: "(i = j \<and> mem 0 I) \<or>
        (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
                 lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I)"
      and mb: "ooomon \<pi> m j b" and ma: "\<forall>k \<in> {j <.. i}. ooomon \<pi> m k a" by auto
    have mm: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I" by (rule diag_bnd_emb_past[OF emb bnd])
    have sb: "ooosat \<sigma> v j b" using Since mb agb by blast
    have sa: "\<forall>k \<in> {j <.. i}. ooosat \<sigma> v k a"
    proof
      fix k assume "k \<in> {j <.. i}"
      hence "ooomon \<pi> m k a" using ma by blast
      thus "ooosat \<sigma> v k a" using Since aga by blast
    qed
    have "\<exists>j\<le>i. mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I \<and> ooosat \<sigma> v j b
                \<and> (\<forall>k \<in> {j <.. i}. ooosat \<sigma> v k a)"
      using ji mm sb sa by blast
    thus "ooosat \<sigma> v i (Since a I b)" by (simp add: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Since a I b)) m v"
      and ic: "i \<in> compl_set \<pi> (Since a I b)"
      and sat: "ooosat \<sigma> v i (Since a I b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from sat have "\<exists>j\<le>i. mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I \<and> ooosat \<sigma> v j b
                        \<and> (\<forall>k \<in> {j <.. i}. ooosat \<sigma> v k a)"
      by (simp add: ooosat_def)
    then obtain j where ji: "j \<le> i" and mm: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {j <.. i}. ooosat \<sigma> v k a" by blast
    text \<open>The witness cannot be a determined failure: the concrete timestamps are an admissible
      pair, so a determined failure would refute the interval fact the witness comes with.\<close>
    have nf: "\<not> ifail \<pi> i j I"
    proof
      assume "ifail \<pi> i j I"
      hence "\<not> mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I" by (rule diag_fail_emb_past[OF emb])
      thus False using mm by blast
    qed
    from ic ji nf have jb: "j \<in> compl_set \<pi> b"
      and ka: "\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> a" by auto
    have mb: "ooomon \<pi> m j b" using Since(2) agb jb sb by blast
    have ma: "\<forall>k \<in> {j <.. i}. ooomon \<pi> m k a"
    proof
      fix k assume kw: "k \<in> {j <.. i}"
      have kc: "k \<in> compl_set \<pi> a" using ka kw by blast
      have ks: "ooosat \<sigma> v k a" using sa kw by blast
      show "ooomon \<pi> m k a" using Since(1) aga kc ks by blast
    qed
    text \<open>Both endpoints are dated: the witness by the window clause, the time-point itself by
      the ANCHOR.  So both boxes pinch and the concrete interval fact becomes the bounds form.\<close>
    have "i \<in> compl_set \<pi> a \<union> compl_set \<pi> b" using ic by simp
    hence di: "i \<in> dset \<pi>" using compl_set_subset_dset by blast
    obtain s0 where s0: "r\<tau> \<pi> i = Some s0" using di dset_complete_has_ts by fastforce
    obtain u where u: "r\<tau> \<pi> j = Some u"
      using jb compl_set_subset_dset dset_complete_has_ts by fastforce
    have ts: "\<tau> \<sigma> i = s0" and tu: "\<tau> \<sigma> j = u" using r\<tau>_rembed[OF _ emb] s0 u by auto
    have mm': "mem (s0 - u) I" using mm by (simp add: ts tu)
    have it: "itest \<pi> i j I"
      using bounds_collapse[where P = "\<lambda>x y. mem (x - y) I", OF s0 u] mm'
      unfolding itest_def by simp
    show "ooomon \<pi> m i (Since a I b)"
      unfolding ooomon_Since_itest using ji it mb ma by blast
  qed
next
  case (Until a I b)
  text \<open>Both halves, and the same sandwich as \<^const>\<open>Since\<close> in each.  The interval
    test is instantiated at the CONCRETE timestamps, licensed with no side condition by
    \<open>lower \<le> \<tau> \<sigma> \<le> upper\<close>; the only difference to the past case is that
    the witness lies above \<open>i\<close> and the difference is taken the other way round, which the
    sandwich does not care about because it bounds every time-point independently.

    Completeness is now real here too, on the window clause, and it is the \<^const>\<open>Since\<close>
    argument read in the other direction with one thing worth naming: the witness the satisfaction
    supplies may lie beyond the recorded prefix, where no timestamp has been seen.  That costs
    nothing, because the guard is what decides whether the obligation fires, and a candidate the
    concrete timestamps satisfy is never a determined failure.\<close>
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Until a I b)) m v"
      and ooomon: "ooomon \<pi> m i (Until a I b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from ooomon obtain j where ij: "i \<le> j"
      and bnd: "(i = j \<and> mem 0 I) \<or>
        (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
                 lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t' - t) I)"
      and mb: "ooomon \<pi> m j b" and ma: "\<forall>k \<in> {i ..< j}. ooomon \<pi> m k a" by auto
    have mm: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I" by (rule diag_bnd_emb_fut[OF emb bnd])
    have sb: "ooosat \<sigma> v j b" using Until mb agb by blast
    have sa: "\<forall>k \<in> {i ..< j}. ooosat \<sigma> v k a"
    proof
      fix k assume "k \<in> {i ..< j}"
      hence "ooomon \<pi> m k a" using ma by blast
      thus "ooosat \<sigma> v k a" using Until aga by blast
    qed
    have "\<exists>j\<ge>i. mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I \<and> ooosat \<sigma> v j b
                \<and> (\<forall>k \<in> {i ..< j}. ooosat \<sigma> v k a)"
      using ij mm sb sa by blast
    thus "ooosat \<sigma> v i (Until a I b)" by (simp add: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Until a I b)) m v"
      and ic: "i \<in> compl_set \<pi> (Until a I b)"
      and sat: "ooosat \<sigma> v i (Until a I b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from sat have "\<exists>j\<ge>i. mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I \<and> ooosat \<sigma> v j b
                        \<and> (\<forall>k \<in> {i ..< j}. ooosat \<sigma> v k a)"
      by (simp add: ooosat_def)
    then obtain j where ij: "i \<le> j" and mm: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {i ..< j}. ooosat \<sigma> v k a" by blast
    text \<open>The witness cannot be a determined failure: the concrete timestamps are an admissible
      pair, so a determined failure would refute the interval fact the witness comes with.  The
      sandwich bounds every time-point independently, so it does not care that the witness lies
      above \<open>i\<close> rather than below it.\<close>
    have nf: "\<not> ufail \<pi> i j I"
    proof
      assume "ufail \<pi> i j I"
      hence "\<not> mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I" by (rule diag_fail_emb_fut[OF emb])
      thus False using mm by blast
    qed
    from ic ij nf have jb: "j \<in> compl_set \<pi> b"
      and ka: "\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> a" by auto
    have mb: "ooomon \<pi> m j b" using Until(2) agb jb sb by blast
    have ma: "\<forall>k \<in> {i ..< j}. ooomon \<pi> m k a"
    proof
      fix k assume kw: "k \<in> {i ..< j}"
      have kc: "k \<in> compl_set \<pi> a" using ka kw by blast
      have ks: "ooosat \<sigma> v k a" using sa kw by blast
      show "ooomon \<pi> m k a" using Until(1) aga kc ks by blast
    qed
    text \<open>Both endpoints are dated: the witness by the window clause, the time-point itself by
      the ANCHOR.  Note the witness may sit beyond the recorded prefix, and nothing extra is needed
      for that -- the window obligation fires there just the same, and what it hands over is
      exactly the fact that makes the witness dated.  So both boxes pinch and the concrete interval
      fact becomes the bounds form.\<close>
    have "i \<in> compl_set \<pi> a \<union> compl_set \<pi> b" using ic by simp
    hence di: "i \<in> dset \<pi>" using compl_set_subset_dset by blast
    obtain s0 where s0: "r\<tau> \<pi> i = Some s0" using di dset_complete_has_ts by fastforce
    obtain u where u: "r\<tau> \<pi> j = Some u"
      using jb compl_set_subset_dset dset_complete_has_ts by fastforce
    have ts: "\<tau> \<sigma> i = s0" and tu: "\<tau> \<sigma> j = u" using r\<tau>_rembed[OF _ emb] s0 u by auto
    have mm': "mem (u - s0) I" using mm by (simp add: ts tu)
    have it: "utest \<pi> i j I"
      using bounds_collapse[where P = "\<lambda>x y. mem (y - x) I", OF s0 u] mm'
      unfolding utest_def by simp
    show "ooomon \<pi> m i (Until a I b)"
      unfolding ooomon_Until_utest using ij it mb ma by blast
  qed
next
  case (NegSince a I b)
  text \<open>Soundness of the NEGATIVE conjunct is completeness of \<open>a\<close>, available at each
    window point precisely because the verdict carries \<open>k \<in> compl_set \<pi> a\<close> there.
    This is the \<^const>\<open>AntiJoin\<close> step applied pointwise, and it is where the prefix
    development instead needs a watermark above the whole window.\<close>
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (NegSince a I b)) m v"
      and ooomon: "ooomon \<pi> m i (NegSince a I b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from ooomon obtain j where ji: "j \<le> i"
      and bnd: "(i = j \<and> mem 0 I) \<or>
        (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
                 lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I)"
      and mb: "ooomon \<pi> m j b"
      and ma: "\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> a \<and> \<not> ooomon \<pi> m k a" by auto
    have mm: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I" by (rule diag_bnd_emb_past[OF emb bnd])
    have sb: "ooosat \<sigma> v j b" using NegSince mb agb by blast
    have sa: "\<forall>k \<in> {j <.. i}. \<not> ooosat \<sigma> v k a"
    proof
      fix k assume kw: "k \<in> {j <.. i}"
      have kc: "k \<in> compl_set \<pi> a" and kn: "\<not> ooomon \<pi> m k a" using ma kw by blast+
      show "\<not> ooosat \<sigma> v k a" using NegSince(1) aga kc kn by blast
    qed
    have "\<exists>j. j \<le> i \<and> mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I \<and> ooosat \<sigma> v j b
              \<and> (\<forall>k \<in> {j <.. i}. \<not> ooosat \<sigma> v k a)"
      using ji mm sb sa by blast
    thus "ooosat \<sigma> v i (NegSince a I b)" by (simp add: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (NegSince a I b)) m v"
      and ic: "i \<in> compl_set \<pi> (NegSince a I b)"
      and sat: "ooosat \<sigma> v i (NegSince a I b)"
    text \<open>Completeness on the window clause, and the hypothesis split is CROSSED relative to
      \<^const>\<open>Since\<close>: to rebuild the NEGATED window conjunct from
      \<open>\<not> ooosat\<close> one needs SOUNDNESS of \<open>a\<close>, contrapositively, whereas the
      witness conjunct on \<open>b\<close> is rebuilt by the gated COMPLETENESS half exactly as
      before.  The gate \<open>k \<in> compl_set \<pi> a\<close> that \<^const>\<open>ooomon\<close> demands
      at each window point is delivered by the window obligation itself, not proved separately.\<close>
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from sat have "\<exists>j. j \<le> i \<and> mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I \<and> ooosat \<sigma> v j b
                      \<and> (\<forall>k \<in> {j <.. i}. \<not> ooosat \<sigma> v k a)"
      by (simp add: ooosat_def)
    then obtain j where ji: "j \<le> i" and mm: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {j <.. i}. \<not> ooosat \<sigma> v k a" by blast
    have nf: "\<not> ifail \<pi> i j I"
    proof
      assume "ifail \<pi> i j I"
      hence "\<not> mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I" by (rule diag_fail_emb_past[OF emb])
      thus False using mm by blast
    qed
    from ic ji nf have jb: "j \<in> compl_set \<pi> b"
      and ka: "\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> a" by auto
    have mb: "ooomon \<pi> m j b" using NegSince(2) agb jb sb by blast
    have ma: "\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> a \<and> \<not> ooomon \<pi> m k a"
    proof
      fix k assume kw: "k \<in> {j <.. i}"
      have g: "k \<in> compl_set \<pi> a" using ka kw by blast
      have n: "\<not> ooomon \<pi> m k a"
      proof
        assume "ooomon \<pi> m k a"
        hence "ooosat \<sigma> v k a" using NegSince(1) aga by blast
        thus False using sa kw by blast
      qed
      show "k \<in> compl_set \<pi> a \<and> \<not> ooomon \<pi> m k a" using g n by blast
    qed
    have "i \<in> compl_set \<pi> a \<union> compl_set \<pi> b" using ic by simp
    hence di: "i \<in> dset \<pi>" using compl_set_subset_dset by blast
    obtain s0 where s0: "r\<tau> \<pi> i = Some s0" using di dset_complete_has_ts by fastforce
    obtain u where u: "r\<tau> \<pi> j = Some u"
      using jb compl_set_subset_dset dset_complete_has_ts by fastforce
    have ts: "\<tau> \<sigma> i = s0" and tu: "\<tau> \<sigma> j = u" using r\<tau>_rembed[OF _ emb] s0 u by auto
    have mm': "mem (s0 - u) I" using mm by (simp add: ts tu)
    have it: "itest \<pi> i j I"
      using bounds_collapse[where P = "\<lambda>x y. mem (x - y) I", OF s0 u] mm'
      unfolding itest_def by simp
    show "ooomon \<pi> m i (NegSince a I b)"
      unfolding ooomon_NegSince_itest using ji it mb ma by blast
  qed
next
  case (NegUntil a I b)
  text \<open>Soundness of the NEGATIVE conjunct is completeness of \<open>a\<close>, available at each
    window point precisely because the verdict carries \<open>k \<in> compl_set \<pi> a\<close> there.
    This is the \<^const>\<open>AntiJoin\<close> step applied pointwise, and it is where the prefix
    development instead needs a watermark above the whole window.\<close>
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (NegUntil a I b)) m v"
      and ooomon: "ooomon \<pi> m i (NegUntil a I b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from ooomon obtain j where ji: "i \<le> j"
      and bnd: "(i = j \<and> mem 0 I) \<or>
        (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
                 lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t' - t) I)"
      and mb: "ooomon \<pi> m j b"
      and ma: "\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> a \<and> \<not> ooomon \<pi> m k a" by auto
    have mm: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I" by (rule diag_bnd_emb_fut[OF emb bnd])
    have sb: "ooosat \<sigma> v j b" using NegUntil mb agb by blast
    have sa: "\<forall>k \<in> {i ..< j}. \<not> ooosat \<sigma> v k a"
    proof
      fix k assume kw: "k \<in> {i ..< j}"
      have kc: "k \<in> compl_set \<pi> a" and kn: "\<not> ooomon \<pi> m k a" using ma kw by blast+
      show "\<not> ooosat \<sigma> v k a" using NegUntil(1) aga kc kn by blast
    qed
    have "\<exists>j. i \<le> j \<and> mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I \<and> ooosat \<sigma> v j b
              \<and> (\<forall>k \<in> {i ..< j}. \<not> ooosat \<sigma> v k a)"
      using ji mm sb sa by blast
    thus "ooosat \<sigma> v i (NegUntil a I b)" by (simp add: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (NegUntil a I b)) m v"
      and ic: "i \<in> compl_set \<pi> (NegUntil a I b)"
      and sat: "ooosat \<sigma> v i (NegUntil a I b)"
    text \<open>The future-facing twin, with the same crossed split.  That the witness may lie beyond
      the recorded prefix costs nothing here either: the guard is what decides whether the
      obligation fires, and a candidate the concrete timestamps satisfy is never a determined
      failure.\<close>
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from sat have "\<exists>j. i \<le> j \<and> mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I \<and> ooosat \<sigma> v j b
                      \<and> (\<forall>k \<in> {i ..< j}. \<not> ooosat \<sigma> v k a)"
      by (simp add: ooosat_def)
    then obtain j where ij: "i \<le> j" and mm: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {i ..< j}. \<not> ooosat \<sigma> v k a" by blast
    have nf: "\<not> ufail \<pi> i j I"
    proof
      assume "ufail \<pi> i j I"
      hence "\<not> mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I" by (rule diag_fail_emb_fut[OF emb])
      thus False using mm by blast
    qed
    from ic ij nf have jb: "j \<in> compl_set \<pi> b"
      and ka: "\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> a" by auto
    have mb: "ooomon \<pi> m j b" using NegUntil(2) agb jb sb by blast
    have ma: "\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> a \<and> \<not> ooomon \<pi> m k a"
    proof
      fix k assume kw: "k \<in> {i ..< j}"
      have g: "k \<in> compl_set \<pi> a" using ka kw by blast
      have n: "\<not> ooomon \<pi> m k a"
      proof
        assume "ooomon \<pi> m k a"
        hence "ooosat \<sigma> v k a" using NegUntil(1) aga by blast
        thus False using sa kw by blast
      qed
      show "k \<in> compl_set \<pi> a \<and> \<not> ooomon \<pi> m k a" using g n by blast
    qed
    have "i \<in> compl_set \<pi> a \<union> compl_set \<pi> b" using ic by simp
    hence di: "i \<in> dset \<pi>" using compl_set_subset_dset by blast
    obtain s0 where s0: "r\<tau> \<pi> i = Some s0" using di dset_complete_has_ts by fastforce
    obtain u where u: "r\<tau> \<pi> j = Some u"
      using jb compl_set_subset_dset dset_complete_has_ts by fastforce
    have ts: "\<tau> \<sigma> i = s0" and tu: "\<tau> \<sigma> j = u" using r\<tau>_rembed[OF _ emb] s0 u by auto
    have mm': "mem (u - s0) I" using mm by (simp add: ts tu)
    have it: "utest \<pi> i j I"
      using bounds_collapse[where P = "\<lambda>x y. mem (y - x) I", OF s0 u] mm'
      unfolding utest_def by simp
    show "ooomon \<pi> m i (NegUntil a I b)"
      unfolding ooomon_NegUntil_utest using ij it mb ma by blast
  qed
qed

text \<open>The two halves, in the form the assembly uses them.\<close>

theorem ooomon_sound:
  "ooomon \<pi> m i \<alpha> \<Longrightarrow> rembed \<pi> \<sigma> \<Longrightarrow> env_agree (FV_tra \<alpha>) m v \<Longrightarrow> ooosat \<sigma> v i \<alpha>"
  using ooomon_sound_complete by blast

theorem ooomon_complete:
  "ooosat \<sigma> v i \<alpha> \<Longrightarrow> i \<in> compl_set \<pi> \<alpha> \<Longrightarrow> rembed \<pi> \<sigma> \<Longrightarrow> env_agree (FV_tra \<alpha>) m v \<Longrightarrow>
   ooomon \<pi> m i \<alpha>"
  using ooomon_sound_complete by blast

section \<open>Lifted to the verdict set\<close>

text \<open>\<^const>\<open>oooverdicts\<close> is what the operators emit, so this is the form the end-to-end statement
  consumes: a reported tuple is a real satisfaction, and at a completed time-point every real
  satisfaction is reported.\<close>

theorem oooverdicts_sound:
  assumes emb: "rembed \<pi> \<sigma>"
      and o: "(t, i) \<in> oooverdicts \<pi> \<alpha>"
      and v: "\<forall>p < length (fv_tra \<alpha>). v ! (fv_tra \<alpha> ! p) = t ! p"
  shows "ooosat \<sigma> v i \<alpha>"
proof -
  from o obtain m where tm: "t = map (the o m) (fv_tra \<alpha>)"
    and ooomon: "ooomon \<pi> m i \<alpha>" and dm: "FV_tra \<alpha> \<subseteq> dom m"
    unfolding oooverdicts_def by blast
  have ag: "env_agree (FV_tra \<alpha>) m v"
    unfolding env_agree_def
  proof
    fix x assume "x \<in> FV_tra \<alpha>"
    then obtain p where p: "p < length (fv_tra \<alpha>)" and px: "fv_tra \<alpha> ! p = x"
      by (metis in_set_conv_nth set_fv_tra)
    have "v ! x = t ! p" using v p px by auto
    also have "\<dots> = the (m x)" using tm p px by simp
    finally show "v ! x = the (m x)" .
  qed
  show ?thesis by (rule ooomon_sound[OF ooomon emb ag])
qed

theorem oooverdicts_complete:
  assumes emb: "rembed \<pi> \<sigma>"
      and cov: "i \<in> compl_set \<pi> \<alpha>"
      and sat: "ooosat \<sigma> v i \<alpha>"
  shows "(map (\<lambda>x. v ! x) (fv_tra \<alpha>), i) \<in> oooverdicts \<pi> \<alpha>"
proof -
  let ?m = "\<lambda>x. Some (v ! x)"
  have ag: "env_agree (FV_tra \<alpha>) ?m v" by (simp add: env_agree_def)
  have dm: "FV_tra \<alpha> \<subseteq> dom ?m" by auto
  have ooomon: "ooomon \<pi> ?m i \<alpha>" by (rule ooomon_complete[OF sat cov emb ag])
  have "(map (the o ?m) (fv_tra \<alpha>), i) \<in> oooverdicts \<pi> \<alpha>"
    unfolding oooverdicts_def using ooomon dm by blast
  thus ?thesis by (simp add: comp_def)
qed

end
