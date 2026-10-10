(*  The negated temporal operators on the range wire: the shared layer.

    A NegSince (NegUntil) verdict is a Since (Until) verdict over the ABSENT set of the alpha
    child: the tuples a settled alpha time-point does not carry.  So a negated operator is the
    positive one run on that set.  It shares the positive record layer and the closed-pair
    liveness; what differs is only what it stores.  The absent set is never stored: it is read off
    the alpha child's completed set and the stored alpha verdicts, which are its breakers.
*)

theory NegTemporal
  imports Since Until
begin

section \<open>The specification\<close>

subsection \<open>Absence gated by a completed set\<close>

text \<open>A tuple is absent at a time-point if the alpha child has settled the time-point and has no
  verdict for the tuple there.\<close>

definition absent :: "nat set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "absent D A = {(a, k). k \<in> D \<and> (a, k) \<notin> A}"

lemma absent_iff [simp]: "((a, k) \<in> absent D A) \<longleftrightarrow> (k \<in> D \<and> (a, k) \<notin> A)"
  unfolding absent_def by simp

lemma absent_mono_D: "D \<subseteq> D' \<Longrightarrow> absent D A \<subseteq> absent D' A"
  unfolding absent_def by blast


text \<open>\<^bold>\<open>The absent set does not shrink when an alpha verdict arrives.\<close>  A verdict may
  only land at a time-point its own channel has NOT declared complete
  (\<^const>\<open>valid_inputs\<close>), so the tuples \<^const>\<open>absent\<close> reads are exactly the
  ones the arriving verdict cannot touch.  This is what makes the set-gated absence MONOTONE
  along a run even though absence is an antitone notion, and it is the reason the range wire's
  freshness obligation is load-bearing rather than bookkeeping.

  \<^bold>\<open>Both hypotheses are needed, and the first is not decoration.\<close>  Freshness alone
  gives only the left-to-right inclusion: without \<open>A \<subseteq> A'\<close> a tuple could leave
  the verdict set at a settled time-point and re-open it.  Verdict sets only grow along a run, so
  the hypothesis is free where it is used, but it is a real side condition and stating the lemma
  without it makes it FALSE.\<close>

lemma absent_stable_fresh:
  assumes sub:   "A \<subseteq> A'"
      and fresh: "\<And>a k. (a, k) \<in> A' - A \<Longrightarrow> k \<notin> D"
  shows "absent D A = absent D A'"
  using sub fresh unfolding absent_def by blast



section \<open>The set-gated abstract sets\<close>

definition RNEGSINCE ::
  "Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> nat set \<Rightarrow>
   ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "RNEGSINCE I obs attrs D A B =
    {(v, i).
      \<exists>j \<le> i. (v, j) \<in> B \<and>
      (\<forall>k \<in> {j + 1 ..< i + 1}. k \<in> D \<and> (perm_tuple (attrs 2) (attrs 1) v, k) \<notin> A) \<and>
      tp_qualifies I obs j i}"

definition RNEGUNTIL ::
  "Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> nat set \<Rightarrow>
   ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "RNEGUNTIL I obs attrs D A B =
    {(v, i).
      \<exists>j \<ge> i. (v, j) \<in> B \<and>
      (\<forall>k \<in> {i ..< j}. k \<in> D \<and> (perm_tuple (attrs 2) (attrs 1) v, k) \<notin> A) \<and>
      tp_qualifies I obs i j}"

text \<open>\<^bold>\<open>The reduction that makes an implementation conceivable at all.\<close>  A negated
  operator is the POSITIVE operator run on the absent set: the window test of
  \<^const>\<open>SINCE\<close> is membership in its alpha argument, and the window test of
  \<^const>\<open>RNEGSINCE\<close> is membership in \<^const>\<open>absent\<close>.  So every fact the
  positive development proves about \<^const>\<open>SINCE\<close> as a function of its alpha argument
  transfers, and the whole difficulty of the negated operators is concentrated in ONE place:
  representing \<^const>\<open>absent\<close>, which is infinite in the tuple dimension and therefore
  cannot be fed to \<^const>\<open>since_op\<close> as a stream of verdicts.  The operators below store
  the live alpha verdicts of a key instead, the breakers of its absent set, and read the absent
  points off them (\<open>neg_run\<close> below).\<close>

lemma RNEGSINCE_eq_SINCE: "RNEGSINCE I obs attrs D A B = SINCE I obs attrs (absent D A) B"
  unfolding RNEGSINCE_def SINCE_def absent_def by simp

lemma RNEGUNTIL_eq_UNTIL: "RNEGUNTIL I obs attrs D A B = UNTIL I obs attrs (absent D A) B"
  unfolding RNEGUNTIL_def UNTIL_def absent_def by simp

lemma RNEGSINCE_mono_D: "D \<subseteq> D' \<Longrightarrow> RNEGSINCE I obs attrs D A B \<subseteq> RNEGSINCE I obs attrs D' A B"
  unfolding RNEGSINCE_def by blast

lemma RNEGUNTIL_mono_D: "D \<subseteq> D' \<Longrightarrow> RNEGUNTIL I obs attrs D A B \<subseteq> RNEGUNTIL I obs attrs D' A B"
  unfolding RNEGUNTIL_def by blast

lemma RNEGSINCE_mono_B: "B \<subseteq> B' \<Longrightarrow> RNEGSINCE I obs attrs D A B \<subseteq> RNEGSINCE I obs attrs D A B'"
  unfolding RNEGSINCE_def by blast

lemma RNEGUNTIL_mono_B: "B \<subseteq> B' \<Longrightarrow> RNEGUNTIL I obs attrs D A B \<subseteq> RNEGUNTIL I obs attrs D A B'"
  unfolding RNEGUNTIL_def by blast



text \<open>\<^bold>\<open>An alpha verdict at an UNDECIDED point leaves the verdict set alone, in BOTH modes.\<close>
  The Past pair sits in NegSince only because that is the round it was written in; the argument
  never mentions the mode, so both belong here beside the monotonicity lemmas.  The content is
  \<open>absent_stable_fresh\<close> pushed through the structural reduction: a verdict arriving at a
  point the completed set does not contain cannot change an absence set indexed by that completed
  set, whichever direction the window runs.

  Note which side condition this needs.  The prefix Future analogue
  (\<open>NEGUNTIL_insert_\<alpha>_frontier\<close>) asks for a point at or above a WATERMARK; this asks
  only that the point be undecided, which is exactly what \<^const>\<open>valid_inputs\<close> already
  guarantees.  That weakening is the same one the Past round found, and it is a property of the
  carrier rather than of the mode, which is the cleanest evidence yet that the settled-set design
  pays off identically in both directions.\<close>

lemma RNEGSINCE_alpha_fresh_eq:
  assumes nc: "i \<notin> D"
  shows "RNEGSINCE I obs attrs D (insert (a, i) A) B = RNEGSINCE I obs attrs D A B"
proof -
  have "absent D (insert (a, i) A) = absent D A"
  proof (rule absent_stable_fresh[symmetric])
    show "A \<subseteq> insert (a, i) A" by blast
    show "\<And>b k. (b, k) \<in> insert (a, i) A - A \<Longrightarrow> k \<notin> D" using nc by blast
  qed
  thus ?thesis unfolding RNEGSINCE_eq_SINCE by simp
qed

lemma RNEGSINCE_alpha_fresh_delta:
  assumes nc: "i \<notin> D"
  shows "RNEGSINCE I obs attrs D (insert (a, i) A) B - RNEGSINCE I obs attrs D A B = {}"
  unfolding RNEGSINCE_alpha_fresh_eq[OF nc] by simp

lemma RNEGUNTIL_alpha_fresh_eq:
  assumes nc: "i \<notin> D"
  shows "RNEGUNTIL I obs attrs D (insert (a, i) A) B = RNEGUNTIL I obs attrs D A B"
proof -
  have "absent D (insert (a, i) A) = absent D A"
  proof (rule absent_stable_fresh[symmetric])
    show "A \<subseteq> insert (a, i) A" by blast
    show "\<And>b k. (b, k) \<in> insert (a, i) A - A \<Longrightarrow> k \<notin> D" using nc by blast
  qed
  thus ?thesis unfolding RNEGUNTIL_eq_UNTIL by simp
qed

lemma RNEGUNTIL_alpha_fresh_delta:
  assumes nc: "i \<notin> D"
  shows "RNEGUNTIL I obs attrs D (insert (a, i) A) B - RNEGUNTIL I obs attrs D A B = {}"
  unfolding RNEGUNTIL_alpha_fresh_eq[OF nc] by simp


section \<open>The spec bridges\<close>

text \<open>The range twin of \<open>oooverdicts_NegSince_qualifies\<close>, proved exactly like
  \<open>oooverdicts_Since_qualifies\<close> (Since).  Two of the three conversions are shared:
  \<open>tp_qualifies_window\<close> (PrevNext) turns the
  \<^const>\<open>lower\<close>/\<^const>\<open>upper\<close> window test into
  \<^const>\<open>tp_qualifies\<close>, and \<open>perm_tuple_restrict\<close> reads a beta-shaped tuple
  back at alpha arity.

  The third is new and runs the OTHER way.  For \<^const>\<open>Since\<close> the window conjunct is
  a POSITIVE membership, so the forward direction is immediate and the backward direction needs
  \<open>ooomon_cong\<close> to move from an arbitrary witness valuation to the one at hand.  Here the
  conjunct is a NON-membership, so the two directions swap: it is the FORWARD direction that
  needs \<open>ooomon_cong\<close> (a tuple in the child's verdict set would have to come from some
  valuation, and congruence turns that valuation into this one, contradicting
  \<open>\<not> ooomon\<close>), and the backward direction is immediate.  The completed-set conjunct
  passes through untouched in both directions, being a statement about time-points only.\<close>

lemma oooverdicts_NegSince_qualifies:
  assumes refl: "obs_reflects \<pi> obs"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
  shows "oooverdicts \<pi> (NegSince \<alpha> I \<beta>)
       = (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<le>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{j+1..<i+1}. k \<in> compl_set \<pi> \<alpha>
                 \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs j i}"
proof -
  have setsu: "set (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) = set (fv_tra \<beta>)"
    using fv by (auto simp: sane_union_def)
  have set\<alpha>\<beta>: "set (fv_tra \<alpha>) \<subseteq> set (fv_tra \<beta>)" using fv by simp
  have subsu: "set (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) \<subseteq> set (fv_tra \<beta>)" using setsu by simp
  have fvN: "fv_tra (NegSince \<alpha> I \<beta>) = sane_union (fv_tra \<alpha>) (fv_tra \<beta>)" by (simp add: fv_tra_def)
  show ?thesis
  proof (intro equalityI subsetI)
    fix x assume "x \<in> oooverdicts \<pi> (NegSince \<alpha> I \<beta>)"
    then obtain w i where xeq: "x = (map (nth w) (fv_tra (NegSince \<alpha> I \<beta>)), i)"
      and ooomon: "ooomon \<pi> w i (NegSince \<alpha> I \<beta>)"
      unfolding oooverdicts_def by blast
    from ooomon obtain j where ji: "j \<le> i"
      and win: "all_gaps \<pi> i j (\<lambda>d. mem d I)"
      and mon\<beta>: "ooomon \<pi> w j \<beta>"
      and chain: "\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha> \<and> \<not> ooomon \<pi> w k \<alpha>" by auto
    define v where "v = map (nth w) (fv_tra \<beta>)"
    have v\<beta>: "(v, j) \<in> oooverdicts \<pi> \<beta>" unfolding oooverdicts_def v_def using mon\<beta> by blast
    have permv: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v = map (nth w) (fv_tra \<alpha>)"
      unfolding v_def by (rule perm_tuple_restrict[OF set\<alpha>\<beta>])
    have chain': "\<forall>k\<in>{j+1..<i+1}. k \<in> compl_set \<pi> \<alpha>
                    \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>"
    proof (intro ballI)
      fix k assume "k \<in> {j+1..<i+1}"
      hence kwin: "k \<in> {j <.. i}" by auto
      have kc: "k \<in> compl_set \<pi> \<alpha>" and nmon: "\<not> ooomon \<pi> w k \<alpha>" using chain kwin by auto
      have notin: "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>"
      proof
        assume "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>"
        from this[unfolded permv] obtain wk
          where tup: "map (nth wk) (fv_tra \<alpha>) = map (nth w) (fv_tra \<alpha>)"
            and monk: "ooomon \<pi> wk k \<alpha>"
          unfolding oooverdicts_def by force
        have agree: "\<forall>y \<in> FV_tra \<alpha>. wk ! y = w ! y"
          using tup by simp
        have "ooomon \<pi> w k \<alpha>" using monk ooomon_cong[OF agree] by blast
        thus False using nmon by blast
      qed
      show "k \<in> compl_set \<pi> \<alpha>
              \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>"
        using kc notin by blast
    qed
    have q: "tp_qualifies I obs j i" using tp_qualifies_window[OF refl] win by blast
    have permu: "perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v
               = map (nth w) (fv_tra (NegSince \<alpha> I \<beta>))"
      unfolding v_def fvN by (rule perm_tuple_restrict[OF subsu])
    show "x \<in> (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<le>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{j+1..<i+1}. k \<in> compl_set \<pi> \<alpha>
                 \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs j i}"
      unfolding xeq using ji v\<beta> chain' q permu by (auto intro!: image_eqI[of _ _ "(v, i)"])
  next
    fix x assume "x \<in> (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<le>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{j+1..<i+1}. k \<in> compl_set \<pi> \<alpha>
                 \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs j i}"
    then obtain v i j where xeq: "x = (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)"
      and ji: "j \<le> i" and v\<beta>: "(v, j) \<in> oooverdicts \<pi> \<beta>"
      and chain: "\<forall>k\<in>{j+1..<i+1}. k \<in> compl_set \<pi> \<alpha>
                    \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>"
      and q: "tp_qualifies I obs j i" by auto
    from v\<beta> obtain w' where veq: "v = map (nth w') (fv_tra \<beta>)"
      and mon\<beta>: "ooomon \<pi> w' j \<beta>"
      unfolding oooverdicts_def by blast
    have permv: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v = map (nth w') (fv_tra \<alpha>)"
      unfolding veq by (rule perm_tuple_restrict[OF set\<alpha>\<beta>])
    have chainw: "\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha> \<and> \<not> ooomon \<pi> w' k \<alpha>"
    proof (intro ballI)
      fix k assume "k \<in> {j <.. i}"
      hence km: "k \<in> {j+1..<i+1}" by auto
      have kc: "k \<in> compl_set \<pi> \<alpha>" using chain km by blast
      have nv: "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>" using chain km by blast
      have nmon: "\<not> ooomon \<pi> w' k \<alpha>"
      proof
        assume "ooomon \<pi> w' k \<alpha>"
        hence "(map (nth w') (fv_tra \<alpha>), k) \<in> oooverdicts \<pi> \<alpha>"
          unfolding oooverdicts_def by blast
        thus False using nv[unfolded permv] by blast
      qed
      show "k \<in> compl_set \<pi> \<alpha> \<and> \<not> ooomon \<pi> w' k \<alpha>" using kc nmon by blast
    qed
    have win: "all_gaps \<pi> i j (\<lambda>d. mem d I)"
      using tp_qualifies_window[OF refl] q by blast
    have ooomon: "ooomon \<pi> w' i (NegSince \<alpha> I \<beta>)" using ji win mon\<beta> chainw by auto
    have permu: "perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v
               = map (nth w') (fv_tra (NegSince \<alpha> I \<beta>))"
      unfolding veq fvN by (rule perm_tuple_restrict[OF subsu])
    show "x \<in> oooverdicts \<pi> (NegSince \<alpha> I \<beta>)"
      unfolding xeq permu oooverdicts_def using ooomon by blast
  qed
qed

lemma oooverdicts_NegSince_RNEGSINCE:
  assumes refl: "obs_reflects \<pi> obs"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and a1: "attrs 1 = fv_tra \<alpha>" and a2: "attrs 2 = fv_tra \<beta>"
  shows "oooverdicts \<pi> (NegSince \<alpha> I \<beta>)
       = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) `
         RNEGSINCE I obs attrs (compl_set \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
  unfolding oooverdicts_NegSince_qualifies[OF refl fv] RNEGSINCE_def a1 a2 ..

text \<open>The \<^const>\<open>NegUntil\<close> twin.  Same proof with the window and the interval test read
  with the time-point first, exactly as in \<open>oooverdicts_Until_qualifies\<close>.\<close>

lemma oooverdicts_NegUntil_qualifies:
  assumes refl: "obs_reflects \<pi> obs"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
  shows "oooverdicts \<pi> (NegUntil \<alpha> I \<beta>)
       = (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<ge>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{i ..< j}. k \<in> compl_set \<pi> \<alpha>
                 \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs i j}"
proof -
  have setsu: "set (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) = set (fv_tra \<beta>)"
    using fv by (auto simp: sane_union_def)
  have set\<alpha>\<beta>: "set (fv_tra \<alpha>) \<subseteq> set (fv_tra \<beta>)" using fv by simp
  have subsu: "set (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) \<subseteq> set (fv_tra \<beta>)" using setsu by simp
  have fvN: "fv_tra (NegUntil \<alpha> I \<beta>) = sane_union (fv_tra \<alpha>) (fv_tra \<beta>)" by (simp add: fv_tra_def)
  show ?thesis
  proof (intro equalityI subsetI)
    fix x assume "x \<in> oooverdicts \<pi> (NegUntil \<alpha> I \<beta>)"
    then obtain w i where xeq: "x = (map (nth w) (fv_tra (NegUntil \<alpha> I \<beta>)), i)"
      and ooomon: "ooomon \<pi> w i (NegUntil \<alpha> I \<beta>)"
      unfolding oooverdicts_def by blast
    from ooomon obtain j where ij: "i \<le> j"
      and win: "all_gaps \<pi> j i (\<lambda>d. mem d I)"
      and mon\<beta>: "ooomon \<pi> w j \<beta>"
      and chain: "\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> \<alpha> \<and> \<not> ooomon \<pi> w k \<alpha>"
      by auto
    define v where "v = map (nth w) (fv_tra \<beta>)"
    have v\<beta>: "(v, j) \<in> oooverdicts \<pi> \<beta>" unfolding oooverdicts_def v_def using mon\<beta> by blast
    have permv: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v = map (nth w) (fv_tra \<alpha>)"
      unfolding v_def by (rule perm_tuple_restrict[OF set\<alpha>\<beta>])
    have chain': "\<forall>k\<in>{i ..< j}. k \<in> compl_set \<pi> \<alpha>
                    \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>"
    proof (intro ballI)
      fix k assume kwin: "k \<in> {i ..< j}"
      have kc: "k \<in> compl_set \<pi> \<alpha>" and nmon: "\<not> ooomon \<pi> w k \<alpha>" using chain kwin by auto
      have notin: "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>"
      proof
        assume "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>"
        from this[unfolded permv] obtain wk
          where tup: "map (nth wk) (fv_tra \<alpha>) = map (nth w) (fv_tra \<alpha>)"
            and monk: "ooomon \<pi> wk k \<alpha>"
          unfolding oooverdicts_def by force
        have agree: "\<forall>y \<in> FV_tra \<alpha>. wk ! y = w ! y"
          using tup by simp
        have "ooomon \<pi> w k \<alpha>" using monk ooomon_cong[OF agree] by blast
        thus False using nmon by blast
      qed
      show "k \<in> compl_set \<pi> \<alpha>
              \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>"
        using kc notin by blast
    qed
    have q: "tp_qualifies I obs i j" using tp_qualifies_window[OF refl] win by blast
    have permu: "perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v
               = map (nth w) (fv_tra (NegUntil \<alpha> I \<beta>))"
      unfolding v_def fvN by (rule perm_tuple_restrict[OF subsu])
    show "x \<in> (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<ge>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{i ..< j}. k \<in> compl_set \<pi> \<alpha>
                 \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs i j}"
      unfolding xeq using ij v\<beta> chain' q permu by (auto intro!: image_eqI[of _ _ "(v, i)"])
  next
    fix x assume "x \<in> (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<ge>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{i ..< j}. k \<in> compl_set \<pi> \<alpha>
                 \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs i j}"
    then obtain v i j where xeq: "x = (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)"
      and ij: "i \<le> j" and v\<beta>: "(v, j) \<in> oooverdicts \<pi> \<beta>"
      and chain: "\<forall>k\<in>{i ..< j}. k \<in> compl_set \<pi> \<alpha>
                    \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>"
      and q: "tp_qualifies I obs i j" by auto
    from v\<beta> obtain w' where veq: "v = map (nth w') (fv_tra \<beta>)"
      and mon\<beta>: "ooomon \<pi> w' j \<beta>"
      unfolding oooverdicts_def by blast
    have permv: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v = map (nth w') (fv_tra \<alpha>)"
      unfolding veq by (rule perm_tuple_restrict[OF set\<alpha>\<beta>])
    have chainw: "\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> \<alpha> \<and> \<not> ooomon \<pi> w' k \<alpha>"
    proof (intro ballI)
      fix k assume km: "k \<in> {i ..< j}"
      have kc: "k \<in> compl_set \<pi> \<alpha>" using chain km by blast
      have nv: "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>" using chain km by blast
      have nmon: "\<not> ooomon \<pi> w' k \<alpha>"
      proof
        assume "ooomon \<pi> w' k \<alpha>"
        hence "(map (nth w') (fv_tra \<alpha>), k) \<in> oooverdicts \<pi> \<alpha>"
          unfolding oooverdicts_def by blast
        thus False using nv[unfolded permv] by blast
      qed
      show "k \<in> compl_set \<pi> \<alpha> \<and> \<not> ooomon \<pi> w' k \<alpha>" using kc nmon by blast
    qed
    have win: "all_gaps \<pi> j i (\<lambda>d. mem d I)" using q tp_qualifies_window[OF refl] by blast
    have ooomon: "ooomon \<pi> w' i (NegUntil \<alpha> I \<beta>)" using ij win mon\<beta> chainw by auto
    have permu: "perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v
               = map (nth w') (fv_tra (NegUntil \<alpha> I \<beta>))"
      unfolding veq fvN by (rule perm_tuple_restrict[OF subsu])
    show "x \<in> oooverdicts \<pi> (NegUntil \<alpha> I \<beta>)"
      unfolding xeq permu oooverdicts_def using ooomon by blast
  qed
qed

lemma oooverdicts_NegUntil_RNEGUNTIL:
  assumes refl: "obs_reflects \<pi> obs"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and a1: "attrs 1 = fv_tra \<alpha>" and a2: "attrs 2 = fv_tra \<beta>"
  shows "oooverdicts \<pi> (NegUntil \<alpha> I \<beta>)
       = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) `
         RNEGUNTIL I obs attrs (compl_set \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
  unfolding oooverdicts_NegUntil_qualifies[OF refl fv] RNEGUNTIL_def a1 a2 ..


section \<open>What an operator must produce\<close>

text \<open>Folding the two facts together: the specification a range operator for
  \<^const>\<open>NegSince\<close> has to meet is the POSITIVE \<^const>\<open>SINCE\<close> specification on the
  set-gated absent set of its alpha child, and dually for \<^const>\<open>NegUntil\<close>.  That is the
  statement the batch theorem of \<open>neg_since_op\<close> (NegSince.thy) ends in, and it says
  exactly which piece had to be redone: not the \<^const>\<open>SINCE\<close> layer, which is reusable as
  it stands, but the representation of \<^const>\<open>absent\<close>.\<close>

lemma oooverdicts_NegSince_SINCE_absent:
  assumes refl: "obs_reflects \<pi> obs"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and a1: "attrs 1 = fv_tra \<alpha>" and a2: "attrs 2 = fv_tra \<beta>"
  shows "oooverdicts \<pi> (NegSince \<alpha> I \<beta>)
       = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) `
         SINCE I obs attrs (absent (compl_set \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>)) (oooverdicts \<pi> \<beta>)"
  unfolding oooverdicts_NegSince_RNEGSINCE[OF refl fv a1 a2] RNEGSINCE_eq_SINCE ..

lemma oooverdicts_NegUntil_UNTIL_absent:
  assumes refl: "obs_reflects \<pi> obs"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and a1: "attrs 1 = fv_tra \<alpha>" and a2: "attrs 2 = fv_tra \<beta>"
  shows "oooverdicts \<pi> (NegUntil \<alpha> I \<beta>)
       = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) `
         UNTIL I obs attrs (absent (compl_set \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>)) (oooverdicts \<pi> \<beta>)"
  unfolding oooverdicts_NegUntil_RNEGUNTIL[OF refl fv a1 a2] RNEGUNTIL_eq_UNTIL ..


section \<open>The top of a completed set\<close>

definition tps_top :: "tpset \<Rightarrow> nat" where
  "tps_top t = (if set_of t = {} then 0 else Max (set_of t))"

lemma tps_top_ge:
  assumes "k \<in> set_of t"
  shows "k \<le> tps_top t"
proof -
  have ne: "set_of t \<noteq> {}" using assms by blast
  have "k \<le> Max (set_of t)" by (rule Max_ge[OF finite_set_of assms])
  thus ?thesis unfolding tps_top_def using ne by simp
qed

lemma above_tps_top:
  assumes "tps_top t < k"
  shows "k \<notin> set_of t"
proof
  assume "k \<in> set_of t"
  hence "k \<le> tps_top t" by (rule tps_top_ge)
  thus False using assms by simp
qed

section \<open>What a negated operator stores\<close>

text \<open>\<^bold>\<open>The negated operator is the positive one over the absent set.\<close>  Its pairs, their
  openness, and its records are those of the positive operator at the alpha set
  \<open>absent S\<^sub>1 A\<close>.  The breakers of a key there are its settled alpha verdicts.\<close>

lemma holes_absent: "holes S1 (absent D A) a = S1 \<inter> {k. (a, k) \<in> A} \<union> (S1 - D)"
  unfolding holes_def by auto

lemma holes_absent_sub: "S1 \<subseteq> D \<Longrightarrow> holes S1 (absent D A) a = S1 \<inter> {k. (a, k) \<in> A}"
  unfolding holes_def by auto

text \<open>\<^bold>\<open>It stores the breakers, not the absent points.\<close>  An alpha verdict is kept while some
  candidate pair through it is not closed.  This is the positive liveness of a point with no
  breakers at all, so it does not depend on the key.\<close>

definition neg_LP :: "Temporal \<Rightarrow> \<I> \<Rightarrow> (2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> tp \<Rightarrow> bool" where
  "neg_LP mode I dn obs = live_pt mode I obs (set_of (dn 1)) (set_of (dn 2)) {}"

text \<open>\<^bold>\<open>It reads the absent points off its state.\<close>  The live absent points of a key are the
  settled points that carry no stored alpha verdict and are live with the stored settled alpha
  verdicts as breakers.  A dropped alpha verdict is no live point at all, so it is never mistaken for
  an absent one.  The points are enumerated from a completed set \<open>t\<close>; the operator passes the
  alpha child's, or that set with a point it is about to settle.\<close>

lift_definition tps_list :: "tpset \<Rightarrow> nat list" is "\<lambda>xs. xs" .

lemma set_tps_list [simp]: "set (tps_list t) = set_of t"
  by transfer simp

lemma distinct_tps_list [simp]: "distinct (tps_list t)"
  by transfer simp

definition neg_run :: "Temporal \<Rightarrow> \<I> \<Rightarrow> (2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> nat list \<Rightarrow> tpset \<Rightarrow> nat list" where
  "neg_run mode I dn obs P t = filter (\<lambda>k. k \<notin> set P \<and>
     live_pt mode I obs (set_of (dn 1)) (set_of (dn 2)) (set_of (dn 1) \<inter> set P) k) (tps_list t)"

lemma distinct_neg_run: "distinct (neg_run mode I dn obs P t)"
  unfolding neg_run_def by simp

text \<open>\<^bold>\<open>The two readings agree.\<close>  The stored breakers are the live alpha verdicts, and an
  alpha verdict that is not stored is no live point, so the breakers the operator misses change no
  pair.\<close>

lemma neg_breakers_eq:
  assumes P: "set P = {k. (a, k) \<in> A \<and> LP k}"
      and mono: "\<And>k. neg_LP mode I dn obs k \<Longrightarrow> LP k"
      and S1: "set_of (dn 1) \<subseteq> D"
  shows "live_pt mode I obs (set_of (dn 1)) (set_of (dn 2)) (set_of (dn 1) \<inter> set P)
       = live_pt mode I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) (absent D A) a)"
    and "keep_wit mode I obs (set_of (dn 1)) (set_of (dn 2)) (set_of (dn 1) \<inter> set P)
       = keep_wit mode I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) (absent D A) a)"
proof -
  let ?S1 = "set_of (dn 1)" and ?S2 = "set_of (dn 2)"
  have h: "holes ?S1 (absent D A) a = ?S1 \<inter> {k. (a, k) \<in> A}" by (rule holes_absent_sub[OF S1])
  have sub: "?S1 \<inter> set P \<subseteq> holes ?S1 (absent D A) a" unfolding h using P by auto
  have dead: "\<forall>k \<in> holes ?S1 (absent D A) a - ?S1 \<inter> set P.
                \<not> live_pt mode I obs ?S1 ?S2 (?S1 \<inter> set P) k"
  proof
    fix k assume "k \<in> holes ?S1 (absent D A) a - ?S1 \<inter> set P"
    hence kA: "(a, k) \<in> A" and kP: "k \<notin> set P" and kS: "k \<in> ?S1" unfolding h by auto
    have nLP: "\<not> neg_LP mode I dn obs k" using kA kP P mono by blast
    show "\<not> live_pt mode I obs ?S1 ?S2 (?S1 \<inter> set P) k"
    proof
      assume "live_pt mode I obs ?S1 ?S2 (?S1 \<inter> set P) k"
      hence "live_pt mode I obs ?S1 ?S2 {} k"
        by (rule live_pt_mono[rotated 4]) auto
      thus False using nLP unfolding neg_LP_def by simp
    qed
  qed
  show "live_pt mode I obs ?S1 ?S2 (?S1 \<inter> set P) = live_pt mode I obs ?S1 ?S2 (holes ?S1 (absent D A) a)"
    by (rule live_extra_breakers(1)[OF sub dead, symmetric])
  show "keep_wit mode I obs ?S1 ?S2 (?S1 \<inter> set P) = keep_wit mode I obs ?S1 ?S2 (holes ?S1 (absent D A) a)"
    by (rule live_extra_breakers(3)[OF sub dead, symmetric])
qed

text \<open>So the absent points the operator reads are the live absent points of the positive operator
  over the absent set.\<close>

lemma neg_run_set:
  assumes P: "set P = {k. (a, k) \<in> A \<and> LP k}"
      and mono: "\<And>k. neg_LP mode I dn obs k \<Longrightarrow> LP k"
      and S1: "set_of (dn 1) \<subseteq> set_of t"
  shows "set (neg_run mode I dn obs P t)
       = {k. (a, k) \<in> absent (set_of t) A \<and>
             live_pt mode I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) (absent (set_of t) A) a) k}"
proof -
  let ?S1 = "set_of (dn 1)" and ?S2 = "set_of (dn 2)"
  have eq: "live_pt mode I obs ?S1 ?S2 (?S1 \<inter> set P)
          = live_pt mode I obs ?S1 ?S2 (holes ?S1 (absent (set_of t) A) a)"
    by (rule neg_breakers_eq(1)[where dn=dn, OF P mono S1])
  show ?thesis
  proof (intro set_eqI iffI)
    fix k assume "k \<in> set (neg_run mode I dn obs P t)"
    hence kt: "k \<in> set_of t" and kP: "k \<notin> set P" and lv: "live_pt mode I obs ?S1 ?S2 (?S1 \<inter> set P) k"
      unfolding neg_run_def by auto
    have kA: "(a, k) \<notin> A"
    proof
      assume "(a, k) \<in> A"
      hence "\<not> neg_LP mode I dn obs k" using kP P mono by blast
      moreover have "live_pt mode I obs ?S1 ?S2 {} k"
        using lv by (rule live_pt_mono[rotated 4]) auto
      ultimately show False unfolding neg_LP_def by simp
    qed
    show "k \<in> {k. (a, k) \<in> absent (set_of t) A \<and>
             live_pt mode I obs ?S1 ?S2 (holes ?S1 (absent (set_of t) A) a) k}"
      using kt kA lv eq by simp
  next
    fix k assume "k \<in> {k. (a, k) \<in> absent (set_of t) A \<and>
             live_pt mode I obs ?S1 ?S2 (holes ?S1 (absent (set_of t) A) a) k}"
    hence kt: "k \<in> set_of t" and kA: "(a, k) \<notin> A"
      and lv: "live_pt mode I obs ?S1 ?S2 (holes ?S1 (absent (set_of t) A) a) k" by auto
    have kP: "k \<notin> set P" using kA P by blast
    show "k \<in> set (neg_run mode I dn obs P t)"
      unfolding neg_run_def using kt kP lv eq by simp
  qed
qed

section \<open>The invariant\<close>

text \<open>\<^bold>\<open>The positive invariant at the absent set, with the breakers stored.\<close>  The records are
  those of the positive operator over \<open>absent D A\<close>; the list a key stores is its live alpha
  verdicts (\<open>LP\<close>), which are breakers of the absent set rather than points of it.  The
  projection of a record's beta tuple to its key is stated in the cell.\<close>

definition "wf_neg_gc mode LB LP D ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs \<longleftrightarrow>
  proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  (\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b) \<and>
  distinct (back_index_all_\<alpha> back_index) \<and>
  (\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
    Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                    wf_Sats mode (LB \<alpha>_key) proj I obs (absent D ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True)
      \<and> \<alpha>_key \<in> fst ` set back_index
      \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
      \<and> set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LP i}
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LP i} = {}) \<and>
  (\<forall>b j. (b, j) \<in> ooov\<beta> \<and> LB (proj b) j \<longrightarrow>
     (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats))"

lemmas wf_neg_gc_unfold = wf_neg_gc_def

lemma stored_alphas_neg:
  assumes wf: "wf_neg_gc mode LB LP D ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
  shows "set (case sats_seqs a of None \<Rightarrow> [] | Some (_, P) \<Rightarrow> P) = {k. (a, k) \<in> ooov\<alpha> \<and> LP k}"
    and "stored_alphas sats_seqs a = {k. (a, k) \<in> ooov\<alpha> \<and> LP k}"
proof -
  from wf[unfolded wf_neg_gc_def] have PK: "case sats_seqs a of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner undefined of
        Some sats \<Rightarrow> undefined \<in> fst ` ooov\<beta> \<and> a = proj undefined
                    \<and> wf_Sats mode (LB a) proj I obs (absent D ooov\<alpha>) ooov\<beta> undefined sats
      | None \<Rightarrow> True) \<and> a \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> a back_index) = dom inner
        \<and> set pseq = {i. (a, i) \<in> ooov\<alpha> \<and> LP i}
    | None \<Rightarrow> a \<notin> fst ` set back_index \<and> {i. (a, i) \<in> ooov\<alpha> \<and> LP i} = {}"
    by blast
  show "set (case sats_seqs a of None \<Rightarrow> [] | Some (_, P) \<Rightarrow> P) = {k. (a, k) \<in> ooov\<alpha> \<and> LP k}"
    using PK by (auto split: option.splits)
  thus "stored_alphas sats_seqs a = {k. (a, k) \<in> ooov\<alpha> \<and> LP k}"
    unfolding stored_alphas_def by (auto split: option.splits)
qed

text \<open>\<^bold>\<open>The collector keeps the invariant\<close>, exactly as for the positive operators: it keeps
  the live breakers and the alive records, and liveness only shrinks.\<close>

lemma clean_up_temporal_preserves_wf_neg_gc:
  assumes wf: "wf_neg_gc mode LB LP D ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and cu: "(back_index', sats_seqs') = clean_up_temporal LB' (\<lambda>_. LP') back_index sats_seqs"
      and monoB: "\<And>a j. LB' a j \<Longrightarrow> LB a j"
      and monoA: "\<And>k. LP' k \<Longrightarrow> LP k"
      and wfobs: "wf_obs_seq obs"
  shows "wf_neg_gc mode LB' LP' D ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index' sats_seqs'"
proof -
  note wfd = wf[unfolded wf_neg_gc_unfold]
  have cu': "clean_up_temporal LB' (\<lambda>_. LP') back_index sats_seqs = (back_index', sats_seqs')" using cu by simp
  have bdom: "fst ` set back_index' = dom sats_seqs'" by (rule clean_up_temporal_back_index_dom[OF cu'])
  have preall: "\<forall>a b. case sats_seqs a of
      Some (inn, ps) \<Rightarrow> distinct ps \<and> (case inn b of
          Some s \<Rightarrow> b \<in> fst ` ooov\<beta> \<and> a = proj b \<and> wf_Sats mode (LB a) proj I obs (absent D ooov\<alpha>) ooov\<beta> b s
        | None \<Rightarrow> True)
        \<and> a \<in> fst ` set back_index \<and> set (back_index_all_\<beta> a back_index) = dom inn
        \<and> set ps = {i. (a, i) \<in> ooov\<alpha> \<and> LP i}
    | None \<Rightarrow> a \<notin> fst ` set back_index \<and> {i. (a, i) \<in> ooov\<alpha> \<and> LP i} = {}"
    using wfd by blast
  have dba: "distinct (back_index_all_\<alpha> back_index')"
  proof -
    let ?per\<alpha> = "\<lambda>a. case sats_seqs a of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow>
        (let psC = filter LP' ps;
             (bsC, inC) = clean_up_inner_mapping (LB' a) (back_index_all_\<beta> a back_index) inn
         in if bsC = [] \<and> psC = [] then None else Some ((a, bsC), (inC, psC)))"
    have bi: "back_index' = map fst (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index))))"
      using cu' by (simp add: clean_up_temporal_def Let_def)
    have cond: "\<And>a. a \<in> set (back_index_all_\<alpha> back_index) \<Longrightarrow> ?per\<alpha> a \<noteq> None \<Longrightarrow> fst (fst (the (?per\<alpha> a))) = a"
      by (auto split: option.splits prod.splits if_splits simp: Let_def)
    have "back_index_all_\<alpha> back_index' = map (\<lambda>e. fst (fst e)) (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index))))"
      unfolding bi by (simp add: back_index_all_\<alpha>_def o_def case_prod_beta)
    also have "\<dots> = filter (\<lambda>a. ?per\<alpha> a \<noteq> None) (back_index_all_\<alpha> back_index)"
      by (rule map_fstfst_clean_eq_filter[OF cond])
    finally have eq: "back_index_all_\<alpha> back_index' = filter (\<lambda>a. ?per\<alpha> a \<noteq> None) (back_index_all_\<alpha> back_index)" .
    have "distinct (back_index_all_\<alpha> back_index)" using wfd by blast
    thus ?thesis unfolding eq by (simp add: distinct_filter)
  qed
  show ?thesis unfolding wf_neg_gc_unfold
  proof (intro conjI)
    show "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" using wfd by blast
    show "attrs (1::2) = fv_tra \<alpha>" using wfd by blast
    show "attrs (2::2) = fv_tra \<beta>" using wfd by blast
    show "\<forall>(a, bs)\<in>set back_index'. \<forall>b\<in>set bs. a = proj b"
    proof safe
      fix a bs b assume abm: "(a, bs) \<in> set back_index'" and bm: "b \<in> set bs"
      from clean_up_temporal_back_index_lookup[OF cu' abm] obtain inner pseq inner' where
        ci: "(bs, inner') = clean_up_inner_mapping (LB' a) (back_index_all_\<beta> a back_index) inner" by blast
      from clean_up_inner_mapping_betas_subset[OF ci[symmetric]] bm have "b \<in> set (back_index_all_\<beta> a back_index)" by auto
      from back_index_all_\<beta>_mem[OF this] obtain vals where abi: "(a, vals) \<in> set back_index" and bvals: "b \<in> set vals" by blast
      have "\<forall>(x, vs)\<in>set back_index. \<forall>v\<in>set vs. x = proj v" using wfd by blast
      with abi bvals show "a = proj b" by fastforce
    qed
    show "distinct (back_index_all_\<alpha> back_index')" by (rule dba)
    show "\<forall>\<alpha>_key \<beta>_key. case sats_seqs' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats mode (LB' \<alpha>_key) proj I obs (absent D ooov\<alpha>) ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> True)
          \<and> \<alpha>_key \<in> fst ` set back_index' \<and> set (back_index_all_\<beta> \<alpha>_key back_index') = dom inner
          \<and> set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LP' i}
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index' \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LP' i} = {}"
    proof (intro allI)
      fix \<alpha>_key \<beta>_key
      show "case sats_seqs' \<alpha>_key of
          Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
              Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats mode (LB' \<alpha>_key) proj I obs (absent D ooov\<alpha>) ooov\<beta> \<beta>_key sats
            | None \<Rightarrow> True)
            \<and> \<alpha>_key \<in> fst ` set back_index' \<and> set (back_index_all_\<beta> \<alpha>_key back_index') = dom inner
            \<and> set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LP' i}
        | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index' \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LP' i} = {}"
      proof (cases "sats_seqs' \<alpha>_key")
        case None
        note lk = None
        hence "\<alpha>_key \<notin> dom sats_seqs'" by (simp add: domIff)
        hence \<alpha>nbi: "\<alpha>_key \<notin> fst ` set back_index'" using bdom by simp
        have pk: "case sats_seqs \<alpha>_key of
             Some (inn, ps) \<Rightarrow> distinct ps \<and> (case inn \<beta>_key of
                 Some s \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats mode (LB \<alpha>_key) proj I obs (absent D ooov\<alpha>) ooov\<beta> \<beta>_key s
               | None \<Rightarrow> True)
               \<and> \<alpha>_key \<in> fst ` set back_index \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inn
               \<and> set ps = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LP i}
           | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LP i} = {}"
          using preall by blast
        have empty: "{i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LP' i} = {}"
        proof (cases "sats_seqs \<alpha>_key")
          case None
          hence "{i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LP i} = {}" using pk by simp
          thus ?thesis using monoA by blast
        next
          case (Some ip)
          obtain inner pseq where ipe: "ip = (inner, pseq)" by (cases ip)
          with Some have mp: "sats_seqs \<alpha>_key = Some (inner, pseq)" by simp
          have inbi: "\<alpha>_key \<in> fst ` set back_index" using pk mp by simp
          hence in\<alpha>s: "\<alpha>_key \<in> set (back_index_all_\<alpha> back_index)" by (simp add: set_back_index_all_\<alpha>)
          have setp: "set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LP i}" using pk mp by simp
          have "filter LP' pseq = []"
            by (rule clean_up_temporal_dropped_pseq_empty[OF cu' lk in\<alpha>s mp])
          thus ?thesis using setp monoA by (auto simp: filter_empty_conv)
        qed
        from lk \<alpha>nbi empty show ?thesis by simp
      next
        case (Some ip)
        obtain inner' pseq' where ipe: "ip = (inner', pseq')" by (cases ip)
        with Some have lk: "sats_seqs' \<alpha>_key = Some (inner', pseq')" by simp
        from clean_up_temporal_mapping_lookup[OF cu' lk] obtain inner pseq \<beta>s' where
          mp: "sats_seqs \<alpha>_key = Some (inner, pseq)"
          and psq: "pseq' = filter LP' pseq"
          and ci: "(\<beta>s', inner') = clean_up_inner_mapping (LB' \<alpha>_key) (back_index_all_\<beta> \<alpha>_key back_index) inner"
          by blast
        have pre\<alpha>\<beta>: "distinct pseq \<and> (case inner \<beta>_key of
                Some s \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats mode (LB \<alpha>_key) proj I obs (absent D ooov\<alpha>) ooov\<beta> \<beta>_key s
              | None \<Rightarrow> True)
              \<and> \<alpha>_key \<in> fst ` set back_index \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
              \<and> set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LP i}"
          using preall[rule_format, of \<alpha>_key \<beta>_key] mp by simp
        have wfinner: "\<And>b s. inner b = Some s \<Longrightarrow> wf_Sats mode (LB \<alpha>_key) proj I obs (absent D ooov\<alpha>) ooov\<beta> b s"
        proof -
          fix b s assume B: "inner b = Some s"
          from preall[rule_format, of \<alpha>_key b] mp B
          show "wf_Sats mode (LB \<alpha>_key) proj I obs (absent D ooov\<alpha>) ooov\<beta> b s"
            by (simp only: option.case prod.case) blast
        qed
        have dpseq': "distinct pseq'" using psq pre\<alpha>\<beta> by simp
        have inbi: "\<alpha>_key \<in> fst ` set back_index'" using lk bdom by (auto simp: domIff)
        have pseqrel: "set pseq' = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LP' i}"
          using psq pre\<alpha>\<beta> monoA by auto
        have innercase: "case inner' \<beta>_key of
              Some s \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats mode (LB' \<alpha>_key) proj I obs (absent D ooov\<alpha>) ooov\<beta> \<beta>_key s
            | None \<Rightarrow> True"
        proof (cases "inner' \<beta>_key")
          case None thus ?thesis by simp
        next
          case (Some s)
          from clean_up_inner_mapping_dom[OF ci[symmetric] Some] obtain so where iso: "inner \<beta>_key = Some so" by blast
          have memb: "\<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key" using pre\<alpha>\<beta> iso by (simp split: option.splits)
          have "wf_Sats mode (LB' \<alpha>_key) proj I obs (absent D ooov\<alpha>) ooov\<beta> \<beta>_key s"
            by (rule clean_up_inner_mapping_preserves_wf_Sats[OF ci[symmetric] wfinner monoB wfobs Some])
          with memb Some show ?thesis by simp
        qed
        have g1: "set (back_index_all_\<beta> \<alpha>_key back_index') = dom inner'"
        proof -
          from inbi obtain bs0 where mem0: "(\<alpha>_key, bs0) \<in> set back_index'" by (auto simp: image_iff)
          from clean_up_temporal_back_index_lookup[OF cu' mem0] obtain inner0 pseq0 inner'0 where
            mp0: "sats_seqs \<alpha>_key = Some (inner0, pseq0)"
            and ci0: "(bs0, inner'0) = clean_up_inner_mapping (LB' \<alpha>_key) (back_index_all_\<beta> \<alpha>_key back_index) inner0" by blast
          from mp0 mp have ie0: "inner0 = inner" by simp
          have bbs: "bs0 = \<beta>s'" using ci0 ci ie0 by (metis Pair_inject)
          have "back_index_all_\<beta> \<alpha>_key back_index' = bs0" by (rule back_index_all_\<beta>_distinct_eq[OF mem0 dba])
          hence "back_index_all_\<beta> \<alpha>_key back_index' = \<beta>s'" using bbs by simp
          moreover have "dom inner' = set \<beta>s'" by (rule clean_up_inner_mapping_dom_eq[OF ci[symmetric]])
          ultimately show ?thesis by simp
        qed
        show ?thesis using lk dpseq' innercase inbi pseqrel g1 by (simp split: option.splits)
      qed
    qed
    show "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> LB' (proj b) j \<longrightarrow>
        (\<exists>inner pseq sats. sats_seqs' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    proof (intro allI impI, elim conjE)
      fix b j assume bj: "(b, j) \<in> ooov\<beta>" and aj_new: "LB' (proj b) j"
      have aj_old: "LB (proj b) j" by (rule monoB[OF aj_new])
      have OLDdt: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> LB (proj b) j \<longrightarrow>
          (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)" using wfd by blast
      from OLDdt bj aj_old obtain inner_b pseq_b sats_b where
        sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b" by blast
      have wfsb: "wf_Sats mode (LB (proj b)) proj I obs (absent D ooov\<alpha>) ooov\<beta> b sats_b"
        using preall[rule_format, of "proj b" b] sqb innb by (simp split: option.splits)
      have dompk: "set (back_index_all_\<beta> (proj b) back_index) = dom inner_b"
        using preall[rule_format, of "proj b" b] sqb by simp
      have projbi: "proj b \<in> fst ` set back_index"
        using preall[rule_format, of "proj b" b] sqb by simp
      have cov: "(\<exists>s\<in>set (active sats_b). j \<in> {lowest_tp s..highest_tp s}) \<or> (\<exists>s\<in>set (parked sats_b). beta_tp s = j)"
        by (rule wf_Sats_witness_record[OF wfsb bj aj_old])
      have alive_sat: "(\<exists>s\<in>set (active sats_b). alive_act (LB' (proj b)) s) \<or> (\<exists>s\<in>set (parked sats_b). alive_park (LB' (proj b)) s)"
        using cov aj_new by (auto simp: alive_act_def alive_park_def)
      from clean_up_sats_alive_survives[OF alive_sat] obtain sats_b' where
        cs: "clean_up_sats (LB' (proj b)) b sats_b = Some (b, sats_b')" by blast
      have bin: "b \<in> set (back_index_all_\<beta> (proj b) back_index)" using innb dompk by auto
      obtain \<beta>s' inner'_im where ci: "clean_up_inner_mapping (LB' (proj b)) (back_index_all_\<beta> (proj b) back_index) inner_b = (\<beta>s', inner'_im)"
        by fastforce
      from clean_up_inner_mapping_survivor[OF ci bin innb cs]
      have b\<beta>s': "b \<in> set \<beta>s'" and innim: "inner'_im b \<noteq> None" by auto
      have ain\<alpha>: "proj b \<in> set (back_index_all_\<alpha> back_index)" using projbi by (simp add: set_back_index_all_\<alpha>)
      have bsne: "\<beta>s' \<noteq> []" using b\<beta>s' by auto
      have "proj b \<in> fst ` set back_index'"
        by (rule clean_up_temporal_key_survives[OF cu' ain\<alpha> sqb ci bsne])
      hence "proj b \<in> dom sats_seqs'" using bdom by simp
      then obtain inner'' pseq'' where ss': "sats_seqs' (proj b) = Some (inner'', pseq'')" by auto
      from clean_up_temporal_mapping_lookup[OF cu' ss'] obtain inner2 pseq2 \<beta>s2 where
        mp2: "sats_seqs (proj b) = Some (inner2, pseq2)"
        and ci2: "(\<beta>s2, inner'') = clean_up_inner_mapping (LB' (proj b)) (back_index_all_\<beta> (proj b) back_index) inner2" by blast
      have "inner2 = inner_b" using mp2 sqb by simp
      with ci2 ci have "inner'' = inner'_im" by (metis Pair_inject)
      hence "inner'' b \<noteq> None" using innim by simp
      then obtain sats'' where "inner'' b = Some sats''" by auto
      thus "\<exists>inner pseq sats. sats_seqs' (proj b) = Some (inner, pseq) \<and> inner b = Some sats" using ss' by blast
    qed
  qed
qed

section \<open>The operations\<close>

text \<open>What a key stores, as a list, and the witness test the operator reads off it.\<close>

definition neg_stored :: "'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a list \<Rightarrow> nat list" where
  "neg_stored sats a = (case sats a of None \<Rightarrow> [] | Some (_, P) \<Rightarrow> P)"

lemma set_neg_stored: "set (neg_stored sats a) = stored_alphas sats a"
  unfolding neg_stored_def stored_alphas_def by (auto split: option.splits)

definition op_LB_neg :: "Temporal \<Rightarrow> \<I> \<Rightarrow> (2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> bool" where
  "op_LB_neg mode I dn obs sats a =
     keep_wit mode I obs (set_of (dn 1)) (set_of (dn 2)) (set_of (dn 1) \<inter> stored_alphas sats a)"

lemma neg_stored_inv:
  assumes wf: "wf_neg_gc mode LB LP D A B \<alpha> \<beta> proj I obs0 attrs back_index sats"
  shows "set (neg_stored sats a) = {k. (a, k) \<in> A \<and> LP k}"
  using stored_alphas_neg(2)[OF wf] by (simp add: set_neg_stored)

lemma op_LB_neg_eq:
  assumes wf: "wf_neg_gc mode LB LP (set_of (dn 1)) A B \<alpha> \<beta> proj I obs0 attrs back_index sats"
      and mono: "\<And>k. neg_LP mode I dn obs k \<Longrightarrow> LP k"
  shows "op_LB_neg mode I dn obs sats a
       = keep_wit mode I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) (absent (set_of (dn 1)) A) a)"
  unfolding op_LB_neg_def set_neg_stored[symmetric]
  by (rule neg_breakers_eq(2)[where dn=dn, OF neg_stored_inv[OF wf] mono order_refl])

text \<open>\<^bold>\<open>A beta verdict\<close> is inserted as by the positive operator, at the run list the
  operator reads off its state.\<close>

definition insert_neg_beta :: "Temporal \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> nat list \<Rightarrow>
    'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<times> nat list" where
  "insert_neg_beta mode \<alpha>_key \<beta>_key tp I obs ps mapping = (case mapping \<alpha>_key of
     Some (inner, P) \<Rightarrow> (let sats = (case inner \<beta>_key of Some s \<Rightarrow> s | None \<Rightarrow> Sats [] []);
                             (sats', out) = insert_beta_in_sats sats mode tp I obs ps
                         in (mapping(\<alpha>_key \<mapsto> (inner(\<beta>_key \<mapsto> sats'), P)), out))
   | None \<Rightarrow> (let (sats', out) = insert_beta_in_sats (Sats [] []) mode tp I obs ps
              in (mapping(\<alpha>_key \<mapsto> ((Map.empty)(\<beta>_key \<mapsto> sats'), [])), out)))"

text \<open>\<^bold>\<open>A settled alpha time-point\<close> is an absent point for every key with no alpha verdict
  there: each stored key updates its records as the positive operator does for an arriving alpha
  verdict, at the run list that includes the point.  Liveness is still read before the point is
  settled.\<close>

definition neg_settle_alpha :: "Temporal \<Rightarrow> \<I> \<Rightarrow> (2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> nat \<Rightarrow>
    ('a list \<times> 'a list list) list \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<times> ('a list \<times> nat list) list" where
  "neg_settle_alpha mode I dn obs c back_index mapping = (let
     \<alpha>s = back_index_all_\<alpha> back_index;
     res = map (\<lambda>\<alpha>. case mapping \<alpha> of None \<Rightarrow> undefined | Some (inner, P) \<Rightarrow> (let
           ps = neg_run mode I dn obs P (tps_insert c (dn 1));
           \<beta>s = back_index_all_\<beta> \<alpha> back_index;
           new_inner = map (\<lambda>\<beta>. (case inner \<beta> of
                      None \<Rightarrow> (Sats [] [], [])
                    | Some sats \<Rightarrow> update_alpha_sats mode sats ps obs I)) \<beta>s
          in ((map_of (zip \<beta>s (map fst new_inner)), P), zip \<beta>s (map snd new_inner)))) \<alpha>s
   in (map_of (zip \<alpha>s (map fst res)), concat (map snd res)))"

lemma neg_settle_alpha_dom:
  "(fst (neg_settle_alpha mode I dn obs c back_index sats) \<alpha>_key = None)
     = (\<alpha>_key \<notin> fst ` set back_index)"
  by (simp add: neg_settle_alpha_def Let_def map_of_zip_map set_back_index_all_\<alpha>)

lemma neg_settle_alpha_lookup:
  assumes a: "sats \<alpha>_key = Some (inner, P)" and m: "\<alpha>_key \<in> fst ` set back_index"
  shows "fst (neg_settle_alpha mode I dn obs c back_index sats) \<alpha>_key
       = Some (map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
              (map (\<lambda>\<beta>. fst (case inner \<beta> of None \<Rightarrow> (Sats [] [], [])
                     | Some s \<Rightarrow> update_alpha_sats mode s (neg_run mode I dn obs P (tps_insert c (dn 1))) obs I))
                   (back_index_all_\<beta> \<alpha>_key back_index))), P)"
  using a m by (simp add: neg_settle_alpha_def Let_def map_of_zip_map set_back_index_all_\<alpha> comp_def)

section \<open>An alpha verdict\<close>

text \<open>An alpha verdict lands at a time-point the alpha child has not settled, so the absent set
  does not move: the records stay as they are, and the verdict is stored as a breaker if it is
  live.\<close>

lemma absent_insert_unsettled: "i \<notin> D \<Longrightarrow> absent D (insert (v, i) A) = absent D A"
  unfolding absent_def by auto

lemma back_index_all_\<beta>_nonkey: "a \<notin> fst ` set back_index \<Longrightarrow> back_index_all_\<beta> a back_index = []"
proof -
  assume "a \<notin> fst ` set back_index"
  hence "find (\<lambda>(val, _). val = a) back_index = None" by (force simp: find_None_iff)
  thus ?thesis by (simp add: back_index_all_\<beta>_def)
qed

lemma wf_neg_gc_insert_alpha_dead:
  assumes wf: "wf_neg_gc mode LB LP D A B \<alpha> \<beta> proj I obs attrs back_index sats"
      and nc: "i \<notin> D" and dead: "\<not> LP i"
  shows "wf_neg_gc mode LB LP D (insert (v, i) A) B \<alpha> \<beta> proj I obs attrs back_index sats"
proof -
  have ab: "absent D (insert (v, i) A) = absent D A" by (rule absent_insert_unsettled[OF nc])
  have st: "\<And>a. {k. (a, k) \<in> insert (v, i) A \<and> LP k} = {k. (a, k) \<in> A \<and> LP k}" using dead by auto
  show ?thesis using wf unfolding wf_neg_gc_def ab st .
qed

lemma wf_neg_gc_insert_alpha_live:
  assumes wf: "wf_neg_gc mode LB LP D A B \<alpha> \<beta> proj I obs attrs back_index sats"
      and nc: "i \<notin> D" and live: "LP i"
  shows "wf_neg_gc mode LB LP D (insert (v, i) A) B \<alpha> \<beta> proj I obs attrs (back_index_add_\<alpha> v back_index)
           (insert_neg_alpha v i obs I (back_index_add_\<alpha> v back_index) sats)"
proof -
  let ?bi' = "back_index_add_\<alpha> v back_index"
  let ?ss' = "insert_neg_alpha v i obs I ?bi' sats"
  have ab: "absent D (insert (v, i) A) = absent D A" by (rule absent_insert_unsettled[OF nc])
  note W = wf[unfolded wf_neg_gc_def]
  have C: "\<And>a b. case sats a of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner b of
          Some s \<Rightarrow> b \<in> fst ` B \<and> a = proj b \<and> wf_Sats mode (LB a) proj I obs (absent D A) B b s
        | None \<Rightarrow> True)
        \<and> a \<in> fst ` set back_index \<and> set (back_index_all_\<beta> a back_index) = dom inner
        \<and> set pseq = {k. (a, k) \<in> A \<and> LP k}
    | None \<Rightarrow> a \<notin> fst ` set back_index \<and> {k. (a, k) \<in> A \<and> LP k} = {}"
    using W by blast
  have G: "\<forall>b j. (b, j) \<in> B \<and> LB (proj b) j \<longrightarrow>
     (\<exists>inner pseq sats'. sats (proj b) = Some (inner, pseq) \<and> inner b = Some sats')"
    using W by blast
  have keys: "\<And>a. (a \<in> fst ` set ?bi') = (a = v \<or> a \<in> fst ` set back_index)"
    by (simp add: back_index_add_\<alpha>_dom)
  have cell: "case ?ss' a of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner b of
          Some s \<Rightarrow> b \<in> fst ` B \<and> a = proj b \<and> wf_Sats mode (LB a) proj I obs (absent D A) B b s
        | None \<Rightarrow> True)
        \<and> a \<in> fst ` set ?bi' \<and> set (back_index_all_\<beta> a ?bi') = dom inner
        \<and> set pseq = {k. (a, k) \<in> insert (v, i) A \<and> LP k}
    | None \<Rightarrow> a \<notin> fst ` set ?bi' \<and> {k. (a, k) \<in> insert (v, i) A \<and> LP k} = {}" for a b
  proof (cases "a = v")
    case False
    have eq: "?ss' a = sats a" using False by (simp add: insert_neg_alpha_def split: option.splits)
    have st: "{k. (a, k) \<in> insert (v, i) A \<and> LP k} = {k. (a, k) \<in> A \<and> LP k}" using False by auto
    show ?thesis using C[of a b] False unfolding eq st keys by (auto split: option.splits prod.splits)
  next
    case True
    show ?thesis
    proof (cases "sats v")
      case None
      have nk: "v \<notin> fst ` set back_index" and e: "{k. (v, k) \<in> A \<and> LP k} = {}"
        using C[of v b] None by simp_all
      have eq: "?ss' v = Some (Map.empty, [i])" using None by (simp add: insert_neg_alpha_def)
      have bv: "back_index_all_\<beta> v ?bi' = []" using back_index_all_\<beta>_nonkey[OF nk] by simp
      have st: "{k. (v, k) \<in> insert (v, i) A \<and> LP k} = {i}" using e live by auto
      show ?thesis using True eq bv st keys by simp
    next
      case (Some x)
      obtain inner P where sv: "sats v = Some (inner, P)" using Some by (cases x) auto
      have eq: "?ss' v = Some (inner, List.insert i P)" using sv by (simp add: insert_neg_alpha_def)
      have st: "{k. (v, k) \<in> insert (v, i) A \<and> LP k} = insert i {k. (v, k) \<in> A \<and> LP k}" using live by auto
      show ?thesis using C[of v b] True sv eq st keys by (auto split: option.splits)
    qed
  qed
  have G': "\<forall>b j. (b, j) \<in> B \<and> LB (proj b) j \<longrightarrow>
     (\<exists>inner pseq sats'. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats')"
  proof (intro allI impI)
    fix b j assume "(b, j) \<in> B \<and> LB (proj b) j"
    then obtain inner pseq s where sq: "sats (proj b) = Some (inner, pseq)" and ib: "inner b = Some s"
      using G by blast
    show "\<exists>inner pseq sats'. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats'"
      using sq ib by (cases "proj b = v") (auto simp: insert_neg_alpha_def split: option.splits)
  qed
  show ?thesis unfolding wf_neg_gc_def ab
  proof (intro conjI)
    show "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>" using W by blast+
    show "\<forall>(a, bs)\<in>set ?bi'. \<forall>b\<in>set bs. a = proj b" by (rule back_index_add_\<alpha>_proj) (use W in blast)
    show "distinct (back_index_all_\<alpha> ?bi')" by (rule back_index_add_\<alpha>_distinct_all_\<alpha>) (use W in blast)
  qed (use cell G' in blast)+
qed

section \<open>The view as a positive state\<close>

text \<open>Replacing each stored list by the run list read off it gives a state of the positive
  operator over the absent set, except that a key with no entry has no run list.  The liveness of
  alpha points in the view is therefore restricted to the stored keys.  Events that leave the
  stored lists alone are proved through the view, citing the positive operator.\<close>

definition neg_view :: "Temporal \<Rightarrow> \<I> \<Rightarrow> (2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> tpset \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a \<alpha>_\<beta>_mapping" where
  "neg_view mode I dn obs t sats = (\<lambda>a. map_option (\<lambda>(inner, P). (inner, neg_run mode I dn obs P t)) (sats a))"

lemma neg_view_Some_iff:
  "neg_view mode I dn obs t sats a = Some (inner, ps) \<longleftrightarrow>
     (\<exists>P. sats a = Some (inner, P) \<and> ps = neg_run mode I dn obs P t)"
  unfolding neg_view_def by (cases "sats a") auto

lemma neg_view_None_iff [simp]: "neg_view mode I dn obs t sats a = None \<longleftrightarrow> sats a = None"
  unfolding neg_view_def by simp

lemma wf_neg_gc_view:
  assumes wf: "wf_neg_gc mode LB LP (set_of t) A B \<alpha> \<beta> proj I obs0 attrs back_index sats"
      and mono: "\<And>k. neg_LP mode I dn obs k \<Longrightarrow> LP k"
      and S1: "set_of (dn 1) \<subseteq> set_of t"
  shows "wf_temporal_gc mode LB
           (\<lambda>a k. sats a \<noteq> None \<and> live_pt mode I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) (absent (set_of t) A) a) k)
           (absent (set_of t) A) B \<alpha> \<beta> proj I obs0 attrs back_index (neg_view mode I dn obs t sats)"
proof -
  let ?L = "\<lambda>a k. live_pt mode I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) (absent (set_of t) A) a) k"
  note W = wf[unfolded wf_neg_gc_def]
  have run: "set (neg_run mode I dn obs P t) = {k. (a, k) \<in> absent (set_of t) A \<and> ?L a k}"
    if "sats a = Some (inner, P)" for a inner P
    by (rule neg_run_set[where dn=dn, OF _ mono S1]) (use stored_alphas_neg(1)[OF wf, of a] that in simp)
  have C: "case sats a of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner b of
          Some s \<Rightarrow> b \<in> fst ` B \<and> a = proj b \<and> wf_Sats mode (LB a) proj I obs0 (absent (set_of t) A) B b s
        | None \<Rightarrow> True)
        \<and> a \<in> fst ` set back_index \<and> set (back_index_all_\<beta> a back_index) = dom inner
        \<and> set pseq = {k. (a, k) \<in> A \<and> LP k}
    | None \<Rightarrow> a \<notin> fst ` set back_index \<and> {k. (a, k) \<in> A \<and> LP k} = {}" for a b
    using W by blast
  have C': "case neg_view mode I dn obs t sats a of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner b of
          Some s \<Rightarrow> b \<in> fst ` B \<and> wf_Sats mode (LB a) proj I obs0 (absent (set_of t) A) B b s
        | None \<Rightarrow> True)
        \<and> a \<in> fst ` set back_index \<and> set (back_index_all_\<beta> a back_index) = dom inner
        \<and> set pseq = {k. (a, k) \<in> absent (set_of t) A \<and> (sats a \<noteq> None \<and> ?L a k)}
    | None \<Rightarrow> a \<notin> fst ` set back_index
        \<and> {k. (a, k) \<in> absent (set_of t) A \<and> (sats a \<noteq> None \<and> ?L a k)} = {}" for a b
  proof (cases "sats a")
    case None thus ?thesis using C[of a b] by (simp add: neg_view_def)
  next
    case (Some x)
    obtain inner P where sa: "sats a = Some (inner, P)" using Some by (cases x) auto
    show ?thesis using C[of a b] sa run[OF sa]
      by (auto simp: neg_view_def distinct_neg_run split: option.splits)
  qed
  show ?thesis unfolding wf_temporal_gc_def
  proof (intro conjI)
    show "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>"
      "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b" "distinct (back_index_all_\<alpha> back_index)"
      using W by blast+
    show "\<forall>b j. (b, j) \<in> B \<and> LB (proj b) j \<longrightarrow>
        (\<exists>inner pseq sats'. neg_view mode I dn obs t sats (proj b) = Some (inner, pseq) \<and> inner b = Some sats')"
      using W by (fastforce simp: neg_view_def)
  qed (use C' in blast)
qed

text \<open>Back from the view: its records and back index, with the stored lists of the state.\<close>

lemma wf_neg_gc_of_view:
  assumes v: "wf_temporal_gc mode LB LA (absent D A) B \<alpha> \<beta> proj I obs attrs back_index (neg_view mode I' dn obs' t sats)"
      and P: "\<And>a. case sats a of Some (_, P) \<Rightarrow> distinct P \<and> set P = {k. (a, k) \<in> A \<and> LP k}
                             | None \<Rightarrow> {k. (a, k) \<in> A \<and> LP k} = {}"
  shows "wf_neg_gc mode LB LP D A B \<alpha> \<beta> proj I obs attrs back_index sats"
proof -
  note W = v[unfolded wf_temporal_gc_unfold]
  have C: "case neg_view mode I' dn obs' t sats a of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner b of
          Some s \<Rightarrow> b \<in> fst ` B \<and> a = proj b \<and> wf_Sats mode (LB a) proj I obs (absent D A) B b s
        | None \<Rightarrow> True)
        \<and> a \<in> fst ` set back_index \<and> set (back_index_all_\<beta> a back_index) = dom inner
        \<and> set pseq = {k. (a, k) \<in> absent D A \<and> LA a k}
    | None \<Rightarrow> a \<notin> fst ` set back_index \<and> {k. (a, k) \<in> absent D A \<and> LA a k} = {}" for a b
    using W by blast
  have C': "case sats a of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner b of
          Some s \<Rightarrow> b \<in> fst ` B \<and> a = proj b \<and> wf_Sats mode (LB a) proj I obs (absent D A) B b s
        | None \<Rightarrow> True)
        \<and> a \<in> fst ` set back_index \<and> set (back_index_all_\<beta> a back_index) = dom inner
        \<and> set pseq = {k. (a, k) \<in> A \<and> LP k}
    | None \<Rightarrow> a \<notin> fst ` set back_index \<and> {k. (a, k) \<in> A \<and> LP k} = {}" for a b
  proof (cases "sats a")
    case None thus ?thesis using C[of a b] P[of a] by (simp add: neg_view_def)
  next
    case (Some x)
    obtain inner P0 where sa: "sats a = Some (inner, P0)" using Some by (cases x) auto
    show ?thesis using C[of a b] P[of a] sa by (simp add: neg_view_def)
  qed
  show ?thesis unfolding wf_neg_gc_def
  proof (intro conjI)
    show "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>"
      "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b" "distinct (back_index_all_\<alpha> back_index)"
      using W by blast+
    show "\<forall>b j. (b, j) \<in> B \<and> LB (proj b) j \<longrightarrow>
        (\<exists>inner pseq sats'. sats (proj b) = Some (inner, pseq) \<and> inner b = Some sats')"
      using W by (fastforce simp: neg_view_Some_iff)
  qed (use C' in blast)
qed

text \<open>The stored lists, as the converse direction needs them.\<close>

lemma wf_neg_gc_dom:
  assumes wf: "wf_neg_gc mode LB LP D A B \<alpha> \<beta> proj I obs attrs back_index sats"
  shows "sats a = None \<longleftrightarrow> a \<notin> fst ` set back_index"
  using wf[unfolded wf_neg_gc_def, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2,
           THEN conjunct2, THEN conjunct1, rule_format, of a undefined]
  by (auto split: option.splits)

lemma wf_neg_gc_None:
  assumes wf: "wf_neg_gc mode LB LP D A B \<alpha> \<beta> proj I obs attrs back_index sats"
      and none: "sats a = None"
  shows "a \<notin> fst ` set back_index"
  using wf_neg_gc_dom[OF wf] none by simp

lemma wf_neg_gc_rec:
  assumes wf: "wf_neg_gc mode LB LP D A B \<alpha> \<beta> proj I obs attrs back_index sats"
      and sa: "sats a = Some (inner, P)" and ib: "inner b = Some s"
  shows "b \<in> fst ` B \<and> a = proj b \<and> wf_Sats mode (LB a) proj I obs (absent D A) B b s"
  using wf[unfolded wf_neg_gc_def, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2,
           THEN conjunct2, THEN conjunct1, rule_format, of a b]
  unfolding sa ib option.case prod.case by blast

lemma wf_neg_gc_P:
  assumes wf: "wf_neg_gc mode LB LP D A B \<alpha> \<beta> proj I obs attrs back_index sats"
      and same: "\<And>a. map_option snd (sats' a) = map_option snd (sats a)"
  shows "case sats' a of Some (_, P) \<Rightarrow> distinct P \<and> set P = {k. (a, k) \<in> A \<and> LP k}
                       | None \<Rightarrow> {k. (a, k) \<in> A \<and> LP k} = {}"
proof -
  have C: "case sats a of Some (inner, P) \<Rightarrow> distinct P \<and> set P = {k. (a, k) \<in> A \<and> LP k}
                        | None \<Rightarrow> {k. (a, k) \<in> A \<and> LP k} = {}"
    using wf[unfolded wf_neg_gc_def] by (auto dest!: spec[of _ a] split: option.splits)
  show ?thesis
  proof (cases "sats a")
    case None
    hence "sats' a = None" using same[of a] by simp
    thus ?thesis using C None by simp
  next
    case (Some x)
    obtain inner P where sa: "sats a = Some (inner, P)" using Some by (cases x) auto
    obtain inner' where sa': "sats' a = Some (inner', P)"
      using same[of a] sa by (cases "sats' a") auto
    show ?thesis using C sa sa' by simp
  qed
qed

section \<open>A key with no entry\<close>

text \<open>A beta verdict at a key with no entry first gives the key an empty entry; the back index
  it ends with is the same.\<close>

lemma back_index_add_\<beta>_fresh:
  assumes "a \<notin> fst ` set back_index"
  shows "back_index_add_\<beta> a b (back_index_add_\<alpha> a back_index) = back_index_add_\<beta> a b back_index"
proof -
  have nf: "find (\<lambda>(val, _). val = a) back_index = None" using assms by (force simp: find_None_iff)
  have id: "map (\<lambda>(val, vals). if val = a then (val, List.insert b vals) else (val, vals)) back_index = back_index"
    using assms by (induct back_index) (auto split: prod.splits)
  show ?thesis using nf id by (simp add: back_index_add_\<alpha>_def back_index_add_\<beta>_def)
qed

lemma wf_neg_gc_add_key:
  assumes wf: "wf_neg_gc mode LB LP D A B \<alpha> \<beta> proj I obs attrs back_index sats"
      and none: "sats a0 = None"
  shows "wf_neg_gc mode LB LP D A B \<alpha> \<beta> proj I obs attrs (back_index_add_\<alpha> a0 back_index) (sats(a0 \<mapsto> (Map.empty, [])))"
proof -
  let ?bi' = "back_index_add_\<alpha> a0 back_index"
  let ?ss' = "sats(a0 \<mapsto> (Map.empty, []))"
  note W = wf[unfolded wf_neg_gc_def]
  have C: "\<And>a b. case sats a of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner b of
          Some s \<Rightarrow> b \<in> fst ` B \<and> a = proj b \<and> wf_Sats mode (LB a) proj I obs (absent D A) B b s
        | None \<Rightarrow> True)
        \<and> a \<in> fst ` set back_index \<and> set (back_index_all_\<beta> a back_index) = dom inner
        \<and> set pseq = {k. (a, k) \<in> A \<and> LP k}
    | None \<Rightarrow> a \<notin> fst ` set back_index \<and> {k. (a, k) \<in> A \<and> LP k} = {}"
    using W by blast
  have G: "\<forall>b j. (b, j) \<in> B \<and> LB (proj b) j \<longrightarrow>
     (\<exists>inner pseq sats'. sats (proj b) = Some (inner, pseq) \<and> inner b = Some sats')"
    using W by blast
  have keys: "\<And>a. (a \<in> fst ` set ?bi') = (a = a0 \<or> a \<in> fst ` set back_index)"
    by (simp add: back_index_add_\<alpha>_dom)
  have nk: "a0 \<notin> fst ` set back_index" and e: "{k. (a0, k) \<in> A \<and> LP k} = {}"
    using C[of a0 undefined] none by simp_all
  have b0: "back_index_all_\<beta> a0 ?bi' = []" using back_index_all_\<beta>_nonkey[OF nk] by simp
  have cell: "case ?ss' a of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner b of
          Some s \<Rightarrow> b \<in> fst ` B \<and> a = proj b \<and> wf_Sats mode (LB a) proj I obs (absent D A) B b s
        | None \<Rightarrow> True)
        \<and> a \<in> fst ` set ?bi' \<and> set (back_index_all_\<beta> a ?bi') = dom inner
        \<and> set pseq = {k. (a, k) \<in> A \<and> LP k}
    | None \<Rightarrow> a \<notin> fst ` set ?bi' \<and> {k. (a, k) \<in> A \<and> LP k} = {}" for a b
  proof (cases "a = a0")
    case True thus ?thesis using b0 e keys by simp
  next
    case False thus ?thesis using C[of a b] keys by (auto split: option.splits)
  qed
  have G': "\<forall>b j. (b, j) \<in> B \<and> LB (proj b) j \<longrightarrow>
     (\<exists>inner pseq sats'. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats')"
    using G none by (metis fun_upd_other option.distinct(1))
  show ?thesis unfolding wf_neg_gc_def
  proof (intro conjI)
    show "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>" using W by blast+
    show "\<forall>(a, bs)\<in>set ?bi'. \<forall>b\<in>set bs. a = proj b" by (rule back_index_add_\<alpha>_proj) (use W in blast)
    show "distinct (back_index_all_\<alpha> ?bi')" by (rule back_index_add_\<alpha>_distinct_all_\<alpha>) (use W in blast)
  qed (use cell G' in blast)+
qed

lemma insert_neg_beta_fresh:
  assumes "sats a = None"
  shows "insert_neg_beta mode a b tp I obs ps sats = insert_neg_beta mode a b tp I obs ps (sats(a \<mapsto> (Map.empty, [])))"
  using assms by (simp add: insert_neg_beta_def)

section \<open>The events through the view\<close>

lemma insert_beta_neg_view:
  assumes "sats a = Some (inner, P)"
  shows "insert_beta mode a b tp I obs (neg_view mode I' dn obs' t sats)
       = (neg_view mode I' dn obs' t (fst (insert_neg_beta mode a b tp I obs (neg_run mode I' dn obs' P t) sats)),
          snd (insert_neg_beta mode a b tp I obs (neg_run mode I' dn obs' P t) sats))"
  using assms
  by (auto simp: insert_beta_def insert_neg_beta_def neg_view_def Let_def case_prod_beta fun_eq_iff)

lemma insert_time_neg_view:
  assumes keys: "\<And>a. a \<in> fst ` set back_index \<Longrightarrow> sats a \<noteq> None"
  shows "fst (insert_time mode tp obs I back_index (neg_view mode I' dn obs' t sats))
       = neg_view mode I' dn obs' t (fst (insert_time mode tp obs I back_index sats))"
    and "snd (insert_time mode tp obs I back_index (neg_view mode I' dn obs' t sats))
       = snd (insert_time mode tp obs I back_index sats)"
proof -
  show "fst (insert_time mode tp obs I back_index (neg_view mode I' dn obs' t sats))
      = neg_view mode I' dn obs' t (fst (insert_time mode tp obs I back_index sats))"
  proof (rule ext)
    fix a
    show "fst (insert_time mode tp obs I back_index (neg_view mode I' dn obs' t sats)) a
        = neg_view mode I' dn obs' t (fst (insert_time mode tp obs I back_index sats)) a"
    proof (cases "a \<in> fst ` set back_index")
      case False
      have "fst (insert_time mode tp obs I back_index (neg_view mode I' dn obs' t sats)) a = None"
        "fst (insert_time mode tp obs I back_index sats) a = None"
        using False by (simp_all add: insert_time_dom)
      thus ?thesis by (simp add: neg_view_def)
    next
      case True
      obtain inner P where sa: "sats a = Some (inner, P)" using keys[OF True] by auto
      have va: "neg_view mode I' dn obs' t sats a = Some (inner, neg_run mode I' dn obs' P t)"
        using sa by (simp add: neg_view_def)
      show ?thesis
        unfolding insert_time_lookup[where mode=mode and tp=tp and obs'=obs and I=I and \<alpha>_key=a
            and sats_seqs="neg_view mode I' dn obs' t sats", OF va True]
        using insert_time_lookup[where mode=mode and tp=tp and obs'=obs and I=I and \<alpha>_key=a
            and sats_seqs=sats, OF sa True]
        by (simp add: neg_view_def)
    qed
  qed
  show "snd (insert_time mode tp obs I back_index (neg_view mode I' dn obs' t sats))
      = snd (insert_time mode tp obs I back_index sats)"
    unfolding insert_time_def Let_def snd_conv map_map comp_def
    by (intro arg_cong[where f=concat] map_cong refl) (auto simp: neg_view_def split: option.splits)
qed

lemma sats_cover_neg_view:
  "sats_cover proj A I obs OP (neg_view mode I' dn obs' t sats) \<longleftrightarrow> sats_cover proj A I obs OP sats"
  unfolding sats_cover_def by (auto simp: neg_view_Some_iff)

text \<open>Storing an alpha verdict leaves the records alone.\<close>

lemma sats_cover_insert_neg_alpha:
  "sats_cover proj A I obs OP sats \<Longrightarrow> sats_cover proj A I obs OP (insert_neg_alpha v i obs I bi sats)"
  unfolding sats_cover_def insert_neg_alpha_def
  by (auto split: option.splits if_splits)

lemma sats_cover_fut_insert_neg_alpha:
  "sats_cover_fut proj A I obs OP sats \<Longrightarrow> sats_cover_fut proj A I obs OP (insert_neg_alpha v i obs I bi sats)"
  unfolding sats_cover_fut_def insert_neg_alpha_def
  by (auto split: option.splits if_splits)

lemma sats_cover_fut_neg_view:
  "sats_cover_fut proj A I obs OP (neg_view mode I' dn obs' t sats) \<longleftrightarrow> sats_cover_fut proj A I obs OP sats"
  unfolding sats_cover_fut_def by (auto simp: neg_view_Some_iff)

section \<open>An event on every record\<close>

text \<open>A settled alpha time-point updates every record of every key, keeping the stored lists.
  Its effect on a key is a map over the key's records.\<close>

lemma map_of_zip_records:
  assumes "set \<beta>s = dom inner"
  shows "map_of (zip \<beta>s (map (\<lambda>\<beta>. fst (case inner \<beta> of None \<Rightarrow> (Sats [] [], []) | Some s \<Rightarrow> f s)) \<beta>s))
       = (\<lambda>b. map_option (\<lambda>s. fst (f s)) (inner b))"
  using assms by (auto simp: map_of_zip_map fun_eq_iff split: option.splits)

lemma neg_settle_alpha_records:
  assumes wf: "wf_neg_gc mode LB LP D A B \<alpha> \<beta> proj I obs0 attrs back_index sats"
  shows "fst (neg_settle_alpha mode I dn obs c back_index sats) a
       = map_option (\<lambda>(inner, P). (\<lambda>b. map_option (\<lambda>s. fst (update_alpha_sats mode s
              (neg_run mode I dn obs P (tps_insert c (dn 1))) obs I)) (inner b), P)) (sats a)"
proof (cases "sats a")
  case None
  thus ?thesis using wf_neg_gc_dom[OF wf, of a] neg_settle_alpha_dom[of mode I dn obs c back_index sats a] by simp
next
  case (Some x)
  obtain inner P where sa: "sats a = Some (inner, P)" using Some by (cases x) auto
  have k: "a \<in> fst ` set back_index" using wf_neg_gc_dom[OF wf, of a] sa by simp
  have d: "set (back_index_all_\<beta> a back_index) = dom inner"
    using wf[unfolded wf_neg_gc_def, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2,
             THEN conjunct2, THEN conjunct1, rule_format, of a undefined] sa by simp
  show ?thesis
    unfolding neg_settle_alpha_lookup[where mode=mode and I=I and dn=dn and obs=obs and c=c and sats=sats
      and \<alpha>_key=a, OF sa k] map_of_zip_records[OF d] using sa by simp
qed

text \<open>The invariant, given each new record from its old one.\<close>

lemma wf_neg_gc_map_records:
  assumes wf: "wf_neg_gc mode LB LP D A B \<alpha> \<beta> proj I obs attrs back_index sats"
      and new: "\<And>a. sats' a = map_option (\<lambda>(inner, P). (\<lambda>b. map_option (f a P) (inner b), P)) (sats a)"
      and rec: "\<And>a inner P b s. sats a = Some (inner, P) \<Longrightarrow> inner b = Some s \<Longrightarrow> a = proj b \<Longrightarrow>
                  wf_Sats mode (LB a) proj I obs (absent D A) B b s \<Longrightarrow>
                  wf_Sats mode (LB' a) proj I obs' (absent D' A) B b (f a P s)"
      and LB: "\<And>a j. LB' a j \<Longrightarrow> LB a j"
  shows "wf_neg_gc mode LB' LP D' A B \<alpha> \<beta> proj I obs' attrs back_index sats'"
proof -
  note W = wf[unfolded wf_neg_gc_def]
  have C: "case sats a of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner b of
          Some s \<Rightarrow> b \<in> fst ` B \<and> a = proj b \<and> wf_Sats mode (LB a) proj I obs (absent D A) B b s
        | None \<Rightarrow> True)
        \<and> a \<in> fst ` set back_index \<and> set (back_index_all_\<beta> a back_index) = dom inner
        \<and> set pseq = {k. (a, k) \<in> A \<and> LP k}
    | None \<Rightarrow> a \<notin> fst ` set back_index \<and> {k. (a, k) \<in> A \<and> LP k} = {}" for a b
    using W by blast
  have C': "case sats' a of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner b of
          Some s \<Rightarrow> b \<in> fst ` B \<and> a = proj b \<and> wf_Sats mode (LB' a) proj I obs' (absent D' A) B b s
        | None \<Rightarrow> True)
        \<and> a \<in> fst ` set back_index \<and> set (back_index_all_\<beta> a back_index) = dom inner
        \<and> set pseq = {k. (a, k) \<in> A \<and> LP k}
    | None \<Rightarrow> a \<notin> fst ` set back_index \<and> {k. (a, k) \<in> A \<and> LP k} = {}" for a b
  proof (cases "sats a")
    case None thus ?thesis using C[of a b] new[of a] by simp
  next
    case (Some x)
    obtain inner P where sa: "sats a = Some (inner, P)" using Some by (cases x) auto
    have c: "distinct P \<and> (case inner b of
          Some s \<Rightarrow> b \<in> fst ` B \<and> a = proj b \<and> wf_Sats mode (LB a) proj I obs (absent D A) B b s
        | None \<Rightarrow> True)
        \<and> a \<in> fst ` set back_index \<and> set (back_index_all_\<beta> a back_index) = dom inner
        \<and> set P = {k. (a, k) \<in> A \<and> LP k}" using C[of a b] sa by simp
    have dm: "dom (\<lambda>b. map_option (f a P) (inner b)) = dom inner" by (auto simp: dom_def)
    show ?thesis
    proof (cases "inner b")
      case None thus ?thesis using c new[of a] sa dm by simp
    next
      case (Some s)
      have "b \<in> fst ` B \<and> a = proj b \<and> wf_Sats mode (LB a) proj I obs (absent D A) B b s"
        using c unfolding Some option.case by blast
      thus ?thesis using c new[of a] sa dm Some rec[OF sa Some] by simp
    qed
  qed
  show ?thesis unfolding wf_neg_gc_def
  proof (intro conjI)
    show "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>"
      "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b" "distinct (back_index_all_\<alpha> back_index)"
      using W by blast+
    show "\<forall>b j. (b, j) \<in> B \<and> LB' (proj b) j \<longrightarrow>
        (\<exists>inner pseq s. sats' (proj b) = Some (inner, pseq) \<and> inner b = Some s)"
    proof (intro allI impI)
      fix b j assume "(b, j) \<in> B \<and> LB' (proj b) j"
      then obtain inner P s where "sats (proj b) = Some (inner, P)" "inner b = Some s"
        using W LB by blast
      thus "\<exists>inner pseq s. sats' (proj b) = Some (inner, pseq) \<and> inner b = Some s"
        using new[of "proj b"] by simp
    qed
  qed (use C' in blast)
qed

text \<open>What such an event emits: the outputs of the records, each at its own beta tuple.\<close>

lemma zip_map_self: "zip xs (map g xs) = map (\<lambda>x. (x, g x)) xs"
  by (induct xs) auto

lemma neg_records_out:
  assumes wf: "wf_neg_gc mode LB LP D A B \<alpha> \<beta> proj I obs attrs back_index sats"
      and out: "outs = concat (map (\<lambda>a. case sats a of None \<Rightarrow> [] | Some (inner, P) \<Rightarrow>
                   map (\<lambda>b. (b, snd (case inner b of None \<Rightarrow> (Sats [] [], []) | Some s \<Rightarrow> f a P s)))
                     (back_index_all_\<beta> a back_index))
                 (back_index_all_\<alpha> back_index))"
      and per: "\<And>a inner P b s. sats a = Some (inner, P) \<Longrightarrow> inner b = Some s \<Longrightarrow> set (snd (f a P s)) = Dv b"
      and cell: "\<And>b m. m \<in> Dv b \<Longrightarrow> \<exists>inner P s. sats (proj b) = Some (inner, P) \<and> inner b = Some s"
  shows "{(w, m). \<exists>is. (w, is) \<in> set outs \<and> m \<in> set is} = {(w, m). m \<in> Dv w}"
proof -
  note W = wf[unfolded wf_neg_gc_def]
  have C: "case sats a of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner b of
          Some s \<Rightarrow> b \<in> fst ` B \<and> a = proj b \<and> wf_Sats mode (LB a) proj I obs (absent D A) B b s
        | None \<Rightarrow> True)
        \<and> a \<in> fst ` set back_index \<and> set (back_index_all_\<beta> a back_index) = dom inner
        \<and> set pseq = {k. (a, k) \<in> A \<and> LP k}
    | None \<Rightarrow> a \<notin> fst ` set back_index \<and> {k. (a, k) \<in> A \<and> LP k} = {}" for a b
    using W by blast
  show ?thesis
  proof (intro set_eqI iffI)
    fix x assume "x \<in> {(w, m). \<exists>is. (w, is) \<in> set outs \<and> m \<in> set is}"
    then obtain w m xs where x: "x = (w, m)" and wi: "(w, xs) \<in> set outs" and m: "m \<in> set xs" by blast
    from wi[unfolded out] obtain a where wa: "(w, xs) \<in> set (case sats a of None \<Rightarrow> [] | Some (inner, P) \<Rightarrow>
                   map (\<lambda>b. (b, snd (case inner b of None \<Rightarrow> (Sats [] [], []) | Some s \<Rightarrow> f a P s)))
                     (back_index_all_\<beta> a back_index))"
      by auto
    then obtain inner P where sa: "sats a = Some (inner, P)" by (cases "sats a") auto
    have wb: "w \<in> set (back_index_all_\<beta> a back_index)"
      and xs: "xs = snd (case inner w of None \<Rightarrow> (Sats [] [], []) | Some s \<Rightarrow> f a P s)"
      using wa sa by auto
    have "set (back_index_all_\<beta> a back_index) = dom inner" using C[of a w] sa by simp
    then obtain s where iw: "inner w = Some s" using wb by auto
    show "x \<in> {(w, m). m \<in> Dv w}" using x m xs iw per[OF sa iw] by simp
  next
    fix x assume "x \<in> {(w, m). m \<in> Dv w}"
    then obtain w m where x: "x = (w, m)" and m: "m \<in> Dv w" by blast
    obtain inner P s where sa: "sats (proj w) = Some (inner, P)" and iw: "inner w = Some s"
      using cell[OF m] by blast
    have k: "proj w \<in> set (back_index_all_\<alpha> back_index)"
      using C[of "proj w" w] sa by (simp add: set_back_index_all_\<alpha>)
    have wb: "w \<in> set (back_index_all_\<beta> (proj w) back_index)" using C[of "proj w" w] sa iw by auto
    have "(w, snd (f (proj w) P s)) \<in> set outs"
      unfolding out using k wb sa iw by force
    thus "x \<in> {(w, m). \<exists>is. (w, is) \<in> set outs \<and> m \<in> set is}" using x m per[OF sa iw] by blast
  qed
qed

lemma neg_settle_alpha_out:
  assumes wf: "wf_neg_gc mode LB LP D A B \<alpha> \<beta> proj I obs0 attrs back_index sats"
  shows "snd (neg_settle_alpha mode I dn obs c back_index sats)
       = concat (map (\<lambda>a. case sats a of None \<Rightarrow> [] | Some (inner, P) \<Rightarrow>
           map (\<lambda>b. (b, snd (case inner b of None \<Rightarrow> (Sats [] [], [])
               | Some s \<Rightarrow> update_alpha_sats mode s (neg_run mode I dn obs P (tps_insert c (dn 1))) obs I)))
             (back_index_all_\<beta> a back_index))
         (back_index_all_\<alpha> back_index))"
proof -
  have k: "sats a \<noteq> None" if "a \<in> set (back_index_all_\<alpha> back_index)" for a
    using wf_neg_gc_dom[OF wf, of a] that by (simp add: set_back_index_all_\<alpha>)
  show ?thesis
    unfolding neg_settle_alpha_def Let_def snd_conv map_map comp_def
    by (intro arg_cong[where f=concat] map_cong refl) (frule k, auto simp: zip_map_self split: option.splits)
qed

end



