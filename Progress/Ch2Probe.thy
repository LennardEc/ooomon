theory Ch2Probe
  imports RefinedTruth
begin

section \<open>The Chapter 2 correspondence\<close>

text \<open>The chapter claims that the refined notion of progress generalises the per-time-point
  notion of the preceding development.  This theory discharges that claim, inside the present
  session: the earlier development's completeness notion is transcribed verbatim, pointed at the
  per-time-point trace @{typ "'a ctrace"} of RefinedCore, and shown to be a coherent family.

  It did not hold of the original coherence conditions, and the reason was not plumbing.  The
  two developments guarded their window obligations with different interval tests, and this one
  used @{const rreach_past}, which consults only the right endpoint and therefore lists
  candidates the earlier development had already discharged.  Section 'A two-sided window guard'
  of RefinedCore replaced it by @{const nreach_past}, which is the earlier development's own
  test; @{thm [source] nreach_past_subset} records that the replacement can only shrink the
  obligation, and the last subsection here exhibits the trace on which the difference bites.\<close>

subsection \<open>The earlier completeness notion, transcribed\<close>

primrec compl_set ::
  "(Formula.name \<times> event_data list) ctrace \<Rightarrow> tra \<Rightarrow> nat set" where
  "compl_set \<pi> (Pred _ _) = cdset \<pi>"
| "compl_set \<pi> (Equality _ _) = cdset \<pi>"
| "compl_set \<pi> (ExtendEq \<alpha> _ _) = compl_set \<pi> \<alpha>"
| "compl_set \<pi> (FilterEq \<alpha> _ _ _) = compl_set \<pi> \<alpha>"
| "compl_set \<pi> (tra.Union \<alpha> \<beta>) = compl_set \<pi> \<alpha> \<inter> compl_set \<pi> \<beta>"
| "compl_set \<pi> (Join \<alpha> \<beta>) = compl_set \<pi> \<alpha> \<inter> compl_set \<pi> \<beta>"
| "compl_set \<pi> (AntiJoin \<alpha> \<beta>) = compl_set \<pi> \<alpha> \<inter> compl_set \<pi> \<beta>"
| "compl_set \<pi> (Exists \<alpha>) = compl_set \<pi> \<alpha>"
| "compl_set \<pi> (Prev _ \<beta>) =
     {i \<in> compl_set \<pi> \<beta>. i = 0 \<or> (i - 1) \<in> compl_set \<pi> \<beta>}"
| "compl_set \<pi> (Next _ \<beta>) =
     {i \<in> compl_set \<pi> \<beta>. Suc i \<in> compl_set \<pi> \<beta>}"
| "compl_set \<pi> (Since \<alpha> I \<beta>) =
     {i. i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta> \<and>
         (\<forall>j\<le>i. \<not> all_gaps (rt_of_ctrace \<pi>) i j (\<lambda>d. \<not> mem d I) \<longrightarrow>
            j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha>))}"
| "compl_set \<pi> (Until \<alpha> I \<beta>) =
     {i. i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta> \<and>
         (\<forall>j\<ge>i. \<not> all_gaps (rt_of_ctrace \<pi>) j i (\<lambda>d. \<not> mem d I) \<longrightarrow>
            j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> \<alpha>))}"
| "compl_set \<pi> (NegSince \<alpha> I \<beta>) =
     {i. i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta> \<and>
         (\<forall>j\<le>i. \<not> all_gaps (rt_of_ctrace \<pi>) i j (\<lambda>d. \<not> mem d I) \<longrightarrow>
            j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha>))}"
| "compl_set \<pi> (NegUntil \<alpha> I \<beta>) =
     {i. i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta> \<and>
         (\<forall>j\<ge>i. \<not> all_gaps (rt_of_ctrace \<pi>) j i (\<lambda>d. \<not> mem d I) \<longrightarrow>
            j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> \<alpha>))}"

text \<open>Nothing is ever declared complete at a time-point the trace has not completed.  Every
  clause is built from @{const cdset} by intersection, filtering and, at the window operators,
  union, so the bound is structural.\<close>

lemma compl_set_cdset: "compl_set \<pi> \<phi> \<subseteq> cdset \<pi>"
  by (induction \<phi>) auto

lemma cdset_r\<tau>: "i \<in> cdset \<pi> \<Longrightarrow> r\<tau> (rt_of_ctrace \<pi>) i \<noteq> None"
  by (simp add: r\<tau>_rt_of_ctrace cdset_c\<tau>)

lemma cdset_known: "i \<in> cdset \<pi> \<Longrightarrow> known (rt_of_ctrace \<pi>) i"
  by (rule dated_known[OF cdset_r\<tau>])

lemma compl_set_c\<tau>:
  assumes "i \<in> compl_set \<pi> \<phi>"
  shows "r\<tau> (rt_of_ctrace \<pi>) i \<noteq> None"
proof -
  have "i \<in> cdset \<pi>" using assms compl_set_cdset by blast
  thus ?thesis by (simp add: r\<tau>_rt_of_ctrace cdset_c\<tau>)
qed

subsection \<open>The correspondence\<close>

text \<open>The two window guards are now the same test, so each window clause discharges its
  obligation directly.  Everywhere else the earlier notion is at least as strong as this one
  demands, and at the atoms the two sides are literally the same set, because
  @{const rt_of_ctrace} blows the completed set up to the full fibre.\<close>

theorem ch2_bridge: "tp_coherent (rt_of_ctrace \<pi>) (compl_set \<pi>)"
  unfolding tp_coherent_def
proof (intro conjI allI impI)
  fix r ts i assume "i \<in> compl_set \<pi> (Pred r ts)"
  thus "tp_complete (rt_of_ctrace \<pi>) i" by (simp add: tp_complete_rt_of_ctrace)
qed (auto simp: nreach_past_def nreach_def
          dest: cdset_known compl_set_c\<tau> compl_set_cdset[THEN subsetD])

text \<open>So the per-time-point notion of the preceding development is a coherent settledness family
  in the sense of this one, and the generalisation claim is discharged.  Every theorem of this
  chapter therefore applies to it, correctness included.\<close>
                                                
corollary ch2_coherent_rt: "coherent_rt (rt_of_ctrace \<pi>) (tp_settled (compl_set \<pi>))"
  by (rule tp_coherent_coherent_rt[OF ch2_bridge])

corollary ch2_sound:
  assumes "rembed (rt_of_ctrace \<pi>) \<sigma>"
      and "ooomon_rt (tp_settled (compl_set \<pi>)) (rt_of_ctrace \<pi>) m i \<alpha>"
      and "env_agree (FV_tra \<alpha>) m v"
    shows "ooosat \<sigma> v i \<alpha>"
  using assms(2) assms(1) ch2_coherent_rt assms(3) by (rule ooomon_rt_sound)

corollary ch2_le_finest: "tp_settled (compl_set \<pi>) \<phi> \<subseteq> finest_rt (rt_of_ctrace \<pi>) \<phi>"
  by (rule coherent_rt_le_finest[OF ch2_coherent_rt])

subsection \<open>Why the original guard could not do this\<close>

text \<open>The repair was necessary, not cosmetic.  One dated, completed time-point; the tightest
  interval that excludes zero; a @{const Since} whose right child is a @{const Next} the single
  time-point cannot satisfy.  The earlier notion declares the @{const Since} complete there,
  because the only candidate witness is the time-point itself and the interval fails against it.
  The original @{const rreach_past} still listed that candidate and would have demanded the right
  child be settled at it, which it is not.\<close>

lift_definition probe_trace :: "(Formula.name \<times> event_data list) ctrace" is
  "([({(STR ''p'', [EInt 0])}, Some 0)], {0 :: nat})"
  by auto

lemma cdset_probe [simp]: "cdset probe_trace = {0}"
  by transfer simp

lemma c\<tau>_probe: "c\<tau> probe_trace i = (if i = 0 then Some 0 else None)"
  by transfer auto

lemma clength_probe [simp]: "clength probe_trace = 1"
  by transfer simp

lemma r\<tau>_probe [simp]: "r\<tau> (rt_of_ctrace probe_trace) i = (if i = 0 then Some 0 else None)"
  by (simp add: r\<tau>_rt_of_ctrace c\<tau>_probe)

lemma rlower_probe [simp]: "rlower (rt_of_ctrace probe_trace) 0 = 0"
proof -
  have "{x. x \<le> (0 :: nat)} = {0}" by auto
  thus ?thesis unfolding rlower_def by (simp add: Option.these_def)
qed

abbreviation probe_atom :: tra where
  "probe_atom \<equiv> Pred (STR ''p'') [Formula.Var 0]"

abbreviation probe_fml :: tra where
  "probe_fml \<equiv> Since probe_atom (point (Suc 0)) (Next (point 0) probe_atom)"

lemma compl_set_probe_next [simp]: "compl_set probe_trace (Next (point 0) probe_atom) = {}"
  by auto

theorem probe_complete_at_0: "0 \<in> compl_set probe_trace probe_fml"
proof -
  have "\<And>j. j \<le> (0 :: nat) \<Longrightarrow>
      all_gaps (rt_of_ctrace probe_trace) 0 j (\<lambda>d. \<not> mem d (point (Suc 0)))"
    using all_gaps_self[of "\<lambda>d. \<not> mem d (point (Suc 0))"] by simp
  thus ?thesis by simp
qed

theorem probe_in_old_guard: "0 \<in> rreach_past (rt_of_ctrace probe_trace) (point (Suc 0)) 0"
proof -
  have "enat (rlower (rt_of_ctrace probe_trace) 0) = 0" by (simp add: zero_enat_def)
  thus ?thesis unfolding rreach_past_def by simp
qed

theorem probe_not_in_new_guard: "0 \<notin> nreach_past (rt_of_ctrace probe_trace) (point (Suc 0)) 0"
  unfolding nreach_past_def using all_gaps_self[of "\<lambda>d. \<not> mem d (point (Suc 0))"] by simp

text \<open>The old guard listed the candidate and the new one does not, and the right child is
  settled nowhere, so the original conditions were unsatisfiable exactly here.\<close>

theorem old_guard_would_have_failed:
  "0 \<in> compl_set probe_trace probe_fml \<and>
   0 \<in> rreach_past (rt_of_ctrace probe_trace) (point (Suc 0)) 0 \<and>
   0 \<notin> compl_set probe_trace (Next (point 0) probe_atom)"
  using probe_complete_at_0 probe_in_old_guard by simp

subsection \<open>Where the two guards agree\<close>

text \<open>The disagreement is confined to intervals with a nonzero left endpoint.  When the interval
  admits zero elapsed time the coarse and the sharp guard are the same set, so on that fragment
  the original conditions would have sufficed.\<close>

lemma mem_0_left_0: "left I = 0 \<Longrightarrow> mem 0 I"
  using left_right[of I] by simp

theorem nreach_past_eq_rreach_past:
  assumes L: "left I = 0"
  shows "nreach_past \<pi> I i = rreach_past \<pi> I i"
proof
  show "nreach_past \<pi> I i \<subseteq> rreach_past \<pi> I i" by (rule nreach_past_subset)
next
  show "rreach_past \<pi> I i \<subseteq> nreach_past \<pi> I i"
  proof
    fix j assume r: "j \<in> rreach_past \<pi> I i"
    hence ji: "j \<le> i" and bound: "enat (rlower \<pi> i) \<le> rupper \<pi> j + right I"
      unfolding rreach_past_def by auto
    have m0: "mem 0 I" using L by (rule mem_0_left_0)
    have ti: "enat (rlower \<pi> i) \<le> rupper \<pi> i" by (rule rlower_le_rupper)
    have "\<not> all_gaps \<pi> i j (\<lambda>d. \<not> mem d I)"
    proof (cases "rupper \<pi> j")
      case infinity
      have "\<not> (\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                 rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> \<not> mem (t - t') I)"
      proof
        assume all: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                       rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> \<not> mem (t - t') I"
        have "\<not> mem (rlower \<pi> i - max (rlower \<pi> j) (rlower \<pi> i)) I"
          by (rule all[rule_format]) (simp_all add: ti infinity)
        moreover have "rlower \<pi> i - max (rlower \<pi> j) (rlower \<pi> i) = 0" by simp
        ultimately show False using m0 by simp
      qed
      moreover have "\<not> (i = j \<and> \<not> mem 0 I)" using m0 by simp
      ultimately show ?thesis unfolding all_gaps_def by blast
    next
      case (enat u)
      have lj: "rlower \<pi> j \<le> u" using rlower_le_rupper[of \<pi> j] enat by simp
      have du: "enat (rlower \<pi> i - u) \<le> right I"
      proof (cases "right I")
        case infinity thus ?thesis by simp
      next
        case (enat r)
        have "enat (rlower \<pi> i) \<le> enat u + enat r"
          using bound \<open>rupper \<pi> j = enat u\<close> enat by simp
        hence "rlower \<pi> i \<le> u + r" by simp
        thus ?thesis unfolding enat by simp
      qed
      have "mem (rlower \<pi> i - u) I" using L du by simp
      thus ?thesis unfolding all_gaps_def using m0 ti lj enat by fastforce
    qed
    thus "j \<in> nreach_past \<pi> I i" unfolding nreach_past_def using ji by simp
  qed
qed

end
