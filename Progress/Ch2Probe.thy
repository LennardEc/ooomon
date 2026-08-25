theory Ch2Probe
  imports RefinedExamples
begin

section \<open>Probing the Chapter 2 correspondence\<close>

text \<open>The chapter claims that the refined notion of progress generalises the per-time-point
  notion of the preceding development.  Nothing states that claim formally.  This theory is the
  cheapest possible test of it, run entirely inside the present session: the completeness notion
  of the earlier development is transcribed here verbatim, pointed at the per-time-point trace
  @{typ "'a ctrace"} that already sits in RefinedCore, and the correspondence is attempted.

  It fails, and the failure is not an artefact of the transcription.  The two developments guard
  their window obligations with different tests, and the earlier one is strictly sharper.\<close>

subsection \<open>The interval tests of the earlier development, transcribed\<close>

text \<open>@{const rlower} and @{const rupper} here are character-identical to the earlier
  development's @{text lower} and @{text upper}, so the transcription is literal.  Note the
  leading disjunct.  A time-point always fails its own window when the interval excludes zero,
  and that single disjunct is what the correspondence founders on.\<close>

definition ifail :: "'a rtrace \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> \<I> \<Rightarrow> bool" where
  "ifail \<pi> i j I \<longleftrightarrow> (i = j \<and> \<not> mem 0 I) \<or>
    (\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
      rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> \<not> mem (t - t') I)"

definition ufail :: "'a rtrace \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> \<I> \<Rightarrow> bool" where
  "ufail \<pi> i j I \<longleftrightarrow> (i = j \<and> \<not> mem 0 I) \<or>
    (\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
      rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> \<not> mem (t' - t) I)"

subsection \<open>The earlier completeness notion, transcribed onto the per-time-point trace\<close>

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
         (\<forall>j\<le>i. \<not> ifail (rt_of_ctrace \<pi>) i j I \<longrightarrow>
            j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha>))}"
| "compl_set \<pi> (Until \<alpha> I \<beta>) =
     {i. i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta> \<and>
         (\<forall>j\<ge>i. \<not> ufail (rt_of_ctrace \<pi>) i j I \<longrightarrow>
            j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> \<alpha>))}"
| "compl_set \<pi> (NegSince \<alpha> I \<beta>) =
     {i. i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta> \<and>
         (\<forall>j\<le>i. \<not> ifail (rt_of_ctrace \<pi>) i j I \<longrightarrow>
            j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha>))}"
| "compl_set \<pi> (NegUntil \<alpha> I \<beta>) =
     {i. i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta> \<and>
         (\<forall>j\<ge>i. \<not> ufail (rt_of_ctrace \<pi>) i j I \<longrightarrow>
            j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> \<alpha>))}"

subsection \<open>The two window guards, compared\<close>

text \<open>Every candidate the earlier development still has to discharge is one this development
  also quantifies over.  A witness pair inside the two timestamp boxes that satisfies the
  interval bounds the elapsed time above by the right endpoint, and that is exactly the test
  @{const rreach_past} performs.\<close>

lemma not_ifail_rreach_past:
  assumes ji: "j \<le> i" and nf: "\<not> ifail \<pi> i j I"
  shows "j \<in> rreach_past \<pi> I i"
proof -
  from nf obtain t t' where
    a: "rlower \<pi> i \<le> t" and b: "enat t \<le> rupper \<pi> i" and
    c: "rlower \<pi> j \<le> t'" and d: "enat t' \<le> rupper \<pi> j" and e: "mem (t - t') I"
    unfolding ifail_def by blast
  have key: "enat t \<le> rupper \<pi> j + right I"
  proof (cases "t' \<le> t")
    case True
    have r: "enat (t - t') \<le> right I" using e by simp
    have "enat t = enat t' + enat (t - t')" using True by simp
    also have "\<dots> \<le> rupper \<pi> j + right I" using d r by (rule add_mono)
    finally show ?thesis .
  next
    case False
    hence "enat t \<le> enat t'" by simp
    also have "\<dots> \<le> rupper \<pi> j" using d .
    also have "\<dots> \<le> rupper \<pi> j + right I" by simp
    finally show ?thesis .
  qed
  have "enat (rlower \<pi> i) \<le> enat t" using a by simp
  also have "\<dots> \<le> rupper \<pi> j + right I" using key .
  finally have "enat (rlower \<pi> i) \<le> rupper \<pi> j + right I" .
  thus ?thesis unfolding rreach_past_def using ji by simp
qed

text \<open>The containment is strict, and it is strict at the cheapest possible place.  When the
  interval excludes zero a time-point fails its own window, so the earlier development owes
  nothing there, while @{const rreach_past} still lists it.\<close>

lemma ifail_self: "\<not> mem 0 I \<Longrightarrow> ifail \<pi> i i I"
  unfolding ifail_def by blast

lemma mem_0_point_Suc [simp]: "\<not> mem 0 (point (Suc n))"
  by simp

subsection \<open>A refuting trace\<close>

text \<open>One time-point, dated, and declared complete.  Nothing subtle is needed.\<close>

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

subsection \<open>The correspondence fails\<close>

text \<open>Take the tightest interval that excludes zero, an atom below it, and a
  @{const Next} on the right whose own obligation the single time-point cannot meet.  The
  earlier notion declares the @{const Since} complete at time-point @{term 0}, because the only
  candidate witness is time-point @{term 0} itself and the interval fails there.  The present
  notion does not admit that family, because @{const rreach_past} still lists time-point
  @{term 0} and then demands the right child be settled there.\<close>

abbreviation probe_atom :: tra where
  "probe_atom \<equiv> Pred (STR ''p'') [Formula.Var 0]"

abbreviation probe_fml :: tra where
  "probe_fml \<equiv> Since probe_atom (point (Suc 0)) (Next (point 0) probe_atom)"

lemma compl_set_probe_atom [simp]: "compl_set probe_trace probe_atom = {0}"
  by simp

lemma compl_set_probe_next [simp]: "compl_set probe_trace (Next (point 0) probe_atom) = {}"
  by auto

theorem probe_complete_at_0: "0 \<in> compl_set probe_trace probe_fml"
proof -
  have "\<And>j. j \<le> (0 :: nat) \<Longrightarrow> ifail (rt_of_ctrace probe_trace) 0 j (point (Suc 0))"
    using ifail_self[of "point (Suc 0)"] by simp
  thus ?thesis by simp
qed

theorem probe_in_rreach_past: "0 \<in> rreach_past (rt_of_ctrace probe_trace) (point (Suc 0)) 0"
proof -
  have "enat (rlower (rt_of_ctrace probe_trace) 0) = 0" by (simp add: zero_enat_def)
  thus ?thesis unfolding rreach_past_def by simp
qed

theorem ch2_bridge_fails: "\<not> tp_coherent (rt_of_ctrace probe_trace) (compl_set probe_trace)"
proof
  assume tc: "tp_coherent (rt_of_ctrace probe_trace) (compl_set probe_trace)"
  have "0 \<in> compl_set probe_trace probe_fml" by (rule probe_complete_at_0)
  moreover have "0 \<in> rreach_past (rt_of_ctrace probe_trace) (point (Suc 0)) 0"
    by (rule probe_in_rreach_past)
  ultimately have "0 \<in> compl_set probe_trace (Next (point 0) probe_atom)"
    using tc unfolding tp_coherent_def by blast
  thus False by simp
qed

text \<open>So the correspondence is not a plumbing exercise.  The two developments disagree about
  which candidate witnesses a window obligation ranges over, and by
  @{thm [source] not_ifail_rreach_past} the disagreement is one-sided: this development's guard
  is the weaker test and therefore the larger set, so its coherence conditions are STRICTLY
  STRONGER than the earlier development's completeness conditions at the four window operators.
  The earlier notion is consequently NOT an instance of the present one, and the generalisation
  claim cannot be discharged without first narrowing @{const rreach_past} to a two-sided test.
  Narrowing it is a relaxation of @{const coherent_rt}, so soundness must be re-established, and
  the earlier development's own soundness proof is evidence that it can be.\<close>


subsection \<open>Where the two guards do agree\<close>

text \<open>The trace layer of the earlier development proves that recorded timestamps are sorted and
  that the admissible box at a time-point is never empty.  Neither fact was carried over, and
  both are needed to say where the guards coincide, so they are transcribed here.  The
  @{const reindex} machinery they go through is already present.\<close>

lemma r\<tau>_Some_mono:
  assumes "r\<tau> \<pi> a = Some s" and "r\<tau> \<pi> b = Some t" and "a \<le> b"
  shows "s \<le> t"
  using assms
proof (transfer fixing: a b, goal_cases)
  case (1 \<pi> s t)
  obtain tps st where p: "\<pi> = (tps, st)" by (cases \<pi>) auto
  let ?P = "\<lambda>x. snd x \<noteq> None"
  from 1(1) p have S: "sorted (map (the \<circ> snd) (filter ?P tps))" by simp
  from 1(2) p have ha: "a < length tps" and sa: "snd (tps ! a) = Some s"
    by (auto split: if_splits)
  from 1(3) p have hb: "b < length tps" and sb: "snd (tps ! b) = Some t"
    by (auto split: if_splits)
  have Pa: "?P (tps ! a)" and Pb: "?P (tps ! b)" using sa sb by auto
  have r_le: "reindex ?P tps a \<le> reindex ?P tps b"
    by (rule reindex_mono[where P = "\<lambda>x. snd x \<noteq> None", OF hb Pa Pb 1(4)])
  have r_len: "reindex ?P tps b < length (filter ?P tps)"
    by (rule reindex_le_length[where P = "\<lambda>x. snd x \<noteq> None", OF hb Pb])
  have r_len_a: "reindex ?P tps a < length (filter ?P tps)"
    by (rule reindex_le_length[where P = "\<lambda>x. snd x \<noteq> None", OF ha Pa])
  have e1: "map (the \<circ> snd) (filter ?P tps) ! reindex ?P tps a = s"
    using filter_reindex[where P = "\<lambda>x. snd x \<noteq> None", OF ha Pa] sa r_len_a by simp
  have e2: "map (the \<circ> snd) (filter ?P tps) ! reindex ?P tps b = t"
    using filter_reindex[where P = "\<lambda>x. snd x \<noteq> None", OF hb Pb] sb r_len by simp
  from S r_le r_len e1 e2 show ?case by (metis length_map sorted_nth_mono)
qed

lemma rlower_le_rupper: "enat (rlower \<pi> i) \<le> rupper \<pi> i"
proof -
  let ?L = "insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> i}))"
  let ?U = "insert \<infinity> (enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> i \<and> x < rlength \<pi>})))"
  have finL: "finite ?L" by (simp add: Option.these_def)
  have "{x. i \<le> x \<and> x < rlength \<pi>} = {i ..< rlength \<pi>}" by auto
  hence finU: "finite ?U" by (simp add: Option.these_def)
  have memL: "rlower \<pi> i \<in> ?L" unfolding rlower_def by (rule Max_in[OF finL]) simp
  have memU: "rupper \<pi> i \<in> ?U" unfolding rupper_def by (rule Min_in[OF finU]) simp
  show ?thesis
  proof (cases "rupper \<pi> i")
    case infinity thus ?thesis by simp
  next
    case (enat u)
    from memU enat obtain m where m: "i \<le> m" and mu: "r\<tau> \<pi> m = Some u"
      by (auto simp: Option.these_def)
    show ?thesis
    proof (cases "rlower \<pi> i = 0")
      case True thus ?thesis unfolding enat True by simp
    next
      case False
      with memL obtain k where k: "k \<le> i" and kl: "r\<tau> \<pi> k = Some (rlower \<pi> i)"
        by (auto simp: Option.these_def)
      have km: "k \<le> m" using k m by simp
      have "rlower \<pi> i \<le> u" by (rule r\<tau>_Some_mono[OF kl mu km])
      thus ?thesis unfolding enat by simp
    qed
  qed
qed

text \<open>With those in hand the disagreement is located exactly.  When the interval admits zero
  elapsed time the two guards are the SAME set, so the earlier development's window obligation
  and this one's coincide on that fragment.  The witness that refutes the containment in general
  is the largest admissible timestamp at the candidate, and it exists precisely because the box
  is non-empty.\<close>

lemma mem_0_left_0: "left I = 0 \<Longrightarrow> mem 0 I"
  using left_right[of I] by simp

theorem rreach_past_iff_not_ifail:
  assumes L: "left I = 0" and ji: "j \<le> i"
  shows "j \<in> rreach_past \<pi> I i \<longleftrightarrow> \<not> ifail \<pi> i j I"
proof
  assume "\<not> ifail \<pi> i j I"
  thus "j \<in> rreach_past \<pi> I i" using ji by (rule not_ifail_rreach_past[rotated])
next
  assume r: "j \<in> rreach_past \<pi> I i"
  hence bound: "enat (rlower \<pi> i) \<le> rupper \<pi> j + right I"
    unfolding rreach_past_def by simp
  have m0: "mem 0 I" using L by (rule mem_0_left_0)
  have ti: "enat (rlower \<pi> i) \<le> rupper \<pi> i" by (rule rlower_le_rupper)
  show "\<not> ifail \<pi> i j I"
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
    ultimately show ?thesis unfolding ifail_def by blast
  next
    case (enat u)
    have lj: "rlower \<pi> j \<le> u" using rlower_le_rupper[of \<pi> j] enat by simp
    have du: "enat (rlower \<pi> i - u) \<le> right I"
    proof (cases "right I")
      case infinity thus ?thesis by simp
    next
      case (enat r)
      have "enat (rlower \<pi> i) \<le> enat u + enat r" using bound \<open>rupper \<pi> j = enat u\<close> enat by simp
      hence "rlower \<pi> i \<le> u + r" by simp
      thus ?thesis unfolding enat by simp
    qed
    have "mem (rlower \<pi> i - u) I" using L du by simp
    thus ?thesis unfolding ifail_def using m0 ti lj enat by fastforce
  qed
qed

text \<open>So the correspondence is not merely false, it is false in a located way.  On intervals
  whose left endpoint is zero the two developments agree about which witnesses a window
  obligation ranges over, and the generalisation claim is available there.  Everywhere else this
  development quantifies over candidates the earlier one has already discharged, and the
  refutation above is the smallest instance of that.  Repairing it means replacing
  @{const rreach_past} by the two-sided test, which WEAKENS @{const coherent_rt} and therefore
  obliges a fresh soundness proof, and the earlier development's own soundness theorem is
  evidence that the weakened form is still sound.\<close>
end
