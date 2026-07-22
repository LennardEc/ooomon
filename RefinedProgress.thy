(* Refined progress: settledness as a set of verdicts rather than a watermark.

   The out-of-order semantics ooomon consults progress in exactly three places, the
   constructs that claim absence: AntiJoin, NegSince and NegUntil.  In each the guard is
   an ordering test against a single number, "i < wm pi alpha", which answers a question
   strictly larger than the one being asked: what is needed is whether THIS verdict is
   settled, not whether every verdict below i is.

   Here the number is replaced by the set it stands for.  A settledness family S assigns
   to each subformula the set of (valuation, time-point) pairs whose verdict the prefix
   already determines.  The prefix model is the instance in which every such set is
   downward closed in the time-point and independent of the valuation. *)

theory RefinedProgress
  imports Correct
begin

section \<open>A trace whose completeness is a set\<close>

text \<open>The out-of-order trace of Section 2.1 is already half refined.  A timestamp is recorded
  per time-point, as a @{typ "nat option"}, so @{term "ooo\<tau> \<pi> i = Some t"} is a claim about one
  time-point.  Fact completeness is not: it is the length of the complete component, so the
  only question the prefix can answer is HOW FAR.

  Here facts are given the treatment timestamps already have.  The complete/incomplete split
  disappears, leaving one list of time-points, and completeness becomes an arbitrary set
  @{term st} of (fact, time-point) pairs: those whose presence or absence the trace decides.
  Arbitrary is the point, since it is what makes the claim unblocking.  Claims are issued per
  key, and a per-key claim is a partial valuation: that every @{text "Server(\<cdot>, alice)"} at
  @{term i} has arrived is the set @{text "{(Server(s, alice), i) | s}"}.\<close>

typedef 'a rtrace =
  "{(tps :: ('a set \<times> nat option) list, st :: ('a \<times> nat) set).
     sorted (map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) tps)) \<and>
     (\<forall>i x. length tps \<le> i \<longrightarrow> (x, i) \<notin> st)}"
  by (rule exI[of _ "([], {})"]) auto

setup_lifting type_definition_rtrace

lift_definition rlength :: "'a rtrace \<Rightarrow> nat" is "\<lambda>(tps, _). length tps" .

lift_definition r\<Gamma> :: "'a rtrace \<Rightarrow> nat \<Rightarrow> 'a set" is
  "\<lambda>(tps, _) i. if i < length tps then fst (tps ! i) else {}" .

lift_definition r\<tau> :: "'a rtrace \<Rightarrow> nat \<Rightarrow> nat option" is
  "\<lambda>(tps, _) i. if i < length tps then snd (tps ! i) else None" .

lift_definition rsettled :: "'a rtrace \<Rightarrow> ('a \<times> nat) set" is "\<lambda>(_, st). st" .

lift_definition rempty :: "'a rtrace" is "([], {})" by auto

text \<open>Two invariants only.  Known timestamps are sorted, as before; and nothing beyond the
  recorded time-points is settled, so a trace cannot assert that the unheard-of future is
  empty.  Note what is deliberately absent: a trace is not required to mark the facts it
  already holds as settled.  Presence and settledness are different things, and conflating
  them is what confined the original model to a prefix.  Presence is positive information,
  carried below by the unconditional inclusion of the embedding; settledness is negative,
  the claim that no further matching fact will arrive.  Requiring presence to imply
  settledness would buy nothing, and it would exclude the prefix model itself, in which a
  fact arriving above the watermark is present but not settled.\<close>

section \<open>Embedding into a complete trace\<close>

text \<open>The refinement is visible in the middle conjunct alone.  A trace never invents a fact,
  which is the unconditional inclusion; and for a settled fact it never misses one, which is
  the converse.  The original @{const oooembed} bundles both into a single conditional
  indexed by @{const wm_pred}, which is what confined exact agreement to a prefix.  Splitting
  them shows that only the second direction was ever prefix-shaped.\<close>

definition rembed :: "'a rtrace \<Rightarrow> 'a trace \<Rightarrow> bool" where
  "rembed \<pi> \<sigma> \<longleftrightarrow> (\<forall>i.
     (case r\<tau> \<pi> i of None \<Rightarrow> True | Some t \<Rightarrow> t = \<tau> \<sigma> i) \<and>
     r\<Gamma> \<pi> i \<subseteq> \<Gamma> \<sigma> i \<and>
     (\<forall>x. (x, i) \<in> rsettled \<pi> \<longrightarrow> x \<in> \<Gamma> \<sigma> i \<longrightarrow> x \<in> r\<Gamma> \<pi> i))"

text \<open>The three consumers of the embedding, mirroring @{thm [source] ooo\<Gamma>_oooembed},
  @{thm [source] wm_pred_oooembed_ooo\<Gamma>} and @{thm [source] ooo\<tau>_oooembed}.  Only the middle
  one differs, and it differs in exactly one hypothesis: where the prefix model requires
  @{term "i < wm_pred \<pi>"}, the refined model requires the fact itself to be settled.\<close>

lemma r\<Gamma>_rembed: "x \<in> r\<Gamma> \<pi> i \<Longrightarrow> rembed \<pi> \<sigma> \<Longrightarrow> x \<in> \<Gamma> \<sigma> i"
  unfolding rembed_def by blast

lemma rsettled_rembed:
  "(x, i) \<in> rsettled \<pi> \<Longrightarrow> x \<in> \<Gamma> \<sigma> i \<Longrightarrow> rembed \<pi> \<sigma> \<Longrightarrow> x \<in> r\<Gamma> \<pi> i"
  unfolding rembed_def by blast

lemma r\<tau>_rembed: "r\<tau> \<pi> i = Some t \<Longrightarrow> rembed \<pi> \<sigma> \<Longrightarrow> \<tau> \<sigma> i = t"
  unfolding rembed_def by (auto split: option.splits)

text \<open>Timestamp bounds, exactly as for the original trace: the greatest known timestamp at or
  below a time-point, and the least at or above it.  Timestamp knowledge was already
  per-time-point in the original type, so these definitions transfer unchanged.\<close>

definition rlower :: "'a rtrace \<Rightarrow> nat \<Rightarrow> nat" where
  "rlower \<pi> tp = Max (insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> tp})))"

definition rupper :: "'a rtrace \<Rightarrow> nat \<Rightarrow> enat" where
  "rupper \<pi> tp = Min (insert \<infinity> (enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> tp \<and> x < rlength \<pi>}))))"

text \<open>Settledness therefore decides a fact outright: for a settled pair, membership in the
  trace and membership in every completion coincide.\<close>

lemma rsettled_iff:
  assumes "(x, i) \<in> rsettled \<pi>" and "rembed \<pi> \<sigma>"
  shows "(x \<in> r\<Gamma> \<pi> i) = (x \<in> \<Gamma> \<sigma> i)"
  using assms by (auto intro: r\<Gamma>_rembed rsettled_rembed)

section \<open>The prefix model as an instance\<close>

text \<open>An out-of-order trace is a refined trace whose settled set happens to be a downward
  closed initial segment, independent of the fact.  The refinement is therefore a
  generalisation of the trace as well as of the semantics.  Together with the conservativity
  of the semantics proved below, this says that nothing established of the preceding
  development is superseded: it is recovered by instantiation.\<close>

lift_definition of_oootrace :: "'a oootrace \<Rightarrow> 'a rtrace" is
  "\<lambda>(complete, incomplete).
     (map (apsnd Some) complete @ incomplete, {(x, i). i < length complete})"
  by (auto simp: comp_def)

lemma r\<Gamma>_of_oootrace: "r\<Gamma> (of_oootrace \<pi>) i = ooo\<Gamma> \<pi> i"
  by transfer
     (auto simp: nth_append apsnd_def map_prod_def split_beta comp_def Let_def not_less
           split: if_splits)

lemma r\<tau>_of_oootrace: "r\<tau> (of_oootrace \<pi>) i = ooo\<tau> \<pi> i"
  by transfer
     (auto simp: nth_append apsnd_def map_prod_def split_beta comp_def Let_def not_less
           split: if_splits)

lemma rsettled_of_oootrace:
  "rsettled (of_oootrace \<pi>) = {(x, i). i < wm_pred \<pi>}"
  by transfer auto

lemma rlength_of_oootrace: "rlength (of_oootrace \<pi>) = ooolength \<pi>"
  by transfer auto

lemma rlower_of_oootrace: "rlower (of_oootrace \<pi>) i = ooolower \<pi> i"
  unfolding rlower_def ooolower_def by (simp add: r\<tau>_of_oootrace)

lemma rupper_of_oootrace: "rupper (of_oootrace \<pi>) i = oooupper \<pi> i"
  unfolding rupper_def oooupper_def by (simp add: r\<tau>_of_oootrace rlength_of_oootrace)

theorem rembed_of_oootrace: "rembed (of_oootrace \<pi>) \<sigma> = oooembed \<pi> \<sigma>"
  unfolding rembed_def oooembed_def
  by (auto simp: r\<Gamma>_of_oootrace r\<tau>_of_oootrace rsettled_of_oootrace split: option.splits)

section \<open>Settledness families\<close>

type_synonym 'a settled = "tra \<Rightarrow> ((nat \<rightharpoonup> 'a) \<times> nat) set"

text \<open>The progress notion of the preceding development, read as a settledness family.
  Note that membership does not depend on the valuation, and that the set is downward
  closed in the time-point: these are exactly the two restrictions the refinement lifts.\<close>

definition prefix_settled ::
  "(Formula.name \<times> event_data list) oootrace \<Rightarrow> event_data settled" where
  "prefix_settled \<pi> \<alpha> = {(v, i). i < wm \<pi> \<alpha>}"

section \<open>The semantics, parametric in the progress notion\<close>

text \<open>The reference semantics of the preceding sections, with two changes.  Its trace is a
  refined one, so facts and timestamps are read through @{const r\<Gamma>} and @{const r\<tau>}; and the
  three places where the original consults the watermark in order to license a NEGATIVE
  conclusion consult a settledness family @{term S} instead.  Those three are @{const AntiJoin},
  @{const NegSince} and @{const NegUntil}.  Everything else is copied unchanged, because
  everything else was already event-wise: this is the sense in which progress was the last
  prefix-shaped thing in the semantics.\<close>

primrec ooomon_rt ::
  "event_data settled \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow>
   (nat \<rightharpoonup> event_data) \<Rightarrow> nat \<Rightarrow> tra \<Rightarrow> bool" where
  "ooomon_rt S \<pi> v i (Pred r ts) = ((r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> i)"
| "ooomon_rt S \<pi> v i (ExtendEq \<alpha> x t) = (ooomon_rt S \<pi> v i \<alpha> \<and> the (v x) = eval_trm v t)"
| "ooomon_rt S \<pi> v i (FilterEq \<alpha> neg t1 t2) = (ooomon_rt S \<pi> v i \<alpha> \<and> (if neg then Not else id) (eval_trm v t1 = eval_trm v t2))"
| "ooomon_rt S \<pi> v i (Equality t1 t2) = (r\<tau> \<pi> i \<noteq> None \<and> eval_trm v t1 = eval_trm v t2)"
| "ooomon_rt S \<pi> v i (Union \<alpha> \<beta>) = (ooomon_rt S \<pi> v i \<alpha> \<or> ooomon_rt S \<pi> v i \<beta>)"
| "ooomon_rt S \<pi> v i (Join \<alpha> \<beta>) = (ooomon_rt S \<pi> v i \<alpha> \<and> ooomon_rt S \<pi> v i \<beta>)"
| "ooomon_rt S \<pi> v i (AntiJoin \<alpha> \<beta>) = (ooomon_rt S \<pi> v i \<alpha> \<and> \<not> ooomon_rt S \<pi> v i \<beta> \<and> (v, i) \<in> S \<beta>)"
| "ooomon_rt S \<pi> v i (Exists \<alpha>) = (\<exists>z. ooomon_rt S \<pi> (case_nat (Some z) v) i \<alpha>)"
| "ooomon_rt S \<pi> v i (Since \<alpha> I \<beta>) = (\<exists>j\<le>i.
(\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow> rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem(\<tau> - \<tau>') I) \<and>
 ooomon_rt S \<pi> v j \<beta> \<and> (\<forall>k \<in> {j <.. i}. ooomon_rt S \<pi> v k \<alpha>))"
| "ooomon_rt S \<pi> v i (Until \<alpha> I \<beta>) = (\<exists>j\<ge>i.
(\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow> rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem(\<tau>' - \<tau>) I) \<and>
 ooomon_rt S \<pi> v j \<beta> \<and> (\<forall>k \<in> {i ..< j}. ooomon_rt S \<pi> v k \<alpha>))"
| "ooomon_rt S \<pi> v i (NegSince \<alpha> I \<beta>) = (\<exists>j\<le>i.
(\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow> rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem(\<tau> - \<tau>') I) \<and>
 ooomon_rt S \<pi> v j \<beta> \<and> (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha> \<and> \<not> ooomon_rt S \<pi> v k \<alpha>))"
| "ooomon_rt S \<pi> v i (NegUntil \<alpha> I \<beta>) = (\<exists>j\<ge>i.
(\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow> rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem(\<tau>' - \<tau>) I) \<and>
 ooomon_rt S \<pi> v j \<beta> \<and> (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha> \<and> \<not> ooomon_rt S \<pi> v k \<alpha>))"
| "ooomon_rt S \<pi> v i (Prev I \<beta>) = (case i of 0 \<Rightarrow> False | Suc j \<Rightarrow>
(\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow> rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem(\<tau> - \<tau>') I) \<and>
 ooomon_rt S \<pi> v j \<beta>)"
| "ooomon_rt S \<pi> v i (Next I \<beta>) = (
(\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow> rlower \<pi> (Suc i) \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> (Suc i) \<longrightarrow> mem(\<tau>' - \<tau>) I) \<and>
 ooomon_rt S \<pi> v (Suc i) \<beta>)"

section \<open>Conservativity\<close>

text \<open>The refined semantics is a generalisation and not a revision.  Two things changed at
  once, the progress notion and the trace type, and this theorem says that neither changed
  anything: at the prefix family, over the refined trace built from an out-of-order one, the
  refined semantics is the original semantics, case for case.  The claim that nothing
  established of the preceding development is superseded is therefore a theorem rather than a
  remark; the corollary that draws the consequence is stated at the end of the theory, once
  the refined correctness argument it instantiates is available.\<close>

theorem ooomon_rt_prefix:
  "ooomon_rt (prefix_settled \<pi>) (of_oootrace \<pi>) v i \<alpha> = ooomon \<pi> v i \<alpha>"
  by (induct \<alpha> arbitrary: v i)
     (auto simp: prefix_settled_def r\<Gamma>_of_oootrace r\<tau>_of_oootrace
                 rlower_of_oootrace rupper_of_oootrace split: nat.splits)

section \<open>Timestamp facts for the refined trace\<close>

text \<open>The workhorses of the temporal cases, transferred.  A refined trace bounds the real
  timestamp from both sides, and where it knows the timestamp exactly the bounds collapse to
  a point, which is what lets the universally quantified timestamp condition of the semantics
  be discharged at the actual assignment.  Note the hypothesis of the two collapse lemmas:
  the prefix model reached these through @{term "i < wm_pred \<pi>"}, but what they need is
  @{term "r\<tau> \<pi> i \<noteq> None"}, and the refined trace states that directly.\<close>

lemma rembed_rlower_le:
  assumes emb: "rembed \<pi> \<sigma>"
  shows "rlower \<pi> i \<le> \<tau> \<sigma> i"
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
  show ?thesis unfolding rlower_def using fin bound by (subst Max_le_iff) auto
qed

lemma rembed_le_rupper:
  assumes emb: "rembed \<pi> \<sigma>"
  shows "enat (\<tau> \<sigma> i) \<le> rupper \<pi> i"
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
  show ?thesis unfolding rupper_def using fin bound by (subst Min_ge_iff) auto
qed

lemma rembed_rlower_eq:
  assumes t: "r\<tau> \<pi> i = Some u" and emb: "rembed \<pi> \<sigma>"
  shows "rlower \<pi> i = \<tau> \<sigma> i"
proof -
  have tu: "\<tau> \<sigma> i = u" using t emb by (rule r\<tau>_rembed)
  have fin: "finite (insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> i})))"
    by (simp add: Option.these_def)
  have mem: "u \<in> insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> i}))"
    using t by (force simp: Option.these_def)
  have "u \<le> rlower \<pi> i" unfolding rlower_def using fin mem by (rule Max_ge)
  moreover have "rlower \<pi> i \<le> \<tau> \<sigma> i" using emb by (rule rembed_rlower_le)
  ultimately show ?thesis using tu by simp
qed

lemma rembed_rupper_eq:
  assumes t: "r\<tau> \<pi> i = Some u" and emb: "rembed \<pi> \<sigma>" and len: "i < rlength \<pi>"
  shows "rupper \<pi> i = enat (\<tau> \<sigma> i)"
proof -
  have tu: "\<tau> \<sigma> i = u" using t emb by (rule r\<tau>_rembed)
  have "{x. i \<le> x \<and> x < rlength \<pi>} = {i ..< rlength \<pi>}" by auto
  hence fin: "finite (insert \<infinity> (enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> i \<and> x < rlength \<pi>}))))"
    by (simp add: Option.these_def)
  have mem: "enat u \<in> insert \<infinity> (enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> i \<and> x < rlength \<pi>})))"
    using t len by (force simp: Option.these_def)
  have "rupper \<pi> i \<le> enat u" unfolding rupper_def using fin mem by (rule Min_le)
  moreover have "enat (\<tau> \<sigma> i) \<le> rupper \<pi> i" using emb by (rule rembed_le_rupper)
  ultimately show ?thesis using tu by simp
qed

section \<open>Reachable witnesses\<close>

text \<open>How far from the query point may a witness lie?  The question has the same answer in
  both directions, and the trace can answer it from its own timestamps, without reference to
  any complete trace.

  Ahead of @{term i}, a time-point @{term j} is beyond reach when the least timestamp it could
  carry already exceeds the greatest that @{term i} could carry, extended by the interval.
  Behind @{term i} the roles simply swap.  What remains in each case is the set of time-points
  the trace cannot yet rule out.

  The past direction is easy to overlook, and overlooking it is expensive.  A witness for
  @{text Since} at @{term i} certainly lies at or below @{term i}, so demanding settledness at
  every @{term "j \<le> i"} is SOUND; it is merely far more than the interval permits, and it would
  confine the entire past fragment to a prefix for no reason.  The past is not the rigid
  direction; it only looks that way if the bound is taken from the query point instead of from
  the interval.\<close>

definition rreach :: "'a rtrace \<Rightarrow> Interval.\<I> \<Rightarrow> nat \<Rightarrow> nat set" where
  "rreach \<pi> I i = {j. i \<le> j \<and> enat (rlower \<pi> j) \<le> rupper \<pi> i + right I}"

definition rreach_past :: "'a rtrace \<Rightarrow> Interval.\<I> \<Rightarrow> nat \<Rightarrow> nat set" where
  "rreach_past \<pi> I i = {j. j \<le> i \<and> enat (rlower \<pi> i) \<le> rupper \<pi> j + right I}"


text \<open>Every genuine witness is reachable in this sense.  This is the only place the complete
  trace appears: the coherence conditions below quantify over @{const rreach}, which the
  trace computes for itself, and @{term \<sigma>} enters only here, to justify that quantifying over
  it is enough.\<close>

lemma rreach_witness:
  assumes emb: "rembed \<pi> \<sigma>" and ij: "i \<le> j" and mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I"
  shows "j \<in> rreach \<pi> I i"
proof -
  have tij: "\<tau> \<sigma> i \<le> \<tau> \<sigma> j" using ij by simp
  have d: "enat (\<tau> \<sigma> j - \<tau> \<sigma> i) \<le> right I" using mem by simp
  have "enat (rlower \<pi> j) \<le> enat (\<tau> \<sigma> j)"
    using rembed_rlower_le[OF emb, of j] by simp
  also have "enat (\<tau> \<sigma> j) = enat (\<tau> \<sigma> i) + enat (\<tau> \<sigma> j - \<tau> \<sigma> i)" using tij by simp
  also have "\<dots> \<le> enat (\<tau> \<sigma> i) + right I" using d by (rule add_left_mono)
  also have "\<dots> \<le> rupper \<pi> i + right I"
    using rembed_le_rupper[OF emb, of i] by (rule add_right_mono)
  finally show ?thesis unfolding rreach_def using ij by simp
qed

lemma rreach_past_witness:
  assumes emb: "rembed \<pi> \<sigma>" and ji: "j \<le> i" and mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I"
  shows "j \<in> rreach_past \<pi> I i"
proof -
  have tji: "\<tau> \<sigma> j \<le> \<tau> \<sigma> i" using ji by simp
  have d: "enat (\<tau> \<sigma> i - \<tau> \<sigma> j) \<le> right I" using mem by simp
  have "enat (rlower \<pi> i) \<le> enat (\<tau> \<sigma> i)"
    using rembed_rlower_le[OF emb, of i] by simp
  also have "enat (\<tau> \<sigma> i) = enat (\<tau> \<sigma> j) + enat (\<tau> \<sigma> i - \<tau> \<sigma> j)" using tji by simp
  also have "\<dots> \<le> enat (\<tau> \<sigma> j) + right I" using d by (rule add_left_mono)
  also have "\<dots> \<le> rupper \<pi> j + right I"
    using rembed_le_rupper[OF emb, of j] by (rule add_right_mono)
  finally show ?thesis unfolding rreach_past_def using ji by simp
qed



text \<open>The prefix model bounds the reachable set.  This is the argument of
  @{thm [source] until_Inf_bound}, transposed to the trace: below the fixed point, some
  settled time-point @{term k} carries a timestamp exceeding everything @{term i} can reach,
  and a @{term j} at or beyond @{term k} would inherit that timestamp as a lower bound.  No
  complete trace is involved, and no satisfaction: the bound is a fact about the trace alone,
  which is what allows the coherence condition to be stated without either.\<close>

lemma rreach_of_oootrace_bound:
  fixes mn :: nat
  assumes i: "i < Inf {p. \<forall>k. k < wm_pred \<pi> \<and> k < mn \<longrightarrow> oooupper \<pi> p + right I \<ge> the (ooo\<tau> \<pi> k)}"
      and j: "j \<in> rreach (of_oootrace \<pi>) I i"
  shows "j < mn"
proof -
  let ?S = "{p. \<forall>k. k < wm_pred \<pi> \<and> k < mn \<longrightarrow> enat (the (ooo\<tau> \<pi> k)) \<le> oooupper \<pi> p + right I}"
  have "i \<notin> ?S" using i cInf_lower[of i ?S] by auto
  then obtain k where k1: "k < wm_pred \<pi>" and k2: "k < mn"
    and k3: "\<not> (enat (the (ooo\<tau> \<pi> k)) \<le> oooupper \<pi> i + right I)" by auto
  obtain t where t: "ooo\<tau> \<pi> k = Some t" using k1 nonzero_wm_pred_ooo\<tau> by blast
  have jlo: "enat (ooolower \<pi> j) \<le> oooupper \<pi> i + right I"
    using j unfolding rreach_def rlower_of_oootrace rupper_of_oootrace by simp
  have "\<not> (k \<le> j)"
  proof
    assume kj: "k \<le> j"
    have "t \<le> ooolower \<pi> j"
    proof (cases "k = j")
      case True
      then show ?thesis using t by (simp add: ooo\<tau>_Some_eq_ooolower)
    next
      case False
      then have "k < j" using kj by simp
      then show ?thesis using t by (rule ooolower_ge)
    qed
    hence le1: "enat (the (ooo\<tau> \<pi> k)) \<le> enat (ooolower \<pi> j)" using t by simp
    have "enat (the (ooo\<tau> \<pi> k)) \<le> oooupper \<pi> i + right I"
      using le1 jlo by (rule order_trans)
    with k3 show False by simp
  qed
  thus ?thesis using k2 by simp
qed

section \<open>Coherence\<close>

text \<open>A settledness family cannot be arbitrary.  Each condition below is read off what the
  corresponding case of the soundness and completeness argument requires: settledness of a
  compound must yield settledness of the parts, at the points where the parts are consulted.

  The base case is the one that carries the refinement.  A predicate verdict is settled
  exactly when the corresponding FACT is settled, so no watermark appears and the trace may
  settle one key at one time-point and nothing else.  Everywhere the preceding development
  wrote @{term "i < wm_pred \<pi>"} the condition reads @{term "r\<tau> \<pi> i \<noteq> None"} instead, which is
  what it always meant: the watermark was standing in for knowledge of a timestamp, and the
  refined trace records that per time-point and can state it directly.

  Two shapes recur among the compounds.  Where the watermark takes a minimum, coherence takes
  an INTERSECTION, and Union, Join and AntiJoin all read @{term "S c \<subseteq> S \<alpha> \<inter> S \<beta>"}.  Where a
  construct searches for a witness it cannot name in advance, coherence asks for settledness
  at the time-points the search can REACH, and at none beyond them.

  The reachability shape applies to past and future alike.  That is worth stating plainly,
  because the obvious reading of @{text Since} demands settledness at every @{term "j \<le> i"},
  which is downward closure to time-point @{term 0} and would leave the past fragment exactly
  as prefix-shaped as before.  The interval already excludes almost all of those candidates,
  and @{const rreach_past} keeps only the ones it does not, just as @{const rreach} does ahead
  of @{term i}.  Both bounds are computed by the trace from its own timestamps, so no complete
  trace occurs anywhere in the conditions.

  What no condition constrains is the VALUATION.  Settledness may be per-key without
  restriction anywhere in the language, and @{const AntiJoin}, the construct the motivating
  example turns on, asks for no closure at all: pointwise settledness of the single verdict it
  consults suffices.\<close>

definition coherent_rt ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data settled \<Rightarrow> bool" where
  "coherent_rt \<pi> S \<longleftrightarrow>
     (\<forall>r ts. S (Pred r ts) \<subseteq> {(v, i). ((r, map (eval_trm v) ts), i) \<in> rsettled \<pi>}) \<and>
     (\<forall>t1 t2. S (Equality t1 t2) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None}) \<and>
     (\<forall>\<alpha> x t. S (ExtendEq \<alpha> x t) \<subseteq> S \<alpha>) \<and>
     (\<forall>\<alpha> n a b. S (FilterEq \<alpha> n a b) \<subseteq> S \<alpha>) \<and>
     (\<forall>\<alpha> \<beta>. S (Union \<alpha> \<beta>) \<subseteq> S \<alpha> \<inter> S \<beta>) \<and>
     (\<forall>\<alpha> \<beta>. S (Join \<alpha> \<beta>) \<subseteq> S \<alpha> \<inter> S \<beta>) \<and>
     (\<forall>\<alpha> \<beta>. S (AntiJoin \<alpha> \<beta>) \<subseteq> S \<alpha> \<inter> S \<beta>) \<and>
     (\<forall>\<alpha>. S (Exists \<alpha>) \<subseteq> {(v, i). \<forall>z. (case_nat (Some z) v, i) \<in> S \<alpha>}) \<and>
     (\<forall>I \<beta>. S (Prev I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta>)}) \<and>
     (\<forall>I \<beta>. S (Next I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S \<beta>}) \<and>
     (\<forall>\<alpha> I \<beta>. S (Since \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> rreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))}) \<and>
     (\<forall>\<alpha> I \<beta>. S (NegSince \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> rreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))}) \<and>
     (\<forall>\<alpha> I \<beta>. S (Until \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> rreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))}) \<and>
     (\<forall>\<alpha> I \<beta>. S (NegUntil \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> rreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))})"

text \<open>The refined trace built from an out-of-order one is coherent for the prefix family.
  This is the test that the generalisation is genuine: the conditions are stated over an
  arbitrary settled set, and the prefix model still satisfies them.  Where the base case now
  asks for a settled fact, the prefix supplies one for every fact below the watermark; where
  the temporal conditions ask for a known timestamp, the prefix supplies one because a
  settled time-point has a timestamp by construction.\<close>

lemma coherent_rt_of_oootrace: "coherent_rt (of_oootrace \<pi>) (prefix_settled \<pi>)"
  unfolding coherent_rt_def prefix_settled_def rsettled_of_oootrace r\<tau>_of_oootrace
proof (intro conjI allI subsetI, goal_cases)
  case (2 t1 t2 x)
  then show ?case
    using nonzero_wm_pred_ooo\<tau>[of _ \<pi>] wm_le_wm_pred[of \<pi> "Equality t1 t2"]
    by (cases x) auto
next
  case (9 I \<beta> x)
  then show ?case
    using nonzero_wm_pred_ooo\<tau>[of _ \<pi>] wm_le_wm_pred[of \<pi> \<beta>] by (cases x) auto
next
  case (10 I \<beta> x)
  then show ?case
    using nonzero_wm_pred_ooo\<tau>[of _ \<pi>] wm_le_wm_pred[of \<pi> \<beta>] by (cases x) auto
next
  case (11 \<alpha> I \<beta> x)
  then show ?case
    using nonzero_wm_pred_ooo\<tau>[of _ \<pi>] wm_le_wm_pred[of \<pi> \<alpha>] wm_le_wm_pred[of \<pi> \<beta>]
    by (cases x) (auto simp: rreach_past_def)
next
  case (12 \<alpha> I \<beta> x)
  then show ?case
    using nonzero_wm_pred_ooo\<tau>[of _ \<pi>] wm_le_wm_pred[of \<pi> \<alpha>] wm_le_wm_pred[of \<pi> \<beta>]
    by (cases x) (auto simp: rreach_past_def)
next
  case (13 \<alpha> I \<beta> x)
  obtain v i where x: "x = (v, i)" by (cases x)
  have iw: "i < wm \<pi> (Until \<alpha> I \<beta>)" using 13 x by simp
  have iwp: "i < wm_pred \<pi>"
    using iw wm_le_wm_pred[of \<pi> "Until \<alpha> I \<beta>"] by (rule order.strict_trans2)
  have tsi: "ooo\<tau> \<pi> i \<noteq> None" using nonzero_wm_pred_ooo\<tau>[OF iwp] by auto
  have j: "ooo\<tau> \<pi> j \<noteq> None \<and> j < wm \<pi> \<beta> \<and> (\<forall>k \<in> {i ..< j}. k < wm \<pi> \<alpha>)"
    if jr: "j \<in> rreach (of_oootrace \<pi>) I i" for j
  proof -
    have jb: "j < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)"
      using rreach_of_oootrace_bound[OF iw[unfolded wm.simps] jr] .
    hence jbb: "j < wm \<pi> \<beta>" by simp
    have "j < wm_pred \<pi>" using jbb wm_le_wm_pred[of \<pi> \<beta>] by (rule order.strict_trans2)
    thus ?thesis using jb nonzero_wm_pred_ooo\<tau>[of j \<pi>] by auto
  qed
  show ?case unfolding x using tsi j by (auto simp del: wm.simps)
next
  case (14 \<alpha> I \<beta> x)
  obtain v i where x: "x = (v, i)" by (cases x)
  have iw: "i < wm \<pi> (NegUntil \<alpha> I \<beta>)" using 14 x by simp
  have iwp: "i < wm_pred \<pi>"
    using iw wm_le_wm_pred[of \<pi> "NegUntil \<alpha> I \<beta>"] by (rule order.strict_trans2)
  have tsi: "ooo\<tau> \<pi> i \<noteq> None" using nonzero_wm_pred_ooo\<tau>[OF iwp] by auto
  have j: "ooo\<tau> \<pi> j \<noteq> None \<and> j < wm \<pi> \<beta> \<and> (\<forall>k \<in> {i ..< j}. k < wm \<pi> \<alpha>)"
    if jr: "j \<in> rreach (of_oootrace \<pi>) I i" for j
  proof -
    have jb: "j < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)"
      using rreach_of_oootrace_bound[OF iw[unfolded wm.simps] jr] .
    hence jbb: "j < wm \<pi> \<beta>" by simp
    have "j < wm_pred \<pi>" using jbb wm_le_wm_pred[of \<pi> \<beta>] by (rule order.strict_trans2)
    thus ?thesis using jb nonzero_wm_pred_ooo\<tau>[of j \<pi>] by auto
  qed
  show ?case unfolding x using tsi j by (auto simp del: wm.simps)
qed (use wm_le_wm_pred in \<open>fastforce simp: less_le_trans\<close>)+

section \<open>Reading off a coherent family\<close>

text \<open>One destruction rule per constructor.  Each is the corresponding conjunct of
  @{const coherent_rt}, instantiated and stripped of its set comprehension, so that the
  induction below can quote a single named fact instead of unfolding a fourteen-fold
  conjunction in every case.\<close>

lemma coh_Pred:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Pred r ts)"
  shows "((r, map (eval_trm v) ts), i) \<in> rsettled \<pi>"
proof -
  have "S (Pred r ts) \<subseteq> {(v, i). ((r, map (eval_trm v) ts), i) \<in> rsettled \<pi>}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_Equality:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Equality t1 t2)"
  shows "r\<tau> \<pi> i \<noteq> None"
proof -
  have "S (Equality t1 t2) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_ExtendEq:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (ExtendEq \<alpha> x t)"
  shows "(v, i) \<in> S \<alpha>"
proof -
  have "S (ExtendEq \<alpha> x t) \<subseteq> S \<alpha>" using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_FilterEq:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (FilterEq \<alpha> n t1 t2)"
  shows "(v, i) \<in> S \<alpha>"
proof -
  have "S (FilterEq \<alpha> n t1 t2) \<subseteq> S \<alpha>" using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_Union:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (tra.Union \<alpha> \<beta>)"
  shows "(v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>"
proof -
  have "S (tra.Union \<alpha> \<beta>) \<subseteq> S \<alpha> \<inter> S \<beta>" using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_Join:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Join \<alpha> \<beta>)"
  shows "(v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>"
proof -
  have "S (Join \<alpha> \<beta>) \<subseteq> S \<alpha> \<inter> S \<beta>" using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_AntiJoin:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (AntiJoin \<alpha> \<beta>)"
  shows "(v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>"
proof -
  have "S (AntiJoin \<alpha> \<beta>) \<subseteq> S \<alpha> \<inter> S \<beta>" using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_Exists:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Exists \<alpha>)"
  shows "(case_nat (Some z) v, i) \<in> S \<alpha>"
proof -
  have "S (Exists \<alpha>) \<subseteq> {(v, i). \<forall>z. (case_nat (Some z) v, i) \<in> S \<alpha>}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_Prev:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Prev I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta>)"
proof -
  have "S (Prev I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta>)}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_Next:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Next I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S \<beta>"
proof -
  have "S (Next I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S \<beta>}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_Since:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Since \<alpha> I \<beta>)"
      and j: "j \<in> rreach_past \<pi> I i"
  shows "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and> (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>)"
proof -
  have "S (Since \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> rreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m j by auto
qed

lemma coh_NegSince:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (NegSince \<alpha> I \<beta>)"
      and j: "j \<in> rreach_past \<pi> I i"
  shows "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and> (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>)"
proof -
  have "S (NegSince \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> rreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m j by auto
qed

lemma coh_Until:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Until \<alpha> I \<beta>)" and j: "j \<in> rreach \<pi> I i"
  shows "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and> (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>)"
proof -
  have "S (Until \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> rreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))}"
    using c unfolding coherent_rt_def by blast
  thus ?thesis using m j by auto
qed

lemma coh_NegUntil:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (NegUntil \<alpha> I \<beta>)" and j: "j \<in> rreach \<pi> I i"
  shows "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and> (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>)"
proof -
  have "S (NegUntil \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> rreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))}"
    using c unfolding coherent_rt_def by blast
  thus ?thesis using m j by auto
qed

text \<open>The four temporal conditions demand a known timestamp at the query point unconditionally,
  outside the quantifier over the window.  The rules above cannot deliver that fact when the window
  is empty, since they take a member of it as a hypothesis, so the unconditional half is extracted
  separately here.\<close>

lemma coh_Since_\<tau>:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Since \<alpha> I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None"
proof -
  have "S (Since \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> rreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_NegSince_\<tau>:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (NegSince \<alpha> I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None"
proof -
  have "S (NegSince \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> rreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))}"
    using c unfolding coherent_rt_def by blast
  thus ?thesis using m by auto
qed

lemma coh_Until_\<tau>:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Until \<alpha> I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None"
proof -
  have "S (Until \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> rreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))}"
    using c unfolding coherent_rt_def by blast
  thus ?thesis using m by auto
qed

lemma coh_NegUntil_\<tau>:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (NegUntil \<alpha> I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None"
proof -
  have "S (NegUntil \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> rreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))}"
    using c unfolding coherent_rt_def by blast
  thus ?thesis using m by auto
qed

section \<open>Collapsing the timestamp condition\<close>

text \<open>The semantics quantifies over every timestamp the trace has not ruled out.  Where the
  trace knows a timestamp exactly, the two bounds meet and the quantifier collapses to the
  real timestamp, so a membership fact about @{term \<sigma>} discharges it.  These are the refined
  counterparts of @{thm [source] ts_cond_collapse} and @{thm [source] ts_cond_collapse_fut},
  and the hypothesis is the one the refinement makes available: not a watermark, but the
  timestamp of the single time-point involved.\<close>

lemma r\<tau>_rlength: "r\<tau> \<pi> i \<noteq> None \<Longrightarrow> i < rlength \<pi>"
  by transfer (auto split: if_splits)

lemma rts_cond_collapse:
  assumes i: "r\<tau> \<pi> i \<noteq> None" and j: "r\<tau> \<pi> j \<noteq> None" and emb: "rembed \<pi> \<sigma>"
      and mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I"
  shows "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t - t') I"
proof -
  obtain u where u: "r\<tau> \<pi> i = Some u" using i by auto
  obtain w where w: "r\<tau> \<pi> j = Some w" using j by auto
  have li: "rlower \<pi> i = \<tau> \<sigma> i" using u emb by (rule rembed_rlower_eq)
  have ui: "rupper \<pi> i = enat (\<tau> \<sigma> i)"
    using u emb r\<tau>_rlength[OF i] by (rule rembed_rupper_eq)
  have lj: "rlower \<pi> j = \<tau> \<sigma> j" using w emb by (rule rembed_rlower_eq)
  have uj: "rupper \<pi> j = enat (\<tau> \<sigma> j)"
    using w emb r\<tau>_rlength[OF j] by (rule rembed_rupper_eq)
  show ?thesis
  proof (intro allI impI)
    fix t t'
    assume "rlower \<pi> i \<le> t" and "enat t \<le> rupper \<pi> i"
       and "rlower \<pi> j \<le> t'" and "enat t' \<le> rupper \<pi> j"
    hence "\<tau> \<sigma> i \<le> t" and "enat t \<le> enat (\<tau> \<sigma> i)"
      and "\<tau> \<sigma> j \<le> t'" and "enat t' \<le> enat (\<tau> \<sigma> j)"
      using li ui lj uj by simp_all
    hence "t = \<tau> \<sigma> i" and "t' = \<tau> \<sigma> j" by simp_all
    thus "mem (t - t') I" using mem by simp
  qed
qed

lemma rts_cond_collapse_fut:
  assumes i: "r\<tau> \<pi> i \<noteq> None" and j: "r\<tau> \<pi> j \<noteq> None" and emb: "rembed \<pi> \<sigma>"
      and mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I"
  shows "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t' - t) I"
proof -
  obtain u where u: "r\<tau> \<pi> i = Some u" using i by auto
  obtain w where w: "r\<tau> \<pi> j = Some w" using j by auto
  have li: "rlower \<pi> i = \<tau> \<sigma> i" using u emb by (rule rembed_rlower_eq)
  have ui: "rupper \<pi> i = enat (\<tau> \<sigma> i)"
    using u emb r\<tau>_rlength[OF i] by (rule rembed_rupper_eq)
  have lj: "rlower \<pi> j = \<tau> \<sigma> j" using w emb by (rule rembed_rlower_eq)
  have uj: "rupper \<pi> j = enat (\<tau> \<sigma> j)"
    using w emb r\<tau>_rlength[OF j] by (rule rembed_rupper_eq)
  show ?thesis
  proof (intro allI impI)
    fix t t'
    assume "rlower \<pi> i \<le> t" and "enat t \<le> rupper \<pi> i"
       and "rlower \<pi> j \<le> t'" and "enat t' \<le> rupper \<pi> j"
    hence "\<tau> \<sigma> i \<le> t" and "enat t \<le> enat (\<tau> \<sigma> i)"
      and "\<tau> \<sigma> j \<le> t'" and "enat t' \<le> enat (\<tau> \<sigma> j)"
      using li ui lj uj by simp_all
    hence "t = \<tau> \<sigma> i" and "t' = \<tau> \<sigma> j" by simp_all
    thus "mem (t' - t) I" using mem by simp
  qed
qed

section \<open>Soundness and completeness of the refined semantics\<close>

text \<open>The main theorem of the section, and the one that decides whether the refinement is a
  generalisation or a mistake.  Both legs are proved at once, by a single induction on the
  formula, because negation swaps them: the soundness leg of @{term "AntiJoin \<alpha> \<beta>"} needs the
  completeness leg of @{term \<beta>}, and its completeness leg needs the soundness leg of
  @{term \<beta>}.

  Compare the statement with @{thm [source] ooomon_sound_complete}.  Soundness is unchanged.
  In completeness the hypothesis @{term "i < wm \<pi> \<alpha>"} has become @{term "(m, i) \<in> S \<alpha>"}: the
  monitor is required to report a satisfaction not once the whole prefix below @{term i} has
  settled, but once this valuation at this time-point has.  Everything else in the proof is
  the same argument; what changes is where each case gets its settledness from, and that is
  what the coherence conditions supply.\<close>

theorem ooomon_rt_sound_complete:
  assumes emb: "rembed \<pi> \<sigma>" and coh: "coherent_rt \<pi> S"
  shows "(\<forall>m v i. env_agree (FV_tra \<alpha>) m v \<longrightarrow> ooomon_rt S \<pi> m i \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha>) \<and>
         (\<forall>m v i. env_agree (FV_tra \<alpha>) m v \<longrightarrow> (m, i) \<in> S \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha> \<longrightarrow>
                  ooomon_rt S \<pi> m i \<alpha>)"
proof (induct \<alpha>)
  case (Pred r ts)
  have eq: "map (eval_trm m) ts = map (Formula.eval_trm v) ts"
    if "env_agree (FV_tra (Pred r ts)) m v" for m v
    using that by (intro map_cong[OF refl] eval_trm_env_agree) (force simp: env_agree_def)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Pred r ts)) m v"
      and mon: "ooomon_rt S \<pi> m i (Pred r ts)"
    have "(r, map (eval_trm m) ts) \<in> \<Gamma> \<sigma> i" using mon emb by (auto dest: r\<Gamma>_rembed)
    thus "ooosat \<sigma> v i (Pred r ts)" unfolding ooosat_def by (simp add: eq[OF ag])
  next
    fix m v i assume ag: "env_agree (FV_tra (Pred r ts)) m v"
      and s: "(m, i) \<in> S (Pred r ts)" and sat: "ooosat \<sigma> v i (Pred r ts)"
    have g: "(r, map (eval_trm m) ts) \<in> \<Gamma> \<sigma> i"
      using sat unfolding ooosat_def by (simp add: eq[OF ag])
    have st: "((r, map (eval_trm m) ts), i) \<in> rsettled \<pi>" using coh s by (rule coh_Pred)
    show "ooomon_rt S \<pi> m i (Pred r ts)" using rsettled_rembed[OF st g emb] by simp
  qed
next
  case (ExtendEq a x t)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (ExtendEq a x t)) m v"
      and mon: "ooomon_rt S \<pi> m i (ExtendEq a x t)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have et: "eval_trm m t = Formula.eval_trm v t"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have vx: "v ! x = the (m x)" using ag by (auto simp: env_agree_def)
    show "ooosat \<sigma> v i (ExtendEq a x t)"
      using ExtendEq mon aga et vx by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (ExtendEq a x t)) m v"
      and s: "(m, i) \<in> S (ExtendEq a x t)" and sat: "ooosat \<sigma> v i (ExtendEq a x t)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have sa: "(m, i) \<in> S a" using coh s by (rule coh_ExtendEq)
    have et: "eval_trm m t = Formula.eval_trm v t"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have vx: "v ! x = the (m x)" using ag by (auto simp: env_agree_def)
    show "ooomon_rt S \<pi> m i (ExtendEq a x t)"
      using ExtendEq sat sa aga et vx by (auto simp: ooosat_def)
  qed
next
  case (FilterEq a neg t1 t2)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (FilterEq a neg t1 t2)) m v"
      and mon: "ooomon_rt S \<pi> m i (FilterEq a neg t1 t2)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have e1: "eval_trm m t1 = Formula.eval_trm v t1"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have e2: "eval_trm m t2 = Formula.eval_trm v t2"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    show "ooosat \<sigma> v i (FilterEq a neg t1 t2)"
      using FilterEq mon aga e1 e2 by (auto simp: ooosat_def split: if_splits)
  next
    fix m v i assume ag: "env_agree (FV_tra (FilterEq a neg t1 t2)) m v"
      and s: "(m, i) \<in> S (FilterEq a neg t1 t2)" and sat: "ooosat \<sigma> v i (FilterEq a neg t1 t2)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have sa: "(m, i) \<in> S a" using coh s by (rule coh_FilterEq)
    have e1: "eval_trm m t1 = Formula.eval_trm v t1"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have e2: "eval_trm m t2 = Formula.eval_trm v t2"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    show "ooomon_rt S \<pi> m i (FilterEq a neg t1 t2)"
      using FilterEq sat sa aga e1 e2 by (auto simp: ooosat_def split: if_splits)
  qed
next
  case (Equality t1 t2)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Equality t1 t2)) m v"
      and mon: "ooomon_rt S \<pi> m i (Equality t1 t2)"
    have e1: "eval_trm m t1 = Formula.eval_trm v t1"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have e2: "eval_trm m t2 = Formula.eval_trm v t2"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    show "ooosat \<sigma> v i (Equality t1 t2)" using mon e1 e2 by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Equality t1 t2)) m v"
      and s: "(m, i) \<in> S (Equality t1 t2)" and sat: "ooosat \<sigma> v i (Equality t1 t2)"
    have e1: "eval_trm m t1 = Formula.eval_trm v t1"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have e2: "eval_trm m t2 = Formula.eval_trm v t2"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have "r\<tau> \<pi> i \<noteq> None" using coh s by (rule coh_Equality)
    thus "ooomon_rt S \<pi> m i (Equality t1 t2)" using sat e1 e2 by (auto simp: ooosat_def)
  qed
next
  case (Union a b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (tra.Union a b)) m v"
      and mon: "ooomon_rt S \<pi> m i (tra.Union a b)"
    have "env_agree (FV_tra a) m v" and "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    thus "ooosat \<sigma> v i (tra.Union a b)" using Union mon by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (tra.Union a b)) m v"
      and s: "(m, i) \<in> S (tra.Union a b)" and sat: "ooosat \<sigma> v i (tra.Union a b)"
    have "env_agree (FV_tra a) m v" and "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    thus "ooomon_rt S \<pi> m i (tra.Union a b)"
      using Union sat coh_Union[OF coh s] by (auto simp: ooosat_def)
  qed
next
  case (Join a b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Join a b)) m v"
      and mon: "ooomon_rt S \<pi> m i (Join a b)"
    have "env_agree (FV_tra a) m v" and "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    thus "ooosat \<sigma> v i (Join a b)" using Join mon by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Join a b)) m v"
      and s: "(m, i) \<in> S (Join a b)" and sat: "ooosat \<sigma> v i (Join a b)"
    have "env_agree (FV_tra a) m v" and "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    thus "ooomon_rt S \<pi> m i (Join a b)"
      using Join sat coh_Join[OF coh s] by (auto simp: ooosat_def)
  qed
next
  case (AntiJoin a b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (AntiJoin a b)) m v"
      and mon: "ooomon_rt S \<pi> m i (AntiJoin a b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    have sb: "(m, i) \<in> S b" using mon by simp
    have "ooosat \<sigma> v i a" using AntiJoin mon aga by (auto simp: ooosat_def)
    moreover have "\<not> ooosat \<sigma> v i b" using AntiJoin mon agb sb by auto
    ultimately show "ooosat \<sigma> v i (AntiJoin a b)" by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (AntiJoin a b)) m v"
      and s: "(m, i) \<in> S (AntiJoin a b)" and sat: "ooosat \<sigma> v i (AntiJoin a b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    have sa: "(m, i) \<in> S a" and sb: "(m, i) \<in> S b" using coh_AntiJoin[OF coh s] by auto
    have "ooomon_rt S \<pi> m i a" using AntiJoin sat sa aga by (auto simp: ooosat_def)
    moreover have "\<not> ooomon_rt S \<pi> m i b" using AntiJoin sat agb by (auto simp: ooosat_def)
    ultimately show "ooomon_rt S \<pi> m i (AntiJoin a b)" using sb by auto
  qed
next
  case (Exists a)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Exists a)) m v"
      and mon: "ooomon_rt S \<pi> m i (Exists a)"
    from mon obtain z where z: "ooomon_rt S \<pi> (case_nat (Some z) m) i a" by auto
    have "env_agree (FV_tra a) (case_nat (Some z) m) (z # v)" using ag by (rule env_agree_Exists)
    with Exists z have "ooosat \<sigma> (z # v) i a" by auto
    thus "ooosat \<sigma> v i (Exists a)" by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Exists a)) m v"
      and s: "(m, i) \<in> S (Exists a)" and sat: "ooosat \<sigma> v i (Exists a)"
    from sat obtain z where z: "ooosat \<sigma> (z # v) i a" by (auto simp: ooosat_def)
    have "env_agree (FV_tra a) (case_nat (Some z) m) (z # v)" using ag by (rule env_agree_Exists)
    moreover have "(case_nat (Some z) m, i) \<in> S a" using coh s by (rule coh_Exists)
    ultimately have "ooomon_rt S \<pi> (case_nat (Some z) m) i a" using Exists z by auto
    thus "ooomon_rt S \<pi> m i (Exists a)" by auto
  qed
next
  case (Next Iv a)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Next Iv a)) m v"
      and mon: "ooomon_rt S \<pi> m i (Next Iv a)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have "mem (\<tau> \<sigma> (Suc i) - \<tau> \<sigma> i) Iv"
      using mon rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by auto
    moreover have "ooosat \<sigma> v (Suc i) a" using Next mon aga by auto
    ultimately show "ooosat \<sigma> v i (Next Iv a)" by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Next Iv a)) m v"
      and s: "(m, i) \<in> S (Next Iv a)" and sat: "ooosat \<sigma> v i (Next Iv a)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have ti: "r\<tau> \<pi> i \<noteq> None" and ts: "r\<tau> \<pi> (Suc i) \<noteq> None" and sa: "(m, Suc i) \<in> S a"
      using coh_Next[OF coh s] by auto
    have mem: "mem (\<tau> \<sigma> (Suc i) - \<tau> \<sigma> i) Iv" using sat by (auto simp: ooosat_def)
    have "ooomon_rt S \<pi> m (Suc i) a" using Next sat sa aga by (auto simp: ooosat_def)
    thus "ooomon_rt S \<pi> m i (Next Iv a)"
      using rts_cond_collapse_fut[OF ti ts emb mem] by auto
  qed
next
  case (Prev Iv a)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Prev Iv a)) m v"
      and mon: "ooomon_rt S \<pi> m i (Prev Iv a)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    show "ooosat \<sigma> v i (Prev Iv a)"
      using Prev mon aga rembed_rlower_le[OF emb] rembed_le_rupper[OF emb]
      by (auto simp: ooosat_def split: nat.splits)
  next
    fix m v i assume ag: "env_agree (FV_tra (Prev Iv a)) m v"
      and s: "(m, i) \<in> S (Prev Iv a)" and sat: "ooosat \<sigma> v i (Prev Iv a)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    from sat obtain j where ij: "i = Suc j" by (auto simp: ooosat_def split: nat.splits)
    have ti: "r\<tau> \<pi> i \<noteq> None" and tj: "r\<tau> \<pi> j \<noteq> None" and sa: "(m, j) \<in> S a"
      using coh_Prev[OF coh s] ij by auto
    have mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv" using sat ij by (auto simp: ooosat_def)
    have "ooomon_rt S \<pi> m j a" using Prev sat sa ij aga by (auto simp: ooosat_def)
    thus "ooomon_rt S \<pi> m i (Prev Iv a)"
      using ij rts_cond_collapse[OF ti tj emb mem] by auto
  qed
next
  case (Since a Iv b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Since a Iv b)) m v"
      and mon: "ooomon_rt S \<pi> m i (Since a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from mon obtain j where ji: "j \<le> i"
      and ts: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                      rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t - t') Iv"
      and mb: "ooomon_rt S \<pi> m j b" and ma: "\<forall>k \<in> {j<..i}. ooomon_rt S \<pi> m k a" by auto
    have mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv"
      using ts rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by blast
    have "ooosat \<sigma> v j b" using Since mb agb by auto
    moreover have "\<And>k. k \<in> {j<..i} \<Longrightarrow> ooosat \<sigma> v k a" using Since ma aga by auto
    ultimately show "ooosat \<sigma> v i (Since a Iv b)" using ji mem by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Since a Iv b)) m v"
      and s: "(m, i) \<in> S (Since a Iv b)" and sat: "ooosat \<sigma> v i (Since a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from sat obtain j where ji: "j \<le> i" and mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {j<..i}. ooosat \<sigma> v k a"
      by (auto simp: ooosat_def)
    have jr: "j \<in> rreach_past \<pi> Iv i" using rreach_past_witness[OF emb ji mem] .
    have ti: "r\<tau> \<pi> i \<noteq> None" and tj: "r\<tau> \<pi> j \<noteq> None" and csb: "(m, j) \<in> S b"
      and csa: "\<forall>k \<in> {j<..i}. (m, k) \<in> S a"
      using coh_Since[OF coh s jr] by auto
    have "ooomon_rt S \<pi> m j b" using Since sb agb csb by auto
    moreover have "\<And>k. k \<in> {j<..i} \<Longrightarrow> ooomon_rt S \<pi> m k a" using Since sa aga csa by auto
    ultimately show "ooomon_rt S \<pi> m i (Since a Iv b)"
      using ji rts_cond_collapse[OF ti tj emb mem] by auto
  qed
next
  case (Until a Iv b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Until a Iv b)) m v"
      and mon: "ooomon_rt S \<pi> m i (Until a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from mon obtain j where ij: "i \<le> j"
      and ts: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                      rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t' - t) Iv"
      and mb: "ooomon_rt S \<pi> m j b" and ma: "\<forall>k \<in> {i..<j}. ooomon_rt S \<pi> m k a" by auto
    have mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) Iv"
      using ts rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by blast
    have "ooosat \<sigma> v j b" using Until mb agb by auto
    moreover have "\<And>k. k \<in> {i..<j} \<Longrightarrow> ooosat \<sigma> v k a" using Until ma aga by auto
    ultimately show "ooosat \<sigma> v i (Until a Iv b)" using ij mem by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Until a Iv b)) m v"
      and s: "(m, i) \<in> S (Until a Iv b)" and sat: "ooosat \<sigma> v i (Until a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from sat obtain j where ij: "i \<le> j" and mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) Iv"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {i..<j}. ooosat \<sigma> v k a"
      by (auto simp: ooosat_def)
    have jr: "j \<in> rreach \<pi> Iv i" using rreach_witness[OF emb ij mem] .
    have ti: "r\<tau> \<pi> i \<noteq> None" and tj: "r\<tau> \<pi> j \<noteq> None" and csb: "(m, j) \<in> S b"
      and csa: "\<forall>k \<in> {i..<j}. (m, k) \<in> S a"
      using coh_Until[OF coh s jr] by auto
    have "ooomon_rt S \<pi> m j b" using Until sb agb csb by auto
    moreover have "\<And>k. k \<in> {i..<j} \<Longrightarrow> ooomon_rt S \<pi> m k a" using Until sa aga csa by auto
    ultimately show "ooomon_rt S \<pi> m i (Until a Iv b)"
      using ij rts_cond_collapse_fut[OF ti tj emb mem] by auto
  qed
next
  case (NegSince a Iv b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (NegSince a Iv b)) m v"
      and mon: "ooomon_rt S \<pi> m i (NegSince a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from mon obtain j where ji: "j \<le> i"
      and ts: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                      rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t - t') Iv"
      and mb: "ooomon_rt S \<pi> m j b"
      and ma: "\<forall>k \<in> {j<..i}. (m, k) \<in> S a \<and> \<not> ooomon_rt S \<pi> m k a" by auto
    have mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv"
      using ts rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by blast
    have "ooosat \<sigma> v j b" using NegSince mb agb by auto
    moreover have "\<And>k. k \<in> {j<..i} \<Longrightarrow> \<not> ooosat \<sigma> v k a" using NegSince ma aga by blast
    ultimately show "ooosat \<sigma> v i (NegSince a Iv b)" using ji mem by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (NegSince a Iv b)) m v"
      and s: "(m, i) \<in> S (NegSince a Iv b)" and sat: "ooosat \<sigma> v i (NegSince a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from sat obtain j where ji: "j \<le> i" and mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {j<..i}. \<not> ooosat \<sigma> v k a"
      by (auto simp: ooosat_def)
    have jr: "j \<in> rreach_past \<pi> Iv i" using rreach_past_witness[OF emb ji mem] .
    have ti: "r\<tau> \<pi> i \<noteq> None" and tj: "r\<tau> \<pi> j \<noteq> None" and csb: "(m, j) \<in> S b"
      and csa: "\<forall>k \<in> {j<..i}. (m, k) \<in> S a"
      using coh_NegSince[OF coh s jr] by auto
    have "ooomon_rt S \<pi> m j b" using NegSince sb agb csb by auto
    moreover have "\<And>k. k \<in> {j<..i} \<Longrightarrow> (m, k) \<in> S a \<and> \<not> ooomon_rt S \<pi> m k a"
    proof -
      fix k assume k: "k \<in> {j<..i}"
      have kwa: "(m, k) \<in> S a" using k csa by auto
      have nsa: "\<not> ooosat \<sigma> v k a" using sa k by auto
      have "ooomon_rt S \<pi> m k a \<Longrightarrow> ooosat \<sigma> v k a" using NegSince(1) aga by blast
      thus "(m, k) \<in> S a \<and> \<not> ooomon_rt S \<pi> m k a" using kwa nsa by auto
    qed
    ultimately show "ooomon_rt S \<pi> m i (NegSince a Iv b)"
      using ji rts_cond_collapse[OF ti tj emb mem] by auto
  qed
next
  case (NegUntil a Iv b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (NegUntil a Iv b)) m v"
      and mon: "ooomon_rt S \<pi> m i (NegUntil a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from mon obtain j where ij: "i \<le> j"
      and ts: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                      rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t' - t) Iv"
      and mb: "ooomon_rt S \<pi> m j b"
      and ma: "\<forall>k \<in> {i..<j}. (m, k) \<in> S a \<and> \<not> ooomon_rt S \<pi> m k a" by auto
    have mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) Iv"
      using ts rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by blast
    have "ooosat \<sigma> v j b" using NegUntil mb agb by auto
    moreover have "\<And>k. k \<in> {i..<j} \<Longrightarrow> \<not> ooosat \<sigma> v k a" using NegUntil ma aga by blast
    ultimately show "ooosat \<sigma> v i (NegUntil a Iv b)" using ij mem by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (NegUntil a Iv b)) m v"
      and s: "(m, i) \<in> S (NegUntil a Iv b)" and sat: "ooosat \<sigma> v i (NegUntil a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from sat obtain j where ij: "i \<le> j" and mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) Iv"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {i..<j}. \<not> ooosat \<sigma> v k a"
      by (auto simp: ooosat_def)
    have jr: "j \<in> rreach \<pi> Iv i" using rreach_witness[OF emb ij mem] .
    have ti: "r\<tau> \<pi> i \<noteq> None" and tj: "r\<tau> \<pi> j \<noteq> None" and csb: "(m, j) \<in> S b"
      and csa: "\<forall>k \<in> {i..<j}. (m, k) \<in> S a"
      using coh_NegUntil[OF coh s jr] by auto
    have "ooomon_rt S \<pi> m j b" using NegUntil sb agb csb by auto
    moreover have "\<And>k. k \<in> {i..<j} \<Longrightarrow> (m, k) \<in> S a \<and> \<not> ooomon_rt S \<pi> m k a"
    proof -
      fix k assume k: "k \<in> {i..<j}"
      have kwa: "(m, k) \<in> S a" using k csa by auto
      have nsa: "\<not> ooosat \<sigma> v k a" using sa k by auto
      have "ooomon_rt S \<pi> m k a \<Longrightarrow> ooosat \<sigma> v k a" using NegUntil(1) aga by blast
      thus "(m, k) \<in> S a \<and> \<not> ooomon_rt S \<pi> m k a" using kwa nsa by auto
    qed
    ultimately show "ooomon_rt S \<pi> m i (NegUntil a Iv b)"
      using ij rts_cond_collapse_fut[OF ti tj emb mem] by auto
  qed
qed

text \<open>The two legs, separated.  Soundness does not depend on the verdict being SETTLED: the
  hypothesis @{term "(m, i) \<in> S \<alpha>"} is absent, so what the monitor reports is true of every
  completion whether or not the trace has committed to that verdict.

  It does still require the family to be COHERENT, and unavoidably so.  The soundness of an
  @{const AntiJoin} rests on the completeness of its right argument: the monitor may report
  @{term "\<alpha> \<and> \<not> \<beta>"} only because it has established that @{term \<beta>} would have been reported had
  it held, and that is a completeness claim, discharged by the settledness guard.  Soundness and
  completeness can be STATED apart but not PROVED apart, which is why the theorem above is a
  single induction.

  Completeness is where the refinement lives, and its hypothesis is now a statement about the
  single verdict being claimed rather than about the whole prefix beneath it.\<close>

theorem ooomon_rt_sound:
  "ooomon_rt S \<pi> m i \<alpha> \<Longrightarrow> rembed \<pi> \<sigma> \<Longrightarrow> coherent_rt \<pi> S \<Longrightarrow>
   env_agree (FV_tra \<alpha>) m v \<Longrightarrow> ooosat \<sigma> v i \<alpha>"
  using ooomon_rt_sound_complete by blast

theorem ooomon_rt_complete:
  "ooosat \<sigma> v i \<alpha> \<Longrightarrow> (m, i) \<in> S \<alpha> \<Longrightarrow> rembed \<pi> \<sigma> \<Longrightarrow> coherent_rt \<pi> S \<Longrightarrow>
   env_agree (FV_tra \<alpha>) m v \<Longrightarrow> ooomon_rt S \<pi> m i \<alpha>"
  using ooomon_rt_sound_complete by blast

section \<open>The preceding correctness theorem, recovered\<close>

text \<open>The subsumption statement.  This is @{thm [source] ooomon_sound_complete} verbatim, with
  its own proof discarded and replaced by an instantiation of the refined theorem at the
  prefix family.  Nothing in the earlier development is weakened or re-proved: it is the
  special case obtained by choosing the coarsest settledness family, and the refined theorem
  is what remains once that choice is not forced.\<close>

corollary ooomon_sound_complete_via_rt:
  assumes emb: "oooembed \<pi> \<sigma>"
  shows "(\<forall>m v i. env_agree (FV_tra \<alpha>) m v \<longrightarrow> ooomon \<pi> m i \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha>) \<and>
         (\<forall>m v i. env_agree (FV_tra \<alpha>) m v \<longrightarrow> i < wm \<pi> \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha> \<longrightarrow>
                  ooomon \<pi> m i \<alpha>)"
proof -
  have emb': "rembed (of_oootrace \<pi>) \<sigma>" using emb by (simp add: rembed_of_oootrace)
  have coh: "coherent_rt (of_oootrace \<pi>) (prefix_settled \<pi>)" by (rule coherent_rt_of_oootrace)
  show ?thesis
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra \<alpha>) m v" and mon: "ooomon \<pi> m i \<alpha>"
    have "ooomon_rt (prefix_settled \<pi>) (of_oootrace \<pi>) m i \<alpha>"
      using mon by (simp add: ooomon_rt_prefix)
    thus "ooosat \<sigma> v i \<alpha>" using emb' coh ag by (rule ooomon_rt_sound)
  next
    fix m v i assume ag: "env_agree (FV_tra \<alpha>) m v" and i: "i < wm \<pi> \<alpha>"
      and sat: "ooosat \<sigma> v i \<alpha>"
    have mem: "(m, i) \<in> prefix_settled \<pi> \<alpha>" using i by (simp add: prefix_settled_def)
    have "ooomon_rt (prefix_settled \<pi>) (of_oootrace \<pi>) m i \<alpha>"
      using ooomon_rt_complete[OF sat mem emb' coh ag] .
    thus "ooomon \<pi> m i \<alpha>" by (simp add: ooomon_rt_prefix)
  qed
qed

section \<open>Per-key progress licenses a correct verdict\<close>

text \<open>The claim the chapter turns on, stated once and for all: for an arbitrary trace, an
  arbitrary coherent family, an arbitrary pair of predicates and arbitrary argument lists.  A
  monitor may report an absence as soon as it HOLDS one fact and has SETTLED one other, and what
  it reports is then true in every completion.  No watermark occurs in the hypotheses, nothing is
  assumed about any fact besides the two named, and no time-point is assumed complete.

  The hypothesis @{term "(m, i) \<in> S (Pred r' ts')"} is the entire progress requirement, and it
  concerns one valuation at one time-point.  The witnesses in the following sections show that it
  is satisfiable by a coherent family; this theorem says what satisfying it buys.\<close>

theorem antijoin_verdict_pointwise:
  assumes present: "(r, map (eval_trm m) ts) \<in> r\<Gamma> \<pi> i"
      and absent:  "(r', map (eval_trm m) ts') \<notin> r\<Gamma> \<pi> i"
      and settled: "(m, i) \<in> S (Pred r' ts')"
  shows "ooomon_rt S \<pi> m i (AntiJoin (Pred r ts) (Pred r' ts'))"
  using present absent settled by simp

corollary antijoin_verdict_true:
  assumes coh: "coherent_rt \<pi> S" and emb: "rembed \<pi> \<sigma>"
      and ag: "env_agree (FV_tra (AntiJoin (Pred r ts) (Pred r' ts'))) m v"
      and present: "(r, map (eval_trm m) ts) \<in> r\<Gamma> \<pi> i"
      and absent:  "(r', map (eval_trm m) ts') \<notin> r\<Gamma> \<pi> i"
      and settled: "(m, i) \<in> S (Pred r' ts')"
  shows "ooosat \<sigma> v i (AntiJoin (Pred r ts) (Pred r' ts'))"
proof -
  have "ooomon_rt S \<pi> m i (AntiJoin (Pred r ts) (Pred r' ts'))"
    using present absent settled by (rule antijoin_verdict_pointwise)
  thus ?thesis using emb coh ag by (rule ooomon_rt_sound)
qed

text \<open>The examples that follow all instantiate this theorem at one formula, the motivating
  example of the introduction: a user for whom no server is recorded.  Fixing it here keeps the
  traces and the settledness families as the only things that vary between them.\<close>

abbreviation wit_present :: tra where
  "wit_present \<equiv> Pred (STR ''user'') [Formula.Var 0]"

abbreviation wit_absent :: tra where
  "wit_absent \<equiv> Pred (STR ''server'') [Formula.Var 0]"

abbreviation wit_fml :: tra where
  "wit_fml \<equiv> AntiJoin wit_present wit_absent"

section \<open>Why the witness range cannot be relativised\<close>

text \<open>@{const Until} and @{const Since} were relativised: their coherence conditions quantify not
  over every candidate witness but over the ones the trace cannot rule out, @{const rreach} and
  @{const rreach_past}, each justified by a witness lemma.  @{const Exists} was not, and it is
  worth being precise about why, because the obvious reason is wrong.

  The obvious reason would be that a trace cannot exclude a value at all, since presence in
  @{const rembed} is only an inclusion and a completion may carry facts the trace has never heard
  of.  That is false, and the whole preceding section depends on its being false: settledness is
  two-directional by @{thm [source] rsettled_iff}, so a fact that is settled and absent from the
  trace is absent from EVERY completion, which is exactly what licenses
  thm [source] wit_antijoin_verdict.  A trace can rule out values, and the relativised set
  @{term "{z. ((P, [z]), i) \<notin> rsettled \<pi>} \<union> {z. (P, [z]) \<in> r\<Gamma> \<pi> i}"} really is smaller than
  everything.

  The real reason is that any such set collapses.  Whatever candidate family is chosen, if it has
  the witness property that makes it sound, then relativising to it demands exactly what
  quantifying over all values demanded.  The mechanism is that the two requirements pull in
  opposite directions: soundness forces the candidate set to contain every value the trace has
  NOT settled, while the coherence condition demands settledness at every value in it.  The only
  values a sound candidate set may omit are the ones already settled, at which the obligation was
  free.  Relativisation removes exactly the obligations that cost nothing.\<close>

lemma funpow_Suc_zero [simp]: "(Suc ^^ n) 0 = n"
  by (induct n) auto

text \<open>The perturbation the argument needs: a completion with one more fact at one time-point.
  The trace type constrains only the timestamps, so adding a fact is always possible, and the
  timestamps are untouched.\<close>

lemma smap_snd_add_fact:
  "smap snd (smap (\<lambda>j. (if j = i then insert x (fst (s !! j)) else fst (s !! j), snd (s !! j))) nats)
   = smap snd s"
  by (subst stream_eq_iff) simp

lift_definition add_fact :: "'a \<Rightarrow> nat \<Rightarrow> 'a trace \<Rightarrow> 'a trace" is
  "\<lambda>x i s. smap (\<lambda>j. (if j = i then insert x (fst (s !! j)) else fst (s !! j), snd (s !! j))) nats"
  by (simp add: smap_snd_add_fact)

lemma \<Gamma>_add_fact: "\<Gamma> (add_fact x i \<sigma>) j = (if j = i then insert x (\<Gamma> \<sigma> j) else \<Gamma> \<sigma> j)"
  by transfer simp

lemma \<tau>_add_fact: "\<tau> (add_fact x i \<sigma>) j = \<tau> \<sigma> j"
  by transfer simp

text \<open>Adding an UNSETTLED fact preserves the embedding.  This is where the one-directionality of
  presence is doing its proper work: the trace is not obliged to hold the new fact, and it is not
  contradicted by it either, because it never claimed the fact was absent.\<close>

lemma rembed_add_fact:
  assumes emb: "rembed \<pi> \<sigma>" and ns: "(x, i) \<notin> rsettled \<pi>"
  shows "rembed \<pi> (add_fact x i \<sigma>)"
  unfolding rembed_def
proof (rule allI)
  fix j
  have e: "(case r\<tau> \<pi> j of None \<Rightarrow> True | Some tv \<Rightarrow> tv = \<tau> \<sigma> j) \<and>
           r\<Gamma> \<pi> j \<subseteq> \<Gamma> \<sigma> j \<and>
           (\<forall>y. (y, j) \<in> rsettled \<pi> \<longrightarrow> y \<in> \<Gamma> \<sigma> j \<longrightarrow> y \<in> r\<Gamma> \<pi> j)"
    using emb unfolding rembed_def by blast
  have c1: "case r\<tau> \<pi> j of None \<Rightarrow> True | Some tv \<Rightarrow> tv = \<tau> (add_fact x i \<sigma>) j"
    using e by (metis e \<tau>_add_fact)
  have c2: "r\<Gamma> \<pi> j \<subseteq> \<Gamma> (add_fact x i \<sigma>) j"
    using e by (auto simp: \<Gamma>_add_fact)
  have c3: "\<forall>y. (y, j) \<in> rsettled \<pi> \<longrightarrow> y \<in> \<Gamma> (add_fact x i \<sigma>) j \<longrightarrow> y \<in> r\<Gamma> \<pi> j"
  proof (intro allI impI)
    fix y assume st: "(y, j) \<in> rsettled \<pi>" and gy: "y \<in> \<Gamma> (add_fact x i \<sigma>) j"
    have yg: "y \<in> \<Gamma> \<sigma> j"
    proof (cases "j = i")
      case True
      have "y \<in> insert x (\<Gamma> \<sigma> j)" using gy True by (simp add: \<Gamma>_add_fact)
      moreover have "y \<noteq> x" using st ns True by auto
      ultimately show ?thesis by simp
    next
      case False
      thus ?thesis using gy by (simp add: \<Gamma>_add_fact)
    qed
    show "y \<in> r\<Gamma> \<pi> j" using st yg emb by (rule rsettled_rembed)
  qed
  show "(case r\<tau> \<pi> j of None \<Rightarrow> True | Some tv \<Rightarrow> tv = \<tau> (add_fact x i \<sigma>) j) \<and>
        r\<Gamma> \<pi> j \<subseteq> \<Gamma> (add_fact x i \<sigma>) j \<and>
        (\<forall>y. (y, j) \<in> rsettled \<pi> \<longrightarrow> y \<in> \<Gamma> (add_fact x i \<sigma>) j \<longrightarrow> y \<in> r\<Gamma> \<pi> j)"
    using c1 c2 c3 by blast
qed

text \<open>The collapse.  @{term Z} is an arbitrary candidate set; @{term wit} is the witness property
  that any sound relativisation must have, in the shape of @{thm [source] rreach_witness}; and
  @{term rel} is the relativised coherence condition at one point.  The conclusion is the
  unrelativised demand.  Note that no property of @{term Z} beyond soundness is used, so this
  applies in particular to the semantically optimal choice.\<close>

theorem exists_relativisation_collapses:
  fixes Z :: "event_data set" and vs :: "event_data list"
  assumes coh: "coherent_rt \<pi> S"
      and emb: "rembed \<pi> \<sigma>"
      and wit: "\<And>\<sigma>' z. rembed \<pi> \<sigma>' \<Longrightarrow> ooosat \<sigma>' (z # vs) i (Pred P [Formula.Var 0]) \<Longrightarrow> z \<in> Z"
      and rel: "\<And>z. z \<in> Z \<Longrightarrow> (case_nat (Some z) m, i) \<in> S (Pred P [Formula.Var 0])"
  shows "((P, [z]), i) \<in> rsettled \<pi>"
proof (rule ccontr)
  assume ns: "((P, [z]), i) \<notin> rsettled \<pi>"
  have emb': "rembed \<pi> (add_fact (P, [z]) i \<sigma>)" using emb ns by (rule rembed_add_fact)
  have sat: "ooosat (add_fact (P, [z]) i \<sigma>) (z # vs) i (Pred P [Formula.Var 0])"
    unfolding ooosat_def by (simp add: \<Gamma>_add_fact)
  have "z \<in> Z" using emb' sat by (rule wit)
  hence mem2: "(case_nat (Some z) m, i) \<in> S (Pred P [Formula.Var 0])" by (rule rel)
  have "((P, map (eval_trm (case_nat (Some z) m)) [Formula.Var 0]), i) \<in> rsettled \<pi>"
    using coh mem2 by (rule coh_Pred)
  hence "((P, [z]), i) \<in> rsettled \<pi>" by simp
  with ns show False by simp
qed

section \<open>What a quantifier demands, in general\<close>

text \<open>The witnesses below and above are existence claims, and a witness is the right form for
  those: to show that a granularity is attainable one exhibits a trace attaining it.  The claims
  ABOUT quantification are not existence claims, and they are stated here for an arbitrary trace,
  an arbitrary coherent family, an arbitrary predicate and an arbitrary argument list, so that
  nothing in the argument depends on the particular example.

  The first says what settling an existential costs.  It is not the relation, and it is not the
  time-point: it is the IMAGE of the argument list under the quantified variable.  For a unary
  atom whose argument is the bound variable that image is the whole relation, which is the worst
  case; for a binary atom with one free argument it is a slice; and if the bound variable does not
  reach the argument list at all it is a single fact.\<close>

lemma exists_demands_image:
  assumes coh: "coherent_rt \<pi> S" and mem: "(v, i) \<in> S (Exists (Pred r ts))"
  shows "((r, map (eval_trm (case_nat (Some z) v)) ts), i) \<in> rsettled \<pi>"
proof -
  have m2: "(case_nat (Some z) v, i) \<in> S (Pred r ts)" using coh mem by (rule coh_Exists)
  show ?thesis using coh m2 by (rule coh_Pred)
qed

text \<open>Contrapositively, one gap in that image is enough to block the existential outright.  This
  is the general form of the observation that a per-key family settles an open formula and
  nothing under its closure: a family that has decided one instantiation and not the others
  cannot settle the quantified formula, whatever else it settles.\<close>

theorem exists_needs_full_range:
  assumes coh: "coherent_rt \<pi> S"
      and miss: "((r, map (eval_trm (case_nat (Some z) v)) ts), i) \<notin> rsettled \<pi>"
  shows "(v, i) \<notin> S (Exists (Pred r ts))"
proof
  assume m: "(v, i) \<in> S (Exists (Pred r ts))"
  have "((r, map (eval_trm (case_nat (Some z) v)) ts), i) \<in> rsettled \<pi>"
    using coh m by (rule exists_demands_image)
  with miss show False by simp
qed

text \<open>And the general form of the necessity result.  Earlier this was shown by exhibiting a second
  completion of one particular trace; with @{const add_fact} available it holds of every trace at
  once.  If a fact is neither held nor settled, then some completion satisfies the corresponding
  atom there while the monitor does not report it, so no strengthening of the family alone could
  make the monitor complete at that point.  Note the third conclusion holds for EVERY family,
  since the atom case of @{const ooomon_rt} does not consult one.\<close>

theorem unsettled_absent_blocks_completeness:
  assumes emb: "rembed \<pi> \<sigma>"
      and ns: "((r, [z]), i) \<notin> rsettled \<pi>"
      and ab: "(r, [z]) \<notin> r\<Gamma> \<pi> i"
  shows "rembed \<pi> (add_fact (r, [z]) i \<sigma>)"
    and "ooosat (add_fact (r, [z]) i \<sigma>) (z # vs) i (Pred r [Formula.Var 0])"
    and "\<not> ooomon_rt S \<pi> (case_nat (Some z) m) i (Pred r [Formula.Var 0])"
proof -
  show "rembed \<pi> (add_fact (r, [z]) i \<sigma>)" using emb ns by (rule rembed_add_fact)
  show "ooosat (add_fact (r, [z]) i \<sigma>) (z # vs) i (Pred r [Formula.Var 0])"
    unfolding ooosat_def by (simp add: \<Gamma>_add_fact)
  show "\<not> ooomon_rt S \<pi> (case_nat (Some z) m) i (Pred r [Formula.Var 0])"
    using ab by simp
qed

text \<open>The same, one constructor further out, which is the shape the motivating example takes.
  Settling an existentially closed anti-join requires the guard relation settled across the whole
  range of the quantified variable; a family that has decided one instantiation cannot settle it.\<close>

theorem exists_antijoin_needs_full_range:
  assumes coh: "coherent_rt \<pi> S"
      and miss: "((r', map (eval_trm (case_nat (Some z) v)) ts'), i) \<notin> rsettled \<pi>"
  shows "(v, i) \<notin> S (Exists (AntiJoin (Pred r ts) (Pred r' ts')))"
proof
  assume m: "(v, i) \<in> S (Exists (AntiJoin (Pred r ts) (Pred r' ts')))"
  have m1: "(case_nat (Some z) v, i) \<in> S (AntiJoin (Pred r ts) (Pred r' ts'))"
    using coh m by (rule coh_Exists)
  have m2: "(case_nat (Some z) v, i) \<in> S (Pred r' ts')"
  proof -
    have "(case_nat (Some z) v, i) \<in> S (Pred r ts) \<and>
          (case_nat (Some z) v, i) \<in> S (Pred r' ts')"
      using coh m1 by (rule coh_AntiJoin)
    thus ?thesis by simp
  qed
  have "((r', map (eval_trm (case_nat (Some z) v)) ts'), i) \<in> rsettled \<pi>"
    using coh m2 by (rule coh_Pred)
  with miss show False by simp
qed

section \<open>The shape of a progress notion\<close>
text \<open>Everything above would remain true if @{const coherent_rt} secretly forced every coherent
  family to be a prefix.  The general theorem would still hold, the prefix family would still
  satisfy the conditions, and the development would still build; the refinement would simply be
  a more elaborate way of saying what the preceding correctness theorem already said.  An
  earlier version of the coherence conditions had exactly this defect, and nothing in the
  formalisation detected it.

  This section supplies the missing check.  A family is PREFIX SHAPED when, at every formula, it
  is a downward closed set of time-points carrying no information about the valuation.  Anything
  a watermark can express has that shape.  What follows exhibits a trace and a family that are
  coherent and do not, and it does so at @{const AntiJoin}, which is the construct that actually
  consults the family: a witness at @{const Pred} would separate the two notions without
  demonstrating that the separation buys a verdict, since the @{const Pred} case of
  @{const ooomon_rt} never reads @{term S}.\<close>

definition prefix_shaped :: "event_data settled \<Rightarrow> bool" where
  "prefix_shaped S \<longleftrightarrow> (\<forall>\<alpha>. \<exists>n. S \<alpha> = {(v, i). i < n})"

lemma prefix_shaped_prefix_settled: "prefix_shaped (prefix_settled \<pi>)"
  unfolding prefix_shaped_def
proof
  fix \<alpha> show "\<exists>n. prefix_settled \<pi> \<alpha> = {(v, i). i < n}"
    by (rule exI[of _ "wm \<pi> \<alpha>"]) (simp add: prefix_settled_def)
qed

text \<open>Between settling a prefix and settling a single key there is an intermediate notion: settle
  whole time-points, but not necessarily an initial run of them.  It is worth asking whether the
  refinement covers it, and the answer is that it does, as the special case in which the family
  ignores the valuation.

  A time-point is COMPLETE when every fact at it is decided.  A per-time-point progress notion is
  then a map from formulas to sets of complete time-points, and the family it induces is a
  cylinder: membership depends on @{term i} alone.\<close>

definition tp_complete :: "'a rtrace \<Rightarrow> nat \<Rightarrow> bool" where
  "tp_complete \<pi> i \<longleftrightarrow> (\<forall>x. (x, i) \<in> rsettled \<pi>)"

text \<open>Completeness of a time-point says exactly that the record there is not merely a subset of
  the truth but all of it.  One inclusion is the unconditional half of @{const rembed} and holds of
  every trace; the other is what the settled set buys.\<close>

lemma tp_complete_exact:
  assumes tc: "tp_complete \<pi> i" and emb: "rembed \<pi> \<sigma>"
  shows "r\<Gamma> \<pi> i = \<Gamma> \<sigma> i"
proof
  show "r\<Gamma> \<pi> i \<subseteq> \<Gamma> \<sigma> i" using emb unfolding rembed_def by blast
next
  show "\<Gamma> \<sigma> i \<subseteq> r\<Gamma> \<pi> i"
  proof
    fix x assume g: "x \<in> \<Gamma> \<sigma> i"
    have s: "(x, i) \<in> rsettled \<pi>" using tc unfolding tp_complete_def by blast
    show "x \<in> r\<Gamma> \<pi> i" using s g emb by (rule rsettled_rembed)
  qed
qed

definition tp_settled :: "(tra \<Rightarrow> nat set) \<Rightarrow> event_data settled" where
  "tp_settled D \<alpha> = {(v, i). i \<in> D \<alpha>}"

text \<open>Note that @{term D} is indexed by the formula, exactly as the watermark is.  A single set
  of time-points shared by all formulas would not do: @{const Next} would force it to be closed
  under successor and @{const Prev} under predecessor, hence empty or everything, and everything
  is impossible on a trace of finite length.  The watermark avoids this by shrinking as it
  passes a temporal operator, and any per-time-point notion has to do the same.

  The conditions below are a SUFFICIENT condition for coherence at such a family, not literally
  the specialisation of @{const coherent_rt} to it.  They differ in the base case: the
  specialisation would ask only that the facts named by the formula's own argument list be
  settled, whereas @{const tp_complete} asks that the whole time-point be, which is the notion
  the section is about and the stronger of the two.  Everything below is stated against the
  stronger reading.

  With that said, every valuation disappears, and one condition changes shape rather than merely
  losing an argument: @{const Exists} becomes the plain implication
  @{term "i \<in> D (Exists \<alpha>) \<longrightarrow> i \<in> D \<alpha>"}, with no quantifier over the witness.  That is
  the concrete advantage of settling time-points over settling keys, and it is the one place the
  two granularities trade against each other.\<close>

definition tp_coherent ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> (tra \<Rightarrow> nat set) \<Rightarrow> bool" where
  "tp_coherent \<pi> D \<longleftrightarrow>
     (\<forall>r ts i. i \<in> D (Pred r ts) \<longrightarrow> tp_complete \<pi> i) \<and>
     (\<forall>t1 t2 i. i \<in> D (Equality t1 t2) \<longrightarrow> r\<tau> \<pi> i \<noteq> None) \<and>
     (\<forall>\<alpha> x t i. i \<in> D (ExtendEq \<alpha> x t) \<longrightarrow> i \<in> D \<alpha>) \<and>
     (\<forall>\<alpha> n a b i. i \<in> D (FilterEq \<alpha> n a b) \<longrightarrow> i \<in> D \<alpha>) \<and>
     (\<forall>\<alpha> \<beta> i. i \<in> D (tra.Union \<alpha> \<beta>) \<longrightarrow> i \<in> D \<alpha> \<and> i \<in> D \<beta>) \<and>
     (\<forall>\<alpha> \<beta> i. i \<in> D (Join \<alpha> \<beta>) \<longrightarrow> i \<in> D \<alpha> \<and> i \<in> D \<beta>) \<and>
     (\<forall>\<alpha> \<beta> i. i \<in> D (AntiJoin \<alpha> \<beta>) \<longrightarrow> i \<in> D \<alpha> \<and> i \<in> D \<beta>) \<and>
     (\<forall>\<alpha> i. i \<in> D (Exists \<alpha>) \<longrightarrow> i \<in> D \<alpha>) \<and>
     (\<forall>I \<beta> i. i \<in> D (Prev I \<beta>) \<longrightarrow>
        r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta>)) \<and>
     (\<forall>I \<beta> i. i \<in> D (Next I \<beta>) \<longrightarrow>
        r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> Suc i \<in> D \<beta>) \<and>
     (\<forall>\<alpha> I \<beta> i. i \<in> D (Since \<alpha> I \<beta>) \<longrightarrow> r\<tau> \<pi> i \<noteq> None \<and>
        (\<forall>j \<in> rreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and>
           (\<forall>k \<in> {j <.. i}. k \<in> D \<alpha>))) \<and>
     (\<forall>\<alpha> I \<beta> i. i \<in> D (NegSince \<alpha> I \<beta>) \<longrightarrow> r\<tau> \<pi> i \<noteq> None \<and>
        (\<forall>j \<in> rreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and>
           (\<forall>k \<in> {j <.. i}. k \<in> D \<alpha>))) \<and>
     (\<forall>\<alpha> I \<beta> i. i \<in> D (Until \<alpha> I \<beta>) \<longrightarrow> r\<tau> \<pi> i \<noteq> None \<and>
        (\<forall>j \<in> rreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and>
           (\<forall>k \<in> {i ..< j}. k \<in> D \<alpha>))) \<and>
     (\<forall>\<alpha> I \<beta> i. i \<in> D (NegUntil \<alpha> I \<beta>) \<longrightarrow> r\<tau> \<pi> i \<noteq> None \<and>
        (\<forall>j \<in> rreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and>
           (\<forall>k \<in> {i ..< j}. k \<in> D \<alpha>)))"

theorem tp_coherent_coherent_rt:
  assumes c: "tp_coherent \<pi> D"
  shows "coherent_rt \<pi> (tp_settled D)"
proof -
  note c' = c[unfolded tp_coherent_def tp_complete_def]
  note P   = c'[THEN conjunct1, rule_format]
  note EQ  = c'[THEN conjunct2, THEN conjunct1, rule_format]
  note XE  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note FE  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note UN  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note JO  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note AJ  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note EXI = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note PV  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note NX  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note SI  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note NS  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note UT  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note NU  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, rule_format]
  show ?thesis
    unfolding coherent_rt_def tp_settled_def
  proof (intro conjI allI subsetI, goal_cases)
    case (1 r ts y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 1 have mem: "i \<in> D (Pred r ts)" by simp
    show ?case unfolding y using P[OF mem] by simp
  next
    case (2 t1 t2 y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 2 have mem: "i \<in> D (Equality t1 t2)" by simp
    show ?case unfolding y using EQ[OF mem] by simp
  next
    case (3 a xv t y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 3 have mem: "i \<in> D (ExtendEq a xv t)" by simp
    show ?case unfolding y using XE[OF mem] by simp
  next
    case (4 a n t1 t2 y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 4 have mem: "i \<in> D (FilterEq a n t1 t2)" by simp
    show ?case unfolding y using FE[OF mem] by simp
  next
    case (5 a b y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 5 have mem: "i \<in> D (tra.Union a b)" by simp
    show ?case unfolding y using UN[OF mem] by simp
  next
    case (6 a b y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 6 have mem: "i \<in> D (Join a b)" by simp
    show ?case unfolding y using JO[OF mem] by simp
  next
    case (7 a b y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 7 have mem: "i \<in> D (AntiJoin a b)" by simp
    show ?case unfolding y using AJ[OF mem] by simp
  next
    case (8 a y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 8 have mem: "i \<in> D (Exists a)" by simp
    show ?case unfolding y using EXI[OF mem] by simp
  next
    case (9 Iv b y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 9 have mem: "i \<in> D (Prev Iv b)" by simp
    show ?case unfolding y using PV[OF mem] by simp
  next
    case (10 Iv b y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 10 have mem: "i \<in> D (Next Iv b)" by simp
    show ?case unfolding y using NX[OF mem] by simp
  next
    case (11 a Iv b y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 11 have mem: "i \<in> D (Since a Iv b)" by simp
    show ?case unfolding y using SI[OF mem] by simp
  next
    case (12 a Iv b y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 12 have mem: "i \<in> D (NegSince a Iv b)" by simp
    show ?case unfolding y using NS[OF mem] by simp
  next
    case (13 a Iv b y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 13 have mem: "i \<in> D (Until a Iv b)" by simp
    show ?case unfolding y using UT[OF mem] by simp
  next
    case (14 a Iv b y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 14 have mem: "i \<in> D (NegUntil a Iv b)" by simp
    show ?case unfolding y using NU[OF mem] by simp
  qed
qed

text \<open>The three granularities, as a chain of shapes.  A family is TIME-POINT SHAPED when it does
  not distinguish valuations, which is the same as being induced by some @{term D}.\<close>

definition tp_shaped :: "event_data settled \<Rightarrow> bool" where
  "tp_shaped S \<longleftrightarrow> (\<exists>D. S = tp_settled D)"

lemma tp_shaped_iff: "tp_shaped S \<longleftrightarrow> (\<forall>\<alpha> v v' i. (v, i) \<in> S \<alpha> \<longrightarrow> (v', i) \<in> S \<alpha>)"
proof
  assume "tp_shaped S"
  then obtain D where "S = tp_settled D" unfolding tp_shaped_def by blast
  thus "\<forall>\<alpha> v v' i. (v, i) \<in> S \<alpha> \<longrightarrow> (v', i) \<in> S \<alpha>" by (simp add: tp_settled_def)
next
  assume ind: "\<forall>\<alpha> v v' i. (v, i) \<in> S \<alpha> \<longrightarrow> (v', i) \<in> S \<alpha>"
  have "S = tp_settled (\<lambda>\<alpha>. {i. \<exists>v. (v, i) \<in> S \<alpha>})"
    unfolding tp_settled_def using ind by (auto simp: fun_eq_iff set_eq_iff)
  thus "tp_shaped S" unfolding tp_shaped_def by blast
qed

lemma prefix_shaped_tp_shaped:
  assumes ps: "prefix_shaped S"
  shows "tp_shaped S"
  unfolding tp_shaped_iff
proof (intro allI impI)
  fix \<alpha> :: tra and v v' :: "nat \<rightharpoonup> event_data" and i :: nat
  assume mem: "(v, i) \<in> S \<alpha>"
  from ps obtain n where n: "S \<alpha> = {(v, i). i < n}"
    unfolding prefix_shaped_def by blast
  have "i < n" using mem n by simp
  thus "(v', i) \<in> S \<alpha>" using n by simp
qed

text \<open>Finally the coarsest notion is an instance too, so all three are values of one definition.
  The watermark is a per-time-point family whose sets happen to be downward closed.\<close>

theorem prefix_settled_tp_settled:
  "prefix_settled \<pi> = tp_settled (\<lambda>\<alpha>. {i. i < wm \<pi> \<alpha>})"
  unfolding prefix_settled_def tp_settled_def by simp

corollary prefix_settled_tp_shaped: "tp_shaped (prefix_settled \<pi>)"
  unfolding tp_shaped_def using prefix_settled_tp_settled by blast

text \<open>The picture the section leaves is not a ladder of successive weakenings but two independent
  axes.  Along the time-point axis, progress may be a prefix, or an arbitrary set of complete
  time-points subject to the reachability conditions.  Along the valuation axis it may be
  uniform, or per key.  The temporal operators constrain the first axis and say nothing about the
  second; @{const Exists} constrains the second and says nothing about the first.  A monitor that
  wanted both would pay both prices, and nothing in the development forces that choice.\<close>

text \<open>The prefix family, read per time-point, satisfies the per-time-point coherence
  conditions.  This is not an instance of @{thm [source] coherent_rt_of_oootrace}: at the base
  case @{const tp_coherent} makes the stronger demand, a complete time-point where the
  verdict-level condition asks only for the facts a formula names, and the prefix supplies it
  because below @{const wm_pred} everything is settled.  The remaining clauses are inherited
  from the verdict level by instantiating the valuation.  Together with
  @{thm [source] prefix_settled_tp_settled} this places the watermark inside the refinement at
  both levels: as a settledness family and as a per-time-point notion.\<close>

theorem tp_coherent_prefix:
  "tp_coherent (of_oootrace \<pi>) (\<lambda>\<alpha>. {i. i < wm \<pi> \<alpha>})"
proof -
  let ?D = "\<lambda>\<alpha>. {i. i < wm \<pi> \<alpha>}"
  let ?\<rho> = "of_oootrace \<pi>"
  let ?v = "Map.empty :: nat \<rightharpoonup> event_data"
  note coh = coherent_rt_of_oootrace[of \<pi>]
  have mem: "\<And>\<alpha> i. i \<in> ?D \<alpha> \<Longrightarrow> (?v, i) \<in> prefix_settled \<pi> \<alpha>"
    by (simp add: prefix_settled_def)
  have back_: "\<And>v \<alpha> i. (v, i) \<in> prefix_settled \<pi> \<alpha> \<Longrightarrow> i \<in> ?D \<alpha>"
    by (simp add: prefix_settled_def)
  have c1: "\<forall>r ts i. i \<in> ?D (Pred r ts) \<longrightarrow> tp_complete ?\<rho> i"
  proof (intro allI impI)
    fix r ts i assume "i \<in> ?D (Pred r ts)"
    hence "i < wm_pred \<pi>" by simp
    thus "tp_complete ?\<rho> i" by (simp add: tp_complete_def rsettled_of_oootrace)
  qed
  have c2: "\<forall>t1 t2 i. i \<in> ?D (Equality t1 t2) \<longrightarrow> r\<tau> ?\<rho> i \<noteq> None"
  proof (intro allI impI)
    fix t1 t2 i assume "i \<in> ?D (Equality t1 t2)"
    hence m: "(?v, i) \<in> prefix_settled \<pi> (Equality t1 t2)" by (rule mem)
    show "r\<tau> ?\<rho> i \<noteq> None" using coh m by (rule coh_Equality)
  qed
  have c3: "\<forall>\<alpha> x t i. i \<in> ?D (ExtendEq \<alpha> x t) \<longrightarrow> i \<in> ?D \<alpha>"
  proof (intro allI impI)
    fix \<alpha> x t i assume "i \<in> ?D (ExtendEq \<alpha> x t)"
    hence m: "(?v, i) \<in> prefix_settled \<pi> (ExtendEq \<alpha> x t)" by (rule mem)
    have "(?v, i) \<in> prefix_settled \<pi> \<alpha>" using coh m by (rule coh_ExtendEq)
    thus "i \<in> ?D \<alpha>" by (rule back_)
  qed
  have c4: "\<forall>\<alpha> n a b i. i \<in> ?D (FilterEq \<alpha> n a b) \<longrightarrow> i \<in> ?D \<alpha>"
  proof (intro allI impI)
    fix \<alpha> n a b i assume "i \<in> ?D (FilterEq \<alpha> n a b)"
    hence m: "(?v, i) \<in> prefix_settled \<pi> (FilterEq \<alpha> n a b)" by (rule mem)
    have "(?v, i) \<in> prefix_settled \<pi> \<alpha>" using coh m by (rule coh_FilterEq)
    thus "i \<in> ?D \<alpha>" by (rule back_)
  qed
  have c5: "\<forall>\<alpha> \<beta> i. i \<in> ?D (tra.Union \<alpha> \<beta>) \<longrightarrow> i \<in> ?D \<alpha> \<and> i \<in> ?D \<beta>"
  proof (intro allI impI)
    fix \<alpha> \<beta> i assume "i \<in> ?D (tra.Union \<alpha> \<beta>)"
    hence m: "(?v, i) \<in> prefix_settled \<pi> (tra.Union \<alpha> \<beta>)" by (rule mem)
    have "(?v, i) \<in> prefix_settled \<pi> \<alpha> \<and> (?v, i) \<in> prefix_settled \<pi> \<beta>"
      using coh m by (rule coh_Union)
    thus "i \<in> ?D \<alpha> \<and> i \<in> ?D \<beta>" using back_ by blast
  qed
  have c6: "\<forall>\<alpha> \<beta> i. i \<in> ?D (Join \<alpha> \<beta>) \<longrightarrow> i \<in> ?D \<alpha> \<and> i \<in> ?D \<beta>"
  proof (intro allI impI)
    fix \<alpha> \<beta> i assume "i \<in> ?D (Join \<alpha> \<beta>)"
    hence m: "(?v, i) \<in> prefix_settled \<pi> (Join \<alpha> \<beta>)" by (rule mem)
    have "(?v, i) \<in> prefix_settled \<pi> \<alpha> \<and> (?v, i) \<in> prefix_settled \<pi> \<beta>"
      using coh m by (rule coh_Join)
    thus "i \<in> ?D \<alpha> \<and> i \<in> ?D \<beta>" using back_ by blast
  qed
  have c7: "\<forall>\<alpha> \<beta> i. i \<in> ?D (AntiJoin \<alpha> \<beta>) \<longrightarrow> i \<in> ?D \<alpha> \<and> i \<in> ?D \<beta>"
  proof (intro allI impI)
    fix \<alpha> \<beta> i assume "i \<in> ?D (AntiJoin \<alpha> \<beta>)"
    hence m: "(?v, i) \<in> prefix_settled \<pi> (AntiJoin \<alpha> \<beta>)" by (rule mem)
    have "(?v, i) \<in> prefix_settled \<pi> \<alpha> \<and> (?v, i) \<in> prefix_settled \<pi> \<beta>"
      using coh m by (rule coh_AntiJoin)
    thus "i \<in> ?D \<alpha> \<and> i \<in> ?D \<beta>" using back_ by blast
  qed
  have c8: "\<forall>\<alpha> i. i \<in> ?D (Exists \<alpha>) \<longrightarrow> i \<in> ?D \<alpha>"
  proof (intro allI impI)
    fix \<alpha> i assume "i \<in> ?D (Exists \<alpha>)"
    hence m: "(?v, i) \<in> prefix_settled \<pi> (Exists \<alpha>)" by (rule mem)
    have "(case_nat (Some (EInt 0)) ?v, i) \<in> prefix_settled \<pi> \<alpha>"
      using coh m by (rule coh_Exists)
    thus "i \<in> ?D \<alpha>" by (rule back_)
  qed
  have c9: "\<forall>I \<beta> i. i \<in> ?D (Prev I \<beta>) \<longrightarrow>
      r\<tau> ?\<rho> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> ?\<rho> j \<noteq> None \<and> j \<in> ?D \<beta>)"
  proof (intro allI impI)
    fix I \<beta> i assume "i \<in> ?D (Prev I \<beta>)"
    hence m: "(?v, i) \<in> prefix_settled \<pi> (Prev I \<beta>)" by (rule mem)
    have "r\<tau> ?\<rho> i \<noteq> None \<and>
          (\<forall>j. i = Suc j \<longrightarrow> r\<tau> ?\<rho> j \<noteq> None \<and> (?v, j) \<in> prefix_settled \<pi> \<beta>)"
      using coh m by (rule coh_Prev)
    thus "r\<tau> ?\<rho> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> ?\<rho> j \<noteq> None \<and> j \<in> ?D \<beta>)"
      using back_ by blast
  qed
  have c10: "\<forall>I \<beta> i. i \<in> ?D (Next I \<beta>) \<longrightarrow>
      r\<tau> ?\<rho> i \<noteq> None \<and> r\<tau> ?\<rho> (Suc i) \<noteq> None \<and> Suc i \<in> ?D \<beta>"
  proof (intro allI impI)
    fix I \<beta> i assume "i \<in> ?D (Next I \<beta>)"
    hence m: "(?v, i) \<in> prefix_settled \<pi> (Next I \<beta>)" by (rule mem)
    have "r\<tau> ?\<rho> i \<noteq> None \<and> r\<tau> ?\<rho> (Suc i) \<noteq> None \<and>
          (?v, Suc i) \<in> prefix_settled \<pi> \<beta>"
      using coh m by (rule coh_Next)
    thus "r\<tau> ?\<rho> i \<noteq> None \<and> r\<tau> ?\<rho> (Suc i) \<noteq> None \<and> Suc i \<in> ?D \<beta>"
      using back_ by blast
  qed
  have c11: "\<forall>\<alpha> I \<beta> i. i \<in> ?D (Since \<alpha> I \<beta>) \<longrightarrow>
      r\<tau> ?\<rho> i \<noteq> None \<and>
      (\<forall>j \<in> rreach_past ?\<rho> I i. r\<tau> ?\<rho> j \<noteq> None \<and> j \<in> ?D \<beta> \<and>
         (\<forall>k \<in> {j <.. i}. k \<in> ?D \<alpha>))"
  proof (intro allI impI)
    fix \<alpha> I \<beta> i assume "i \<in> ?D (Since \<alpha> I \<beta>)"
    hence m: "(?v, i) \<in> prefix_settled \<pi> (Since \<alpha> I \<beta>)" by (rule mem)
    have t: "r\<tau> ?\<rho> i \<noteq> None" using coh m by (rule coh_Since_\<tau>)
    have w: "r\<tau> ?\<rho> j \<noteq> None \<and> j \<in> ?D \<beta> \<and> (\<forall>k \<in> {j <.. i}. k \<in> ?D \<alpha>)"
      if jr: "j \<in> rreach_past ?\<rho> I i" for j
    proof -
      have "r\<tau> ?\<rho> i \<noteq> None \<and> r\<tau> ?\<rho> j \<noteq> None \<and> (?v, j) \<in> prefix_settled \<pi> \<beta> \<and>
            (\<forall>k \<in> {j <.. i}. (?v, k) \<in> prefix_settled \<pi> \<alpha>)"
        using coh m jr by (rule coh_Since)
      thus ?thesis using back_ by blast
    qed
    show "r\<tau> ?\<rho> i \<noteq> None \<and>
      (\<forall>j \<in> rreach_past ?\<rho> I i. r\<tau> ?\<rho> j \<noteq> None \<and> j \<in> ?D \<beta> \<and>
         (\<forall>k \<in> {j <.. i}. k \<in> ?D \<alpha>))"
      using t w by blast
  qed
  have c12: "\<forall>\<alpha> I \<beta> i. i \<in> ?D (NegSince \<alpha> I \<beta>) \<longrightarrow>
      r\<tau> ?\<rho> i \<noteq> None \<and>
      (\<forall>j \<in> rreach_past ?\<rho> I i. r\<tau> ?\<rho> j \<noteq> None \<and> j \<in> ?D \<beta> \<and>
         (\<forall>k \<in> {j <.. i}. k \<in> ?D \<alpha>))"
  proof (intro allI impI)
    fix \<alpha> I \<beta> i assume "i \<in> ?D (NegSince \<alpha> I \<beta>)"
    hence m: "(?v, i) \<in> prefix_settled \<pi> (NegSince \<alpha> I \<beta>)" by (rule mem)
    have t: "r\<tau> ?\<rho> i \<noteq> None" using coh m by (rule coh_NegSince_\<tau>)
    have w: "r\<tau> ?\<rho> j \<noteq> None \<and> j \<in> ?D \<beta> \<and> (\<forall>k \<in> {j <.. i}. k \<in> ?D \<alpha>)"
      if jr: "j \<in> rreach_past ?\<rho> I i" for j
    proof -
      have "r\<tau> ?\<rho> i \<noteq> None \<and> r\<tau> ?\<rho> j \<noteq> None \<and> (?v, j) \<in> prefix_settled \<pi> \<beta> \<and>
            (\<forall>k \<in> {j <.. i}. (?v, k) \<in> prefix_settled \<pi> \<alpha>)"
        using coh m jr by (rule coh_NegSince)
      thus ?thesis using back_ by blast
    qed
    show "r\<tau> ?\<rho> i \<noteq> None \<and>
      (\<forall>j \<in> rreach_past ?\<rho> I i. r\<tau> ?\<rho> j \<noteq> None \<and> j \<in> ?D \<beta> \<and>
         (\<forall>k \<in> {j <.. i}. k \<in> ?D \<alpha>))"
      using t w by blast
  qed
  have c13: "\<forall>\<alpha> I \<beta> i. i \<in> ?D (Until \<alpha> I \<beta>) \<longrightarrow>
      r\<tau> ?\<rho> i \<noteq> None \<and>
      (\<forall>j \<in> rreach ?\<rho> I i. r\<tau> ?\<rho> j \<noteq> None \<and> j \<in> ?D \<beta> \<and>
         (\<forall>k \<in> {i ..< j}. k \<in> ?D \<alpha>))"
  proof (intro allI impI)
    fix \<alpha> I \<beta> i assume "i \<in> ?D (Until \<alpha> I \<beta>)"
    hence m: "(?v, i) \<in> prefix_settled \<pi> (Until \<alpha> I \<beta>)" by (rule mem)
    have t: "r\<tau> ?\<rho> i \<noteq> None" using coh m by (rule coh_Until_\<tau>)
    have w: "r\<tau> ?\<rho> j \<noteq> None \<and> j \<in> ?D \<beta> \<and> (\<forall>k \<in> {i ..< j}. k \<in> ?D \<alpha>)"
      if jr: "j \<in> rreach ?\<rho> I i" for j
    proof -
      have "r\<tau> ?\<rho> i \<noteq> None \<and> r\<tau> ?\<rho> j \<noteq> None \<and> (?v, j) \<in> prefix_settled \<pi> \<beta> \<and>
            (\<forall>k \<in> {i ..< j}. (?v, k) \<in> prefix_settled \<pi> \<alpha>)"
        using coh m jr by (rule coh_Until)
      thus ?thesis using back_ by blast
    qed
    show "r\<tau> ?\<rho> i \<noteq> None \<and>
      (\<forall>j \<in> rreach ?\<rho> I i. r\<tau> ?\<rho> j \<noteq> None \<and> j \<in> ?D \<beta> \<and>
         (\<forall>k \<in> {i ..< j}. k \<in> ?D \<alpha>))"
      using t w by blast
  qed
  have c14: "\<forall>\<alpha> I \<beta> i. i \<in> ?D (NegUntil \<alpha> I \<beta>) \<longrightarrow>
      r\<tau> ?\<rho> i \<noteq> None \<and>
      (\<forall>j \<in> rreach ?\<rho> I i. r\<tau> ?\<rho> j \<noteq> None \<and> j \<in> ?D \<beta> \<and>
         (\<forall>k \<in> {i ..< j}. k \<in> ?D \<alpha>))"
  proof (intro allI impI)
    fix \<alpha> I \<beta> i assume "i \<in> ?D (NegUntil \<alpha> I \<beta>)"
    hence m: "(?v, i) \<in> prefix_settled \<pi> (NegUntil \<alpha> I \<beta>)" by (rule mem)
    have t: "r\<tau> ?\<rho> i \<noteq> None" using coh m by (rule coh_NegUntil_\<tau>)
    have w: "r\<tau> ?\<rho> j \<noteq> None \<and> j \<in> ?D \<beta> \<and> (\<forall>k \<in> {i ..< j}. k \<in> ?D \<alpha>)"
      if jr: "j \<in> rreach ?\<rho> I i" for j
    proof -
      have "r\<tau> ?\<rho> i \<noteq> None \<and> r\<tau> ?\<rho> j \<noteq> None \<and> (?v, j) \<in> prefix_settled \<pi> \<beta> \<and>
            (\<forall>k \<in> {i ..< j}. (?v, k) \<in> prefix_settled \<pi> \<alpha>)"
        using coh m jr by (rule coh_NegUntil)
      thus ?thesis using back_ by blast
    qed
    show "r\<tau> ?\<rho> i \<noteq> None \<and>
      (\<forall>j \<in> rreach ?\<rho> I i. r\<tau> ?\<rho> j \<noteq> None \<and> j \<in> ?D \<beta> \<and>
         (\<forall>k \<in> {i ..< j}. k \<in> ?D \<alpha>))"
      using t w by blast
  qed
  show ?thesis
    unfolding tp_coherent_def
    using c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 by blast
qed


section \<open>The greatest coherent family\<close>

text \<open>Every condition of @{const coherent_rt} is an upper bound, so taking each as an equality
  yields the largest family a given trace admits.  This is what makes questions of the form ``can
  any coherent family settle this?'' answerable, and it answers them for the whole language rather
  than for whichever formulas an example happens to exercise.\<close>

primrec greatest_S ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> tra \<Rightarrow> ((nat \<rightharpoonup> event_data) \<times> nat) set" where
  "greatest_S \<pi> (Pred r ts) = {(v, i). ((r, map (eval_trm v) ts), i) \<in> rsettled \<pi>}"
| "greatest_S \<pi> (ExtendEq \<alpha> x t) = greatest_S \<pi> \<alpha>"
| "greatest_S \<pi> (FilterEq \<alpha> n t1 t2) = greatest_S \<pi> \<alpha>"
| "greatest_S \<pi> (Equality t1 t2) = {(v, i). r\<tau> \<pi> i \<noteq> None}"
| "greatest_S \<pi> (tra.Union \<alpha> \<beta>) = greatest_S \<pi> \<alpha> \<inter> greatest_S \<pi> \<beta>"
| "greatest_S \<pi> (Join \<alpha> \<beta>) = greatest_S \<pi> \<alpha> \<inter> greatest_S \<pi> \<beta>"
| "greatest_S \<pi> (AntiJoin \<alpha> \<beta>) = greatest_S \<pi> \<alpha> \<inter> greatest_S \<pi> \<beta>"
| "greatest_S \<pi> (Exists \<alpha>) =
     {(v, i). \<forall>z. (case_nat (Some z) v, i) \<in> greatest_S \<pi> \<alpha>}"
| "greatest_S \<pi> (Next I \<beta>) =
     {(v, i). r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> greatest_S \<pi> \<beta>}"
| "greatest_S \<pi> (Prev I \<beta>) =
     {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> greatest_S \<pi> \<beta>)}"
| "greatest_S \<pi> (Since \<alpha> I \<beta>) =
     {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> rreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> greatest_S \<pi> \<beta> \<and>
                 (\<forall>k \<in> {j <.. i}. (v, k) \<in> greatest_S \<pi> \<alpha>))}"
| "greatest_S \<pi> (Until \<alpha> I \<beta>) =
     {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> rreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> greatest_S \<pi> \<beta> \<and>
                 (\<forall>k \<in> {i ..< j}. (v, k) \<in> greatest_S \<pi> \<alpha>))}"
| "greatest_S \<pi> (NegSince \<alpha> I \<beta>) =
     {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> rreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> greatest_S \<pi> \<beta> \<and>
                 (\<forall>k \<in> {j <.. i}. (v, k) \<in> greatest_S \<pi> \<alpha>))}"
| "greatest_S \<pi> (NegUntil \<alpha> I \<beta>) =
     {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> rreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> greatest_S \<pi> \<beta> \<and>
                 (\<forall>k \<in> {i ..< j}. (v, k) \<in> greatest_S \<pi> \<alpha>))}"


text \<open>It is coherent, since every condition now holds by reflexivity.\<close>

lemma coherent_rt_greatest_S: "coherent_rt \<pi> (greatest_S \<pi>)"
  by (simp add: coherent_rt_def)

text \<open>And it is the greatest: anything any coherent family settles, this one settles.  The
  induction is a monotonicity argument, one case per constructor, each discharged by the
  corresponding condition of @{const coherent_rt} together with the induction hypotheses.\<close>

lemma greatest_S_greatest:
  assumes coh: "coherent_rt \<pi> S"
  shows "S \<alpha> \<subseteq> greatest_S \<pi> \<alpha>"
proof (induct \<alpha>)
  case (Pred r ts)
  show ?case using coh_Pred[OF coh] by auto
next
  case (ExtendEq \<alpha> x t)
  show ?case using coh_ExtendEq[OF coh] ExtendEq by auto
next
  case (FilterEq \<alpha> n t1 t2)
  show ?case using coh_FilterEq[OF coh] FilterEq by auto
next
  case (Equality t1 t2)
  show ?case using coh_Equality[OF coh] by auto
next
  case (Union \<alpha> \<beta>)
  show ?case
  proof (rule subsetI)
    fix x assume xs: "x \<in> S (tra.Union \<alpha> \<beta>)"
    obtain v i where x: "x = (v, i)" by (cases x)
    with xs have m: "(v, i) \<in> S (tra.Union \<alpha> \<beta>)" by simp
    have "(v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>" using coh m by (rule coh_Union)
    thus "x \<in> greatest_S \<pi> (tra.Union \<alpha> \<beta>)" unfolding x using Union by auto
  qed
next
  case (Join \<alpha> \<beta>)
  show ?case
  proof (rule subsetI)
    fix x assume xs: "x \<in> S (Join \<alpha> \<beta>)"
    obtain v i where x: "x = (v, i)" by (cases x)
    with xs have m: "(v, i) \<in> S (Join \<alpha> \<beta>)" by simp
    have "(v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>" using coh m by (rule coh_Join)
    thus "x \<in> greatest_S \<pi> (Join \<alpha> \<beta>)" unfolding x using Join by auto
  qed
next
  case (AntiJoin \<alpha> \<beta>)
  show ?case
  proof (rule subsetI)
    fix x assume xs: "x \<in> S (AntiJoin \<alpha> \<beta>)"
    obtain v i where x: "x = (v, i)" by (cases x)
    with xs have m: "(v, i) \<in> S (AntiJoin \<alpha> \<beta>)" by simp
    have "(v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>" using coh m by (rule coh_AntiJoin)
    thus "x \<in> greatest_S \<pi> (AntiJoin \<alpha> \<beta>)" unfolding x using AntiJoin by auto
  qed
next
  case (Exists \<alpha>)
  show ?case using coh_Exists[OF coh] Exists by auto
next
  case (Next I \<beta>)
  show ?case using coh_Next[OF coh] Next by auto
next
  case (Prev I \<beta>)
  show ?case using coh_Prev[OF coh] Prev by auto
next
  case (Since \<alpha> I \<beta>)
  show ?case
  proof (rule subsetI)
    fix x assume xs: "x \<in> S (Since \<alpha> I \<beta>)"
    obtain v i where x: "x = (v, i)" by (cases x)
    with xs have m: "(v, i) \<in> S (Since \<alpha> I \<beta>)" by simp
    have t: "r\<tau> \<pi> i \<noteq> None" using coh m by (rule coh_Since_\<tau>)
    have w: "r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> greatest_S \<pi> \<beta> \<and>
             (\<forall>k \<in> {j <.. i}. (v, k) \<in> greatest_S \<pi> \<alpha>)"
      if jr: "j \<in> rreach_past \<pi> I i" for j
      using coh_Since[OF coh m jr] Since by auto
    show "x \<in> greatest_S \<pi> (Since \<alpha> I \<beta>)" unfolding x using t w by simp
  qed
next
  case (Until \<alpha> I \<beta>)
  show ?case
  proof (rule subsetI)
    fix x assume xs: "x \<in> S (Until \<alpha> I \<beta>)"
    obtain v i where x: "x = (v, i)" by (cases x)
    with xs have m: "(v, i) \<in> S (Until \<alpha> I \<beta>)" by simp
    have t: "r\<tau> \<pi> i \<noteq> None" using coh m by (rule coh_Until_\<tau>)
    have w: "r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> greatest_S \<pi> \<beta> \<and>
             (\<forall>k \<in> {i ..< j}. (v, k) \<in> greatest_S \<pi> \<alpha>)"
      if jr: "j \<in> rreach \<pi> I i" for j
      using coh_Until[OF coh m jr] Until by auto
    show "x \<in> greatest_S \<pi> (Until \<alpha> I \<beta>)" unfolding x using t w by simp
  qed
next
  case (NegSince \<alpha> I \<beta>)
  show ?case
  proof (rule subsetI)
    fix x assume xs: "x \<in> S (NegSince \<alpha> I \<beta>)"
    obtain v i where x: "x = (v, i)" by (cases x)
    with xs have m: "(v, i) \<in> S (NegSince \<alpha> I \<beta>)" by simp
    have t: "r\<tau> \<pi> i \<noteq> None" using coh m by (rule coh_NegSince_\<tau>)
    have w: "r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> greatest_S \<pi> \<beta> \<and>
             (\<forall>k \<in> {j <.. i}. (v, k) \<in> greatest_S \<pi> \<alpha>)"
      if jr: "j \<in> rreach_past \<pi> I i" for j
      using coh_NegSince[OF coh m jr] NegSince by auto
    show "x \<in> greatest_S \<pi> (NegSince \<alpha> I \<beta>)" unfolding x using t w by simp
  qed
next
  case (NegUntil \<alpha> I \<beta>)
  show ?case
  proof (rule subsetI)
    fix x assume xs: "x \<in> S (NegUntil \<alpha> I \<beta>)"
    obtain v i where x: "x = (v, i)" by (cases x)
    with xs have m: "(v, i) \<in> S (NegUntil \<alpha> I \<beta>)" by simp
    have t: "r\<tau> \<pi> i \<noteq> None" using coh m by (rule coh_NegUntil_\<tau>)
    have w: "r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> greatest_S \<pi> \<beta> \<and>
             (\<forall>k \<in> {i ..< j}. (v, k) \<in> greatest_S \<pi> \<alpha>)"
      if jr: "j \<in> rreach \<pi> I i" for j
      using coh_NegUntil[OF coh m jr] NegUntil by auto
    show "x \<in> greatest_S \<pi> (NegUntil \<alpha> I \<beta>)" unfolding x using t w by simp
  qed
qed

corollary settleable_iff_greatest:
  "coherent_rt \<pi> S \<Longrightarrow> (m, i) \<in> S \<alpha> \<Longrightarrow> (m, i) \<in> greatest_S \<pi> \<alpha>"
  using greatest_S_greatest by blast

text \<open>The consequence that makes this worth stating.  To ask whether ANY coherent family can
  settle a formula at a point, it suffices to ask whether @{const greatest_S} does, and that is
  decided by the equations above rather than by whichever family an example happens to exhibit.
  For a @{text Since} the answer is: exactly when the timestamp is known and the whole window the
  interval can reach is itself settled.  A family that is empty at a temporal operator is
  therefore a property of that family, not a limit of the refinement.\<close>

lemma greatest_S_Since_iff:
  "((v, i) \<in> greatest_S \<pi> (Since \<alpha> I \<beta>)) =
     (r\<tau> \<pi> i \<noteq> None \<and>
      (\<forall>j \<in> rreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> greatest_S \<pi> \<beta> \<and>
         (\<forall>k \<in> {j <.. i}. (v, k) \<in> greatest_S \<pi> \<alpha>)))"
  by simp
section \<open>Growing the trace\<close>

text \<open>Nothing above says how a trace comes to be; the input relation is deliberately out of
  scope.  What can be said already is that the coherence conditions are stable under every way a
  trace can grow: more facts, more timestamps, more settled claims, more time-points.  Facts and
  settled pairs never occur negatively in the conditions, and timestamp information only shrinks
  the reachable windows, so growth loses obligations and never gains any.  This is the semantic
  half of the claim that progress accumulates; the input discipline that enforces the growth is
  future work, and this section is what it will discharge per token.\<close>

definition rextends :: "'a rtrace \<Rightarrow> 'a rtrace \<Rightarrow> bool" where
  "rextends \<pi>' \<pi> \<longleftrightarrow>
     rlength \<pi> \<le> rlength \<pi>' \<and>
     (\<forall>i. r\<Gamma> \<pi> i \<subseteq> r\<Gamma> \<pi>' i) \<and>
     rsettled \<pi> \<subseteq> rsettled \<pi>' \<and>
     (\<forall>i t. r\<tau> \<pi> i = Some t \<longrightarrow> r\<tau> \<pi>' i = Some t)"

lemma rextends_r\<tau>:
  assumes e: "rextends \<pi>' \<pi>" and t: "r\<tau> \<pi> i \<noteq> None"
  shows "r\<tau> \<pi>' i \<noteq> None"
proof -
  obtain u where "r\<tau> \<pi> i = Some u" using t by (cases "r\<tau> \<pi> i") auto
  hence "r\<tau> \<pi>' i = Some u" using e unfolding rextends_def by blast
  thus ?thesis by simp
qed

lemma rlower_rextends:
  assumes e: "rextends \<pi>' \<pi>"
  shows "rlower \<pi> i \<le> rlower \<pi>' i"
proof -
  have mono: "\<And>u. u \<in> Option.these (r\<tau> \<pi> ` {x. x \<le> i}) \<Longrightarrow>
                   u \<in> Option.these (r\<tau> \<pi>' ` {x. x \<le> i})"
  proof -
    fix u assume "u \<in> Option.these (r\<tau> \<pi> ` {x. x \<le> i})"
    then obtain k where k: "k \<le> i" and kt: "r\<tau> \<pi> k = Some u"
      by (auto simp: Option.these_def)
    have "r\<tau> \<pi>' k = Some u" using e kt unfolding rextends_def by blast
    thus "u \<in> Option.these (r\<tau> \<pi>' ` {x. x \<le> i})"
      using k by (force simp: Option.these_def)
  qed
  have sub: "insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> i}))
             \<subseteq> insert 0 (Option.these (r\<tau> \<pi>' ` {x. x \<le> i}))"
    using mono by auto
  have fin: "finite (insert 0 (Option.these (r\<tau> \<pi>' ` {x. x \<le> i})))"
    by (simp add: Option.these_def)
  show ?thesis unfolding rlower_def using sub fin by (intro Max_mono) auto
qed

lemma rupper_rextends:
  assumes e: "rextends \<pi>' \<pi>"
  shows "rupper \<pi>' i \<le> rupper \<pi> i"
proof -
  have mono: "\<And>u. u \<in> Option.these (r\<tau> \<pi> ` {x. i \<le> x \<and> x < rlength \<pi>}) \<Longrightarrow>
                   u \<in> Option.these (r\<tau> \<pi>' ` {x. i \<le> x \<and> x < rlength \<pi>'})"
  proof -
    fix u assume "u \<in> Option.these (r\<tau> \<pi> ` {x. i \<le> x \<and> x < rlength \<pi>})"
    then obtain k where k1: "i \<le> k" and k2: "k < rlength \<pi>" and kt: "r\<tau> \<pi> k = Some u"
      by (auto simp: Option.these_def)
    have le: "rlength \<pi> \<le> rlength \<pi>'" using e unfolding rextends_def by blast
    have k2': "k < rlength \<pi>'" using k2 le by (rule order.strict_trans2)
    have "r\<tau> \<pi>' k = Some u" using e kt unfolding rextends_def by blast
    thus "u \<in> Option.these (r\<tau> \<pi>' ` {x. i \<le> x \<and> x < rlength \<pi>'})"
      using k1 k2' by (force simp: Option.these_def)
  qed
  have sub: "insert \<infinity> (enat ` Option.these (r\<tau> \<pi> ` {x. i \<le> x \<and> x < rlength \<pi>}))
             \<subseteq> insert \<infinity> (enat ` Option.these (r\<tau> \<pi>' ` {x. i \<le> x \<and> x < rlength \<pi>'}))"
    using mono by auto
  have eqi: "{x. i \<le> x \<and> x < rlength \<pi>'} = {i ..< rlength \<pi>'}" by auto
  have fin: "finite (insert \<infinity> (enat ` Option.these (r\<tau> \<pi>' ` {x. i \<le> x \<and> x < rlength \<pi>'})))"
    unfolding eqi by (simp add: Option.these_def)
  show ?thesis unfolding rupper_def using sub fin by (intro Min_antimono) auto
qed

lemma rreach_rextends:
  assumes e: "rextends \<pi>' \<pi>"
  shows "rreach \<pi>' I i \<subseteq> rreach \<pi> I i"
proof
  fix j assume "j \<in> rreach \<pi>' I i"
  hence ij: "i \<le> j" and bnd: "enat (rlower \<pi>' j) \<le> rupper \<pi>' i + right I"
    unfolding rreach_def by auto
  have lo: "enat (rlower \<pi> j) \<le> enat (rlower \<pi>' j)"
    using rlower_rextends[OF e] by simp
  have up: "rupper \<pi>' i + right I \<le> rupper \<pi> i + right I"
    using rupper_rextends[OF e] by (rule add_right_mono)
  have "enat (rlower \<pi> j) \<le> rupper \<pi>' i + right I" using lo bnd by (rule order_trans)
  hence "enat (rlower \<pi> j) \<le> rupper \<pi> i + right I" using up by (rule order_trans)
  thus "j \<in> rreach \<pi> I i" unfolding rreach_def using ij by simp
qed

lemma rreach_past_rextends:
  assumes e: "rextends \<pi>' \<pi>"
  shows "rreach_past \<pi>' I i \<subseteq> rreach_past \<pi> I i"
proof
  fix j assume "j \<in> rreach_past \<pi>' I i"
  hence ji: "j \<le> i" and bnd: "enat (rlower \<pi>' i) \<le> rupper \<pi>' j + right I"
    unfolding rreach_past_def by auto
  have lo: "enat (rlower \<pi> i) \<le> enat (rlower \<pi>' i)"
    using rlower_rextends[OF e] by simp
  have up: "rupper \<pi>' j + right I \<le> rupper \<pi> j + right I"
    using rupper_rextends[OF e] by (rule add_right_mono)
  have "enat (rlower \<pi> i) \<le> rupper \<pi>' j + right I" using lo bnd by (rule order_trans)
  hence "enat (rlower \<pi> i) \<le> rupper \<pi> j + right I" using up by (rule order_trans)
  thus "j \<in> rreach_past \<pi> I i" unfolding rreach_past_def using ji by simp
qed

text \<open>Coherence survives growth.  A settledness family that is admissible for a trace remains
  admissible for every extension of it, so nothing an input step does can invalidate the claims
  already made.\<close>

theorem tp_coherent_rextends:
  assumes e: "rextends \<pi>' \<pi>" and c: "tp_coherent \<pi> D"
  shows "tp_coherent \<pi>' D"
proof -
  note c' = c[unfolded tp_coherent_def]
  note P   = c'[THEN conjunct1, rule_format]
  note EQ  = c'[THEN conjunct2, THEN conjunct1, rule_format]
  note XE  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note FE  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note UN  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note JO  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note AJ  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note EXI = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note PV  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note NX  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note SI  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note NS  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note UT  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note NU  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, rule_format]
  have c1: "\<forall>r ts i. i \<in> D (Pred r ts) \<longrightarrow> tp_complete \<pi>' i"
  proof (intro allI impI)
    fix r ts i assume "i \<in> D (Pred r ts)"
    hence "tp_complete \<pi> i" by (rule P)
    thus "tp_complete \<pi>' i" using e unfolding tp_complete_def rextends_def by blast
  qed
  have c2: "\<forall>t1 t2 i. i \<in> D (Equality t1 t2) \<longrightarrow> r\<tau> \<pi>' i \<noteq> None"
  proof (intro allI impI)
    fix t1 t2 i assume "i \<in> D (Equality t1 t2)"
    hence "r\<tau> \<pi> i \<noteq> None" by (rule EQ)
    thus "r\<tau> \<pi>' i \<noteq> None" by (rule rextends_r\<tau>[OF e])
  qed
  have c3: "\<forall>\<alpha> x t i. i \<in> D (ExtendEq \<alpha> x t) \<longrightarrow> i \<in> D \<alpha>"
    by (intro allI impI) (erule XE)
  have c4: "\<forall>\<alpha> n a b i. i \<in> D (FilterEq \<alpha> n a b) \<longrightarrow> i \<in> D \<alpha>"
    by (intro allI impI) (erule FE)
  have c5: "\<forall>\<alpha> \<beta> i. i \<in> D (tra.Union \<alpha> \<beta>) \<longrightarrow> i \<in> D \<alpha> \<and> i \<in> D \<beta>"
    by (intro allI impI) (erule UN)
  have c6: "\<forall>\<alpha> \<beta> i. i \<in> D (Join \<alpha> \<beta>) \<longrightarrow> i \<in> D \<alpha> \<and> i \<in> D \<beta>"
    by (intro allI impI) (erule JO)
  have c7: "\<forall>\<alpha> \<beta> i. i \<in> D (AntiJoin \<alpha> \<beta>) \<longrightarrow> i \<in> D \<alpha> \<and> i \<in> D \<beta>"
    by (intro allI impI) (erule AJ)
  have c8: "\<forall>\<alpha> i. i \<in> D (Exists \<alpha>) \<longrightarrow> i \<in> D \<alpha>"
    by (intro allI impI) (erule EXI)
  have c9: "\<forall>I \<beta> i. i \<in> D (Prev I \<beta>) \<longrightarrow>
      r\<tau> \<pi>' i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi>' j \<noteq> None \<and> j \<in> D \<beta>)"
  proof (intro allI impI)
    fix I \<beta> i assume "i \<in> D (Prev I \<beta>)"
    note hp = PV[OF this]
    have t: "r\<tau> \<pi>' i \<noteq> None" using conjunct1[OF hp] by (rule rextends_r\<tau>[OF e])
    have w: "r\<tau> \<pi>' j \<noteq> None \<and> j \<in> D \<beta>" if ij: "i = Suc j" for j
    proof -
      have h: "r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta>" using conjunct2[OF hp] ij by blast
      have "r\<tau> \<pi>' j \<noteq> None" using conjunct1[OF h] by (rule rextends_r\<tau>[OF e])
      thus ?thesis using h by blast
    qed
    show "r\<tau> \<pi>' i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi>' j \<noteq> None \<and> j \<in> D \<beta>)"
      using t w by blast
  qed
  have c10: "\<forall>I \<beta> i. i \<in> D (Next I \<beta>) \<longrightarrow>
      r\<tau> \<pi>' i \<noteq> None \<and> r\<tau> \<pi>' (Suc i) \<noteq> None \<and> Suc i \<in> D \<beta>"
  proof (intro allI impI)
    fix I \<beta> i assume "i \<in> D (Next I \<beta>)"
    note hp = NX[OF this]
    have t1: "r\<tau> \<pi>' i \<noteq> None" using conjunct1[OF hp] by (rule rextends_r\<tau>[OF e])
    have t2: "r\<tau> \<pi>' (Suc i) \<noteq> None"
      using conjunct1[OF conjunct2[OF hp]] by (rule rextends_r\<tau>[OF e])
    show "r\<tau> \<pi>' i \<noteq> None \<and> r\<tau> \<pi>' (Suc i) \<noteq> None \<and> Suc i \<in> D \<beta>"
      using t1 t2 conjunct2[OF conjunct2[OF hp]] by blast
  qed
  have c11: "\<forall>\<alpha> I \<beta> i. i \<in> D (Since \<alpha> I \<beta>) \<longrightarrow>
      r\<tau> \<pi>' i \<noteq> None \<and>
      (\<forall>j \<in> rreach_past \<pi>' I i. r\<tau> \<pi>' j \<noteq> None \<and> j \<in> D \<beta> \<and>
         (\<forall>k \<in> {j <.. i}. k \<in> D \<alpha>))"
  proof (intro allI impI)
    fix \<alpha> I \<beta> i assume "i \<in> D (Since \<alpha> I \<beta>)"
    note hp = SI[OF this]
    have t: "r\<tau> \<pi>' i \<noteq> None" using conjunct1[OF hp] by (rule rextends_r\<tau>[OF e])
    have w: "r\<tau> \<pi>' j \<noteq> None \<and> j \<in> D \<beta> \<and> (\<forall>k \<in> {j <.. i}. k \<in> D \<alpha>)"
      if jr: "j \<in> rreach_past \<pi>' I i" for j
    proof -
      have jr0: "j \<in> rreach_past \<pi> I i" using rreach_past_rextends[OF e] jr by blast
      have h: "r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and> (\<forall>k \<in> {j <.. i}. k \<in> D \<alpha>)"
        using conjunct2[OF hp] jr0 by blast
      have "r\<tau> \<pi>' j \<noteq> None" using conjunct1[OF h] by (rule rextends_r\<tau>[OF e])
      thus ?thesis using h by blast
    qed
    show "r\<tau> \<pi>' i \<noteq> None \<and>
      (\<forall>j \<in> rreach_past \<pi>' I i. r\<tau> \<pi>' j \<noteq> None \<and> j \<in> D \<beta> \<and>
         (\<forall>k \<in> {j <.. i}. k \<in> D \<alpha>))"
      using t w by blast
  qed
  have c12: "\<forall>\<alpha> I \<beta> i. i \<in> D (NegSince \<alpha> I \<beta>) \<longrightarrow>
      r\<tau> \<pi>' i \<noteq> None \<and>
      (\<forall>j \<in> rreach_past \<pi>' I i. r\<tau> \<pi>' j \<noteq> None \<and> j \<in> D \<beta> \<and>
         (\<forall>k \<in> {j <.. i}. k \<in> D \<alpha>))"
  proof (intro allI impI)
    fix \<alpha> I \<beta> i assume "i \<in> D (NegSince \<alpha> I \<beta>)"
    note hp = NS[OF this]
    have t: "r\<tau> \<pi>' i \<noteq> None" using conjunct1[OF hp] by (rule rextends_r\<tau>[OF e])
    have w: "r\<tau> \<pi>' j \<noteq> None \<and> j \<in> D \<beta> \<and> (\<forall>k \<in> {j <.. i}. k \<in> D \<alpha>)"
      if jr: "j \<in> rreach_past \<pi>' I i" for j
    proof -
      have jr0: "j \<in> rreach_past \<pi> I i" using rreach_past_rextends[OF e] jr by blast
      have h: "r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and> (\<forall>k \<in> {j <.. i}. k \<in> D \<alpha>)"
        using conjunct2[OF hp] jr0 by blast
      have "r\<tau> \<pi>' j \<noteq> None" using conjunct1[OF h] by (rule rextends_r\<tau>[OF e])
      thus ?thesis using h by blast
    qed
    show "r\<tau> \<pi>' i \<noteq> None \<and>
      (\<forall>j \<in> rreach_past \<pi>' I i. r\<tau> \<pi>' j \<noteq> None \<and> j \<in> D \<beta> \<and>
         (\<forall>k \<in> {j <.. i}. k \<in> D \<alpha>))"
      using t w by blast
  qed
  have c13: "\<forall>\<alpha> I \<beta> i. i \<in> D (Until \<alpha> I \<beta>) \<longrightarrow>
      r\<tau> \<pi>' i \<noteq> None \<and>
      (\<forall>j \<in> rreach \<pi>' I i. r\<tau> \<pi>' j \<noteq> None \<and> j \<in> D \<beta> \<and>
         (\<forall>k \<in> {i ..< j}. k \<in> D \<alpha>))"
  proof (intro allI impI)
    fix \<alpha> I \<beta> i assume "i \<in> D (Until \<alpha> I \<beta>)"
    note hp = UT[OF this]
    have t: "r\<tau> \<pi>' i \<noteq> None" using conjunct1[OF hp] by (rule rextends_r\<tau>[OF e])
    have w: "r\<tau> \<pi>' j \<noteq> None \<and> j \<in> D \<beta> \<and> (\<forall>k \<in> {i ..< j}. k \<in> D \<alpha>)"
      if jr: "j \<in> rreach \<pi>' I i" for j
    proof -
      have jr0: "j \<in> rreach \<pi> I i" using rreach_rextends[OF e] jr by blast
      have h: "r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and> (\<forall>k \<in> {i ..< j}. k \<in> D \<alpha>)"
        using conjunct2[OF hp] jr0 by blast
      have "r\<tau> \<pi>' j \<noteq> None" using conjunct1[OF h] by (rule rextends_r\<tau>[OF e])
      thus ?thesis using h by blast
    qed
    show "r\<tau> \<pi>' i \<noteq> None \<and>
      (\<forall>j \<in> rreach \<pi>' I i. r\<tau> \<pi>' j \<noteq> None \<and> j \<in> D \<beta> \<and>
         (\<forall>k \<in> {i ..< j}. k \<in> D \<alpha>))"
      using t w by blast
  qed
  have c14: "\<forall>\<alpha> I \<beta> i. i \<in> D (NegUntil \<alpha> I \<beta>) \<longrightarrow>
      r\<tau> \<pi>' i \<noteq> None \<and>
      (\<forall>j \<in> rreach \<pi>' I i. r\<tau> \<pi>' j \<noteq> None \<and> j \<in> D \<beta> \<and>
         (\<forall>k \<in> {i ..< j}. k \<in> D \<alpha>))"
  proof (intro allI impI)
    fix \<alpha> I \<beta> i assume "i \<in> D (NegUntil \<alpha> I \<beta>)"
    note hp = NU[OF this]
    have t: "r\<tau> \<pi>' i \<noteq> None" using conjunct1[OF hp] by (rule rextends_r\<tau>[OF e])
    have w: "r\<tau> \<pi>' j \<noteq> None \<and> j \<in> D \<beta> \<and> (\<forall>k \<in> {i ..< j}. k \<in> D \<alpha>)"
      if jr: "j \<in> rreach \<pi>' I i" for j
    proof -
      have jr0: "j \<in> rreach \<pi> I i" using rreach_rextends[OF e] jr by blast
      have h: "r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and> (\<forall>k \<in> {i ..< j}. k \<in> D \<alpha>)"
        using conjunct2[OF hp] jr0 by blast
      have "r\<tau> \<pi>' j \<noteq> None" using conjunct1[OF h] by (rule rextends_r\<tau>[OF e])
      thus ?thesis using h by blast
    qed
    show "r\<tau> \<pi>' i \<noteq> None \<and>
      (\<forall>j \<in> rreach \<pi>' I i. r\<tau> \<pi>' j \<noteq> None \<and> j \<in> D \<beta> \<and>
         (\<forall>k \<in> {i ..< j}. k \<in> D \<alpha>))"
      using t w by blast
  qed
  show ?thesis
    unfolding tp_coherent_def
    using c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 by blast
qed


section \<open>Example: complete time-points, with a gap\<close>

text \<open>The base case of the refinement, and the one a system is most likely to be able to supply.
  Suppose the instrumentation can certify individual time-points but cannot certify a prefix,
  because its sources are partitioned and one of them is late.  It signals that time-points
  @{term 0}, @{term 1} and @{term 3} are complete, and says nothing about @{term 2}.

  A watermark cannot use the third of those signals.  Its value here is @{term 2}, since that is
  how far the completed points run without a gap, so every verdict at time-point @{term 3} is
  withheld even though the system has explicitly certified that time-point.  A settled SET loses
  nothing: it records all three, and the monitor answers at @{term 3} immediately.

  The trace below is that situation.  Time-point @{term 3} carries the fact
  @{text "user(0)"}; no @{text "server(0)"} occurs anywhere; and everything at time-points
  @{term 0}, @{term 1} and @{term 3} is settled.\<close>

lift_definition gap_trace :: "(Formula.name \<times> event_data list) rtrace" is
  "([({}, Some 0), ({}, Some 1), ({}, Some 2), ({(STR ''user'', [EInt 0])}, Some 3)],
    {q. snd q = 0 \<or> snd q = 1 \<or> snd q = (3 :: nat)})"
  by auto

lemma rsettled_gap_trace:
  "rsettled gap_trace = {q. snd q = 0 \<or> snd q = 1 \<or> snd q = 3}"
  by transfer simp

lemma r\<Gamma>_gap_trace_3: "r\<Gamma> gap_trace 3 = {(STR ''user'', [EInt 0])}"
  by transfer (simp add: nth_Cons')

lemma tp_complete_gap_trace: "tp_complete gap_trace i \<longleftrightarrow> (i = 0 \<or> i = 1 \<or> i = 3)"
  unfolding tp_complete_def rsettled_gap_trace by simp

text \<open>The progress notion is the set of certified time-points, carried through the formula by the
  conditions of @{const tp_coherent}.  Nothing here mentions a valuation: this is progress at its
  coarsest useful granularity, one step finer than a watermark and no finer.\<close>

primrec D_gap :: "tra \<Rightarrow> nat set" where
  "D_gap (Pred r ts) = {0, 1, 3}"
| "D_gap (ExtendEq \<alpha> x t) = {}"
| "D_gap (FilterEq \<alpha> n t1 t2) = {}"
| "D_gap (Equality t1 t2) = {}"
| "D_gap (tra.Union \<alpha> \<beta>) = {}"
| "D_gap (Join \<alpha> \<beta>) = {}"
| "D_gap (AntiJoin \<alpha> \<beta>) = D_gap \<alpha> \<inter> D_gap \<beta>"
| "D_gap (Exists \<alpha>) = {}"
| "D_gap (Next I \<beta>) = {}"
| "D_gap (Prev I \<beta>) = {}"
| "D_gap (Since \<alpha> I \<beta>) = {}"
| "D_gap (Until \<alpha> I \<beta>) = {}"
| "D_gap (NegSince \<alpha> I \<beta>) = {}"
| "D_gap (NegUntil \<alpha> I \<beta>) = {}"

lemma tp_coherent_gap: "tp_coherent gap_trace D_gap"
  by (simp add: tp_coherent_def tp_complete_gap_trace)

theorem coherent_rt_gap: "coherent_rt gap_trace (tp_settled D_gap)"
  using tp_coherent_gap by (rule tp_coherent_coherent_rt)

text \<open>The verdict at the gapped time-point.  An @{const AntiJoin} consults the settled set only at
  the point it is reporting, so a certified time-point is exactly what it needs, and the gap at
  @{term 2} is irrelevant to it.\<close>

theorem gap_antijoin_verdict:
  assumes key: "the (m 0) = EInt 0"
  shows "ooomon_rt (tp_settled D_gap) gap_trace m 3 wit_fml"
proof (rule antijoin_verdict_pointwise)
  show "(STR ''user'', map (eval_trm m) [Formula.Var 0]) \<in> r\<Gamma> gap_trace 3"
    using key by (simp add: r\<Gamma>_gap_trace_3)
  show "(STR ''server'', map (eval_trm m) [Formula.Var 0]) \<notin> r\<Gamma> gap_trace 3"
    using key by (simp add: r\<Gamma>_gap_trace_3)
  show "(m, 3) \<in> tp_settled D_gap (Pred (STR ''server'') [Formula.Var 0])"
    by (simp add: tp_settled_def)
qed

text \<open>And the sense in which this is ahead of a watermark, stated as a theorem rather than as an
  observation about one number.  No prefix-shaped family that is coherent for this trace can
  settle anything at time-point @{term 3}: being downward closed, it would have to settle
  time-point @{term 2} as well, and the trace has not certified @{term 2}.  The verdict above is
  therefore unavailable to any watermark whatsoever, not merely to the one this trace induces.\<close>

theorem prefix_family_blocked_at_gap:
  assumes coh: "coherent_rt gap_trace S"
      and ps: "prefix_shaped S"
      and mem: "(v, 3) \<in> S (Pred r ts)"
  shows False
proof -
  from ps obtain n where n: "S (Pred r ts) = {(v, i). i < n}"
    unfolding prefix_shaped_def by blast
  have "(3 :: nat) < n" using mem n by simp
  hence m2: "(v, 2) \<in> S (Pred r ts)" using n by simp
  have "((r, map (eval_trm v) ts), 2) \<in> rsettled gap_trace"
    using coh m2 by (rule coh_Pred)
  thus False by (simp add: rsettled_gap_trace)
qed

text \<open>The separation of the two shapes follows, and is the general form of the same point.\<close>

theorem gap_tp_shaped: "tp_shaped (tp_settled D_gap)"
  unfolding tp_shaped_def by blast

theorem gap_not_prefix_shaped: "\<not> prefix_shaped (tp_settled D_gap)"
proof
  assume "prefix_shaped (tp_settled D_gap)"
  then obtain n where n: "tp_settled D_gap (Pred (STR ''p'') []) = {(v, i). i < n}"
    unfolding prefix_shaped_def by blast
  have iff: "((v :: nat \<rightharpoonup> event_data, i) \<in> tp_settled D_gap (Pred (STR ''p'') [])) = (i < n)"
    for v i using n by auto
  have "(3 :: nat) < n"
    using iff[of "\<lambda>_. None" 3] by (simp add: tp_settled_def)
  moreover have "\<not> (2 :: nat) < n"
    using iff[of "\<lambda>_. None" 2] by (simp add: tp_settled_def)
  ultimately show False by simp
qed

text \<open>The other half of the picture, and the reason the gap is not simply free.  A temporal
  operator consults the settled set across the range its interval can reach, so if that range
  crosses the gap it cannot decide.  Whenever time-point @{term 2} is reachable from
  @{term 3}, which it is for any interval whose right endpoint is at least one time unit, no
  coherent family settles a @{text Since} at @{term 3}.  The operator is not unsound there; it
  is silent, which is correct.\<close>

theorem gap_since_blocked:
  assumes coh: "coherent_rt gap_trace S"
      and reach: "2 \<in> rreach_past gap_trace I 3"
      and mem: "(v, 3) \<in> S (Since \<alpha> I (Pred r ts))"
  shows False
proof -
  have "r\<tau> gap_trace 3 \<noteq> None \<and> r\<tau> gap_trace 2 \<noteq> None \<and>
        (v, 2) \<in> S (Pred r ts) \<and> (\<forall>k \<in> {2 <.. 3}. (v, k) \<in> S \<alpha>)"
    using coh mem reach by (rule coh_Since)
  hence m2: "(v, 2) \<in> S (Pred r ts)" by simp
  have "((r, map (eval_trm v) ts), 2) \<in> rsettled gap_trace"
    using coh m2 by (rule coh_Pred)
  thus False by (simp add: rsettled_gap_trace)
qed

text \<open>The gapped verdict is about something.  A completion of the gapped trace is constructed
  as for the per-key witness: the one fact at its one time-point, timestamps running as the
  indices, nothing else anywhere.  Soundness at the gapped trace therefore quantifies over a
  non-empty set of completions, and the verdict of @{thm [source] gap_antijoin_verdict} is true
  in all of them.\<close>

lemma r\<tau>_gap_trace_0 [simp]: "r\<tau> gap_trace 0 = Some 0"
  by transfer (simp add: nth_Cons')
lemma r\<tau>_gap_trace_1 [simp]: "r\<tau> gap_trace 1 = Some 1"
  by transfer (simp add: nth_Cons')
lemma r\<tau>_gap_trace_2 [simp]: "r\<tau> gap_trace 2 = Some 2"
  by transfer (simp add: nth_Cons')
lemma r\<tau>_gap_trace_3 [simp]: "r\<tau> gap_trace 3 = Some 3"
  by transfer (simp add: nth_Cons')
lemma r\<tau>_gap_trace_ge [simp]: "4 \<le> i \<Longrightarrow> r\<tau> gap_trace i = None"
  by transfer simp
lemma r\<Gamma>_gap_trace_0 [simp]: "r\<Gamma> gap_trace 0 = {}"
  by transfer (simp add: nth_Cons')
lemma r\<Gamma>_gap_trace_1 [simp]: "r\<Gamma> gap_trace 1 = {}"
  by transfer (simp add: nth_Cons')
lemma r\<Gamma>_gap_trace_2 [simp]: "r\<Gamma> gap_trace 2 = {}"
  by transfer (simp add: nth_Cons')
lemma r\<Gamma>_gap_trace_ge [simp]: "4 \<le> i \<Longrightarrow> r\<Gamma> gap_trace i = {}"
  by transfer simp

lift_definition gap_sigma :: "(Formula.name \<times> event_data list) trace" is
  "smap (\<lambda>i. (if i = 3 then {(STR ''user'', [EInt 0])} else {}, i)) nats"
  by (auto simp: stream.map_comp stream.map_ident cong: stream.map_cong)

lemma \<Gamma>_gap_sigma: "\<Gamma> gap_sigma i = (if i = 3 then {(STR ''user'', [EInt 0])} else {})"
  by transfer simp

lemma \<tau>_gap_sigma: "\<tau> gap_sigma i = i"
  by transfer simp

theorem rembed_gap_sigma: "rembed gap_trace gap_sigma"
  unfolding rembed_def
proof (rule allI)
  fix i :: nat
  have "i = 0 \<or> i = 1 \<or> i = 2 \<or> i = 3 \<or> 4 \<le> i" by presburger
  thus "(case r\<tau> gap_trace i of None \<Rightarrow> True | Some t \<Rightarrow> t = \<tau> gap_sigma i) \<and>
        r\<Gamma> gap_trace i \<subseteq> \<Gamma> gap_sigma i \<and>
        (\<forall>x. (x, i) \<in> rsettled gap_trace \<longrightarrow> x \<in> \<Gamma> gap_sigma i \<longrightarrow> x \<in> r\<Gamma> gap_trace i)"
    by (elim disjE)
       (auto simp: \<tau>_gap_sigma \<Gamma>_gap_sigma rsettled_gap_trace r\<Gamma>_gap_trace_3
             simp del: One_nat_def)
qed

corollary gap_verdict_true:
  assumes key: "the (m 0) = EInt 0" and ag: "env_agree (FV_tra wit_fml) m v"
  shows "ooosat gap_sigma v 3 wit_fml"
proof -
  have "ooomon_rt (tp_settled D_gap) gap_trace m 3 wit_fml"
    using key by (rule gap_antijoin_verdict)
  thus ?thesis using rembed_gap_sigma coherent_rt_gap ag by (rule ooomon_rt_sound)
qed


section \<open>Example: a per-key witness\<close>
text \<open>The witness trace, and the motivating example made concrete.  One time-point with a known
  timestamp holds a single fact, @{text "user(0)"}.  Its settled set contains that fact AND
  @{text "server(0)"}, which is NOT present: the trace declares that no server for user
  @{text 0} will arrive.  It declares nothing about @{text "server(1)"}, and the time-point is
  not complete.

  This is the claim the preceding development cannot make.  A watermark settles a time-point
  wholesale, so to license the same conclusion it would have to declare @{text "server(1)"},
  @{text "server(2)"} and every other instance settled as well.\<close>

lift_definition wit_trace :: "(Formula.name \<times> event_data list) rtrace" is
  "([({(STR ''user'', [EInt 0])}, Some 0)],
    {((STR ''user'', [EInt 0]), 0), ((STR ''server'', [EInt 0]), 0)})"
  by auto

lemma rsettled_wit_trace:
  "rsettled wit_trace = {((STR ''user'', [EInt 0]), 0), ((STR ''server'', [EInt 0]), 0)}"
  by transfer simp

lemma r\<Gamma>_wit_trace: "r\<Gamma> wit_trace i = (if i = 0 then {(STR ''user'', [EInt 0])} else {})"
  by transfer auto

text \<open>Settledness is per-key here, and that is the whole point: one instance of
  @{text server} is decided while another at the same time-point is not.\<close>

lemma wit_trace_settles_one_key:
  "((STR ''server'', [EInt 0]), 0) \<in> rsettled wit_trace \<and>
   ((STR ''server'', [EInt 1]), 0) \<notin> rsettled wit_trace"
  by (simp add: rsettled_wit_trace)

text \<open>The witness family.  An atom is settled at time-point @{term 0} for exactly those
  valuations under which its argument evaluates to the one decided key, and an @{const AntiJoin}
  is settled where both its arguments are, which is what coherence asks of it.  Everywhere else
  the family claims nothing.\<close>

primrec wit_S :: "tra \<Rightarrow> ((nat \<rightharpoonup> event_data) \<times> nat) set" where
  "wit_S (Pred r ts) =
     {(v, i). i = 0 \<and> (r = STR ''user'' \<or> r = STR ''server'') \<and> map (eval_trm v) ts = [EInt 0]}"
| "wit_S (ExtendEq \<alpha> x t) = {}"
| "wit_S (FilterEq \<alpha> n t1 t2) = {}"
| "wit_S (Equality t1 t2) = {}"
| "wit_S (tra.Union \<alpha> \<beta>) = {}"
| "wit_S (Join \<alpha> \<beta>) = {}"
| "wit_S (AntiJoin \<alpha> \<beta>) = wit_S \<alpha> \<inter> wit_S \<beta>"
| "wit_S (Exists \<alpha>) = {}"
| "wit_S (Next I \<beta>) = {}"
| "wit_S (Prev I \<beta>) = {}"
| "wit_S (Since \<alpha> I \<beta>) = {}"
| "wit_S (Until \<alpha> I \<beta>) = {}"
| "wit_S (NegSince \<alpha> I \<beta>) = {}"
| "wit_S (NegUntil \<alpha> I \<beta>) = {}"

lemma coherent_rt_wit: "coherent_rt wit_trace wit_S"
  unfolding coherent_rt_def rsettled_wit_trace by auto

lemma wit_S_fml: "wit_S wit_fml = {(v, i). i = 0 \<and> the (v 0) = EInt 0}"
  by auto

text \<open>The verdict.  At the one decided key the monitor reports the @{const AntiJoin}: the
  positive conjunct holds because @{text "user(0)"} is present, the negative one because
  @{text "server(0)"} is absent, and the guard because @{text "server(0)"} is settled.  This is
  a verdict at a time-point no watermark has reached, licensed by a claim about a single key.\<close>

theorem wit_antijoin_verdict:
  assumes key: "the (m 0) = EInt 0"
  shows "ooomon_rt wit_S wit_trace m 0 wit_fml"
proof (rule antijoin_verdict_pointwise)
  show "(STR ''user'', map (eval_trm m) [Formula.Var 0]) \<in> r\<Gamma> wit_trace 0"
    using key by (simp add: r\<Gamma>_wit_trace)
  show "(STR ''server'', map (eval_trm m) [Formula.Var 0]) \<notin> r\<Gamma> wit_trace 0"
    using key by (simp add: r\<Gamma>_wit_trace)
  show "(m, 0) \<in> wit_S (Pred (STR ''server'') [Formula.Var 0])" using key by simp
qed

text \<open>And the separation, stated at that same formula.  The family holds some valuations at
  time-point @{term 0} and not others, which no set of the form @{term "{(v, i). i < n}"} does:
  such a set holds either every valuation at a time-point or none.  The argument is the
  two-case one, @{term "n = 0"} refuted by a valuation the family does hold and @{term "n > 0"}
  by one it does not.\<close>

theorem wit_S_not_prefix_shaped: "\<not> prefix_shaped wit_S"
proof
  assume "prefix_shaped wit_S"
  then obtain n where n: "wit_S wit_fml = {(v, i). i < n}"
    unfolding prefix_shaped_def by blast
  have eq: "{(v :: nat \<rightharpoonup> event_data, i). i = 0 \<and> the (v 0) = EInt 0} = {(v, i). i < n}"
    using wit_S_fml[symmetric] n by (rule trans)
  have iff: "(i = 0 \<and> the (v 0) = EInt 0) = (i < n)" for v i
    using eq[unfolded set_eq_iff] by auto
  have "(0 :: nat) < n" using iff[of 0 "\<lambda>_. Some (EInt 0)"] by simp
  moreover have "\<not> (0 :: nat) < n" using iff[of 0 "\<lambda>_. Some (EInt 1)"] by simp
  ultimately show False by simp
qed

text \<open>Consequently the witness family is not the progress notion of ANY out-of-order trace.
  This is the statement that rules out the vacuity: were @{const coherent_rt} secretly
  prefix-shaped, no such family could exist, and the verdict above could not be licensed.\<close>

theorem wit_S_neq_prefix_settled: "wit_S \<noteq> prefix_settled \<pi>"
proof
  assume eq: "wit_S = prefix_settled \<pi>"
  have "prefix_shaped wit_S" unfolding eq by (rule prefix_shaped_prefix_settled)
  with wit_S_not_prefix_shaped show False by blast
qed

text \<open>The same separation one level down, at the trace rather than the family.  A refined trace
  built from an out-of-order one settles every fact below the watermark and no fact above it, so
  it can neither withhold a fact at a settled time-point nor settle one at an unsettled
  time-point.  The witness trace settles @{text "server(0)"} without settling
  @{text "server(1)"}, and is therefore outside the image of @{const of_oootrace}: the new type
  is a genuine extension and not a repackaging.\<close>

theorem wit_trace_neq_of_oootrace: "wit_trace \<noteq> of_oootrace \<pi>"
proof
  assume eq: "wit_trace = of_oootrace \<pi>"
  have s: "{((STR ''user'', [EInt 0]), 0), ((STR ''server'', [EInt 0]), 0)} =
           {(x, i). i < wm_pred \<pi>}"
  proof -
    have "rsettled wit_trace = rsettled (of_oootrace \<pi>)" by (simp add: eq)
    thus ?thesis by (simp add: rsettled_wit_trace rsettled_of_oootrace)
  qed
  have iff: "((x, i) \<in> {((STR ''user'', [EInt 0]), (0::nat)),
                        ((STR ''server'', [EInt 0]), 0)}) = (i < wm_pred \<pi>)" for x i
    using s by auto
  show False
  proof (cases "wm_pred \<pi>")
    case 0
    show False using iff[of "(STR ''user'', [EInt 0])" 0] 0 by simp
  next
    case (Suc k)
    show False using iff[of "(STR ''server'', [EInt 1])" 0] Suc by simp
  qed
qed

text \<open>Second, the per-key family of the preceding section is not time-point shaped at all.  It
  holds one valuation at a time-point and rejects another, which by
  @{thm [source] tp_shaped_iff} no per-time-point notion can do.  So the witness of the previous
  section lies strictly outside BOTH coarser granularities, and by
  @{thm [source] prefix_shaped_tp_shaped} the second claim subsumes the first.\<close>

theorem wit_S_not_tp_shaped: "\<not> tp_shaped wit_S"
proof
  assume "tp_shaped wit_S"
  hence ind: "\<forall>\<alpha> v v' i. (v, i) \<in> wit_S \<alpha> \<longrightarrow> (v', i) \<in> wit_S \<alpha>"
    by (simp add: tp_shaped_iff)
  have "((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 0) \<in> wit_S wit_fml"
    by (simp add: wit_S_fml)
  hence "((\<lambda>_. Some (EInt 1)) :: nat \<rightharpoonup> event_data, 0) \<in> wit_S wit_fml"
    using ind by blast
  thus False by (simp add: wit_S_fml)
qed

section \<open>Example: completions of the per-key witness\<close>
text \<open>Both legs of the correctness theorem are stated against an arbitrary completion
  @{term \<sigma>}, and neither says that a completion exists.  Nothing in the preceding development
  ever builds one either: every statement about a trace is universally quantified over the
  complete traces embedding it.  For the monitor that is reasonable, since its input comes from
  a system that is producing some real behaviour.  For the witness above it is not, because a
  refined trace with NO completion would satisfy the soundness statement vacuously and the
  verdict would mean nothing.

  So the witness is completed here, explicitly.  Note which direction of @{const rembed} does
  the work: presence is only @{term "r\<Gamma> \<pi> i \<subseteq> \<Gamma> \<sigma> i"}, so a completion may hold facts the
  trace does not; but @{text "server(0)"} is SETTLED, so no completion may hold it.  The
  completion is forced to omit it, which is precisely the negative information the verdict
  rests on.\<close>

lemma r\<tau>_wit_trace: "r\<tau> wit_trace i = (if i = 0 then Some 0 else None)"
  by transfer auto

lift_definition wit_sigma :: "(Formula.name \<times> event_data list) trace" is
  "smap (\<lambda>i. ({(STR ''user'', [EInt 0])}, i)) nats"
  by (auto simp: stream.map_comp stream.map_ident cong: stream.map_cong)

lemma \<Gamma>_wit_sigma: "\<Gamma> wit_sigma i = {(STR ''user'', [EInt 0])}"
  by transfer simp

lemma \<tau>_wit_sigma_0: "\<tau> wit_sigma 0 = 0"
  by transfer simp

theorem rembed_wit_sigma: "rembed wit_trace wit_sigma"
  unfolding rembed_def
  by (auto simp: r\<tau>_wit_trace r\<Gamma>_wit_trace rsettled_wit_trace \<Gamma>_wit_sigma \<tau>_wit_sigma_0
           split: option.splits if_splits)

text \<open>The payoff.  Soundness applies to the witness, so the verdict licensed by a claim about a
  single key is true in EVERY completion of the trace, and the previous theorem exhibits one, so
  the statement is not vacuous.  This is the whole argument of the section in two lines: per-key
  progress licensed a verdict, at a time-point no watermark had reached, and the verdict is
  correct.\<close>

corollary wit_verdict_true:
  assumes emb: "rembed wit_trace \<sigma>" and key: "the (m 0) = EInt 0"
      and ag: "env_agree (FV_tra wit_fml) m v"
  shows "ooosat \<sigma> v 0 wit_fml"
proof -
  have "ooomon_rt wit_S wit_trace m 0 wit_fml" using key by (rule wit_antijoin_verdict)
  thus ?thesis using emb coherent_rt_wit ag by (rule ooomon_rt_sound)
qed

corollary wit_verdict_true_somewhere:
  assumes key: "the (m 0) = EInt 0" and ag: "env_agree (FV_tra wit_fml) m v"
  shows "ooosat wit_sigma v 0 wit_fml"
  using rembed_wit_sigma key ag by (rule wit_verdict_true)

text \<open>Completeness is conditional on @{term "(m, i) \<in> S \<alpha>"}, and so far nothing shows that the
  condition is needed.  It is.  A second completion of the SAME trace holds a second user, which
  @{const rembed} permits because presence is one-directional: a trace never invents a fact, but
  a completion may carry facts the trace has not heard of.  At that second user the formula is
  satisfied, every other hypothesis of the completeness theorem holds, and the monitor is
  silent.

  This is the sharp form of the claim, and it is the chapter's thesis rather than a caveat.  The
  monitor is silent exactly where progress has not been claimed, and its silence there is
  correct: for all the trace knows, @{text "server(1)"} is still coming.\<close>

lift_definition wit_sigma' :: "(Formula.name \<times> event_data list) trace" is
  "smap (\<lambda>i. ({(STR ''user'', [EInt 0]), (STR ''user'', [EInt 1])}, i)) nats"
  by (auto simp: stream.map_comp stream.map_ident cong: stream.map_cong)

lemma \<Gamma>_wit_sigma': "\<Gamma> wit_sigma' i = {(STR ''user'', [EInt 0]), (STR ''user'', [EInt 1])}"
  by transfer simp

lemma \<tau>_wit_sigma'_0: "\<tau> wit_sigma' 0 = 0"
  by transfer simp

theorem rembed_wit_sigma': "rembed wit_trace wit_sigma'"
  unfolding rembed_def
  by (auto simp: r\<tau>_wit_trace r\<Gamma>_wit_trace rsettled_wit_trace \<Gamma>_wit_sigma' \<tau>_wit_sigma'_0
           split: option.splits if_splits)

lemma fv_wit_fml: "FV_tra wit_fml = {0}"
  by simp

text \<open>Every hypothesis of @{thm [source] ooomon_rt_complete} holds here except the settledness
  of the verdict, and the conclusion fails.  The hypothesis is therefore load-bearing.\<close>

theorem completeness_needs_settledness:
  assumes ag: "env_agree (FV_tra wit_fml) m v" and key: "the (m 0) = EInt 1"
  shows "rembed wit_trace wit_sigma'"
    and "ooosat wit_sigma' v 0 wit_fml"
    and "(m, 0) \<notin> wit_S wit_fml"
    and "\<not> ooomon_rt wit_S wit_trace m 0 wit_fml"
proof -
  show "rembed wit_trace wit_sigma'" by (rule rembed_wit_sigma')
  have v0: "v ! 0 = EInt 1" using ag key unfolding env_agree_def fv_wit_fml by simp
  show "ooosat wit_sigma' v 0 wit_fml"
    unfolding ooosat_def by (simp add: \<Gamma>_wit_sigma' v0)
  show "(m, 0) \<notin> wit_S wit_fml" using key by (simp add: wit_S_fml)
  show "\<not> ooomon_rt wit_S wit_trace m 0 wit_fml"
    using key by (simp add: r\<Gamma>_wit_trace)
qed

text \<open>Read together with @{thm [source] wit_verdict_true}, the two theorems bracket the refined
  semantics exactly.  At the settled key the monitor reports, and what it reports is true in
  every completion.  At the unsettled key the formula is true in some completion and the monitor
  does not report it, and cannot, because another completion of the same trace refutes it.  The
  settled set is not a conservative approximation of what the monitor could say; it is a
  description of what it is entitled to say.\<close>

section \<open>Example: a witness under a quantifier\<close>
text \<open>The per-key witness of the earlier section settles a single fact, and
  thm [source] wit_exists_closure_unsettled shows that this is not enough to settle anything
  under a quantifier.  What is enough is a SLICE: all the facts a quantified variable can range
  over, at one time-point, for one value of the free variable.  That is strictly more than one
  key and strictly less than one relation, and it is what the coherence condition for
  @{const Exists} actually asks for.

  The formula is the motivating example with the second argument existentially closed: a user
  with no server, where the server relation is binary and the port, or session, or whatever the
  second field holds, is quantified away.\<close>

abbreviation slice_present :: tra where
  "slice_present \<equiv> Pred (STR ''user'') [Formula.Var 0]"

abbreviation slice_absent :: tra where
  "slice_absent \<equiv> Exists (Pred (STR ''server'') [Formula.Var (Suc 0), Formula.Var 0])"

abbreviation slice_fml :: tra where
  "slice_fml \<equiv> AntiJoin slice_present slice_absent"

text \<open>The trace holds @{text "user(0)"} and settles two things: that fact, and the whole slice
  @{text "server(0, _)"}.  It settles nothing about @{text "server(1, _)"}, so it has not settled
  the server relation, and nothing about any other predicate, so it has not settled the
  time-point.\<close>

lift_definition slice_trace :: "(Formula.name \<times> event_data list) rtrace" is
  "([({(STR ''user'', [EInt 0])}, Some 0)],
    {((STR ''user'', [EInt 0]), 0)} \<union>
    {q. snd q = 0 \<and> (\<exists>z. fst q = (STR ''server'', [EInt 0, z]))})"
  by auto

lemma rsettled_slice_trace:
  "rsettled slice_trace =
     {((STR ''user'', [EInt 0]), 0)} \<union>
     {q. snd q = 0 \<and> (\<exists>z. fst q = (STR ''server'', [EInt 0, z]))}"
  by transfer simp

lemma r\<Gamma>_slice_trace:
  "r\<Gamma> slice_trace i = (if i = 0 then {(STR ''user'', [EInt 0])} else {})"
  by transfer auto

text \<open>The slice really is a slice.  One value of the free variable is decided across the whole
  range of the quantified one; the next value of the free variable is not decided at all.\<close>

lemma slice_trace_settles_a_slice:
  "((STR ''server'', [EInt 0, EInt 7]), 0) \<in> rsettled slice_trace \<and>
   ((STR ''server'', [EInt 1, EInt 7]), 0) \<notin> rsettled slice_trace"
  by (simp add: rsettled_slice_trace)

text \<open>The family.  Only three cases carry anything: an atom is settled where the trace has
  decided it, an @{const Exists} where the body is settled at every witness, and an
  @{const AntiJoin} where both sides are.  The last two are the coherence conditions read as
  definitions, so those conjuncts hold by construction.\<close>

primrec slice_S :: "tra \<Rightarrow> ((nat \<rightharpoonup> event_data) \<times> nat) set" where
  "slice_S (Pred r ts) =
     {(v, i). i = 0 \<and> ((r = STR ''user'' \<and> map (eval_trm v) ts = [EInt 0]) \<or>
                       (r = STR ''server'' \<and> (\<exists>z. map (eval_trm v) ts = [EInt 0, z])))}"
| "slice_S (ExtendEq \<alpha> x t) = {}"
| "slice_S (FilterEq \<alpha> n t1 t2) = {}"
| "slice_S (Equality t1 t2) = {}"
| "slice_S (tra.Union \<alpha> \<beta>) = {}"
| "slice_S (Join \<alpha> \<beta>) = {}"
| "slice_S (AntiJoin \<alpha> \<beta>) = slice_S \<alpha> \<inter> slice_S \<beta>"
| "slice_S (Exists \<alpha>) = {(v, i). \<forall>z. (case_nat (Some z) v, i) \<in> slice_S \<alpha>}"
| "slice_S (Next I \<beta>) = {}"
| "slice_S (Prev I \<beta>) = {}"
| "slice_S (Since \<alpha> I \<beta>) = {}"
| "slice_S (Until \<alpha> I \<beta>) = {}"
| "slice_S (NegSince \<alpha> I \<beta>) = {}"
| "slice_S (NegUntil \<alpha> I \<beta>) = {}"

lemma coherent_rt_slice: "coherent_rt slice_trace slice_S"
  unfolding coherent_rt_def rsettled_slice_trace by auto

text \<open>The verdict, and this time the settled slice is what buys it.  The positive conjunct holds
  because @{text "user(0)"} is present; the negative one because no @{text "server(0, _)"} is;
  and the guard because the whole slice is settled, which is exactly the quantified claim
  @{const Exists} needs and a single settled key could not supply.\<close>

theorem slice_verdict:
  assumes key: "the (m 0) = EInt 0"
  shows "ooomon_rt slice_S slice_trace m 0 slice_fml"
proof -
  have pos: "ooomon_rt slice_S slice_trace m 0 slice_present"
    using key by (simp add: r\<Gamma>_slice_trace)
  have neg: "\<not> ooomon_rt slice_S slice_trace m 0 slice_absent"
    using key by (simp add: r\<Gamma>_slice_trace)
  have gua: "(m, 0) \<in> slice_S slice_absent" using key by simp
  show ?thesis using pos neg gua by simp
qed

text \<open>And the separation.  The family holds one valuation at time-point @{term 0} and rejects
  another, so by @{thm [source] tp_shaped_iff} it is not induced by any set of complete
  time-points, and by @{thm [source] prefix_shaped_tp_shaped} not by any watermark either.  A
  quantifier therefore does NOT force progress up to the coarser granularities: it forces a
  slice, and a slice is still valuation-sensitive.\<close>

theorem slice_S_not_tp_shaped: "\<not> tp_shaped slice_S"
proof
  assume "tp_shaped slice_S"
  hence ind: "\<forall>\<alpha> v v' i. (v, i) \<in> slice_S \<alpha> \<longrightarrow> (v', i) \<in> slice_S \<alpha>"
    by (simp add: tp_shaped_iff)
  have "((\<lambda>_. Some (EInt 0)) :: nat \<rightharpoonup> event_data, 0) \<in> slice_S slice_fml" by simp
  hence "((\<lambda>_. Some (EInt 1)) :: nat \<rightharpoonup> event_data, 0) \<in> slice_S slice_fml"
    using ind by blast
  thus False by simp
qed

corollary slice_S_not_prefix_shaped: "\<not> prefix_shaped slice_S"
  using slice_S_not_tp_shaped prefix_shaped_tp_shaped by blast

text \<open>Taken with thm [source] wit_exists_closure_unsettled, this fixes the position of the
  quantifier precisely.  Settling one key settles the open formula and nothing under the
  quantifier; settling the slice the quantifier ranges over settles the closed formula; and
  neither requires settling the relation, the time-point, or the prefix.  The valuation axis is
  therefore not a two-valued choice between per-key and uniform, and @{const Exists} moves a
  family along it by exactly one step.\<close>

text \<open>The price, now as an instance.  Per-key settledness buys a settled verdict for the open
  formula and none at all for its existential closure: to settle @{term "\<exists>x. \<alpha> x"} the trace must
  have decided @{term \<alpha>} at every value, and the witness has decided it at one.  The verdict of
  @{thm [source] wit_antijoin_verdict} is still SOUND under the closure, since soundness asks
  nothing of the family; what is lost is the completeness guarantee.\<close>

corollary wit_exists_closure_unsettled:
  assumes coh: "coherent_rt wit_trace S"
  shows "S (Exists wit_fml) = {}"
proof -
  have "(v, i) \<notin> S (Exists wit_fml)" for v i
  proof (rule exists_antijoin_needs_full_range[OF coh, where z = "EInt 1"])
    show "((STR ''server'', map (eval_trm (case_nat (Some (EInt 1)) v)) [Formula.Var 0]), i)
            \<notin> rsettled wit_trace"
      by (simp add: rsettled_wit_trace)
  qed
  thus ?thesis by auto
qed

text \<open>The slice trace, too, has a completion, and it is the same one that completes the per-key
  witness: the trace holding exactly @{text "user(0)"} at every time-point.  It contains no
  @{text server} fact at all, so the settled slice is absent from it throughout, and the slice
  verdict is true there.\<close>

lemma r\<tau>_slice_trace: "r\<tau> slice_trace i = (if i = 0 then Some 0 else None)"
  by transfer auto

theorem rembed_slice_wit_sigma: "rembed slice_trace wit_sigma"
  unfolding rembed_def
  by (auto simp: r\<tau>_slice_trace r\<Gamma>_slice_trace rsettled_slice_trace \<Gamma>_wit_sigma
                 \<tau>_wit_sigma_0
           split: option.splits if_splits)

corollary slice_verdict_true:
  assumes key: "the (m 0) = EInt 0" and ag: "env_agree (FV_tra slice_fml) m v"
  shows "ooosat wit_sigma v 0 slice_fml"
proof -
  have "ooomon_rt slice_S slice_trace m 0 slice_fml" using key by (rule slice_verdict)
  thus ?thesis using rembed_slice_wit_sigma coherent_rt_slice ag by (rule ooomon_rt_sound)
qed


end
