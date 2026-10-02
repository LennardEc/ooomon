theory RefinedCore
  imports "MFOTL_Monitor.Trace" "MFOTL_Monitor.Interval" "List-Index.List_Index"
begin

text \<open>The trace-generic half of the refined-progress development, relocated below Base so
  that the trace layer and the operators can use it.  Everything here is polymorphic in the
  fact type and mentions neither the formula language nor the monitor.  The instance-specific
  half (the semantics, coherence, the witnesses) lives in RefinedTruth.thy (coherent_rt,
  finest_rt, ooomon_rt_sound_complete) and Base.thy (ooomon_rt).\<close>

section \<open>A trace whose completeness is a set\<close>

text \<open>The out-of-order trace of Section 2.1 is already half refined.  A timestamp is recorded
  per time-point, as a @{typ "nat option"}, so ooo\<tau> \<pi> i = Some t is a claim about one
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

text \<open>List machinery for the sortedness invariant.  Relocated here from Base so that the
  trace layer can state the two facts below, which are about a trace alone and mention no
  formula.\<close>

definition "reindex P xs i = find_index (\<lambda>(x, j). i = j) (filter (P o fst) (zip xs [0 ..< length xs]))"


lemma find_index_map[simp]: "find_index P (map f xs) = find_index (P o f) xs"
  by (induct xs) auto


lemma reindex_Cons: "i \<le> length xs \<Longrightarrow> P ((x # xs) ! i) \<Longrightarrow>
  reindex P (x # xs) i = (if i = 0 then 0 else if P x then Suc (reindex P xs (i - 1)) else reindex P xs (i - 1))"
  by (auto simp: reindex_def upt_conv_Cons gr0_conv_Suc zip_map2 filter_map o_def split_beta
    simp del: upt_Suc simp flip: map_Suc_upt intro!: arg_cong2[where f=find_index])


lemma filter_reindex: "i < length xs \<Longrightarrow> P (xs ! i) \<Longrightarrow> filter P xs ! reindex P xs i = xs ! i"
  by (induct xs arbitrary: i) (auto simp: reindex_Cons)


lemma reindex_le_length: "i < length xs \<Longrightarrow> P (xs ! i) \<Longrightarrow> reindex P xs i < length (filter P xs)"
  by (induct xs arbitrary: i) (auto simp: reindex_Cons)


lemma reindex_mono: "j < length xs \<Longrightarrow> P (xs ! i) \<Longrightarrow> P (xs ! j) \<Longrightarrow> i \<le> j \<Longrightarrow> reindex P xs i \<le> reindex P xs j"
  by (induct xs arbitrary: i j) (auto simp: reindex_Cons)


section \<open>Embedding into a complete trace\<close>

text \<open>The refinement is visible in the middle conjunct alone.  A trace never invents a fact,
  which is the unconditional inclusion; and for a settled fact it never misses one, which is
  the converse.  The original oooembed bundles both into a single conditional
  indexed by wm_pred, which is what confined exact agreement to a prefix.  Splitting
  them shows that only the second direction was ever prefix-shaped.\<close>

definition rembed :: "'a rtrace \<Rightarrow> 'a trace \<Rightarrow> bool" where
  "rembed \<pi> \<sigma> \<longleftrightarrow> (\<forall>i.
     (case r\<tau> \<pi> i of None \<Rightarrow> True | Some t \<Rightarrow> t = \<tau> \<sigma> i) \<and>
     r\<Gamma> \<pi> i \<subseteq> \<Gamma> \<sigma> i \<and>
     (\<forall>x. (x, i) \<in> rsettled \<pi> \<longrightarrow> x \<in> \<Gamma> \<sigma> i \<longrightarrow> x \<in> r\<Gamma> \<pi> i))"

text \<open>The three consumers of the embedding, mirroring ooo\<Gamma>_oooembed,
  wm_pred_oooembed_ooo\<Gamma> and ooo\<tau>_oooembed.  Only the middle
  one differs, and it differs in exactly one hypothesis: where the prefix model requires
  i < wm_pred \<pi>, the refined model requires the fact itself to be settled.\<close>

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

text \<open>Heard-of time-points.  A time-point is HEARD OF when some time-point at or above it carries
  data or a timestamp.  The notion is deliberately OBSERVATIONAL: it reads only @{const r\<Gamma>} and
  @{const r\<tau>}, never @{const rlength}, because a token may pad the trace with empty undated
  entries and an rlength-based gate would then count that padding as knowledge.\<close>

definition known :: "'a rtrace \<Rightarrow> nat \<Rightarrow> bool" where
  "known \<pi> i \<longleftrightarrow> (\<exists>j \<ge> i. r\<Gamma> \<pi> j \<noteq> {} \<or> r\<tau> \<pi> j \<noteq> None)"

text \<open>Being heard of is DOWNWARD closed, so the heard-of set is always a prefix.  That is what
  makes a heard-of gate representable by a single number.\<close>

lemma known_antimono: "known \<pi> j \<Longrightarrow> i \<le> j \<Longrightarrow> known \<pi> i"
  unfolding known_def by (meson order_trans)

lemma dated_known: "r\<tau> \<pi> i \<noteq> None \<Longrightarrow> known \<pi> i"
  unfolding known_def by blast

lemma known_rempty [simp]: "\<not> known rempty i"
  unfolding known_def by transfer auto

text \<open>Settledness therefore decides a fact outright: for a settled pair, membership in the
  trace and membership in every completion coincide.\<close>

text \<open>Recorded timestamps are sorted, read off the invariant through @{const reindex}; and
  consequently the admissible box at a time-point is never empty.  Both are intrinsic to the
  trace, needing no embedding, so they are available to every layer above.\<close>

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

lemma rsettled_iff:
  assumes "(x, i) \<in> rsettled \<pi>" and "rembed \<pi> \<sigma>"
  shows "(x \<in> r\<Gamma> \<pi> i) = (x \<in> \<Gamma> \<sigma> i)"
  using assms by (auto intro: r\<Gamma>_rembed rsettled_rembed)

section \<open>Timestamp facts for the refined trace\<close>

text \<open>The workhorses of the temporal cases, transferred.  A refined trace bounds the real
  timestamp from both sides, and where it knows the timestamp exactly the bounds collapse to
  a point, which is what lets the universally quantified timestamp condition of the semantics
  be discharged at the actual assignment.  Note the hypothesis of the two collapse lemmas:
  the prefix model reached these through i < wm_pred \<pi>, but what they need is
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


text \<open>A right-unbounded interval reaches every later time-point.  The window bound becomes
  @{term \<infinity>}, so the timestamp test is vacuous and the reach is the entire future of the query
  point.  No property of the trace is used, which is the point.  No amount of arriving data can
  shrink this window.\<close>

lemma rreach_unbounded:
  assumes I: "right I = \<infinity>"
  shows "rreach \<pi> I i = {j. i \<le> j}"
  unfolding rreach_def using I by simp

section \<open>Collapsing the timestamp condition\<close>

text \<open>The semantics quantifies over every timestamp the trace has not ruled out.  Where the
  trace knows a timestamp exactly, the two bounds meet and the quantifier collapses to the
  real timestamp, so a membership fact about @{term \<sigma>} discharges it.  These are the refined
  counterparts of the timestamp-collapse lemmas of the prefix development (ts_cond_collapse and
  its future dual), and the hypothesis is the one the refinement makes available: not a watermark, but the
  timestamp of the single time-point involved.\<close>

lemma r\<Gamma>_rlength: "x \<in> r\<Gamma> \<pi> i \<Longrightarrow> i < rlength \<pi>"
  by transfer (auto split: if_splits)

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

text \<open>Growth is a preorder.  A trace extends itself, and a chain of extensions is an
  extension, which is what lets a run be summarised by its endpoints.\<close>

lemma rextends_refl: "rextends \<pi> \<pi>"
  unfolding rextends_def by simp

lemma rextends_trans:
  assumes a: "rextends \<pi>'' \<pi>'" and b: "rextends \<pi>' \<pi>"
  shows "rextends \<pi>'' \<pi>"
  unfolding rextends_def
proof (intro conjI allI impI)
  show "rlength \<pi> \<le> rlength \<pi>''" using a b unfolding rextends_def by (meson order_trans)
next
  fix i show "r\<Gamma> \<pi> i \<subseteq> r\<Gamma> \<pi>'' i" using a b unfolding rextends_def by (meson subset_trans)
next
  show "rsettled \<pi> \<subseteq> rsettled \<pi>''" using a b unfolding rextends_def by (meson subset_trans)
next
  fix i t assume "r\<tau> \<pi> i = Some t"
  thus "r\<tau> \<pi>'' i = Some t" using a b unfolding rextends_def by blast
qed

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

text \<open>Time-point monotonicity of the two bounds, as opposed to the trace-growth monotonicity
  below.  The lower bound takes a @{const Max} over a GROWING index set and the upper bound a
  @{const Min} over a SHRINKING one, so both are monotone in the time-point.  These are the
  substrate any window sweep needs, and they read off the definitions of the bounds rather than
  off the type invariant.\<close>

lemma rlower_mono_tp:
  assumes "j \<le> j'"
  shows "rlower \<pi> j \<le> rlower \<pi> j'"
proof -
  have "insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> j}))
        \<subseteq> insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> j'}))"
    using assms by (force simp: Option.these_def)
  moreover have "finite (insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> j'})))"
    by (simp add: Option.these_def)
  ultimately show ?thesis unfolding rlower_def by (intro Max_mono) auto
qed

lemma rupper_mono_tp:
  assumes "j \<le> j'"
  shows "rupper \<pi> j \<le> rupper \<pi> j'"
proof -
  have "insert \<infinity> (enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> j' \<and> x < rlength \<pi>})))
        \<subseteq> insert \<infinity> (enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> j \<and> x < rlength \<pi>})))"
    using assms by (force simp: Option.these_def)
  moreover have "finite (insert \<infinity> (enat ` (Option.these
                     (r\<tau> \<pi> ` {x. x \<ge> j \<and> x < rlength \<pi>}))))"
    by (simp add: Option.these_def)
  ultimately show ?thesis unfolding rupper_def by (intro Min_antimono) auto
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

text \<open>The embedding travels backwards along growth, but not unconditionally.  The growth
  relation permits a step that adds a fact at a pair the smaller trace had settled absent;
  such a step is dishonest, the smaller trace's claim is false of every completion of the
  larger one, and the conflict lemma below shows the two states then share no completion at
  all.  Along honest growth, growth that never adds a fact at an already settled pair, the
  embedding is antitone: every completion of the larger trace is a completion of the
  smaller.  This is what makes settledness derived from completions accumulate, the
  compatible completions only shrink as honest observation grows.\<close>

section \<open>Every refined trace has a completion\<close>

text \<open>The soundness and completeness theorems of the refined development are implications over
  completions, and this section shows there is always at least one, for every refined trace and
  with no hypothesis.  The witness keeps the trace's facts and gives each time-point the greatest
  known timestamp at or below it, which is its own timestamp where one is recorded.  Past the
  recorded length it adds one per step, so the timestamps grow without bound.  Because the witness
  carries exactly the trace's facts, it adds no fact at a settled pair, and the settledness clause
  of the embedding holds trivially.\<close>

text \<open>The lower bound pinches at a dated time-point, since the recorded timestamps are sorted.\<close>

lemma rlower_eq_known:
  assumes "r\<tau> \<pi> i = Some u"
  shows "rlower \<pi> i = u"
proof -
  let ?S = "insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> i}))"
  have fin: "finite ?S" by (simp add: Option.these_def)
  have mem: "u \<in> ?S" using assms by (force simp: in_these_eq)
  have le: "y \<le> u" if "y \<in> ?S" for y
  proof -
    from that consider "y = 0" | x where "x \<le> i" "r\<tau> \<pi> x = Some y"
      by (auto simp: in_these_eq)
    then show ?thesis
    proof cases
      case 1 then show ?thesis by simp
    next
      case 2 then show ?thesis using r\<tau>_Some_mono[OF 2(2) assms 2(1)] by simp
    qed
  qed
  show ?thesis unfolding rlower_def using fin mem le by (intro Max_eqI) auto
qed

definition rwit_stamp :: "'a rtrace \<Rightarrow> nat \<Rightarrow> nat" where
  "rwit_stamp \<pi> i = rlower \<pi> i + (i - rlength \<pi>)"

lemma rwit_stamp_mono: "i \<le> j \<Longrightarrow> rwit_stamp \<pi> i \<le> rwit_stamp \<pi> j"
  unfolding rwit_stamp_def using rlower_mono_tp[of i j \<pi>] by (intro add_mono) auto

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
  by (auto split: option.splits simp: rwit_stamp_def rlower_eq_known
        intro: less_imp_le[OF r\<tau>_rlength])

theorem rembed_exists: "\<exists>\<sigma>. rembed \<pi> \<sigma>"
  using rembed_rwit by blast

section \<open>A two-sided window guard\<close>

text \<open>@{const rreach_past} and @{const rreach} test only the RIGHT endpoint of the interval, so
  they list every candidate whose elapsed time could still be small enough and say nothing about
  candidates whose elapsed time is already too small.  For an interval with a nonzero left
  endpoint that is a strictly larger set than the one a window obligation need range over, and
  the earlier per-time-point development guards its obligations with the sharper test instead.
  The sharper test is transcribed here.  A candidate FAILS when no admissible pair of timestamps
  puts the elapsed time inside the interval, and a time-point fails against itself exactly when
  the interval excludes zero.

  Failure survives bound narrowing, which is the direction monotonicity needs.  The admissible
  boxes only shrink as a trace grows, so a candidate already excluded stays excluded, and the
  window obligation only ever gets smaller.\<close>

definition ifail :: "'a rtrace \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> Interval.\<I> \<Rightarrow> bool" where
  "ifail \<pi> i j I \<longleftrightarrow> (i = j \<and> \<not> mem 0 I) \<or>
    (\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
      rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> \<not> mem (t - t') I)"

definition ufail :: "'a rtrace \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> Interval.\<I> \<Rightarrow> bool" where
  "ufail \<pi> i j I \<longleftrightarrow> (i = j \<and> \<not> mem 0 I) \<or>
    (\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
      rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> \<not> mem (t' - t) I)"

lemma ifail_self: "\<not> mem 0 I \<Longrightarrow> ifail \<pi> i i I"
  unfolding ifail_def by blast

definition nreach_past :: "'a rtrace \<Rightarrow> Interval.\<I> \<Rightarrow> nat \<Rightarrow> nat set" where
  "nreach_past \<pi> I i = {j. j \<le> i \<and> \<not> ifail \<pi> i j I}"

definition nreach :: "'a rtrace \<Rightarrow> Interval.\<I> \<Rightarrow> nat \<Rightarrow> nat set" where
  "nreach \<pi> I i = {j. i \<le> j \<and> \<not> ufail \<pi> i j I}"

text \<open>The sharper test never lists more than the coarse one.  A witness pair that meets the
  interval bounds the elapsed time above by the right endpoint, and that bound is exactly what
  the coarse test performs.\<close>

lemma nreach_past_subset: "nreach_past \<pi> I i \<subseteq> rreach_past \<pi> I i"
proof
  fix j assume "j \<in> nreach_past \<pi> I i"
  hence ji: "j \<le> i" and nf: "\<not> ifail \<pi> i j I" unfolding nreach_past_def by auto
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
  thus "j \<in> rreach_past \<pi> I i" unfolding rreach_past_def using ji by simp
qed

lemma nreach_subset: "nreach \<pi> I i \<subseteq> rreach \<pi> I i"
proof
  fix j assume "j \<in> nreach \<pi> I i"
  hence ij: "i \<le> j" and nf: "\<not> ufail \<pi> i j I" unfolding nreach_def by auto
  from nf obtain t t' where
    a: "rlower \<pi> i \<le> t" and b: "enat t \<le> rupper \<pi> i" and
    c: "rlower \<pi> j \<le> t'" and d: "enat t' \<le> rupper \<pi> j" and e: "mem (t' - t) I"
    unfolding ufail_def by blast
  have key: "enat t' \<le> rupper \<pi> i + right I"
  proof (cases "t \<le> t'")
    case True
    have r: "enat (t' - t) \<le> right I" using e by simp
    have "enat t' = enat t + enat (t' - t)" using True by simp
    also have "\<dots> \<le> rupper \<pi> i + right I" using b r by (rule add_mono)
    finally show ?thesis .
  next
    case False
    hence "enat t' \<le> enat t" by simp
    also have "\<dots> \<le> rupper \<pi> i" using b .
    also have "\<dots> \<le> rupper \<pi> i + right I" by simp
    finally show ?thesis .
  qed
  have "enat (rlower \<pi> j) \<le> enat t'" using c by simp
  also have "\<dots> \<le> rupper \<pi> i + right I" using key .
  finally have "enat (rlower \<pi> j) \<le> rupper \<pi> i + right I" .
  thus "j \<in> rreach \<pi> I i" unfolding rreach_def using ij by simp
qed

text \<open>Every genuine witness is still listed, which is what makes the sharper test safe to
  quantify over.  The completion's own timestamps are admissible for the trace, so they refute
  the failure clause directly.\<close>

text \<open>Beyond the recorded time-points nothing bounds a timestamp from above, so the sharper
  test still lists a cofinal set of candidates when the interval is right-unbounded.  The
  candidate is taken strictly above the query point, because a time-point fails against ITSELF
  whenever the interval excludes zero and that degenerate case is not what is wanted here.\<close>

lemma rupper_beyond:
  assumes "rlength \<pi> \<le> j"
  shows "rupper \<pi> j = \<infinity>"
proof -
  have e: "{x. j \<le> x \<and> x < rlength \<pi>} = {}" using assms by auto
  have "rupper \<pi> j = Min (insert \<infinity> (enat ` (Option.these (r\<tau> \<pi> ` {}))))"
    unfolding rupper_def e ..
  thus ?thesis by simp
qed

lemma nreach_unbounded:
  assumes I: "right I = \<infinity>" and ij: "i < j" and jl: "rlength \<pi> \<le> j"
  shows "j \<in> nreach \<pi> I i"
proof -
  let ?t = "rlower \<pi> i"
  let ?t' = "max (rlower \<pi> j) (rlower \<pi> i + left I)"
  have uj: "rupper \<pi> j = \<infinity>" by (rule rupper_beyond[OF jl])
  have adm_t: "enat ?t \<le> rupper \<pi> i" by (rule rlower_le_rupper)
  have "left I \<le> ?t' - ?t" by simp
  moreover have "enat (?t' - ?t) \<le> right I" using I by simp
  ultimately have m: "mem (?t' - ?t) I" by simp
  have "\<not> (\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
             rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> \<not> mem (t' - t) I)"
    using adm_t m uj by (metis max.cobounded1 order_refl enat_ord_code(3))
  moreover have "\<not> (i = j \<and> \<not> mem 0 I)" using ij by simp
  ultimately have "\<not> ufail \<pi> i j I" unfolding ufail_def by blast
  thus ?thesis unfolding nreach_def using ij by simp
qed

lemma nreach_past_witness:
  assumes emb: "rembed \<pi> \<sigma>" and ji: "j \<le> i" and mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I"
  shows "j \<in> nreach_past \<pi> I i"
proof -
  have "\<not> ifail \<pi> i j I"
  proof (cases "i = j")
    case True
    hence "mem 0 I" using mem by simp
    moreover have "\<not> (\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                       rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> \<not> mem (t - t') I)"
      using rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] mem by blast
    ultimately show ?thesis unfolding ifail_def by blast
  next
    case False
    have "\<not> (\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> \<not> mem (t - t') I)"
      using rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] mem by blast
    thus ?thesis unfolding ifail_def using False by blast
  qed
  thus ?thesis unfolding nreach_past_def using ji by simp
qed

lemma nreach_witness:
  assumes emb: "rembed \<pi> \<sigma>" and ij: "i \<le> j" and mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I"
  shows "j \<in> nreach \<pi> I i"
proof -
  have "\<not> ufail \<pi> i j I"
  proof (cases "i = j")
    case True
    hence "mem 0 I" using mem by simp
    moreover have "\<not> (\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                       rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> \<not> mem (t' - t) I)"
      using rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] mem by blast
    ultimately show ?thesis unfolding ufail_def by blast
  next
    case False
    have "\<not> (\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> \<not> mem (t' - t) I)"
      using rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] mem by blast
    thus ?thesis unfolding ufail_def using False by blast
  qed
  thus ?thesis unfolding nreach_def using ij by simp
qed

text \<open>And the obligation shrinks under growth, as the coarse one does.  The admissible boxes
  narrow, so every pair admissible for the extension was admissible before, and a candidate that
  already failed still fails.\<close>

lemma ifail_rextends:
  assumes e: "rextends \<pi>' \<pi>" and f: "ifail \<pi> i j I"
  shows "ifail \<pi>' i j I"
proof (cases "i = j \<and> \<not> mem 0 I")
  case True thus ?thesis unfolding ifail_def by blast
next
  case False
  with f have all: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
      rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> \<not> mem (t - t') I"
    unfolding ifail_def by blast
  have "\<forall>t t'. rlower \<pi>' i \<le> t \<longrightarrow> enat t \<le> rupper \<pi>' i \<longrightarrow>
      rlower \<pi>' j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi>' j \<longrightarrow> \<not> mem (t - t') I"
  proof (intro allI impI)
    fix t t'
    assume "rlower \<pi>' i \<le> t" and "enat t \<le> rupper \<pi>' i"
       and "rlower \<pi>' j \<le> t'" and "enat t' \<le> rupper \<pi>' j"
    hence "rlower \<pi> i \<le> t" and "enat t \<le> rupper \<pi> i"
      and "rlower \<pi> j \<le> t'" and "enat t' \<le> rupper \<pi> j"
      using rlower_rextends[OF e] rupper_rextends[OF e] by (meson order_trans)+
    thus "\<not> mem (t - t') I" using all by blast
  qed
  thus ?thesis unfolding ifail_def by blast
qed

lemma ufail_rextends:
  assumes e: "rextends \<pi>' \<pi>" and f: "ufail \<pi> i j I"
  shows "ufail \<pi>' i j I"
proof (cases "i = j \<and> \<not> mem 0 I")
  case True thus ?thesis unfolding ufail_def by blast
next
  case False
  with f have all: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
      rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> \<not> mem (t' - t) I"
    unfolding ufail_def by blast
  have "\<forall>t t'. rlower \<pi>' i \<le> t \<longrightarrow> enat t \<le> rupper \<pi>' i \<longrightarrow>
      rlower \<pi>' j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi>' j \<longrightarrow> \<not> mem (t' - t) I"
  proof (intro allI impI)
    fix t t'
    assume "rlower \<pi>' i \<le> t" and "enat t \<le> rupper \<pi>' i"
       and "rlower \<pi>' j \<le> t'" and "enat t' \<le> rupper \<pi>' j"
    hence "rlower \<pi> i \<le> t" and "enat t \<le> rupper \<pi> i"
      and "rlower \<pi> j \<le> t'" and "enat t' \<le> rupper \<pi> j"
      using rlower_rextends[OF e] rupper_rextends[OF e] by (meson order_trans)+
    thus "\<not> mem (t' - t) I" using all by blast
  qed
  thus ?thesis unfolding ufail_def by blast
qed

lemma nreach_past_rextends:
  assumes e: "rextends \<pi>' \<pi>"
  shows "nreach_past \<pi>' I i \<subseteq> nreach_past \<pi> I i"
  unfolding nreach_past_def using ifail_rextends[OF e] by blast

lemma nreach_rextends:
  assumes e: "rextends \<pi>' \<pi>"
  shows "nreach \<pi>' I i \<subseteq> nreach \<pi> I i"
  unfolding nreach_def using ufail_rextends[OF e] by blast

lemma rembed_rextends:
  assumes e: "rextends \<pi>' \<pi>"
    and resp: "\<And>x i. (x, i) \<in> rsettled \<pi> \<Longrightarrow> x \<in> r\<Gamma> \<pi>' i \<Longrightarrow> x \<in> r\<Gamma> \<pi> i"
    and emb: "rembed \<pi>' \<sigma>"
  shows "rembed \<pi> \<sigma>"
proof -
  have stamp: "\<tau> \<sigma> i = t" if "r\<tau> \<pi> i = Some t" for i t
  proof -
    have "r\<tau> \<pi>' i = Some t" using that e unfolding rextends_def by blast
    thus ?thesis using emb by (rule r\<tau>_rembed)
  qed
  have fact: "r\<Gamma> \<pi> i \<subseteq> \<Gamma> \<sigma> i" for i
  proof -
    have "r\<Gamma> \<pi> i \<subseteq> r\<Gamma> \<pi>' i" using e unfolding rextends_def by blast
    also have "\<dots> \<subseteq> \<Gamma> \<sigma> i" using emb unfolding rembed_def by blast
    finally show ?thesis .
  qed
  have settled: "x \<in> r\<Gamma> \<pi> i" if s: "(x, i) \<in> rsettled \<pi>" and g: "x \<in> \<Gamma> \<sigma> i" for x i
  proof -
    have "(x, i) \<in> rsettled \<pi>'" using s e unfolding rextends_def by blast
    hence "x \<in> r\<Gamma> \<pi>' i" using g emb by (rule rsettled_rembed)
    thus ?thesis by (rule resp[OF s])
  qed
  show ?thesis unfolding rembed_def
    using stamp fact settled by (auto split: option.splits)
qed

lemma rembed_conflict:
  assumes s: "(x, i) \<in> rsettled \<pi>"
    and a: "x \<notin> r\<Gamma> \<pi> i"
    and b: "x \<in> r\<Gamma> \<pi>' i"
    and e1: "rembed \<pi> \<sigma>" and e2: "rembed \<pi>' \<sigma>"
  shows False
proof -
  have g: "x \<in> \<Gamma> \<sigma> i" using b e2 by (rule r\<Gamma>_rembed)
  have "x \<in> r\<Gamma> \<pi> i" using s g e1 by (rule rsettled_rembed)
  with a show False by simp
qed

lemma funpow_Suc_zero: "(Suc ^^ n) 0 = n"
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


section \<open>Finite sets of time-points\<close>

text \<open>The operators of the prefix development carry progress as one number.  Under gapped
  progress the operator state holds a finite set of completed time-points, and it must be
  executable.  A sorted duplicate-free list is the simplest faithful carrier; the interval
  compression an implementation would use refines this representation and changes nothing
  proved against the abstraction to a set of naturals.\<close>

typedef tpset = "{xs :: nat list. sorted xs \<and> distinct xs}"
  by (rule exI[of _ "[]"]) auto

setup_lifting type_definition_tpset

lift_definition set_of :: "tpset \<Rightarrow> nat set" is set .

lift_definition tps_empty :: tpset is "[]" by simp

lift_definition tps_insert :: "nat \<Rightarrow> tpset \<Rightarrow> tpset" is
  "\<lambda>i xs. if i \<in> set xs then xs else insort i xs"
  by (auto simp: sorted_insort set_insort_key distinct_insort)

lemma set_of_tps_empty [simp]: "set_of tps_empty = {}"
  by transfer simp

lemma set_of_tps_insert [simp]: "set_of (tps_insert i t) = insert i (set_of t)"
  by transfer (auto simp: set_insort_key)

text \<open>The recovered watermark: the least time-point not in the set, computed by a scan.  On a
  gap-free set this is exactly the old frontier, which is what the suffix cleaners will cut at.\<close>

fun min_unc :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "min_unc [] n = n"
| "min_unc (x # xs) n =
     (if x = n then min_unc xs (Suc n) else if x < n then min_unc xs n else n)"

lemma min_unc_spec:
  "sorted xs \<Longrightarrow> distinct xs \<Longrightarrow>
   n \<le> min_unc xs n \<and> min_unc xs n \<notin> set xs \<and> {n..<min_unc xs n} \<subseteq> set xs"
proof (induction xs n rule: min_unc.induct)
  case (1 n)
  show ?case by simp
next
  case (2 x xs n)
  have sxs: "sorted xs" and dxs: "distinct xs" and xle: "\<And>y. y \<in> set xs \<Longrightarrow> x \<le> y"
    and xnotin: "x \<notin> set xs"
    using "2.prems" by auto
  show ?case
  proof (cases "x = n")
    case True
    have ih: "Suc n \<le> min_unc xs (Suc n) \<and> min_unc xs (Suc n) \<notin> set xs \<and>
              {Suc n..<min_unc xs (Suc n)} \<subseteq> set xs"
      using "2.IH"(1)[OF True sxs dxs] .
    have cover: "{n..<min_unc xs (Suc n)} \<subseteq> set (x # xs)"
    proof
      fix k assume k: "k \<in> {n..<min_unc xs (Suc n)}"
      show "k \<in> set (x # xs)"
      proof (cases "k = n")
        case True thus ?thesis using \<open>x = n\<close> by simp
      next
        case False
        hence "k \<in> {Suc n..<min_unc xs (Suc n)}" using k by auto
        thus ?thesis using ih by auto
      qed
    qed
    have nin: "min_unc xs (Suc n) \<notin> set (x # xs)"
      using ih True by auto
    show ?thesis using True ih cover nin by auto
  next
    case False
    show ?thesis
    proof (cases "x < n")
      case True
      have ih: "n \<le> min_unc xs n \<and> min_unc xs n \<notin> set xs \<and> {n..<min_unc xs n} \<subseteq> set xs"
        using "2.IH"(2)[OF False True sxs dxs] .
      have "min_unc xs n \<noteq> x" using ih True by auto
      thus ?thesis using ih False True by auto
    next
      case False'': False
      hence xgt: "n < x" using \<open>x \<noteq> n\<close> by arith
      have "n \<notin> set (x # xs)"
      proof
        assume "n \<in> set (x # xs)"
        hence "n = x \<or> n \<in> set xs" by simp
        thus False using xgt xle by force
      qed
      thus ?thesis using xgt \<open>x \<noteq> n\<close> by auto
    qed
  qed
qed

lift_definition tps_min_uncovered :: "tpset \<Rightarrow> nat" is "\<lambda>xs. min_unc xs 0" .

lemma tps_min_uncovered_notin: "tps_min_uncovered t \<notin> set_of t"
  by transfer (blast dest: min_unc_spec)

lemma tps_min_uncovered_covers: "{..<tps_min_uncovered t} \<subseteq> set_of t"
proof -
  have "{0..<tps_min_uncovered t} \<subseteq> set_of t"
    by transfer (blast dest: min_unc_spec)
  thus ?thesis by (simp add: atLeast0LessThan)
qed

lemma tps_min_uncovered_eq:
  assumes eq: "set_of t = {..<w}"
  shows "tps_min_uncovered t = w"
proof -
  have lo: "w \<le> tps_min_uncovered t"
    using tps_min_uncovered_notin[of t, unfolded eq] by simp
  have hi: "tps_min_uncovered t \<le> w"
    using tps_min_uncovered_covers[of t, unfolded eq] by (simp add: lessThan_subset_iff)
  show ?thesis using lo hi by simp
qed

section \<open>A per-time-point trace\<close>

text \<open>The refined trace specialised to per-time-point progress: the settled set collapses to a
  set of completed time-points.  The invariant adds one clause to the refined trace's: a
  completed time-point must have a known timestamp, so a completion claim is legal only after
  the timestamp arrived.\<close>

typedef 'a ctrace =
  "{(tps :: ('a set \<times> nat option) list, dset :: nat set).
     sorted (map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) tps)) \<and>
     (\<forall>i \<in> dset. i < length tps \<and> snd (tps ! i) \<noteq> None)}"
  by (rule exI[of _ "([], {})"]) auto

setup_lifting type_definition_ctrace

lift_definition clength :: "'a ctrace \<Rightarrow> nat" is "\<lambda>(tps, _). length tps" .

lift_definition c\<Gamma> :: "'a ctrace \<Rightarrow> nat \<Rightarrow> 'a set" is
  "\<lambda>(tps, _) i. if i < length tps then fst (tps ! i) else {}" .

lift_definition c\<tau> :: "'a ctrace \<Rightarrow> nat \<Rightarrow> nat option" is
  "\<lambda>(tps, _) i. if i < length tps then snd (tps ! i) else None" .

lift_definition cdset :: "'a ctrace \<Rightarrow> nat set" is "\<lambda>(_, dset). dset" .

lift_definition cempty :: "'a ctrace" is "([], {})" by auto

lemma cdset_c\<tau>: "i \<in> cdset \<pi> \<Longrightarrow> c\<tau> \<pi> i \<noteq> None"
  by transfer auto

lemma cdset_clength: "i \<in> cdset \<pi> \<Longrightarrow> i < clength \<pi>"
  by transfer auto

text \<open>Every per-time-point trace is a refined trace, by blowing the completed set up to the
  fibre of all facts at those time-points.  The specs of the migration are stated through this
  embedding, so everything proven about refined traces applies.\<close>

lift_definition rt_of_ctrace :: "'a ctrace \<Rightarrow> 'a rtrace" is
  "\<lambda>(tps, dset). (tps, {(x, i). i \<in> dset})"
  by auto

lemma r\<Gamma>_rt_of_ctrace: "r\<Gamma> (rt_of_ctrace \<pi>) i = c\<Gamma> \<pi> i"
  by transfer auto

lemma r\<tau>_rt_of_ctrace: "r\<tau> (rt_of_ctrace \<pi>) i = c\<tau> \<pi> i"
  by transfer auto

lemma rlength_rt_of_ctrace: "rlength (rt_of_ctrace \<pi>) = clength \<pi>"
  by transfer auto

lemma rsettled_rt_of_ctrace: "rsettled (rt_of_ctrace \<pi>) = {(x, i). i \<in> cdset \<pi>}"
  by transfer auto

lemma tp_complete_rt_of_ctrace: "tp_complete (rt_of_ctrace \<pi>) i \<longleftrightarrow> i \<in> cdset \<pi>"
  unfolding tp_complete_def rsettled_rt_of_ctrace by auto

section \<open>The recovered frontier of an abstract set\<close>

text \<open>The least element not in a set of time-points: on the abstraction this is what
  @{const tps_min_uncovered} computes, and on a gap-free set it is the old watermark.  The
  migrated statements use it to feed scalar components a frontier view of a completed set.\<close>

definition adv_view :: "nat set \<Rightarrow> nat" where
  "adv_view D = (LEAST i. i \<notin> D)"

lemma adv_view_lessThan [simp]: "adv_view {..<w} = w"
  unfolding adv_view_def by (rule Least_equality) auto

lemma adv_view_set_of: "adv_view (set_of t) = tps_min_uncovered t"
  unfolding adv_view_def
proof (rule Least_equality)
  show "tps_min_uncovered t \<notin> set_of t" by (rule tps_min_uncovered_notin)
next
  fix y assume y: "y \<notin> set_of t"
  show "tps_min_uncovered t \<le> y"
  proof (rule ccontr)
    assume "\<not> tps_min_uncovered t \<le> y"
    hence "y \<in> {..<tps_min_uncovered t}" by simp
    hence "y \<in> set_of t" using tps_min_uncovered_covers by blast
    thus False using y by simp
  qed
qed

text \<open>And being heard of survives extension, since extension only adds data and timestamps.\<close>

lemma known_rextends: "rextends \<pi>' \<pi> \<Longrightarrow> known \<pi> i \<Longrightarrow> known \<pi>' i"
  unfolding known_def rextends_def by fastforce

text \<open>Being heard of is bounded by the recorded length, since nothing at or beyond it carries
  data or a timestamp.  So the heard-of set is @{term "{j. j < n}"} for some @{term "n \<le> rlength \<pi>"},
  which is what lets a single number carry it.\<close>

lemma known_rlength: "known \<pi> i \<Longrightarrow> i < rlength \<pi>"
proof -
  assume "known \<pi> i"
  then obtain j where ji: "i \<le> j" and d: "r\<Gamma> \<pi> j \<noteq> {} \<or> r\<tau> \<pi> j \<noteq> None"
    unfolding known_def by blast
  have "j < rlength \<pi>" using d
  proof (elim disjE)
    assume "r\<Gamma> \<pi> j \<noteq> {}"
    then obtain x where "x \<in> r\<Gamma> \<pi> j" by blast
    thus ?thesis by (rule r\<Gamma>_rlength)
  next
    assume "r\<tau> \<pi> j \<noteq> None" thus ?thesis by (rule r\<tau>_rlength)
  qed
  with ji show ?thesis by simp
qed

end
