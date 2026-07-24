theory RefinedCore
  imports "MFOTL_Monitor.Trace" "MFOTL_Monitor.Interval"
begin

text ‹The trace-generic half of the refined-progress development, relocated below Base so
  that the trace layer and the operators can use it.  Everything here is polymorphic in the
  fact type and mentions neither the formula language nor the monitor.  The instance-specific
  half (the semantics, coherence, the witnesses) remains in RefinedProgress.›

section ‹A trace whose completeness is a set›

text ‹The out-of-order trace of Section 2.1 is already half refined.  A timestamp is recorded
  per time-point, as a @{typ "nat option"}, so oooτ π i = Some t is a claim about one
  time-point.  Fact completeness is not: it is the length of the complete component, so the
  only question the prefix can answer is HOW FAR.

  Here facts are given the treatment timestamps already have.  The complete/incomplete split
  disappears, leaving one list of time-points, and completeness becomes an arbitrary set
  @{term st} of (fact, time-point) pairs: those whose presence or absence the trace decides.
  Arbitrary is the point, since it is what makes the claim unblocking.  Claims are issued per
  key, and a per-key claim is a partial valuation: that every @{text "Server(⋅, alice)"} at
  @{term i} has arrived is the set @{text "{(Server(s, alice), i) | s}"}.›

typedef 'a rtrace =
  "{(tps :: ('a set × nat option) list, st :: ('a × nat) set).
     sorted (map (the ∘ snd) (filter (λx. snd x ≠ None) tps)) ∧
     (∀i x. length tps ≤ i ⟶ (x, i) ∉ st)}"
  by (rule exI[of _ "([], {})"]) auto

setup_lifting type_definition_rtrace

lift_definition rlength :: "'a rtrace ⇒ nat" is "λ(tps, _). length tps" .

lift_definition rΓ :: "'a rtrace ⇒ nat ⇒ 'a set" is
  "λ(tps, _) i. if i < length tps then fst (tps ! i) else {}" .

lift_definition rτ :: "'a rtrace ⇒ nat ⇒ nat option" is
  "λ(tps, _) i. if i < length tps then snd (tps ! i) else None" .

lift_definition rsettled :: "'a rtrace ⇒ ('a × nat) set" is "λ(_, st). st" .

lift_definition rempty :: "'a rtrace" is "([], {})" by auto

text ‹Two invariants only.  Known timestamps are sorted, as before; and nothing beyond the
  recorded time-points is settled, so a trace cannot assert that the unheard-of future is
  empty.  Note what is deliberately absent: a trace is not required to mark the facts it
  already holds as settled.  Presence and settledness are different things, and conflating
  them is what confined the original model to a prefix.  Presence is positive information,
  carried below by the unconditional inclusion of the embedding; settledness is negative,
  the claim that no further matching fact will arrive.  Requiring presence to imply
  settledness would buy nothing, and it would exclude the prefix model itself, in which a
  fact arriving above the watermark is present but not settled.›

section ‹Embedding into a complete trace›

text ‹The refinement is visible in the middle conjunct alone.  A trace never invents a fact,
  which is the unconditional inclusion; and for a settled fact it never misses one, which is
  the converse.  The original oooembed bundles both into a single conditional
  indexed by wm_pred, which is what confined exact agreement to a prefix.  Splitting
  them shows that only the second direction was ever prefix-shaped.›

definition rembed :: "'a rtrace ⇒ 'a trace ⇒ bool" where
  "rembed π σ ⟷ (∀i.
     (case rτ π i of None ⇒ True | Some t ⇒ t = τ σ i) ∧
     rΓ π i ⊆ Γ σ i ∧
     (∀x. (x, i) ∈ rsettled π ⟶ x ∈ Γ σ i ⟶ x ∈ rΓ π i))"

text ‹The three consumers of the embedding, mirroring oooΓ_oooembed,
  wm_pred_oooembed_oooΓ and oooτ_oooembed.  Only the middle
  one differs, and it differs in exactly one hypothesis: where the prefix model requires
  i < wm_pred π, the refined model requires the fact itself to be settled.›

lemma rΓ_rembed: "x ∈ rΓ π i ⟹ rembed π σ ⟹ x ∈ Γ σ i"
  unfolding rembed_def by blast

lemma rsettled_rembed:
  "(x, i) ∈ rsettled π ⟹ x ∈ Γ σ i ⟹ rembed π σ ⟹ x ∈ rΓ π i"
  unfolding rembed_def by blast

lemma rτ_rembed: "rτ π i = Some t ⟹ rembed π σ ⟹ τ σ i = t"
  unfolding rembed_def by (auto split: option.splits)

text ‹Timestamp bounds, exactly as for the original trace: the greatest known timestamp at or
  below a time-point, and the least at or above it.  Timestamp knowledge was already
  per-time-point in the original type, so these definitions transfer unchanged.›

definition rlower :: "'a rtrace ⇒ nat ⇒ nat" where
  "rlower π tp = Max (insert 0 (Option.these (rτ π ` {x. x ≤ tp})))"

definition rupper :: "'a rtrace ⇒ nat ⇒ enat" where
  "rupper π tp = Min (insert ∞ (enat ` (Option.these (rτ π ` {x. x ≥ tp ∧ x < rlength π}))))"

text ‹Settledness therefore decides a fact outright: for a settled pair, membership in the
  trace and membership in every completion coincide.›

lemma rsettled_iff:
  assumes "(x, i) ∈ rsettled π" and "rembed π σ"
  shows "(x ∈ rΓ π i) = (x ∈ Γ σ i)"
  using assms by (auto intro: rΓ_rembed rsettled_rembed)

section ‹Timestamp facts for the refined trace›

text ‹The workhorses of the temporal cases, transferred.  A refined trace bounds the real
  timestamp from both sides, and where it knows the timestamp exactly the bounds collapse to
  a point, which is what lets the universally quantified timestamp condition of the semantics
  be discharged at the actual assignment.  Note the hypothesis of the two collapse lemmas:
  the prefix model reached these through i < wm_pred π, but what they need is
  @{term "rτ π i ≠ None"}, and the refined trace states that directly.›

lemma rembed_rlower_le:
  assumes emb: "rembed π σ"
  shows "rlower π i ≤ τ σ i"
proof -
  have fin: "finite (Option.these (rτ π ` {x. x ≤ i}))" by (simp add: Option.these_def)
  have bound: "t ≤ τ σ i" if "t ∈ Option.these (rτ π ` {x. x ≤ i})" for t
  proof -
    from that obtain k where k: "k ≤ i" and kt: "rτ π k = Some t"
      by (auto simp: Option.these_def)
    have tk: "τ σ k = t" using kt emb by (rule rτ_rembed)
    have "τ σ k ≤ τ σ i" using k by simp
    thus ?thesis using tk by simp
  qed
  show ?thesis unfolding rlower_def using fin bound by (subst Max_le_iff) auto
qed

lemma rembed_le_rupper:
  assumes emb: "rembed π σ"
  shows "enat (τ σ i) ≤ rupper π i"
proof -
  have "{x. i ≤ x ∧ x < rlength π} = {i ..< rlength π}" by auto
  hence fin: "finite (enat ` (Option.these (rτ π ` {x. x ≥ i ∧ x < rlength π})))"
    by (simp add: Option.these_def)
  have bound: "enat (τ σ i) ≤ t"
    if "t ∈ enat ` (Option.these (rτ π ` {x. x ≥ i ∧ x < rlength π}))" for t
  proof -
    from that obtain k u where k: "i ≤ k" and ku: "rτ π k = Some u" and tu: "t = enat u"
      by (auto simp: Option.these_def)
    have uk: "τ σ k = u" using ku emb by (rule rτ_rembed)
    have "τ σ i ≤ τ σ k" using k by simp
    thus ?thesis using uk tu by simp
  qed
  show ?thesis unfolding rupper_def using fin bound by (subst Min_ge_iff) auto
qed

lemma rembed_rlower_eq:
  assumes t: "rτ π i = Some u" and emb: "rembed π σ"
  shows "rlower π i = τ σ i"
proof -
  have tu: "τ σ i = u" using t emb by (rule rτ_rembed)
  have fin: "finite (insert 0 (Option.these (rτ π ` {x. x ≤ i})))"
    by (simp add: Option.these_def)
  have mem: "u ∈ insert 0 (Option.these (rτ π ` {x. x ≤ i}))"
    using t by (force simp: Option.these_def)
  have "u ≤ rlower π i" unfolding rlower_def using fin mem by (rule Max_ge)
  moreover have "rlower π i ≤ τ σ i" using emb by (rule rembed_rlower_le)
  ultimately show ?thesis using tu by simp
qed

lemma rembed_rupper_eq:
  assumes t: "rτ π i = Some u" and emb: "rembed π σ" and len: "i < rlength π"
  shows "rupper π i = enat (τ σ i)"
proof -
  have tu: "τ σ i = u" using t emb by (rule rτ_rembed)
  have "{x. i ≤ x ∧ x < rlength π} = {i ..< rlength π}" by auto
  hence fin: "finite (insert ∞ (enat ` (Option.these (rτ π ` {x. x ≥ i ∧ x < rlength π}))))"
    by (simp add: Option.these_def)
  have mem: "enat u ∈ insert ∞ (enat ` (Option.these (rτ π ` {x. x ≥ i ∧ x < rlength π})))"
    using t len by (force simp: Option.these_def)
  have "rupper π i ≤ enat u" unfolding rupper_def using fin mem by (rule Min_le)
  moreover have "enat (τ σ i) ≤ rupper π i" using emb by (rule rembed_le_rupper)
  ultimately show ?thesis using tu by simp
qed

section ‹Reachable witnesses›

text ‹How far from the query point may a witness lie?  The question has the same answer in
  both directions, and the trace can answer it from its own timestamps, without reference to
  any complete trace.

  Ahead of @{term i}, a time-point @{term j} is beyond reach when the least timestamp it could
  carry already exceeds the greatest that @{term i} could carry, extended by the interval.
  Behind @{term i} the roles simply swap.  What remains in each case is the set of time-points
  the trace cannot yet rule out.

  The past direction is easy to overlook, and overlooking it is expensive.  A witness for
  @{text Since} at @{term i} certainly lies at or below @{term i}, so demanding settledness at
  every @{term "j ≤ i"} is SOUND; it is merely far more than the interval permits, and it would
  confine the entire past fragment to a prefix for no reason.  The past is not the rigid
  direction; it only looks that way if the bound is taken from the query point instead of from
  the interval.›

definition rreach :: "'a rtrace ⇒ Interval.ℐ ⇒ nat ⇒ nat set" where
  "rreach π I i = {j. i ≤ j ∧ enat (rlower π j) ≤ rupper π i + right I}"

definition rreach_past :: "'a rtrace ⇒ Interval.ℐ ⇒ nat ⇒ nat set" where
  "rreach_past π I i = {j. j ≤ i ∧ enat (rlower π i) ≤ rupper π j + right I}"


text ‹Every genuine witness is reachable in this sense.  This is the only place the complete
  trace appears: the coherence conditions below quantify over @{const rreach}, which the
  trace computes for itself, and @{term σ} enters only here, to justify that quantifying over
  it is enough.›

lemma rreach_witness:
  assumes emb: "rembed π σ" and ij: "i ≤ j" and mem: "mem (τ σ j - τ σ i) I"
  shows "j ∈ rreach π I i"
proof -
  have tij: "τ σ i ≤ τ σ j" using ij by simp
  have d: "enat (τ σ j - τ σ i) ≤ right I" using mem by simp
  have "enat (rlower π j) ≤ enat (τ σ j)"
    using rembed_rlower_le[OF emb, of j] by simp
  also have "enat (τ σ j) = enat (τ σ i) + enat (τ σ j - τ σ i)" using tij by simp
  also have "… ≤ enat (τ σ i) + right I" using d by (rule add_left_mono)
  also have "… ≤ rupper π i + right I"
    using rembed_le_rupper[OF emb, of i] by (rule add_right_mono)
  finally show ?thesis unfolding rreach_def using ij by simp
qed

lemma rreach_past_witness:
  assumes emb: "rembed π σ" and ji: "j ≤ i" and mem: "mem (τ σ i - τ σ j) I"
  shows "j ∈ rreach_past π I i"
proof -
  have tji: "τ σ j ≤ τ σ i" using ji by simp
  have d: "enat (τ σ i - τ σ j) ≤ right I" using mem by simp
  have "enat (rlower π i) ≤ enat (τ σ i)"
    using rembed_rlower_le[OF emb, of i] by simp
  also have "enat (τ σ i) = enat (τ σ j) + enat (τ σ i - τ σ j)" using tji by simp
  also have "… ≤ enat (τ σ j) + right I" using d by (rule add_left_mono)
  also have "… ≤ rupper π j + right I"
    using rembed_le_rupper[OF emb, of j] by (rule add_right_mono)
  finally show ?thesis unfolding rreach_past_def using ji by simp
qed

section ‹Collapsing the timestamp condition›

text ‹The semantics quantifies over every timestamp the trace has not ruled out.  Where the
  trace knows a timestamp exactly, the two bounds meet and the quantifier collapses to the
  real timestamp, so a membership fact about @{term σ} discharges it.  These are the refined
  counterparts of the timestamp-collapse lemmas of the prefix development (ts_cond_collapse and
  its future dual), and the hypothesis is the one the refinement makes available: not a watermark, but the
  timestamp of the single time-point involved.›

lemma rτ_rlength: "rτ π i ≠ None ⟹ i < rlength π"
  by transfer (auto split: if_splits)

lemma rts_cond_collapse:
  assumes i: "rτ π i ≠ None" and j: "rτ π j ≠ None" and emb: "rembed π σ"
      and mem: "mem (τ σ i - τ σ j) I"
  shows "∀t t'. rlower π i ≤ t ⟶ enat t ≤ rupper π i ⟶
                rlower π j ≤ t' ⟶ enat t' ≤ rupper π j ⟶ mem (t - t') I"
proof -
  obtain u where u: "rτ π i = Some u" using i by auto
  obtain w where w: "rτ π j = Some w" using j by auto
  have li: "rlower π i = τ σ i" using u emb by (rule rembed_rlower_eq)
  have ui: "rupper π i = enat (τ σ i)"
    using u emb rτ_rlength[OF i] by (rule rembed_rupper_eq)
  have lj: "rlower π j = τ σ j" using w emb by (rule rembed_rlower_eq)
  have uj: "rupper π j = enat (τ σ j)"
    using w emb rτ_rlength[OF j] by (rule rembed_rupper_eq)
  show ?thesis
  proof (intro allI impI)
    fix t t'
    assume "rlower π i ≤ t" and "enat t ≤ rupper π i"
       and "rlower π j ≤ t'" and "enat t' ≤ rupper π j"
    hence "τ σ i ≤ t" and "enat t ≤ enat (τ σ i)"
      and "τ σ j ≤ t'" and "enat t' ≤ enat (τ σ j)"
      using li ui lj uj by simp_all
    hence "t = τ σ i" and "t' = τ σ j" by simp_all
    thus "mem (t - t') I" using mem by simp
  qed
qed

lemma rts_cond_collapse_fut:
  assumes i: "rτ π i ≠ None" and j: "rτ π j ≠ None" and emb: "rembed π σ"
      and mem: "mem (τ σ j - τ σ i) I"
  shows "∀t t'. rlower π i ≤ t ⟶ enat t ≤ rupper π i ⟶
                rlower π j ≤ t' ⟶ enat t' ≤ rupper π j ⟶ mem (t' - t) I"
proof -
  obtain u where u: "rτ π i = Some u" using i by auto
  obtain w where w: "rτ π j = Some w" using j by auto
  have li: "rlower π i = τ σ i" using u emb by (rule rembed_rlower_eq)
  have ui: "rupper π i = enat (τ σ i)"
    using u emb rτ_rlength[OF i] by (rule rembed_rupper_eq)
  have lj: "rlower π j = τ σ j" using w emb by (rule rembed_rlower_eq)
  have uj: "rupper π j = enat (τ σ j)"
    using w emb rτ_rlength[OF j] by (rule rembed_rupper_eq)
  show ?thesis
  proof (intro allI impI)
    fix t t'
    assume "rlower π i ≤ t" and "enat t ≤ rupper π i"
       and "rlower π j ≤ t'" and "enat t' ≤ rupper π j"
    hence "τ σ i ≤ t" and "enat t ≤ enat (τ σ i)"
      and "τ σ j ≤ t'" and "enat t' ≤ enat (τ σ j)"
      using li ui lj uj by simp_all
    hence "t = τ σ i" and "t' = τ σ j" by simp_all
    thus "mem (t' - t) I" using mem by simp
  qed
qed

section ‹Growing the trace›

text ‹Nothing above says how a trace comes to be; the input relation is deliberately out of
  scope.  What can be said already is that the coherence conditions are stable under every way a
  trace can grow: more facts, more timestamps, more settled claims, more time-points.  Facts and
  settled pairs never occur negatively in the conditions, and timestamp information only shrinks
  the reachable windows, so growth loses obligations and never gains any.  This is the semantic
  half of the claim that progress accumulates; the input discipline that enforces the growth is
  future work, and this section is what it will discharge per token.›

definition rextends :: "'a rtrace ⇒ 'a rtrace ⇒ bool" where
  "rextends π' π ⟷
     rlength π ≤ rlength π' ∧
     (∀i. rΓ π i ⊆ rΓ π' i) ∧
     rsettled π ⊆ rsettled π' ∧
     (∀i t. rτ π i = Some t ⟶ rτ π' i = Some t)"

lemma rextends_rτ:
  assumes e: "rextends π' π" and t: "rτ π i ≠ None"
  shows "rτ π' i ≠ None"
proof -
  obtain u where "rτ π i = Some u" using t by (cases "rτ π i") auto
  hence "rτ π' i = Some u" using e unfolding rextends_def by blast
  thus ?thesis by simp
qed

lemma rlower_rextends:
  assumes e: "rextends π' π"
  shows "rlower π i ≤ rlower π' i"
proof -
  have mono: "⋀u. u ∈ Option.these (rτ π ` {x. x ≤ i}) ⟹
                   u ∈ Option.these (rτ π' ` {x. x ≤ i})"
  proof -
    fix u assume "u ∈ Option.these (rτ π ` {x. x ≤ i})"
    then obtain k where k: "k ≤ i" and kt: "rτ π k = Some u"
      by (auto simp: Option.these_def)
    have "rτ π' k = Some u" using e kt unfolding rextends_def by blast
    thus "u ∈ Option.these (rτ π' ` {x. x ≤ i})"
      using k by (force simp: Option.these_def)
  qed
  have sub: "insert 0 (Option.these (rτ π ` {x. x ≤ i}))
             ⊆ insert 0 (Option.these (rτ π' ` {x. x ≤ i}))"
    using mono by auto
  have fin: "finite (insert 0 (Option.these (rτ π' ` {x. x ≤ i})))"
    by (simp add: Option.these_def)
  show ?thesis unfolding rlower_def using sub fin by (intro Max_mono) auto
qed

lemma rupper_rextends:
  assumes e: "rextends π' π"
  shows "rupper π' i ≤ rupper π i"
proof -
  have mono: "⋀u. u ∈ Option.these (rτ π ` {x. i ≤ x ∧ x < rlength π}) ⟹
                   u ∈ Option.these (rτ π' ` {x. i ≤ x ∧ x < rlength π'})"
  proof -
    fix u assume "u ∈ Option.these (rτ π ` {x. i ≤ x ∧ x < rlength π})"
    then obtain k where k1: "i ≤ k" and k2: "k < rlength π" and kt: "rτ π k = Some u"
      by (auto simp: Option.these_def)
    have le: "rlength π ≤ rlength π'" using e unfolding rextends_def by blast
    have k2': "k < rlength π'" using k2 le by (rule order.strict_trans2)
    have "rτ π' k = Some u" using e kt unfolding rextends_def by blast
    thus "u ∈ Option.these (rτ π' ` {x. i ≤ x ∧ x < rlength π'})"
      using k1 k2' by (force simp: Option.these_def)
  qed
  have sub: "insert ∞ (enat ` Option.these (rτ π ` {x. i ≤ x ∧ x < rlength π}))
             ⊆ insert ∞ (enat ` Option.these (rτ π' ` {x. i ≤ x ∧ x < rlength π'}))"
    using mono by auto
  have eqi: "{x. i ≤ x ∧ x < rlength π'} = {i ..< rlength π'}" by auto
  have fin: "finite (insert ∞ (enat ` Option.these (rτ π' ` {x. i ≤ x ∧ x < rlength π'})))"
    unfolding eqi by (simp add: Option.these_def)
  show ?thesis unfolding rupper_def using sub fin by (intro Min_antimono) auto
qed

lemma rreach_rextends:
  assumes e: "rextends π' π"
  shows "rreach π' I i ⊆ rreach π I i"
proof
  fix j assume "j ∈ rreach π' I i"
  hence ij: "i ≤ j" and bnd: "enat (rlower π' j) ≤ rupper π' i + right I"
    unfolding rreach_def by auto
  have lo: "enat (rlower π j) ≤ enat (rlower π' j)"
    using rlower_rextends[OF e] by simp
  have up: "rupper π' i + right I ≤ rupper π i + right I"
    using rupper_rextends[OF e] by (rule add_right_mono)
  have "enat (rlower π j) ≤ rupper π' i + right I" using lo bnd by (rule order_trans)
  hence "enat (rlower π j) ≤ rupper π i + right I" using up by (rule order_trans)
  thus "j ∈ rreach π I i" unfolding rreach_def using ij by simp
qed

lemma rreach_past_rextends:
  assumes e: "rextends π' π"
  shows "rreach_past π' I i ⊆ rreach_past π I i"
proof
  fix j assume "j ∈ rreach_past π' I i"
  hence ji: "j ≤ i" and bnd: "enat (rlower π' i) ≤ rupper π' j + right I"
    unfolding rreach_past_def by auto
  have lo: "enat (rlower π i) ≤ enat (rlower π' i)"
    using rlower_rextends[OF e] by simp
  have up: "rupper π' j + right I ≤ rupper π j + right I"
    using rupper_rextends[OF e] by (rule add_right_mono)
  have "enat (rlower π i) ≤ rupper π' j + right I" using lo bnd by (rule order_trans)
  hence "enat (rlower π i) ≤ rupper π j + right I" using up by (rule order_trans)
  thus "j ∈ rreach_past π I i" unfolding rreach_past_def using ji by simp
qed

lemma funpow_Suc_zero: "(Suc ^^ n) 0 = n"
  by (induct n) auto

text ‹The perturbation the argument needs: a completion with one more fact at one time-point.
  The trace type constrains only the timestamps, so adding a fact is always possible, and the
  timestamps are untouched.›

lemma smap_snd_add_fact:
  "smap snd (smap (λj. (if j = i then insert x (fst (s !! j)) else fst (s !! j), snd (s !! j))) nats)
   = smap snd s"
  by (subst stream_eq_iff) simp

lift_definition add_fact :: "'a ⇒ nat ⇒ 'a trace ⇒ 'a trace" is
  "λx i s. smap (λj. (if j = i then insert x (fst (s !! j)) else fst (s !! j), snd (s !! j))) nats"
  by (simp add: smap_snd_add_fact)

lemma Γ_add_fact: "Γ (add_fact x i σ) j = (if j = i then insert x (Γ σ j) else Γ σ j)"
  by transfer simp

lemma τ_add_fact: "τ (add_fact x i σ) j = τ σ j"
  by transfer simp

text ‹Adding an UNSETTLED fact preserves the embedding.  This is where the one-directionality of
  presence is doing its proper work: the trace is not obliged to hold the new fact, and it is not
  contradicted by it either, because it never claimed the fact was absent.›

lemma rembed_add_fact:
  assumes emb: "rembed π σ" and ns: "(x, i) ∉ rsettled π"
  shows "rembed π (add_fact x i σ)"
  unfolding rembed_def
proof (rule allI)
  fix j
  have e: "(case rτ π j of None ⇒ True | Some tv ⇒ tv = τ σ j) ∧
           rΓ π j ⊆ Γ σ j ∧
           (∀y. (y, j) ∈ rsettled π ⟶ y ∈ Γ σ j ⟶ y ∈ rΓ π j)"
    using emb unfolding rembed_def by blast
  have c1: "case rτ π j of None ⇒ True | Some tv ⇒ tv = τ (add_fact x i σ) j"
    using e by (metis e τ_add_fact)
  have c2: "rΓ π j ⊆ Γ (add_fact x i σ) j"
    using e by (auto simp: Γ_add_fact)
  have c3: "∀y. (y, j) ∈ rsettled π ⟶ y ∈ Γ (add_fact x i σ) j ⟶ y ∈ rΓ π j"
  proof (intro allI impI)
    fix y assume st: "(y, j) ∈ rsettled π" and gy: "y ∈ Γ (add_fact x i σ) j"
    have yg: "y ∈ Γ σ j"
    proof (cases "j = i")
      case True
      have "y ∈ insert x (Γ σ j)" using gy True by (simp add: Γ_add_fact)
      moreover have "y ≠ x" using st ns True by auto
      ultimately show ?thesis by simp
    next
      case False
      thus ?thesis using gy by (simp add: Γ_add_fact)
    qed
    show "y ∈ rΓ π j" using st yg emb by (rule rsettled_rembed)
  qed
  show "(case rτ π j of None ⇒ True | Some tv ⇒ tv = τ (add_fact x i σ) j) ∧
        rΓ π j ⊆ Γ (add_fact x i σ) j ∧
        (∀y. (y, j) ∈ rsettled π ⟶ y ∈ Γ (add_fact x i σ) j ⟶ y ∈ rΓ π j)"
    using c1 c2 c3 by blast
qed

definition tp_complete :: "'a rtrace ⇒ nat ⇒ bool" where
  "tp_complete π i ⟷ (∀x. (x, i) ∈ rsettled π)"

text ‹Completeness of a time-point says exactly that the record there is not merely a subset of
  the truth but all of it.  One inclusion is the unconditional half of @{const rembed} and holds of
  every trace; the other is what the settled set buys.›

lemma tp_complete_exact:
  assumes tc: "tp_complete π i" and emb: "rembed π σ"
  shows "rΓ π i = Γ σ i"
proof
  show "rΓ π i ⊆ Γ σ i" using emb unfolding rembed_def by blast
next
  show "Γ σ i ⊆ rΓ π i"
  proof
    fix x assume g: "x ∈ Γ σ i"
    have s: "(x, i) ∈ rsettled π" using tc unfolding tp_complete_def by blast
    show "x ∈ rΓ π i" using s g emb by (rule rsettled_rembed)
  qed
qed


section ‹Finite sets of time-points›

text ‹The operators of the prefix development carry progress as one number.  Under gapped
  progress the operator state holds a finite set of completed time-points, and it must be
  executable.  A sorted duplicate-free list is the simplest faithful carrier; the interval
  compression an implementation would use refines this representation and changes nothing
  proved against the abstraction to a set of naturals.›

typedef tpset = "{xs :: nat list. sorted xs ∧ distinct xs}"
  by (rule exI[of _ "[]"]) auto

setup_lifting type_definition_tpset

lift_definition set_of :: "tpset ⇒ nat set" is set .

lift_definition tps_empty :: tpset is "[]" by simp

lift_definition tps_insert :: "nat ⇒ tpset ⇒ tpset" is
  "λi xs. if i ∈ set xs then xs else insort i xs"
  by (auto simp: sorted_insort set_insort_key distinct_insort)

lemma set_of_tps_empty [simp]: "set_of tps_empty = {}"
  by transfer simp

lemma set_of_tps_insert [simp]: "set_of (tps_insert i t) = insert i (set_of t)"
  by transfer (auto simp: set_insort_key)

text ‹The recovered watermark: the least time-point not in the set, computed by a scan.  On a
  gap-free set this is exactly the old frontier, which is what the suffix cleaners will cut at.›

fun min_unc :: "nat list ⇒ nat ⇒ nat" where
  "min_unc [] n = n"
| "min_unc (x # xs) n =
     (if x = n then min_unc xs (Suc n) else if x < n then min_unc xs n else n)"

lemma min_unc_spec:
  "sorted xs ⟹ distinct xs ⟹
   n ≤ min_unc xs n ∧ min_unc xs n ∉ set xs ∧ {n..<min_unc xs n} ⊆ set xs"
proof (induction xs n rule: min_unc.induct)
  case (1 n)
  show ?case by simp
next
  case (2 x xs n)
  have sxs: "sorted xs" and dxs: "distinct xs" and xle: "⋀y. y ∈ set xs ⟹ x ≤ y"
    and xnotin: "x ∉ set xs"
    using "2.prems" by auto
  show ?case
  proof (cases "x = n")
    case True
    have ih: "Suc n ≤ min_unc xs (Suc n) ∧ min_unc xs (Suc n) ∉ set xs ∧
              {Suc n..<min_unc xs (Suc n)} ⊆ set xs"
      using "2.IH"(1)[OF True sxs dxs] .
    have cover: "{n..<min_unc xs (Suc n)} ⊆ set (x # xs)"
    proof
      fix k assume k: "k ∈ {n..<min_unc xs (Suc n)}"
      show "k ∈ set (x # xs)"
      proof (cases "k = n")
        case True thus ?thesis using ‹x = n› by simp
      next
        case False
        hence "k ∈ {Suc n..<min_unc xs (Suc n)}" using k by auto
        thus ?thesis using ih by auto
      qed
    qed
    have nin: "min_unc xs (Suc n) ∉ set (x # xs)"
      using ih True by auto
    show ?thesis using True ih cover nin by auto
  next
    case False
    show ?thesis
    proof (cases "x < n")
      case True
      have ih: "n ≤ min_unc xs n ∧ min_unc xs n ∉ set xs ∧ {n..<min_unc xs n} ⊆ set xs"
        using "2.IH"(2)[OF False True sxs dxs] .
      have "min_unc xs n ≠ x" using ih True by auto
      thus ?thesis using ih False True by auto
    next
      case False'': False
      hence xgt: "n < x" using ‹x ≠ n› by arith
      have "n ∉ set (x # xs)"
      proof
        assume "n ∈ set (x # xs)"
        hence "n = x ∨ n ∈ set xs" by simp
        thus False using xgt xle by force
      qed
      thus ?thesis using xgt ‹x ≠ n› by auto
    qed
  qed
qed

lift_definition tps_min_uncovered :: "tpset ⇒ nat" is "λxs. min_unc xs 0" .

lemma tps_min_uncovered_notin: "tps_min_uncovered t ∉ set_of t"
  by transfer (blast dest: min_unc_spec)

lemma tps_min_uncovered_covers: "{..<tps_min_uncovered t} ⊆ set_of t"
proof -
  have "{0..<tps_min_uncovered t} ⊆ set_of t"
    by transfer (blast dest: min_unc_spec)
  thus ?thesis by (simp add: atLeast0LessThan)
qed

lemma tps_min_uncovered_eq:
  assumes eq: "set_of t = {..<w}"
  shows "tps_min_uncovered t = w"
proof -
  have lo: "w ≤ tps_min_uncovered t"
    using tps_min_uncovered_notin[of t, unfolded eq] by simp
  have hi: "tps_min_uncovered t ≤ w"
    using tps_min_uncovered_covers[of t, unfolded eq] by (simp add: lessThan_subset_iff)
  show ?thesis using lo hi by simp
qed

section ‹A per-time-point trace›

text ‹The refined trace specialised to per-time-point progress: the settled set collapses to a
  set of completed time-points.  The invariant adds one clause to the refined trace's: a
  completed time-point must have a known timestamp, so a completion claim is legal only after
  the timestamp arrived.›

typedef 'a ctrace =
  "{(tps :: ('a set × nat option) list, dset :: nat set).
     sorted (map (the ∘ snd) (filter (λx. snd x ≠ None) tps)) ∧
     (∀i ∈ dset. i < length tps ∧ snd (tps ! i) ≠ None)}"
  by (rule exI[of _ "([], {})"]) auto

setup_lifting type_definition_ctrace

lift_definition clength :: "'a ctrace ⇒ nat" is "λ(tps, _). length tps" .

lift_definition cΓ :: "'a ctrace ⇒ nat ⇒ 'a set" is
  "λ(tps, _) i. if i < length tps then fst (tps ! i) else {}" .

lift_definition cτ :: "'a ctrace ⇒ nat ⇒ nat option" is
  "λ(tps, _) i. if i < length tps then snd (tps ! i) else None" .

lift_definition cdset :: "'a ctrace ⇒ nat set" is "λ(_, dset). dset" .

lift_definition cempty :: "'a ctrace" is "([], {})" by auto

lemma cdset_cτ: "i ∈ cdset π ⟹ cτ π i ≠ None"
  by transfer auto

lemma cdset_clength: "i ∈ cdset π ⟹ i < clength π"
  by transfer auto

text ‹Every per-time-point trace is a refined trace, by blowing the completed set up to the
  fibre of all facts at those time-points.  The specs of the migration are stated through this
  embedding, so everything proven about refined traces applies.›

lift_definition rt_of_ctrace :: "'a ctrace ⇒ 'a rtrace" is
  "λ(tps, dset). (tps, {(x, i). i ∈ dset})"
  by auto

lemma rΓ_rt_of_ctrace: "rΓ (rt_of_ctrace π) i = cΓ π i"
  by transfer auto

lemma rτ_rt_of_ctrace: "rτ (rt_of_ctrace π) i = cτ π i"
  by transfer auto

lemma rlength_rt_of_ctrace: "rlength (rt_of_ctrace π) = clength π"
  by transfer auto

lemma rsettled_rt_of_ctrace: "rsettled (rt_of_ctrace π) = {(x, i). i ∈ cdset π}"
  by transfer auto

lemma tp_complete_rt_of_ctrace: "tp_complete (rt_of_ctrace π) i ⟷ i ∈ cdset π"
  unfolding tp_complete_def rsettled_rt_of_ctrace by auto

section ‹The recovered frontier of an abstract set›

text ‹The least element not in a set of time-points: on the abstraction this is what
  @{const tps_min_uncovered} computes, and on a gap-free set it is the old watermark.  The
  migrated statements use it to feed scalar components a frontier view of a completed set.›

definition adv_view :: "nat set ⇒ nat" where
  "adv_view D = (LEAST i. i ∉ D)"

lemma adv_view_lessThan [simp]: "adv_view {..<w} = w"
  unfolding adv_view_def by (rule Least_equality) auto

lemma adv_view_set_of: "adv_view (set_of t) = tps_min_uncovered t"
  unfolding adv_view_def
proof (rule Least_equality)
  show "tps_min_uncovered t ∉ set_of t" by (rule tps_min_uncovered_notin)
next
  fix y assume y: "y ∉ set_of t"
  show "tps_min_uncovered t ≤ y"
  proof (rule ccontr)
    assume "¬ tps_min_uncovered t ≤ y"
    hence "y ∈ {..<tps_min_uncovered t}" by simp
    hence "y ∈ set_of t" using tps_min_uncovered_covers by blast
    thus False using y by simp
  qed
qed
end
