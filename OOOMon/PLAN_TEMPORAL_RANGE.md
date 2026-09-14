# Plan: Since, Until, NegSince, NegUntil on the range track

> **2026-07-31: every stage of this plan is DONE** (all four operators wired end to end, then the
> whole prefix track deleted and the r-prefix dropped). Names below are pre-rename. The successor
> campaign, giving Since/Until an honest window-quantified `compl_set`, is planned in
> `PLAN_WINDOW_COMPLETION.md`, grounded in the machine-checked feasibility gate at
> `../ScratchWin/ScratchWindow.thy`.

2026-07-27. Follows `HANDOFF_PREVNEXT.md` (Prev/Next are DONE end to end; build green, 0 sorries).
Grounded by a 7-agent survey of the prefix ancestors and an adversarial recomputation of the
key soundness/monotonicity obligations; the design decision in D3 was verified against
`rmon_mono_rev` and `rmon_sound_complete` before being adopted.

---

## Design decisions

### D1. GC is mandatory, and it is the `clean_up_temporal` stack, re-triggered on RCmp

**Correction to the standing note**: `clean_up_buffer`/`clean_up_buffer2` are the Join/AntiJoin/
Union GC, *not* Since's. Since's GC to transplant is the combinator stack
`clean_up_sats` (Temporal.thy:468) / `clean_up_pseq` (:487) / `clean_up_inner_mapping` (:498) /
`clean_up_temporal` (:512) with liveness `alive_tp` (Since.thy:7647).

Good news, verified: this stack is **frontier-parametric** — it takes a bare frontier tp and reads
time only through `approximate_ts` on the obs_seq; no watermark, no `Adv` anywhere. And
`Temporal.thy` is **already compiled in the range session** (ObsCoverRange imports it), so the GC
code itself needs *no port at all*. What must be re-driven:

- **Trigger**: today the single trigger site is `since_op`'s `input.Adv` branch
  (Since.thy:9248-9251), frontier `min (f' 1) (f' 2) - 1`. On the range track it fires on **RCmp**
  with frontier `min (hull_of (dn' 1)) (hull_of (dn' 2)) - 1` over the per-channel completed sets —
  the exact pattern UnionRange.thy:27 already implements for its buffer.
- **Pinning**: `wf_since_gc` (Since.thy:12221) pins `fr := min (wm π α) (wm π β) - 1`; that
  becomes the `hull_of` prefix floor. `hull_of` + its 5 lemmas live at BaseRange.thy:52 and
  OpsCommonRange.thy:182.
- **Payoff**: `since_op_steps`' literal-completeness hypothesis
  (`∀p < min wm. find (inside_tp p) obs = Some (Literal p t)`) is delivered *by construction* below
  a `hull_of` floor, so those side conditions should discharge more directly than on the prefix.

**Two-enforcement-points rule** (echoes the AntiJoin regression): `rvalid_inputs` does **not**
demand timestamps on an RCmp range, unlike trace-level `rvalid`. Every "a Literal exists below the
floor" fact inside a temporal operator must therefore be routed through TWO invariant conjuncts:
`set_of (dn k) = rcompl_set π child` AND `robs_reflects π obs`. Neither alone suffices.

### D2. Since/Until: conservative port, completion staged

Per the standing constraint the spec and completion switch on **together**, but `{}` completion
with a real `rmon` clause is sound (completeness half vacuous); the broken direction is the
reverse. So each operator lands in two spec steps:

1. **Verdict step**: real `rmon` clause, `rcompl_set` stays `{}`. Operator's RCmp branch is
   **GC-plus-silence** — with the `{}` stub, `rstep_ok` forces `announced = {}`, so do NOT copy
   the announcing RCmp branch of `union_rop`/`antijoin_rop`.
2. **Completion step** (separate, later): prefix-shaped
   `rcompl_set π (Since α I β) = {i. ∀k ≤ i. k ∈ rcompl_set π α ∩ rcompl_set π β}`
   (downward-closed, so still a set in form, a prefix in content — Since/Until quantify over an
   unbounded past/future window, nothing pointwise to exploit). Then the RCmp branch announces
   floor deltas via `rjoint_claim`.

### D3. NegSince/NegUntil: the settled-set exploit — pointwise α, prefix-free verdicts

**This is the payoff the range track was built for**, and it was verified by adversarial
recomputation before adoption. The prefix track's negative conjunct is

```
k < wm π α  ∧  ¬ ooomon π v k α
```

On the range track it becomes **pointwise membership**:

```
rmon π v i (NegSince α I β) =
  (∃j≤i. bounds-test(i,j,I) ∧ rmon π v j β ∧
         (∀k ∈ {j<..i}. k ∈ rcompl_set π α ∧ ¬ rmon π v k α))
```

A verdict fires as soon as its **specific window** `{j<..i}` is α-settled — possibly unboundedly
earlier than the α prefix floor reaching `i`. This is the AntiJoin membership-guard pattern
applied per window point, and all three obligations were traced through:

- **Soundness**: per window point k it is exactly the AntiJoin move — `¬ rmon + k ∈ rcompl_set α`
  gives `¬ ooosat` at k via the completeness half of the α IH. The prefix proof (Correct.thy:2943)
  already has this shape with `k < wm` as the gate; only the gate changes. No hidden dependence on
  witness timestamps: the interval test is the bounds form, discharged by the sandwich lemmas with
  nothing known (same as Prev).
- **Monotonicity (forward)**: the antitone conjunct `¬ rmon α k` is saved exactly as in the
  AntiJoin case of `rmon_mono_rev` (CorrectRange.thy:291-303) — the verdict carries its own
  licence, the converse IH applies under that gate, `rcompl_set_mono` preserves the licence, the
  bounds narrow. Generalises to a window because the induction is `arbitrary: v i`.
- **Completion**: `rcompl_set (NegSince …) = {}` in the first iteration, converse half vacuous.

**Operationally**: the Neg operator **must emit RoVal verdicts from its α-channel RCmp branch** —
an α-claim settles window points, and that is precisely the event that makes NegSince verdicts
newly derivable. `rverdicts` genuinely grows on a claim; this is new relative to every existing
operator (where claims only announce/GC) and relative to D2's GC-plus-silence.

🔴 **The completion upgrade for Neg is a REDESIGN, not an increment.** The natural
candidate-quantified completion clause **falsifies `rcompl_set_subset_rdset`**
(SpecRange.thy:60): a point where every guard fails can enter the completed set with no timestamp
of its own. That lemma is load-bearing in the Prev/Next converse cases of BOTH
`rmon_mono_rev` and `rmon_sound_complete` (four sites), so landing it naively breaks Prev/Next
over any NegSince child. If completion is ever needed (outer AntiJoin over NegSince), the clause
must conjoin explicit `rdset`/timestamp membership. Ship `{}` and defer.

### D4. Atomic-commit rule for spec clauses

The temporal stubs are currently discharged by terminal methods that **break on the first real
clause**: `qed auto` (CorrectRange.thy:416) and `(simp_all add: ooosat_def)` (SoundRange.thy:404).
So each operator's `rmon` clause, its `rcompl_set` clause, and explicit named cases in **both**
`rmon_mono_rev` and `rmon_sound_complete` must land in ONE edit. Same discipline as the
`rwf_state` constructor + `rstep_correct` case pairing.

### D5. Do not import the Neg prefix theories — re-declare

`NegativeTemporal.thy` imports `Until` and `Since`; `imports NegativeTemporal` silently re-adds
~27k lines of frozen Adv-era proof to the session. The mode-generic neg helpers that matter
(`insert_neg_alpha`, mode-parametric `insert_neg_beta`/`neg_compute_results`/`clean_up_temporal`)
are in `Temporal.thy`, already in-session. Re-declare the rest.

### D6. Progress/ refined twins are templates, not imports

`SinceRefined.thy` / `UntilRefined.thy` / `NegTemporalRefined.thy` prove all four operators end to
end — but on Progress's **own** `rtrace` typedef (per-pair settled set, RefinedCore.thy:24), which
is a *different type* with the same name as the range track's (per-time-point dset). Everything
ports by re-proof following their structure, nothing by import. Progress has **no GC** anywhere;
GC is this track's own contribution and comes from D1.

---

## Stages

---

## ✅ FORK RESOLVED 2026-07-27 — Route A taken, `Since.thy` is IN the session

Read the section below for the reasoning, but the outcome is: **`Since.thy` now builds inside
OOOMonitor (EXIT=0, ~2:40), and `rwf_since` is stated as the PREFIX invariant at a hull floor, so
the preservation layer is reused rather than re-proved.**

**How the blocker was removed, WITHOUT the core-definition change.** `extend_pinput_ooomon`
(prefix SPEC-layer monotonicity) was holding the whole file hostage, because Isabelle aborts a
theory at its first failing command. It has **no consumer inside `Since.thy`** — its only user in
the tree is `Correct.thy:104`, which is not in this session. So it was RELOCATED verbatim into
`OOOMon/SinceSpecExtras.thy` (`imports Since`, deliberately NOT in ROOT), and `Since.thy` compiles.

`SinceSpecExtras.thy` carries the twelve repaired proof steps and a header documenting the one
command that remains and why it is **false as stated at `Equality`** (see that file for the
counterexample). The real defect is `compl_set \<pi> (Equality _ _)` using `oootrace_csset` where it
should use only the dated points; the range track already has the corrected form
(`rcompl_set \<pi> (Equality _ _) = rdset \<pi>`, SpecRange.thy:23). Fixing the prefix track means
changing `compl_set` in Base.thy, a core definition rippling into AntiJoin/Correct — left to the
owner, and NOT needed for the range track.

**What is now reusable** (validated: the `since_preservation_layer` bundle in `SinceRange.thy`
resolves, which only happens if each lemma exists and is stated over a FREE frontier):
`wf_sincei'_insert_alpha`, `_insert_beta`, `_insert_time`,
`clean_up_temporal_preserves_wf_sincei'`, `wf_sincei'_obs_ref_sync`, `_syncD`.

`rwf_since` instantiates `wf_sincei'` with channel map `\<lambda>k. hull_of (dn k)` and frontier
`min (hull_of (dn 1)) (hull_of (dn 2)) - 1`, plus the two channel couplings and the
`robs_reflects`/`wf_obs_seq` pair.

---

## Historical: the fork as first measured

Steps 1 (spec) and 2 (operator) are DONE and green. Step 3 onward hits a wall that the plan above
under-estimated, and the two ways past it have very different costs.

**The wall.** `rstep_ok`'s verdict conjunct is an EQUALITY,
`rverdicts π' φ - rverdicts π φ = {(v,i). RoVal i v ∈ set out}` — soundness AND completeness of the
emission. That IS the operator correctness theorem; there is no weaker sound form. Proving it needs
`wf_sincei'` and its preservation layer (~228 lemmas, Since.thy:4500-11600) plus the ~1000-line
`since_op_steps` induction. **None of that is reachable today: `Since.thy` is NOT in the OOOMon
session** (ROOT lists only the Range theories). So the whole Since correctness layer is currently
unreachable, not merely unported.

**Route A — put `Since.thy` in the session, then define `rwf_since` LITERALLY as
`wf_sincei' (min (hull_of (dn 1)) (hull_of (dn 2)) - 1) …` plus the range conjuncts.** Because
`wf_sincei'` is parametric in the frontier `fr`, every preservation lemma then applies verbatim and
the port collapses to the wire-facing parts. MEASURED:
- Build cost: **+20s only** (2:36 vs 2:15 baseline). Not a problem.
- Blocker: `Since.thy` has **pre-existing broken proofs** — Isabelle aborts a theory at the FIRST
  failure, so they surface one build at a time (~2:50 each). Two found so far, BOTH inside the one
  frozen spec lemma `extend_pinput_ooomon` (Since.thy:7992, which covers every constructor):
  - **8084, Since case — FIXED, verified** (the build then advanced past it). The broken
    `smt (verit, del_insts)` is replaced by the explicit argument: below the watermark the bounds
    are frozen (`extend_pinput_ooolower_eq`/`_oooupper_eq` at `i` and `j`, from
    `i < min wm ≤ wm_pred`), so the π-witnesses stay admissible at π' and contradict `Hmem`.
    The working replacement is recorded at the end of this section. It was REVERTED so the frozen
    file stays byte-identical to how this session found it; re-apply it when taking Route A.
  - **8224, Until case — NOT fixed.** `with 2(2) show False by contradiction` fails with
    "Failed to refine any pending goal", i.e. STRUCTURAL (the pending goal is not `False`), not a
    tactic weakness. Needs someone who owns that lemma.
  - Tail unknown; the plausible bound is one per temporal constructor (~4 total), all in that one
    lemma, since it is the only place this pattern occurs.
- ⚠️ Route A also assumes `rwf_since` can be stated as `wf_sincei'` at a different frontier. That
  looks right (the survey verified `wf_sincei'` never mentions `Adv` or a watermark, only `fr`) but
  is NOT yet validated end to end. Validate it on ONE preservation lemma before committing.

**Route B — restate the invariant and re-prove the preservation layer inside the range track.**
No dependency on frozen code, but it is the 228-lemma body plus the master induction. Strictly
larger than A by a wide margin.

**Recommendation: Route A**, conditional on someone repairing `extend_pinput_ooomon`. That lemma is
prefix SPEC-layer `wm` monotonicity and is not needed by the range track at all — it merely has to
compile. If its tail proves long, the cheaper variant is to split the operator-state half of
`Since.thy` into its own theory that excludes the spec lemmas, and put only that in the session.

### The verified 8084 repair, for re-application under Route A

Replace the `show ?thesis / proof (rule ccontr) / … smt (verit, del_insts) … / qed` block at
Since.thy:8080-8085 (the Since case) with:

```isabelle
          show ?thesis
          proof (rule ccontr)
            assume nle: "\<not> min (wm \<pi> \<alpha>) (wm \<pi> \<beta>) \<le> i"
            have iw: "i < wm_pred \<pi>"
              using nle wmp by (meson linorder_not_le order_less_le_trans)
            have jw: "j < wm_pred \<pi>" by (rule le_less_trans[OF ji iw])
            have li: "ooolower \<pi>' i = ooolower \<pi> i"
              using assms iw extend_pinput_ooolower_eq by blast
            have ui: "oooupper \<pi>' i = oooupper \<pi> i"
              using assms iw extend_pinput_oooupper_eq by blast
            have lj: "ooolower \<pi>' j = ooolower \<pi> j"
              using assms jw extend_pinput_ooolower_eq by blast
            have uj: "oooupper \<pi>' j = oooupper \<pi> j"
              using assms jw extend_pinput_oooupper_eq by blast
            have "mem (\<tau> - \<tau>') I"
              using Hmem \<tau>\<tau>'(1,2,3,4) unfolding li ui lj uj by blast
            thus False using \<tau>\<tau>'(5) by simp
          qed
```

(The same `smt` call also appears at Since.thy:8411; it may need the same treatment.)

---

### Stage 3 — Since (`SinceRange.thy`)

1. **Spec commit** (D4): `rmon` Since in the bounds/window form (reuse `rtp_qualifies_window` — it
   is stated for arbitrary j i), `rcompl_set = {}`, explicit cases in both master lemmas.
2. **Operator**: port `since_op` (Since.thy:9235). Carrier change `f :: 2 ⇒ tp` becomes
   `dn :: 2 ⇒ tpset` — pervasive but mechanical signature change through the state and every lemma.
   RCmp branch = GC-plus-silence at the `hull_of` floor (D1, D2). Drop the `input.Cmp` no-op branch
   (the range wire has no separate Cmp).
   ⚠️ Subtlety to preserve: `wf_sincei'` carries TWO obs parameters (`obs`/`obs_ref`) with a
   re-sync step after TS inserts (`wf_sincei'_obs_ref_sync`, Since.thy:9367). Keep that shape.
3. **Invariant**: `rwf_since` = fr-parametric `wf_sincei'` core (restates with the frontier
   renamed) + floor pinning at `hull_of` + the `robs_reflects`/`wf_obs_seq` conjuncts + the
   two-enforcement-points conjuncts (D1).
4. **Batch lemmas + step_ok + preservation per event kind + constructors/cases atomic edit +
   `rbuild` + widen `rfragment`**: the Prev/Next recipe (HANDOFF §3), including the degeneracy
   family for relayed `RoCmp lo lo` (children CAN relay degenerate claims — carry the
   `∀`-form degeneracy hypotheses, never "no RCmp in batch").

### Stage 4 — Until (`UntilRange.thy`)

Thin `Temporal.Future` instantiation of the same machinery — with Since ported, the step logic is
nearly free (prefix files: 13,346 vs 12,274 lines, but shared core). Until-specific:

- The **derived output floor** replacing `wm_until_op` (Inf over an `approximate_ts`/right-I
  condition; the invariant is indexed by the STRICT bound `wm_until_op - 1`). Restate over the
  completed-set floor; emission guarded by old-floor < new-floor.
- Future GC pair `clean_up_pseq_fut_pos`/`clean_up_temporal_fut_pos` with the
  maximal-contiguous-α-run retention predicate baked into the invariant.
- One simplification: Future GC liveness is pure tp comparison, no timestamp arithmetic.
- ✅ **The `new_output` Past-region defect is FIXED upstream** — `new_output_fut`
  (Temporal.thy:299) exists and is used everywhere (60+ sites, α-path lemmas proven, file
  sorry-free). Port from `new_output_fut`; do not resurrect plain `new_output` for Future.

### 🔑 THE CITATION BRIDGE (proved 2026-07-30) — and the ONE lemma still needed to use it

Proved and green in `NegTemporalRange.thy`:
```isabelle
lemma RNEGSINCE_eq_NEGSINCE_rsynth:
  "RNEGSINCE I obs attrs (set_of t) A B = NEGSINCE I obs attrs (Suc (tps_top t)) (rsynth t A) B"
```
plus `RNEGUNTIL_eq_NEGUNTIL_rsynth` and `RNEGSINCE_delta_eq_NEGSINCE_delta` (the difference form an
output-delta lemma consumes). **A gapped completed set IS the watermark-gated operator over a widened
alpha channel.** That is the triage rule in one equation: FIXED absence set ⇒ instantiate at
`wm_alpha := Suc (tps_top t)`, `ooov_alpha := rsynth t ooov_alpha`, and CITE; MOVING absence set ⇒
the bridge is useless (`rsynth` is non-monotone in `t` in both directions) so use `rabsent` +
`rabsent_mono_D`. It also explains why the `absent_below` 533x/630x count was a false alarm: nearly
every occurrence sits at an alpha set that is a FREE VARIABLE, hence instantiable.

⚠️ **THE GAP, discovered while trying to use it.** The bridge is at the SET level. The output-delta
lemmas are about the OPERATOR HELPERS, and `rinsert_neg_beta` (:1636) is NOT the prefix
`insert_neg_beta Temporal.Past` at different arguments -- it calls `rget_anti_sequence pseq t tp`
internally where the prefix calls `get_anti_sequence` with a scalar `alphaf`. So one FUNCTION-LEVEL
reduction is still needed before the set-level citation can be applied:
```isabelle
rinsert_neg_beta a_key b_key tp I obs t mapping
  = insert_neg_beta Temporal.Past a_key b_key tp I obs (Suc (tps_top t)) (WIDEN t mapping)
```
where `WIDEN t mapping` appends `tps_holes t` to each `pseq` (the mapping-level twin of `rsynth`,
and `rabsent_list` already supplies the enumeration). `rget_anti_sequence` is DEFINED as
`get_anti_sequence Temporal.Past (gaps @ tps_holes t) s (tps_top t)`, so the two sides should agree
by unfolding once `WIDEN` is defined. **Write `WIDEN` and this reduction FIRST** -- it is small, and
it unlocks both fixed-set output deltas (`insert_neg_beta_out_gc` :4850, `neg_compute_results_out_gc`
:3016, ~257 lines) as citations rather than transcriptions.

### 🔑 NegUntil / Future mode: the blocker is SHARPER and SMALLER than recorded — analysis 2026-07-30

Earlier notes said Future "does not transcribe" and needs "the run-agreement argument in the
downward direction". Too pessimistic. Reading the actual pieces:

- The range Future helpers **already exist** and use the same definitional trick as the Past ones:
  `ranti_pseq_fn_sat_fut` (NegTemporalRange:1540), `ranti_pseq_fn_seq_fut` (:1552),
  `rget_anti_sequence_fut` (:1384) — each defined as the PREFIX helper at the holes-carrying break
  list `ranti_gaps pseq t = pseq @ tps_holes t` with ceiling `Suc (tps_top t) - 1`.
- The Future idempotence lemma `neg_reanti_idem_live_opseq_fut` (NegativeUntil.thy:5853) takes its
  absence set as `absent_below wm_alpha ooov_alpha` in ALL of `wf`/`amax`/`pmax` — a FIXED absence
  set. By the triage rule that makes it a CITATION at `wm_alpha := Suc (tps_top t)`,
  `ooov_alpha := rsynth t ooov_alpha`, exactly as the Past `anti_pseq` family (~19 lemmas) was made
  citable for free.

**So the one genuinely open question is the `rinv` premise**, the Future GC's
maximal-contiguous-run characterisation
`set pseq = {k. (proj v,k) : ooov_alpha & (m <= k | ~(EX j. (proj v,j) : ooov_alpha & k < j & j < m))}`:
under the instantiation it must hold at the WIDENED set, whose maximal run includes the holes.
That is ONE lemma about `pseq`, not a re-proof of the Future layer.

Also needed: `rwf_negi_gc_Future_unfold`, the range analogue of `wf_negi_gc_Future_unfold`
(NegativeTemporal.thy:344) — a pure `if`-reduction at `mode := Future`. `rwf_negi_gc` has the
identical `if`-structure, so it should be a direct analogue; flagged untested, not hard.

⚠️ Do NOT conclude the Future functions are safe at a gapped set merely because they are cited: the
same unsoundness applies (`get_anti_sequence` with a break list lacking the holes crosses unsettled
points — see the `{0,2}` witness beside `rget_anti_sequence`). The citation is sound only BECAUSE the
range helpers are defined at `ranti_gaps`, which carries the holes.

### 📍 Stage 5 / Plan B STATE 2026-07-30 — RESUME HERE. Green, ~4530 lines, 0 sorries.

`NegTemporalRange.thy` 1266 -> 4419 lines over ~19 build cycles. No `sorry`/`oops`/`apply`/`smt`
tactic; no frozen file modified; `RangeCorrect.thy` deliberately has NO `rwf_NegSince` yet (a
constructor without its `rstep_correct` case would make the induction non-exhaustive).

**DONE:** invariant (`rwf_negi`, `rwf_negi_gc`) + specialisation bridges; the `_extend` chain (all
ten lemmas, incl. the 172-line core `rupdate_sat_seq_extend_wf` and the 257-line assembly
`rwf_Sats_update_sats_time_live_extend`); alpha-claim preservation
(`rwf_negi_gc_rneg_compute_results_adv`); beta-arrival preservation
(`rwf_negi_gc_rinsert_neg_beta`); the maximality layer (`rneg_comp_res_extend_seqmax` +
`_seqmax_claim` / `_seqmax_same`); BOTH operators `neg_since_rop` / `neg_until_rop` with 8 step
equations and GC on `RCmp`; and 2 of the 3 `rstep_ok` conjuncts for both (announced delta `{}`,
legality reduced to arity).

**REMAINING for `NegSince` (Past only), ~1100 lines, in order:**

| piece | prefix source | size |
|---|---|---|
| `insert_neg_beta_out_gc` (beta output delta) | NegativeSince.thy:4850 | ~82 |
| `neg_compute_results_out_gc` (TS output delta) | :3016 | ~175 |
| `neg_compute_results_out_adv_gc` (alpha-claim output delta) | :3191 | ~197 |
| `negsats_maximal_*_gc` / `_adv_gc` mapping lift | :3512, :3617 | reduced (Sats level done) |
| `neg_since_op_step_Val_max_gc` | :5184 | ~50 |
| `neg_since_op_step_Adv_max_gc` / `_unified_gc` | :5327, :5373 | ~120 |
| `neg_since_op_steps_gc` (batch induction) | :5471 | ~477 |
| `neg_since_rop_step_ok` | -- | small: `rverdicts_NegSince_SINCE_rabsent` + `RNEGSINCE_eq_SINCE` |

Then the ATOMIC wiring: `rwf_NegSince` + `steps_rii_negsince` + the `rstep_correct` case in ONE
edit, then `rbuild`/`rfragment`/`rwf_state_rbuild`. `NegUntil` is NOT stubbed and must stay out until
Future is done.

🔑 **The structural result that explains the whole design.** Across the four event kinds, **only the
ALPHA CLAIM moves the absence set**: an alpha verdict lands at an undecided point
(`rabsent_stable_fresh`), a beta verdict touches the other channel, a timestamp moves only `obs`.
That is why exactly one branch of four needed the `_extend` chain, and it is the branch the
set-valued redesign exists for. Everything else is bookkeeping -- which is why the ~280-line beta
preservation went green with no debugging at all.

🔑 **Two independent signs the set formulation is the more natural one, not merely an alternative:**
1. **The range premises are WEAKER.** `\<not> covered (dn 2) i` replaces `wm_\<beta> \<le> i`; it asks
   only that the arriving point be undecided, not that it sit above a watermark.
2. **The range form is LEGAL where the ancestor is not.** Two prefix proofs finish with `smt`
   (`update_time_parked_ready_extend`'s maximality step, `update_time_sats_parked_wf_extend`'s
   closer), which this project bans -- so literal transcription was BLOCKED, not merely ugly. Both
   collapsed to one-line `rule` citations, because the range lemmas ARE the statements the `smt`
   calls were reconstructing. Keep tallying these.

⚠️ **Traps recorded the hard way:**
- `rabsent_iff` is `[simp]`, so `auto`/`simp` decompose `rabsent D A` and the inclusion form
  `rabsent_mono_D[OF sub]` becomes useless to them -- hand over `sub` ITSELF.
- Never put both `ns_def` and `ns_def[symmetric]` in one simpset (inherited from the prefix, where
  it happens to terminate; here it diverges).
- 🔴 **Hang detection, CORRECTED:** a single `poly` at high CPU is NOT the tell while the log still
  says `Running` -- it may be the tail of a parallel build. The reliable check is whether the SAME
  theory is still open after the others have finished.
- Don't unfold two big definitions and call a search tactic (hung Stage 1 for 20+ min). When two
  sides differ only propositionally, make the difference `True` and close with
  `simp only: simp_thms`.

### ✅ Stage 5, Plan B STAGE 1 DONE 2026-07-27: the invariant is re-parameterised on a `tpset`

Green, 0 sorries, build 3:30 at factor 5.18. In `NegTemporalRange.thy`:

- **`rwf_negi`** (:1136) and **`rwf_negi_gc`** (:1203) — the prefix invariants
  (`NegativeTemporal.thy:289,313`) with `rabsent (set_of (dn (1::2))) ooov_\<alpha>` in place of
  `absent_below wm_\<alpha> ooov_\<alpha>`.
- **`rwf_negi_prefix_eq`** (:1163) and **`rwf_negi_gc_prefix_eq`** (:1233) — the specialisation
  bridges: at a completed set that IS a prefix, each collapses to the prefix invariant VERBATIM.
  These are the evidence that the definitions are the same property re-parameterised rather than
  new predicates that merely typecheck.
- Accessors `rwf_negiD_obs/_attrs`, `rwf_negi_gcD_obs/_attrs`.

🔑 **The feared trap was not there, and this is the main cost finding.** `wf_negi`/`wf_negi_gc`
mention `absent_below` in exactly ONE slot each -- the alpha argument of
`wf_Sats`/`wf_Sats_fut`(`_live`) -- while `pseq` is separately tied to
`{i. (\<alpha>_key,i) \<in> ooov_\<alpha> ...}`, the REAL alpha verdicts. So ABSENCE and VERDICTS
already live in different slots and only the first moves: the swap is single-slot. The
shrinking-holes worry applied to a design that puts absent POINTS in `pseq`; this one does not, and
must not. Two conjuncts were DROPPED rather than translated (`f k = wm_k`): `wm_\<beta>` is used
nowhere in the body except to be pinned, and beta progress re-enters only through the GC frontier
`m`, which stays an explicit parameter precisely so the prefix collection lemmas remain citable.

🔑 **How to use the bridges (this is the triage rule for the remaining work).** They license citing
a prefix lemma AT A PREFIX SET. They do NOT license citing one at a gapped set -- that is
`NEGSINCE_hull_ne_RNEGSINCE` again. So: a prefix lemma whose proof merely CARRIES the absence
argument can be cited and often generalises; one whose proof CONSUMES the `k < wm` SHAPE must be
re-proved over the set. `absent_below` occurs 533x/630x in `NegativeSince`/`NegativeUntil` and is
unfolded 41x/74x, so expect a real mix. The bridges make the distinction cheap to apply.

⚠️ **Hang, diagnosed, worth keeping.** `unfolding rwf_negi_def wf_negi_def abs using f1 f2 by blast`
pegged ONE `poly` at 100% for 20+ min. Normal builds here run at factor ~5, so a single core at
100% is the tell that a proof is diverging (a log stuck at `Running ...` proves nothing on its own).
The bodies carry nested `case` expressions over options and search explodes. Cure: keep it
PROPOSITIONAL -- `have T1: "(f 1 = wm) = True"`, then
`unfolding ... T1 T2 by (simp only: simp_thms)`, which strips `True \<and> _` and closes by
reflexivity without ever descending into the bodies.

**REMAINING (stages 2-5), in this order:** thread `rget_anti_sequence` through
`anti_pseq_fn_sat`/`_seq`/`neg_comp_res`/`neg_compute_results` (+ `_fut` forks) with an
ANCHOR-DEPENDENT ceiling; the two operators `neg_since_rop`/`neg_until_rop` (🔴 the alpha-`RCmp`
branch MUST emit verdicts -- `neg_since_op`'s `Adv` branch already does exactly this at
`NegativeSince.thy:22-28`, calling `neg_compute_results` when `k = 1`, with the widened completed set
replacing `i - 1`); batch + `*_rop_step_ok`; then the ATOMIC constructor+case+rbuild wiring.

### 🔑 Stage 5 STATUS 2026-07-27 (historical): spec DONE; operator is a REAL PORT, and we now know why

**Done and green:** the `rmon` clauses for both negated operators carry the POINTWISE settled-set
gate `k \<in> rcompl_set \<pi> \<alpha>` in place of the prefix watermark `k < wm \<pi> \<alpha>`, with
explicit cases in BOTH master lemmas. (Both inductions are now fully explicit across all 14
constructors, so the terminal `qed auto` / `qed (simp_all ...)` were removed.) The AntiJoin move
does lift to a window, exactly as designed. `NegTemporalRange.thy` additionally has the set-gated
absent set `rabsent`, the set-gated abstract sets `RNEGSINCE`/`RNEGUNTIL`, both spec bridges
(`rverdicts_NegSince_RNEGSINCE`, `rverdicts_NegUntil_RNEGUNTIL`), the structural reduction
`RNEGSINCE_eq_SINCE` (the negated operator IS the positive one over `rabsent D A`), and a
set-gated anti-sequence `rget_anti_sequence` with its four characterisation lemmas.

🔴 **THE HULL-FLOOR REUSE ROUTE IS CLOSED HERE, AND IT IS PROVED, NOT ASSERTED.** Two lemmas in
`NegTemporalRange.thy`:
- `NEGSINCE_hull_subset_RNEGSINCE` — the frontier-gated set is CONTAINED in the set-gated one (so
  the prefix operator is still SOUND);
- `NEGSINCE_hull_ne_RNEGSINCE` — and NOT equal. One hole suffices: alpha has decided time-point 1
  but not 0, so `hull_of` is 0; a beta verdict at 0 makes the window `{1}` settled and alpha-false,
  the specification fires at 1, and a frontier-gated operator asks `1 < 0` and stays silent.

**This is the design payoff and the obstacle in one fact.** For `Since`/`Until` the set bought
nothing over a prefix (they quantify over unbounded windows), so stating the range invariant as the
prefix invariant at `\<lambda>k. hull_of (dn k)` lost nothing and the whole preservation layer was
reused. For the NEGATED operators the set buys genuine earliness — and precisely because it does,
no scalar-frontier operator can compute the specification. `rstep_ok` demands the verdict delta
EXACTLY, so containment is not enough.

**Cost of the real port, measured:** `absent_below` occurs 533x in `NegativeSince.thy` and 630x in
`NegativeUntil.thy`, and `absent_below_def` is UNFOLDED 41x and 74x — the `k < wm` shape is
CONSUMED by the proofs, not merely carried, so this is not a one-line swap. Also
`get_anti_sequence`'s ceiling must become anchor-dependent (the first uncovered point above the
anchor), which the single global `\<alpha>f` threaded through
`anti_pseq_fn_sat`/`_seq`/`neg_comp_res`/`neg_compute_results` cannot express.

**Concrete next step** (from the machine-checked analysis): re-parameterise `wf_negi` /
`wf_negi_gc` on a `tpset` — put `rabsent (set_of (dn 1)) ooov_\<alpha>` in the
`wf_Sats`/`wf_Sats_live` slot and keep `pseq` as the real alpha verdicts — then thread
`rget_anti_sequence` through the four helper functions. `RNEGSINCE_eq_SINCE` says everything above
that (the `SINCE`/`UNTIL` layer) is then reusable untouched.
⚠️ `rget_anti_sequence` alone does NOT suffice: it folds the holes into the break list to recover a
scalar ceiling, but the hole list SHRINKS as the channel settles, whereas `wf_negi_gc` ties `pseq`
to `ooov_\<alpha>` by an equality that assumes the verdict set only grows. The ~480-line batch layer
(`neg_since_op_steps_gc`) rests on that. So the invariant must be re-stated FIRST.
⚠️ Prover-caught error worth keeping: `rabsent D A = rabsent D A'` does NOT follow from freshness
alone; without `A \<subseteq> A'` a tuple could leave the verdict set at a settled point. Freshness
gives only `\<subseteq>`.

⚠️ `ROOT` now also carries `NegativeTemporal`, `NegativeSince`, `NegativeUntil` (needed for
`NEGSINCE`/`NEGUNTIL`/`absent_below`/`get_anti_sequence`). Full builds are now ~11 min. Dropping
those three plus `NegTemporalRange` restores the leaner session if the operator work is deferred.

### Stage 5 — NegSince/NegUntil (`NegTemporalRange.thy`)

One mode-parametric **invariant**, two operator machines (that is the prefix structure too:
`wf_negi`/`wf_negi_gc` shared; `neg_since_op`/`neg_until_op` separate; helpers one-and-a-half
machines — Future forks `insert_neg_beta_fut` etc.).

The port is organised around the **wm-consumption site list** (from the survey; each site is one
obligation to restate with the membership gate):

- **A. Spec**: ooomon-style clauses (Base.thy:538-543) → D3 pointwise form; `NEGSINCE`/`NEGUNTIL`
  set definitions' `k < αf` conjunct → `k ∈ rcompl_set π α`; the two `oooverdicts_*_qualifies` and
  `_NEGSINCE`/`_NEGUNTIL` chains instantiated at `αf := wm π α` → instantiated at the settled set.
- **B. Invariant**: `absent_below` (NegativeTemporal.thy:7) → `absent_on` over a SET;
  `wf_negi`/`wf_negi_gc` pinning `f 1 = wm_α` → `set_of (dn 1) = rcompl_set π α`; the
  seq-maximality clauses stated against `absent_below (wm π α) …` → against the set form.
- **C. Operator**: `neg_since_op`'s frontier arguments (`f 1 - 1` etc.) → per-channel `hull_of`
  floors; `get_anti_sequence` capped at `wm_α - 1` → capped at the α floor; **plus the new
  α-RCmp verdict emission** (D3) — this branch has no prefix ancestor and is written fresh,
  modelled on the pend-firing branch of `special_rop`'s RTS case.
- **D. Proofs**: statement-level `k < wm` guards become membership guards; the per-k discharge is
  the AntiJoin move throughout.

GC for Neg: collection of a window whose test is **determined-failed**, driven by the α set —
the same frozenness justification as Prev/Next (`rbnd_frozen` pattern), NOT monotonicity.

### Stage 6 (deferred, only if needed) — completion upgrade

Prefix-shaped `rcompl_set` for Since/Until (D2 step 2), and the Neg redesign of D3's red flag.
Not needed until an outer operator wants to gate on a temporal child (AntiJoin over Since, nesting
of Neg). Do not start it casually; it touches `rcompl_set_subset_rdset` and four converse cases.

---

## Order and effort

| Stage | New theory | Port source | Relative effort |
|---|---|---|---|
| 3 Since | `SinceRange.thy` | Since.thy (12.3k ln, 228 lemmas; core is fr-parametric) + SinceRefined.thy as structure template | largest single stage |
| 4 Until | `UntilRange.thy` | Until.thy (13.3k ln, but shared core with Since) + UntilRefined.thy | ~40% of Since once 3 lands |
| 5 Neg | `NegTemporalRange.thy` | NegativeTemporal/NegativeSince/NegativeUntil + NegTemporalRefined.thy | comparable to Until + the new α-RCmp emission branch |
| 6 completion | edits in place | — | deferred |

Within each stage, the commit skeleton is fixed by D4 + the Prev/Next recipe:
spec-atomic-commit → operator+invariant → batch lemmas → step_ok per event → preservation per
event → constructors+cases atomic edit → rbuild + `rfragment`.

## Risk register

1. **Terminal-method breakage on spec commits** (D4) — known, scheduled, atomic.
2. **Carrier change `2 ⇒ tp` → `2 ⇒ tpset`** threads through ~200 Since lemma signatures —
   mechanical but easy to half-do; grep for `f (1 :: 2)` when porting.
3. **obs/obs_ref sync** in `wf_sincei'` — dropping the second obs parameter silently weakens
   aliveness and the GC lemmas stop composing.
4. **Degenerate relayed claims** (`RoCmp lo lo`) — carry `∀`-form degeneracy hypotheses from day
   one; retrofitting them cost several builds on Prev/Next.
5. **Neg completion upgrade landing accidentally** — guarded by the D3 red flag; `{}` until Stage 6.
6. **Import hygiene** — no `imports NegativeTemporal/Since/Until` (D5); new theories import
   `OpsCommonRange ObsCoverRange` like PrevNextRange.

## Memory corrections applied with this plan

- `range-track-gc-and-file-layout` said Since's GC = `clean_up_buffer`; wrong — that is
  Join/AntiJoin/Union. Since's GC is the `clean_up_temporal` stack (D1).
- `until-newoutput-bug` recorded the Future `new_output` defect as OPEN; it is FIXED upstream
  (`new_output_fut`, used throughout, sorry-free).
