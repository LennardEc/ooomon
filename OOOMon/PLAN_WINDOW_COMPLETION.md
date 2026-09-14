# Plan: window-quantified completion for Since and Until

2026-07-31. Follows the decoupling (one formalisation, 26 theories, r-prefix dropped) and the
feasibility gate in `../ScratchWin/ScratchWindow.thy` (967 lines, own session, 0 sentinels; build
with `isabelle build -d OOOMon -d ScratchWin ScratchWin`). Every claim below marked PROVEN refers
to a machine-checked theorem in that scratch theory; everything else is labelled.

Supersedes the completion question left open by `PLAN_TEMPORAL_RANGE.md` (whose stages are all
done). NegSince/NegUntil published completion is IN SCOPE as Stage 6 since the 2026-07-31
gate-check pass (the scratch theory now covers all four temporal constructors, 1362 lines).

---

## Goal and the two hard requirements

Replace `compl_set π (Since α I β) = {}` and `compl_set π (Until α I β) = {}` with an honest
window-quantified set, so that completion-gated positions above a temporal subformula stop being
void: AntiJoin's β side (`mon` requires `i ∈ compl_set π β`) and NegSince/NegUntil's α channel
(`k ∈ compl_set π α` per window point).

**This restores parity with the prefix design before it exceeds it.** The old spec FORWARDED
progress through temporal operators (recovered from git, pre-decoupling `Base.thy:299-313`):
`wm π (Since α I β) = min (wm π α) (wm π β)` and a τ-adjusted `Inf` clause for Until, so
negation over a temporal child WORKED there, below the forwarded watermark. The range track
shipped `compl_set = {}` (D2, to land Since/Until by hull-floor reuse), and because `step_ok`'s
completion conjunct is an equality, that spec choice FORCES operator silence
(`since_rop_emits_no_oCmp`): even a sound floor announcement is unprovable until the spec grants
it. So today's state is a REGRESSION against the prefix design in the gated positions, not a
deferred bonus. The floor tier of Stage 2/3 recovers the old behaviour; the sparse tier is the
genuinely new capability beyond it.

**R1: never hold back a verdict.** The verdict conjunct of `step_ok` (StepOk.thy:66) is an
EQUALITY, `{(v,i). oVal i v ∈ set out} = verdicts π' φ - verdicts π φ`, so an operator that delays
a derivable verdict is unprovable, not merely discouraged. The design keeps the entire verdict
path (`insert_alpha`/`insert_beta`/`insert_time`) untouched; completion is a second output channel
computed beside it, never a gate in front of it.

**R2: never block more than necessary.** Addressed point by point in "Exactness" below.

---

## The clauses (evidence: ScratchWindow.thy)

With `ifail π i j I` the determined-to-FAIL interval test
(`∀t t'. bounds ⟹ ¬ mem (t - t') I`, bounds read from `lower`/`upper`):

```
compl_set π (Since α I β) =
  {i. i ∈ compl_set π α ∪ compl_set π β ∧                          (ANCHOR)
      (∀j ≤ i. ¬ ifail π i j I ⟶
               j ∈ compl_set π β ∧ (∀k ∈ {j<..i}. k ∈ compl_set π α))}
```

Until dually over `j ≥ i` (with `ufail`, subtraction reversed). **No definitional `if` on the
interval**: with `right I = ∞` the plain Until clause already equals `{}`
(`cset_Until_right_infinite`, PROVEN, via finiteness of `dset`). The finite/infinite case split
the operator wants is a THEOREM, so the spec stays uniform and the operator may specialise.

Design points, each load-bearing:

- **Guard orientation.** The guard must be `¬ determined-to-fail`, not `determined-to-hold`.
  Failure survives bound-narrowing (`ifail_mono`), so obligations only shrink under extension;
  the other orientation breaks monotonicity (PROVEN the right way round as `cset_mono`).
- **The anchor conjunct** `i ∈ cset α ∪ cset β` exists ONLY to save containment. Without it the
  dead-window branch (every candidate a determined failure) completes points the trace never
  dated, refuting `compl_set_subset_dset` (`raw_clause_escapes_dset`, PROVEN). With it:
  `cset_subset_dset` is `by (induct φ) auto` and `cset_ts_known : i ∈ cset π φ ⟹ rτ π i ≠ None`
  (PROVEN), which is all the four Prev/Next converse sites actually consume.
  `anchor_redundant_Since`/`_Until` (PROVEN): whenever any candidate survives, the anchor is
  implied; it bites only on the dead-window branch.
- **Sparseness mechanism**, so it is not re-derived wrongly: it is `upper_le_known` (one known
  timestamp at `j0` bounds `upper π j` for EVERY `j ≤ j0`, dated or not), NOT per-point
  τ-sortedness. And only failure by the RIGHT endpoint (`c + b < lower π i`) excludes a prefix;
  left-endpoint failure excludes a suffix. `sparseness_demonstrated` (PROVEN): i = 4 complete
  while {0,1,2,3} ∉ dset.

## Exactness: why this does not over-block (R2)

| worry | resolution |
|---|---|
| anchor blocks claims | only on the dead-window branch (`anchor_redundant_*`, PROVEN); there the point is decided-but-unclaimable until some child dates `i`, and the alternative (`∃j. ¬ifail`) is strictly worse (permanently unclaimable) |
| guard too strong | determined-to-fail is the earliest sound exclusion available from bounds-only knowledge; anything earlier guesses timestamps |
| Until at `right I = ∞` | `{}` is EXACT, not conservative (PROVEN); nothing is lost because nothing exists to claim |
| Since at `right I = ∞` | live-candidate set is downward closed (`ifail_downward_closed`, PROVEN): completion is prefix-shaped, i.e. exactly the old watermark, no regression and no improvement |
| verdicts delayed by completion | impossible by R1 (equality in `step_ok`); the freshness leg (`valid_outputs`: `oVal i v` needs `i ∉ D`) is discharged by frozen-ness, `mon_Since_frozen`/`mon_Until_frozen` (PROVEN): at a complete `i` no new verdict can exist, so the constraint never binds a real verdict |
| known conservatism, accepted | `compl_set` is per-TIME-POINT, valuation-free. Per-valuation completion is the pair-set-claims track, a different campaign |

## Relation to `Progress/` (the refined per-pair formalisation): TEMPLATE, not import

`../Progress/` already transports SET-shaped progress through the temporal operators, end to end
(closed vs `ooosat` over `build_r`, 0 sorries), and timestamps moving settledness is NATIVE there:
`since_settled_mono_tm` / `until_settled_mono_tm` are first-class lemmas, i.e. the `pTS` casualty
this plan pays for is business-as-usual in that design. Its clauses (read 2026-07-31):

- `since_settled proj tm n dnα dnβ = {(v,i). |v| = n ∧ (∀j≤i. tm j ≠ None) ∧
    (∀j≤i. (v,j) ∈ dnβ ∧ (proj v, j) ∈ dnα)}` (SinceRefined.thy:23): the WHOLE prefix below `i`
  dated and both children settled there. NO interval use at all.
- `until_settled … = {(v,i). … ∃h≥i. (∀j≤h. tm j ≠ None) ∧ (∀j≤h. children settled) ∧
    enat (the (tm i)) + right I < enat (the (tm h))}` (UntilRefined.thy:32): the interval appears
  ONLY as the horizon cut selecting `h`; below `h`, prefix-shaped again.

So `Progress/` is FINER in the valuation dimension (per-pair `(v,i)`) and FREER on what moves
progress, but on the TIME-POINT axis both its temporal clauses are prefix-shaped and carry the
datedness restriction in a form STRONGER than this plan's anchor (whole prefix dated, not just
`i`). The window-quantified clause here strictly sharpens it on the tp axis
(`sparseness_demonstrated`). Also `Progress/` has NO GC, which is exactly where Stage 2.4's
difficulty lives; it does not pre-solve that.

What to REUSE from it as structural templates (per the standing rule: grep `Progress/` for a twin
before building): the settled/`settled_o` twin pattern with coupling bridges (`since_settled_o_rt`
etc. over `robs_reflects`), the per-token emission deltas (`since_emitted_o_beta_insert`/
`_alpha_insert`), and the `mono_dn`/`mono_tm` lemma pair as the precedent for `cset_bounds_cong`
at the operator level. The horizon form of `until_settled` IS Stage 3's floor tier (and the old
`wm` `Inf` clause), stated per-pair. Longer term, the honest maximal notion is presumably
per-pair AND window-quantified: that combination exists nowhere yet and belongs to the
per-valuation campaign, not this one.

## The price, named up front

**`compl_set_dset_cong` and `compl_set_pTS` become FALSE** (`cset_pTS_refuted`, PROVEN with an
explicit `extends (pTS 0 0)` witness): a TIMESTAMP token can collapse an undated candidate's box
into a determined failure and thereby unblock a completion. "Only a claim moves a completed set"
dies. Replacement congruence `cset_bounds_cong` (dset + both bounds, PROVEN). Consumers to rework:
`Correct.thy:1071`, `Correct.thy:1188` (`announced outs = {}` on TS steps, feeding `oi_Cmp_degen`
and `wf_special_step`), `PrevNext.thy:1650` (`special_rop_TS_completion_delta`),
`PrevNext.thy:2678`. Note the WIRE already handles this: a Cmp relayed after a TS goes through the
parent's ordinary Cmp branch. What breaks is only the LEMMAS asserting the relay is claim-free,
so Stage 4 is proof rework, not operator redesign.

---

## Stages, each landing green separately

> 🔴 **STAGING CORRECTION (2026-07-31, found by verification when Stage 0 was started).**
> **Stage 0 is NOT independently landable.** The stage list below was written as if the spec
> could be swapped alone; it cannot. Two independent breakages, both confirmed against the code:
> 1. `compl_set_pTS` (StepOk.thy:225) is stated for ALL `α`. The moment ANY temporal clause
>    becomes timestamp-sensitive it is FALSE, breaking `Correct.thy:1071`, `Correct.thy:1188`,
>    `PrevNext.thy:1650`, `PrevNext.thy:2678`. This is Stage 4, so Stage 4 is a PREREQUISITE of
>    Stage 0, not a successor.
> 2. `since_rop_step_ok` (Since.thy:11180) proves the `step_ok` completion conjunct only because
>    its batch `shape` gives `announced out = {}` AND `compl_set (Since …) = {}`. Non-empty
>    completion makes it FALSE, and with it `step_correct`, `steps_correct`, and the three
>    EndToEnd capstones. Same for `until_rop_step_ok` and the Neg pair. So the operator
>    completion channel (Stages 2/3/6) must land IN THE SAME COMMIT as its spec clause.
>    (Note: `since_rop_emits_no_oCmp`/`until_rop_emits_no_oCmp` are DEAD, zero consumers; the
>    fact is inlined via `shape`. Do not mistake deleting them for doing the work.)
>
> **Therefore the real unit of work is a VERTICAL SLICE per constructor** (spec clause + master
> induction cases + operator completion channel), preceded by the TS decoupling. The stages below
> remain accurate as a description of the WORK; only their ORDER and their independence are wrong.
> Recommended order: Stage 4 (alone, green) → slice(Since) → slice(Until) → slice(NegSince,
> NegUntil). Stage 1 folds into Stage 4. Stage 5 stays last.

### Stage 0: spec swap — ✅ DONE 2026-07-31 for SINCE (green, independently verified)

Landed as slice(Since) together with Stages 1/2 for Since, per the staging law. `itest`/`ifail` at
`Spec.thy:28,32` (byte-identical to the scratch), the anchored Since clause at `Spec.thy:56-59`,
`compl_set_dset_cong` and `compl_set_pTS` DELETED (zero code refs remain),
`compl_set_bounds_cong` (`Spec.thy:124`) is the honest replacement with its two extra hypotheses
DISCHARGED at the one surviving call site. `compl_set_subset_dset` re-proved with statement AND
proof text byte-identical: the anchor carries it, exactly as the gate predicted.
🏁 **THE CAMPAIGN'S ONE OPEN PROOF IS CLOSED**: the `mon_sound_complete` Since completeness case
(`Sound.thy:449-495`, was a one-line vacuous `by simp`) went through FIRST TRY on the survey's
sketch. `Sound.thy` has ZERO statement changes. `mon_Since_frozen` transplanted to
`StepOk.thy:298`; the `mon_mono_rev` converse case is now one line.
⚠️ Correction to a survey claim: there is no `mon_complete_Since_core` in the scratch (only the
Neg cores); the positive Since completeness case had NO machine-checked transplant and was proved
here for the first time.
🔴 Dead code introduced, remove when convenient: `compl_set_ts_known` (`Spec.thy:115`) has ZERO
citations; the four Prev/Next converse sites use `compl_set_subset_dset` directly.

### Stage 0 (original text, retained for the remaining constructors)

1. Port the two clauses into `Spec.thy` `compl_set` (with anchor). NegSince/NegUntil stay `{}`.
2. Delete `compl_set_pTS`; replace `compl_set_dset_cong` by `cset_bounds_cong`; keep
   `compl_set_pVal` (survives, PROVEN). `compl_set_subset_dset` and `compl_set_mono` re-proven
   per scratch. Rewrite the `Spec.thy:40-47` prose (the "deliberately empty" paragraph).
3. Re-run the two master inductions with the new cases:
   - `mon_mono_rev` (~340 ln): the new Since/Until converse cases are `mon_Since_frozen`/
     `mon_Until_frozen` (PROVEN in scratch with the IHs as explicit assumptions; transplant).
   - `mon_sound_complete` (Sound.thy:153): the completeness half at Since/Until stops being
     vacuous. ARGUED, NOT YET PROVEN, but the argument is short and rests on facts already in
     hand: `i ∈ cset` gives `rτ π i ≠ None` (anchor) and the ooosat witness `j ∈ cset β` is
     likewise dated, so both boxes are pinched (`bounds_collapse`); a witness that actually
     holds cannot be a determined failure under `rembed`, so the guard applies; the pinched
     boxes turn the actual interval satisfaction into the determined-to-hold form `mon` wants;
     the window points close by the IH completeness direction at `k ∈ cset α`.
   This is the ONE open proof of the spec stage. If it resists, STOP and report; do not weaken.

### Stage 1: output discipline (small)

`valid_outputs` threads `D` through the batch, so a batch must emit `oVal`s at a point BEFORE the
`oCmp` covering it. Adopt the discipline: verdicts first, claims last, per batch. Check the four
spatial claim-emitting operators already conform (they do; claims are appended). No token changes;
`oCmp lo hi` already expresses sparse completions as short or degenerate ranges.

### Stage 2: since_rop completion channel — ✅ DONE 2026-07-31 (green, both tiers, exact)

🔑 **Design correction, adopted: NO `dnout` carrier.** The channel is a DERIVED view
`since_ok dn obs I`, the twin of `special_ok` (PrevNext.thy:492), so `wf_since` needed NO new
conjunct. The two tiers are not an emission split either: one delta set, collapsed by a
`range_claim` wrapper over the existing `joint_claim`, which emits a single `oCmp` only when the
delta is contiguous and so never widens over a gap (`announced_range_claim`, Since.thy:10037).
Exactness is real, not a shortcut: the completion conjunct closes from the batch UNION equation
plus `announced_fresh` disjointness, resting on `since_ok_compl_set` (an EQUALITY) and
`tp_fails_window` (an IFF, not an implication; a merely conservative failure test would have made
the announced set a strict subset and the equality unprovable).
Four honest hypothesis additions, each DERIVED at the unique call site, never assumed:
`since_rop_steps` gained `pinned_ins dn obs is`; `since_rop_step_ok` gained `pin`, `chann1`,
`chann2` (from the pre-existing `fin1`/`fin2`). Conclusions unchanged. `step_correct` and
`steps_correct` are BYTE-IDENTICAL, and `EndToEnd.thy` was never opened.
Deleted as dead (zero refs): `since_rop_no_claim`, `since_rop_emits_no_oCmp`,
`since_rop_steps_silent`, `since_rop_steps_legal`.
⚠️ GC: reason (a) VERIFIED (no code path discards an obs entry). **Reason (b) as written in
Stage 2.4 below is WRONG and must not be relied on**; the conclusion (GC stays prefix-only)
survives on (a) alone.
⚠️ `finite_set_of` moved to `Base.thy:278`, which widens a `[simp]` rule across all 26 theories.
Reported as a relocation; watch for collateral.

### Stage 2 (original text, retained for the remaining constructors)

1. New carrier: `dnout :: tpset` in the operator state, invariant conjunct in `wf_since`:
   `set_of dnout = compl_set π (Since α I β)`. This replaces `since_rop_emits_no_oCmp` (which
   dies) as the discharge of the completion conjunct; the announced delta is computed against
   `dnout`.
2. Delta computation fires on exactly TWO branch kinds (by `cset_bounds_cong` + `cset_pVal`):
   the Cmp branches (either channel: a child claim grows `dn`, resolving window points) and the
   TS branch (a timestamp collapses candidate boxes). Val branches emit no claim, unchanged.
3. Two-tier emission, so the floor work comes free:
   - PREFIX tier: below `min (hull_of (dn 1)) (hull_of (dn 2))` both channels are gapless, so
     every anchored point below the floor completes as one range. This reproduces the old
     watermark behaviour at zero extra bookkeeping.
   - SPARSE tier: above the floor, per-island rechecks. On `Cmp k lo hi`, recandidate the `i`
     whose live window intersects `[lo, hi)`; on TS at `j`, the `i` for which `j` was a live
     candidate. Bounded by retained state; scope the exact recheck set during implementation.
4. GC interaction: RESOLVED, two independent reasons (verified 2026-07-31).
   **GC stays on prefix advancement only** (user decision); the completion channel does not
   change its trigger, floor, or what it discards.
   - (a) The `clean_up_sats`/`clean_up_pseq`/`clean_up_inner_mapping`/`clean_up_temporal` stack
     filters SATISFACTION state only and reads `obs` via `approximate_ts`
     (Temporal.thy:427-512); NO code path discards an obs entry, and `dn` is a tpset carrier,
     never GC'd. So completion's two inputs (dn, obs) are both GC-immune today.
   - (b) Even if obs were compacted below the floor later, completion needs nothing there: for
     `i` above the floor, every below-floor candidate `j` reduces to the SINGLE condition
     `(floor..i] ⊆ set_of (dn 1)` (its own below-floor window segment and its `dn 2` membership
     are automatic from the floor), and `ifail` is never needed below the floor. Below the
     floor, every `i` is complete outright (all its candidates resolved, anchor from the
     containment-datedness of the children's sets), so the prefix tier is exactly `[0, floor)`.
   Ordering: the prefix-tier `oCmp` range is emitted in the same batch as, and after, the
   verdicts of the step that advances the floor (Stage 1 discipline). 🔴 Never drop GC silently.

### Stage 3: until_rop completion channel — ✅ DONE 2026-07-31 (green, verified)

Landed as slice(Until) with the Until spec clause (`Spec.thy:76-79`) and the master-induction
Until cases. Clean build EXIT=0, sentinels unchanged (smt still 32), capstones untouched.
🔑 **TWO THINGS I EXPECTED TO INVENT ALREADY EXISTED**, both found by the operator survey:
- **`wm_until_op` (`Until.thy:49`) IS the tau-adjusted horizon**, and the operator ALREADY computes
  it on every `Cmp` (`:12231`). The floor tier needed NO new vocabulary.
- **`ufail π i j I` and `ifail π j i I` are the same formula** modulo renaming the bound
  variables, and `tp_fails I obs i j` is the operator-side Until test. This collapsed roughly a
  third of the anticipated work. The three-way cross-check (old `wm` `Inf` clause / Progress's
  `until_settled` / own derivation) agreed.
🏁 `mon_sound_complete`'s Until completeness case (`Sound.thy:495`) went through FIRST TRY off the
Since case as template. Non-mechanical points, all anticipated: operands swapped in `mm'`,
`bounds_collapse` at `P = λx y. mem (y - x) I` (P flips, the `OF` does not), `ij : i ≤ j` matching
`∀j≥i`. **Exactly ONE statement changed in the whole spec layer**: the Until clause itself.
🔑 Exactness chain is equality/iff end to end: `tp_fails_ufail` (an IFF), `until_ok_compl_set` (an
equality), `announced_range_claim`. Two hypothesis additions (`until_rop_steps` +`pin`;
`until_rop_step_ok` +`pin`), derived at the unique call site.
⚠️ **The operator does NOT specialise on `right I = ∞`**: all such hits in `Until.thy` are prose,
and `compl_set_Until_right_infinite` (`Spec.thy:180`) plus its two supports `upper_beyond_prefix`
(:150) and `ufail_beyond_prefix_False` (:158) have ZERO consumers. Landed speculatively for an
operator specialisation that was then not needed. Not a defect; recorded so a dead-code sweep
does not silently take them. Also consumer-less by design: `until_ok_below_horizon` (:12416),
`until_set_below_horizon` (:12453), `steps_ii_since`/`steps_ii_until`.
🔑 NON-VACUITY proved first-hand against the LIVE spec (scratchpad/VerifyWinU): on
`[(∅,None),(∅,None),(∅,Some 10),(∅,Some 200),(∅,None)]` with `dset = {2}` and window `[0,5]`,
tp 2 is decided while NO other tp is decided by either child INCLUDING tp 3 which IS dated, so
decidedness is neither downward closed nor equal to datedness; the anchor's own candidate is LIVE;
and ONE timestamp retires the entire INFINITE suffix `j ≥ 3`. Three negative controls all failed
as required, the decisive one (`CONTROL_A`, far timestamp 12 instead of 200) showing the result
depends on the horizon arithmetic and not on simplification.

### Stage 3 (original text, retained)

NOT the same shape as Since, in one decisive respect: Until's candidates `j ≥ i` lie ABOVE the
hull floor, so "below both hulls" completes nothing by itself. The floor tier here is the
**τ-adjusted frontier**, the range analogue of the old prefix spec's clause (recovered from git,
pre-decoupling `Base.thy:311`):

```
wm π (Until α I β) = Inf {i. ∀k < frontier. oooupper π i + right I ≥ the (oooτ π k)}
```

i.e. `i` completes prefix-style once `upper π i + right I` falls strictly below the decided
region's timestamps, so its whole future window is inside settled territory. The sparse tier
uses `ufail_suffix_from_one_ts` (suffix exclusion; note the mirrored endpoint roles). When
`right I = ∞` the operator may statically emit nothing (`cset_Until_right_infinite` licenses
skipping the whole channel per instance), which agrees with the old spec: its `Inf` collapses to
0 there, so even the prefix design forwarded nothing for unbounded Until.

### Stage 4: TS-step proof rework (the pTS casualty) — ✅ DONE 2026-07-31, GREEN

Landed first (per the staging correction), spec untouched, independently verified.
`grep -rn compl_set_pTS OOOMon/*.thy` now returns exactly ONE line, its own declaration at
`StepOk.thy:225`: zero citations, zero prose mentions, no `[simp]` attribute so it cannot be
pulled in implicitly. Deleting it at the spec swap is now a one-line edit.
- `special_rop_TS_completion_delta` (arbitrary `φ`, proved `{} = {}`) DELETED, replaced by
  `special_rop_TS_completion_delta_Prev` (PrevNext.thy:1721) / `_Next` (:1748), which run the
  real union-minus-disjointness computation and are structurally identical to the long-standing
  CLAIM-event twins `special_rop_Cmp_completion_delta_*` modulo the `TS i t #` batch prefix.
  Since the claim-event versions never needed timestamp-invariance, neither do these.
- `wf_special_step` (:2689): `ncmp` dropped, `chann`+`mono` added, conclusion moved to
  `final_dnc dnc (map (oi k) outs)`. The reverse half of `c4` now needs
  `grow: set_of dnc ⊆ set_of ?dnf` + `special_ok_mono[OF grow]`, a step that is DEAD WEIGHT under
  `announced outs = {}` and load-bearing otherwise: direct evidence the proof handles a non-empty
  announcement rather than merely avoiding the lemma.
- `special_rop_TS_step_ok_Prev`/`_Next`: same hypothesis swap, CONCLUSION UNCHANGED.
- Correct.thy has ZERO statement changes (diff confined to `text` blocks and proof bodies inside
  `rwf_Prev`/`rwf_Next`); the `deg` block is gone and `cc`/`mono` pass straight through, matching
  the sibling `pCmp` branch.
- `wf_special_step_dnc` (PrevNext.thy:1691) had been extracted earlier and left with ZERO
  consumers; it was pre-built for exactly this refactor and now has three.
⚠️ HONEST ACCOUNTING (verifier's NOTE, keep it): this is a DECOUPLING, not a uniform
strengthening. On the conclusion axis `wf_special_step` is strictly stronger (`final_dnc_degen`
recovers the old form). On the hypothesis axis it is TODAY weaker, since under the current spec
`chann`+`mono` imply `ncmp`. That is inherent: `ncmp`'s only justification at the call site WAS
`compl_set_pTS`. No reachable case was lost (all four call sites use `map (oi 0) outs`, forced by
`ins_def`, so the `ins` specialisation is unreachable-generality only).
🔑 Residual `announced … = {}` assertions are all on the FACT path citing `compl_set_pVal`
(Correct.thy:1049, :1170; PrevNext.thy:1972, :2061). Correct and untouched by the swap: a fact
event genuinely announces nothing.

Drop the `announced outs = {}` shortcut at the four sites; thread the general claim-relay path
through the TS cases of `step_correct` and `wf_special_step`. The parents' Cmp branches already
accept late claims; this stage only generalises the lemmas that denied they could arrive.

### Stage 5.5: payoff HARDENING — ✅ DONE 2026-08-01. Limits 2, 3, 4 REMOVED; only limit 1 remains.

- **(4) capstones STRENGTHENED**: `fragment` hypothesis deleted from `wf_state_build` +
  all three capstones (hypothesis removal only, `shows` byte-identical, verified against the
  VERIFY_SNAP baseline); `fragment_True` (`by (induct φ) auto`) added; the fun retained as a
  pattern-completeness tripwire. Restores old-prefix parity (old `monitor_correct` had no
  structural hypothesis).
- **(2) demo now OPEN formulas**: `Pred p [Var 0]` with payload `EInt 7` end to end
  (token `pVal p 4 [EInt 7]` → verdict `oVal 4 [EInt 7]`); the sound capstone's
  valuation-agreement hypothesis is LOAD-BEARING (dropping it fails at exactly `v ! 0 = EInt 7`;
  `v ! 0 = EInt 8` provably refutes `ooosat`). Verdict sets pinned exactly for BOTH formulas now.
- **(3) contrast CLEAN for both**: outer NegSince interval `[1,5]` kills every degenerate `j = i`
  witness (`mem 0` fails); `PRE_negsince_silent` quantifies over ANY interval with `left ≥ 1`,
  ANY trace, valuation and point; `PRE_verdicts_phiA_empty` / `PRE_verdicts_phiC_empty` for ALL
  traces. PRE replay re-checked clause by clause against greenB3.
- ⚠️ Honest note: the in-repo contrast is at the REPLAYED-SPEC level; the operational
  old-monitor-emits-nothing claim lives in the prior scratch `OOOMonitorPRE` session, not in ROOT.
- 🔴 PROCESS FINDING: both implementer agents ended their turns with builds still running in the
  background and handed over a RED tree (12 first-build-detectable errors in Payoff.thy: the
  Isabelle2025-2 rename `List.maps_def`→`List.maps_eq`, a `fv_tra_simps` rewrite-order cascade,
  two `OF: multiple unifiers`). The VERIFIER repaired with proof-only edits (zero statement
  changes, one `[simp]` helper `fv_demo_units`) and re-verified. Final clean build EXIT=0,
  smt still 32.

### Stage 5: payoff verification — ✅ DONE 2026-07-31. **END TO END. THE PLAN IS COMPLETE.**

`OOOMon/Payoff.thy` (1144 ln, 0 sentinels, in ROOT so it can never rot). Clean build EXIT=0.
🏁 **`extends_list evs rempty π` is PROVED** (`Payoff.reachable`), the hypothesis nobody had
discharged. `evsW p = [pTS 0 0, pTS 5 31, pTS 3 20, pTS 4 30, pVal p 4 [], pCmp 4 6]` — six tokens,
**timestamps arriving OUT OF ORDER**, so this is not a prefix stream.
🏁 The trace is genuinely GAPPED and reachable: tps 1,2 UNDATED inside the recorded prefix
(`rlength = 6`), tps 0,3 DATED BUT UNDECIDED, `dset = {4,5}` (not a prefix). So gappiness is not a
hand-construction artefact. `undated_forces_undecided` makes it structural.
🏁 **`payoff_antijoin` / `payoff_negsince`**: the REAL monitor `steps (build φ) evs` provably emits
`oVal 4 []` for `AntiJoin (Pred p []) (Since …)` and `oVal 5 []` for `NegSince (Since …) … `, with
`monitor_output_is_exactly_one_verdict` pinning the AntiJoin verdict set to EXACTLY `{([],4)}`.
Every capstone hypothesis discharged (`rembed` too, with a concrete infinite `csig`; `ooosat` proved
DIRECTLY from Γ/τ so completeness is not circular). The verifier closed even `q ≠ p`, giving
HYPOTHESIS-FREE theorems.
🔑 The counterfactual was proved INSIDE the pre-campaign development, not replayed: a separate
`OOOMonitorPRE` session (built from the greenB3 snapshot) proves `pre_monitor_emits_nothing` — the
OLD monitor for the AntiJoin formula emitted NO verdict token on ANY legal input. `mon`, `fragment`
and all three capstones are byte-identical between the snapshots; only the four temporal
`compl_set` clauses changed.
🔑 Oracle scan over 27 theorems (calibrated with a `by eval` bait that correctly reported one):
all 26 real ones report `[]`. No axiomatization/oracle/ML in Payoff.thy.
🔴 **WHAT MAY NOT BE CONCLUDED, keep this honest:**
1. The output is **CHARACTERISED, NOT COMPUTED**. `steps (build φ) evs` is never evaluated
   (`blast`/`auto` hang 6 and 10 min on goals containing it; codatatypes block `value`/`eval`).
   Correct phrasing: "the monitor's output on this legal token sequence provably CONTAINS this
   verdict token", never "we ran the monitor".
2. The demo formula is CLOSED (`fv_tra = []`), so tuple/valuation machinery is exercised trivially
   and the sound-capstone's valuation hypothesis is vacuous.
3. For `phiC` the OLD monitor was NOT silent (it would emit `([],4)`); only the verdict at 5 is new.
   The clean silent-before/firing-after contrast is the AntiJoin case.
4. `fragment` is currently provably TRUE for every formula, so it excludes nothing.

With Since/Until announcing, check end to end that:
- `AntiJoin α (Since ...)` produces verdicts (the β-side gate now has members);
- `NegSince (Since ...) I β` produces verdicts (α-channel claims arrive and its Cmp branch
  already emits verdicts on claims, per the D3 design);
- compl_set propagation upward (`Join`, `Prev`, ...) is non-empty where expected.
If any of these needs new code, that is a finding, not part of this plan.

### Stage 6: NegSince/NegUntil published completion — ✅ DONE 2026-07-31. **CAMPAIGN CLOSED.**

All four temporal clauses are now the anchored window form; NO temporal `compl_set` clause is empty.
Clean build EXIT=0, sentinels unchanged (smt still 32), capstones intact.
🔑 **The Neg pair needed NO new definitions at all.** `since_ok`/`since_set`/`newly_since` and the
Until twins are functions of `dn 1`, `dn 2`, `obs`, `I` only, hence POLARITY-FREE, and
`wf_NegSince`/`wf_NegUntil` already carried the identical couplings. So both operators reuse the
landed Since/Until toolkits verbatim; no `neg_*_ok` twins, no carrier, no change to `wf_negi_gc`.
The Until floor-tier lesson repeated exactly: `wm_until_op` already existed AND `neg_until_rop`
already computed it in both its TS and Cmp branches.
🔑 **The one qualitatively new thing is the alpha-`Cmp` branch**, unique to the Neg operators
(by D3 they already emitted VERDICTS there; now they emit claims too). It cost exactly one new
lemma per operator: `since_ok_frozen_alpha` is the WRONG SHAPE (it freezes against inserting ONE
tuple at an uncovered point, whereas an alpha claim moves the whole alpha argument from
`absent D ooovα` to `absent D' ooovα`), so a D-growth freeze was needed, which also SUBSUMES the
old lemma.
🔴 **22 verified-dead claim-free lemmas DELETED across the campaign** (14 Neg, 4 Since, 4 Until),
zero dangling references. Operator-body diffs against greenB3 show the change is EXACTLY
`... out` → `... out @ range_claim (newly_* ...)` on the TS and Cmp branches: GC arguments,
collectors, frontiers and `dn'`/`obs'` threading byte-identical, so GC is provably untouched.
🔑 **CAMPAIGN PAYOFF, machine-checked in a fresh session against the LIVE development** (scratchpad/
VerifyNeg, importing `OOOMonitor.EndToEnd`, citing no lemma of the slice under test, 0 sentinels):
- The LOSS proved from the installed definitions, so the pre-campaign state is a special case:
  `AntiJoin_silent_if_child_undecided` (`compl_set π β = {} ⟹ ¬ mon π v i (AntiJoin α β)`) and
  `Neg*_collapses_if_alpha_undecided` (an empty alpha completion forces `j = i`, degenerating the
  operator to a point test).
- The FIX exhibited: `AntiJoin_over_temporal_child_FIRES_Past/_Future` (the VERDICT fires, not just
  the gate), `NegSince_over_temporal_alpha_FIRES` / `NegUntil_..._FIRES` with provably NON-EMPTY
  windows, and `capstone_hypotheses_jointly_satisfiable_NegSince` (+twin): `wf_tra φ ∧ fragment φ ∧
  i ∈ compl_set π φ` hold TOGETHER at a formula with a temporal root AND a temporal alpha.
- Six negative controls injected, build failed with exactly six errors one per control, then removed
  and rebuilt green; positive counterparts retained in the file.
⚠️ **STATED LIMITATION, do not overclaim**: the witness traces are hand-built and NOT proved
REACHABLE (`extends_list evs rempty π` is not discharged), so the payoff is established at the
spec/`mon` level, not as an end-to-end run of `build φ`. Closing that is Stage 5's job.

The old D3 blocker is resolved: the anchored Neg clauses are proven viable in
`../ScratchWin/ScratchWindow.thy` (extended to 1362 lines, 17 new theorems, 0 sentinels,
independently verified, clean rebuild EXIT=0). Results, each machine-checked:
- **The clauses are CHARACTER-IDENTICAL to the Since/Until ones** (constructor renamed):
  per-candidate decidedness does not depend on the polarity of the alpha conjunct.
  `cset_subset_dset` re-closes by the unchanged `by (induct φ) auto`; `cset_ts_known`,
  `cset_mono`, `cset_bounds_cong`, child-expressibility all extend.
- **D3 fully explained**: the old refutation was the unanchored vacuous-branch escape
  (`raw_Neg_clause_escapes_dset` replays it; `anchored_Neg_clause_stays_inside` shows the anchor
  excludes it on the same instance). The 2026-07-27 record already prescribed "conjoin explicit
  dset/timestamp membership", i.e. exactly the anchor.
- **Crossed IH polarity, the one real deviation**: `monN_NegSince_frozen` needs the FORWARD
  hypothesis for alpha (used contrapositively) plus gated converse for beta, where
  `mon_Since_frozen` takes converse-both. Both halves live in the conjoined `mon_mono_rev`, so
  no induction restructuring is needed, but statements must NOT be copied verbatim from Since.
- **Plumbing**: `mon`'s Neg (and AntiJoin) gates read the completed set, so the scratch models
  post-swap reality via `monN` (`mon` with exactly three gate edits). In the real swap this is
  automatic: `compl_set` itself changes.
- `monN_complete_NegSince_core`/`_NegUntil_core` (the sound_complete cases),
  `cset_NegUntil_right_infinite` (= {} at `right I = ∞`, alpha polarity never enters), and
  `sparseness_demonstrated_NegSince` (point 4 complete, entire prefix 0..3 undated) all PROVEN.
- Adversary result worth keeping: the clause shape is TIGHT — dropping either per-candidate
  conjunct is refuted by a concrete truth flip.
Operator consequence: the Neg operators must emit verdicts AND claims from both their Cmp and
TS branches (they already emit verdicts on alpha claims per D3; TS-driven emission is new and
follows from `cset_pTS_refuted` once a temporal child sits under the gate).
Stage 0 may therefore include all FOUR temporal clauses in the spec swap at the author's
discretion, or Stage 6 can land after Stage 5 as originally sequenced; the spec-level risk is
now uniform across the four.

---

## Out of scope

- ~~NegSince/NegUntil published completion~~: MOVED IN SCOPE as Stage 6 (gate-check passed 2026-07-31).
- **Per-valuation completion** (pair-set claims): different campaign.
- Rust/TimelyMon mirroring of any of this.

## Standing constraints

Structured Isar only; no `sorry`/`oops`/`apply`/`by timeout`/`by slow`/new `smt`. Never weaken a
lemma to make it build. One `isabelle build` at a time (`pgrep -f "[i]sabelle build"` first).
Land every stage green before the next. Deletion only after grep-verified consumer-freedom.
