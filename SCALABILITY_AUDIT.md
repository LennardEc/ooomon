<!-- Multi-agent scalability audit, 2026-08-13. 22 verified findings (36 agents, each finding call-chain-verified from the exported step/steps). Workload: log(u,b) SINCE[1,3] log(u,b) on the real 3068-event Wikimedia slice. -->

# OOOMon Reference Monitor: Scalability Anti-Pattern Report (Final Synthesis)

Workload: `log(u,b) SINCE [1,3] log(u,b)`, 3068 events / 515 time-points, measured 41.9s vs TimelyMon's 0.04s, growth ~N^3.5-4 in time-points. All findings below are verified with confirmed call chains from the exported `step`/`steps`.

## The multiplication story: where N^4 comes from

The wall clock is dominated by one call chain, executed on the claim path of `since_op`. Each factor is a separate anti-pattern; they multiply:

```
  ~2N tokens            one TS per time-point + Cmp claims per watermark,
  x 2 evaluations       newly_since = since_set(new) - since_set(old), both from scratch   [F1]
  x ~N candidates       since_set filters ALL tps ever covered on either channel (dn
                        never pruned), per evaluation                                      [F1]
  x ~N anchor scan      since_ok enumerates every j in [0..i], blind to the [1,3] window   [F2]
  x ~N inner scan       tp_fails = 2 linear approximate_ts finds over the never-pruned
                        obs list; covered probes cost O(K log K) each                      [F3, F4]
  ------------------------------------------------------------------
  = Sum over tokens of i^3  ~  N^4 / 4
```

Check against the measurements: `(514/272)^4 = 12.7` vs measured `41.9/3.16 = 13.3`. The sub-4 effective exponent at smaller sizes (3.5-ish between 800 and 1600 events) is explained by tp_fails short-circuits, hot obs entries sitting near the head of the `find` scan, and the lower-order N^2-N^3 terms (F5-F9) dominating before the quartic term takes over; the RBT-rebuild multiplier in F4 drives the drift back toward 4 at the largest size.

A second, independent N^3-flavoured term (F5) runs in parallel on every TS token through the satisfaction-band machinery, and a family of clean N^2 terms (F6-F9) plus GC drag (F10) fill in the constant.

---

## Ranked findings (SINCE workload)

### F1. From-scratch global delta recomputation in the claim pipeline (the dominant term)

**Where:** `OOOMon/Since.thy:10243` (TS branch) and `:10249` (Cmp branch); `newly_since` at `Since.thy:10055`; executable route `since_set_code` at `OOOMon/Payoff.thy:1650-1651`; generated `ooomon.ocaml:3709-3720`, call sites `:4371`, `:4388`.
*(Dedups four verified findings: the two `newly_since` findings, `since_set_code`, and the generated-code `since_set` finding.)*

**Pattern:** Every TS and every Cmp token entering `since_op` emits `range_claim (newly_since ...)`, where `newly_since dn obs dn' obs' I = since_set dn' obs' I - since_set dn obs I`. Both `since_set` evaluations run from scratch: `Set.filter (since_ok dn obs I) (set_of (dn 1) ∪ set_of (dn 2))`. The candidate pool is every time-point either channel has ever claimed settled; `dn` is only ever grown (`tps_insert_range`) and never pruned (`clean_up_temporal` touches only sats/back_index). The old-state result was fully determined at the previous token and is recomputed anyway; nothing is memoized. The contract forcing the shape is `completion_ok` (`OpsCommon.thy:20`), implemented as recompute-and-subtract.

**Cost:** O(N) candidates x per-candidate since_ok cost, twice per token, over Theta(N) tokens. Supplies the two outermost factors of the N^4 product. Contrast `newly_special_code` (`Payoff.thy:1863`), which bounds its pool to `[lo-1..hi]`; the Since/Until/Neg twins have no such bound.

**Fix and proof impact:**
- *Cheap, code-equation-only:* prove a bounded-pool `[code]` equation for `newly_since` in the style of `newly_special_code`, restricting candidates to the range that can possibly change (derived from the delta `lo..hi` of the triggering token plus the interval width). Removes roughly one factor of N. Only the new equation must be proved against the definition; operator proofs stay closed. This is the highest payoff-to-risk fix in the report.
- *Full fix:* incremental maintenance of the settled set requires a memoized emitted-set field in the operator state, i.e. a definition change to `since_op`, which re-opens the wf-invariant and `since_op_steps` proofs. High payoff (collapses the term to O(delta)) but endangers the closed 0-sorries status until re-proved.

### F2. `since_ok_code`: full-prefix anchor scan, blind to the bounded interval

**Where:** `OOOMon/Payoff.thy:1639-1648` (quoted formula at 1642-1643); generated `ooomon.ocaml:3691-3707`.
*(Dedups three verified findings on the same equation.)*

**Pattern:** For one candidate i, the equation enumerates `∀j ∈ set [0 ..< Suc i]`, calling `tp_fails` on every j from 0, although for interval [1,3] only a ~3-timestamp band below i can matter; the interval is consulted only inside `tp_fails`, never to clamp the loop. Each surviving anchor pays an inner `covered`-sweep over `(j, i]`.

**Cost:** O(i) tp_fails calls per candidate (each O(|obs|), F3), plus up to O(i^2) covered calls in the nested sweep (each an RBT rebuild, F4). The third factor of N.

**Fix and proof impact:** Derive an interval-clamped lower bound for j inside a replacement `[code]` equation (find the earliest tp whose timestamp can reach `ts_i - right I`, scan from there). Pure code-equation refinement: re-prove the equation against `since_ok_def`, no operator proofs touched. Also hoist the loop-invariant `approximate_ts i obs` out of the j-loop in the same equation (halves F3's constant for free).

### F3. `approximate_ts`: linear `List.find` over the whole obs sequence, in every innermost loop

**Where:** `OOOMon/ObservationSequence.thy:22-23`; consumer `tp_fails_code` at `Payoff.thy:1622-1628`; raw `tp_qualifies` at `Temporal.thy:76-79` (no `[code]` override, up to 4 independent scans per test); generated `ooomon.ocaml:2578`, `2884-2893`, `3417`.
*(Dedups four verified findings.)*

**Pattern:** `approximate_ts tp obs = to_ts_range (the (find (inside_tp tp) obs))`, a head-to-hit scan. obs grows 1-2 pieces per TS token via `insert_into_obsseq` and is never compacted or pruned on any path, so |obs| = Theta(N); frontier-recent queries (the hot case) scan nearly the whole list. It bottoms out every interval test on the executable path: `tp_fails`, `tp_qualifies`, `qual_band`, `clean_up_pseq`, `clean_up_sats`, `wm_until_op`.

**Cost:** O(N) per query where an indexed lookup is O(log N)/O(1); the innermost factor of the N^4 product, and it multiplies F5's band machinery too. Eliminating it alone drops the measured exponent by ~1.

**Fix and proof impact:**
- *Code-equation-only:* hoist invariant lookups (see F2) and tuple-share fst/snd of the same query (as `clean_up_sats` already does at `ooomon.ocaml:2597-2598`): constant-factor wins, zero proof risk.
- *Structural:* wrap obs in an abstype with a sorted/indexed carrier and binary-search code equations, the same trick already used for `tpset` in the Payoff export (see the tpset abstype precedent). Since obs is threaded through the operator state's type, a raw representation change re-opens operator proofs; the abstype route keeps the logical type identical and confines the work to new code equations plus the abstype invariant. Moderate effort, contained risk.

### F4. `covered`/`set_of`: fresh RBT rebuilt from the tpset list on every membership test

**Where:** `OOOMon/Base.thy:1089-1090` (`covered_def`), `OOOMon/Payoff.thy:1454` (`declare set_of.rep_eq [code]`); generated `ooomon.ocaml:2108`, `1889`, `1872-1884`, `484` (`Set_RBT`).
*(Dedups three verified findings.)*

**Pattern:** `covered t i = member i (set_of t)` where `set_of` converts the WHOLE sorted-distinct list carrier into a brand-new RBT (foldl insert) before one lookup, then discards it. Because `covered` is curried, even the partially applied `covered (dn 1)` inside `list_all` rebuilds per element. tpset has no removal function anywhere; K grows monotonically.

**Cost:** O(K log K) allocation-heavy work per single membership probe that the sorted list could answer in O(log K) by binary search. Sits inside since_ok's doubly nested sweeps (up to O(i^2) probes per candidate) and in `newly_joint_dn`, antijoin guards, and Prev/Next `special_ok`. Not a clean extra power but a superlinear multiplier plus most of the GC garbage; plausibly the drift from 3.5 toward 4 between the 1600- and 3068-event points.

**Fix and proof impact:** Replace the `set_of.rep_eq [code]` route with a direct `[code]` equation `covered t i ⟷ List.member (rep_tpset t) i` (or a binary search exploiting the sortedness invariant of the typedef). Pure code-equation fix, trivially provable, no operator proofs touched. Arguably the cheapest fix in the whole report.

### F5. TS-token whole-state sweep: `insert_time` x `qual_band` band materialization (independent parallel term)

**Where:** `OOOMon/Temporal.thy:368-385` (`insert_time`), `:340-351` (`split_on_opt_time_active`), `:358-366` (`update_sats_time`, `old_reach`, `remdups` emit), `:81-88` (`qual_band`/`qual_band_fut`), `:164-170` (`overlapping`); generated `ooomon.ocaml:4151-4172`, `2915-2931`, `~3003-3025`.
*(Dedups five verified findings: insert_time x2, split_on_opt_time_active, qual_band, overlapping.)*

**Pattern:** On every TS token, `insert_time` sweeps ALL (alpha, beta) pairs in the back index and calls `update_sats_time` on every stored Sats regardless of whether anything arrived for that key; no dirty tracking. Per active Sat it recomputes TWO `qual_band`s from scratch, before the `new_output` gate, and re-runs `compute_sat` per parked Seq. `qual_band` materializes the sat's whole tp span as a list, inserts every element into an RBT, filters with `tp_qualifies` (2-4 approximate_ts scans per element), then keeps only the two endpoints. The `new_output` guard itself calls `overlapping`, which materializes BOTH ranges as RBTs to do what is a 4-comparison min/max. Band width W is the alpha-run length, not the metric interval, so for the hot `log(u,b)` keys W = O(N). Duplicate suppression is `filter (∉ set old_reach) (remdups (out @ out' @ out''))`, all quadratic list products.

**Cost:** Per TS token, O(K pairs x #sats x W x |obs|) plus quadratic list products, with K growing toward the event count on the Wikimedia log (each distinct (u,b) is its own key, GC only on Cmp). An N^3-flavoured term running alongside F1 on every token; confirmed second-largest contributor.

**Fix and proof impact:**
- *Code-equation-only:* `qual_band_code` (`Payoff.thy:1790`) can be replaced by an endpoint-seeking equation (scan inward from the two band ends for the first/last qualifying tp instead of materializing and filtering the whole span), and `overlapping` by the O(1) min/max formula. Both are provable equation swaps; typical-case cost drops from O(W x N) to O(window x N).
- *Structural:* dirty-key tracking (only touch keys whose bands can move at this timestamp) requires state in `insert_time`'s callers, a definition change re-opening the Temporal-layer step lemmas.

### F6. Alpha path: `insert_alpha` replays the full per-key state, re-sorting pseq (insertion sort) per Sat

**Where:** `OOOMon/Temporal.thy:411-425` (`insert_alpha`), `:403-409` (`update_alpha_sats`), `:50-58` (`get_pseq`, `sort` at 53/56), `:46-48` (`collect_seq`, `acc @ [x]`); generated `ooomon.ocaml:4123`, sort as `foldr insort_key` at `2211`.

**Pattern:** Every alpha Val token (all 3068 events on this policy, since alpha = beta) does a linear `List.insert`, then for EVERY beta of the key maps `get_pseq` over EVERY active and parked Sat. `get_pseq` re-sorts the key's entire alpha history on every call; the generated sort is insertion sort and `List.insert` prepends, so in-order arrival gives descending input, the insort worst case: Theta(P^2) per call, worse than the survey's original P log P estimate. `collect_seq`'s `acc @ [x]` adds another quadratic accumulator. Then `update_sats_time` runs the full F5 sweep once more, per beta.

**Cost:** O(#betas x #sats x P^2) per single tuple plus a full-state rescan; explains part of the gap between the event-count (3068) and tp-count (515) scalings.

**Fix and proof impact:** Maintain pseq sorted (ordered insert instead of prepend) and drop the re-sort. The insert lives in the `insert_alpha` definition, so this is a definition change: shallow (the GC filters preserve order, and `get_pseq` already assumes nothing beyond the sort it performs), but it re-opens the insert_alpha/update_alpha_sats invariant lemmas. A code-equation half-measure (sort once per token, not per Sat, by hoisting `get_pseq`'s sort) is provable at the equation level and removes the #sats multiplier.

### F7. Valuation-keyed state as `fun_upd` closure chains and assoc lists with structural string equality

**Where:** generated `ooomon.ocaml:4123-4172`, `2103` (`fun_upd`), `964-966` (`map_of`), `3253-3267` (back_index linear finds), `806` (string-equality leaf); type at `Temporal.thy:28`.

**Pattern:** The per-valuation maps are function closures updated by `fun_upd` and flattened to assoc lists via `map_of (zip ...)` on TS/Cmp; every lookup is a linear scan whose per-hop cost is a full event_data tuple comparison ending in string equality. `back_index_add_beta`'s hit path rewrites the whole index per beta event. Flattening restores linear, never sub-linear, access.

**Cost:** O(events x live keys) string-tuple comparisons ~ N^2 with a large hidden constant, plus the F5 sweep being paid through these slow lookups.

**Fix and proof impact:** No cheap code-equation fix: the map type is a function type and the extraction is structural. A real fix means moving the state to `Mapping`/Containers hashing keyed on event_data, a type change through the operator state that re-opens essentially the whole Temporal/Since/Until proof stack. Recommend deferring; F1-F5 fixes shrink the number of lookups instead.

### F8. Cmp-token full-state GC: `clean_up_temporal` walks everything, with per-element approximate_ts

**Where:** `OOOMon/Temporal.thy:471` (walk), `:446-447` (`clean_up_pseq`, un-hoisted `approximate_ts f_tp` per element), `:427-444` (`clean_up_sats`); call site `Since.thy:10248`.

**Pattern:** Every Cmp token triggers an unconditional pass over all alpha keys, filtering full pseqs and Sats with fresh approximate_ts scans per element, then rebuilding back_index and both map layers from scratch. The loop-invariant `approximate_ts f_tp obs` is recomputed inside the filter lambda for every element.

**Cost:** O(K x (#sats + |pseq|) x |obs|) per Cmp token even when the frontier did not move; ~N^3 total over Theta(N) Cmp tokens, smaller constants than F1/F5.

**Fix and proof impact:** Hoisting `approximate_ts f_tp` is a pure `[code]` equation fix for `clean_up_pseq` (safe). A moved-frontier guard requires storing the previous frontier in operator state: definition change, re-opens proofs.

### F9. Progress recording: `insert_into_obsseq` full-list rebuild and `tps_insert_range` point-by-point insort

**Where:** `OOOMon/ObservationSequence.thy:400-422` / generated `ooomon.ocaml:2709` (obs rebuild via `rev`/`take`/`@` per TS, obs never pruned or merged, even fully in-order); `OOOMon/Base.thy:1071-1072` / generated `:2160-2166` (`tps_insert_range` = fold of per-point O(n) membership scan + O(n) insort, per channel per operator, worst case at the top of the list where watermarks always insert).

**Cost:** Two clean Theta(N^2) terms per temporal operator: whole-state copy per TS token, and O((hi-lo) x n) per Cmp claim just to record progress. Subdominant but the same anti-pattern class (no interval compression anywhere on the wire), and F9a's unshared copies feed F10.

**Fix and proof impact:** `tps_insert_range` merging a contiguous range with one list splice is a provable `[code]` equation (safe). The obs rebuild's tail-insert fast path (append without `rev`) is likewise equation-level. Interval-compressed representations for either are abstype-level work (see F3's note).

### F10. `comp_op` wire retains all state history through `fun_upd` closure chains (GC drag)

**Where:** `OOOMon/Correct.thy:31-37` (line 36 `ops(k := opk)`); generated `ooomon.ocaml:4048-4059`, `2103`.

**Pattern:** Each step re-binds children with `fun_upd`, whose closure captures the previous map, recursively: after S tokens the chain pins S generations of every child's state. Even in-operator "GC" (fun_upd to None) keeps the shadowed values live. Combined with F9's unshared list copies, up to O(N^2) permanently live heap for the OCaml major GC to trace repeatedly.

**Cost:** No extra operation count; superlinear wall-clock drag via GC pressure. A plausible contributor to the fractional exponent spread.

**Fix and proof impact:** Structural: `comp_op` is primcorec over a function-typed state, so replacing it with an explicit finite map re-opens the comp_op correctness proofs. Cheap mitigation with zero proof impact: increase the OCaml minor heap / adjust `space_overhead` in the driver. Real fix should wait until F1-F5 shrink allocations by orders of magnitude anyway.

---

## Findings that only bite on OTHER workloads (dormant in the measured SINCE run)

| Finding | Where | Why dormant / when it bites |
|---|---|---|
| `until_ok_code`: horizon-wide future scan, J0 = global max obs_end, not interval-clamped | `Payoff.thy:1696-1703`, generated `ooomon.ocaml:3431-3453` | Reproduces the full four-factor N^4 for UNTIL policies (the `frontend/until.pol` battery); identical fix menu to F1/F2, same code-equation-vs-definition trade-off. |
| `wm_until_op_code`: watermark recomputed from candidate 0 by a witness x history x obs-scan loop, despite proven monotonicity (`wm_until_op_mono`, Until.thy:334) | `Payoff.thy:1814-1822`, call sites `ooomon.ocaml:4261` (until, per Cmp), `3504/3530/~3540` (neg_until, per TS + 2x per Cmp) | T^2-T^3 per token on the Until/NegUntil watermark path. A monotone-restart `[code]` equation would need the previous watermark in state (definition change); a candidate-pool lower bound from the child hulls is equation-level. |
| `clean_up_pseq_fut_pos`: O((f_tp-n) x \|pseq\|) membership product per below-frontier element | `Until.thy:7056-7057`, code eq `Payoff.thy:1870-1872` | Pushes the Until family's GC a further factor above F8. Equation-level fix (sortedness-exploiting gap check). |

The Since-side findings F1-F5 all have exact Future twins (`newly_until`, `until_set`, `qual_band_fut`, `insert_time Future`), so every SINCE fix should be applied symmetrically.

---

## Fix priority summary

| Rank | Finding | Exponent factor removed | Fix locus | Proof risk |
|---|---|---|---|---|
| 1 | F4 covered RBT rebuild | superlinear multiplier (3.5 to 4 drift) | `[code]` eq only | none |
| 2 | F2 since_ok interval clamp + hoist | one factor of N | `[code]` eq only | none |
| 3 | F1 bounded-pool `newly_since` eq | ~one factor of N | `[code]` eq only | none |
| 4 | F5 qual_band endpoint eq + O(1) overlapping | W-to-window per band | `[code]` eq only | none |
| 5 | F9 range-merge `tps_insert_range` eq | N^2 term | `[code]` eq only | none |
| 6 | F3/F9 obs abstype with indexed lookup | innermost factor of N | abstype + code eqs | contained (tpset precedent) |
| 7 | F1 full incrementality; F5 dirty keys; F6 sorted pseq; F8 frontier guard | remaining factors | operator definitions | re-opens operator proofs |
| 8 | F7 map representation; F10 comp_op state | constants + GC | state types / primcorec | re-opens broad proof stack; defer |

The striking structural conclusion: the top five fixes are all pure `[code]`-equation replacements. Without touching a single operator definition or re-opening any of the 20 theories' invariant proofs, the reference monitor can plausibly drop from ~N^4 to ~N^2, which at 515 time-points is the difference between 41.9s and well under a second, while remaining byte-for-byte the same verified specification.


---

# Addendum: measured outcomes (2026-08-13, same 3068-event workload)

**The five ranked equation fixes were implemented exactly as specified** (covered
via List.member on the sorted carrier; interval-clamped + dead-anchor-short-circuited
since_ok; fused single-pass newly_since; endpoint-seeking qual_band/qual_band_fut;
smerge-based tps_insert_range) and proved against unchanged definitions; the full
build, the eval-certified examples, and all nine differential campaigns stay green,
with bit-identical verdict sets at every ladder size.

**Result: 41.9s -> 41.2s (~2%). The report's projection for these five was wrong.**
A sample profile of the running binary showed ~60% of samples inside `insort_key`
(plus the `ml_z_compare` it drives): the true dominator was F6's per-call insertion
re-sort in `get_pseq`, which this report ranked as definition-level and
under-weighted, while the F1/F2/F3 chain the fixes targeted was only a few percent
of wall clock. Two of the five (F2's clamp, F1's bounded pool) also cannot remove
whole factors at the pure-equation level: the dead-anchor test still pays one
obs scan per anchor, and a bounded pool needs caller context that `newly_since`'s
arguments do not carry. Lesson recorded: the audit verified its facts but modeled
the product; the profile measured it.

**The profile-driven sixth fix — a stable mergesort `[code]` equation for
`sort_key` (proved via `properties_for_sort_key`, placed in Export.thy) — is what
moved the needle:** 3068 events 41.9s -> 8.1s (5.2x), 1600 events 3.16s -> 1.10s,
effective exponent ~4.1 -> ~3.1. It is global (every sort call site), unconditional,
and touches no operator proof.

**Post-fix profile:** Zarith nat arithmetic ~40%, `approximate_ts`'s linear find
(F3) ~19%, the mergesort ~21%. No single dominator remains; the next asymptotic
step is the F3 obs-abstype (indexed lookup), and the next constant-level step is
the nat representation. The N^2 projection of the original fix table remains
unreached and should be considered definition-level work.


## F3 implemented (2026-08-13, later): the certified pointer walk

The abstype-as-stated was not implementable as described: `obs_seq` is a plain list
threaded through every operator state, so an invariant-carrying typedef would change
the state types and re-open the operator proofs. The delivered equivalent keeps the
logical type untouched: a per-call POINTER WALK (`obs_dead` / `approx_walk` /
`walk_scan`, Export.thy) that advances through the observation pieces in lockstep
with the scanned time-points and is UNCONDITIONALLY equal to the spec's per-query
`List.find` — deadness is definitional (a piece that can cover no time-point >= j),
not an invariant, so no wf certificate is needed and the equations hold for every
input. On top of it: `since_ok` takes all its anchor boxes from one walk
(`since_ok_code3`), and both band equations scan via `walk_scan` with the witness
box hoisted (`qual_band_code4`/`qual_band_fut_code4`, first/last hit in a single
pass). Two sort fast paths (`sort_key_fast`: already-sorted, strictly-descending)
complete the pass.

Measured (same 3068-event workload, verdicts bit-identical, 9/9 campaigns green):

| stage | 1600 ev | 3068 ev |
|---|---|---|
| baseline | 3.16s | 41.9s |
| + five audit fixes | 3.10s | 41.2s |
| + mergesort eq | 1.10s | 8.1s |
| + walk applied to since_ok only | 1.16s | 8.7s (null: the finds lived in the bands) |
| + walk-scan bands + sort fast paths | **0.70s** | **6.0s** |

Overall 6.9x, and the obs-scan (`find`/`inside_tp`) has vanished from the profile.
The endpoint profile is ~45% Zarith nat arithmetic and ~20% residual sort/list
plumbing: the surviving asymptotic term is since_ok's O(i) anchor loop x pool x
tokens (~N^3) in plain integer ops. Going below that needs either certified
dead-prefix skipping / pool bounding (state-carried certificates: definition-level)
or a native-integer nat representation (code-adaptation risk) — both out of
equation-level reach, as predicted by the corrected analysis above.
