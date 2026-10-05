# Cross-session manifest: OOOMon vs Progress

The two sessions do not import each other. Several definitions are therefore **transcribed**
across the boundary rather than shared. Transcription is a deliberate choice (it keeps each
session's dependency graph and rebuild cost independent), but nothing in the build catches
divergence, so the known state is recorded here.

Audited 2026-09-14. Re-check when either side of a pair is edited.

## A. Character-identical pairs (must stay identical)

| Item | OOOMon | Progress |
|---|---|---|
| `ObservationSequence.thy` | whole file, 895 lines | whole file; identical after the 2026-09-14 removal of five dead declarations |
| `tpset` block (typedef, `set_of`, `tps_insert`, `min_unc`, `tps_min_uncovered`) | `Base.thy:258-382` | `RefinedCore.thy:898-1012` |
| `all_gaps` + `all_gaps_weak_cong` (replaced `ifail` / `ufail`, 2026-10-05) | `Spec.thy:37,47` | `RefinedCore.thy:608,613` (modulo `lower`/`upper` -> `rlower`/`rupper`) |
| `compl_set` | `Spec.thy:86` | `Ch2Probe.thy:22` (modulo `dset`->`cdset`, guards read through `rt_of_ctrace`) |

The failure guard formerly called `ifail π i j I` is `all_gaps π i j (λd. ¬ mem d I)`; the
former `ufail π i j I` is the same test with the time-points swapped, `all_gaps π j i (λd. ¬ mem d I)`.
The lemma kits around `all_gaps` differ, as the ones around `ifail`/`ufail` did: OOOMon has `all_gaps_mono` (along
`extends`), `all_gaps_frozen`, `all_gaps_dated` and `all_gaps_neg_False`; Progress has
`all_gaps_rextends` and `all_gaps_self`. Both sides have `all_gaps_rembed`.

`associated_time_points` (`ObservationSequence.thy`) is **unused in Progress but live in OOOMon**
(`Temporal.thy:69`). It is retained on both sides on purpose. Do not remove it as dead code.

## B. Allowed differences (deliberate, do NOT resync)

1. **`finite_set_of [simp]`** exists in OOOMon (`Base.thy:278`) and not in Progress. Harmless:
   Progress never uses `set_of` under `finite`/`Max`/`Min`/`card`. Adding it would widen a simp
   rule across the whole session for no gain.
2. **`UNION_empty`** named two different lemmas. OOOMon (`Union.thy:14`) has the two-equation
   version plus `UNION_union[simp]`; Progress had a strictly weaker one-equation version plus
   `UNION_insert_left[simp]`. The sessions run intentionally different accumulator kits,
   union-shaped and insert-shaped. Progress's is now `UNION_empty_both` to remove the collision.
   Do not import OOOMon's equations into Progress's insert-shaped simp set.
3. **`'a rtrace` is two different types.** OOOMon (`Base.thy:1274`) settles whole time-points
   (`dset :: nat set`); Progress (`RefinedCore.thy:24`) settles event pairs
   (`st :: ('a * nat) set`). The faithful copy of OOOMon's type in Progress is **`ctrace`**
   (`RefinedCore.thy:1019`). `rlength`, `r-Gamma`, `r-tau`, `rempty`, `r-Gamma_rempty`,
   `r-tau_rempty` exist on BOTH sides with near-identical bodies at DIFFERENT types. A
   name-based checker pairs these and learns nothing; pair by type, or skip them.
4. **Observation-sequence toolkit** (`Progress/ObsToolkit.thy`) predates OOOMon commit
   `f7102fc`, which rewrote 244 lines of `Temporal.thy`. Four known divergences: the
   `tp_qualifies` disjunct; the `tp_qualifies_contig` hypotheses; the `approximation_subsume`
   hypotheses; and the window characterisation (`OOOMon/PrevNext.thy:85` vs
   `Progress/TemporalRefined.thy:532`). Resyncing would falsify `TemporalRefined`.
5. **`FILTER` / `cond_eq`** differ between the sessions by design.

## C. What is actually tied by a theorem

Only the spec layer. `Progress/Ch2Probe.thy:78` proves
`tp_coherent (rt_of_ctrace pi) (compl_set pi)`, which exercises `compl_set` and, through
`nreach_past`/`nreach`, `all_gaps`. Drift in those would surface as a broken proof.

Nothing ties the observation-sequence layer: Progress re-declares `tp_qualifies`, `obs_cover`
and `approximate_ts` with no theorem relating them to OOOMon's. That is the gap a checker
would close.
