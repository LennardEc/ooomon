# Plan: ranges and representations from TimelyMon in OOOMon

2026-10-02. Basis: OOOMon `ooomon_rework` at 17b943a (exported core last regenerated at 2dd161d;
only proof text changed since), TimelyMon `development` at 4c925599.

This is a proposal document. No theory, ROOT or generated file was changed. Every measurement
below comes from (1) a profile of the current exported binary and (2) hand-patched copies of the
generated `ooomon.ml` that emulate the code each proposed equation or twin would generate. Every
prototype was checked byte-identical (or, where stated, verdict-set and claim-sequence identical)
against the stock binary. The proofs themselves are not done. Evidence paths are in section 8.

---

## 1. Where the exported monitor spends its time

11 workloads (real Wikimedia slices, the live 200K slice with 5010 watermarks, the
Triangle/Linear/Negated_Triangle suites), sampled with `sample` and attributed with an
instrumented timing build. Scaling in time-points: temporal N^2.6 to N^3.3, relational N^1.3 to
N^1.7 (still rising).

| | structural cost | definitions | where it dominates |
|---|---|---|---|
| H1 | `nat` is `Nat of Z.t` (Code_Target_Nat); equality/order through type-class dictionaries and `caml_apply2` | Export.thy imports; every polymorphic `=`/`<` | 13 to 76% of self time in ALL 11 workloads |
| H2 | finite maps are `fun_upd` closure chains; nothing is ever freed | `bufs` (OpsCommon.thy:87-99), `clean_up_buffer(2)` (Base.thy:425-429, stored partially applied at Join.thy:28), `dn(k := ..)`, `comp_op ops(k := opk)` (Correct.thy:35), the alpha-beta mapping | 61 to 78% of tri/negtri/ajprev time; 1.27 GB RSS at 200K lines; comp_op alone retains 40 to 48% of RSS |
| H3 | completed sets are sorted point lists; `set_of` rebuilds an RBT per call | `tpset` (Base.thy:266), `covered` (Payoff.thy:1468), `tps_insert_range`, `hull_of`, `tps_holes` (NegTemporal.thy:5038), `newly_since/until`, `since_ok` | NEGSINCE 98%; Since with mid-stream claims 45 to 70%; Since[0,*] 68 to 98% (one EOF claim costs O(N^2 |dn|)) |
| H4 | the observation sequence is a list scanned by `List.find` | `approximate_ts` (ObservationSequence.thy:22), `insert_into_obsseq` (:300), the Export.thy walks | 15 to 32% of every temporal and Prev workload |
| H5 | every TS sweeps every (alpha, beta) pair; keys found by association-list search | `insert_time` (Temporal.thy:517-534), `back_index_all_beta` (:39), `clean_up_temporal` (:630) | `insert_time` 70 to 76% of Since/Until; `caml_string_equal` 22 to 24% |
| H6 | `pseq` re-sorted and re-collected with `acc @ [x]` per Sat per alpha | `get_pseq`/`collect_seq` (Temporal.thy:46-58) | ONCE-shaped formulas 55% (`Stdlib.(@)` 51.6% self) |
| H7 | per-token plumbing through `comp_op` and `steps` | Correct.thy:31-37, Base.thy:386 | 0 to 7.4% |

## 2. What TimelyMon does that OOOMon does not

TimelyMon's advantage is not a different algorithm. OOOMon already shares most of the
algorithmic shapes:

- the run-length observation encoding (Literal / gap Interval / trailing InfInterval) is the same
  (observation_sequence.rs:469-474 vs ObservationSequence.thy:8);
- the beta record `Sat lowest_tp highest_tp seq lowest_out highest_out` is TimelyMon's
  `PastSatA` (Temporal.thy:5 vs past_shared_types.rs);
- completion is already ranged on the OOOMon wire (`Cmp k lo hi`), and the AntiJoin already
  collects garbage by set membership, which TimelyMon has only on `tp-interval-timestamp`.

The difference is representation. TimelyMon carries every set of time-points as an interval
list: payload ranges (`Vec<TransmissionRange>`, types.rs:16-200), alpha runs
(`PartialSequence`), complement runs (`AntiPartialSequence`), dedup stores
(`SatisfactionSequence`), settled sets. Its keyed state lives in maps with explicit removal. Its
observation sequence is a chunked store with binary search. Its timestamp handling visits only
records the stamp can affect (relevant ranges, hot-key agenda). It specialises per interval
shape (0_b, a_b, 0_inf, a_inf). OOOMon carries the same information one time-point at a time,
in lists and closures, and rescans it per token.

## 3. Class a: code equations and data refinement only

No operator definition, invariant or proof changes. Each item is a set of unconditional `[code]`
equations (or a `code_datatype` over an abstract type) proved against unchanged definitions.
Invariant facts are used only through runtime certificates, the established `sort_key_fast`
pattern.

### S1. `tpset` carried as canonical maximal runs

*Mirrors* `Intervals`/`merge_and_sort_ranges` (types.rs:33-57), `PartialSequence`, SettledCut
(`tp-interval-timestamp` types.rs:1001-1160).

New theory `Runs.thy` with `typedef runs = {rs. canon_runs rs}`, half-open `(l,h)` pairs,
`l < h`, strictly separated (`h < l'`, so non-adjacent and therefore unique per set). Then
`TpsRuns :: runs => tpset` with `code_datatype TpsRuns` (the RBT_Set two-layer pattern). The
typedef block at Base.thy:258-382 stays character-identical, so the Progress manifest pair is
untouched. Code equations for `tps_empty`, `tps_insert`, `tps_insert_range`, `set_of`,
`covered`, `tps_min_uncovered`/`hull_of`, `tps_top`, `tps_holes`, `rget_anti_sequence(_fut)`,
`newly_special` (insert hoisted out of the candidate loop), and the joint claim composite
through `joint_runs` with `runs_set (joint_runs k lo hi dn) = newly_joint_dn k lo hi dn`.

Key lemmas: `runs_ins_correct: canon_runs rs ==> lo < hi ==> canon_runs (runs_ins lo hi rs) /\
runs_set (runs_ins lo hi rs) = runs_set rs Un {lo..<hi}` (the merge recurses on the widened run,
which is what absorbs EVERY overlapping or adjacent run; TimelyMon's one-predecessor
`merge_left` is the counterexample to avoid), `runs_hull_eq`, `runs_top_eq`, `runs_holes_eq`,
`runs_next_unc_eq`, `runs_prev_unc_eq`. Remove the old abstract equations (Payoff.thy:1453-1457,
1468-1470, 1535-1559) and check with `code_thms` that no `Rep_tpset`/`Abs_tpset` equation is
reachable.

Also land here: T3(e)(f) (`rneg_comp_res_eq` as code, `get_anti_sequence` as a fold instead of
a Containers set build).

Establishes: one cell per maximal run; `covered` O(R), `hull_of` O(1), a claim O(R + L);
coalescing of the prefix into one run IS the garbage collection of the carrier, with `set_of`
preserved exactly.
Evidence: exhaustive set-reference test (all 512 subsets of [0,9) x every range, 0 failures;
360,448 anti-run cases, 0 failures); byte-identical on 112 out-of-order runs and 9 real ones.

### M1. No closure chains over finite index types

*Mirrors* TimelyMon's in-place operator state (no per-event copy of a child map).

`tab_upd f k y = f(k := y)` at `'k::enum` with
`[code] tab_upd f k y = (let xs = map (%j. if j = k then y else f j) Enum.enum in (%j. xs ! index Enum.enum j))`
and `[code_unfold] (f :: 'k::enum => 'b)(k := y) = tab_upd f k y`. It fires on `dn :: 2 => tpset`,
the outer level of `bufs`, and `comp_op`'s child map. Plus:
`[code] clean_up_buffer buf f = (%j. if j < f then None else buf j)` (from
`clean_up_buffer_Some_alt`/`_None_alt`, Base.thy:431-437), eager `clean_up_buffer2`, one-layer
`buf_clear_range`, and ONE merged `build_code` lemma that let-binds the `attrs` closures
(EndToEnd.thy:52-99, `build.simps [code del]`).

Establishes: every enum-domain slot is a depth-1 tabulation; no earlier generation of a child
operator or of `dn` is reachable. The floor GC adds one guard per claim instead of `frontier`
layers.

### S2, S3, S4, S6. Completion as run queries over a local candidate pool

*Mirrors* `PartialSequence::has_gap` (partial_sequence.rs:264-300), SettledCut `bound_from`,
`safe_cut_off` (future_shared_functionalities.rs:111-139), and TimelyMon's general rule of
touching only affected state. TimelyMon has no counterpart of OOOMon's derived completion
claim; this is where OOOMon's set-valued completion has to be made incremental by a lemma.

- **S2** `last_unc_le t i` / `first_unc_ge t i` (one run query each).
  `window_since: (ALL k : {j<..i}. covered t k) <-> last_unc_le t i <= j` and the Until mirror,
  both hypothesis-free (the 0 default is a clip, not a predicate). `since_ok`/`until_ok` code
  equations test the window with one comparison per anchor. The Until horizon box is hoisted
  per token (`until_ok_hb`), so a horizon rejection costs O(1).
- **S3** Locality: `since_ok_agree_below`, `since_ok_dead_prefix`, `until_ok_agree_above`,
  `until_ok_dead_suffix`. `newly_since`/`newly_until` are computed from the changed region
  (symmetric difference of both channel sets, plus the obs pieces that differ after stripping
  the common prefix AND suffix) and its window reach, never from all of
  `set_of (dn' 1) Un set_of (dn' 2)`. Fold in the joint-hull floor (old O2a): anchors below
  `min (hull_of (dn 1)) (hull_of (dn 2))` are complete in both states. The deliberate rejection
  of a stored announced set (Since.thy:7524-7531) stands: a stored set would not shrink the pool.
- **S4** `wm_until_op` closed form: `(ALL l < m. enat (f l) <= x) <-> m = 0 \/ enat (fold max
  (map f [0..<m]) 0) <= x`, and a find-walk stopping at the first witness. O(w m S) to O(m + w + S).
- **S6** Under a runtime `wf_obs_seq` certificate (`obs_wf_iff`), the live anchors of a
  candidate form one interval (`live_convex`, from `approximate_ts_mono_wf`), so completion is
  run containment. The certificate-failing branch is S3's equation.

Establishes: the window conjunct of completion is one run query per anchor, and a token
re-examines only anchors whose window reaches what it changed.
Evidence: e_since_wm 23.82 to 8.29 s with S1-S4 alone (exponent 3.17 to 2.16); NEGSINCE 35.98
to 5.41 s; `until` synthetic 21.57 to 0.14 s after S4.

### O1. Certified observation view

*Mirrors* `locate_find`/`locate_bin`, `associated_interval_ts_exact`
(observation_sequence.rs:730-764, 1256-1315).

`ObsView.thy`: a balanced `obs_tree` built once per entry call, `wf_obs_seq_code` as the
certificate, and `ov_box`, `ov_qual_band(_fut)`, `live_cut`, `ov_wm` as partition-point
searches. The key lemmas are unconditional by case split on the certificate:
`ov_box (obs_view obs) j = approximate_ts j obs`,
`ov_qual_band I (obs_view obs) j r = qual_band I obs j r`. The uncertified branch keeps today's
walks and `Code.abort` fences. The TS, Val and Cmp branches bind the view once per token (the
Val-path helpers `insert_beta`, `compute_sat`, `insert_neg_beta(_fut)`, `compute_neg_sat` take
the view, otherwise the build runs per cell).

Establishes: box lookup and both qualification bands are O(log S) after one O(S) build per
token. The O(S) floor per token remains until O3.

### T1, T2, T4. Temporal list plumbing

*Mirrors* `get_seq_suffix`/`get_seq_prefix` run lookups, binary-searched neighbour merges,
per-shape variants (past_since/overlap_free_partial_sequence.rs:79-113, variant_0_inf.rs).

- **T1** `get_pseq` is a function of the +1 chains of `sort pseq`, for every list INCLUDING
  lists with duplicates (`chains_reach_past`, Future form stated subtracted). One chain table per
  alpha token instead of a sort per Sat per Seq; `collect_seq` without append; the passive closed
  form; `clean_up_pseq_fut_pos` as one threshold filter. Needs a linear sortedness test inside
  `sort_key_fast` (today's `sorted_wrt` compiles quadratic).
- **T2** Band tests instead of `old_reach` and `List.union`; seen-set `remdups`; reversed
  accumulators; snoc insertion. Exact list equality (lemma 2 under `distinct acc`).
- **T4** Shape dispatch on the interval parameter only: at `[0,inf)` both bands are O(1) and
  read no observation (`qual_band_0_inf`); at `right I = inf` the Past GC is the identity; for
  other shapes, a forward find for the lower end and a backward find for the upper end.

Establishes: H6 is no longer quadratic; Sats work is linear in touched records.
Evidence: f_once 27.5 to 3.8 s in the composite; 55,987-list exhaustive test for T1, 0 mismatches.

### N2, N3, N6. Scalars and tuples without dictionaries

*Mirrors* Rust monomorphisation; attribute layouts computed once at dataflow construction
(`common_bound_variables`, `get_var_indices`).

- **N2** Monomorphic `member_nat`, `fun_upd_nat`, `map_of_nat`, `index_nat`, `min/max_nat`,
  `sort_key_nat` (with the linear sortedness test), each proved equal to the generic constant and
  installed by a type-instantiated `[code_unfold]`; plus `compare_tuple` for event_data lists.
  Drop N2's `fun_upd_ch` (M1 already rewrites that redex).
- **N3** `[code_unfold] (2 :: 2) = 0`; attrs let-bound in `build_code`; `perm_tuple` hoisted out
  of `Op (%ev. ..)` in the temporal operators by a Let lemma.
- **N6** `comparator_event_data.simps [code del]` plus a direct `[code]` lemma. String interning
  was examined and rejected: physical equality is unsound, an interned literal type changes the
  trust base, and frontend sharing gives no measurable gain.

### Milestone 1 measured

S1 + S2-S4 + M1 + T1 + N2 + O1 composed on one copy, applied in that order (N3(1) not separately
measurable). Output byte-identical to stock on all 11 workloads; five re-run independently today
with the same result.

| workload | stock s / MB | milestone 1 s / MB |
|---|---|---|
| Since[0,10], 21K lines | 8.56 / 18.8 | 5.07 / 9.1 |
| Until[0,10], 21K | 11.62 / 19.6 | 6.38 / 9.5 |
| NegSince[0,10], 16K | 36.94 / 19.2 | 3.46 / 12.1 |
| AntiJoin over Prev, live 200K | 20.25 / 1253.8 | 9.10 / 82.0 |
| Triangle 250K | 4.19 / 241.4 | 2.25 / 56.9 |
| Linear 100K | 10.96 / 216.1 | 11.42 / 99.6 |
| Negated triangle 250K | 2.89 / 250.0 | 2.32 / 72.9 |
| Since, mid-stream watermarks, 25K | 23.82 / 26.9 | 4.11 / 9.8 |
| Since, one point claim per tp, 21K | 54.12 / 33.1 | 13.47 / 12.1 |
| SINCE (EQ 0 0) [0,*], 16K | 27.52 / 15.3 | 3.77 / 7.2 |
| Since[0,*], 21K | 27.33 / 21.0 | 5.20 / 8.9 |

What remains after it (samples of the composite): tuple equality in `back_index`/`map_of`
(80 to 84% of self time in Since, H5); the tp-level `bufs` chain and the `join_tuple` sweep in
Linear (84%, H2); 57 to 100 MB of tp-level closure retention in the relational workloads; the
O(S) per-token view build and list insertion (H4).

### N1. Native `nat` (a trusted-printing decision, not class a)

*Mirrors* `usize` time-points.

`Code_Target_Nat_Native.thy`, `code_printing` only (Native_Word precedent), printing `nat` as
OCaml `int` with checked `add`/`mul` raising `Overflow`; `integer` (event data) stays Zarith.
Include `divmod_nat`; drop the `?` at Export.thy:490 so incomplete printing is a hard error.
This extends the trusted code base by 13 printed constants with the obligation "agrees with HOL
nat on [0, 2^62), fail-stop beyond". Measured on its own: 6 to 37% faster across all 11 workloads
(Since[0,*] 10.64 to 6.67 s), byte-identical on the 11 workloads and a 504-pair battery.

## 4. Class a2: implementation twins proved equal by `op.coinduct`

The slots these touch are function-typed (`tp => _ option`, the alpha-beta mapping) or plain
lists inside a type synonym (`pseq`, `obs_seq`, `pend`). Isabelle refines only constants and
abstract types, so no code equation can change their representation. The route that re-opens
nothing: a primcorec twin over the new representation, a bisimulation proved by `op.coinduct`
(available from the codatatype, Base.thy:384; no coinduction exists yet in either session), and a
`build_code` clause that builds the twin. `monitor_correct_build` and every capstone then hold of
the exported program unchanged.

Rule: ONE implementation theory per operator (e.g. `UnionImpl.thy` beside `Union.thy`) with ONE
twin whose relation is the conjunction of all representation relations for that operator. Build
it as a chain of op equalities if needed; op equality is transitive.

### Relational twin (M2 + N4 + N5)

*Mirrors* the union/join/anti-join stashes with `retain` (relational_operators.rs:96-151,
297-345), the nested shared-key stash (`insert_into_nested_stash` :1039,
`join_with_stash` :1184), `split_keys`/`reorder_attributes`.

- tp-keyed RBT maps with real deletion (`drop_below` by an in-order walk below `m`,
  `lookup_drop_below: RBT.lookup (drop_below m t) = clean_up_buffer (RBT.lookup t) m`);
  relation `ALL i. set_at (RBT.lookup M) i = set_at X i`, valid for illegal streams too.
- per-operator attribute plans: `out_ix` for temporal outputs, a join plan (`jwalk`, proved
  equal to `join_tuple` under the two length guards), Pred/FilterEq/ExtendEq compiled once.
- each per-tp join/anti-join entry indexed by the shared-key projection; abstraction
  `abs_jent e = map snd (merge_desc_seq ..)` keeps the original list order exactly. AntiJoin
  release iterates seq-ordered buckets.

The tp-major layout is kept deliberately: a claim names the dead time-points, so a tp-keyed
RBT drops them in O(#dropped). Tuple-major interval stores pay off only together with the
ranged wire (section 6).

Evidence: Triangle 250K 4.35 s / 241 MB to 1.19 s / 6.4 MB (linear); AntiJoin over Prev 200K
22.5 s / 1272.6 MB to 7.88 s / 10.7 MB; with the key index, Linear 100K 15.16 to 0.84 s
(exponent 1.40 to 1.07).

### Temporal twin (M3 + T5 + O3 + N4 `out_ix`)

*Mirrors* `alphas: HashMap<Vec<Constant>, ..>` plus `key_index` (past_operators.rs:165-182),
`PartialSequence` alpha runs, the chunked observation store with O(1) tail insert.

- `'a tcells`: one insertion-ordered keyed map whose consistency with `back_index` is a TYPE
  invariant (same alpha keys; each beta list equals its inner key set; no duplicates).
  Iteration follows the stored order, so outputs are produced in exactly the original order.
  Specialise keys to `event_data list`.
- `pseq` as a canonical run list `ivs`; `get_pseq_ivs_eq: distinct ps ==> set ps = ivs_set r
  ==> get_pseq mode tp ps = get_pseq_ivs mode tp r`. Memory per alpha key O(#runs). T1's chain
  table becomes dead code and is removed.
- `obsx`: `XRaw obs_seq | XTree obs_rbt obs` (cached sentinel), invariant
  `rbt_sorted /\ keys_consistent /\ wf_obs_seq (rbt_values t @ [s])`, re-certified on the next
  valid TS; `list_of (ox_insert tp ts x) = insert_into_obsseq tp ts (list_of x)` unconditionally.
  Insertion O(log S); the per-token view build of O1 becomes O(1).
- due index and key index (C9 below) live inside `tcells`.

### Prev/Next pending buffer (U2)

`pend @ [(v,tp)]` is O(P) per Val, and every TS and Cmp re-tests all of `pend`
(PrevNext.thy:477-491). Twin `special_op_p`: an RBT `tp => (seq x 'a list) list` plus a counter,
relation `pend = map snd (sort_by_seq (concat entries))`; fired entries leave in seq order; a Cmp
deletes the `tgt` preimage of the new runs of `dnc'` (exact because `special_ok` depends only on
`covered dnc' (tgt tp)`).

## 5. Class b: definition changes with localised re-proofs

Each of these must land BEFORE the twin of the same operator, otherwise the twin is transcribed
twice.

### M4. Set-shaped GC for Union, Join, Exists

*Mirrors* the settled-SET release (`tp-interval-timestamp` anti_satisfaction_sequence.rs:440-513)
and OOOMon's own AntiJoin discipline (AntiJoin.thy:75-80, invariant :975-977).

Union clears exactly `newly_joint_dn` (via `joint_runs`), Exists clears exactly `[lo,hi)` and
drops `dnc`, Join clears the partner channel's `[lo,hi)` on a claim and does not store a tuple
at a point its partner already covers (`skip_store`, only with S1's run-list `covered`).
`hull_of` leaves Join entirely. Re-opens `wf_union`/`wf_join`/`wf_exists` (last conjuncts
become non-membership in the completed set instead of a hull bound) and their verdict, announced,
legal, step_ok and state lemmas; `step_correct` cases rwf_Exists/rwf_Union/rwf_Join; EndToEnd.thy
:319-334.

Establishes: retained relational state equals the undecided points; a permanent straggler pins
nothing. Evidence: permanent straggler at tp 0, N = 32000, four-operator nesting 28.5 MB to 5.4 MB.

### S5. Maximal-run claims

*Mirrors* `merge_and_sort_ranges`. `joint_claim joint lo hi = claim_runs joint`, one `oCmp` per
maximal run (today a gapped delta splits into one claim per point, and a SHIFTED contiguous delta
from Next is split too). Re-opens exactly six lemmas that unfold `joint_claim_def`
(Spec.thy:521-537, OpsCommon.thy:77-78, 643-660, TemporalCommon.thy:70-71, AntiJoin.thy:219-221,
PrevNext.thy:595-597) plus the Spec.thy:505-510 text; no invariant, step_ok or capstone.
Establishes the minimal claim batch per delta. Changes bytes on the wire, so it lands after the
byte-identity baselines are taken. Evidence: NEXT[0,5] live slice 199 to 49 claim tokens.

### Temporal package (one re-proof pass)

Land these as ONE package so each re-opened step lemma is re-proved once:

- **Parked-settled invariant** (shared by O4 and T6): every parked Seq is a `compute_sat`
  fixpoint for the current obs, with `beta_tp <= sequence` (Past). One conjunct of
  `wf_since`/`wf_until`/`wf_NegSince`/`wf_NegUntil`.
- **O4 change-span selector.** `ins_span_frame` (unconditional): outside the span of the piece
  `insert_into_obsseq` replaced, `find (inside_tp k)` is unchanged. A TS equals its restriction
  to records whose dependency span meets that span. *Mirrors* `relevant_sats_a`, `band_reject`.
  Evidence: on Wikimedia 0 of 373,794 cell visits are touched; `qual_band` calls 2.0M to 183K.
- **O5 received-verdict skip.** Stage 0: `rmax` slot; stage 1: `rcv :: tpset` (on S1) pruned at
  the joint floor; a TS whose span holds no received verdict is a no-op. Stage 2: key index on
  dependency hulls (`key_index` mirror). Evidence: every TS skipped on Wikimedia; Since 21K 9.99 to
  2.36 s with O1.
- **T6** alpha arrival touches only records whose reach changes; `[0,inf)` TS skips `insert_time`.
- **M5 run-break death** for Past records (new constants used only by `since_op`, e.g.
  `clean_up_temporal_rb`; `clean_up_temporal` itself unchanged, otherwise NegSince re-opens
  wholesale). *Mirrors* due_clean.rs:10-14: under an unbounded window a beta dies when its alpha
  run breaks. Today `live_tp` is constantly true at `right I = inf` (Temporal.thy:164-166), so
  Since[a,inf) retains every record forever. Evidence: live 25K Since[0,*] final state 1147 keys /
  8122 records to 1 key / 1 record.
- **M6 due gate** for `clean_up_temporal`: visit only keys whose earliest record can have died
  (lower-bound index, exact equality with the full sweep). Future is a2 on top of M3; Past is b.

### U1. Observation-sequence GC

`wf_obs_seq` pins the head at 0 (ObservationSequence.thy:79), so OOOMon has no obs GC. The
first design (cut at `min (m-1) (live_cut ..)`) was REFUTED: active Sats read boxes at
`lowest_tp` below that cut. Corrected cut:
`c = min (m-1) (min (live_cut I obs (m-1)) (rec_floor mode sats))`, `rec_floor` = minimum
`lowest_tp`/`beta_tp` (Past) or `seq`/`sequence` (Future), computed inside the existing
clean-up pass. `obs_cut` drops only whole Literal pieces below `c` (a clip). Lands after the
temporal package, whose invariant makes `rec_floor` sufficient. A long merged Sat still pins the
cut at its `lowest_tp`; full effect needs Sat clipping on Cmp (re-opens `wf_Sat`).

## 6. Class c: ranges on the wire

### W1-W8. Ranged tokens through an expansion simulation

*Mirrors* `TransmissionType = (Valuation, Vec<TransmissionRange>)`, range leaves
(dataflow_constructor.rs:184-231), relational operators on interval stores, the anti-join split.

`rinput = RVal k lo hi v | RTS tp ts | RCmp k lo hi`, `routput = oValR lo hi v | oCmpR lo hi`,
ONE half-open data constructor (TimelyMon's `Single(5) != Multiple(5,5)` hazard cannot arise),
legality = the freshness condition `Cmp` already has. Expansion `xin`/`xout`. Two proof routes,
modelled on the Progress gcsim erasure chain (ClaimGeneric.thy):

- **Route L (list-exact).** `radapt_steps: xouts (fst (steps (radapt op) ts)) = fst (steps op
  (xins ts))`; `xouts (rle os) = os`. Every capstone holds verbatim for the ranged network with
  `rvals` in place of the verdict set; the default frontend output is provably the stock bytes.
  Native leaves and relays: Equality emits one range per heard-of advance (`xouts (req_batch ..)
  = eq_batch ..` because `eq_batch` has at most one witness); FilterEq/ExtendEq evaluate once
  per range; Union/Exists dedup as an interval difference that returns the ascending delta.
- **Route S (segment equivalence).** Needed for join by range intersection and the anti-join
  split, whose tuple-major output order differs from any pointwise schedule. `seg_eq` = same
  verdict set between consecutive claims and the same claim sequence (plain batch set equality is
  NOT enough: a verdict moved past its covering claim breaks `valid_outputs`).
  `valid_outputs_seg_eq`, `step_ok_seg_eq`. Requires extracting one contract lemma per operator
  from the cases of `step_correct` and deriving `step_correct` from them (re-opens Correct.thy
  proof text, not statements). Join: intersection over a key-indexed tuple-keyed store;
  AntiJoin: an alpha range is split ONCE against the completed set of the negated side (the set
  generalisation of TimelyMon's scalar split at frontier-1), released through an interval-overlap
  index over parked runs.
- Temporal operators expand beta ranges inside the adapter; that is inherent (each beta tp
  anchors its own window, as in TimelyMon), and they emit runs. Prev/Next over `[0,inf)` shift a
  range in O(1).
- Frontend: default expanded printing (byte-identical on route L), `-ranges` printing `@A-B`,
  `-format-out timelymon` printing `(args): Time point(s) A-B` for TimelyMon.py/tm_canon.py.
  Route-S networks are compared by verdict set and claim sequence.

Evidence: output lines 8816 to 467 (AntiJoin over Once), 79,467 to 587 (block-reversed
Equality); anti-join with per-tp watermarks N = 8000, 5.27 s / 1383 MB to 0.02 s / 5.6 MB.

### T8. Once and Eventually as constructors (Route A)

`tra` gains `Once I b | Eventually I b`; `mfotl_of_tra (Once I b) = Since TT I (mfotl_of_tra b)`
(TT is closed and safe in MFODL Formula.thy:108-109, 606-622). Spec bridge:
`ooomon pi v i (Once I b) = ooomon pi v i (Since (Equality c c) I b)` and the same for
`compl_set`. The operator is proved by batch simulation against `since_op` with an Equality
child, reusing every Since/Until lemma; alpha state becomes O(1). Today MonitoringFace rewrites
`ONCE[I] p` to `(SINCE (EQ 0 0) I p)`, which feeds one alpha token per heard time-point through
`insert_alpha`. A genuinely alpha-free operator (Route B) is a separate constructor with its own
`compl_set` and completeness case.

## 7. Order, constraints, and what is not ported

### Landing order, by what each step establishes

1. N3(1), N2 (without `fun_upd_ch`, with `compare_tuple`), N6: every hot comparison is a direct
   monomorphic call.
2. M1 with the single merged `build_code`: enum-domain slots are depth-1, old generations
   unreachable.
3. S1 (`Runs.thy`) with T3(e)(f): the completed set is its maximal runs; everything after
   becomes a run operation.
4. Linear sortedness in `sort_key_fast`, then T1, T2, T4(a)(b)(e) with the generic finds.
5. O1: the `wf_obs_seq` runtime certificate, which turns S6's convexity into an unconditional
   equation.
6. S2, S4 under `ov_wm`, S3 (with the hull floor), S6. *End of milestone 1 (section 3 table).*
7. N1, whenever the trust-base decision is taken.
8. M4.
9. Relational twin (M2 + N4 + N5), transcribed from the M4 bodies.
10. Temporal package (parked-settled, O4, O5, T6, M5, M6 Past).
11. Temporal twin (M3 + T5 + O3 + `out_ix` + key and due indexes), transcribed from step 10.
12. S5, after the byte-identity baselines.
13. U1 obs GC, U2 Prev/Next twin.
14. Wire: contract extraction (W4), then W1/W2/W8 (route L), then route-S twins (Join, AntiJoin
    transcribed from M4), T7 run-valued internal outputs, T8 Route A.

Two further class-a items close residual gaps: **U3** a certificate-guarded single ascending
merge for `apply_updates_list` (O(U A) reinsertion today), and **U4** a run-level `since_set` by
window dilation of the holes (under the S6 certificate `A(i)`, `B(i)` are monotone), which
decides the unbounded-window pool in O(R1 + R2 + #pieces) instead of enumerating every covered
point above an open hole.

### Constraints between proposals

- **One run type.** S1's `runs`, T5's `ivs` and the wire's `ivs` share the same canonicity; one
  typedef in `Runs.thy`. T3(a)-(d) pattern on `Rep_tpset` and cannot coexist with S1; S1's run
  equations replace them.
- **One code equation per constant.** `since_ok` had five candidates and `newly_since` three
  across the themes; merge into one equation each (S2/S6 for `since_ok`, S3 with the hull floor for
  `newly_since`, S4 as the list branch of `ov_wm`).
- **One `build` code equation**, growing clause by clause (M1, N3, M2, N5, O3, T5, M3 all restate
  `build`).
- **M1 vs N2**: both rewrite `fun_upd` at domain 2; keep M1's.
- **Joint claim composite**: M4's restated Union body breaks S1's `[code_unfold]` match on
  `joint_claim (newly_joint_dn ..)`; use `joint_runs` in both the claim and `clear_set`.
- **O1 inside twins**: twin helpers transcribe the originals, so O1's entry equations stop firing
  inside them; the twin binds the view once per token and calls the `_v` helpers.
- **Index vs skip**: key and due indexes are functions of state and live in `tcells` (a2); the
  SKIP needs the parked-settled invariant and belongs in the reference definition (b).

### Not ported, and why

- Scalar watermark machinery, covering stamps, owed capability sets (`downgrade_owed`,
  `cover_target`): OOOMon's announcement is a pure function of `(dn, obs)` by design; S3 proves
  the locality that makes it incremental.
- Clamp-cover relabelling of claims: the completion conjunct of `step_ok` is an EQUALITY
  (Spec.thy:495); a widened claim is a soundness violation.
- Statistics-triggered or paced clean-up (`relational_state_cleaner.rs`, rel_due.rs pacing):
  claims name the dead points exactly; pacing would force superset invariants into every GC lemma.
- Mutable hash maps and memo caches: HOL code is persistent and an `op` may be stepped twice;
  persistent RBTs at O(log n) instead.
- `compress_updates`: it is the source of the ONCE[0,b] out-of-order verdict loss.
- `PartialSequence::merge_left`: it absorbs only one predecessor (inserting [0,9] over
  {1,3,5,7,9} leaves `[1, [0,9]]`); S1's insertion must absorb every touching run.
- Fused join/anti-join with lazy ONCE sides: needs range facts and a fused spec, breaks per-operator
  contracts.
- Worker routing and time partitioning: OOOMon has no workers.
- String interning: see N6.

## 8. Evidence index

All under the session scratchpad
`/private/tmp/claude-501/-Users-krq770-CLionProjects-timelymon-data-Debug-Wikimedia/9dd0a6f0-faba-4190-9694-8a9291985c7e/scratchpad/`:

- `map/`: profile (`profile.json`) and the TimelyMon/OOOMon mapping catalogues;
  `prof/` workload matrix, data, timing and sampling scripts.
- `design/theme_{S,M,O,T,W,N}.json`: every proposal with its adversarial review;
  `design/critic.md`: cross-theme conflicts, coverage, landing order.
- `th_sets/`, `th_maps/`, `th_obs/`, `th_temporal/`, `th_wire/`, `th_scalars/`: per-theme
  prototypes and exhaustive set-reference tests (the reviewers' re-runs are in the matching
  `*_verify/` directories).
- `th_critic/c2/p1/ooomon`: the milestone-1 composite; `recheck/`: today's independent re-run.
