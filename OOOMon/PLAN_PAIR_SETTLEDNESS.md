# Pair settledness in OOOMon: the required changes

Investigation of the OOOMonitor session at `17b943a` (`ooomon_rework` = `main`), 2026-10-02.
Read-only. Twelve subsystem readers mapped every site, nine adversarial verifiers each tried to
refute one load-bearing claim, and one completeness critic checked coverage and spot-checked
about 120 citations. Every statement below either survived verification or is the verifier's
corrected form. Line numbers refer to `17b943a`.

This is the "pair-set-claims track" that `PLAN_WINDOW_COMPLETION.md:86` defers ("Per-valuation
completion is the pair-set-claims track, a different campaign").

## 0. Summary

- **Today.** Time-point decidedness is a `nat set` at three layers. The trace has `dset`, each
  node has `compl_set π φ`, and the wire has `Cmp k lo hi` / `oCmp lo hi` with `tpset`
  done-carriers.
- **Target.** Each node gets a settled family of (valuation, time-point) pairs, `dec₀`. On the
  wire this is a family of (tuple, time-point) pairs. `dec₀` generalises `compl_set` clause by
  clause.
- **Instance theorem.** On traces whose claims are whole time-point slices, `dec₀` equals the
  lift of today's `compl_set` at every constructor except Equality. So on Equality-free formulas
  the pair monitor reproduces today's monitor exactly.
- **Where per-valuation verdicts appear.** They come from per-fact claims at the input. They
  surface at the three gates `ooomon` reads: AntiJoin, NegSince and NegUntil.
- **Untouched.** If the GC floor stays a scalar, Since PART I, Until PART I and `Temporal.thy`
  (together with `NegTemporal.thy:1-4434`, 29,606 lines) need no change. NegTemporal PART I-III
  stays unchanged only on the condition given in section 5.
- **Size.** About 11k to 21k of OOOMon's 68k theory lines are touched. On top of that, 1k to
  2.5k lines of claim language are transcribed. Section 13 gives the breakdown.
- **Hardest parts:**
  - Exists: the exact universal cylinder, a stored child claim, and an announcement that is
    exponential in the stripe count.
  - AntiJoin: all four batch lemmas need new proofs.
  - NegSince/NegUntil: per-key slices threaded through the anti-sequence machinery.
  - A finite, complement-closed claim representation, because whole slices are infinite sets.
  - GC: a scalar floor is sound but inert under per-key claims.
- **Route.** Migrate in place, in an order that keeps the tree green at every step (section 10).
  The Progress session is a template, not an import.

## 1. Where time-point decidedness lives today

| Layer | Object | Location |
|---|---|---|
| Trace | `'a rtrace` = (tps, `dset :: nat set`); every completed point is dated | `Base.thy:1287-1290`, `dset_complete_has_ts` `:1337` |
| Input | `pCmp lo hi`; `valid` demands freshness and every point dated | `Base.thy:1703-1715` |
| Node | `compl_set π φ :: nat set`, 14 clauses | `Spec.thy:118-146` |
| Semantics | gates `i ∈ compl_set π β` (AntiJoin), `k ∈ compl_set π α` (NegSince/NegUntil windows) | `Spec.thy:273-274, 294-305` |
| Step contract | `announced out = compl_set π' φ - compl_set π φ`; `valid_outputs (compl_set π φ)` | `Spec.thy:490-496` |
| Wire | `Cmp k lo hi`, `oCmp lo hi`; `valid_inputs` over `dn :: 'k ⇒ tpset`; `valid_outputs`/`announced` over `nat set` | `Base.thy:1129-1215` |
| Claim splitting | `joint_claim`, `newly_joint_dn`, `range_claim` (finite sets, Min/Max/sorted_list_of_set) | `Spec.thy:512-550`, `TemporalCommon.thy:57` |
| Carriers | `tpset` (sorted distinct list), `covered`, `hull_of` | `Base.thy:266, 1102-1110` |
| GC | Union/Join/temporal: `min (hull_of (dn 1)) (hull_of (dn 2))`; Exists: `hull_of dnc`; AntiJoin: exact cut `i ∉ compl_set` (no hull) | `Union.thy:46`, `Join.thy:25-27`, `Exists.thy:142`, `AntiJoin.thy:976-979`, `Since.thy:7746`, `Until.thy:9931`, `NegTemporal.thy:6176, 6212` |
| Code | `tpset` code abstype, temporal decided-set code equations | `Payoff.thy:1453-1559, 1871-2031`, `Export.thy:173-211, 492-508` |
| Frontend | `c LO HI`, `>ELAPSED tp @ ts<`, `watermark N`, EOF claim, `!complete` output | `frontend/main.ml:248-295, 377-383, 391-425` |

The observation sequence is already per time-point and carries no tuple
(`ObservationSequence.thy:8`). The whole box machinery (approximate_ts, tp_qualifies, tp_fails,
pinned, live_tp, wm_until_op) is independent of decidedness and needs no change.

## 2. Target semantics

### 2.1 Trace (recommended: T1)

- `'a rtrace` = (tps, `st :: ('a × nat) set`). The invariant is
  `∀(x,i) ∈ st. i < length tps ∧ snd (tps ! i) ≠ None`, the per-pair form of `Base.thy:1290`.
  `dset` becomes the derived view `{i. ∀x. (x,i) ∈ st}`.
- `pCmp C` with `C :: ((name × args) × nat) set`.
  - `valid (pCmp C) π ⟷ C ∩ st π = {} ∧ (∀(x,i) ∈ C. rτ π i ≠ None)`.
  - `valid (pVal p i v) π ⟷ ((p,v),i) ∉ st π ∧ (p,v) ∉ rΓ π i`, which is Progress
    `BaseRefined.thy:38`. A fact can now arrive at a time-point where other facts are settled.
  - `valid (pTS i t) π ⟷ rτ π i = None`. The old `i ∉ dset` conjunct is implied.
  - The old token `pCmp lo hi` is the slice claim `{(x,i). i ∈ {lo..<hi}}`, and it is valid
    iff the old one is.
- `extends`: on `pCmp C`, `st π' = st π ∪ C`. `pVal` and `pTS` leave `st` alone.
- Frozen lemmas become per pair: `(x,i) ∈ st π ⟹ (x ∈ rΓ π' i ⟷ x ∈ rΓ π i)` replaces
  `extends_Γ_frozen` (`Spec.thy:559`).
  - A settled pair freezes nothing about other facts at `i`.
  - A settled pair freezes `i`'s timestamp only because a settled pair is dated, and every dated
    timestamp is frozen anyway (`extends_rτ_mono`, `Spec.thy:575`).
  - Bounds at other time-points keep narrowing, and `ifail`/`ufail` stay monotone toward failure
    only (`Spec.thy:641, 662`).
- `rembed` third conjunct: `∀x. (x,i) ∈ st π ⟶ x ∈ Γ σ i ⟶ x ∈ rΓ π i`
  (Progress `RefinedCore.thy:92-96`).
- `known` (`Spec.thy:253`) and the Equality verdict gate are unchanged.

**Why every settled pair must stay dated.** Every consumer of decidedness in OOOMon reads only
"decided implies dated", through `compl_set_subset_dset` (`Spec.thy:211`) and
`dset_complete_has_ts`. The consumers are:
- the four frozen lemmas (`Spec.thy:920-930`, `939`, `988`, `1031`);
- the completeness cases of `ooomon_sound_complete`;
- the TS-lands-undecided and relayed-claim-dated arguments in `Correct.thy` (`dnsub`/`relCmp`
  `:1378/:1389`, `notd`/`nc1` `:1453/:1459`, and their twins);
- the `valid_ts` Cmp clause (`TemporalCommon.thy:426-428`) and the coverage lemmas
  (`:818-878`);
- `bnd_frozen` (`PrevNext.thy:1290-1308`);
- the slice floor's soundness (section 5).

Progress drops datedness (`RefinedCore.thy:25-28`) and pays for it with explicit `rτ` conjuncts
in every temporal clause (`AdequacyRefined.thy:38-60`). In OOOMon that alternative (T2) would
force pending-claim state into the four temporal operators and into Prev/Next.

### 2.2 The settled family `dec₀`

- `ooomon` runs on partial valuations, so `dec₀` is primary at the valuation level:
  `dec π φ :: ((nat ⇀ event_data) × nat) set`.
- Its tuple image `S π φ = {(map (the ∘ v) (fv_tra φ), i) | (v,i) ∈ dec π φ}` is what the wire
  carries.
- The lift back carries **no** `dom` condition. Progress shows that one makes exactness
  unreachable (`RefinedTruth.thy:12`).

| Constructor | `compl_set` today | `dec₀` | Note |
|---|---|---|---|
| `Pred r ts` | `dset` | `{(v,i). ((r, map (eval_trm v) ts), i) ∈ st π}` | Preimage. `wf_tra` allows only Var/Const terms (`Base.thy:198`), so a product cell pulls back to a product cell; repeated variables fold into one column selector (Progress `cell_pre`, `ClaimLang.thy:1741-1747`). |
| `Equality` | `dset` | `{(v,i). rτ π i ≠ None}` (dated slice) | Fork F1. `dset` no longer exists as a primitive. |
| `ExtendEq α x t` | `C α` | `dec α` | Tuple form: the cylinder over the new column. In filter mode (`x ∈ FV α`, allowed by `wf_tra`, `ExtendEq.thy:12-13`) it degenerates to the identity. |
| `FilterEq` | `C α` | `dec α` | Relay. |
| `Union`, `Join`, `AntiJoin` | `C α ∩ C β` | `dec α ∩ dec β` | AntiJoin's semantic gate becomes `(v,i) ∈ dec π β`. |
| `Exists α` | `C α` | `{(v,i). ∀z. (case_nat (Some z) v, i) ∈ dec α}` | Not pointwise in `v`; see 2.3. |
| `Prev I β` | `{i ∈ C β. i = 0 ∨ i-1 ∈ C β}` | `{(v,i) ∈ dec β. i = 0 ∨ (v,i-1) ∈ dec β}` | Conservative lift (fork F2). `(v,i) ∈ dec β` stands in for datedness of `i`, so it is sound iff settled pairs are dated. |
| `Next I β` | `{i ∈ C β. Suc i ∈ C β}` | `{(v,i) ∈ dec β. (v, Suc i) ∈ dec β}` | Same. |
| `Since α I β` | anchor + window (`Spec.thy:131-134`) | `{(v,i). (v,i) ∈ dec α ∪ dec β ∧ (∀j≤i. ¬ ifail π i j I ⟶ (v,j) ∈ dec β ∧ (∀k ∈ {j<..i}. (v,k) ∈ dec α))}` | `ifail` is per time-point, so all valuations share one live-candidate set; only the obligations are per valuation. |
| `Until α I β` | mirror | mirror with `j ≥ i`, `{i..<j}`, `ufail` | |
| `NegSince`, `NegUntil` | same clauses as the positive pair | same clauses as the positive pair | Their `ooomon` window gate becomes `(v,k) ∈ dec π α ∧ ¬ ooomon π v k α`. |

In tuple form every clause that reads a child through a projection needs an arity conjunct
`length w = length (fv_tra φ)`. The reason is that `perm_tuple`'s output length does not depend on
its input (`Base.thy:439-440`). That conjunct also discharges the injectivity premise of the
settled-set analogue of `inj_on_perm_pair` (`TemporalCommon.thy:541`). Progress carries the same
fact as a whole-tree arity-purity invariant (`tpure`).

### 2.3 What the Spec proofs need

- **Pointwise sites.** Pred, Equality, ExtendEq, FilterEq, Union, Join and AntiJoin consume
  `compl_set` at the same valuation and the same time-point (`Spec.thy:1763-1898`). Prev, Next and
  the four window operators consume it at other time-points (`i-1`, `Suc i`, witness `j`, window
  `k`) but at the same valuation. `ooomon_mono_rev` already inducts `arbitrary: v i`
  (`Spec.thy:1089-1093`). These proofs keep their shape.
- **Exists is not pointwise.** It moves membership from `v` to `case_nat (Some z) v` for the
  σ-witness `z` (`Spec.thy:126, 1144, 1911-1918`). A same-`v` or `∃z` clause fails, because the
  witness `z` need not be among the decided extensions. The `∀z` clause makes
  `compl_set_subset_dset` and `compl_set_mono` go through by instantiating any `z`.
- **New `dec_cong`.** `ooomon_cong` (`OpsCommon.thy:38-73`) closes the AntiJoin, NegSince and
  NegUntil cases with `auto` only because `compl_set` membership does not depend on the
  valuation. The pair version needs
  `(∀x ∈ FV_tra φ. v x = v' x) ⟹ ((v,i) ∈ dec π φ ⟷ (v',i) ∈ dec π φ)`, proved by its own
  induction with the Exists shift. Its consumers are AntiJoin, ExtendEq, NegTemporal, Since,
  Exists, Join and Until. `oooverdicts_AntiJoin` (`AntiJoin.thy:258-282`) swaps β's environment
  for α's and today crosses the gate for free; it needs `dec_cong` too.
- **`step_ok` algebra** (`Spec.thy:490-496, 1438-1552`). It migrates once `announced` and
  `valid_outputs` are pair-valued. `diff_chain_Un` is type-generic. `oVal` freshness changes
  from `i ∉ D` to `(v,i) ∉ D`.
- **Unchanged under `dec₀`.** `compl_set_pVal` (`Spec.thy:788`, a fact moves no decided set)
  stays true. Its consumers (`Correct.thy:1091, 1212`; `PrevNext.thy:1954, 2043, 2814`) keep
  working.
- **Restated.** `compl_set_subset_dset` becomes `dec_subset_dated`. `compl_set_bounds_cong`
  (`:233`) gains an `rτ` hypothesis. `oooverdicts_complete` (`:2369-2384`) and the coverage
  hypotheses in `EndToEnd.thy:695, 720, 755` must name the valuation of their membership.
- **Counts.** In Spec, 17 of 64 lemma commands mention `compl_set`, and 4 more are nat-wire
  lemmas. In Base, 8 of 146 touch `dset` or the wire. The definitions `compl_set`, `ooomon`,
  `step_ok`, `joint_claim` and `newly_joint_dn` change.

### 2.4 Instance theorem

Take a whole-slice trace: `st π = {(x,i). i ∈ E}` with `E` dated, and let `ctr π` be the
time-point trace with `dset = E`. Then:

    dec₀ π φ = {(v,i). i ∈ compl_set (ctr π) φ}

holds at every constructor except Equality. There the dated slice gives only `⊆`; the
`tp_complete` lift would give equality (fork F1). The verdict-level companion to prove is:

    ooomon_slice_simulation:
      st π = {(x,i). i ∈ E} ⟹
      (ooomon_tp (ctr π) v i φ ⟶ ooomon π v i φ) ∧
      (i ∈ compl_set (ctr π) φ ⟶ ooomon π v i φ ⟶ ooomon_tp (ctr π) v i φ)

It has the shape of `ooomon_mono_rev`, and it is an equality on Equality-free formulas.

Consequence: switching the types while keeping `dset` (T0) gains no per-valuation decision,
because `dec₀ = UNIV × compl_set` there. All the gain comes from opening the trace to per-fact
claims. T0 is still the right first stage for the wire (section 10).

### 2.5 The finer tier `dec` (not part of the generalisation)

A second tier decides strictly more pairs. Each of its rules is frozen-sound by the
`ooomon_mono_rev` argument:
- FALSE escapes: Join decided where one child is decided FALSE, and AntiJoin where α is decided
  FALSE;
- AntiJoin decided where β is TRUE, for any β, with a datedness guard;
- temporal kills: Since/Until killed by β or α decided FALSE, NegSince/NegUntil by α TRUE;
- Prev/Next decided by the `ifail` guard;
- dated anchors in place of child anchors.

It costs:
- **A definitional cycle.** The escapes read `ooomon` at the children while `ooomon`'s gates read
  `dec`. Today `compl_set` is a primrec defined before `ooomon` (`Spec.thy:118` vs `:265`). The
  cycle needs a combined definition, or a family-parameterised `ooomon` like Progress
  `ooomon_rt`.
- **Facts move settled sets.** `compl_set_pVal` becomes false, so AntiJoin and the negated
  temporal operators must emit claims on `Val` tokens.
- **New operator state.** Decided-FALSE stores (claims minus verdicts), plus pending claims at
  undated points.
- **The Progress tie.** `dec` is not a `coherent_rt` family. It violates
  `RefinedTruth.thy:370` (Join) and `:371` (AntiJoin) and the temporal clauses `:377-394`.
  Progress has no FALSE escapes to reuse.

It gains decisions from finite evidence:
- right-unbounded Until/NegUntil (today `until_set` is empty there);
- AntiJoin over any β from a single β verdict;
- unbounded Since per valuation back to the last α-FALSE point.

This is a separate campaign. Section 11 lists it as fork F4.

## 3. Wire and claims

- `Cmp k C` and `oCmp C`, where `C :: (event_data list × nat) set` in the proofs.
- `valid_inputs`:
  - `dn :: 'k ⇒` pair carrier;
  - `Val k i v` requires `(v,i) ∉ dn k` and the arity;
  - `Cmp k C` requires `C ∩ dn k = {}`, an arity-pure `C`, and grows `dn k` by `C`.
- `valid_outputs D`: `oVal i v` requires `(v,i) ∉ D`; `oCmp C` requires `C ∩ D = {}`. `announced`
  returns pair sets. The Progress counterpart is `BaseRefined.thy:484-531`.
- **One token carries any delta.** Point-splitting goes away: `joint_claim`, `newly_joint_dn` and
  `range_claim` retire.
- **Finiteness lemmas lose their footing.** This covers `joint_claim_legal` (`OpsCommon.thy:643`,
  consumed by `Join.thy:570`, `AntiJoin.thy:476`, `PrevNext.thy:988`), `newly_joint_dn_finite`,
  `newly_special_bound`, `since_set_finite` and `until_set_finite`. Once any time-point is
  settled, every node with free variables has a settled set that is infinite in the tuple
  dimension. Finiteness moves to the representation (section 6).

## 4. Operators

| Operator | Today | Pair version | Class | Lines |
|---|---|---|---|---|
| Pred (`Pred.thy:18-22`) | relays `pCmp lo hi` | stateless preimage `pred_pull`. Verdict legality needs `tsubst fv ts u = v` for `match ts v = Some f` (Progress `pred_match_tsubst`, `ClaimGeneric.thy:41`), which OOOMon lacks | new-proof | ~80 |
| Equality (`Equality.thy:48-52`) | relays `pCmp` | claims the dated slice on `pTS i` after the verdict batch; emits nothing on `pCmp`; high-water mark unchanged | redesign (small) | ~90 |
| FilterEq | relays | relays | type-only | ~20 |
| ExtendEq | relays | cylinder (wildcard at `x`). The batch lemma now crosses tuple spaces (child `D`, parent `CYL D`) and needs distinctness/inclusion hypotheses | mechanical | ~120 |
| OpsCommon | tp-keyed bufs, `final_dn`, joint-claim splitting | pair-keyed release, pair `final_dn`, one combiner per binary operator (the shared intersection kit no longer fits all three) | mixed | ~250 |
| Exists (`Exists.thy:130-142`) | pure relay; `dnc` used only for GC | emits `cyl(C ∪ c) - cyl(C)` from the stored child claim | redesign | ~350 + cylinder algebra |
| Union | `newly_joint_dn`, hull GC | intersection after `perm_tuple` relocation; GC per pair | mechanical | ~230 |
| Join | same | `JOIN`-relocated intersection, which needs JOIN witness uniqueness (arity-pure, distinct attrs); GC per slice | mechanical + new | ~320 |
| AntiJoin (`AntiJoin.thy:58-81`) | tp gate, range release | per-valuation gate and release; β-buffer GC by slice containment | new proofs | ~650-800 |
| Prev/Next (`special_op`, `PrevNext.thy:475`) | Cmp-only announcements | pair carrier; claims shifted by one on the region; per-valuation pend GC; TS stays silent under the conservative lift | mechanical + redesign | 1.0k-1.8k |
| Since/Until PART II | `since_ok`/`until_ok` over `covered (dn k)` | per-tuple clause plus symbolic sweep | redesign | 1.6k-3.4k |
| NegSince/NegUntil (NegTemporal PART IV + batch) | one shared α tpset | per-key slices, `absentP` | mechanical, large | 2k-5.8k |

**Exists.**
- **Stored claim.** `dnc` already holds the accumulated child set (`wf_exists`,
  `Exists.thy:393`). It becomes load-bearing for output, because the cylinder does not
  distribute over union (Progress `exists_op_r`, `ExistsRefined.thy:145-153`; `gexists_step_c`,
  `ClaimGeneric.thy:5085-5097`).
- **No finite settlement.** `event_data` is infinite (`ClaimLang.thy:787`). So when
  `0 ∈ fv_tra α`, finitely many explicit child pairs never settle Exists. Child claims must carry
  a wildcard or complement in the bound column, which means a source must be able to claim fact
  slices such as `server(0,_)`.
- **Cost.** Testing one pair against the cylinder is polynomial in the stripe count. Announcing
  the delta as a claim object is `acyl_exact` (`ClaimLang.thy:1288`), with up to 2^n branches
  over n stripes.
- **Exactness.** `step_ok` rules out a syntax-dependent under-approximation (`acyl`). It does
  permit any trace-determined, monotone `G ⊆ cylinder`, provided `compl_set (Exists α)` is
  redefined as `G`. The cheap choice is the whole-slice-only gate: today's relay, restricted to
  whole slices. It is sound and coherent, but Exists then never settles per valuation (fork F3).
- **Translation.** `tra_of` turns `∃y. α(y) ∧ x = y` into `Exists (ExtendEq α 1 (Var 0))`
  (`Translation.thy:49-55`). Under the cylinder this requires the whole α slice at `i`, although
  `ooomon` reads α only at `y = x`. Covering only the relevant `z` would need the off-graph FALSE
  pairs, which form a diagonal. So translated renaming patterns settle per valuation only if the
  source claims whole α slices.
- **GC.** An entry `(u,j)` is dead once `(u,j) ∈ cyl(dn)`, because Val freshness forbids any
  later child verdict projecting onto it. Progress has no Exists GC to reuse.

**AntiJoin.**
- **Today** (`AntiJoin.thy:58-81`):
  - An α tuple at a β-covered `i` is emitted unless a buffered β kills it. Otherwise it is
    buffered unless a buffered β kills it.
  - A β verdict filters the α buffer at `i`. It is stored only if `i` is not α-covered.
  - A β claim releases the surviving α tuples in `[lo,hi)` and clears them with
    `buf_clear_range`.
  - An α claim clears the β buffer on `[lo,hi)`.
  - `wf_antijoin` (`:967-978`) fixes both buffers by equality.
- **Pair version, α buffer.** The exits keep their shape. A buffered α tuple leaves when
  `(proj v, i)` enters `dn 2` (released) or when a β verdict `(proj v, i)` arrives (filtered).
  It never leaves on α's own claim.
- **Pair version, β buffer.** An entry `(w,i)` may be dropped, at arrival or on an α claim,
  exactly when the arity-restricted slice
  `{(v,i). length v = length (fv_tra α) ∧ proj v = w}` lies inside `dn 1`.
- **Progress's test cannot be ported.** Its `∀w. (w,tp) ∈ dn 1` (`AntiJoinRefined.thy:34, 39`)
  never holds at reachable states, so a verbatim port would make the β state unbounded.
- **`wf_antijoin`.** Its buffer-2 conjunct becomes non-pointwise: "some α valuation extending
  `w` is undecided at `i`".
- **Release scan.** It runs over `dom (bufs 1)` filtered by the claim. That needs a
  `finite (dom (bufs 1))` conjunct (Progress `AntiJoinRefined.thy:36-37, 61`).
- **New statements and new proofs in every case.**
  - The four batch lemmas: `antijoin_op_announced_steps` (`:289-342`), `legal_steps`
    (`:357-492`), `verdict_steps` (`:522-724`) and `state_steps` (`:741-958`).
  - `antijoin_out_Cmp_beta` (`:192-217`), `antijoin_op_completion`, `licenses_pointwise`,
    `withholds_only_undecided` and `antijoin_op_step_ok` (`:1068-1142`).
  - `Correct.thy:903-1031`.
- **Closed β.** With `fv β = []`, `proj v = []` and the gate is a time-point gate again.

**Prev/Next.**
- **What the conjunct at `i` does.** The conjunct `i ∈ C β` in `compl_set (Prev I β)` serves
  only the datedness of `i` (`Spec.thy:197-201` calls it conservative). It is consumed in five
  places:
  - the Prev converse of `ooomon_mono_rev` (`Spec.thy:1181-1201`);
  - the adequacy converse (`:1944-1964`);
  - `bnd_frozen` (`PrevNext.thy:1290-1308`);
  - `compl_set_subset_dset`;
  - `compl_set_rempty` (`EndToEnd.thy:21-22`).
- **Next's twin.** Next's conjunct is consumed at `Spec.thy:1229-1246, 1979-1996` and in
  `bnd_frozen`.
- **Conservative lift.** It is the exact instance and keeps the TS token silent.
- **Precise clause** (Progress RSS, `AdequacyRefined.thy:58-60`). Under it a timestamp alone
  settles pairs, so the TS branch must:
  - announce the newly settled pairs, after the fired verdicts;
  - collect the pend entries whose destination it settles.

  It must also restate `special_ok_compl_set_Prev/Next` (`PrevNext.thy:1229-1237`) and
  `compl_set_bounds_cong`. It belongs with the finer tier (fork F2).
- **Dead lemma.** `special_op_TS_announced` (`PrevNext.thy:541`) has no consumer. The silence
  the proofs actually use is re-derived inside `special_op_announced_steps` (`:815-825`) and
  `special_op_legal_steps` (around `:940-960`).

**Since/Until.**
- **The tp-level form.** `since_ok` (`Since.thy:7539-7543`) is the time-point clause, with
  `covered (dn k)` for the children and `tp_fails` for `ifail`. `since_set_finite`
  (`:7556-7570`) holds only through the anchor.
- **Per-tuple clause.** `(w,i)` is settled iff all three hold: `length w = n`; the anchor
  `(P w,i) ∈ ⟦dn 1⟧ ∨ (w,i) ∈ ⟦dn 2⟧`; and every non-failing `j ≤ i` has `(w,j) ∈ ⟦dn 2⟧` and
  `(P w, k) ∈ ⟦dn 1⟧` on `{j<..i}`. Here `P = perm_tuple (attrs 2) (attrs 1)`.
- **Representation by a sweep.** Membership for a fixed tuple depends only on two time sets, so
  the settled set is a sweep over the relocated α claim and the β claim. Progress
  `gclaim_sweep` (`ClaimGeneric.thy:3137`) is parametric in the window and transcribes as text.
  `region_since_o` reads Progress's `ObsToolkit`, whose `tp_qualifies` diverges (manifest B.4),
  so the window region must be rebuilt on OOOMon's `tp_fails`.
- **Sweep cost.** Progress computes both claim deltas and TS deltas as `claim_minus` of two full
  sweeps (`ClaimGeneric.thy:3482-3498`). That costs up to 2^(stripes) branches, and collapses
  for pairwise-disjoint stripes.
- **Completion conjunct.** It must transport an image of a difference through
  `perm_tuple (attrs 2) (sane_union ..)`, as the verdict proof does at `Since.thy:8960-8990`. The
  injectivity comes from the arity conjunct.
- **Code.** `Payoff.thy:1871-1899` and `Export.thy:173-210` enumerate the decided set by
  filtering `set_of (dn 1) ∪ set_of (dn 2)`. There is no finite enumerator at pair level.
- **Sharing.** Since and NegSince share `since_ok`, `since_set` and `newly_since`; Until and
  NegUntil share `until_ok`, `until_set` and `newly_until`; all four share `range_claim` and
  `tp_fails`. A Since-only migration is impossible regardless, because `compl_set`'s result type
  is global.
- **Untouched.** PART I (`Since.thy:1-7519`, `Until.thy:1-9556`) is free of the carriers and
  reads only the scalar floor.

**NegSince/NegUntil.**
- **Where the α carrier enters.**
  - `absent (set_of (dn 1))` in `rwf_negi_gc` (`NegTemporal.thy:5569`) and in `sats_maximal`
    (`NegSince.thy:3634`).
  - `tps_holes`, `rget_anti_sequence` and `anti_gaps` over one tpset shared by all α keys
    (`:5038, 5057, 5777, 5804, 6004, 6024, 6081, 6098`).
  - `tps_top` in the `insert_neg_beta_fut` guard (`:6104, 6110`).
  - The scalar floors `m` and `mval` (`:6176, 6204, 6215`).
  - The completion channel (`:6172, 6183, 6208, 6221`).
  - The wire and coupling hypotheses.
- **It releases verdicts, not only claims.** The operator reads α's decided set to release
  verdicts on α Cmp and on TS. Per-valuation settledness therefore changes NegSince/NegUntil
  verdict timing as well.
- **Per-key instantiation.** Every per-cell predicate reads α only at key `proj v`
  (`wf_Sats_cong`, `Temporal.thy:249-254`; `SEQ`/`SEQ_fut` `:72-78`; `seq_maximal`). The per-cell
  lemmas are parametric in the tpset `ta`, so they instantiate at the per-key slice
  `{k. (proj v, k) ∈ S α}`. This requires the shared scalars `m` and `mval` to stay at or below
  `hull_of` of every key's slice. Taking them from the universal parts satisfies that by
  `hull_of_mono`.
- **Restated layers.** The mapping-level and batch layers must be restated against a pair-gated
  `absentP` and pair-gated `RNEGSINCE`/`RNEGUNTIL`, which is hundreds of occurrences. The batch
  theorems alone span about 2k lines (`NegSince.thy:2655-3610`, `NegUntil.thy:3341-4383`).
  Progress `neg_emitted_o` (`NegTemporalRefined.thy:138-141`) is the target shape for `absentP`.
- **A global equality breaks.** `rwf_negi_gc_rinsert_neg_alpha` (`:6762-6768`) proves a global
  equality that fails under per-key slices. It holds again with `absentP` and pair freshness.
- **Unseen keys.** The None branch of `insert_neg_beta` (`:6093`, Future `:6110`) reads the
  carrier for a key with no stored state. So the carrier must answer exact slices for keys never
  seen. Over-approximating is unsound and under-approximating is incomplete.
- **The α ceiling stays per key.** It must not become the slice floor:
  `NEGSINCE_hull_ne_RNEGSINCE` (`:4612`) machine-checks that a floor-gated absence misses a
  required verdict.
- **`mval` is also a computation guard.** In NegUntil it guards recomputation (`:2803-2806`).
  The per-cell Future lemmas need `mval ≤ hull_of ta` (`:7109-7139`; `NegUntil.thy:1314, 1405,
  1912`), and the `tps_top` variant of that premise is unsound.
- **The universal-part shortcut fails step_ok.** Running today's operator on the universal part
  emits only correct verdicts but violates exactness. Witness: `S = {(a,1)}`, β verdict `(v,0)`,
  `proj v = a`; the verdict `(v,1)` is withheld.
- **Point-bounded slices.** Per-key slices must be finite tpsets, because `tps_top` is `Max`. So
  the carrier must be point-bounded.

## 5. Garbage collection

**Stage 1: the scalar slice floor.**
- **Definition.** The least time-point at which some slice of the channel's arity is not settled,
  taken over both channels. In the whole-slice instance it equals today's
  `min (hull_of (dn 1)) (hull_of (dn 2))`. Past passes `floor - 1`; Future passes
  `wm_until_op I obs floor - 1`.
- **Sound iff two per-time-point facts hold.**
  - (a) No fact for any key arrives below it. Per-pair legality gives this.
  - (b) Every time-point below it is dated. T1 gives this.

  The preservation lemmas consume (b) as `exB` and `ag` (`Since.thy:4919, 4922`), as the
  Literal hypotheses of `since_op_steps`/`until_op_steps` (`Since.thy:8259`,
  `Until.thy:10492`), and through `wm_until_op_TS_stable` (`Until.thy:4313`).
- **Inert under per-key claims for arity ≥ 1.** `event_data` is infinite, so finitely many
  per-key claims never complete a slice. Arity-0 channels do advance it.
- **What stays untouched.** `Temporal.thy` and the PART I state machines of Since/Until.
  NegTemporal PART I-III also read an α absence ceiling and gap list (`absent_below wm_α`,
  `alpha_f`, `wmi`; `NegTemporal.thy:47-48, 566-570, 2803-2825`). They survive unchanged only if
  the PART IV bridge (`synth`, `anti_gaps`, the `Suc (tps_top t)` ceiling, `rwf_negi_gc`) is
  restated with per-key holes.
- **Spatial buffers can be pair-precise now.** `emitted` and `buf_set` already return pair sets
  (`OpsCommon.thy:103-106`):
  - Union collects per pair.
  - Join collects an entry once the other channel has settled the slice over that entry's
    shared-column restriction.
  - AntiJoin uses the arity-restricted slice test above.
  - Exists collects per entry by cylinder membership.

**Stage 2: per-key temporal floors.**
- **What the floor must quantify over.** A per-α-cell floor `h(a)` must quantify over the whole
  β slice over `a`, including β keys never seen. Any `(b,j) ∉ dn 2` can still arrive. A floor
  computed from stored β keys loses verdicts.
- **What it needs.**
  - The universal projection, which is the `scyl` law of ClaimInterface.
  - A key-indexed `m` in `wf_temporal_gc` (`TemporalCommon.thy:632`) and per-key collectors
    (`clean_up_temporal` `Temporal.thy:630`, `clean_up_temporal_fut_pos` `Until.thy:4574`,
    `clean_up_temporal_fut_reach` `NegTemporal.thy:150`).
  - A re-proof of the PART I wrappers (about 1.5k lines in Since and 1.9k in Until).
  - A canonical, denotation-level hull, so that floor monotonicity survives re-representation.

## 6. Representation and executability

- **Whole slices are not executable as HOL sets.** The Containers `set` has `Complement` and
  `Collect_set` constructors (`frontend/ooomon.ml:825-827`). But subset, equality and enumeration
  have no cases for them against RBT sets (`:1925-1957, 2260-2274`). Every carrier and delta
  needs a symbolic type with a code-abstract refinement to `(event_data list × nat) set`.
- **OOOMon has one operator layer, and it is executable.** Its primcorecs over `tpset` are
  exported directly (`Export.thy:492-508`; `tpset` abstype `Payoff.thy:1453-1457`). Progress's
  split into abstract operators plus a simulated claim network has no counterpart here, and
  adopting it would double the operator layer.
- **Recommended.** State the operators over a claim interface, following the `tuple_layer`
  pattern of `Progress/ClaimInterface.thy` with its three tiers: settled core, relocation and
  cylinder. Instantiate it with ONE complement-closed selector × region language transcribed into
  OOOMon.
  - Do not import ClaimLang. `ClaimLang.thy` imports AdequacyRefined, RefinedTruth and
    EndToEndRefined, and with them Progress's own `Base`, `rtrace` and `ObservationSequence`
    (`PLAN_WINDOW_COMPLETION.md:88`: "TEMPLATE, not import").
  - Lay the language out time-point-major: a sorted list of (tp, `Full` | selector list). Then
    `tpset` is the all-`Full` instance, the slice floor is "least tp not `Full`", and per-key
    slices are finite filters.
- **Operations the language must close under.**
  - Complement (`CNot`/`ANot`), because every delta is a set difference.
  - Intersection with relocation (`perm_tuple`, `JOIN`).
  - Cylinder: a wildcard column for ExtendEq, the exact universal for Exists.
  - The ±1 shift on regions, for Prev/Next.
  - Preimage under a Var/Const term pattern, for Pred.

  `wf_tra` (`Base.thy:198, 201`) keeps every claim diagonal-free: Pred terms are Var or Const
  only, and Equality is never Var = Var. Relaxing it brings diagonals back.
- **Canonical form.** Claim equality costs two differences and an emptiness test. Without
  normalisation the output grows with history, and printed claims cannot be compared across
  tools.
- **Arity 0.** Every new relocation code equation must avoid the partial `map (nth x)`
  application that crashed closed policies before `2dd161d` (the trap is pinned by
  `frontend/tests/t9`).

## 7. Composition, end-to-end, Payoff

- **`Correct.thy`** (0.65k to 1k lines):
  - The carrier equalities `fin1`/`fin2` come from the tpset relay lemmas
    (`OpsCommon.thy:571, 699, 717, 738, 750, 779`) and become pair-carrier equalities.
  - The Exists, Union and Join GC cuts change (`:571-606`, `:663-664`, `:795-798`, `:866-868`).
  - The AntiJoin case `:903-1031` is rewritten.
  - The four temporal cases need `dec_subset_dated` in place of `dnsub`/`relCmp`/`notd`, plus
    the floor.
  - The Prev/Next fact branch keeps `compl_set_pVal` under `dec₀`.
- **`EndToEnd.thy`** (about 0.1k to 0.2k lines):
  - The verdict theorems (`monitor_correct_range`, partition, mid-run and sound-from results,
    `:407-688`) keep their text.
  - The coverage hypotheses (`:695, 720, 755`) become per tuple.
  - `compl_set_rempty` becomes `dec_rempty`, and `build` seeds empty carriers.
- **`Translation.thy`**: 1 to 3 lines. `tra_of` is free of decidedness.
- **`Payoff.thy`** (0.7k to 1.5k lines touched, plus 0.3k to 0.4k new):
  - The vehicle `otrace D` (`:77-82`) moves to `st`, and the witness claim `pCmp 4 6` (`:278`)
    becomes a slice claim.
  - The PRE replay (`:1147-1171`) is restated.
  - The executable layer (`:1458-1561, 1871-2034`) is rebuilt over the claim representation.
  - A new pair witness (a verdict released because only its own valuation is settled) becomes
    provable. `Progress/ClaimExample.thy` is the template.
- **`ScratchWin/`** is not in `ROOTS`, so any Spec change breaks it silently.

## 8. Frontend and MonitoringFace

- **Input claims.** Reuse claimmon's ladder (`c` / `cp` / `cv`, selectors `CNot`/`NNot`/`NAny`;
  `frontend/claim_main.ml:204-266`, `README_claimmon.md`).
- **Output claims.** Add a printer for pair claims on top of the canonical form.
- **Boundary normalisation.** Claims must be fresh and dated before they reach the core. Today
  they are neither (D2, D3).
- **TimelyMon format.** It only has time-point claims (`>ELAPSED`), so per-fact claims need a
  producer. Keep that format whole-slice until one exists.
- **MonitoringFace.** Take the truncation bound from the input, not from the root's claims
  (D4). The `!complete` regex (`OOOMon.py:116`) would not match partial claims anyway.

## 9. Relation to Progress

- **Route A, in place (recommended).** Progress supplies templates: `pred_match_tsubst`, `SSE`
  and `exists_op_r`, `gclaim_sweep`, `neg_emitted_o`, `rvalid_outputs`, the ClaimInterface
  tiers, and the selector algebra.
- **Route B, port OOOMon into the Progress claim network.** It would mean porting about 48k lines
  of temporal proofs and adding GC to every Progress operator. Its `gcsim` contract compares
  outputs per message, while GC soundness depends on whole-run legality, so the contract cannot
  carry a GC'd station as defined.
- **Route C, a bridge only.** OOOMon stays time-point shaped. Unrestricted verdict containment
  fails both ways:
  - (a) OOOMon's pass-side diagonal disjunct `(i = j ∧ mem 0 I)` (`Spec.thy:284-305`,
    `Temporal.thy:80-83`) emits a verdict when `left I = 0` and the box at an undated `i` is wider
    than `right I`. Progress withholds it.
  - (b) Progress's AntiJoin-with-Pred escape (`AdequacyRefined.thy:35-36`) emits
    `AntiJoin(r(x), AntiJoin(q(x), q(x)))` at `(a,i)` with `i ∉ dset`. OOOMon withholds it.

  Both cases lie outside `compl_set`. So a verdict-level bridge restricted to
  `i ∈ compl_set π φ` can be stated. It is missing three things:
  - a lemma `∃σ. rembed π σ`, which exists in neither session;
  - `tp_settled (compl_set π) ⊆ RSS (rt_of_ctrace π)`, which is unproved;
  - a resolution of the name clashes. No session imports both, and both declare `Base`,
    `ObservationSequence`, `tra`, `rtrace`, `known`, `ifail`, `rembed` and `ooosat`.
- **After route A.** `dec₀` is a `coherent_rt` family, given T1 and Equality as dated slices or
  as the `tp_complete` lift. So the `Ch2Probe` tie can be re-proved as a direct `coherent_rt`
  statement. It cannot go through `tp_coherent`/`tp_settled`, which apply only to families
  constant in `v`. The finer tier `dec` cannot be tied this way.
- **`ClaimA.thy`** shows that a bound by `finest_rt` does not give completeness. A tie through
  `frontier_rt` therefore certifies soundness only.

## 10. Migration order (green at every step)

Each step is ordered by what it establishes.

1. **Pair semantics beside the old one.** Create a new theory importing `Spec`. In it, define the
   pair trace and `dec₀`, and prove `dec_cong`, `dec_subset_dated`, per-pair monotonicity and
   frozenness, `ooomon_sound_complete` per pair, and `ooomon_slice_simulation`. Nothing
   downstream is touched.
   *Establishes:* the pair semantics is sound, complete and frozen, and today's monitor is its
   whole-slice instance.
2. **Pair wire under a slice-only invariant.** Change the token datatypes, `valid_inputs`,
   `valid_outputs`, `announced` and `step_ok` to pair sets. `wf_state` carries the invariant that
   every claim is a whole slice, so the operators keep their time-point logic through a slice
   view.
   *Establishes:* the exact-delta discipline over pair sets, with no behaviour change. This is
   the global type change; most of its edits are type-only or mechanical.
3. **Generalise one operator at a time.** Restate each operator for arbitrary pair claims, in
   this order: leaves, Union, Join, Exists, AntiJoin, Prev/Next, Since/Until,
   NegSince/NegUntil. Correct still instantiates them at slices. The spatial GC becomes
   pair-precise; the temporal GC moves to the scalar slice floor.
   *Establishes:* each operator's exact delta, legality and GC soundness at pair granularity.
4. **Open the trace (T1).** Replace `dset` by `st`. Pred becomes the preimage and Equality the
   dated slice. Drop the slice-only invariant from Correct and EndToEnd.
   *Establishes:* per-valuation release end to end. This step adds the Payoff pair witness.
5. **Executable layer.** Transcribe the claim-language instance, write the code equations,
   extend frontend claim syntax and printing, add test campaigns, and fix the MonitoringFace
   bound.

Later, separate campaigns: per-key temporal GC floors; the finer tier `dec`; the precise
Prev/Next clause; the cross-session `coherent_rt` tie.

## 11. Open forks (decisions for the user)

| | Fork | Options | Recommendation |
|---|---|---|---|
| F1 | Equality's settled set | dated slice / `tp_complete` lift / heard-of | **Dated slice.** Its verdict is frozen once known. `tp_complete` is never reached under per-predicate claims and would block every parent gate. Heard-of needs explicit `rτ` conjuncts in every temporal clause. |
| F2 | Prev/Next clause | conservative lift / precise (TS announces) | **Conservative lift first.** |
| F3 | Exists family | exact cylinder (stored claim, exponential announcement) / whole-slice-only gate (cheap, sound, no per-valuation Exists) | Your call. The exact cylinder is the only option under which Exists ever settles per valuation. |
| F4 | Escape tier | `dec₀` / `dec` | **`dec₀` now**, `dec` as its own campaign. |
| F5 | Datedness of settled pairs | T1 / T2 (Progress style) | **T1.** |
| F6 | Representation | claim interface + transcribed selector × region language, tp-major / abstract sets + a separate executable layer with simulation | **The first.** |
| F7 | GC | scalar slice floor / per-key floors | **Slice floor first.** |
| F8 | Primary form of the family | valuation-level in Spec, tuple-level on the wire / tuple-level throughout | **Valuation-level in Spec.** The Spec proofs run on valuations, and Exists needs `∀z` over `case_nat`. |
| F9 | Presence at Pred (Progress RSS) | claims only / claims ∪ presence | **Claims only** under `dec₀`, so `compl_set_pVal` survives and facts announce nothing. |

## 12. Defects found in passing (present-day, independent of this migration)

- **D1.** `compl_set_Until_right_infinite` is cited as a Spec theorem (`Spec.thy:176`,
  `Until.thy:9722, 11298`) and proved nowhere in OOOMon. The only proof is
  `cset_Until_right_infinite` (`ScratchWin/ScratchWindow.thy:895`). That file is not in `ROOTS`,
  and its `ufail` predates the diagonal repair. `PLAN_WINDOW_COMPLETION.md:82` records it as
  PROVEN.
- **D2.** Frontend, timelymon mode. `>ELAPSED` claims are not recorded, so a later watermark or
  the EOF claim re-claims those time-points (`main.ml:270-295, 414-418`). That violates
  `valid (pCmp ..)` freshness.
- **D3.** Frontend watermark and EOF claims complete undated time-points. `t5`, `t6`, `t7` and
  `t7b` do this; for example `t7.log` has tps 0, 1 and 3 undated before `watermark 5`. These runs,
  the t7 diagonal-repair validation among them, lie outside the correctness theorem.
- **D4.** MonitoringFace `OOOMon.py:148-180` drops every verdict above the root's highest
  `!complete` time-point. A bounded-future root never claims its tail, so correct positive
  verdicts there are dropped from both the tool parse and the oracle parse.
- **D5.** `CROSS_SESSION_MANIFEST.md` is wrong in two ways.
  - The `ObservationSequence.thy` copies were never character-identical. They differed by 5
    lines at `388d587` and by 105 now (795 vs 900 lines); the OOOMon copy is a line-subsequence
    of Progress's.
  - Its line references are stale. Correct values: `ifail`/`ufail` at
    `RefinedCore.thy:606/611`, `ch2_bridge` at `Ch2Probe.thy:81`, `ctrace` at
    `RefinedCore.thy:1071`, OOOMon `rtrace` at `Base.thy:1287`, Progress `rtrace` at
    `RefinedCore.thy:25`.
- **D6.** The header comment at `Since.thy:24-27` says `compl_set Since` is `{}`. That is stale.
- **D7.** `special_op_TS_announced` (`PrevNext.thy:541`) has no consumer.
- **D8.** Exists' hull GC is already inexact at time-point granularity. Entries at sparse decided
  points above the hull are kept, and `clean_up_buffer` re-clears `[0..<hull]` on every claim.

D2, D3 and D4 have task chips.

## 13. Size

The ranges reconcile the subsystem reports. The verifiers and the critic found spreads of up to
3x on shared files. The upper bounds take Progress-route figures where a subsystem report was
lower.

| Area | Lines touched |
|---|---|
| Base (trace, wire, legality) | 0.2k-0.6k |
| Spec | 0.75k-1.5k |
| Pred, Equality, FilterEq, ExtendEq | ~0.3k |
| OpsCommon | ~0.25k |
| Exists | 0.35k-0.5k |
| Union, Join | ~0.55k |
| AntiJoin | 0.65k-0.8k |
| PrevNext | 1.0k-1.8k |
| TemporalCommon | 0.15k-0.35k |
| Since/Until PART II | 1.6k-3.4k (PART II is 3.36k lines in all) |
| NegTemporal PART IV, NegSince, NegUntil | 2k-5.8k |
| Correct | 0.65k-1k |
| EndToEnd, Translation | 0.1k-0.2k |
| Payoff | 0.7k-1.9k |
| Export + frontend + new carrier code | 1.4k-1.8k |
| **Total** | **~11k-21k of 68k** |
| Claim language, transcribed | 1k-2.5k |

Not costed above:
- per-key temporal GC: about 3.4k lines of PART I wrappers, plus NegTemporal;
- the finer tier `dec`.
