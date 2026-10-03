# Plan: an efficient out-of-order monitor with parametric settledness

2026-10-02. This is a design synthesis for a NEW project on a new branch, with no size or time
limit. It was settled interactively the same day.

**Status (2026-10-03): F0 and wave W1 (Pred) are done; the next step is wave W2 (Equality).**
- **Where.** Branch `paramon` of this repository. Isabelle session `ParaMon` (parent `Progress`,
  listed in `ROOTS`), theories in `ParaMon/`, theory order in `ParaMon/ROOT`. 23 theories, about
  8,450 lines, no `sorry`/`oops` anywhere.
- **Build.** `isabelle build -v -e -d <repo root> ParaMon` (Isabelle2025-2; about 40-60 s on top
  of a built Progress heap; `-e` also writes the exported OCaml to `ParaMon/generated`). Never run
  two builds at once (they race on the session database). `PTranslation` (about 29 s) and
  `PTcdd` (about 20 s) dominate.
- **What exists.** F0: syntax, open-tail trace, embedding existence, claims, protocol, the edited
  specification (`PSpec`), the structural meta theorems and the spec theorems stated on the
  growing fragment (`PMeta`), the translation from MFODL (`PTranslation`). W1, steps 0-7: wire
  tokens and the leaf contract (`PWire`), both Pred kernels (`PPred`), the claim carrier from
  list CDDs to the RBT sparse apply (`PCdd`, `PCddCanon`, `PCddShort`, `PTcdd`), runs (`PRuns`),
  the timestamp store (`PTStore`), fact diagrams (`PFacts`), admission (`PAdmit`), the W1 monitor
  (`PMonW1`), the Zarith and native checked-int exports (`PExport`, `PNatNative`,
  `PExportNative`), the Pred cases of the spec theorems with `pdone = {CPred}`, and the end-to-end
  link of the W1 monitor to the specification (`PW1Link`). The step-by-step record with every
  decision is the block "W1 progress" in section 6 (search for it); decisions W1-Q1 to W1-Q8 are
  recorded there.
- **Next.** W2 Equality, in plan order (the user's directive: never reorder waves, W2 and W3
  come before W4 Union and W5 Join). Start by confirming L5 (the Equality station, marked
  PROPOSED in the leaf design table of section 6) with the user, then follow the shape of a wave
  (section 5.1): Progress's station against the contract, then the W2 ledger row of section 5.2
  as refinement steps, the Equality cases of the spec theorems (`pdone` gains `CEquality`; the
  translation theorems then need an induction in place of `pfrag_pdone_PPred`), and the link.
  Exactly-once is a per-wave lemma (W1-Q6).
- **Working rules (user directives).** No `sorry` in a repository theory, not even transiently:
  prove new material in a scratch probe theory that imports the ParaMon theories by absolute
  path, check it (PIDE or a batch build of a probe session), then copy it verbatim; never edit
  probe-verified proof text before the batch build. Decisions are made interactively with the
  user and recorded in this file; low-level mechanics are decided per operator inside its wave.
- **Deferred.** The frontend to S13 (an unreviewed draft is in the untracked directory
  `paramon_frontend/`, with `build_native.sh` for the native core); R2 (balanced run store, W8),
  R3 (time-point-keyed fact store, with D19 at W4/W5), the XOR delta encoding, tree-side
  `creorder`. Open and W1-local: the admission-level corollaries listed under "Link review" in
  section 6.
- The DECISION LOG at the top of section 6 is authoritative. Where it and the older register text
  or the superseded stage table differ, the log wins.

**Inputs.**
- `OOOMon/PLAN_PAIR_SETTLEDNESS.md`: what pair settledness costs in OOOMon. It was adversarially
  verified.
- `OOOMon/PLAN_TIMELYMON_REPRESENTATIONS.md`, the output of the chat "OOOMon optimizations from
  TimelyMon": profile, prototypes, and representation proposals.
- The Progress session: the parametric semantics, the claim language and the generic claim network.
- TimelyMon's `tp-interval-timestamp` and `development` design documents and sources.

**Process.** Five readers digested the inputs. Four architects proposed competing designs
independently. Three judges scored the designs, on formal strength, efficiency reach and
feasibility. One agent synthesised the result, and a completeness critic checked it. Every
correction the critic made is applied below. Raw material (digests, architectures, judges,
synthesis, critic) is in `design.json` under the session scratchpad listed in section 9.

Path legend:
- `P/` = `Progress/`, `O/` = `OOOMon/`, `F/` = `frontend/`, all at the root of this repository.
- `tpi:` = `git -C ~/CLionProjects/timelymon show tp-interval-timestamp:`
- `dev:` = the same, at `development`.

## 1. What the prior work says, in six findings

1. **Neither existing monitor is the right base.**
   - OOOMon has GC, window-quantified completion and end-to-end theorems, but it is time-point
     shaped.
     - After every prototyped representation fix, its PART I temporal records still scale at about
       N^2.7 (`theme_O.json:88` in the representations evidence).
     - Retrofitting function-typed state needs `op.coinduct` twins, which have no precedent: no
       theory in `O/` contains a coinduction.
   - Progress's claim network (claimmon) is parametric, but its contract cannot carry GC. `gcsim`
     quantifies over every message list (`P/ClaimGeneric.thy:196-200`). Its temporal claims are
     combinatorial: a 2^|stripes| sweep, and one Until claim did not finish in minutes.
2. **The Progress specification is the right anchor, imported unchanged.**
   - `ooomon_rt S` is parametric in the settled family S and reads it at exactly three gates
     (AntiJoin's β, the α windows of NegSince/NegUntil).
   - The licence `coherent_rt` forms a complete lattice with top `finest_rt`.
   - Soundness and per-pair completeness hold for every coherent S (`P/RefinedTruth.thy:970`), and
     verdicts agree at settled pairs (`:1451`).
   - Importing it gives all of this with zero re-proof.
3. **Progress already has the right contract shape.** `step_correct_r` (`P/CorrectRefined.thy:889-894`)
   is set-level and order-free, and includes `VV ⊆ VV'`. Cut per node and relativised to legal
   runs, it admits GC, fresh deltas and reordered or ranged emission as internal invariants.
4. **The specification has metatheory gaps.**
   - No lemma anywhere proves that an embedding exists (`∀ reachable π. ∃σ. rembed π σ`).
     - Ch2Probe proves something different: COHERENCE of the time-point family
       (`ch2_bridge`, `P/Ch2Probe.thy:81`; `ch2_coherent_rt`, `:93`). `ch2_sound` (`:96-101`)
       still takes `rembed (rt_of_ctrace π) σ` as a premise.
     - The only existential statements are the necessity witnesses in
       `P/RefinedExamples.thy:1501-1577`. Each exhibits one specific trace.
     - So the soundness and stability theorems are correct implications of the form "true in
       every completion". Without existence they could hold vacuously. Existence is what makes
       "every completion" non-empty, and what lets stability be stated without a σ.
     - Proof sketch (expected cheap):
       - keep π's facts;
       - give each undated point the largest known timestamp below it, which lies in its box
         because known timestamps are sorted by the trace invariant;
       - extend past `rlength` with strictly increasing stamps.
   - Also missing: verdict growth across nested coherent families and legal growth (which needs
     coherence at both π and π'), finiteness of `rverdicts`, and read-set congruence.
5. **The representations become native in a new design, so the retrofit tricks disappear.**
   - What becomes native: first-order state (no closure chains, removing H2: 61-78% of samples,
     1.27 GB), canonical maximal runs (H3), keyed stores with real deletion, one indexed
     observation store (H4, H5), monomorphic comparisons, and checked native ints (H1).
   - What disappears: code-equation tricks, runtime certificates and coinduction twins.
6. **The online pathology must be designed in from the start.** Exact eager emission for positive
   temporal children of gates costs (live keys × window) per timestamp. Nokia ONCE measures 19.3M
   visits at [0,100] and 147M at [0,1000]. A lazy β probe takes 1.19 s against 88 s
   (`dev:PERF_AUDIT_2026-09-15.md:517-602`).

## 2. Proposed architecture (working name ParaMon; the name is decision D01)

**Scores.** A hybrid of the four candidates. Judges' totals (formal / efficiency / feasibility):

| Candidate | Formal | Efficiency | Feasibility | Total |
|---|---|---|---|---|
| A, generic network first | 8 | 6 | 7 | 21 |
| B, OOOMon first | 7 | 5 | 6 | 18 |
| C, fresh range-native core | 8 | 7 | 5 | 20 |
| D, oracle plus engine | 5 | 8 | 8 | 21 |

The hybrid takes each lens's winning element and drops the element that cost each candidate its
weakest score.

**L0 Specification, imported and never edited.**
- A new Isabelle session whose parent is Progress. The parent heap must be the whole Progress
  session, because AdequacyRefined imports CorrectRefined.
- Nothing is imported from OOOMon, so the `Base`/`ObservationSequence`/`tra`/`rtrace` name clashes
  cannot arise. OOOMon stays untouched as an oracle.
- Inherited semantics: datedness T2, Progress's bounds-only pass test (no pass-side diagonal),
  Equality bounded by heard-of, and settled pairs below `rlength`.
- Every semantic change (diagonal, T3, open tails, FALSE escapes) is its own licence campaign.

**L1 Family menu and plans, new and proven.**
- **Kernels.** Each constructor gets kernels proved inside its `coherent_rt` clause and monotone in
  the children and in π:
  - Pred: claims-only or claims plus presence.
  - AntiJoin, NegSince, NegUntil: plain, or with the Pred-guard escape.
  - Exists: exact ∀-cylinder or whole-slice gate.
  - Equality: heard-of.
  - Prev/Next and Since/Until: the RSS clauses.
  - At spec level only: the `rdec` and `killed` escape kernels, so `fam R_top = finest_rt` can be
    stated at S2.
  - Any node: empty.
- **Levels.** Each node gets one level:
  - Full: the kernel applied to the children's sets.
  - Keyed(demand): Slice plus Full restricted to a monotone, trace-determined set of demanded cells.
  - Slice: the tuple-uniform interior.
  - None: the empty set.
- **Assignment.** Levels are assigned per distinct subformula, because `S :: tra ⇒ set`.

**L2 Verified oracle and run checker (the first deliverable).**
- `SpecEval` evaluates `rverdicts` and settled-pair membership by batch for the SS, RSS and
  `finest_rt` families.
- `Check` validates a run log against a target family (mode V), or checks that an announced family
  is monotone and coherent and that the verdicts equal `rverdicts` of it (mode C).
- Both are exported as one OCaml binary.
- They depend only on L0, the S1 metatheory and the family definitions. No operator proof can stall
  them.

**L3 Verified efficient core.**
- **State.** First-order network state stepped by a primrec. No codatatype `op`, no `fun_upd`
  chains.
- **Carriers:**
  - Runs: canonical half-open maximal runs whose insert absorbs every touching run.
  - CDD (column decision diagram): a node maps one column to a value map plus a default branch, and
    leaves are runs. Columns are tuple positions in `fv_ptra` order, i.e. first occurrence (W1-Q7,
    2026-10-03; the earlier "global ascending variable order" was never what the code does), so
    unseen keys are answered exactly by the default branch.
  - KStore: tuple to runs, with bucket, interval-overlap and due indexes.
  - One shared observation store per network.
- **Wire.** A ranged verdict token `V lo hi t` and a claim token `C delta` carrying the node's exact
  settled delta as a canonical CDD.
- **One primitive, restrict-then-∀-project on the CDD.** It implements Exists, every pair-precise
  GC test, and per-key floors over unseen keys. The scalar slice floor is its Leaf case.
- **Temporal kit:**
  - shape dispatch on I;
  - one verdict run per anchor;
  - change-span and received-verdict skips;
  - settledness by hole dilation, leafwise on the CDD product;
  - per-α-key absence;
  - run-break death;
  - decided-false GC for right-unbounded Until.
- **Contract.** `step_correct_r` cut per node, with an edge mode: exact, or lagging/probe for
  positive temporal children of gates.
- **Admission and capstone.** A verified admission layer sits in front. The capstone holds from any
  coupled mid-run state, and EndToEnd-style corollaries are ported.

**L4 Later lanes.**
- Escape planes (`finest_rt` executably).
- The T3/diagonal licence campaign.
- An optional unverified Rust engine accepted per run by `Check`.
- An optional dataflow/sharded realisation.

**TimelyMon's role:**
- an oracle for per-time-point release;
- a design source;
- a claim producer through an adapter (`>ELAPSED tp @ ts<` becomes "date, then whole-slice claim").

It is not a reimplementation target on the critical path.

## 3. What "parametric settledness" means here

Settledness is a parameter at three fixation times.

| Parameter | Fixed | Proof story |
|---|---|---|
| Input claim granularity: any mix of time-point, predicate, key-slice and fact claims | per run | every theorem quantifies over every legal run |
| Propagated family: a kernel and a level per distinct subformula | per network build (a plan) | the theorems hold for every plan R in Menu(φ) |
| Carrier representation | per export | an abstract type with denotation lemmas and a swappable code datatype |

Arbitrary coherent families chosen at run time are available only through `Check` (mode C), in
the optional unverified lane.

## 4. Components and proof obligations

Corrections from the critic are applied, and anchors point at today's files.

**C1 Specification anchor and metatheory (new theory, for example `PSpecMeta`).**
- (a) `rembed_exists`. **PROVEN 2026-10-02, priority item, checked in PIDE: 114 commands, 0
  errors, 0 sorries, 0 warnings.** It holds for EVERY Progress `rtrace`, with no reachability
  hypothesis.
  - The witness is `rwit π = smap (λi. (rΓ π i, rlower π i + (i - rlength π))) nats`. It keeps
    π's facts, gives each point the greatest known timestamp at or below it, and adds one per
    step past the end.
  - Two new lemmas carry the proof:
    - `rlower_dated`: `rτ π i = Some u ⟹ rlower π i = u`, from `rτ_Some_mono`;
    - `rwit_stamp_mono`, from `rlower_mono_tp`.
  - Source: `RembedExists.thy` in the session scratchpad (section 9), importing
    `Progress.RefinedCore`.
  - Under the D03a edits (open tails) the same construction works unchanged. No facts beyond the
    data is consistent with "settled absent", and `rembed`'s third conjunct holds trivially
    because `Γ (rwit π) = rΓ π`.
  - Coherence (Ch2Probe) is a separate hypothesis and does not supply this.
- (b) `rverdicts_growth`, with coherence at both π and π'.
- (c) `rverdicts_finite` for `wf_tra` φ. This must hold despite arithmetic ExtendEq/FilterEq terms
  (`P/Base.thy:216-232, 247-257`).
- (d) `read_cong` and `gate_cong`: verdicts depend on S only at the pairs the gates read.
- (e) family growth under `rextends` for RSS and every kernel. `coherent_rt_rextends` (`:691`) is
  for a fixed S.
- (f) `settled_generic` for the structural clauses only. It is false for verdicts, because of the
  arithmetic terms.

Templates: `P/RefinedTruth.thy:970, 1451, 691, 1644, 218, 232`; `P/RefinedCore.thy:93-97, 435-440`;
`ClaimA.thy` (a pointwise bound by `finest_rt` does not give completeness).

**C2 Family menu, plan levels, instance theorem.**
- Obligations:
  - `kernel_in_clause`, `fam_coherent` for all R, `fam_growth`;
  - `fam_top` (with the spec-level escape kernels);
  - the chain SS ⊆ RSS ⊆ `finest_rt`. The "UT" family of candidate D is undefined and is removed.
  - `plan_verdicts`: if R puts the target's kernels on the gate closure G, verdicts equal the
    target's. Under RSS this needs presence at Pred inside G. The counterexample to the
    claims-only default is AntiJoin(α, Join(p, q)) with p(c) present and unsettled and q(c) settled
    absent.
  - `keyed_cong` (open question Q1, and decision D47 for well-foundedness).
- **Instance theorem.** For claims-only kernels (SS), whole-slice inputs give Leaf families at every
  node. The lift of OOOMon's `compl_set` (transcribed in `P/Ch2Probe.thy`) is contained in SS on
  T1-legal whole-slice traces.
  - It does NOT hold under RSS presence. Presence turns every fact into per-tuple settled pairs
    (`P/AdequacyRefined.thy:28-29, 35-36`).
- RSS anchors are at `P/AdequacyRefined.thy:26-60`: Pred presence at `:28-29`, Equality known at
  `:32`, AntiJoin escape at `:35-36`, Prev/Next at `:58-60`.

**C3 SpecEval.**
- Verdicts by bottom-up enumeration over π. Settled membership is computed per family by structural
  recursion.
- Exists ∀z ranges over representatives. For structural clauses these are the constants of π and
  φ plus one fresh value. For `finest_rt` they must also include every value occurring in the
  enumerated descendant verdicts, because of arithmetic terms (Q15).
- Code equations for `finest_rt` are needed: it is not executable as written
  (`P/RefinedTruth.thy:1481-1521`).

**C4 Run log and Check.**
- `.plog`: a node table hash-consed by `tra`, then per step the pin, the verdicts and the claims.
  Claims are entries with CELLS: `_` and `!{..}` columns, as in the claimmon ladder. This is needed
  for ExtendEq cylinders, Exists slices, Prev at 0 and wildcard inputs; the representation is
  decision D51.
- Mode V checks target-exact verdicts at every step. Mode C checks that the announced family is
  monotone, coherent at every prefix, and has verdicts equal to `rverdicts` of it.
- `check_sound` routes through C1 and `P/RefinedTruth.thy:970`.

**C5 Runs.**
- Canonical sorted half-open maximal runs in a balanced tree. Insert absorbs EVERY touching run.
- Operations: union, inter, diff, complement, hull, floor, next/prev uncovered, holes, overlap
  enumeration, ±1 shift, and dilation through monotone bounds.
- Exhaustive set-reference tests come first: universe ≥ 9 points, ≥ 5 runs. TimelyMon's
  `merge_left` defect failed 23,792 of 745,472 cases and was hidden by an 8-point universe
  (commit 4e51173a).

**C6 CDD pair carrier (abstract type `pclaim n`, arity by typing).**
- Shape: `Leaf runs | Node col (value ⇒ CDD) default`, reduced and canonical.
- Operations:
  - sparse apply, O(|Δ| log |partner|);
  - relocation by level skipping where the child-to-parent column map is monotone, and by the
    proven reorder (`creorder`) where it is not (W1-Q7: first-occurrence order makes the β side of
    Union/Join/AntiJoin/binary temporal nodes non-monotone in general);
  - Pred preimage: a Const selects a branch, and a repeated Var descends both positions with one
    value;
  - wildcard cylinder for ExtendEq, never the image, which would be a diagonal;
  - ∀-projection, restrict-by-partial-key and floor.
- No size bound is proved. A measured prototype must precede commitment (decision D16, Q2).

**C7 Keyed stores and indexes.**
- KStore with exact-delta insert.
- A bucket index by projected columns, for Join's shared columns and AntiJoin's β key.
- A balanced interval-overlap index (an augmented RBT that enumerates). HOL's `Interval_Tree.thy`
  is unbalanced and only answers yes/no.
- An exact due index, with no pacing and no doubling. `dev:src/operators/due_clean.rs:1-18` still
  paces.

**C8 Shared observation store.**
- One per network, with `wf_obs_seq` as typedef invariant.
- Insert returns the two-sided change span.
- Queries: box, dated runs, heard-of maximum, live window, obs GC cut.
- Every floor and cut carries a datedness conjunct (decision D44). Without it, a late timestamp
  below the floor can newly settle pairs.
- The heard-of maximum also advances on Val pins (`P/RefinedCore.thy:128-129`;
  `P/EqualityRefined.thy:95-99`), so Equality and Once hooks fire on Val as well as TS.

**C9 Node contract, composition, capstone.**
- `node_ok_C(mode, Ret)`: invariant preserved; `rvalid_outputs` at the node's announced set;
  `VV ⊆ VV'`; verdict delta = `VV' − VV`; exact claim delta.
- Retention is a parameter `Ret`: `live_only` for new stations, `True` for `build_r`. As first
  written, the `build_r` reference instance was impossible, because `union_op_r` never prunes
  `X` (`P/UnionRefined.thy:18-28`). Decision D49.
- **Lagging mode.** The child withholds announcements too. The gate obtains both truth and
  settledness by probe and derives its own claims (decision D46). Equality "at announced pairs"
  alone forces full emission before every announcement (`P/BaseRefined.thy:522-524`).
- **Composition** under one fixed timestamp order (decision D48). Progress's `comp_op_r` is
  top-down: the parent consumes the TS first (`P/BaseRefined.thy:500-506`).
- **Capstone** from any coupled mid-run state, plus ported corollaries (`O/EndToEnd.thy:407-726`).
  `laws_for φ` is dropped if the carrier is a concrete abstract type (decision D17).
- **Reference instance.** The `build_r` stations satisfy `node_ok` with `Ret = True` under
  Progress's order. The RSS capstone then reproduces `monitor_correct_build_r`
  (`P/EndToEndRefined.thy:669`).

**C10 Admission boundary.**
- A verified total function, the identity on legal input. It checks `rvalid_pin` in full,
  including the timestamp box test (`P/BaseRefined.thy:37-40`).
- Modes: reject-and-report, and clip/park.
  - Clip/park clips the already-settled part, parks the part beyond `rlength` as a pending tail,
    and treats WATERMARK as exclusive.
  - Watermarks commonly run ahead of the data, which `rvalid_pin` makes illegal. So the default
    mode for watermark tokens is a decision (D29).
- Its state must be bounded (decision D45).

**C11 Relational stations.**
- Pred: a stateless preimage plus `pred_match_tsubst` (`P/ClaimGeneric.thy:41`).
- Equality: one ranged token per heard-of advance.
- FilterEq/ExtendEq: compiled attribute plans.
- Union: a dedup KStore.
- Join: shared-column buckets.
- AntiJoin: α parked per β key, with interval-overlap release.
- Exists: the cylinder, or the whole-slice variant.
- Pair-precise GC, every test being restrict-then-∀-project:
  - An AntiJoin β entry dies on the ARITY-RESTRICTED slice test. Progress's
    `∀w. (w,i) ∈ dn 1` never holds on arity-pure claims.
  - AntiJoin α tuples leave only by release or filter.

**C12 Prev/Next.** A tp-keyed pending store and the RSS precise clause, so a TS hook can announce.
Prev at 0 settles the whole slice once 0 is dated.

**C13 Temporal kit.**
- Shape dispatch on I.
- Per β key: anchors with emitted runs. Per α key: evidence runs plus the settled slice read from
  the child CDD, exact for unseen keys.
- Overlap and due indexes.
- Verdict per anchor j: one run `[max(j, A'(j)), min(B'(j), e_α(j))]`.
- Settledness by hole dilation, incremental on claim support and on the TS span. It is never a
  difference of two full sweeps.
- Neg variants: per-α-key absence.
- Per-key floors with datedness. Run-break death keeps the LATEST β witness.
- Decided-false GC for `Until[a,∞)`. An anchor is dropped only when α is settled-false at some
  k ≥ i at that key AND β is settled with no witness on [i,k].
- Once/Eventually are build-time pattern recognition of `Since/Until (Equality c c)`; the
  imported `tra` has exactly 14 constructors. α settled is the heard-of prefix.
- The station representation must support probes from birth if D21/D46 pick lagging mode.
  Otherwise S15 re-opens S12.

**C14 Network, export, frontend.**
- Native checked int (fail-stop beyond 2^62) plus a Zarith cross-check build.
- Monomorphic tuple comparison.
- Input: the claimmon ladder (`c`, `ct`, `cp`, `cv`), `wm W`, the TimelyMon ELAPSED adapter and
  MonitoringFace OOO_CSV.
- Printers: pointwise, ranged, TimelyMon-style and canonical CDD claims.
- MFOTL input and a verified translation are decision D42.
- The conformance battery includes arity-0 cases; that trap crashed closed policies before
  2dd161d.

**C15 Validation infrastructure.**
- A per-fact/per-predicate/mixed claim generator. None exists anywhere today.
- Oracles: SpecEval and Check on every run; claimmon at RSS on its feasible domain; OOOMon on the
  decided slice; VeriMon on completed traces (MonPoly `-nofilteremptytp -nofilterrel`); TimelyMon
  for per-time-point release.
- Metamorphic laws.
- The 11-workload matrix extended with Wikimedia and Nokia claim traces.
- MonitoringFace registration.

**C16 Escape planes (later).** Positive sibling planes compute `rdec`, which reaches `finest_rt`
executably. They need Q7.

**C17 Unverified throughput lane (optional, later).**
- A single-threaded Rust crate from TimelyMon `development` 4a0ba6c9, which carries both
  `merge_left` fixes, unpushed.
- u64 time-points and arena allocation. The allocator is 18-69% of TimelyMon busy samples.
- It writes `.plog`, accepted per run by `Check`.

## 5. Operator-by-operator waves (D54; this supersedes the stage table in 5.2)

**D54, the user's directive (2026-10-02).** "We start operator by operator to make sure each
optimisation is represented correctly." The work is organised as WAVES, one constructor (or one
tight pair) per wave. Each wave lands the constructor end to end, together with every
optimisation it is the first to need. Shared machinery is introduced at the first operator that
uses it, never in bulk.

**How the fragment grows.** A structural fragment predicate `frag_k φ`, closed under
subformulas, grows by one constructor per wave. Every theorem is stated under it, so the tree is
sorry-free at the end of every wave. The range track's `rfragment` is the precedent (`spatial`
must be STRUCTURAL, not a top-level check).
- The specification is transcribed and edited in full at F0. It is only definitions, so that is
  cheap.
- Its proof cases are discharged wave by wave.

### 5.1 Definition of done for every wave ("represented correctly")

1. **Specification.** The constructor's cases of the edited soundness/completeness induction,
   frozenness, verdict growth and family growth, on `frag_k`.
2. **Family.** Every kernel offered for the constructor is proved inside its licence clause and
   monotone.
3. **Optimisation ledger.** Every optimisation introduced in the wave has a representation lemma
   tying it to the abstract object it stands for: a denotation, a lookup equation, or a
   refinement of a set or map. Before the proof, the executable form passes an exhaustive
   set-reference test (universe ≥ 9 points, ≥ 5 runs). That test is design input only.
4. **Station.** `node_ok` in exact mode, plus the operator's OWN retention property, defined in
   its wave (D49). Each timestamp-reading station also proves its local cut lemma for its own
   store copy (D22).
5. **Capstone and export.** The fragment capstone holds over the network built from the stations
   so far. The exported binary runs the fragment, and the conformance battery includes arity-0
   cases.
6. **Testing (revised by D35).** No per-wave differential testing. One MonitoringFace campaign
   runs at the end, after the last wave.

**Shape of a wave (revised by D38).** Prove Progress's `build_r` station for the constructor
against `node_ok`. Then apply the wave's ledger as an ordered sequence of refinement steps, one
optimisation per step, each step proven to preserve `node_ok`, ending at the range-native
station.

### 5.2 Waves and their optimisation ledgers

IDs refer to `O/PLAN_TIMELYMON_REPRESENTATIONS.md` (S, M, O, T, N, U, W) and to the components in
section 4 (C).

| Wave | Constructor(s) | Optimisations introduced, each with its representation lemma |
|---|---|---|
| F0 | none (foundations) | branch, session, naming convention; the edited specification as definitions (D03); `frag_0`; first-order network state stepped by a primrec (M1 natively: no closure chains); the node contract and composition under the fixed TS order (C9, D48); native checked int and monomorphic comparisons (N1, N2, N6; D31); the wire data constructors `V lo hi t` and `C delta` (W1); runs with every-touching-run insert (S1/C5); the observation-store core: insert, box queries and the heard-of maximum, which admission needs (C8 subset) |
| W1 | Pred | the CDD core: Leaf/Node, union/inter/diff, emptiness, preimage with Const branches and repeated-Var descent (C6); `pred_match_tsubst`; the admission boundary in reject and clip/park modes with bounded state (C10; D29, D45) |
| W2 | Equality | heard-of high-water mark; one ranged token per heard-of advance (W, route-L analogue); hooks on Val and TS (D48 exercised) |
| W3 | FilterEq, ExtendEq | attribute plans compiled once (N3, N4); the CDD wildcard cylinder for ExtendEq; evaluation once per range |
| W4 | Union | KStore with real deletion (M2); relocation plans; joint delta = CDD intersection after relocation; pair-precise set-shaped GC (M4); one claim per canonical delta (S5 native) |
| W5 | Join | shared-key bucket index (N5); JOIN relocation on the CDD; the first use of restrict-then-∀-project (GC by partner-slice test); join by range intersection (W route S) |
| W6 | AntiJoin | per-valuation gate; α parked per β key; the balanced interval-overlap index for release (C7); the arity-restricted slice test for β-GC; the anti-join split of α ranges against β's settled set (W); kernel options per D07 |
| W7 | Exists | exact ∀-cylinder on the bound variable's column (not in general the top one, W1-Q7), plus the whole-slice kernel (D14); stored child claim; dedup GC by cylinder membership |
| W8 | Prev, Next | the full observation store: indexed, with change spans and TS hooks (O1, O3); the pending store (U2); the ±1 shift on runs and CDD; the Prev-at-0 slice under the D15 clause |
| W9 | Once (D09/D50 constructor) | α-free temporal kit core: shape dispatch (T4); run-level per-anchor verdict (C13); change-span selector (O4); received-verdict skip (O5); settledness by window run queries and hole dilation under T3 (S2, S3, S6, U4); per-key floors with box-determination (D25, D44); exact due index (M6, C7); observation GC (U1); run-valued outputs (T7) |
| W10 | Since | the α side on top of W9: `pseq` as runs (T1, T5); Sats list fixes (T2); α-arrival locality (T6); run-break death keeping the latest witness (M5); single ascending merge (U3); the pass-side diagonal case split (D06) |
| W11 | Eventually (D09/D50 constructor) | the future mirror of W9; the `wm_until_op` closed form (S4); open-tail finality settling right-unbounded windows under T3 (D43) |
| W12 | Until | the future mirror of W10; decided-false GC for `[a,∞)` (D27, to be re-checked under T3 and open tails) |
| W13 | NegSince, NegUntil | per-α-key absence with the anti-sequence as runs (T3 e/f); per-key α ceiling; the `synth` bridge restated per key; pinned regressions `NEGSINCE_hull_ne_RNEGSINCE` and the `tps_top` counterexample |
| W14 | network-wide | the lagging/probe edge mode for positive temporal children of gates (D21, D46); the plan builder (levels; Keyed per D47) |
| W15 | network-wide (later) | escape planes reaching `finest_rt` (C16, D28) |

**Order rationale.** Each wave depends only on carriers already proven:
- W1 needs only runs and the CDD core.
- W4 adds stores.
- W5 adds the projection primitive that W6, W7 and the temporal floors reuse.
- W8 completes the observation store that W9-W11 need.
- The negated operators come after both positive temporal operators, because they share
  `since_ok`/`until_ok`-style machinery.

Merging the four temporal operators into one wave is an option. Splitting them keeps each wave
reviewable.

### 5.3 Superseded stage table (kept for traceability)

This is the critic's corrected order. Each stage names the decisions that block it.

| Stage | Establishes | Depends on | Blocked by |
|---|---|---|---|
| S0 Branch, session skeleton, decision record | A session whose parent is Progress, with the imported theorems available unchanged | none | D01-D04, D09, D50 |
| S1 Metatheory (C1) | Every exact-delta statement about a coherent family is non-vacuous and monotone; verdicts depend on settledness only at gate-read pairs | S0 | D05, D06, D10 |
| S2a Family definitions and spec-level menu | SS, RSS and `finest_rt` with spec-level escape kernels are coherent and monotone; `fam_top = finest_rt`; the chain holds | S1 | D07, D11, D12, D14, D15 |
| S3 SpecEval (C3) | The first pair-granular oracle for temporal formulas, proven equal to the specification | S1, S2a | D31, D51 |
| S4 Check, run log, generator (C4, C15) | Any run of any implementation can be validated; legal mixed-rung claim traces exist | S3 | D08, D20, D35, D43, D51 |
| S5 Runs (C5) | One canonical time carrier, set-exact by proof and by exhaustive tests | S0 | D10 |
| S6 CDD prototype, size profile, then abstract type (C6) | A finite canonical pair carrier, with sizes measured on generator traces before commitment | S4, S5 | D16, D17 |
| S2b Plans and instance theorem | `plan_verdicts`, `keyed_cong`, the whole-slice instance theorem (SS), leaf closure | S2a, S6 | D13, D41, D47 |
| S7 Node contract, composition, reference instance (C9) | The contract admits GC, fresh deltas, ranged and reordered emission, and lagging edges; `build_r` satisfies it | S2b, S6 | D08, D20, D21, D26, D38, D46, D48, D49, D52 |
| S8 Stores, indexes, observation store (C7, C8) | O(log n + hits) lookups; floors and cuts defined with datedness; live-window convexity proven first (Q3) | S5 | D19, D22, D44 |
| S9 Admission (C10) | The capstone's legality hypothesis is discharged for every accepted raw stream | S1, S6, S8 | D05, D10, D29, D45 |
| S10 Relational fragment (C11) | The first verified efficient executable network, with per-pair release at AntiJoin and exact retention | S4, S7, S8, S9 | D12, D13, D14, D19, D25, D30, D31, D32, D42 |
| S11 Prev/Next (C12) | Exact pair deltas, including TS-driven settledness | S8, S10 | D15 |
| S12 Temporal kit (C13) | The whole fragment is verified; temporal work is proportional to the entries touched; retention is bounded where evidence permits | S8, S10, S11 | D21, D23, D24, D25, D27, D33, D44, D46 |
| S13 Capstone, export, frontend (C14) | The binary is the proven network, up to the declared trusted base | S12 | D18, D30, D31, D34, D39, D42 |
| S14 Campaigns and measurement (C15) | Acceptance relations hold on the extended matrix; the first cost profile of parametric settledness | S13 | D35, D36 |
| S15 Lagging/probe mode | Online wide-window consumers cost proportional to probes | S12 | D21, D46 |
| S16 Escape planes (C16) | `finest_rt` achieved executably | S13 | D28 |
| S17 T3 and pass-side diagonal licence | A second licence: new `ooomon_rt` and `coherent_rt`, a new sound/complete proof, and S1/S2 redone against it | S2a, S12 | D05, D06 |
| S18 Rust throughput lane (C17), optional | TimelyMon-class constants, guaranteed per run by Check | S4, S14 | D02, D36, D37 |
| S19 Dataflow/sharded realisation, optional | Multi-worker execution | S18 | D40 |

## 6. Decision register

53 decisions in all: D01-D41 from the synthesis, plus D42-D52 that the critic found missing
(D53 is merged into D29).

### Decision log

| ID | Decision (2026-10-02) | Note |
|---|---|---|
| D01 | DECIDED: a new session in this repository on a new branch, parent session Progress, no OOOMon import | as recommended |
| D02 | DECIDED: the formalisation IS the verification; no runtime oracle | Overrides the synthesis. See the consequences below. |
| D03 | DECIDED: transcribe and edit the specification at birth | Overrides the synthesis. Which edits it makes is the clarifying question D03a. |
| D04 | DECIDED: input granularity per run, family per plan at build, carrier per export | as recommended |
| D54 | DECIDED: operator by operator; one wave per constructor, each with its own optimisation ledger and sorry-free on a growing fragment | user directive; section 5 restructured |
| D03a | DECIDED: the edits at birth are the pass-side diagonal, T3 box-determined settledness and open tails (finality). Decided-FALSE escapes are NOT included. | This settles D05 = T3, D06 = diagonal and D10 = open tails. |
| D08 | DECIDED: `step_correct_r` cut per node | as recommended |
| D09/D50 | DECIDED: the 14 constructors PLUS dedicated Once and Eventually constructors, each with α-free semantics and its own settled clause. Aggregations and LETPAST stay out. | Overrides the patterns recommendation; adds two waves. |

| D07 | DECIDED: SS (claims only) is the default family; RSS (presence plus Pred-guard escapes) is opt-in per gate; `finest_rt` per gate later (W15) | as recommended |
| D12 | DERIVED from D07: claims only by default; presence only at Pred nodes inside the gate closure of an RSS-opted gate | follows from D07 |
| D11 | DECIDED: Equality settled = heard-of (`known`); claims do not make a point heard of | as recommended; `known` is transcribed unchanged |
| D14 | DECIDED: both Exists kernels in the menu, chosen per node; the exact ∀-cylinder is the default | as recommended |
| D43 | DECIDED: end of stream = one open-tail finality claim (every not-yet-settled fact at every point) | as recommended. CORRECTED twice: without a FALSE-side kill it would not settle future windows reaching past the data; F0-Q1 was then DECIDED (a), so with `pdecF` it DOES settle them (every completion has no facts beyond the data). This departs from prefix-reading monitors (MonPoly, VeriMon); see W1-Q3. |

| D31 | DECIDED: native checked int (fail-stop beyond 2^62) plus `divmod_nat` in the trusted base, with a Zarith cross-check build kept | as recommended |

| D20 | DECIDED: ranged verdict token `V lo hi t` plus one claim token carrying the exact settled delta as a canonical CDD; timestamps reach stations through the store, not along edges | as recommended. A range is emitted only for already-decided time-points and is never grown by waiting. |
| D48 | DECIDED: bottom-up timestamp processing (children react first, the parent re-examines last), with the store updated before any station | Changes the synthesis's top-down recommendation. D38 (`build_r` satisfies the contract) needs a commutation lemma or an adapter. |
| D52 | DECIDED: per-token contract plus a proven batch refinement. A batch is only input already in hand and closes as soon as nothing more is immediately available, so nothing waits for input. | as recommended, with the user's out-of-order constraint made explicit |

| D22 | DECIDED: per-station timestamp copies with local cuts | Overrides the shared-store recommendation. Each reader (Equality, Prev/Next, the temporal stations, admission) holds its own instance of one verified store type and cleans it with a station-local lemma. The driver inserts each timestamp into every copy, and each insert reports its change span. C8 becomes "one store TYPE, many instances". |
| D17 | DECIDED: the carrier is an abstract type with denotation lemmas and a swappable `code_datatype`; no locale; `laws_for φ` is dropped | as recommended |
| D49 + D26 | DECIDED: retention is defined PER OPERATOR, inside its wave. There is no global retention rule in `node_ok`. | User: "way too specific to have a global rule". Each wave's definition of done (5.1, item 4) states that operator's own retention property next to `node_ok`. The `build_r` sanity check (D38) needs no retention parameter. |

| D01 names | DECIDED: session `ParaMon`, branch `paramon`, cut from 17b943a | the branch has not been created yet |
| D16 | DECIDED: CDD carrier, prototyped and measured in W1 before its proofs: exhaustive set-reference tests and a size profile on generated per-fact claim traces (design input). A fallback is named if sizes blow up: a shared-node DAG, or simpler cells. | as recommended |
| D29 | DECIDED: claims are clipped to their fresh part (claim minus already settled: clip, never drop); duplicate facts and out-of-box timestamps are rejected and reported. With open tails, watermarks ahead of the data are legal, so no park mode is needed. | as recommended, simplified by D03a |
| D45 | DECIDED: bounded admission state: facts only at not-yet-settled pairs, the input settled set as a CDD, and admission's own timestamp copy (D22) keeping the stamps around every undated gap | as recommended |

| D42 | DECIDED: a verified MFOTL translation. OOOMon's `Translation.thy` (`tra_of`, satisfaction and free-variable preservation) is transcribed against Progress's `mfotl_of_tra`, extended to Once/Eventually, and exported with the core. `tra` s-expressions are accepted directly as the interim input. | as recommended |
| D30 | DECIDED: input is the claimmon ladder (`c`/`ct`/`cp`/`cv`, `_` and `!{..}` cells), `wm W`, the TimelyMon `>ELAPSED` adapter and MonitoringFace OOO_CSV; printers are pointwise, ranged `@A-B`, TimelyMon style and canonical CDD claims | as recommended |
| D35 | DECIDED: MonitoringFace only, once at the end, after the last wave; no per-wave differential testing | Overrides the per-wave recommendation. The D16 carrier prototype tests remain, because they are design input for the carrier, not testing of the monitor. |
| D38 | DECIDED (interpretation to confirm): Progress's `build_r` station FIRST, then adapt its data structures step by step to range-native ones | User: "first, but we want to adapt the data structures, i.e. range-native". Each wave opens by proving Progress's station for that constructor against `node_ok` (under the D48 order and the edited spec). It then refines the station one optimisation at a time toward the range-native form, each step proven to preserve `node_ok`. The ledger in 5.2 becomes an ordered refinement sequence per operator. Temporal stations need re-proof against the edited spec (T3, diagonal) before refinement starts. |

| D38 | CONFIRMED: each wave = the `build_r` station first, then stepwise refinement to range-native | |
| D23 | DECIDED: refine Progress's temporal stations (`since_op_r`/`until_op_r`/`neg_op_r`). They are re-proved against the edited spec (T3, diagonal), then refined stepwise to the run-level per-anchor design. | as recommended |
| D25/D44 (+D27) | DEFERRED INTO THE WAVES: clean-up floors are part of each operator's rework, because a different settledness granularity changes clean-up significantly. There is no up-front floor rule. | User: "That is part of the rework". Same principle as D49. Decided-false GC (D27) goes the same way. |
| D15 | DECIDED: T3 clause for Prev/Next. (v,i) is settled once the box test between i and its neighbour is determined: settled false if it fails; if it passes, β must be settled at the neighbour. A timestamp can announce through the hook; Prev at 0 is settled outright. | as recommended |

| D21/D46 | DEFERRED to the temporal waves (W9-W13) | user choice |
| D13/D47 | DEFERRED to W14 (plan builder). Stations are built with full families until then. | user choice |
| D19, D24, D18, D28, D32, D34 | DEFERRED into their owning waves; the options and recommendations in this register are input to the wave design | user choice |

| D41/D39 | DECIDED: a tree network with duplicate stations at birth; sharing comes later as ONE network-level refinement theorem ("merging equal subtrees preserves outputs"), with no station proof touched. Settledness is per distinct subformula, as the spec requires. | as recommended |
| rembed placement | DECIDED: `RembedExists` becomes the FIRST theory of session ParaMon at F0, adapted to the edited open-tail trace. Progress stays untouched. | |

| F0 naming | DECIDED: transcribed and edited definitions get NEW prefixed names (for example `ptrace`, `pmon`, `pcoherent`, `ptra`), so nothing clashes with the Progress parent | as recommended |
| F0 build_r | DECIDED: each wave starts by TRANSCRIBING Progress's station onto ParaMon's types and proving it against `node_ok`, then refines step by step. There is no type bridge. | as recommended. This is near-mechanical for non-temporal operators because `node_ok` is stated over token denotations. |
| F0 translation | DECIDED: `tra_of` and its theorem are set up in F0 under the fragment predicate; each wave adds its constructor's case | as recommended |
| F0 metatheory | DECIDED: all spec theorems (soundness/completeness, stability, licence lattice, `finest_rt` top, family growth) are STATED in F0 under the fragment predicate; each wave discharges its constructor's clause-wise cases | as recommended |

**F0 contents (agreed 2026-10-02), in order:**
1. Branch `paramon` from 17b943a, a `ROOTS` entry, `session ParaMon = Progress`, one cold Progress heap build, and the prefixed naming convention.
2. Type layer: `ptra` (16 constructors), the open-tail trace and its accessors, the input protocol with the timestamp box test, and trace extension.
3. Specification definitions: `pmon` with the pass-side diagonal, the T3 licence `pcoherent`, `finest`, the structural fragment predicate, and every main theorem stated under it.
4. Operator-independent trace lemmas, `RembedExists` first (adapted to open tails), then box, heard-of and T3 frozenness basics.
5. The contract `node_ok` over token denotations (no retention); wire datatypes `V lo hi t` and `C`, with the abstract pair-claim type (CDD representation in W1).
6. The first-order network, the bottom-up TS order, the composition theorem proved once (from any coupled mid-run state), and the batch refinement.
7. The runs carrier and the timestamp-store type (one type, one instance per reader).
8. The export skeleton: native checked ints plus a Zarith build, and monomorphic comparisons.
9. The `tra_of` translation skeleton under the fragment predicate.

**F0 progress (2026-10-02).** Branch `paramon` (from 17b943a). `ROOTS` gains `ParaMon`. Session
`ParaMon = Progress` builds in batch with EXIT=0, sorry-free, warning-free. Each theory below is
also checked clean in PIDE:

| Theory | Lines | Content |
|---|---|---|
| `PSyntax` | 138 | `ptra` (16 constructors, P-prefixed), `mfotl_of_ptra` (Once/Eventually as Since/Until with TT), free variables, `wf_ptra`, `psat` |
| `PTrace` | 759 | the open-tail `ptrace`, transcribed from RefinedCore with the length bound on settled pairs dropped; 64 definitions/lemmas, name gate passed, all proofs transfer unchanged |
| `PEmbed` | 66 | `pembed_exists` for every `ptrace` (witness `pwit`) |
| `PProtocol` | 454 | `ppin` (`PVal`/`PAdv`/`PTS`), `pvalid_pin` with claims bounded only by freshness, `pext`/`pexts`, `pext_pextends` |
| `PSpec` | 213 | DEFINITIONS: `pitest`/`putest` (pass-side diagonal), `pmon`, `pdec`, `pkilled_past`/`pkilled_fut`, the T3 licence `pcoherent`, `pfinest`, the fragment `pctor`/`pfrag`/`pdone` (`pdone = {}`) |

**Update (later on 2026-10-02).** Done since the table above:
- `PSpec` split into 16 named clause definitions (`pcoh_Pred` ... `pcoh_Eventually`), so
  projections are cheap. A single 16-conjunct `fastforce` spun for more than 10 minutes.
- `PSpec` window clauses rebuilt per candidate with `pdecF`. The all-or-nothing kill escapes are
  subsumed and removed.
- `PMeta` (`pcoherent_pfinest` and `pfinest_top` for ALL constructors; `psound_complete` stated on
  `pfrag pdone`; `pverdict_stable` derived generically from it and `pembed_exists`).
- `PTranslation` (`ptra_of`, with Once/Eventually recognised as `Since/Until (Neg FF)`; patterns
  kept two levels deep, because deeper ones made the function package explode). Preservation is
  stated on the fragment.
- `PRuns` (canonical maximal runs, an insert absorbing every touching run, the abstract type
  `runs`).

Whole session: 9 theories, 2,229 lines; batch EXIT=0; no sorry/oops; uncommitted on `paramon`.

Remaining F0 items, moved into the leaf waves because their shape is decided by the first
stations:
- the contract `node_ok`, the wire datatypes, the network and the composition theorem (W1, with
  Pred);
- the timestamp-store type (W1, because admission's box test needs it);
- the export skeleton (W1, with the first exportable station).

**F0-Q1 (DECIDED (a), 2026-10-02; implemented as `pdecF` in `PSpec`): FALSE-side information at the end of stream and for claims ahead of the data.**
See the D43 correction. Options:
- (a) An S-free semantic falsity kill for window candidates:
  `pdecF π v j φ ⟷ (∀σ. pembed π σ ⟶ ¬ psat σ v j φ)`.
  - It retires a future or past candidate whose β (or a window α) is false in every completion.
  - It is S-free, so the lattice and the stability theorems survive.
  - It is monotone under growth, because embeddings only shrink.
  - Operators compute an under-approximation of it.
- (b) The same falsity escape at EVERY constructor. Its top is then the semantic frontier.
- (c) No change: windows reaching past the data stay unsettled at the end of stream.

**Leaf design decisions (W1 Pred, W2 Equality), 2026-10-02:**

| ID | Decision |
|---|---|
| L1 contract | Set-level exact deltas per input token. The state invariant is preserved; emitted verdicts, as denoted pairs with ranges expanded, equal the new verdicts exactly; emitted claims equal the new settled pairs exactly; outputs are legal (no verdict at an already-claimed pair, claims fresh); verdicts are never retracted; plus the operator's own retention property (D49). Stated on denotations, so ranged tokens and CDD claims need no separate simulation. |
| L2 Pred kernels | Both are built in W1: claims-only (SS; stateless, because a fresh claim's preimage is already an exact delta) and presence (RSS; Progress's station with presence store `P`). Each is proven against the contract; the plan builder (W14) chooses per node. |
| L3 input claims | The FACT CDD: the same carrier with two extra top levels, predicate name and then arity, before the argument columns, each level a value map plus a default. Pred's preimage is a restriction to (name, arity, constants), and repeated variables descend both positions with one value. |
| L4 Pred retention | The presence store `P` holds exactly the present-but-unsettled pairs. An entry dies when an input claim covers it. Theorem: `P = present − settled`. |
| L5 Equality (PROPOSED, to confirm) | The station keeps the heard-of high-water mark `n` (Progress `equality_op_r`). On ANY fact or timestamp at i ≥ n it emits one ranged verdict `V n (i+1) w` per witness tuple (at most one, by `wf_ptra`) and one whole-slice claim for [n, i+1). It sees every input token. |

**W1 progress (2026-10-02).**
- **Step 0, `PWire`:** the token type `pout = OV lo hi t | OC set`; the denotations `pverds` and
  `pclaims`; the threaded legality `pvalid_outputs`; and the leaf contract `pleaf_ok`. The
  contract is L1 plus "settled pairs never shrink".
- **Steps 1-3, `PPred`:** both kernels proven against the contract.
  - `pred_c_ok`: claims-only, stateless.
  - `pred_p_ok`: presence, with the L4 retention invariant `P = present − pred_cl`.
  - Both emit ranged (single-point) verdict tokens.
  - They rest on four ingredients: matching is injective on Var/Const patterns
    (`pmatch_args_eq`); the delta lemmas `pred_present_Val/Adv/TS` and `pred_cl_Val/Adv/TS`; the
    disjointness lemmas `ppre_disj`, `pred_new_present_disj` and `pred_new_cl_disj`; and the
    membership lemma `pred_new_mem`.
- The session builds with EXIT=0: 10 theories, 2,662 lines, sorry-free.

- **Step 4a done.** `PRuns` carries open tails: the type `runs` is canonical finite runs plus an
  optional `[t, ∞)` tail with every finite run strictly below it. It provides `absorb` (fold
  touching runs into the tail; `absorb_inv`), `oins`/`otail` with their correctness lemmas, and
  the lifted `runs_ins`/`runs_tail`/`runs_set` lemmas.

- **Step 4c done (semantic core, executable preimage).**
  - `PClaim` (new, before `PProtocol`): the abstract carriers `'a fclaim` (fact claims) and
    `'a pclaim` (pair claims), set-copy typedefs with denotations `fcset`/`pcset`, plus the lifted
    `pc_empty`, `pc_union`, `pc_minus` (decision D17).
  - The wire now carries them: `PAdv "'a fclaim"` in `PProtocol` (`pvalid_pin`/`pext` read
    `fcset A`), `OC "event_data pclaim"` in `PWire`. `PPred` stations use the lifted `pc_pre`,
    `pc_new`; `pred_p_ok`'s invariant is `pcset P = present − pred_cl`. Every dependent theory
    re-checked green without proof changes beyond the statements.
  - `PCdd`: `ptsubst` + `ppred_match_tsubst` transcribed (prefixed); `ppre_tsubst` (the pull-back
    of ANY fact set through the substitution); `datatype 'a cdd = CLeaf runs | CNode nat
    "('a × 'a cdd) list" "'a cdd"` with column KEYS (level skipping, repeated tests allowed);
    total `cmem` (a column beyond the tuple takes the default); `cpull` (Const selects a branch,
    Var becomes a test of its node column, a repeated Var tests the same column twice);
    `cmem_cpull`; the fact diagram (`fcdd`: name level, arity level, argument diagram) with
    `fsem`; theorem `ppre_fsem`: restrict-then-pull denotes `ppre p ts (fsem F)` exactly.
  - `FCl`/`PC` are the `code_datatype`s of the carriers; `pc_empty_code`, `pc_pre_code` (abort
    outside Var/Const patterns). `export_code pred_step_c` succeeds.

Next:
- Step 4: the CDD claims.
  - (4a, done) extend `PRuns` with an unbounded final run for open tails.
  - (4b, done) prototype + tests + size profile; results below.
  - (4c, done) the abstract claim types, the fact CDD and the preimage.
  - (4d, done, correctness-first) `PRuns`: `obuild` (canonicalise any interval list by verified
    insertion), `ounion`, `odel`/`otrunc`/`ominus`, `onull`, `omem`, lifted `runs_union`,
    `runs_minus`, `runs_null`, `runs_mem` (`code_unfold` for membership). `PCdd`: `cpath` and
    `pc_new_code`; `cleaf` (the leaf a tuple reaches; `cmem_cleaf`), `cbind`, `capply` by GRAFTING
    (exact for any column order), `csem_union`, `csem_minus`, `cnull`, `pc_union_code` (an empty
    side adopts the other's arity), `pc_minus_code`. `export_code pred_step_c pred_step_p`
    succeeds. Batch build EXIT=0 in 0:24, 12 theories, 3,583 lines, sorry-free.
  - (4e) the canonical form as a proven refinement of the grafting apply.
    - W1-Q1 DECIDED 2026-10-02: PLAIN encoding first (ordered, reduced, then the sparse apply the
      prototype tested), XOR-delta later as its own refinement step after its operations are
      prototyped (D38).
    - W1-Q2 DECIDED 2026-10-02: the time-point index (tp → keys whose branch touches it) is
      decided PER WAVE, if needed (like GC floors and retention).
    - **4e step 1 done (2026-10-02), `PCddCanon`:** `cord` (columns strictly increase along
      paths), `cred` (non-empty, distinct keys, no branch structurally equal to its default),
      the reducing constructor `mknode` (`cleaf_mknode`), the ordered apply `oapply` (tests the
      smaller top column, recurses on cofactors) with `cleaf_oapply` (SAME leaf pair as grafting,
      no precondition), `cord_oapply`, `cred_oapply`; `runs_inter`; `creorder` (a node becomes
      the union of its key slices and its default slice) with `cleaf_creorder` (same leaf set),
      `cord_creorder`, `cred_creorder`. Code now uses `oapply` for `pc_union`/`pc_minus` and
      `creorder ∘ cpull` for `pc_pre` (`code drop` + new equations; grafting stays proven).
      `runs` got an executable structural `equal` instance (`PRuns`). Export of both Pred
      stations succeeds; batch EXIT=0, 13 theories, 4,066 lines, sorry-free.
    - **4e step 2a done (2026-10-02), `PCddShort`:** operation descriptor `rop` (`ropr` on runs,
      `ropS` on sets); O(1) leaf tests `cisE`/`cisF` (`runs_full` added to `PRuns`); shortcut
      table `cshort` (`cshort_sound`, `cshort_cases`); `sapply` = the ordered apply with the
      shortcut checked in the two mixed node/leaf equations (they are the only places it can
      fire); `cleaf_sapply` (set-level, no precondition), `cord_sapply`, `cred_sapply` (reduced
      in, reduced out: a shortcut returns an operand), `csem_sapply`; code for `pc_union` and
      `pc_minus` now uses `sapply`. No equal-operands shortcut: without hash-consing it costs a
      structural comparison per call. Batch EXIT=0, 14 theories, 4,428 lines, sorry-free.
    - **4e step 2b done (2026-10-02), `PTcdd` (1,146 lines):** `'a tcdd = TLeaf runs | TNode nat
      "('a, 'a tcdd) rbt" "'a tcdd"`; every operation takes an explicit comparator (no locale, so
      code equations carry no premise). `tleaf` (total semantics); `tcdd_of` (list diagram to
      tree, reducing; `tleaf_tcdd_of` structural); `tupd_fold` (lookup after folding
      insert/delete over distinct keys); `tplan` (shared base map + visited keys from the
      COPY/DROP/COMPUTE class of each side; keys in both maps come from the library's join-based
      intersection `tinter`, the COPY/COPY base from its union `tunion`, so no size comparison is
      needed); one recursive call shape `tsapply (tpick M1 d1 k) (tpick M2 d2 k)` inside
      `List.map`, the non-tested operand read as (empty map, itself). Theorems: `tleaf_tsapply`
      (set-level, under `comparator c` and `twf`), `twf_tsapply`, `tord_tsapply`, `tred_tsapply`,
      `twf/tord/tred_tcdd_of`. Equality: the only test performed is `tdrop` (two LEAVES with equal
      runs); a node branch equal to a node default is kept, because generated structural
      equality costs the size of the trees.
    - Code layer: `pclaim` is now parameterless (over `event_data`), because a code constructor
      must have the carrier's most general type. `typedef etcdd = {T. twf comparator_event_data
      T}` (setup_lifting, so code equations hold for every value); lifted `et_apply`, `et_of`,
      `et_isE`; code constructor `PT`; code equations for `pc_empty`, `pc_union`, `pc_minus`,
      `pc_pre`, `pc_new` (after `code drop`). `export_code pred_step_c pred_step_p` succeeds.
      Batch EXIT=0 (0:51), 15 theories, 5,576 lines, sorry-free.
    - Groundwork workflow (scratchpad `cdd2/`): library research (R1, R2), Python prototype
      with blind tests (seeds 1 to 3, 16 mutants caught; operation counts 10 to 22 per call at
      W = 10^2 to 10^5 in every cheap class, Θ(W) in COMPUTE classes), two adversarial reviews.
      Adopted from the reviews: invariant-carrying typedef under the code constructor;
      parameterless `pclaim`; join-based intersection instead of size choices; leaf-only
      `tdrop`; linear import chain with `code drop` before the new equations.
    - Open items recorded from the reviews (later refinement steps, each proven separately):
      (i) the `pc_pre` path still reorders with the LIST `creorder`, cubic in the width of one
      incoming claim; reorder on the tree side instead (slices as tree literals combined by
      `tsapply`, O(W log W)); (ii) COMPUTE classes cost Θ(W log W), not Θ(W); build the result
      with `rbtreeify` from a sorted merge; (iii) `RBT_Impl.entries`/`keys` compile through list
      append: check stack depth on the exported binary at step 6; (iv) never use structural
      tree equality as a claim-equality test (equal contents, different shapes).

**S6 prototype results (2026-10-02, `scratchpad/cdd/`, design input).**
- `cdd.py`: runs as toggle-point tuples (canonical = strictly increasing); ordered, reduced,
  hash-consed CDD; sparse apply classifying one-sided keys as COPY / DROP / COMPUTE by the other
  side's default; `mk_node` re-orders out-of-order children; ∀/∃ projection; rename with merges;
  fact CDD and preimage (restrict constants, rename positions to variables).
- Independent tester (`test_cdd.py`, written blind to `cdd.py`, self-checked against 9 mutants):
  Runs exhaustive over 2,048 sets (universe [0,9) × 4 tails), 4,194,304 pairs per binary op;
  20,000 random cases per CDD/fact property; canonical uniqueness checked structurally. One real
  defect found and fixed (`inter` was not sparse: 0.14 ms → 2.7 ms from 2k to 40k keys; now
  3 µs flat). Rerun with a fresh seed: 31 properties, 0 failing.
- Size profile (N = 2,000 tps, V ∈ {100, 10,000}, Zipf keys, claim lag 0 to 50):
  - whole-tp and per-predicate claims stay tiny (≤ 26 nodes);
  - per-key and per-fact claims never closed grow linearly;
  - **mixed claims where some tps are settled by the default and others by explicit keys grow
    quadratically** (mix_open: 260,648 at 39% of the trace): every explicit branch repeats the
    default's fragmented time history; hash-consing cannot help (tree/DAG 1.02);
  - **XOR-delta branches** (branch stores child XOR default; still canonical) remove it: 130,715 →
    2,192 for p, 213,346 → 4,195 for a join, growth back to linear;
  - time-local deltas against wide maps scan the map (100 to 137 ms at width 100k) without a
    tp → keys index;
  - low-watermark GC bounds every scenario (decided per operator in its wave, D25/D44);
  - join variable first in the order cuts q-delta cost 12×; factored joins help under per-key
    claims (W5 input); Exists should fuse restrict with ∀ (W7 input).
- Cells rejected as the main carrier (claims never merge: 40k to 51k cells vs 8 CDD nodes).
- Step 5: admission with the timestamp-store type. **Done 2026-10-02** (batch EXIT=0, 18 theories,
  6,604 lines, sorry-free; `export_code adm_init adm_step adm_run pred_step_c pred_step_p`
  succeeds):
  - `PTStore` (516 lines): the store type of D22 in admission's bounded form (D45): maximal dated
    runs `(l, h, stamp at l, stamp at h-1)`, well-formedness as `sorted_wrt` of a gap relation;
    `ts_dated`, `ts_lo`, `ts_hi`, `ts_ins` (keep runs below, one merged run, keep runs above);
    `tscoh` couples a store with any monotone partial stamp function. Theorems: `ts_lo_plower`,
    `ts_hi_pupper` (at an undated tp the box equals `plower`/`pupper`), `ts_ins_coh`,
    `ts_valid_TS` (the store decides timestamp legality exactly), `ts_pext_TS`.
  - `PFacts` (239 lines): fact diagrams with tree leaves per (name, arity); `etfcomb` through the
    sparse apply (`etfsem_union/minus/inter`); conversions `etfof` (list to tree) and
    `fcdd_of_et` (tree to list, via `cdd_of_tc`), both meaning-preserving; single facts;
    membership; a sound syntactic emptiness test.
  - `PAdmit` (273 lines): raw tokens are CONCRETE (`RAdv` carries the parser's list fact
    diagram; an abstract claim cannot be unpacked), denoted by `rin`; state = (settled facts,
    present unsettled facts, run store); `adm_step` rejects settled or duplicate facts and
    dated or out-of-box stamps, clips claims to `raw - settled`, drops facts that become
    settled. Theorems: `adm_step_ok` (emitted tokens extend the admitted trace, invariant kept,
    intended effect: a claim adds its WHOLE raw set to the settled set), `adm_step_legal_identity`
    (legal input passes unchanged; a claim may be dropped only if semantically empty),
    `adm_run_ok`/`adm_run_legal` (streams), `ts_dclass_sound` (re-stamp report: consistent /
    conflicting are sound, unknown otherwise, since interior stamps are not kept).
  - Review round (workflow `adm/`: blind tests pass on six seeds, 338k raw tokens each, 17
    mutants caught; two adversarial reviews) applied: the claim branch emits the RAW claim when it
    provably does not overlap, leaves the state untouched when its fresh part is provably empty,
    and reports `AMaybeClipped` otherwise (the old `AClipped` claimed more than a sound but
    incomplete emptiness test can show); `adm_step_report_sound` proves every report.
  - **W1-Q3 DECIDED 2026-10-02: end of stream has two modes, Prefix the default.** A distinct
    end token. Prefix mode claims every fact at every time-point below the admitted length
    (admission keeps one length counter); trailing windows stay pending, matching prefix-reading
    monitors (MonPoly, VeriMon). Final mode is the D43 claim (finite-trace closure; with `pdecF`
    it settles trailing windows), selected per run.
  - **W1-Q4 DECIDED 2026-10-02: no signature filtering in admission.** Admission stays
    formula-agnostic; the frontend (step 6) drops or reports facts outside the formula's
    signature.
  - **W1-Q5 DECIDED 2026-10-02: R1 and R4 now; R3 joins D19 (store layout) at W4/W5, with
    admission's fact store and the Pred presence store as clients of the same keyed-store type;
    R2 joins the timestamp-store type at W8.** (User: R3 belongs to data structures the later
    waves introduce, for example Join.)
  - **Done 2026-10-02 after the decisions** (batch EXIT=0, 18 theories, 7,310 lines):
    - End of stream (W1-Q3): raw token `REnd EPrefix | REnd EFinal`, processed as the claim
      "every fact below the admitted length" or "every fact everywhere" through the one claim
      branch `adm_claim`; the state carries the admitted length with invariant `n = plength`;
      `adm_end_prefix`, `adm_end_final`; `claim_of`/`rin` take the admitted length.
    - R1 (`PRuns`, end): `ocanon_unique` (equal sets give equal canonical representations);
      linear union `ounion_lin` (merge by run start, coalesce, absorb into the tail), linear
      complement `ocomp` (the gaps), difference `ominus_lin` by De Morgan, early-exit
      membership `omem_lin`; `runs_union`, `runs_minus` and `runs_mem` now execute them
      (`code drop` + new equations, justified by uniqueness). Checked by evaluation, e.g.
      `[2,∞) − ([5,12) ∪ [12,14))` gives `([(2,5)], Some 14)`.
    - R4 (`PFacts`): combinations drop an arity entry that is the same leaf as the arity default,
      and a name entry left with no arity entries whose default equals the name default
      (constant-time leaf tests); the lookup lemmas keep their exact form.
  - Refinement queue from the reviews (each its own proven step):
    (R1) linear merge/difference and binary-search membership for run sets (`PRuns`); (R2) the
    run store as a balanced map keyed by run start (O(log) queries; it grows with undated gaps,
    which is inherent); (R3) the fact store keyed by time-point, so a claim touches only the
    time-points it covers (today every claim walks the whole value-keyed store); (R4) prune
    name/arity keys whose entry equals the default.
  - Survey findings (scratchpad `adm/SURVEY.md`) carried to step 6: emit TS before Val from one
    input line; type facts and claim cells in one pass; pass watermarks as WHOLE prefix claims
    (admission clips); repeated stamps are the normal case in TimelyMon CSV (reported as Dated
    with the class); "bounded" means a shape bound: the run store grows with undated gaps and the
    fact store with unsettled facts.
- Step 6: export and frontend.
  - 6a `PMonW1`: `fold_step` and `pleaf_run` (the leaf contract over a token list); `w1_step k p
    ts` = admission then the Pred station (`KClaims` or `KPresence`, D07); theorem `w1_step_ok`:
    every step has an admission effect to a trace `π'` that keeps `w1_inv`, its outputs are legal
    against the settled set before, its verdicts are exactly the new present pairs and its claims
    exactly the new settled pairs (`w1_settled`: `pred_cl`, plus `pred_present` for presence).
  - 6b `PExport`: OCaml export with Zarith (`Code_Target_Nat`), into `ParaMon/generated`;
    tail-recursive code equations for `append` and `List.maps` (proved equal to the originals),
    so long entry lists do not overflow the native stack.
  - 6e `PNatNative` + `PExportNative` (D31): printing-only, `nat` as OCaml `int` through the
    module `NatNative` (15 printed constants: the abstraction `Nat`, `nat_of_integer`,
    `integer_of_nat`, 0, 1, `Suc`, + - * div mod, `divmod_nat`, `=`, `≤`, `<`). Obligation: agree
    with HOL on [0, 2^62), raise `NatNative.Overflow` otherwise (fail-stop). `integer` (event data)
    stays Zarith. Second export `paramon_native.ocaml`; the Zarith export is the cross-check build.
  - 6c/6d frontend: DEFERRED to S13 (user, 2026-10-03: a single-predicate monitor has nothing to
    run). W1 keeps the two exports as the check that the code layer exports completely. A draft
    `paramon_frontend/` (ladder and TimelyMon parsers, printers, smoke cases) from a stopped
    workflow is left in place, unreviewed (untracked); native build script
    `paramon_frontend/build_native.sh`.
- Then the Pred cases of the spec theorems and the translation, and the link from `pred_cl` and
  `pred_cl ∪ present` to the kernels' tuple images.
  - Pred cases **Done 2026-10-03** (batch EXIT=0, 22 theories, no sorry): `pdone = {CPred}`.
    `PMeta`: `peval_trm_agree`, `penv_agree_PPred`, `psat_PPred`, `psound_complete_PPred`
    (transcribes the Pred case of Progress's `ooomon_rt_sound_complete`); `psound_complete` is now
    `induct α arbitrary: m i v` with the Pred case real and the cases outside `pdone` closed by the
    fragment hypothesis, so each later wave adds its case in place. `pverdict_stable` unchanged.
    `PTranslation`: `ptra_of_PPred_inv` (only `Formula.Pred` translates to `PPred`) and the Pred
    instances of fv/sat/wf; the three theorems go through `pfrag_pdone_PPred` (true at W1 only, to
    be replaced by an induction when the first composite constructor joins `pdone`; an induction
    skeleton over `ptra_of.induct` was tried and works but its vacuous cases cost several seconds).
    With `pdec_pmon` and `ptra_of_total` (below) the batch build is EXIT=0 again; `PTranslation`
    now takes 28.6 s of theory time (19.5 s before W1), almost all in `ptra_of`'s function package
    and the two `ptra_of.induct` proofs.
  - Link to the kernels' tuple images **Done 2026-10-03** (`PW1Link.thy`, 330 lines, batch EXIT=0,
    23 theories, no sorry): `ptup` and the core `ptup_match_iff` (under Var/Const, a fact matching
    with the tuple of m is exactly the fact m instantiates the pattern to), instances
    `pred_present_ptup`/`pred_cl_ptup`; `w1_family` (announced set at the node, {} elsewhere) with
    `w1_family_coherent` and `w1_family_presence_top` (presence kernel = `pfinest` at its node);
    `adm_effect_pextends`, monotonicity, `adm_effects`, `w1_run`, `w1_run_ok` (exact deltas over a
    run), `w1_run_init` (from the initial state: verdicts = `pred_present π`, claims =
    `w1_settled π`, outputs legal); `w1_sound_complete` (instantiates `psound_complete` at the
    node), `w1_sound_complete_tuples` (tuple form via `ptuple_agree`), `w1_sound_complete_mfodl`
    (on the MFODL policy through `ptra_of`). L7 (growth) not needed: the run theorem is stated at
    the final trace, which holds every verdict emitted so far. Steps as planned (from the review, scratchpad workflow
    wf_492e67a6-0e1): (L1) tuple/environment bijection `tup m = map (the ∘ m) (fv_ptra (PPred p
    ts))`, `env u = map_of (zip fv u)`; (L2) `(tup m, i) ∈ pred_present ⟷ pmon S π m i (PPred p
    ts)` for every m, under `wf_ptra`; (L3) `(tup m, i) ∈ pred_cl ⟷ ((p, map (eval_trm m) ts), i) ∈
    psettled π`; (L4) the induced family `S_k` (the node's announced set at `PPred p ts`, `{}`
    elsewhere) is `pcoherent`, and `S_KPresence = pfinest` at the node; (L5) cumulative run from
    `(pempty, w1_init)`: emitted verdicts = `pred_present`, emitted claims = `w1_settled`, via
    `adm_effect ⟹ pextends` and monotonicity of `pred_present`/`pred_cl` under `pextends`; (L6)
    instantiate `psound_complete`; (L7) growth: `pcoherent π S ⟹ pextends π' π ⟹ pcoherent π' S`, so
    a verdict emitted earlier stays sound; (L8) the Var/Const hypothesis of `w1_step_ok` is
    `wf_ptra (PPred p ts)` from `ptra_of_wf`.
  - Review findings carried forward (same workflow): `pdec_pmon` (`pdec ⟹ pmon S`, structural,
    needed by every `pdec` escape from W4 Union on; the general "pmon monotone in S" is FALSE, S
    occurs under negation at AntiJoin) and the coverage theorem `ptra_of_total` (`safe_formula ψ ⟹
    ptra_fragment ψ ⟹ ∃α. ptra_of ψ = Some α`, the existence half of OOOMon's `tra_of_wf`, without
    which the translation theorems would hold of a translation that is always `None`): both
    wave-independent, added with the Pred cases. For the temporal waves: OOOMon's two-way
    `tra_of_Since_cases`/`tra_of_Until_cases` are FALSE for `ptra_of` (Since (Neg FF) gives POnce);
    the ParaMon versions need a third once/eventually case. `ptra_of_fv` at de Bruijn level 0 is
    inductive at Exists (fvi b is determined by fv via `fvi_iff_fv`), no generalisation needed.
  - **Link review (2026-10-03, workflow wf_dc903a32-aae, 33 agents, 14 of 15 findings confirmed).**
    Fixed in `PW1Link` (W1-local, no decision needed):
    - F1/F2: the tuple and MFODL corollaries now carry legality (`pvalid_outputs {}`) and
      exactness; the MFODL form states verdicts and claims in trace terms (verdict at the tuple
      of v iff the instance is present; claim iff settled, or present for the presence kernel),
      so read alone it no longer admits a silent monitor.
    - F4: `ptrace_eqI`, `adm_effect_det`, `adm_effects_det`: the admitted trace is determined by
      the raw stream, so separately stated theorems talk about the same trace.
    - F5: `adm_effects_append`, `w1_run_append`, `w1_run_prefix` (outputs of a prefix are a
      prefix of the outputs); with `pembed_pgrows` this gives soundness at emission time.
    - LK1/LK2: legal growth `pgrows` (pextends plus no fact on a settled pair) with `pgrows_refl`,
      `pgrows_trans`, `pembed_pgrows`, `pext_pgrows`, `adm_effect_pgrows`, `adm_effects_pgrows`;
      `w1_run_ok` exports `pgrows`. Plain `pextends` is too weak: the licence (through `pdecF`)
      and gated verdict sets are not monotone under it. The plan's step L7 must read `pgrows`.
      (`pgrows` lives in `PW1Link` for now; move it to `PTrace`/`PProtocol` with W2.)
    - EO-1/EO-2: `pvcount`/`pccount`, `w1_exactly_once`: every verdict pair is covered by exactly
      one verdict token and every settled pair by exactly one claim token, over the output LIST
      (claims from legality alone, `pccount_valid`; verdicts from at most one OV per step plus
      disjoint per-step deltas). Pair counts, not token counts: W1 emits empty claim tokens.
    Open, W1-local: F3, report soundness at run level, the legal-stream corollary (all tokens
    valid ⟹ the admitted trace is the `pexts` image of the stream) and a faithful-observation
    corollary (stream observes σ ⟹ `pembed π σ`).
    Carried to later waves: LK6 `pmon_ptup_cong` (pmon depends on m only through the node's
    tuple; template Progress/AdequacyRefined.thy:230-288); LK7 `pgate_free α ⟹ pmon S = pdec`,
    kernels may settle on a child verdict only for gate-free children; LK8 D12 assigns presence
    per node, but the family must be per distinct subformula; LK16 presence adds licence only
    under Join, AntiJoin-α and window positions (refine D12 at W6); LK10/LK11/LK15 network
    shape: announced map `pann`, induced family `pfam`, admission separate from stations, a
    generic run contract, and the template `net_sound_complete` that W1 instantiates.
    Decisions (user, 2026-10-03):
    - **W1-Q6 DECIDED: per-wave lemma (O2).** The station contract stays set-level; every wave
      proves exactly-once for its stations as a separate lemma, as `w1_exactly_once` does. (Not
      chosen: in the contract (O3), a root dedup sink (O5), set-level only (O1).)
    - **W1-Q7 DECIDED: keep first-occurrence order.** Tuples and CDD columns stay in `fv_ptra`
      order (as OOOMon and VeriMon). The waves with non-monotone column maps (W4 Union, W5 Join,
      W6 AntiJoin, the binary temporal waves) add a proven reorder step for the β side; W7 puts
      the ∀-cylinder on the bound variable's column. Plan text corrected (L3 carriers, W7 row).
    - **W1-Q8 DECIDED: keep the global coherence hypothesis for now.** `psound_complete` keeps
      `pcoherent π S`; localising to subformulas (psubf, pcoh_at, pcoherent_on) is revisited at
      W9, where coherence proofs first need completeness at children.

**Moot after D02:** D35 becomes testing only; D36(b), D37, D40 and D51 are dropped.

**Consequences of D03a.**
- **New edited specification.** It has its own `ooomon_rt` (with the diagonal on the pass side),
  its own licence (T3 temporal clauses: a candidate's datedness is replaced by box-determination,
  so a candidate whose outcome cannot depend on its timestamp no longer blocks), and a trace
  invariant without the `< rlength` bound.
- **Proof work at S1.** The 455-line soundness/completeness induction, stability, the lattice and
  the `finest_rt` top are re-proved under these definitions. Q8 (T3 coherent, sound, complete and
  strictly above `finest_rt`) becomes S1's central obligation. Q10 and Q12 move into it.
- **Admission simplifies.** Under open tails a claim or watermark may run ahead of the data. The
  park mode of D29 is unnecessary for watermarks, and complements are total.
- **Embedding existence** must also cover settled pairs beyond the data. The construction stays
  the same: no facts beyond the end, which is consistent with "settled absent".
- **End of stream (D43)** is one open-tail finality claim.
  - **CORRECTION 2026-10-02 (found while writing `PSpec`).** The claim settles facts, not
    timestamps. A future-window candidate beyond the data keeps an undetermined box (upper bound
    ∞), so the T3 clause ("every live candidate is determined to pass") does not hold there.
  - "β is claimed absent at the candidate" retires that candidate only through a FALSE-side kill,
    which D03a excludes. So under the decisions as taken, the finality claim does NOT settle
    Until/Eventually/NegUntil anchors whose window reaches past the data.
  - The earlier statement in this register was wrong. Question F0-Q1 offered an S-free fix, and
    it was DECIDED (a): with `pdecF`, the finality claim settles those anchors after all (W1-Q3
    records the consequence for oracle comparisons).
- **GC floors (D44) need a re-check.** The T2 datedness conjunct becomes a box-determination
  conjunct. A late timestamp below a floor must not change any T3-settled verdict. That is a
  frozenness property of T3, to be proved at S1.

**Consequences of D09/D50.** `tra` gains `Once I β` and `Eventually I β`. Each has its own
`ooomon_rt` clause and licence clause, and each gets a wave placed before its binary sibling,
because it is the α-free special case:

| Wave | Constructor(s) |
|---|---|
| W9 | Once |
| W10 | Since |
| W11 | Eventually |
| W12 | Until |
| W13 | NegSince, NegUntil |
| W14 | lagging/probe mode and plan builder |
| W15 | escape planes |

**Consequences of D02.**
- L2 (SpecEval and Check) is no longer a deliverable, and stages S3 and S4 are removed.
- The optional Rust lane (C17, S18) and the dataflow lane (S19) lose their acceptance mechanism
  and are dropped. D36(b), D37 and D40 become moot.
- Every guarantee comes from the capstone about the exported network, so the capstone becomes the
  only acceptance relation. D35 changes from "acceptance" to "testing": differential campaigns
  can still expose a mismatch between the specification and the intended semantics, but they are
  not an acceptance oracle.
- Two pieces of S4 are still needed for other reasons:
  - the claim generator, for the CDD size profile at S6 (design input) and for campaigns;
  - a claim syntax for inputs.

  They become unverified tooling.

**Consequences of D03.**
- The new session re-states the specification with its edits:
  - trace type;
  - `ooomon_rt`;
  - licence;
  - soundness/completeness;
  - stability;
  - lattice;
  - `finest_rt`.
- Progress's theorems become TEMPLATES, re-proved under the edited definitions.
- The parent session Progress (D01) still supplies the unchanged toolkits as lemmas: the
  observation sequence, `ObsToolkit`, the ClaimLang algebra, and RefinedCore parts not touched by
  the edits.
- Every transcribed definition coexists with its Progress namesake, so new names (or
  theory-qualified names) are needed. S0 fixes a naming convention.
- S17 (the T3/diagonal licence campaign) merges into S1, which becomes "edited specification plus
  metatheory".
- D05, D06 and D10 are decided by the scope of D03 (question D03a).
- The cross-session tie to Progress becomes a bridge theorem (the edited family contains or
  extends RSS), not an identity.

**Tiers.**
- *Foundational:* must be settled before S0.
- *Early:* must be settled before the stage that needs it.
- *Later:* may wait.

**Status.** Every decision is OPEN until settled in the chat. The register is grouped into rounds
for the interactive discussion. Within each entry, "Rec" is the recommendation after the critic's
corrections; where it differs from the synthesis, that is said.

### Round 1: frame (foundational)

**D01 Where does the new monitor live?**
- (a) New session in this repository, on a new branch from 17b943a, parent Progress, no OOOMon
  import. The Progress theorems are reused with zero re-proof, there are no name clashes, and
  OOOMon stays an oracle.
- (b) In-place migration of OOOMon. The licence is transcribed anyway, the wire change is big-bang,
  and efficiency rests on unprecedented coinduction twins.
- (c) A separate repository with a transcribed specification. That makes a third copy of the
  observation and ifail layer, and `RefinedTruth` is fully re-proved.
- (d) Rust only. There is no verified monitor.
- Also to decide: the session name, the branch name, and what happens to the untracked plan files
  and `ClaimA.thy`.
- Rec: (a).

**D02 Verification posture.**
- (a) A verified exported core, with the verified SpecEval/Check first.
- (b) An unverified Rust engine accepted per run by the verified Check. Highest ceiling, no
  theorem about the monitor.
- (c) Both: the verified core on the critical path, the Rust lane optional later.
- Rec: (c).

**D03 Reference specification.**
- (a) Progress `ooomon_rt` and `coherent_rt` imported unchanged. This inherits T2, the bounds-only
  pass test, heard-of Equality and settled pairs below `rlength`.
- (b) Transcribe and edit: diagonal, T3 and open tails at birth. The 455-line induction, stability,
  the lattice and `finest_rt` are all re-proved first.
- (c) OOOMon's `dec₀` (T1). The licence is transcribed and the family is fixed.
- Rec: (a).

**D04 What is parametric, and when is it fixed?**
- (a) Input granularity per run; the family per distinct subformula, fixed by a plan at build;
  the carrier per export.
- (b) Input only, with the family fixed at RSS (Progress today).
- (c) Arbitrary coherent families at run time, only through Check.
- (d) Carrier only.
- Rec: (a).

**D08 Station correctness contract.**
- (a) `step_correct_r` cut per node: legality-relativised, set-level, order-free, with an edge
  mode.
- (b) `gcsim` relativised to legal runs against the no-GC `build_r`. GC then needs a dead-entry
  simulation, and the emission order is forced.
- (c) A GC'd set-level reference network plus data refinement. This doubles the operator layer.
- (d) No monitor theorem, per-run Check only.
- Rec: (a).

**D09 + D50 Formula scope and the `tra` ceiling** (the critic merged these).
- (a) The 14 imported constructors as a permanent fragment. Once/Eventually are build-time
  patterns over `Since/Until (Equality c c)`. Aggregations and LETPAST are excluded explicitly.
- (b) A planned specification fork (new `tra`, licence and sound/complete proof) for aggregations
  and LETPAST, as its own campaign.
- (c) Front-end wrapper syntax compiled into `tra`.
- Rec: (a) now, with (c) for convenience syntax and (b) as a later campaign.

### Round 2: semantics

**D05 Datedness of settled pairs.**
- (a) T2, inherited. Claims at undated points are legal. A TS can settle pairs, so TS hooks
  announce.
- (b) T1, imposed at admission. Undated claims are parked until dated. Simpler floor arguments, but
  a second proof variant of the GC theorems.
- (c) T3, box-determined. Needs a new licence plus the diagonal (S17).
- The critic corrected one claim here: the "det abstraction" buys nothing against the imported
  licence, which hard-codes `rτ` (`P/RefinedTruth.thy:373-394`).
- Rec: (a), with T3 as campaign S17.

**D06 Pass-side diagonal (`i = j ∧ mem 0 I`).**
- (a) Progress's bounds-only test, inherited. It releases later than OOOMon at an undated i with
  `left I = 0`.
- (b) OOOMon's diagonal. Edits `ooomon_rt` and re-proves.
- Rec: (a), with (b) moving together with T3 in S17.

**D07 Default target family and escape tier.**
- (a) SS: claims only, no escapes. Facts move no settled set, the per-key machinery is free when
  unused, and the instance theorem holds.
- (b) RSS: presence at Pred plus the Pred-guard escapes. Comparable with claimmon, but every fact
  makes a point claim through its ancestors inside gated subtrees, which is always-on per-tuple
  cost.
- (c) `finest_rt`. Earliest release, but needs escape planes.
- (d) Beyond `coherent_rt` (decided-FALSE escapes). A separate licence.
- The synthesis recommended (b). The critic objects that it contradicts the free-when-unused
  directive and breaks leaf closure.
- Rec: (a) as the default, with RSS opt-in per gate, `finest_rt` at S16, and (d) as a research
  campaign.

**D10 Open tails (claims beyond the recorded length).**
- (a) Keep the specification bound; open tails exist only as a pending tail at the admission
  boundary.
- (b) Drop the bound. This breaks import-unchanged and re-proves `rembed` existence.
- Rec: (a).

**D11 Equality's settled set.**
- (a) Heard-of (`known`). This is the RSS kernel; prefix-shaped; it fires on Val and TS.
- (b) Dated slice. Gapped under out-of-order timestamps, so gates over Equality release later.
- Rec: (a).

**D12 Where presence lives (only relevant if D07 includes RSS).**
- (a) Claims only everywhere.
- (b) Presence everywhere.
- (c) Presence only at Pred nodes inside the gate closure of RSS-opted gates.
- Rec: (a) under SS, and (c) for RSS opt-ins.

**D14 Exists kernel.**
- (a) Exact ∀-cylinder. The only route to per-valuation Exists; it fires only on wildcard source
  claims such as `server(0,_)`.
- (b) Whole-slice gate. Cheap, but never per valuation.
- (c) Both in the menu, chosen per node.
- Rec: (c), with the cylinder as default.

**D15 Prev/Next clause.**
- (a) RSS precise. A TS announces; Prev at 0 settles once 0 is dated.
- (b) Conservative (β also settled at i).
- Rec: (a).

**D43 End of stream.**
- (a) Admission claims every recorded (fact, tp) pair below `rlength`. The semantics is unchanged,
  and pairs still pending (undated points, unbounded Until) are reported as pending.
- (b) EOF also dates undated points by a convention. This changes the data and leaves the theorem.
- (c) A finite-trace closure licence.
- (d) EOF has no effect.
- Rec: (a).

### Round 3: representation and contract mechanics

**D16 Carrier for settled sets, claims and deltas.**
- (a) CDD: canonical, exact for unseen keys, one primitive.
- (b) Universal runs plus disjoint selector cells. Fragments under multi-column wildcard claims.
- (c) A tp-major list. Per-key slice queries are slow.
- (d) ClaimLang stripes. Non-canonical, with a 2^|stripes| sweep.
- The critic's correction: measure a CDD prototype on generator traces (S6) BEFORE committing, and
  name a fallback.
- Rec: (a), conditional on the S6 profile.

**D17 Carrier abstraction.**
- (a) An abstract type with denotation lemmas and the CDD as code datatype. Then `laws_for φ` is
  moot and dropped.
- (b) A locale plus `global_interpretation` (the ClaimInterface style). Keeps the carrier as a
  parameter with tiered laws; known code-setup traps.
- Rec: (a).

**D19 Verdict-store layout.**
- (a) Tuple-major KStore with indexes.
- (b) tp-major RBT. Fast only for whole-slice claims.
- (c) Dual-indexed. Every Val and delete pays twice.
- Rec: (a).

**D20 Wire shape.**
- (a) Ranged verdict tokens plus one CDD claim token; timestamps off-edge through hooks. Printed
  lines measured 8816 to 467 and 79,467 to 587.
- (b) Point verdicts plus CDD claims.
- (c) OOOMon's point tokens with time-point claims.
- Rec: (a).

**D21 Edge emission mode.**
- (a) Exact eager everywhere. Costs live keys × window per TS online.
- (b) Exact plus a lagging/probe mode for positive temporal children of gates.
- (c) Lagging everywhere.
- Rec: (b).

**D46 Lagging-mode settledness (with D21).**
- (a) The child announces nothing on a lagging edge. The gate probes both "holds at (k,i)?" and
  "settled at (k,i)?" and derives its own claims.
- (b) Subscription: the child emits and announces only for registered keys.
- (c) Eager announcement. This only shrinks bytes, not work.
- Rec: (a).

**D48 Timestamp processing order.**
- (a) Top-down, Progress's order: the parent consumes the TS first. The `build_r` reference
  instance holds without a commutation lemma.
- (b) Bottom-up: children's hooks first.
- (c) Two-phase: state updates first, then output propagation.
- Rec: (a), unless S7 shows that TS-driven child claims need (c).

**D49 Retention in the contract.**
- (a) `node_ok` without retention, with `live_only` proved per new station.
- (b) `node_ok` parametrised by a retention predicate (`live_only` for new stations, `True` for
  `build_r`).
- (c) Retention inside, dropping the reference instance.
- Rec: (b).

**D52 Contract granularity.**
- (a) A per-pin contract, with batching only in the frontend.
- (b) A batch step over `extend_rts`.
- (c) A per-pin theorem plus a proven batch refinement (OOOMon EndToEnd `batches_partition` is a
  precedent).
- Rec: (c).

**D13 Plan levels and default plan.**
- (a) Full everywhere.
- (b) Target level on the gate closure, Slice elsewhere.
- (c) As (b), plus Keyed(demand) where a station's GC reads a child.
- (d) Full everywhere once per-key claims appear.
- Rec: (b) at birth, and (c) once D47 and Q1 are settled.

**D47 Keyed demand function (well-foundedness).**
- (a) Demand from input data only.
- (b) Demand from sibling verdicts at the empty family (`rdec`, S-free, well-founded).
- (c) Plan-family sibling verdicts under a dependency order.
- (d) No Keyed level at birth.
- Rec: (d) at birth, then (b).

**D41 / D39 Repeated subformulas.**
- Levels: (a) one level per distinct `tra` (the maximum over occurrences), or (b) a
  position-indexed family, which needs a new licence.
- Network: (a) a tree with duplicate stations, or (b) a DAG with one station per distinct `tra`.
- Rec: one level per distinct `tra`; a tree network; a hash-consed log.

**D22 Observation store.** (a) One shared store, or (b) per-operator copies. Rec: (a), shared.

**D18 CDD sharing (later).** (a) Trees, or (b) a hash-consed DAG. Rec: trees, and a DAG only if
the S14 sizes demand it.

### Round 4: temporal operators and garbage collection

**D23 Temporal verdict path.**
- (a) A fresh run-level per-anchor design with shape dispatch and change-span skips.
- (b) Port OOOMon's PART I records. The residual stays around N^2.7.
- (c) Transcribe TimelyMon's per-shape structures. No proofs to reuse.
- Rec: (a).

**D24 Temporal settledness computation.**
- (a) Hole dilation, leafwise on the CDD product, incremental, with `gclaim_sweep_correct` as its
  specification.
- (b) The `gclaim_sweep` partition. 2^|stripes|.
- (c) Slice-only at first. Inert under per-key claims.
- Rec: (a).

**D25 + D44 GC floors and the observation cut.**
- Floors: (a) per-key from birth via restrict-then-∀-project, or (b) a scalar slice floor first.
  The scalar floor is inert for arity ≥ 1 under per-key claims.
- Datedness (D44, which the critic found missing; Q4 is known-false without it):
  - (i) floors over settled-AND-dated points, so GC is inert below a point that is never dated
    (for example TimelyMon range interiors);
  - (ii) GC theorems assume T1 admission;
  - (iii) per-anchor window-closure GC from the bounds;
  - (iv) reject a TS below the cut, which narrows the protocol.
- Rec: (a) with (i).

**D26 Retention guarantee.** (a) A `live_only` theorem, or (b) soundness only, with retention
measured. Rec: (a).

**D27 Decided-false GC for right-unbounded Until/NegUntil.**
- (a) Yes, proved inside the invariant. This bounds state where no coherent family settles.
- (b) No. `Until[a,∞)` state is then unbounded outside `rdec`.
- Rec: (a).

**D33 Once/Eventually.**
- (a) Build-time pattern over `Since/Until (Equality c c)`. α state O(1), α settled = the
  heard-of prefix.
- (b) Nothing special.
- (c) A specification fork with dedicated constructors.
- Rec: (a).

**D28 Reaching `finest_rt` executably (later).**
- (a) Positive sibling planes computing `rdec`.
- (b) A provenance bit on verdict tokens.
- (c) Not at all.
- Rec: (a), at S16.

### Round 5: boundary, tooling, relation to TimelyMon

**D29 (+ D53) Input legality boundary.**
- (a) Verified reject-and-report.
- (b) Verified clip/park.
- (c) Both. As the synthesis wrote it, reject was the default. The critic notes that this rejects
  watermark streams running ahead of the data.
- Rec: (c), with clip/park as the default for `wm` tokens and reject for everything else.

**D45 Admission state.**
- (a) The full input trace. Exact but unbounded.
- (b) Facts only at unsettled pairs, the settled set as a CDD, and observations down to the least
  undated point.
- (c) Share the core's stores under a joint invariant.
- (d) Trust the producer for Val freshness.
- Rec: (b).

**D42 Formula input language and translation.**
- (a) Transcribe `O/Translation.thy` against Progress's `mfotl_of_tra` (`P/Base.thy:108`) and
  export it with the core.
- (b) `tra` s-expressions only, with an unverified external converter (today's OOOMon lane).
- (c) The core reads `tra`; the translation runs only in SpecEval/Check.
- Mind the quantifier-precedence divergence between TimelyMon and VeriMon.
- Rec: (a), with (b) as the interim at S10.

**D51 Claim representation in SpecEval, Check and the log.**
- (a) ClaimLang stripes from the parent session (asel/FSel cells). The oracle stays independent of
  the core's carrier.
- (b) The CDD. S3/S4 then follow S6.
- (c) Universal and single-tuple claims only.
- Rec: (a).

**D30 Input syntax and printers.**
- (a) The claimmon ladder plus `wm W`, the TimelyMon ELAPSED adapter and MonitoringFace OOO_CSV;
  printers pointwise, ranged, TimelyMon and canonical CDD.
- (b) TimelyMon grammar only.
- (c) A new syntax.
- Rec: (a).

**D31 Scalars and trusted base.**
- (a) Native int with checked add/mul, fail-stop beyond 2^62, plus `divmod_nat`, keeping a Zarith
  build. 6-37% faster on all 11 workloads; enlarges the trusted base.
- (b) Zarith only.
- Rec: (a).

**D32 Tuple representation (later).** (a) Lists with attribute plans, or (b) arrays as a trusted
extension. Rec: (a).

**D34 Root settledness output (later).**
- (a) Root universal runs by default, the canonical CDD on request.
- (b) Always the full CDD.
- (c) None by default.
- Rec: (a).

**D35 Validation and acceptance.**
- (a) Check (V, C) on every campaign run plus SpecEval, and per-oracle criteria:
  - verdict sets on the decided slice against OOOMon and claimmon. Their root claim sequences differ
    by construction: OOOMon uses dset Equality and the conservative Prev, claimmon announces RSS.
  - VeriMon on completed traces;
  - TimelyMon for per-time-point release;
  - metamorphic laws.
- (b) Differential only. PartialSequence had 0 hits in 900 VeriMon runs.
- (c) MonitoringFace only.
- Rec: (a).

**D36 How TimelyMon relates.**
- (a) Oracle, design source and claim producer through an adapter.
- (b) Also an unverified Rust lane from `development` 4a0ba6c9, checked by Check.
- (c) Port the verified design back into TimelyMon now. Timely frontiers carry only time-point
  antichains, so cells would travel as data.
- Rec: (a) now, (b) later.

**D37 Checker deployment (later).** (a) Offline per run, or (b) an online sidecar. Rec: offline,
and a sidecar only for the Rust lane.

**D38 Prove that `build_r` satisfies the new contract?** (a) Yes, with D49(b) and D48(a), or
(b) skip. Rec: (a). It shows the contract is not too strong.

**D40 Multi-worker or dataflow realisation (later).**
- (a) None.
- (b) Key-sharded with the universal plane as shared punctuation (Q16).
- (c) Timely, with the universal part on frontiers and cells as data.
- Rec: (a) now.

## 7. Open research questions (investigation, not decisions)

- **Q1** Is Keyed(demand) coherent, monotone and verdict-identical to Full at the gates, when demand
  propagates as cells through Exists? Its well-foundedness is D47.
- **Q2** How large do CDDs get under realistic claim mixes, including ∀-projection intermediates?
  Measure at S6 on generator traces.
- **Q3** Are the live windows `[A(i), B(i)]` convex and monotone under Progress's `ifail`/`ufail`
  with the corrected B? 130,316 cases, 0 violations, no proof. Prove first in S8.
- **Q4** Per-key floor GC under T2. Known false without a datedness conjunct (D44). Prove the
  datedness-conjoined version in S12.
- **Q5** Lagging composition under exact gate parents, with probe-derived claims (D46). Prove in
  S7.
- **Q6** Is the O(live keys) per-TS cost inherent to exact eager emission? Look for a lower bound.
- **Q7** Does base settledness freeze `rdec`, so that sibling-plane GC is sound?
- **Q8** Is a T3 box-determined family coherent, sound and complete under the diagonal, and
  strictly above `finest_rt`?
- **Q9** Can decided-FALSE escapes form a lattice top, and which combined definition removes the
  family/semantics cycle?
- **Q10** Is the observation cut necessarily bounded by the universal floor? This would be a
  necessity lemma.
- **Q11** How large are the SS-to-RSS and RSS-to-`finest_rt` release gaps on real workloads?
- **Q12** Is `rverdicts` finite for every `wf_tra` formula with arithmetic terms and heard-of
  Equality? Prove in S1.
- **Q13** How do aggregations (per-group settledness) and LETPAST fit the family/licence frame?
  This needs the specification fork (D09/D50).
- **Q14** Which per-fact or per-predicate settledness can real sources derive (Wikimedia, Nokia)?
  Real traces carry no ELAPSED markers.
- **Q15** Which finite representative set decides ∀z in settledness, for wildcard and negated
  cells and for `finest_rt` over arithmetic terms?
- **Q16** How does pair settledness compose across key-sharded workers?
- **Q17** What does Check's coherence test cost when stripes carry wildcards? A cover test is
  coNP-hard by an unmachine-checked reduction.

## 8. Deliberately not done

- **In-place pair migration of OOOMon.** OOOMon stays an untouched oracle.
- **Edits to the OOOMon or Progress sessions.** The stale texts are recorded at S0 and corrected
  separately, with approval:
  - `P/SinceRefined.thy:9-11`;
  - `O/PLAN_WINDOW_COMPLETION.md:113-116`;
  - `F/README_claimmon.md:5-6, 130-133`;
  - `O/PLAN_TIMELYMON_REPRESENTATIONS.md:463-464`, which predates the `merge_left` fix;
  - `O/Spec.thy:175-176`, which cites a theorem proved only in ScratchWin.
- **Retrofit artefacts:** coinduction twins, runtime certificates, `Code.abort` fences.
- **Old contracts and costs:**
  - the per-message `gcsim` contract;
  - a no-GC reference network in the proof path;
  - recompute-and-subtract deltas;
  - the 2^|stripes| sweep;
  - ClaimLang regions as the carrier.
- **Pacing and TimelyMon artefacts:**
  - paced or statistics-triggered GC;
  - `compress_updates`, the source of the ONCE[0,b] out-of-order loss;
  - one-predecessor `merge_left`;
  - clamp-cover relabelling;
  - owed capabilities and covering stamps;
  - mutable memo caches;
  - physical-equality interning.
- **At birth:** decided-FALSE escapes, open-tail semantics, the diagonal and T3, aggregations and
  LETPAST, and multi-worker execution.
- **Acceptance rules:**
  - byte identity with OOOMon as an acceptance criterion;
  - a pointwise expansion simulation of the ranged wire;
  - per-formula heuristics or fused special-case operators;
  - measurements as go/no-go gates.

## 9. Evidence

- **This synthesis.** Session scratchpad
  `/private/tmp/claude-501/-Users-krq770-CLionProjects-timelymon-data-Debug-Wikimedia/9a4e9575-a060-447c-a524-5c1ace4a20ad/scratchpad/`:
  - `design.json`: digests, architectures A-D, judges, synthesis, critic.
  - `synth1.txt`, `synth2.txt`, `critic.txt`: renderings.
  - `map.json`, `verify.json`: the pair-settledness investigation.
- **Representations.** The scratchpad of the "OOOMon optimizations from TimelyMon" chat,
  `/private/tmp/claude-501/-Users-krq770-CLionProjects-timelymon-data-Debug-Wikimedia/9dd0a6f0-faba-4190-9694-8a9291985c7e/scratchpad/`:
  - `design/theme_*.json`, `design/critic.md`;
  - `th_*` prototypes;
  - `map/profile.json` and the `prof/` workload matrix;
  - `th_critic/c2/p1/ooomon`, the milestone-1 composite.
- **Source checks made for this plan:**
  - `P/AdequacyRefined.thy:26-60` (RSS);
  - `P/BaseRefined.thy:37-40` (`rvalid_pin`, including the TS box test), `:500-506` (`comp_op_r`
    is top-down);
  - `P/CorrectRefined.thy:889-894` (`step_correct_r`);
  - `P/ClaimGeneric.thy:196-200` (`gcsim` quantifies over all message lists);
  - `P/UnionRefined.thy:18-28` (`X` never pruned).
