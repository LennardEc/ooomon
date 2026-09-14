# Handoff: Prev/Next on the OOOMon range track

**State: `isabelle build -d . OOOMonitor` from inside `OOOMon/` is GREEN, 0 sorries, ~2:30.**

Session 2026-07-27. **Tasks #34-#38 are all COMPLETE.** `Prev` and `Next` are wired end to end:
`rwf_state` has constructors for them, `rstep_correct` discharges them, `rbuild` builds them, and
the `EndToEndRange` corollaries now admit them. What remains is the four unbounded operators
(`Since`, `Until`, `NegSince`, `NegUntil`), which have no `rwf_state` constructor at all.

Run the build from `OOOMon/`, not from the repo root: the root `ROOTS` has a trailing
whitespace line that Isabelle reads as a session directory and rejects.

---

## 0. Ground rules that cost me builds

- **Never two concurrent `isabelle build`s** -- they race the session SQLite DB and give a
  misleading `EXIT=0`. Guard with `pgrep -f "[i]sabelle build"`.
- **No `apply` scripts.** Structured Isar only.
- **`by timeout` / `by slow` are always-fail sentinels** meaning "rewrite this proof differently".
- **No em-dashes in prose.**
- When a proof **hangs** (build runs 5-10x baseline, no error), the cure is almost never a better
  tactic. It is *extracting the sub-fact* `auto`/`blast` is being asked to rediscover, proving it by
  hand, and handing it over.
- Baseline full rebuild is ~2:00-2:45. A no-op rebuild is ~20s. Anything past ~5 min is a hang;
  kill it and check `polyml` CPU (a log stuck at `Running ...` proves nothing on its own).

### Mechanical traps (each bit me at least once; the last three are new this session)

| Trap | Symptom | Fix |
|---|---|---|
| Helper lemma placed **before** its dependency | `Undefined fact` | grep the definition line of every constant/fact used; insert after the **last** of them |
| `\<^const>` on a **lemma** name | `Undefined constant` | use plain `\<open>name\<close>`. Cost one 2:45 build this session |
| Line ends in `\<longrightarrow` (missing `>`) | `Malformed command syntax` pointing at the **next** command | scan `\\<[A-Za-z]+` not followed by `>` |
| `Progress/*.thy` use raw UTF-8 (`π`,`τ`,`≤`); `OOOMon/*.thy` use escapes | `Inner lexical error at "π obs"` | normalise the 10 symbols after splicing |
| **`OF` on a `⋀`-premise whose conclusion does not mention every bound var** | residual subgoal with a higher-order schematic like `RCmp (?k2 k lo hi) lo hi ∈ set ins`, which `blast` cannot close | state the premise **object-level**: `(\<forall>k lo hi. P k lo hi \<longrightarrow> Q)`. It then resolves as one atom. This is why every degeneracy hypothesis below is a `\<forall>`, not a `\<And>` |
| **`obtain`/`show` chaining a membership into `(cases x)`** | `cases` takes the chained fact as its MAJOR PREMISE and picks a list-cases rule, so the product never splits; goals mention `pend' = x # z2` | never write `then obtain v tp where "x = (v,tp)" ... by (cases x) auto` off `x \<in> set xs`. Split it: `obtain v tp where x: "x = (v,tp)" by (cases x)` first, then `from mem[unfolded x pe] have ...`. Cost two builds |
| `simp` normalises the LHS of your own simp rule before it can fire | rule never applies; goal still shows `Option.these ((\<lambda>x. None) ` S)` although you proved it about `r\<tau> rempty ` S` | state the rule in the form `simp` actually produces |
| `case_prod` normalisation | `filter (Not o case_prod P)` vs `filter (%x. ~ P (snd x))` won't match | add `o_def case_prod_beta` to the simp call |

---

## 1. What was added this session

### `PrevNextRange.thy`

- **`special_rop_pend_batch`** -- what a relayed batch leaves in the pending list when it MAY carry
  claims. The characterisation is readable off the FINAL completed set alone: an arriving tuple is
  fresh against the set current *at its arrival* (the threaded `rvalid_inputs` contract), so
  anything that decides its destination comes later in the batch and does collect it.
- **The degeneracy family** (see §2): `tps_insert_range_id`, `rnewly_special_id`,
  `rjoint_claim_id`, `rfinal_dnc_degen`, `announced_RoCmp_sub`, `roi_RCmp_degen`,
  `special_rop_pend_degen`.
- **Invariant preservation, now all three event kinds**: `rwf_special_step` (TIMESTAMP, rewritten),
  `rwf_special_step_Val` (FACT, rewritten), `rwf_special_step_Cmp` (CLAIM, new).

### `RangeCorrect.thy`
- `rwf_Prev` / `rwf_Next` constructors of `rwf_state`.

### `RangeCorrectStep.thy`
- The two `rstep_correct` cases, ~120 lines each, dispatching on the event kind.

### `BuildRange.thy`
- `rbuild` clauses for `Prev`/`Next`; start-up facts `these_const_None`, `rlower_rempty`,
  `rupper_rempty`, `wf_obs_seq_start`, `robs_reflects_start`; the two new `rwf_state_rbuild` cases.
- **`spatial` is renamed `rfragment`** and now recurses through `Prev`/`Next` instead of returning
  `False`. The old name was wrong once the fragment stopped being spatial.

### `EndToEndRange.thy`
- The three corollaries take `rfragment \<phi>`; nothing else changed.

---

## 2. The one real defect found, and why it was not a proof problem

The timestamp and fact lemmas used to carry

```isabelle
ncmp: "\<And>k lo hi. RCmp k lo hi \<notin> set ins"
```

justified in prose by "on a timestamp the child announces nothing, so no `RCmp` reaches this
operator". **That inference is invalid, and it is invalid at the wiring step, not in any proof.**
`rvalid_outputs` demands only `lo \<le> hi` of a claim token, so `RoCmp lo lo` is legal *anywhere in
any batch* and announces nothing. A child may therefore relay a claim token on an event whose
completion delta is empty. Nothing in `rstep_ok` forbids it, so `rstep_correct` cannot discharge
`ncmp` -- the hypothesis was permanently unsatisfiable from the child's contract.

What IS derivable from `announced outs = {}` is that every relayed claim is **degenerate**, and
`hi \<le> lo` combined with the legality `lo \<le> hi` pins it to `lo = hi`. So `ncmp` became

```isabelle
ncmp: "\<forall>k lo hi. RCmp k lo hi \<in> set ins \<longrightarrow> hi \<le> lo"
```

discharged at the call site by `roi_RCmp_degen` from the child's completion conjunct. Under it the
claim branch of `special_rop` is a genuine no-op: `[lo ..< hi] = []` so `tps_insert_range lo hi` is
the identity **on the nose** (not merely up to `set_of`), `rnewly_special` is empty, and
`rjoint_claim {} lo hi = []`, so nothing is emitted either.

Seven lemmas took the new premise. `special_rop_pend_vals` could **not** simply be weakened: with a
claim in the batch the pending list really is filtered, so its union-shaped conclusion becomes
false. It is superseded by `special_rop_pend_degen` (a corollary of `special_rop_pend_batch` via
`rfinal_dnc_degen`), whose third conjunct `\<not> special_ok past dnc (tgt past tp)` is one of the
invariant's own -- a better fit, since the old shape had to re-derive it.

`special_rop_pend_vals` is still in the file and still proven; it now has no callers.

---

## 3. Shape of the two `rstep_correct` cases

Worth knowing before touching them, because they are the only cases in the file with this shape.

The batch is `ins = rii ev @ map (roi 0) outs`, kept as ONE list via `steps_append`. **Every
spatial operator absorbs the broadcast with `([], same)`; `special_rop` does not** -- a timestamp is
exactly the event it acts on, so the parent's emission is `o\<^sub>1 @ o'`. Then dispatch on `ev`:

| `ev` | batch | obligation | preservation |
|---|---|---|---|
| `RpVal p j0 w` | `map (roi 0) outs` | `special_rop_Val_step_ok_*` | `rwf_special_step_Val` |
| `RpTS i t` | `RTS i t # map (roi 0) outs` | `special_rop_TS_step_ok_*` | `rwf_special_step` |
| `RpCmp lo hi` | `map (roi 0) outs` | `special_rop_Cmp_step_ok_*` | `rwf_special_step_Cmp` |

`vnone` (`r\<tau> \<pi> i = None`) comes out of `rextends` via `rvalid`, `by simp` after unfolding
`rextends_def`. `leg` is `rvalid_inputs_map_roi` at `attrs := fv_tra \<beta>`, which makes the `la`
side condition `refl`.

---

## 4. Design facts worth not re-deriving

- **The GC is load-bearing and compatible with COMPLETENESS.** The pending list deliberately drops
  entries whose destination the child has decided. That would lose verdicts if such an entry could
  still be new -- it cannot, because `rbnd_frozen` says its interval test is already frozen, so if
  the test holds at \<pi>' it held at \<pi> and the verdict was emitted earlier.
- **`rbnd` is NOT antitone.** Bounds *narrow* as the trace grows, so a test can become true later.
  The justification for the collection is frozenness, not monotonicity.
- **`rmon` Prev/Next are in the \<forall>-over-BOUNDS form**, matching `ooomon`. The earlier
  exact-timestamp form was too weak and made `special_rop_step_ok` unprovable.
- **The Prev/Next cases of `rmon_sound_complete` are REAL** (`SoundRange.thy:327-402`), not
  vacuous, so the widened `rfragment` in the end-to-end corollaries is not a widening of a stub.
- **ALWAYS grep `Progress/` for a twin before building anything.**
- **A hypothesis wants to be as WEAK as possible.** "X implies Y throughout" is an argument for
  assuming Y, not X.
- **REFUTED, do not retry:** "for a well-formed obs_seq the bounds are determined by the Literals".
  `wf_obs_seq` has seven conjuncts and none mentions `Literal`; `[InfInterval 0 5]` is a
  counterexample.
- **NEW, refuted this session:** "a child that announces nothing emits no claim token". See §2.

---

## 5. What is next

The four unbounded operators. They are a different problem from Prev/Next, not a bigger one:
`rcompl_set \<pi> (Since _ _ _) = {}` and likewise for the other three, so at present the
specification says these formulas are never decided and `rfragment` rules them out. Deciding what
`rcompl_set` should be for them is the design question to answer before any operator is written.

Smaller loose ends:
- `announced_append` is declared twice, `BaseRange.thy:157` (as `[simp]`) and
  `PrevNextRange.thy:1519`. Harmless shadowing; the second could go.
- `special_rop_pend_vals` is now callerless (see §2).
- The repo-root `ROOTS` has a trailing whitespace line that breaks `isabelle build -d .` from the
  root. One-character fix, left alone because it is a tracked file and not mine to change.

---

## 6. Pointers

| What | Where |
|---|---|
| Operator, invariant, all step and preservation lemmas | `OOOMon/PrevNextRange.thy` |
| Trace bounds, sortedness, pinch, `rvalid` | `OOOMon/TraceRange.thy` |
| `rmon`, `rcompl_set`, `rverdicts` | `OOOMon/SpecRange.thy` |
| `rmon_sound_complete` incl. the real Prev/Next cases | `OOOMon/SoundRange.thy` |
| `rextends`, `rstep_ok`, `rcompl_set_Rp*` | `OOOMon/CorrectRange.thy` |
| `rvalid_inputs_map_roi`, `RVal_in_map_roi` | `OOOMon/OpsCommonRange.thy` |
| `rwf_state`, `rii`, `roi`, `rcomp_op`, `steps_rii_*` | `OOOMon/RangeCorrect.thy` |
| `rstep_correct`, `rsteps_correct` | `OOOMon/RangeCorrectStep.thy` |
| `rbuild`, `rfragment`, start-up facts | `OOOMon/BuildRange.thy` |
| The three end-to-end corollaries | `OOOMon/EndToEndRange.thy` |
| Prefix-track twins to copy from | `OOOMon/Temporal.thy`, `Progress/TemporalRefined.thy`, `Progress/ObsToolkit.thy` |
