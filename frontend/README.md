# ooomon: the verified out-of-order reference monitor as a binary

The verified core is exported from Isabelle by `OOOMon/Export.thy` on every
`isabelle build -e -d . OOOMonitor` (materialised at
`OOOMon/generated/OOOMonitor.Export/code/ooomon.ocaml`). Everything between a
parsed token and a printed verdict runs that proven code; the parsers and
printers in `main.ml` are the only unverified parts.

## Build

Requires opam packages `zarith` and `stdlib-shims` on `PATH`:

    ./build.sh

## Run

    ./ooomon -formula F [-sig S] [-log L] [-format native|timelymon] [-canon] [-no-claims] [-columns] [-trace-end]

Policies are fragment-direct s-expressions over the well-formed fragment
(`wf_tra` gates them):

    (PRED name x0 "const" ...)   (EQ t t)         (EXISTS f)
    (JOIN f g) (UNION f g) (ANTIJOIN f g)
    (FILTEREQ f bool t t)        (EXTENDEQ f n t)
    (PREV [l,r] f) (NEXT [l,r] f)
    (SINCE f [l,r] g) (UNTIL f [l,r] g) (NEGSINCE f [l,r] g) (NEGUNTIL f [l,r] g)

`*` is an unbounded right bound; terms are `x<N>`, integers, floats, `"strings"`.

Native token format (mirrors the formal `pinput`; a claim line is the only
convenience, it expands into one `pStl` token per time-point):

    t TP TS        time-stamp
    v TP NAME A..  event
    c LO HI        completion claim [LO,HI), i.e. pStl LO, ..., pStl (HI-1)

TimelyMon format (`-format timelymon`): the tool's own CSV lines
`name, tp=N[, ts=N][, k=v ...]`, `watermark N` lines and `elapsed TP @ TS`
point claims (each optionally decorated as `>WATERMARK N<` / `>ELAPSED TP @ TS<`,
the spelling MonitoringFace uses). Watermarks are time-point watermarks and
become prefix claims `[last, N)`; an elapse completes exactly `[TP, TP+1)` and
dates TP, so it may claim a time-point that has no events. Each time-point's
`ts` is forwarded once and checked for consistency. Values follow TimelyMon's
grammar: `"..."` and `'...'` are strings and may contain commas, apostrophes
and `=` (Wikimedia page titles do); `tests/quoting.sh` checks it.

Source guard (both formats): a completion claim promises that its time-points
receive no further events, and the proven core is correct only for inputs that
keep the promise. A fact arriving at an already completed time-point (a grace
period that was too short, say) is dropped before the core, warned about on
stderr (the first 20) and counted in a final `source guard: N late fact(s)
dropped` line, as TimelyMon does. `tests/guard.sh` checks it.

Time-points are numbered from 0 and the core works over that range, so number
them densely (for example the rank of the event second, as suite D does);
unix seconds as time-points overflow the stack.

`-columns` validates the policy (`wf_tra`), prints only the `# columns` header
(the output variable order, for pairing scripts), and exits.

Output: `@tp (v,...)` verdicts and completion claims, printed as `!complete tp`,
one line per settled time-point (the core settles single time-points; an input
claim `c lo hi` is expanded into its points); with `-canon`
verdicts only, as `tp|v1|v2` lines for set comparison.

## End of input as trace end (`-trace-end`)

By default the input is a prefix of an infinite trace. At EOF the timelymon
format claims every time-point seen complete, but a window of a future
operator that reaches past the last time-stamp stays open, so the verdicts at
the last time-points of a policy such as `p AND NOT EVENTUALLY[1,600] q` are
never given. MonPoly ends its log with an empty time-point at time-stamp
infinity and decides them. `-trace-end` (off by default) does the same, with
proven-core steps only. At EOF it

1. claims every time-point of the input complete. The trace is `[0, s)`,
   where `s` is one above the highest time-point the input named by an
   event, a time-stamp or a completion claim (a watermark `n` names every
   time-point below `n`);
2. dates a sentinel time-point `s` at `T + R + 1` and claims it complete,
   without events. `T` is the largest time-stamp of the input and `R` the
   sum over the policy's intervals of the right bound (of the left bound for
   an unbounded interval);
3. prints no verdict and no claim at or above `s`. A verdict at a time-point
   the input has not named yet is held back until the input names it, and
   dropped at EOF (a `PREV [0,*]` verdict at `last + 1`, for instance).

No interval bound exceeds `R`, so for every interval of the policy the
sentinel sits where time-stamp infinity would:

- Bounded intervals, past or future: the sentinel lies outside every bounded
  window of every real time-point, so such a window holds only real,
  complete time-points and is decided as on the finite trace. A subformula
  evaluated AT the sentinel (a negation, true on its empty database) never
  reaches a real verdict through a bounded window, at any nesting depth.
- Unbounded future intervals (`UNTIL` or `NEGUNTIL` with `[a,*]`): the window
  holds the sentinel and the time-points after it, which the input never
  dates or claims, so a verdict that needs the whole window (the UNTIL
  false) stays open. A witness AT the sentinel does decide a verdict, which
  then holds on the trace followed by one empty time-point (MonPoly's
  convention; MonPoly rejects these policies). The frontend warns on stderr
  (`warning: -trace-end: ...`) when the policy has such an interval.
- `NEXT [a,b]` at the last time-point is false (the gap to the sentinel
  exceeds `b`); `NEXT [a,*]` reads its operand at the empty sentinel, as
  MonPoly does.
- Past windows: a real time-point never sees the sentinel, and the
  sentinel's own past windows reach a real time-point only when unbounded.
- Time-stamp ties: the sentinel's time-stamp lies strictly above every
  time-stamp, so even a `[0,0]` window of the last time-point excludes it;
  ties among real time-points are untouched.
- Empty input: nothing is appended and nothing is printed.
- Watermark vs point-claim input: point claims (`ELAPSED tp @ ts`) date every
  time-point they complete; watermarks date nothing, so under watermarks a
  time-point without events has no time-stamp. Its time-stamp is then only
  known to lie between its dated neighbours (for a trailing one, between the
  last dated time-point and the sentinel), and its windows are decided only
  when every such time-stamp gives the same verdict. Otherwise both kinds of
  input, from stdin or `-log`, are handled alike.

`tests/trace_end.sh` checks these cases. On the Nokia case study
(MonitoringFace runs A and B: 20 settings, point-claim and watermark streams,
60 lanes) the verdict set with `-trace-end` equals MonPoly's and TimelyMon's
in every lane. Without the flag the negated future policies (`no_reinsert`,
`no_recopy`, `no_quick_recopy`) miss the verdicts at their last 5 to 53
time-points; the flag leaves every other policy's verdicts unchanged.

## Differential campaign against TimelyMon

    ./diff_campaign.sh SIG TM_POLICY OO_POLICY LOG [TIMELYMON_BIN]

runs both tools on one shared TimelyMon-format log, canonicalises both verdict
streams (`tm_canon.py` expands TimelyMon's time-point ranges and strips
quoting), and compares them as sets. `tests/` holds six passing campaigns:
t1 integers with SINCE and a watermark, t2 out-of-order strings with SINCE,
t3 the guarded negation pair `AND NOT` vs `ANTIJOIN`, t4 a Wikimedia slice
with a constant-filtered predicate and no watermarks, t5 UNTIL across an
undated gap under jumping watermarks, t6 the same with an unbounded window,
t7b (control for the first finding below), and t9 a fully closed policy
(ANTIJOIN over PREV/EXISTS and a zero-ary JOIN, the shape that aborted in the
MonitoringFace campaigns). Policies are paired manually;
variable order must agree between the two policies (single-variable policies
are trivially safe).

**Repaired divergence (t7, now PASS).** t7 exhibits a witness event at a
time-point that never receives a stamp, sitting at its own anchor: `q(5)` at
undated tp 3 under `p(u) UNTIL[0,5] q(u)`. The delay of a same-time-point
witness is 0 under every completion, so the verdict at 3 is semantically
determined; the box abstraction of unknown stamps originally treated the two
endpoints as independent and withheld it. The formalisation now carries the
diagonal case (`i = j` decides membership of delay 0 outright) through the
spec's timestamp conditions, the operator layer's interval tests and bands,
and the code equations; the re-exported reference emits the verdict and t7
passes. t7b (tp 3 stamped) remains the control.

**Repaired abort (t9, now PASS).** A policy with no free variables passed
`wf_tra`, printed an empty `# columns` header, and then died with
`Match_failure` on the first tuple reaching an anti-join, union, or temporal
relayout: those sites go through `perm_tuple`, whose definitional code
equation prints as `map (nth x) indices`, and OCaml already matches `x`
against `x :: xs` when building the partial application `nth x` \-- so the
empty tuple of a closed subformula aborted even though the index list is
empty and no index is ever taken. `perm_tuple` now carries a `[code]`
equation that keeps `nth` fully applied under the binder (`OOOMon/Base.thy`);
closed policies emit their `@tp ()` verdicts like every other tool. t9 is the
MonitoringFace shape that surfaced it.

Caveats: the reference is quadratic where TimelyMon is incremental, keep logs
small; verdicts are compared as sets, so duplicate emissions are invisible
here (count them separately if that is the question).
