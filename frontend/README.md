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

    ./ooomon -formula F [-sig S] [-log L] [-format native|timelymon] [-canon] [-no-claims] [-columns]

Policies are fragment-direct s-expressions over the well-formed fragment
(`wf_tra` gates them):

    (PRED name x0 "const" ...)   (EQ t t)         (EXISTS f)
    (JOIN f g) (UNION f g) (ANTIJOIN f g)
    (FILTEREQ f bool t t)        (EXTENDEQ f n t)
    (PREV [l,r] f) (NEXT [l,r] f)
    (SINCE f [l,r] g) (UNTIL f [l,r] g) (NEGSINCE f [l,r] g) (NEGUNTIL f [l,r] g)

`*` is an unbounded right bound; terms are `x<N>`, integers, floats, `"strings"`.

Native token format (mirrors the formal `pinput` one to one):

    t TP TS        time-stamp
    v TP NAME A..  event
    c LO HI        completion claim [LO,HI)

TimelyMon format (`-format timelymon`): the tool's own CSV lines
`name, tp=N[, ts=N][, k=v ...]` and `watermark N` lines. Watermarks are
time-point watermarks and become prefix claims; each time-point's `ts` is
forwarded once and checked for consistency.

`-columns` validates the policy (`wf_tra`), prints only the `# columns` header
(the output variable order, for pairing scripts), and exits.

Output: `@tp (v,...)` verdicts and completion claims, printed as `!complete tp`
for a single closed time-point and `!complete [lo,hi]` (INCLUSIVE bounds) for a
range; with `-canon`
verdicts only, as `tp|v1|v2` lines for set comparison.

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
equation that keeps `nth` fully applied under the binder (`OOOMon/RangeBase.thy`);
closed policies emit their `@tp ()` verdicts like every other tool. t9 is the
MonitoringFace shape that surfaced it.

Caveats: the reference is quadratic where TimelyMon is incremental, keep logs
small; verdicts are compared as sets, so duplicate emissions are invisible
here (count them separately if that is the question).
