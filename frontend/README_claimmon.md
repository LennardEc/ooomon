# claimmon: the verified claim-network monitor as a binary

`claimmon` is to the claim network (`Progress/ClaimExport.thy`) what `ooomon`
is to the reference monitor (`OOOMon/Export.thy`): a command-line frontend
around a verified core exported from Isabelle. The core is `build_c`, which the
capstone `build_c_csim` proves simulates the reference network, so
`claimmon`'s verdicts are the reference monitor's verdicts. Everything between a
parsed token and a printed line runs that proven code; the parser, log readers
and printers in `claim_main.ml` are the only unverified parts, and they are
lifted almost verbatim from `ooomon`'s `main.ml`.

## Build

The core materialises at
`Progress/generated/Progress.ClaimExport/code/timelymon_claim.ocaml` on every

    isabelle build -e -d Progress Progress

Then, with opam packages `zarith` and `stdlib-shims` on `PATH`:

    ./build_claim.sh

## Run

    ./claimmon -formula F [-sig S] [-log L] [-format native|timelymon] [-canon] [-no-claims] [-columns]

The policy language is identical to `ooomon`'s, since both consume the same
`tra` datatype gated by the same `wf_tra`:

    (PRED name x0 "const" ...)   (EQ t t)         (EXISTS f)
    (JOIN f g) (UNION f g) (ANTIJOIN f g)
    (FILTEREQ f bool t t)        (EXTENDEQ f n t)
    (PREV [l,r] f) (NEXT [l,r] f)
    (SINCE f [l,r] g) (UNTIL f [l,r] g) (NEGSINCE f [l,r] g) (NEGUNTIL f [l,r] g)

## The input claim ladder

The one thing that is genuinely new here, and the whole point of the claim
network, is the input protocol. Where `ooomon` settles a completion as a
whole time-point range (`c LO HI`), `claimmon` accepts settledness at any rung
of the granularity ladder:

    t TP TS              time-stamp
    v TP NAME A..        event
    ct LO HI             whole time-points [LO,HI] settled  (= NAny, AAny)
    cp LO HI NAME        the predicate NAME settled on [LO,HI]
    cv LO HI NAME A..    the fact NAME(A..) settled on [LO,HI]
    c LO HI              ooomon's completion token, HALF-OPEN [LO,HI)

Ranges are INCLUSIVE, which is what a region carries: `rdenot` reads an
interval pair as `{a..b}`, and a single time-point is `Region 0 [(i,i)]`. So
`cv 0 0 P 1` settles one time-point.

`c` is the exception and keeps ooomon's half-open reading, because it is
ooomon's token rather than ours and `aj_coarse.log` is fed to both binaries.
Use `ct` in logs you write. The TimelyMon-format reader is half-open for the
same reason of meaning rather than convention, since a watermark settles
strictly below its value.

A column argument is a value, `_` for any value, or `!v` / `!{a,b}` for every
value except those. A NAME position is a predicate, `*` for every predicate, or
`!{p,q}` for every predicate except those. Claims union, so a settledness set
needing several time-point intervals is simply several tokens.

This covers the whole fact-selector language the verified core proves, so most
settledness disciplines can be written directly without touching Isabelle.

`c LO HI` is exactly `ooomon`'s completion token, so `ooomon`'s native and
TimelyMon-format logs are read unchanged; `ct`, `cp` and `cv` are ours.

Output: `@tp (v,...)` verdicts, and, unless `-no-claims`, one `!claim SEL @ RS`
line per emitted settledness stripe, where `SEL` is the tuple selector and `RS`
the time-point set. `-canon` prints verdicts only as `tp|v1|v2` for set
comparison, matching `ooomon -canon`.

## Scope, and the cost of whole claims

The verdict channel is faithful across the whole fragment. On the non-temporal
operators — predicates, equality, union, join, anti-join, exists, extend,
filter — the settledness channel is also cheap, and `claimmon` agrees with
`ooomon` line for line (see `claim_ladder.*` and the `t3` anti-join campaign).

For the temporal operators (`SINCE`/`UNTIL`/`NEG*`) the settledness claim is a
sweep over the tuple-space partition of the accumulated down-claims. The
formalisation keeps whole claims with no garbage collection by deliberate
design (a reference prototype, with no performance requirement), and
`selector.claim_minus` does not merge stripes, so the emitted settledness claim
of a temporal operator grows combinatorially with claim complexity. The
verdicts still come out and still match `ooomon`; the settledness lines for a
temporal policy are impractical to compute for more than a handful of events.
`claim_ladder` shows the finest behaviour at small scale.

Two tail-recursive `[code]` equations (`append_code_tr`, `maps_code_tr` in
`ClaimExport.thy`, both proved equal to the library functions) keep that
computation in constant stack rather than overflowing, so the cost shows up as
time rather than a crash.

## Comparison against ooomon

    ./diff_claim.sh                # runs the shared non-temporal campaigns

confirms `claimmon` and `ooomon` agree on the anti-join campaign and on the
`claim_ladder` example.

## Supplying your own settledness language

If the fact-selector language above cannot express your settledness discipline,
the monitor is open in that dimension. `Progress/ClaimInterface.thy` is the
contract, in three tiers that follow the operators' dependencies, so you only
discharge what your fragment needs:

- `settled_core` (5 laws: emptiness, a singleton, an arity top, and two for the
  preimage under a predicate's argument terms) carries `PRED`, `EQ`, `PREV`,
  `NEXT`, `FILTEREQ`.
- `settled_relo` adds relocation between two variable lists (2 laws) and with
  it `UNION`, `JOIN`, `ANTIJOIN`, `EXTENDEQ`, the atomic-guard anti-join and the
  four temporal operators.
- `settled_full` adds the bounded universal projection (2 laws: it computes the
  right set, and its regions are syntactically bounded), needed by `EXISTS`
  alone and much the hardest of the eleven.

Eleven laws in all, two of which are the selector algebra's own, so an instance
that already interprets the algebra discharges nine.

Discharging a tier's laws yields, already proved, everything the operators are
phrased over: arity purity, claim membership, point claims, claim relocation
and the cover test. The tuple selectors are exhibited as an instance of the top
tier, so the interface is checked to be sufficient rather than merely plausible.

The same theory carries the recipe for making an instance executable (locale
definitions export with the locale predicate on their equations, so each
operation needs a four-line top-level restatement) and a conformance battery of
`by eval` checks worth running against a new instance before attempting the
laws.

One design constraint worth knowing early: the preimage laws force a selector
language to be built column-wise. Finite-or-cofinite sets of tuples satisfy the
algebra laws and have singletons, but the preimage of a finite set under a
column map that drops a column is neither finite nor cofinite, so they cannot
be an instance.

All fifteen operators, the network wiring and the end-to-end capstone are
written against the interface, in `Progress/ClaimGeneric.thy`. An instance
therefore receives `gbuild_c` together with `gmonitor_correct_build_c` and its
soundness and completeness corollaries, and re-proves no station theorem.

There is no second, concrete copy. The tuple selectors are one instance of the
interface, `Progress/ClaimInstance.thy` materialises them with a single
`global_interpretation`, and `claimmon` runs that. Materialising is what makes
an instance executable as well as correct: each locale constant becomes a global
one whose defining equation is a code equation, so no per-constant restatement
is needed. Three code equations are re-proved inside the locale, for the two
shift windows and the time-point region of a tuple, because their constants
carry the selector.

One shape does not transcribe, and it is worth knowing before designing a
language. The concrete kill claim of the negated temporal atoms names ONE
selector for "any tuple other than these finitely many". The interface has no
such element, because a complement is a LIST there and so is an intersection.
That stripe becomes a list of stripes sharing a region, which changes the shape
of the claim and not its denotation. A language whose complement is a single
element loses nothing; one whose complement is a list pays only in stripe
count.
