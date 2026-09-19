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
    c LO HI              whole time-points [LO,HI) settled  (= NAny, AAny)
    cp LO HI NAME        the predicate NAME settled on [LO,HI)
    cv LO HI NAME A..    the fact NAME(A..) settled on [LO,HI)

A column argument is a value, `_` for any value, or `!v` / `!{a,b}` for every
value except those. A NAME position is a predicate, `*` for every predicate, or
`!{p,q}` for every predicate except those. Claims union, so a settledness set
needing several time-point intervals is simply several tokens.

This covers the whole fact-selector language the verified core proves, so most
settledness disciplines can be written directly without touching Isabelle.

`c LO HI` is exactly `ooomon`'s completion token, so `ooomon`'s native and
TimelyMon-format logs are read unchanged; `cp` and `cv` are the finer rungs.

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
