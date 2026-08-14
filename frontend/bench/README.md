# TimelyMon-suite benchmarks for the reference binary

Policy pairs for the four graph patterns of TimelyMon's own benchmark suites
(`data/{Triangle,Linear,Star,Negated_Triangle}` in the TimelyMon repo).
TimelyMon side (note the EXPLICIT parentheses; TimelyMon's AND associates to
the right, and the unparenthesized `A AND B AND NOT C` is rejected as
unmonitorable):

    Triangle:          A(a,b) AND B(b,c) AND C(c,a)
    Linear:            A(a,b) AND B(b,c) AND C(c,d)
    Star:              A(a,b) AND B(a,c) AND C(a,d)
    Negated_Triangle:  (A(a,b) AND B(b,c)) AND NOT C(c,a)

Reference side: `tri|lin|star|negtri.oo.pol` beside this file; signature
`tri.sig`.  The out-of-order variants' `N'` step prefix is accepted by both
tools.  Run any pairing through `../diff_campaign.sh`, e.g.

    ../diff_campaign.sh tri.sig <(echo "A(a,b) AND B(b,c) AND C(c,a)") tri.oo.pol LOG

Measured 2026-08-13 (all rows verdict-set-identical between both tools):
full 100K-event logs — Triangle 0.77s, Star 0.77s, Negated_Triangle 0.69s,
Linear 10.4s (largest intermediate join) for the reference vs 0.11-0.14s for
TimelyMon; the five out-of-order variants (2/5 mean delay x 5/15/25 sd) are
indistinguishable from in-order for both tools at 50K events.  SINCE[1,r]
r=1..63 and UNTIL[0,r] r=1..31 on the real Wikimedia slice agree at every
width (415 resp. 987 verdicts).

Historical note: this suite caught a real frontend gap on first contact — the
timelymon-mode driver did nothing at EOF, so trailing negation verdicts
(ANTIJOIN needs rhs completeness) were withheld; SINCE workloads never showed
it.  EOF now emits a closing claim over every time-point seen, mirroring
TimelyMon's EOF flush.
