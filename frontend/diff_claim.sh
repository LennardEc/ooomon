#!/bin/sh
# Differential check: claimmon vs ooomon.
# Compared directly where both tools read the same log (native c/t/v tokens and
# TimelyMon format).  The finer claim rungs (cp/cv) are claimmon-only, so the
# granularity-ladder example is asserted against its known verdicts instead.
# Temporal campaigns are omitted: verdicts agree, but the claim network's no-GC
# settledness sweep makes a full temporal run impractical (see README_claimmon.md).
set -e
cd "$(dirname "$0")"
fail=0

diff_both() {
  desc="$1"; shift
  oo=$(./ooomon "$@" -canon | sort)
  cm=$(./claimmon "$@" -canon | sort)
  if [ "$oo" = "$cm" ]; then echo "PASS  $desc (ooomon == claimmon)"
  else echo "FAIL  $desc"; echo " ooomon:"; echo "$oo"|sed 's/^/  /'
       echo " claimmon:"; echo "$cm"|sed 's/^/  /'; fail=1; fi
}

assert_claim() {
  desc="$1"; expect="$2"; shift 2
  got=$(./claimmon "$@" -canon | sort | tr '\n' ';')
  if [ "$got" = "$expect" ]; then echo "PASS  $desc"
  else echo "FAIL  $desc"; echo "  expected: $expect"; echo "  got:      $got"; fail=1; fi
}

diff_both "t3 anti-join, TimelyMon format" \
  -formula tests/t3.oo.pol -sig tests/t3.sig -log tests/t3.log -format timelymon
diff_both "anti-join, native coarse claims" \
  -formula aj_coarse.pol -log aj_coarse.log
assert_claim "granularity ladder (valuation/predicate/time-point rungs)" \
  "0|1;1|2;2|3;" \
  -formula claim_ladder.pol -log claim_ladder.log

exit $fail
