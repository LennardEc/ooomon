#!/bin/sh
# Differential run: TimelyMon vs the verified reference binary on one
# shared TimelyMon-format log.  Verdicts are compared as SETS.
#
# usage: diff_campaign.sh SIG TM_POLICY_FILE OO_POLICY_FILE LOG [TIMELYMON_BIN]
set -e
cd "$(dirname "$0")"
SIG=$1; TMPOL=$2; OOPOL=$3; LOG=$4
TM=${5:-/Users/krq770/CLionProjects/timelymon/target/release/timelymon}
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT

"$TM" -s "$SIG" -m 1 "$(cat "$TMPOL")" "$LOG" > "$D/tm.raw"
python3 tm_canon.py < "$D/tm.raw" | sort -u > "$D/tm.canon"
./ooomon -formula "$OOPOL" -sig "$SIG" -format timelymon -canon -log "$LOG" \
  | sort -u > "$D/oo.canon"

if diff -u "$D/tm.canon" "$D/oo.canon" > "$D/diff.txt" 2>&1; then
  echo "PASS: verdict sets agree ($(wc -l < "$D/tm.canon" | tr -d ' ') verdicts)"
else
  echo "FAIL: verdict sets differ (< TimelyMon, > reference)"
  cat "$D/diff.txt"
  exit 1
fi
