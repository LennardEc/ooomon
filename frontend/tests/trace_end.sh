#!/bin/sh
# -trace-end: the end of the input is the end of the trace (README section
# "End of input as trace end").  Each case diffs the exact output.
#   tests/trace_end.sh [path/to/ooomon]
set -e
bin=${1:-$(dirname "$0")/../ooomon}
case $bin in /*) ;; *) bin=$(pwd)/$bin ;; esac
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
expect() { printf '%s\n' "$@" > "$tmp/want"; diff "$tmp/want" "$tmp/out"; }

# p(x) AND NOT EVENTUALLY[1,5] p(x): both windows reach past ts 3, the last
# time-stamp.  Without the flag nothing is decided; with it the sentinel
# (tp 2, ts 3 + 5 + 1) closes them, from -log and from stdin alike.
echo '(ANTIJOIN (PRED p x0) (UNTIL (EQ 0 0) [1,5] (PRED p x0)))' > "$tmp/nev.pol"
printf 't 0 0\nv 0 p 1\nt 1 3\nv 1 p 2\nc 0 2\n' > "$tmp/nev.log"
"$bin" -formula "$tmp/nev.pol" -log "$tmp/nev.log" > "$tmp/out"
expect '# columns: x0'
"$bin" -formula "$tmp/nev.pol" -log "$tmp/nev.log" -trace-end > "$tmp/out"
expect '# columns: x0' '@0 (1)' '!complete 0' '@1 (2)' '!complete 1'
"$bin" -formula "$tmp/nev.pol" -trace-end < "$tmp/nev.log" > "$tmp/out"
expect '# columns: x0' '@0 (1)' '!complete 0' '@1 (2)' '!complete 1'

# the same trace as point claims and as a watermark (timelymon format)
printf 'p(x:int)\n' > "$tmp/p.sig"
printf '%s\n' 'p, tp=0, ts=0, x=1' '>ELAPSED 0 @ 0<' 'p, tp=1, ts=3, x=2' \
  '>ELAPSED 1 @ 3<' > "$tmp/pc.csv"
printf '%s\n' 'p, tp=0, ts=0, x=1' 'p, tp=1, ts=3, x=2' '>WATERMARK 2<' > "$tmp/wm.csv"
for f in pc wm; do
  "$bin" -formula "$tmp/nev.pol" -sig "$tmp/p.sig" -log "$tmp/$f.csv" -format timelymon \
    -trace-end -no-claims > "$tmp/out"
  expect '# columns: x0' '@0 (1)' '@1 (2)'
done

# time-stamp ties: tps 1..3 share ts 10, so the [0,0] window of tp 1 holds
# tps 1..3, and a later tp could still tie; the sentinel lies at ts 11
echo '(ANTIJOIN (PRED p x0) (UNTIL (EQ 0 0) [0,0] (PRED r x0)))' > "$tmp/tie.pol"
printf '%s\n' 'p, tp=0, ts=0, x=1' 'p, tp=1, ts=10, x=1' 'p, tp=2, ts=10, x=2' \
  'r, tp=3, ts=10, x=2' 'p, tp=3, ts=10, x=3' '>WATERMARK 4<' > "$tmp/tie.csv"
"$bin" -formula "$tmp/tie.pol" -log "$tmp/tie.csv" -format timelymon -no-claims > "$tmp/out"
expect '# columns: x0' '@0 (1)'
"$bin" -formula "$tmp/tie.pol" -log "$tmp/tie.csv" -format timelymon -no-claims -trace-end > "$tmp/out"
expect '# columns: x0' '@0 (1)' '@1 (1)' '@3 (3)'

# NEXT at the last time-point: [0,5] is false (gap to the sentinel > 5),
# [0,*] reads p at the empty sentinel: false as well, so q(2) holds at 2
printf 't 0 0\nv 0 q 1\nt 1 3\nv 1 q 1\nv 1 p 1\nt 2 4\nv 2 q 2\nc 0 3\n' > "$tmp/nx.log"
for iv in '[0,5]' '[0,*]'; do
  echo "(ANTIJOIN (PRED q x0) (NEXT $iv (PRED p x0)))" > "$tmp/nx.pol"
  "$bin" -formula "$tmp/nx.pol" -log "$tmp/nx.log" -no-claims > "$tmp/out"
  expect '# columns: x0' '@1 (1)'
  "$bin" -formula "$tmp/nx.pol" -log "$tmp/nx.log" -trace-end > "$tmp/out"
  expect '# columns: x0' '!complete 0' '@1 (1)' '!complete 1' '@2 (2)' '!complete 2'
done

# PREV [0,*] decides tp 2 = last + 1 once tp 1 completes: without the flag
# it is printed, with it the verdict at tp 1 waits until the input names
# tp 1 and the one at tp 2 is dropped
echo '(PREV [0,*] (PRED p x0))' > "$tmp/prev.pol"
printf '%s\n' 'p, tp=0, ts=0, x=1' '>ELAPSED 0 @ 0<' 'p, tp=1, ts=5, x=2' \
  '>ELAPSED 1 @ 5<' > "$tmp/prev.csv"
"$bin" -formula "$tmp/prev.pol" -log "$tmp/prev.csv" -format timelymon > "$tmp/out"
expect '# columns: x0' '@1 (1)' '!complete 0' '@2 (2)' '!complete 1'
"$bin" -formula "$tmp/prev.pol" -log "$tmp/prev.csv" -format timelymon -trace-end > "$tmp/out"
expect '# columns: x0' '!complete 0' '@1 (1)' '!complete 1'

# an unbounded UNTIL: p(x) AND EVENTUALLY[0,*] (ONCE[0,*] q(x) AND NOT p(x))
# has no witness on the trace, but one AT the empty sentinel: decided, with
# a warning.  With ONCE[0,5] the sentinel's past window misses every real
# time-point and the windows stay open.
printf 't 0 0\nv 0 q 1\nv 0 p 1\nt 1 3\nv 1 p 1\nt 2 4\nv 2 p 1\nc 0 3\n' > "$tmp/u.log"
echo '(JOIN (PRED p x0) (UNTIL (EQ 0 0) [0,*] (ANTIJOIN (SINCE (EQ 0 0) [0,*] (PRED q x0)) (PRED p x0))))' > "$tmp/u.pol"
"$bin" -formula "$tmp/u.pol" -log "$tmp/u.log" -trace-end > "$tmp/out" 2> "$tmp/err"
expect '# columns: x0' '@0 (1)' '@1 (1)' '@2 (1)'
grep -q '^warning: -trace-end: the policy has an UNTIL with an unbounded interval' "$tmp/err"
echo '(JOIN (PRED p x0) (UNTIL (EQ 0 0) [0,*] (ANTIJOIN (SINCE (EQ 0 0) [0,5] (PRED q x0)) (PRED p x0))))' > "$tmp/u5.pol"
"$bin" -formula "$tmp/u5.pol" -log "$tmp/u.log" -trace-end > "$tmp/out" 2> /dev/null
expect '# columns: x0'
"$bin" -formula "$tmp/u.pol" -log "$tmp/u.log" > "$tmp/out" 2> "$tmp/err"
expect '# columns: x0'
[ ! -s "$tmp/err" ]

# a watermark ahead of the events: tps 2 and 3 are complete, empty and
# undated, between ts 2 and the sentinel's ts 6; no r anywhere, so tps 0
# and 1 are decided whatever their time-stamps
echo '(ANTIJOIN (PRED p x0) (UNTIL (EQ 0 0) [0,3] (PRED r x0)))' > "$tmp/ahead.pol"
printf '%s\n' 'p, tp=0, ts=0, x=1' 'p, tp=1, ts=2, x=2' '>WATERMARK 4<' > "$tmp/ahead.csv"
"$bin" -formula "$tmp/ahead.pol" -log "$tmp/ahead.csv" -format timelymon -trace-end > "$tmp/out"
expect '# columns: x0' '@0 (1)' '!complete 0' '@1 (2)' '!complete 1'

# empty input: no time-point, nothing appended, nothing printed
: > "$tmp/empty"
for f in native timelymon; do
  "$bin" -formula "$tmp/prev.pol" -log "$tmp/empty" -format $f -trace-end > "$tmp/out"
  expect '# columns: x0'
done
echo "trace_end: ok"
