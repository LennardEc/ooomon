#!/bin/sh
# Source-guard regression: a fact at an already completed time-point is
# dropped before the proven core and counted, in both input formats.
#   tests/guard.sh [path/to/ooomon]
set -e
bin=${1:-$(dirname "$0")/../ooomon}
case $bin in /*) ;; *) bin=$(pwd)/$bin ;; esac
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
echo '(PRED P x0)' > "$tmp/p.pol"

# native: a point claim above the prefix, prefix growth, a gap that closes
# out of order and absorbs the point, a range claim absorbed later
{
  for i in 0 1 2 3 4 5 6 7 8 9 10; do echo "t $i $i"; done
  printf 'c 5 6\nv 5 P 51\nc 0 2\nv 1 P 1\nv 3 P 3\nc 2 4\nv 4 P 4\nc 4 5\n'
  printf 'v 5 P 52\nv 6 P 6\nc 7 10\nv 8 P 8\nc 6 7\nv 9 P 9\nv 10 P 10\n'
} > "$tmp/native.log"
"$bin" -formula "$tmp/p.pol" -log "$tmp/native.log" -no-claims > "$tmp/out" 2> "$tmp/err"
printf '# columns: x0\n@3 (3)\n@4 (4)\n@6 (6)\n@10 (10)\n' | diff - "$tmp/out"
grep -q 'source guard: 5 late fact(s) dropped' "$tmp/err"

# timelymon format: ELAPSED point claims and a watermark prefix
printf 'P(x:int)\n' > "$tmp/p.sig"
printf '%s\n' 'P, tp=0, ts=0, x=1' '>ELAPSED 0 @ 0<' 'P, tp=0, ts=0, x=2' \
  'P, tp=2, ts=2, x=3' '>ELAPSED 2 @ 2<' 'P, tp=1, ts=1, x=4' 'watermark 2' \
  'P, tp=1, ts=1, x=5' 'P, tp=2, ts=2, x=6' 'P, tp=3, ts=3, x=7' > "$tmp/tm.log"
"$bin" -formula "$tmp/p.pol" -sig "$tmp/p.sig" -log "$tmp/tm.log" -format timelymon -no-claims \
  > "$tmp/out" 2> "$tmp/err"
printf '# columns: x0\n@0 (1)\n@2 (3)\n@1 (4)\n@3 (7)\n' | diff - "$tmp/out"
grep -q 'source guard: 3 late fact(s) dropped' "$tmp/err"
echo "guard: ok"
