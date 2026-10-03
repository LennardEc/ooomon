#!/bin/sh
# TimelyMon-format values with commas, apostrophes and '=' inside quotes
# (real Wikimedia page titles) parse as single values.
#   tests/quoting.sh [path/to/ooomon]
set -e
bin=${1:-$(dirname "$0")/../ooomon}
case $bin in /*) ;; *) bin=$(pwd)/$bin ;; esac
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
echo '(PRED P x0 x1 x2)' > "$tmp/p.pol"
printf 'P(a:string, b:string, c:string)\n' > "$tmp/p.sig"
printf '%s\n' \
  "P, tp=0, ts=0, a=\"File:x,_y_(34).jpg\", b='c, d', c=plain" \
  "P, tp=1, ts=1, a=\"it's\", b=\"k=v\", c='x'" > "$tmp/q.log"
"$bin" -formula "$tmp/p.pol" -sig "$tmp/p.sig" -log "$tmp/q.log" -format timelymon -no-claims > "$tmp/out"
printf '%s\n' '# columns: x0 x1 x2' '@0 ("File:x,_y_(34).jpg","c, d","plain")' \
  "@1 (\"it's\",\"k=v\",\"x\")" | diff - "$tmp/out"
echo "quoting: ok"
