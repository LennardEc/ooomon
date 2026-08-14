#!/usr/bin/env python3
"""Canonicalize TimelyMon verdict output to `tp|v1|v2...` lines.

TimelyMon prints `(v1, v2): Time point(s) SPEC` where SPEC is a
comma-separated list of single time-points `N` or ranges `A-B`.
String values are stripped of their quotes; non-verdict lines are ignored.
"""
import sys
import re

PAT = re.compile(r"^\((?P<vals>.*)\): Time point\(s\) (?P<spec>.+)$")


def split_vals(s: str):
    if s.strip() == "":
        return []
    out, buf, in_q = [], [], False
    for c in s:
        if c == '"':
            in_q = not in_q
            buf.append(c)
        elif c == "," and not in_q:
            out.append("".join(buf))
            buf = []
        else:
            buf.append(c)
    out.append("".join(buf))
    return [v.strip() for v in out]


def clean(v: str) -> str:
    v = v.strip()
    if len(v) >= 2 and v[0] == v[-1] and v[0] in ("'", '"'):
        return v[1:-1]
    return v


for line in sys.stdin:
    m = PAT.match(line.strip())
    if not m:
        continue
    vals = [clean(v) for v in split_vals(m.group("vals"))]
    for item in m.group("spec").split(","):
        item = item.strip()
        if not item:
            continue
        if "-" in item:
            a, b = item.split("-", 1)
            rng = range(int(a), int(b) + 1)
        else:
            rng = [int(item)]
        for tp in rng:
            print(f"{tp}|{'|'.join(vals)}" if vals else str(tp))
