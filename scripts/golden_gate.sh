#!/usr/bin/env bash
# golden_gate.sh - hermetic golden-vector drift gate.
# GREEN (exit 0) iff freshly generated vectors are byte-identical to the
# committed golden_vectors.json, all canaries appear in both files, and every
# round_trip value equals its x. Needs Python 3.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
COMMITTED="$REPO_ROOT/golden_vectors.json"

# Locate the built generator (Linux CI vs Windows dev box).
BIN="$REPO_ROOT/.lake/build/bin/gccvectors"
[ -x "$BIN" ] || BIN="$REPO_ROOT/.lake/build/bin/gccvectors.exe"
if [ ! -x "$BIN" ]; then
  echo "GATE ERROR: gccvectors not built; run 'lake build gccvectors' first" >&2
  exit 2
fi

# Hermetic: generate in a fresh temp dir; never touch the committed file.
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
( cd "$TMP" && "$BIN" >/dev/null )
FRESH="$TMP/golden_vectors.json"
[ -f "$FRESH" ] || { echo "GATE ERROR: generator wrote no file" >&2; exit 2; }

# Every recovered value must equal its input. The drift check alone would accept
# a wrong inverse once its output had been committed.
for PY in python3 python; do "$PY" -c "" 2>/dev/null && break; done
"$PY" -I - "$FRESH" >&2 <<'PYTHON' || { echo "GATE RED: round_trip check failed" >&2; exit 1; }
import json
import math
import sys

# The inputs XS in VectorGen.lean. A row cannot be added or dropped unnoticed.
INPUTS = [-10000.0, -7.0, -1.0, -0.25, 0.0, 0.25, 1.0, 7.0, 10000.0]


def fields(pairs):
    row = dict(pairs)
    if len(row) != len(pairs):
        sys.exit(f"repeated field in {pairs}")
    return row


with open(sys.argv[1], encoding="ascii") as f:
    rows = json.load(f, object_pairs_hook=fields)["sign_sqrt"]
for row in rows:
    if set(row) != {"x", "expected", "round_trip"} or {type(v) for v in row.values()} != {float}:
        sys.exit(f"unexpected fields in {row}")
    if not all(map(math.isfinite, row.values())):  # also catches 1e999
        sys.exit(f"value is not finite in {row}")
    if row["round_trip"] != row["x"]:
        sys.exit(f"round_trip does not recover x in {row}")
if [row["x"] for row in rows] != INPUTS:
    sys.exit("unexpected inputs in sign_sqrt")
PYTHON

# Canaries: exact unique values that must appear in BOTH files.
CANARIES=(
  '{"k": 0.050000, "g": -4.000000, "expected": -1.148698}'
  '{"n": 3.000000, "expected_D_BG": 20.085537}'
  '{"x": 10000.000000, "expected": 100.000000, "round_trip": 10000.000000}'
)
for c in "${CANARIES[@]}"; do
  grep -qF -- "$c" "$COMMITTED" || { echo "GATE RED: canary missing from committed file: $c" >&2; exit 1; }
  grep -qF -- "$c" "$FRESH"     || { echo "GATE RED: canary missing from fresh output: $c" >&2; exit 1; }
done

# Byte-for-byte drift check (.gitattributes pins the committed file -text).
if ! cmp -s "$COMMITTED" "$FRESH"; then
  echo "GATE RED: golden_vectors.json drifted from generator output" >&2
  diff -u "$COMMITTED" "$FRESH" | head -40 >&2 || true
  exit 1
fi

echo "GATE GREEN: golden_vectors.json matches generator output (3 canaries verified)"
