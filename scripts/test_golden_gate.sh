#!/usr/bin/env bash
# Test golden_gate.sh with a stub generator that writes a chosen file. Exit 0
# iff the gate passes the committed vectors and rejects every planted error.
# With --with-lean, also run the real generator with a wrong inverse.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
mkdir -p "$TMP/scripts" "$TMP/.lake/build/bin"
cp "$REPO_ROOT/scripts/golden_gate.sh" "$TMP/scripts/"
printf '#!/usr/bin/env bash\ncp "%s/fresh.json" golden_vectors.json\n' "$TMP" > "$TMP/.lake/build/bin/gccvectors"
chmod +x "$TMP/.lake/build/bin/gccvectors"

GOOD="$REPO_ROOT/golden_vectors.json"
ROW='{"x": 7.000000, "expected": 2.645751, "round_trip": 7.000000}'

expect() {  # expect <exit code> <text in the output> <committed> <fresh> <description>
  local code=0
  cp "$3" "$TMP/golden_vectors.json"
  cp "$4" "$TMP/fresh.json"
  bash "$TMP/scripts/golden_gate.sh" > "$TMP/log" 2>&1 || code=$?
  if [ "$code" -ne "$1" ] || ! grep -qF -- "$2" "$TMP/log"; then
    echo "TEST FAILED: $5: exit $code, expected $1 with \"$2\"" >&2
    cat "$TMP/log" >&2
    exit 1
  fi
  echo "ok: $5"
}

plant() {  # plant <new row>, written to bad.json in place of ROW
  sed "s/$ROW/$1/" "$GOOD" > "$TMP/bad.json"
  if cmp -s "$GOOD" "$TMP/bad.json"; then echo "TEST ERROR: nothing was planted" >&2; exit 2; fi
}

expect 0 "GATE GREEN" "$GOOD" "$GOOD" "correct vectors pass"
WRONG='round_trip does not recover x'
plant '{"x": 7.000000, "expected": 2.645751, "round_trip": 2.645751}'
expect 1 "drifted" "$TMP/bad.json" "$GOOD" "a wrong value in the committed file only"
expect 1 "$WRONG" "$GOOD" "$TMP/bad.json" "a wrong value in the fresh file only"
expect 1 "$WRONG" "$TMP/bad.json" "$TMP/bad.json" "a wrong value in both files"
plant '{"round_trip": 2.645751, "x": 7.000000, "expected": 2.645751}'
expect 1 "$WRONG" "$TMP/bad.json" "$TMP/bad.json" "a wrong value in both, fields reordered"
plant '{"x":7.000000,"expected":2.645751,"round_trip":2.645751}'
expect 1 "$WRONG" "$TMP/bad.json" "$TMP/bad.json" "a wrong value in both, other spacing"
plant '{"x": 7.000000, "expected": 2.645751}'
expect 1 "unexpected fields" "$TMP/bad.json" "$TMP/bad.json" "a missing field"
plant '{"x": 7.000000, "expected": 2.645751, "round_trip": "7.000000"}'
expect 1 "unexpected fields" "$TMP/bad.json" "$TMP/bad.json" "a value that is not a number"
plant '{"x": 7.000000, "expected": 2.645751, "round_trip": 2.645751, "round_trip": 7.000000}'
expect 1 "repeated field" "$TMP/bad.json" "$TMP/bad.json" "a repeated field"
plant '{"x": 7.000000, "expected": 2.645751'
expect 1 "round_trip check failed" "$TMP/bad.json" "$TMP/bad.json" "a row that does not parse"

for value in NaN Infinity -Infinity 1e999; do
  plant "{\"x\": 7.000000, \"expected\": $value, \"round_trip\": 7.000000}"
  expect 1 "not finite" "$TMP/bad.json" "$TMP/bad.json" "expected is $value"
  plant "{\"x\": $value, \"expected\": 2.645751, \"round_trip\": $value}"
  expect 1 "not finite" "$TMP/bad.json" "$TMP/bad.json" "x and round_trip are $value"
done
plant "$ROW, {\"x\": 9.000000, \"expected\": 3.000000, \"round_trip\": 9.000000}"
expect 1 "unexpected inputs" "$TMP/bad.json" "$TMP/bad.json" "an added row"
plant "$ROW, $ROW"
expect 1 "unexpected inputs" "$TMP/bad.json" "$TMP/bad.json" "a repeated row"
grep -vF "$ROW" "$GOOD" > "$TMP/bad.json"
expect 1 "unexpected inputs" "$TMP/bad.json" "$TMP/bad.json" "a deleted row"
plant '{"x": 8.000000, "expected": 2.828427, "round_trip": 8.000000}'
expect 1 "unexpected inputs" "$TMP/bad.json" "$TMP/bad.json" "a changed input"

if [ "${1:-}" = --with-lean ]; then
  # Drop the squaring from the inverse. A generator that prints x again, or
  # skips the inverse, would not produce the expected wrong value.
  sed 's/then y \* y else -(y \* y)$/then y else y/' "$REPO_ROOT/GccLeanLab/VectorGen.lean" > "$TMP/Wrong.lean"
  if cmp -s "$REPO_ROOT/GccLeanLab/VectorGen.lean" "$TMP/Wrong.lean"; then
    echo "TEST ERROR: no inverse to change in VectorGen.lean" >&2; exit 2
  fi
  LEAN="$(cd "$REPO_ROOT" && lean --print-prefix)/bin/lean"
  mkdir "$TMP/run"
  (cd "$TMP/run" && "$LEAN" --run "$TMP/Wrong.lean")
  expect 1 "$WRONG" "$TMP/run/golden_vectors.json" "$TMP/run/golden_vectors.json" "a wrong inverse in the generator"
fi
echo "Golden gate tests passed."
