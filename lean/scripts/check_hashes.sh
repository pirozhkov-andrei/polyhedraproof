#!/usr/bin/env bash
# Build `k12-emit`, emit the 59 base formulas (gauge face 1) and compare them with the release:
# SHA-256, variable and clause counts against data/fixtures/formula_hashes.json, a strict
# textual check that each file is canonical DIMACS (header counts, one ` 0` per clause line, no
# other 0, every |literal| <= V), and map 1 byte for byte against the Python encoder
# (packages/neighbourly). Also checks that the generated map data (K12/Encode/Data59.lean)
# matches data/matrices.
# Exit status 0 only if everything matches.
#
# Environment: PYTHON (default: python3). The hash comparison needs only the standard library;
# the map-1 comparison runs the repository's encoder with PYTHONPATH=packages/neighbourly/src
# and is skipped (with a warning) if it cannot be imported.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
PYTHON="${PYTHON:-python3}"
export PATH="$HOME/.elan/bin:$PATH"
OUT="$(mktemp -d)"
trap 'rm -rf "$OUT"' EXIT

cd "$ROOT/lean"
lake build k12-emit >/dev/null
EXE="$ROOT/lean/.lake/build/bin/k12-emit"

"$PYTHON" "$ROOT/lean/scripts/gen_maps59.py" --check
"$EXE" --check-matrices "$ROOT/data/matrices"

start=$(date +%s%N)
"$EXE" "$OUT" >/dev/null
end=$(date +%s%N)
echo "emitted 59 formulas in $(( (end - start) / 1000000 )) ms"

status=0
"$PYTHON" - "$ROOT/data/fixtures/formula_hashes.json" "$OUT" <<'PY' || status=1
import hashlib, json, re, sys
from pathlib import Path
fixture = json.loads(Path(sys.argv[1]).read_text())
assert fixture["layers"] == "S,H,A,B,I" and fixture["gauge_face"] == 1
out = Path(sys.argv[2])
LITERAL = re.compile(rb"-?[1-9][0-9]*")


def canonical_problem(data):
    """Read the bytes strictly as canonical DIMACS (specification 3.1): the header
    `p cnf V M`, then exactly M lines, each the clause's literals (nonzero decimal integers
    with no `+` sign and no leading zeros, |l| <= V) separated by single spaces and closed by
    a single ` 0`; LF endings, nothing else. So the file is exactly the clause list of the Lean
    `Cnf` (in order), and the header counts are its V and M. Returns None if canonical."""
    if b"\r" in data or not data.endswith(b"\n"):
        return "CR or missing final LF"
    lines = data[:-1].split(b"\n")
    head = lines[0].split(b" ")
    if len(head) != 4 or head[:2] != [b"p", b"cnf"] or not all(LITERAL.fullmatch(h) or h == b"0"
                                                                 for h in head[2:]):
        return f"bad header {lines[0]!r}"
    nvars, nclauses = int(head[2]), int(head[3])
    if len(lines) - 1 != nclauses:
        return f"{len(lines) - 1} clause lines, header says {nclauses}"
    for number, line in enumerate(lines[1:], 1):
        if line == b" 0":
            continue  # the empty clause
        tokens = line.split(b" ")
        if len(tokens) < 2 or tokens[-1] != b"0":
            return f"clause {number} does not end with a single 0: {line!r}"
        for token in tokens[:-1]:
            if not LITERAL.fullmatch(token) or abs(int(token)) > nvars:
                return f"clause {number}: bad literal {token!r}"
    return None


bad = 0
for k in range(1, 60):
    data = (out / f"map_{k:02d}.cnf").read_bytes()
    want = fixture["maps"][str(k)]
    header = data.split(b"\n", 1)[0].split()
    got = (int(header[2]), int(header[3]), hashlib.sha256(data).hexdigest())
    ok = got == (want["variables"], want["clauses"], want["sha256"])
    ok = ok and data.count(b"\n") == want["clauses"] + 1
    problem = canonical_problem(data)
    if problem:
        ok = False
        print(f"map {k}: not canonical DIMACS: {problem}")
    if not ok:
        bad += 1
        print(f"map {k}: MISMATCH got {got}, want {want}")
print(f"{59 - bad}/59 formulas are canonical DIMACS and match data/fixtures/formula_hashes.json")
sys.exit(1 if bad else 0)
PY

cd "$ROOT"
if PYTHONPATH=packages/neighbourly/src "$PYTHON" - "$OUT/map_01.cnf" <<'PY'
import sys
from pathlib import Path
try:
    from neighbourly.cnf.dimacs import clause_bytes, dimacs_bytes
    from neighbourly.encoding.formula import build_encoder
    from neighbourly.maps import CombinatorialMap
except ImportError:
    sys.exit(3)
encoder = build_encoder(CombinatorialMap.from_file("data/matrices/topology_01.txt"), "S,H,A,B,I", 1)
python = dimacs_bytes(encoder.variables, clause_bytes(encoder.clauses), len(encoder.clauses))
lean = Path(sys.argv[1]).read_bytes()
if python == lean:
    print("map 1: Lean output is byte-identical to the Python encoder")
    sys.exit(0)
a, b = python.split(b"\n"), lean.split(b"\n")
for i, (x, y) in enumerate(zip(a, b)):
    if x != y:
        print(f"map 1: first difference at line {i + 1}: python {x!r} lean {y!r}")
        break
else:
    print(f"map 1: line counts differ: python {len(a)} lean {len(b)}")
sys.exit(1)
PY
then :; else
  rc=$?
  if [ "$rc" = 3 ]; then
    echo "warning: Python encoder not importable, map-1 comparison skipped"
  else
    status=1
  fi
fi

if [ "$status" = 0 ]; then echo "check_hashes: OK"; else echo "check_hashes: FAILED"; fi
exit "$status"
