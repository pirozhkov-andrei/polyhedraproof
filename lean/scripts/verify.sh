#!/usr/bin/env bash
# Check the Lean proof of Theorem A from a checkout of the repository:
#
#   bash lean/scripts/verify.sh [--no-cache] [--batch N]
#
# 1. Fetch the prebuilt dependencies: Mathlib's oleans (`lake exe cache get`) and Tau Ceti's
#    (`lake cache get --package=TauCeti`), unless --no-cache is given. Without them the build
#    compiles Mathlib and Tau Ceti from source, which takes hours.
# 2. `lake build`: every module of K12, including the kernel checks (`decide +kernel`) of the
#    case-list certificate (the emitter `k12-emit` is built by `check_hashes.sh`). Lake builds as
#    many modules at once as the machine has cores, and each of the 192 shard modules of the
#    certificate takes up to about 2 GB: with --batch N the shard modules are built first, N at a
#    time (one `lake build` each), which bounds the memory on a machine with many cores and little
#    memory.
# 3. Regenerate the case-list certificate (`gen_cases.py --check`) and compare it byte for
#    byte with the committed files (skipped with a warning without a C compiler; the kernel
#    checks the committed certificate either way).
# 4. Axiom audit: `lake lean scripts/axioms.lean` must print exactly `AXIOMS.txt`, every line
#    must name only `propext`, `Classical.choice` and `Quot.sound`, and the two final theorems
#    `K12.theoremA` and `K12.theoremA_article` must be among them.
# 5. The hash link (`check_hashes.sh`): the 59 formulas emitted by the Lean encoder are the
#    released ones, byte for byte.
#
# Exit status 0 only if every step passes. Environment: PYTHON (default: python3, 3.10 or newer).
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
LEAN="$ROOT/lean"
PYTHON="${PYTHON:-python3}"
export PATH="$HOME/.elan/bin:$PATH"
CACHE=1
BATCH=0
while [ "$#" -gt 0 ]; do
  case "$1" in
    --no-cache) CACHE=0 ;;
    --batch) BATCH="${2:-}"; shift ;;
    -h|--help) sed -n '2,24p' "${BASH_SOURCE[0]}" | sed 's/^# \{0,1\}//'; exit 0 ;;
    *) echo "verify.sh: unknown argument $1" >&2; exit 2 ;;
  esac
  shift
done
if ! [[ "$BATCH" =~ ^[0-9]+$ ]]; then echo "verify.sh: --batch needs a number" >&2; exit 2; fi
OUT="$(mktemp -d)"
trap 'rm -rf "$OUT"' EXIT
step() { printf '\n== %s\n' "$*"; }
status=0

cd "$LEAN"
step "toolchain $(cat lean-toolchain)"
lake --version
"$PYTHON" - lake-manifest.json <<'PY'
import json, sys
for p in json.load(open(sys.argv[1], encoding="utf-8"))["packages"]:
    if p["name"] in ("TauCeti", "mathlib"):
        print(f"{p['name']}: {p.get('inputRev')} at {p['rev']}")
PY

if [ "$CACHE" = 1 ]; then
  step "fetching the caches of Mathlib and Tau Ceti"
  lake exe cache get
  lake cache get --package=TauCeti
fi

step "lake build"
start=$(date +%s)
if [ "$BATCH" -gt 0 ]; then
  shards=()
  for file in K12/Compute/Cases/Shard*.lean; do
    module="${file%.lean}"
    shards+=("+${module//\//.}")
  done
  for ((i = 0; i < ${#shards[@]}; i += BATCH)); do
    echo "shard modules $((i + 1))-$((i + BATCH < ${#shards[@]} ? i + BATCH : ${#shards[@]})) of ${#shards[@]}"
    if ! lake build "${shards[@]:i:BATCH}" > "$OUT/batch.log" 2>&1; then
      cat "$OUT/batch.log"
      echo "verify: FAILED (lake build)"
      exit 1
    fi
  done
fi
lake build
echo "build: $(( $(date +%s) - start )) s"

step "case-list certificate"
if command -v cc >/dev/null 2>&1; then
  "$PYTHON" scripts/gen_cases.py --check || status=1
else
  echo "warning: no C compiler (cc), the regeneration of the certificate is skipped"
fi

step "axiom audit"
lake lean scripts/axioms.lean > "$OUT/axioms.txt"
allowed=' propext Classical.choice Quot.sound '
while IFS= read -r line; do
  case "$line" in
    *" does not depend on any axioms") ;;
    *" depends on axioms: ["*"]")
      list="${line#*depends on axioms: [}"
      list="${list%]}"
      IFS=',' read -ra axioms <<< "$list"
      for axiom in "${axioms[@]}"; do
        axiom="${axiom# }"
        if [[ "$allowed" != *" $axiom "* ]]; then
          echo "unexpected axiom $axiom: $line"
          status=1
        fi
      done ;;
    *) echo "unexpected output: $line"; status=1 ;;
  esac
done < "$OUT/axioms.txt"
for theorem in K12.theoremA K12.theoremA_article; do
  if ! grep -qxF "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" \
      "$OUT/axioms.txt"; then
    echo "$theorem: missing, or not on exactly propext, Classical.choice, Quot.sound"
    status=1
  fi
done
if ! diff -u AXIOMS.txt "$OUT/axioms.txt"; then
  echo "the output of scripts/axioms.lean differs from AXIOMS.txt"
  status=1
fi
if [ "$status" = 0 ]; then
  echo "$(wc -l < "$OUT/axioms.txt") declarations, all on propext, Classical.choice and" \
    "Quot.sound at most, as AXIOMS.txt records"
  head -2 "$OUT/axioms.txt"
fi

step "hash link"
PYTHON="$PYTHON" bash scripts/check_hashes.sh || status=1

if [ "$status" = 0 ]; then echo; echo "verify: OK"; else echo; echo "verify: FAILED"; fi
exit "$status"
