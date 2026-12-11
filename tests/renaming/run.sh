#!/bin/sh
# Random completeness test of names on renamings (see gen.py), after `make`:
#   tests/renaming/run.sh SEED...
set -e
root=$(cd "$(dirname "$0")/../.." && pwd)
out=$(mktemp -d)
for seed in "$@"; do
  python3 "$root/tests/renaming/gen.py" "$seed" 20000 300 > "$out/R$seed.v" 2>/dev/null
  echo "seed $seed: $(grep -c '^Goal' "$out/R$seed.v") goals"
  (cd "$out" && rocq compile -w none -Q "$root/theories" ShiftedNames "R$seed.v" 2>&1 | grep -A3 "INCOMPLETE\|Error" || true)
done
