#!/bin/sh
# Time declaring a syntax's instances from its laws, and elaborating
# statements that use them.  Usage (after `make`):
#   tests/bench/instances/run.sh S FAM R n...
# S sorts, FAM one of OWN ON MIX (see gen.py), R definitions per file,
# each with n substitutions.  Prints the milliseconds per instance
# declared (median), then, per n, the milliseconds per substitution.
set -e
root=${ROOT:-$(cd "$(dirname "$0")/../../.." && pwd)}
gen="$(cd "$(dirname "$0")" && pwd)/gen.py"
S=$1; fam=$2; R=$3; shift 3
out=$(mktemp -d)
python3 "$gen" syn "$S" > "$out/Syn$S.v"
d=$(cd "$out" && rocq compile -w none -Q "$root/theories" ShiftedNames -Q . Bench "Syn$S.v" 2>&1 \
    | grep -o "Finished transaction in [0-9.]* secs" | grep -o "[0-9.]*" | sort -n \
    | awk '{a[NR]=$1} END {printf "%.2f", 1000*a[int((NR+1)/2)]}')
echo "S$S: $d ms per instance declared"
for n in "$@"; do
  f="$out/T.v"
  python3 "$gen" stmt "$S" "$fam" "$n" "$R" > "$f"
  t=$(cd "$out" && rocq compile -w none -Q "$root/theories" ShiftedNames -Q . Bench "$(basename "$f")" 2>&1 \
      | grep -o "Finished transaction in [0-9.]* secs" | grep -o "[0-9.]*" | sort -n \
      | awk -v n="$n" '{a[NR]=$1} END {printf "%.3f", 1000*a[int((NR+1)/2)]/n}')
  echo "S$S $fam n=$n: $t ms per substitution"
done
