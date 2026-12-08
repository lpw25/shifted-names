#!/bin/sh
# Time elaborating statements whose substitutions' instances are named
# or found by search.  Usage (after `make`):
#   tests/bench/search/run.sh S FAM R n...
# S sorts, FAM one of OWN ON MIX (see gen.py), R definitions per file,
# each with n substitutions.  Prints, per n, the milliseconds per
# substitution, named then searched, and their ratio.
set -e
root=${ROOT:-$(cd "$(dirname "$0")/../../.." && pwd)}
gen="$(cd "$(dirname "$0")" && pwd)/gen.py"
S=$1; fam=$2; R=$3; shift 3
out=$(mktemp -d)
python3 "$gen" syn "$S" > "$out/Syn$S.v"
(cd "$out" && rocq compile -w none -Q "$root/theories" ShiftedNames -Q . Bench "Syn$S.v")
for n in "$@"; do
  line="S$S $fam n=$n:"
  for m in named search; do
    f="$out/T$m.v"
    python3 "$gen" stmt "$S" "$fam" "$n" "$R" "$m" > "$f"
    t=$(cd "$out" && rocq compile -w none -Q "$root/theories" ShiftedNames -Q . Bench "$(basename "$f")" 2>&1 \
        | grep -o "Finished transaction in [0-9.]* secs" | grep -o "[0-9.]*" | sort -n \
        | awk -v r="$R" -v n="$n" '{a[NR]=$1} END {printf "%.3f", 1000*a[int((NR+1)/2)]/n}')
    line="$line $m $t"
    eval "t_$m=$t"
  done
  echo "$line ratio $(echo "scale=1; $t_search / $t_named" | bc)"
done
