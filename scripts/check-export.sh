#!/bin/sh
# Recheck the full project, vendor sources and their transitive dependencies.
# All checkers consume the same export, including the imported proofs.
set -eu
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1
bin=$(lean --print-prefix)/bin
for checker in leanchecker leanchecker-paranoid nanoda_bin lean4lean; do
  if [ ! -x "$bin/$checker" ]; then
    printf 'Missing %s in the pinned Lean toolchain.\n' "$checker" >&2
    exit 1
  fi
done

lake build equilateral-export

umask 077
proof=$(mktemp "${TMPDIR:-/tmp}/equilateral-proof.XXXXXXXX")
trap 'rm -f "$proof"' EXIT
trap 'exit 1' HUP INT TERM
lake env .lake/build/bin/equilateral-export > "$proof"
test -s "$proof"

printf '\n%s\n' 'Lean kernel replay from the export'
"$bin/leanchecker" --from-export "$proof"
printf '\n%s\n' 'leanchecker-paranoid replay from the export'
"$bin/leanchecker-paranoid" --from-export "$proof"
printf '\n%s\n' 'Nanoda with the three standard axioms permitted'
"$bin/nanoda_bin" scripts/nanoda.json < "$proof"
printf '\n%s\n' 'Lean4Lean replay from the export'
"$bin/lean4lean" --import "$proof"
printf '\n%s\n' 'All export checks passed.'
