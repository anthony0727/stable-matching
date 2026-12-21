#!/bin/sh
# From any directory, with elan on PATH. No remote service checks the proof.
set -eu
cd "$(dirname "$0")"

case "${1:-}" in
  --fetch)
    # Cache the transitive Mathlib imports used by the paper and the two component notes.
    modules=$(sed -n 's/^public import \(Mathlib\.[A-Za-z0-9_.]*\)$/\1/p' OneEdge/*.lean)
    test -n "$modules"
    # shellcheck disable=SC2086
    lake exe cache get $modules
    ;;
  "") ;;
  *) echo "usage: $0 [--fetch]" >&2; exit 2 ;;
esac

lake build OneEdge
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --fresh --verbose OneEdge
echo 'PASS: OneEdge built, axiom audit passed, and kernel replay succeeded.'
