#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

if ! cmp -s lean-toolchain docbuild/lean-toolchain; then
  echo "Keep docbuild/lean-toolchain aligned with the library toolchain." >&2
  exit 1
fi

bash scripts/check.sh --docs
python3 scripts/prepare-docs.py
(
  cd docbuild
  lake build Genome:docs Biochemistry:docs
  # The interpreter avoids compiling all imported Mathlib modules to native code.
  lake env lean --run ManualMain.lean --output ../.lake/docbuild/tutorials
)
python3 scripts/package-docs.py
