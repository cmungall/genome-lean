#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

check_source() {
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide)([^[:alnum:]_]|$)' "$1"; then
    echo "Forbidden proof construct in $1" >&2
    exit 1
  fi
}

# Keep the root import complete so the environment audit sees every module.
check_source GenomeLean.lean
while IFS= read -r source; do
  check_source "$source"
  module="${source%.lean}"
  module="${module//\//.}"
  if ! grep -Fxq "import $module" GenomeLean.lean; then
    echo "Add 'import $module' to GenomeLean.lean so its declarations are audited." >&2
    exit 1
  fi
done < <(find Genome -type f -name '*.lean' | sort)

lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
