#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

check_source() {
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide)([^[:alnum:]_]|$)' "$1"; then
    echo "Forbidden proof construct in $1" >&2
    exit 1
  fi
}

# Discover sources rather than assuming a fixed set of biological domains. Only
# dependency/build directories and the audit driver itself are outside the library.
sources=$(find . \( -path './.git' -o -path './.lake' -o -path './.bend' \) -prune -o \
  -type f -name '*.lean' ! -path './scripts/Audit.lean' -print | LC_ALL=C sort)
if [[ -z "$sources" ]]; then
  echo "No first-party Lean sources were found." >&2
  exit 1
fi

mkdir -p .lake
manifest=.lake/first-party-modules.txt
: > "$manifest"
targets=()
while IFS= read -r source; do
  source="${source#./}"
  check_source "$source"
  module="${source%.lean}"
  module="${module//\//.}"
  if [[ "$module" != "Tests.All" ]] && ! grep -Fxq "import $module" Tests/All.lean; then
    echo "Add 'import $module' to Tests/All.lean so its declarations are audited." >&2
    exit 1
  fi
  printf '%s\n' "$module" >> "$manifest"
  targets+=("+$module")
done <<< "$sources"

# Explicit module targets also reject sources not registered with a Lake library.
lake build "${targets[@]}"
lake env lean -DwarningAsError=true scripts/Audit.lean
