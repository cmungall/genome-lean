#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

case "${1:-}" in
  "") mode=library ;;
  --docs) mode=documentation ;;
  *) echo "Usage: $0 [--docs]" >&2; exit 2 ;;
esac
if [[ "$#" -gt 1 ]]; then
  echo "Usage: $0 [--docs]" >&2
  exit 2
fi

# Discover sources rather than assuming a fixed set of biological domains. The
# documentation package has its own compile/audit pass, but both modes scan all
# source text. Dependency/build directories and the audit driver are tooling.
sources=$(find . -type d \( -name '.git' -o -name '.lake' \) -prune -o \
  -type f -name '*.lean' ! -path './scripts/Audit.lean' -print | LC_ALL=C sort)
if [[ -z "$sources" ]]; then
  echo "No first-party Lean sources were found." >&2
  exit 1
fi

library_modules=()
documentation_modules=()
source_paths=()
while IFS= read -r source; do
  source="${source#./}"
  source_paths+=("$source")
  if [[ "$source" == docbuild/* ]]; then
    module="${source#docbuild/}"
    module="${module%.lean}"
    module="${module//\//.}"
    documentation_modules+=("$module")
    continue
  fi
  module="${source%.lean}"
  module="${module//\//.}"
  if [[ "$module" != "Tests.All" ]] && ! grep -Fxq "import $module" Tests/All.lean; then
    echo "Add 'import $module' to Tests/All.lean so its declarations are audited." >&2
    exit 1
  fi
  library_modules+=("$module")
done <<< "$sources"
python3 scripts/source_policy.py "${source_paths[@]}"

# Reject invalid fixtures before self-tests: the end-to-end regression invokes
# this gate in a minimal temporary repository, which has no test suite of its own.
python3 -m unittest discover -s scripts -p 'test_source_policy.py'

mkdir -p .lake
targets=()
if [[ "$mode" == library ]]; then
  if [[ "${#library_modules[@]}" -eq 0 ]]; then
    echo "No library modules were found." >&2
    exit 1
  fi
  manifest="$PWD/.lake/first-party-modules.txt"
  printf '%s\n' "${library_modules[@]}" > "$manifest"
  for module in "${library_modules[@]}"; do targets+=("+$module"); done
  # Explicit module targets reject sources outside registered Lake libraries.
  lake build "${targets[@]}"
  GENOMELEAN_AUDIT_MANIFEST="$manifest" \
    lake env lean -DwarningAsError=true scripts/Audit.lean
else
  if [[ "${#documentation_modules[@]}" -eq 0 ]]; then
    echo "No documentation modules were found." >&2
    exit 1
  fi
  manifest="$PWD/.lake/documentation-modules.txt"
  printf '%s\n' "${documentation_modules[@]}" > "$manifest"
  for module in "${documentation_modules[@]}"; do targets+=("+$module"); done
  mkdir -p .lake/docbuild
  audit="$PWD/.lake/docbuild/Audit.lean"
  # Import every discovered documentation module, including retained theorem
  # declarations from Verso's checked blocks, then reuse the same proof policy.
  {
    for module in "${documentation_modules[@]}"; do printf 'import %s\n' "$module"; done
    sed '/^import Tests.All$/d' scripts/Audit.lean
  } > "$audit"
  (
    cd docbuild
    lake build "${targets[@]}"
    GENOMELEAN_AUDIT_MANIFEST="$manifest" \
      lake env lean -DwarningAsError=true "$audit"
  )
fi
