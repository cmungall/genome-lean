#!/usr/bin/env bash
set -euo pipefail
root=$(CDPATH= cd "$(dirname "$0")/.." && pwd)
revision=$(cat "$root/bend-toolchain")
compiler="$root/.bend/toolchain"
if ! command -v bun >/dev/null 2>&1; then
  echo 'Bun is required: https://bun.sh/docs/installation' >&2
  exit 1
fi
if [[ ! -f "$compiler/bend2/main.ts" ]] || [[ "$(git -C "$compiler" rev-parse HEAD)" != "$revision" ]]; then
  echo 'Run just setup to install the pinned Bend compiler.' >&2
  exit 1
fi
exec bun "$compiler/bend2/main.ts" "$@"
