#!/usr/bin/env bash
set -euo pipefail
root=$(CDPATH= cd "$(dirname "$0")/.." && pwd)
revision=$(cat "$root/bend-toolchain")
compiler="$root/.bend/toolchain"
command -v bun >/dev/null 2>&1 || { echo 'Install Bun first: https://bun.sh' >&2; exit 1; }
mkdir -p "$root/.bend"
if [[ ! -d "$compiler/.git" ]]; then
  git init -q "$compiler"
  git -C "$compiler" remote add origin https://github.com/bendlang/bend.git
fi
git -C "$compiler" fetch --depth 1 origin "$revision"
git -C "$compiler" checkout --detach "$revision"
bash "$root/scripts/bend.sh" --version
