#!/usr/bin/env bash
set -euo pipefail
root=$(CDPATH= cd "$(dirname "$0")/.." && pwd)
cd "$root"
python3 scripts/check-bend.py
bash scripts/bend.sh Tests/All.bend

# A broken checker must not make the proof gate green. Keep the rejected
# counterexample in ignored build storage, outside the module inventory.
mkdir -p .bend
cat > .bend/false-proof.bend <<'BEND'
import Base
def falseProof() -> {True{} == False{} : Bool}:
  {==}
BEND
if bash scripts/bend.sh .bend/false-proof.bend >.bend/false-proof.log 2>&1; then
  echo 'The compiler unexpectedly accepted a false equality.' >&2
  exit 1
fi
if ! grep -q 'Error:' .bend/false-proof.log; then
  cat .bend/false-proof.log >&2
  exit 1
fi

bun --preload ./.bend/toolchain/bend2/main.ts Tests/runtime.ts
bash scripts/bend.sh Tests/Runtime.bend
bash scripts/bend.sh Tests/Runtime.bend -o .bend/runtime-tests
.bend/runtime-tests
