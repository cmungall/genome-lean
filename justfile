# Elan is only needed for the retained Lean reference targets.
export PATH := env("PATH") + ":" + (env("ELAN_HOME", env("HOME") / ".elan") / "bin")

# List available commands.
default:
    @just --list

# Install the exact Bend 2 revision recorded in bend-toolchain (requires Bun).
setup:
    bash scripts/setup-bend.sh

# Check every Bend module, prove laws, and run JS and native regression tests.
test:
    bash scripts/check-bend.sh

# Check every module and compile the runnable example with clang.
build:
    bash scripts/bend.sh Tests/All.bend
    bash scripts/bend.sh main.bend -o .bend/genome-bend

# Run the toy transcript and ATP examples on the JS backend.
run:
    bash scripts/bend.sh main.bend

# Check universal Bend laws independently of the examples.
proof:
    bash scripts/bend.sh PROOF.bend

# Build the original Lean reference.
lean-build:
    lake build

# Audit the original Lean proofs and examples.
lean-test:
    bash scripts/check.sh

# Download the original pinned Mathlib cache.
lean-cache:
    lake exe cache get

# Compatibility alias for the Lean cache.
cache: lean-cache
