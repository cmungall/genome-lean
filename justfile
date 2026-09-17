# Find elan's tools even when its bin directory is absent from the shell PATH.
export PATH := env("PATH") + ":" + (env("ELAN_HOME", env("HOME") / ".elan") / "bin")

# List available commands.
default:
    @just --list

# Check all first-party modules and examples, reject incomplete proofs, and audit axioms.
test:
    bash scripts/check.sh

# Build every module and example without the additional proof audit.
build:
    lake build

# Download compiled dependencies for the pinned Mathlib version.
cache:
    lake exe cache get
