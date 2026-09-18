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

# Check and audit the Lean code embedded in the tutorials.
docs-test:
    bash scripts/check.sh --docs

# Build the checked Verso tutorials and doc-gen4 API reference.
docs:
    bash scripts/build-docs.sh

# Build and serve documentation locally; open http://localhost:8000.
docs-serve port="8000": docs
    python3 -m http.server {{port}} --bind 127.0.0.1 --directory .lake/site
