# Repository Guidelines

## Project Structure & Module Organization

Bend 2 is the default implementation. `Genome/` and `Biochemistry/` are independent
biological domains, with public roots `Genome.bend` and `Biochemistry.bend`.
Keep examples beside their domain or subsystem. Public roots exclude examples;
`Tests/All.bend` directly imports every first-party Bend module.
`LAWS.bend` states universal claims and `PROOF.bend` implements them.

The original `.lean` files remain as the formal reference. Their public roots
are `Genome.lean` and `Biochemistry.lean`; `GenomeLean.lean` preserves the genomic
import path, and `Tests/All.lean` collects every Lean module for verification.
Do not claim the Bend and Lean proof suites are equivalent; see `docs/bend.md`.

`scripts/` contains verification tooling, `.github/workflows/` contains CI, and
`docs/` contains model contracts and design notes. Generated Bend dependencies
and builds belong in ignored `.bend/`; Lean artifacts belong in ignored `.lake/`.
Keep format adapters dependent on the biological core, never the reverse.
See `docs/organization.md`.

## Build, Test, and Development Commands

Install Bun, Git, Python 3, clang 14+, and just. Bend's exact revision is pinned
in `bend-toolchain`. Lean and Mathlib remain pinned to 4.24.0 for the reference.

- `just`: list available recipes.
- `just setup`: fetch the pinned Bend compiler.
- `just build`: check every Bend module and compile `.bend/genome-bend`.
- `just test`: check source coverage/restrictions, proofs, regressions, JS and native execution.
- `just proof`: check the universal Bend laws independently.
- `just run`: run the example on the JS backend.
- `bash scripts/bend.sh Genome/Variant.bend`: check one Bend module.
- `just lean-cache`, `just lean-build`, `just lean-test`: original Lean verification.
- `lake build Biochemistry.Reaction.Balance`: rebuild one Lean reference module.

## Coding Style & Naming Conventions

Use two-space indentation for fields and bodies, with four-space continuations.
Use `UpperCamelCase` for types, constructors, and module filenames, `lowerCamelCase`
for functions, and descriptive law names such as `reaction_reverse_involutive`.
Document public assumptions, checked boundaries, and helper preconditions.
Bend records are candidates: checked operations must reject malformed input.
Follow nearby Lean style in reference files; compiler warnings remain errors.

## Testing Guidelines

Add positive, boundary, and rejection cases with independently specified expected
results, and a regression for every fixed defect. Concrete equality checks are
not universal proofs. Use `Tests/runtime.ts` for independent compiled-backend
oracles and `Tests/Runtime.bend` for native/JS smoke checks. Import every new Bend
module directly in `Tests/All.bend`. Run `just test` before submitting changes.

Do not introduce Bend proof holes, `@unsafe`, or first-party foreign implementations.
Do not introduce Lean `sorry`, `admit`, new axioms, or `native_decide`. Do not weaken
statements merely to make proofs pass. Review biological assumptions against
sources and update the relevant contract in `docs/`.

For Lean changes, import new modules directly in `Tests/All.lean`, register new
domain roots in `lakefile.toml`, and run `just lean-test`.

## Commit & Pull Request Guidelines

Use concise, capitalized imperative summaries, matching existing history:
“Add shared just test target and GIA reference.” No Conventional Commit prefix
is required. Keep commits focused.

PR descriptions should explain the problem, resulting behavior, changed modeling
assumptions, and validation performed. Link relevant issues and identify remaining
limitations. Keep credentials in GitHub Actions secrets; reviewer setup is
documented in `docs/code-review.md`.
