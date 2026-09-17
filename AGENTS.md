# Repository Guidelines

## Project Structure & Module Organization

`Genome/` and `Biochemistry/` are independent Lean domains. Public entry points
are `Genome.lean` and `Biochemistry.lean`; `GenomeLean.lean` preserves the genomic
import path. Keep examples beside their domain or subsystem, such as
`Biochemistry/Examples/`. Public imports exclude examples; `Tests/All.lean`
collects all modules for verification.

`scripts/` contains verification tooling, `.github/workflows/` contains CI, and
`docs/` contains model contracts and design notes. Generated dependencies and
build artifacts belong in ignored `.lake/`. Keep format adapters dependent on
the biological core, never the reverse. See `docs/organization.md`.

## Build, Test, and Development Commands

Install `elan` and `just`. Lean and Mathlib are pinned to version 4.24.0.

- `just`: list available recipes.
- `just cache`: download compiled Mathlib dependencies for initial setup.
- `just build`: compile all modules and examples without the extra proof audit.
- `just test`: run source checks, compile everything, and audit proof dependencies;
  this is the GitHub Actions verification command.
- `lake build Biochemistry.Reaction.Balance`: rebuild one module during development.

## Coding Style & Naming Conventions

Follow nearby Lean style: two-space indentation for fields and tactic bodies,
and four-space continuations. Use `UpperCamelCase` for types and module filenames,
`lowerCamelCase` for functions, and descriptive theorem names such as
`balanced_scale_iff`. Place operations in appropriate namespaces. Document public
assumptions with `/-- ... -/` and module overviews with `/-! ... -/`.
No standalone formatter is configured; compiler warnings are errors.

## Testing Guidelines

Lean checks examples as both executable documentation and regression tests.
Add positive, boundary, and rejection cases with independently specified expected
results. Add a regression example for each fixed defect.

Import every new module directly in `Tests/All.lean`; register new domain roots
in `lakefile.toml`. Run `just test` before submitting changes. Do not introduce
`sorry`, `admit`, new axioms, or `native_decide`. Do not weaken theorem statements
merely to make proofs pass. Review biological assumptions against sources and
update the relevant model contract in `docs/`.

## Commit & Pull Request Guidelines

Use concise, capitalized imperative summaries, matching existing history:
“Add shared just test target and GIA reference.” No Conventional Commit prefix
is required. Keep commits focused.

PR descriptions should explain the problem, resulting behavior, changed modeling
assumptions, and validation performed. Link relevant issues and identify remaining
limitations. Keep credentials in GitHub Actions secrets; reviewer setup is
documented in `docs/code-review.md`.
