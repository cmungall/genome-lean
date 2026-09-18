# Repository organization

The root Lake package contains independent biological domains. A separate
`docbuild/` package provides tutorials and generated API documentation. The
package and repository retain the name GenomeLean; this does not require future
domains to use the `Genome` namespace.

```text
Genome.lean                   public genomic imports
GenomeLean.lean               compatibility import of Genome
Genome/
  Coord/ Seq/ Transcript/ Variant/ Assembly/ Feature/ SO/
  Examples/                   checked genomic examples and regressions
Biochemistry.lean             public biochemical imports
Biochemistry/
  Composition.lean
  Reaction/
    Basic.lean
    Balance.lean
  Examples/                   checked reaction examples
Tests/
  All.lean                    exhaustive imports for CI and proof auditing
scripts/                      build and audit tooling
docs/                         model contracts and design documentation
docbuild/
  Tutorials/                  checked Verso tutorial chapters
  Tutorials.lean              tutorial table of contents
  ManualMain.lean             tutorial HTML generator
  lakefile.toml               pinned Verso and doc-gen4 dependencies
```

## Dependency direction

The core of each domain stands alone. In particular, `Biochemistry` does not
import `Genome`. If both domains later need the same mathematical structure,
extract it when there are concrete uses in both domains. Connections between
domains, such as gene products participating in reactions, should live in
explicit integration modules rather than creating cyclic domain dependencies.

Public root modules collect the semantic library and exclude examples.
`GenomeLean.lean` preserves the existing genomic import path; it does not make
genomic consumers depend on biochemistry. Individual modules remain directly
importable.

Future format-specific representations belong with the domain they describe.
For example, `Genome/Format/GFF3/` can contain raw rows, document structure,
parsing, validation, and interpretation into the genomic core. The core must
not import the adapter. Format validity and successful interpretation into a
restricted biological model are separate properties. No GFF adapter is included
in this refactor.

Executable applications will live under `Apps/` and compose these libraries
with file handling and command-line interfaces. Add application build targets
and integration checks when an application is implemented.

## Examples and tests

Examples belong to their domain or subsystem. Existing end-to-end genomic
examples remain in `Genome/Examples/`; a substantial subsystem can have its own
`Examples/` directory. Examples are executable documentation: their definitions
and propositions are checked by Lean, and they also protect against regressions.

Additional test fixtures, command-line tests, and cross-domain integration tests
can live under `Tests/`, grouped by domain when useful. A subsystem-specific test
does not need to move out of its subsystem merely because it is called a test.
The global part is the verification entry point and coverage enforcement.

Guided tutorials live in `docbuild/Tutorials/` and reuse the domain examples.
Their separate package keeps documentation tools out of ordinary library
dependencies. `just docs-test` checks every documentation module and audits
its retained declarations, including named tutorial proofs. `just docs` also
generates the tutorial site and API reference. Both library and documentation
checks run in CI; see [documentation instructions](documentation.md).

## Adding a module or domain

1. Put the Lean source under its domain, or another appropriately named root.
2. Add its direct import to `Tests/All.lean`. Every first-party library module
   must be represented, including examples and new roots. Documentation modules
   under `docbuild/` use the separate documentation inventory and audit.
3. If it is public library functionality, add it to the appropriate public
   domain root. Keep example imports out of public roots.
4. For a new domain, register its Lake library and default build target.
   Add its `Domain:docs` target to `scripts/build-docs.sh` for API documentation.
5. Run `just test`.

The check script discovers first-party Lean sources rather than relying on a
fixed list of biological domains. Its module inventory also drives the proof
audit, which identifies declarations by the modules that own them, including
private declarations. Adding a directory must not provide a way to bypass
coverage, incomplete-proof checks, or the transitive audit.
