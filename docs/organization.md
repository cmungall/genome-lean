# Repository organization

Bend is the default implementation. `Genome/` and `Biochemistry/` remain
independent biological domains; their `.lean` modules preserve the original
formal reference alongside the `.bend` implementation.

```text
Genome.bend                   public genomic facade
Genome/
  Coord.bend                  spaces, spans, strand, Allen and GIA
  Seq.bend                    DNA, codons and genetic codes
  Transcript.bend              exon chains and CDS
  Variant.bend                 checked edits and effects
  Assembly.bend                blocks and conservative chains
  Feature.bend                 feature contexts and SO predicates
  Examples/*.bend              plus/minus transcript examples
Biochemistry.bend             compositions, reactions and conservation
Biochemistry/Examples/*.bend  water, charge and ATP examples
LAWS.bend                     universal claims
PROOF.bend                    implementations of those claims
main.bend                     runnable example
Tests/
  All.bend                    direct imports of every first-party Bend module
  Acceptance.bend             independent expected-value proof regressions
  API.bend                    template instantiations for runtime tests
  runtime.ts                  independent JS/BigInt test oracles
  Runtime.bend                JS/native smoke checks
scripts/                      pinned compiler setup and verification
bend-toolchain                exact upstream compiler commit
```

## Dependencies

The genomic core and biochemical core do not depend on one another. Applications
may compose them. Public library roots exclude examples. Genomic modules depend
on coordinates and sequence, while variant/feature operations compose those
lower-level models. A future format adapter must depend on the biological core;
the core must never depend on an adapter. Add integration modules only for
concrete connections, such as gene products participating in reactions.

Generated compilers, probes, and binaries belong in ignored `.bend/`. Lean and
Mathlib artifacts belong in ignored `.lake/`. Do not vendor either dependency
checkout into source control.

## Adding Bend code

1. Add the source to its domain; keep examples beside the domain or subsystem.
2. Import every new `.bend` file directly in `Tests/All.bend`.
3. Add public behavior to the domain facade where appropriate.
4. Add independent positive, boundary, and rejection cases. State universal
   invariants in `LAWS.bend` and fill them in `PROOF.bend` when proven; do not
   relabel finite regression checks as universal proofs.
5. Document changed modeling assumptions and their sources.
6. Run `just test`; use `just build` to verify the native example.

Bend uses two-space indentation, `UpperCamelCase` types/constructors, and
`lowerCamelCase` functions. Law names follow the descriptive theorem names of
the reference. There are no unchecked-recursion annotations, holes, or
first-party foreign implementations. `scripts/check-bend.py` enforces module
coverage and source restrictions; Bend checks types and proofs.

## Lean reference

`Genome.lean` and `Biochemistry.lean` remain the public Lean roots;
`GenomeLean.lean` preserves the genomic compatibility import. Public roots
exclude examples, and `Tests/All.lean` gathers every Lean module.
New Lean modules must be imported directly there; register new Lean domain roots
and default targets in `lakefile.toml`. `just lean-test` retains the complete
build and transitive axiom audit, including private declarations.

The Bend workflow runs `just test` and `just build`. The separate Lean workflow
runs `just lean-cache` and `just lean-test`. See [Bend verification](bend.md)
for the precise difference in coverage and runtime representation.
