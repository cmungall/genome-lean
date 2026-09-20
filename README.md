# GenomeBend

A [Bend 2](https://github.com/bendlang/bend) implementation of the GenomeLean
biological models. Genomics covers finite coordinates, interval relations,
splicing, coding sequences, reference-checked edits, partial assembly mappings,
and a small structural interpretation of Sequence Ontology. The independent
biochemistry domain checks exact reaction stoichiometry and atom/charge balance.

Bend is the default build and test target. The original `.lean` files remain as
an independently checkable specification and proof reference. The executable
models have been rewritten; **the full Lean theorem suite has not been ported**.
See [migration and verification coverage](docs/bend.md).

## Setup and run

Install [Bun](https://bun.sh/docs/installation), [just](https://just.systems/),
Python 3, Git, and clang 14 or newer, then run:

```sh
just setup   # Fetch the exact Bend 2 compiler revision in bend-toolchain.
just test    # Check sources, laws, regressions, JS execution, and native execution.
just run     # Run the example on the JS backend.
just build   # Produce .bend/genome-bend, a native executable.
.bend/genome-bend
```

The example prints:

```text
Toy cDNA: ATGGCT
Genomic position 9 T>C: synonymous
ATP hydrolysis balanced: True
```

The compiler is Bend **2.0.5**, pinned by commit in [`bend-toolchain`](bend-toolchain).
This targets the linked repository's Bend 2 `main` implementation; the old
`cargo install bend-lang` / HVM toolchain is incompatible. The wrapper
`bash scripts/bend.sh <file.bend>` always uses the pinned local compiler.
Dependencies and generated binaries live in ignored `.bend/`.
CI pins Bun 1.2.5 and runs the same commands. GPU execution is not required or tested.

## Library

| Module | Responsibility |
| --- | --- |
| [`Genome.bend`](Genome.bend) | Public splicing, effect, assembly, and SO facade |
| [`Genome/Coord.bend`](Genome/Coord.bend) | Named spaces, bounded spans, strand reversal, all 13 Allen relations, GIA |
| [`Genome/Seq.bend`](Genome/Seq.bend) | A/C/G/T DNA, reverse complement, codons, complete translation, custom genetic codes |
| [`Genome/Transcript.bend`](Genome/Transcript.bend) | Validated exon chains, point projection, splicing, introns, phase-zero CDS |
| [`Genome/Variant.bend`](Genome/Variant.bend) | Reference checking, edit application/projection, coding changes and effects |
| [`Genome/Assembly.bend`](Genome/Assembly.bend) | Oriented blocks and conservative unique-source chain mapping |
| [`Genome/Feature.bend`](Genome/Feature.bend) | Evidence-dependent structural SO predicates |
| [`Biochemistry.bend`](Biochemistry.bend) | Species catalogs, compositions, signed charge, reaction balance, reversal/scaling |

Import a module with a file-relative alias, for example:

```python
import Base
import ./Genome/Coord.bend as C

def main() -> Maybe<&2, C.AllenRel>:
  C.classifyAllen(
    C.Span{C.Space{"chr1", 100n}, 2n, 8n},
    C.Span{C.Space{"chr1", 100n}, 8n, 12n})
```

This evaluates to `Some{Meets{}}`. Domain-local examples are in
[`Genome/Examples/`](Genome/Examples/) and
[`Biochemistry/Examples/`](Biochemistry/Examples/).
The public roots exclude example data.

## Contracts and verification

Coordinates are zero-based and half-open. Empty spans represent boundaries;
Allen/GIA relations require nonempty regions. Named spaces must match.
Transcripts validate strand, genomic order/disjointness, and exact cDNA tiling.
CDSs are nonempty, phase zero, and divisible by three. Translation retains stop
positions and rejects incomplete trailing codons.

Effects accept reference-matching SNVs, pure insertions, and pure deletions
within one exon and the CDS. Insertions must be strictly inside both boundaries.
Assembly chains reject gaps, crossings, duplicate hits, and partial competing
overlaps. Chemistry uses explicit ionic compositions and checks every element
present in the species catalog as well as charge. Conservation makes no claim
about kinetics or physical feasibility.

`just test` checks every source in [`Tests/All.bend`](Tests/All.bend), rejects
proof holes, unchecked recursion and first-party foreign implementations,
checks [`LAWS.bend`](LAWS.bend) through [`PROOF.bend`](PROOF.bend), and verifies
192 concrete equalities, including all 64 NCBI standard codon assignments.
It also runs over 51,000 independent runtime assertions and 20 smoke checks on
each of the JS and native backends. A deliberately false proof must be rejected.
`just proof` checks the universal laws separately.

Bend records hold candidate data. Validated entry points return `None` or `False`
for invalid data; raw arithmetic helpers require the documented preconditions.
This differs from Lean's proof-bearing constructors. Native Bend `Nat` values
and intermediates are limited to `2^48 - 1`; overflow aborts. These are small
biological models, with no genome-scale performance claim.

See [coordinate semantics](docs/coordinates.md),
[biochemistry assumptions and sources](docs/biochemistry.md),
[Bend API and proof coverage](docs/bend.md), and
[repository organization](docs/organization.md).

## Lean reference

Lean 4.24.0 and Mathlib v4.24.0 remain pinned. With
[elan](https://github.com/leanprover/elan) installed:

```sh
just lean-cache
just lean-test
```

`lean-test` retains the original all-module build and transitive axiom audit;
it rejects `sorry`, `admit`, new axioms, and `native_decide`. The separate Lean
CI workflow continues to verify that reference. `Genome.lean`,
`Biochemistry.lean`, and the `GenomeLean.lean` compatibility import are retained.
