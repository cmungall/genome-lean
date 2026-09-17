# GenomeLean

A Lean 4 library for finite genomic coordinates, interval relations, splicing,
coding sequences, reference-checked edits, and partial assembly mappings.
The first end-to-end example proves that a genomic SNV projects through a
two-exon transcript and preserves its translated sequence.

The implementation follows [the implementation plan](docs/genomelean_implementation_plan.docx).
All eleven phases have compiling modules and checked examples. This is a small
formal model, not an annotation pipeline or a complete model of molecular biology.

## Build and verify

Install [elan](https://github.com/leanprover/elan) and
[just](https://just.systems/man/en/packages.html), then run:

```sh
just cache  # First setup: download the compiled Mathlib dependencies.
just test   # The same verification target used by GitHub Actions.
```

`lean-toolchain` selects Lean **4.24.0**. Mathlib **v4.24.0** and all transitive
dependencies are pinned by `lake-manifest.json`. The initial Mathlib cache download
is substantial; subsequent builds reuse it.

`just test` runs `scripts/check.sh`, which:

1. Rejects `sorry`, `admit`, additional `axiom` declarations, and `native_decide`.
2. Requires every module to be imported by `GenomeLean.lean`, so none escape the audit.
3. Builds all modules, proofs, and checked examples; compiler warnings are errors.
4. Audits the transitive axioms of project declarations, including private ones.
   Only Lean's standard `propext`, `Classical.choice`, and `Quot.sound` are allowed.

GitHub Actions runs `just test` on pushes and pull requests. Use `just build` for
a build without the additional audit, or `just` to list commands. The recipes
also find tools in elan's installation directory. The script remains directly
usable as `bash scripts/check.sh` when `lake` is on `PATH`.

These checks establish that the stated theorems follow from the definitions and
allowed axioms. They do not establish that every definition captures the intended
biology, that the specification covers every case, or that changing both a
definition and its tests preserves the intended behavior. Review the definitions
and theorem statements against sources, keep independently specified expected
results in examples, and add a regression example for each discovered defect.
For example, an incorrect identity function is involutive too; involution alone
would not establish the intended DNA complement mapping.

Import the complete library with `import GenomeLean`, or import individual modules.

## Acceptance example

[`Genome/Examples/ToyTranscript.lean`](Genome/Examples/ToyTranscript.lean)
uses the following forward-strand sequence:

```text
genomic coordinates   [0,3)       [3,7)       [7,10)      [10,12)
                       ATG        AAAA         GCT          TT
                       exon       intron       exon         flank

cDNA coordinates      [0,3)                    [3,6)
                       ATG                     GCT
                                               GCC after genomic position 9 T→C

translation            Met                     Ala          (before and after)
```

Named theorems prove that the genomic exons do not abut, their cDNA projections do,
the intron is removed, position 9 projects to position 5, the edit is synonymous,
and translation is preserved. The example also checks that applying the genomic
SNV and then splicing gives the same edited cDNA. Its SO classifications follow
from predicates and the classifier correctness theorem.

[`MinusTranscript.lean`](Genome/Examples/MinusTranscript.lean) checks reverse
orientation, allele reverse complements, a nonzero CDS offset, and indel effects.
The examples also reject wrong reference alleles, intronic and crossing edits,
exon-boundary insertions, unsupported replacements, assembly gaps, and ambiguous
assembly mappings.

## Modules and checked properties

| Phase | Modules | Main checked properties |
| --- | --- | --- |
| 0 | Lake configuration, `scripts/`, CI | Pinned dependencies, complete build, proof audit |
| 1 | `Genome/Coord/Space`, `Span` | Bounded spans, containment transitivity, symmetric overlap, abutment excludes overlap |
| 2 | `Genome/Coord/Allen` | All 13 relations, executable classification, soundness, exactly one relation |
| 3 | `Genome/Coord/GIA` | Unions of Allen relations, endpoint equivalences, symmetry and inverse laws |
| 4 | `Genome/Strand` | Reverse span length and involution |
| 5 | `Genome/Seq/` | Complement/reverse-complement involution, slice lengths and concatenation, three-base codons, all 64 standard code entries |
| 6 | `Genome/Transcript/Splice` | Exon disjointness and orientation, exact cDNA tiling, point roundtrips, spliced length, derived introns |
| 7 | `Genome/Transcript/CDS` | Bounded codon indices, lossless codon partition, total codon lookup and translation |
| 8 | `Genome/Variant/` | Reference-checked application, edit lengths, exon projection, translation-based synonymous classification |
| 9 | `Genome/Assembly/` | Strand-aware single-block mapping, inverse/length proofs, unique-hit chain mapping |
| 10 | `Genome/Feature/`, `Genome/SO/` | Predicate interpretation, checked region subclasses and exon containment, synonymous variant classification |

`Genome/Examples/AllenRelations.lean` exercises every Allen relation.
`Genome/Examples/Boundaries.lean` checks empty spans and coordinate/assembly boundaries.

## Modeling conventions and limits

- Coordinates are zero-based and half-open. A `Span` can be empty; a `Region`
  cannot. Base positions exclude the endpoint after the last base. All stored
  genomic coordinates use the forward assembly orientation. See
  [the coordinate contract](docs/coordinates.md) for the exact GIA conventions.
- A `Space` is identified structurally by its name and length. Callers must use
  distinct names for distinct assemblies/contigs that have the same length.
- Transcripts contain exons in transcription order, on one strand. Their genomic
  regions are disjoint and their cDNA regions tile the full mature transcript.
  Genomic point projection is partial; valid cDNA points have genomic sources.
- DNA contains only A, C, G, and T. The full standard nuclear genetic code is
  checked against [NCBI table 1](https://www.ncbi.nlm.nih.gov/Taxonomy/Utils/wprintgc.cgi?chapter=tgencodes#SG1).
  Translation processes every codon and retains stop positions as `none`.
  It does not model initiation rules or halt at the first stop.
- A CDS is nonempty and phase zero, with length divisible by three. The model
  does not require an initiating methionine or terminal stop. Codons can span
  exon junctions after splicing.
- Abstract edit application returns a base list because insertions/deletions
  change its length. Application requires an exact reference match. Effect
  classification additionally checks the spliced reference and accepts only
  SNVs, pure insertions, and pure deletions wholly within one exon and the CDS.
  Insertions must be strictly inside an exon and strictly inside the CDS;
  boundary membership, noncoding effects, and splice effects are unclassified.
- Effects are synonymous, amino-acid change (including stop gain/loss), frameshift,
  or in-frame indel. The classifier proves synonymy against the computed CDS
  before/after sequences. A general theorem commuting arbitrary genomic edits
  with splicing is not included; the SNV acceptance examples check concrete cases.
- Assembly mappings accept only spans contained in one block with no competing
  source overlaps, including partial overlaps with other blocks. A crossing span
  returns `none`, even across adjacent blocks. Duplicate matches return `none`
  even when their destinations coincide. Empty block endpoint spans are allowed
  as geometric boundaries, but reject if more than one block contains that boundary.
- SO interpretation is a hand-written subset, not a full import or validation
  of SO axioms. The gene predicate covers only a single transcript's exact
  genomic envelope; it does not distinguish broader biological gene semantics.
- Circular/graph genomes, ambiguity codes, trans-splicing, programmed frameshifts,
  complete annotation edge cases, VCF/HGVS adapters, normalization, alternative
  loci, and multimapping policies are deferred as specified in the plan.
