# GenomeLean

A Lean 4 library of checked biological models, organized into independent
`Genome`, `Biochemistry`, and `Kinship` domains. Genomics covers finite
coordinates, interval relations, splicing, coding sequences, reference-checked
edits, and partial assembly mappings. Biochemistry starts with exact reaction
stoichiometry and conservation of atoms and charge. Kinship models pedigrees as
acyclic genetic parentage graphs with derived family relations.

The genomic implementation follows [the implementation plan](docs/genomelean_implementation_plan.docx).
All eleven genomic phases have compiling modules and checked examples. These
are small formal models, not an annotation pipeline or a complete model of
molecular biology.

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
2. Discovers first-party Lean modules across all domains and requires their
   inclusion in `Tests.All`, so new directories cannot silently escape the audit.
3. Builds all modules, proofs, and checked examples; compiler warnings are errors.
4. Audits the transitive axioms of project declarations, including private ones.
   Only Lean's standard `propext`, `Classical.choice`, and `Quot.sound` are allowed.

GitHub Actions runs `just test` on pushes and pull requests. Use `just build` for
a build without the additional audit, or `just` to list commands. The recipes
also find tools in elan's installation directory. The script remains directly
usable as `bash scripts/check.sh` when `lake` is on `PATH`.

A separate [Claude Code Review workflow](.github/workflows/claude-code-review.yml)
reviews pull requests using Claude Fable 5.1. It requires the Claude GitHub App
and `CLAUDE_CODE_OAUTH_TOKEN` repository secret; see [review setup](docs/code-review.md).

These checks establish that the stated theorems follow from the definitions and
allowed axioms. They do not establish that every definition captures the intended
biology, that the specification covers every case, or that changing both a
definition and its tests preserves the intended behavior. Review the definitions
and theorem statements against sources, keep independently specified expected
results in examples, and add a regression example for each discovered defect.
For example, an incorrect identity function is involutive too; involution alone
would not establish the intended DNA complement mapping.

Import the public domain libraries with `import Genome`, `import Biochemistry`, or `import Kinship`,
or import individual modules. `import GenomeLean` remains a compatibility import
for the genomic library. These public imports exclude examples; `Tests.All`
collects every library module and checked example for CI.

## Organization

`Genome/`, `Biochemistry/`, and `Kinship/` are sibling domain roots in one Lake package.
Examples live with their domain or subsystem, such as `Genome/Examples/` and
`Biochemistry/Examples/`. The global `Tests.All` entry point gathers them for
verification. Format adapters and applications can be added without making the
biological core depend on file formats. See [repository organization](docs/organization.md)
for dependency rules and how to add a module.

## Biochemistry MVP

The initial model separates species identity from elemental composition and
signed integer charge. Reactions specify nonnegative integer coefficients on
each side over a finite species type. A balance checker decides whether every
element and total charge are conserved, with a proof connecting its Boolean
result to the declarative balance predicate.

The library also provides signed net coefficients, reaction reversal, and
scaling. Local checked examples cover [water formation and charge balance](Biochemistry/Examples/Reactions.lean)
and [ATP hydrolysis](Biochemistry/Examples/ATPHydrolysis.lean), together with
malformed reactions. Conservation describes the
declared equation; it does not establish kinetics or thermodynamic feasibility.
See [the biochemistry model](docs/biochemistry.md) for assumptions, examples,
and the path toward metabolic networks.

## Kinship

A `Kinship.Pedigree` records an optional egg parent and sperm parent per
individual and a generation witness that makes the parent graph acyclic by
construction. Ancestor, sibling, half and full sibling, grandparent, parental
sibling, cousin, consanguinity, and multiple-birth relations are derived from it
with proofs and decided by a fuel-bounded search. The
[KIN ontology](Kinship/KIN/Realizes.lean) biological subset is interpreted over
those relations, and the axioms KIN states are checked as theorems. Checked
examples cover [three generations](Kinship/Examples/ThreeGenerations.lean),
[half siblings](Kinship/Examples/HalfSiblings.lean),
[selfing and reciprocal crosses](Kinship/Examples/Selfing.lean), and
[multiple births](Kinship/Examples/Triplets.lean), including counterexamples to
three axioms in the KIN v1 draft. See [the kinship model](docs/kinship.md).

## Genomic acceptance example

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

## Genomic modules and checked properties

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
