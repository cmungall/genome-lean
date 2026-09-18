# GenomeLean

A Lean 4 library of checked biological models, organized into independent
`Genome` and `Biochemistry` domains. Genomics covers finite coordinates,
interval relations, splicing, coding sequences, reference-checked edits, and
partial assembly mappings. Biochemistry starts with exact reaction stoichiometry
and conservation of atoms and charge.

The genomic implementation follows [the implementation plan](docs/implementation-plan.md).
All eleven genomic phases have compiling modules and checked examples. These
are small formal models, not an annotation pipeline or a complete model of
molecular biology.

## Build and verify

Install Python 3, [elan](https://github.com/leanprover/elan), and
[just](https://just.systems/man/en/packages.html), then run:

```sh
just cache  # First setup: download the compiled Mathlib dependencies.
just test   # The same verification target used by GitHub Actions.
```

`lean-toolchain` selects Lean **4.24.0**. Mathlib **v4.24.0** and all transitive
dependencies are pinned by `lake-manifest.json`. The initial Mathlib cache download
is substantial; subsequent builds reuse it.

Core modules import the specific arithmetic, list, algebra, or tactic modules they
use. Add any new tactic import at its use site instead of importing all of
`Mathlib.Tactic` through a foundational biological type.

`just test` runs `scripts/check.sh`, which:

1. Discovers first-party library modules across all domains and requires their
   inclusion in `Tests.All`, so new directories cannot silently escape the audit.
2. Scans Lean code, excluding comments,
   docstrings, string literals, and tutorial prose. It rejects unfinished proofs,
   additional `axiom` declarations, anonymous `example` proofs, both
   `native_decide` and `decide +native`, direct compiler-trust references, and
   executable implementation overrides (`implemented_by` and `extern`).
3. Runs the source-policy regression suite, then builds all library modules,
   proofs, and checked examples; compiler warnings are errors.
4. Audits the transitive axioms of retained project declarations, including
   private ones and the named theorems used for every regression example.
   Only Lean's standard `propext`, `Classical.choice`, and `Quot.sound` are allowed.

GitHub Actions runs `just test` on pushes to `main` and on pull requests, so a
PR branch push has one verification run. New pushes cancel older runs for the
same PR. CI caches the pinned toolchain, dependencies, and compiled modules.
Toolchain and lockfile hashes select compatible caches, with a separate build
snapshot for each commit. Lake still checks source changes and the proof audit
runs every time.
Use `just build` for
a build without the additional audit, or `just` to list commands. The recipes
also find tools in elan's installation directory. The script remains directly
usable as `bash scripts/check.sh` when `lake` is on `PATH`.

The source scan also covers tutorials. Their separate documentation CI job runs
`just docs`, which compiles and audits the documentation modules before generating
the site. Checked Verso blocks must retain their named declarations; `-keep` and
`+error` are rejected. `#eval` output checks are executable tests, not proofs.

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

Import the public domain libraries with `import Genome` or `import Biochemistry`,
or import individual modules. `import GenomeLean` remains a compatibility import
for the genomic library. These public imports exclude examples; `Tests.All`
collects every library module and checked example for CI.

## Tutorials and API reference

Run `just docs-serve` and open <http://localhost:8000> for the checked Verso
tutorials and generated doc-gen4 API reference. The tutorials introduce Lean,
trace a genomic variant through splicing, and work through ATP hydrolysis and
conservation failures. They reuse the library's examples, with checked code,
expected outputs, hover information, and proof states.

Use `just docs-test` while editing tutorials or `just docs` to build the site
without serving it. [Documentation instructions](docs/documentation.md) explain
the separate pinned build package, CI artifacts, and how to add a chapter.

## Organization

`Genome/` and `Biochemistry/` are sibling domain roots in one Lake package.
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

The library also provides signed net coefficients, reaction reversal, scaling,
and addition of balanced reaction steps. Partial composition metadata has an
explicit three-valued checker: a participant with unknown composition yields
`unknown`, including an intermediate that cancels in the net equation.
Local checked examples cover [water formation and charge balance](Biochemistry/Examples/Reactions.lean),
[ATP hydrolysis](Biochemistry/Examples/ATPHydrolysis.lean), and
[combined reactions with incomplete metadata](Biochemistry/Examples/Combination.lean),
together with malformed reactions. Conservation describes the
declared equation; it does not establish kinetics or thermodynamic feasibility.
See [the biochemistry model](docs/biochemistry.md) for assumptions, examples,
and the path toward metabolic networks.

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
Its projected reference match follows from the general projection-coherence
theorem, which covers both strands.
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
| 8 | `Genome/Variant/` | Reference-checked application, edit lengths, projection/reference coherence on both strands, translation-based synonymous classification |
| 9 | `Genome/Assembly/` | Strand-aware single-block mapping, inverse/length proofs, unique-hit chain mapping |
| 10 | `Genome/Feature/`, `Genome/SO/` | Predicate interpretation, checked region subclasses and exon containment, synonymous variant classification |

`Genome/Examples/AllenRelations.lean` exercises every Allen relation.
`Genome/Examples/Boundaries.lean` checks empty spans and coordinate/assembly boundaries.

## Modeling conventions and limits

- Coordinates are zero-based and half-open. A `Span` can be empty; a `Region`
  cannot. Base positions exclude the endpoint after the last base. All stored
  genomic coordinates use the forward assembly orientation. See
  [the coordinate contract](docs/coordinates.md) for the exact GIA conventions.
- Use `GIA.upstreamOf strand` and `GIA.downstreamOf strand` for biological
  upstream/downstream. The shorter `upstream` and `downstream` predicates use
  forward coordinates independently of strand; all four include adjacency.
- A `Space` is identified structurally by its name and length. Callers must use
  distinct names for distinct assemblies/contigs that have the same length.
- Transcripts contain at least one exon in transcription order, on one strand,
  and have positive cDNA length. Genomic order implies exon disjointness; their
  cDNA regions tile the full mature transcript. Genomically abutting exons are
  permitted and contribute no intron between them.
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
  classification additionally checks the spliced reference; the general projection
  theorem proves that this check passes after a genomic match and successful
  projection into the same transcript. The classifier accepts only
  SNVs, equal-length multi-nucleotide substitutions (MNVs), inversions, pure
  insertions, and pure deletions wholly within one exon and the CDS.
  Insertions must be strictly inside an exon and strictly inside the CDS;
  boundary membership, noncoding effects, and splice effects are unclassified.
- Effects are synonymous, amino-acid change (including stop gain/loss), frameshift,
  or in-frame indel. A compatible finer classifier distinguishes missense,
  stop gain, stop loss, mixed stop changes, and changed but retained stop codons.
  Stop-retained implies synonymous; the broad amino-acid-change class is never
  equated with missense. Every coarse outcome has an SO interpretation.
  The classifier proves synonymy against the computed CDS
  before/after sequences. A general theorem commuting arbitrary genomic edits
  with splicing is not included; the SNV acceptance examples check concrete cases.
  [Variant semantics](docs/variants.md) documents kind precedence, general
  inversion roundtrips, stop conventions, and the checked both-strand examples.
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
