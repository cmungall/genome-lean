# Lean Formalization of Genomic Features and Variants

Implementation plan for a small proof checked Genome Interval Algebra core

This is the original genomic implementation plan, exported from the [planning document](genomelean_implementation_plan.docx). The DOCX is retained as a historical source. The sketches below describe intended APIs and are not compiled examples; see the README and checked tutorials for the current implementation.

This plan defines a staged Lean 4 project for formalizing genomic coordinates, interval relations, strands, transcript projection, coding sequence, abstract variants, assembly mappings, and a minimal Sequence Ontology interpretation layer. The first release should stay deliberately small: prove the coordinate algebra, then build enough biological structure to classify a single nucleotide variant through a two exon transcript.

The project should treat ontology terms as names for checked predicates rather than as primitives. A CDS, an exon, or a synonymous variant becomes evidence over spans, maps, and sequences. That choice keeps off by one errors, strand inversions, partial liftover, and transcript projection failures visible in the types instead of hiding them in informal comments.

## Architecture

| Layer | Purpose | First proof obligations |
| --- | --- | --- |
| Coordinate kernel | Finite coordinate spaces, half open spans, nonempty regions, length, containment, abutment, overlap, and disjointness. | Overlap is symmetric; containment is transitive; abutment implies no overlap. |
| Allen and GIA relations | The 13 Allen base relations plus bioinformatics friendly Genome Interval Algebra predicates. | Every pair of nonempty intervals has exactly one Allen relation; GIA predicates agree with endpoint formulas. |
| Strand and sequences | Orientation aware span projection, bases, complements, reverse complement, codons, and genetic code lookup. | Reverse projection preserves length and is involutive; reverse complement is involutive; every codon has length 3. |
| Transcripts and CDS | Piecewise maps from genomic exons to cDNA, CDS subspans, codon indexing, and translation. | Genomic introns disappear in cDNA; projected exons tile; a CDS of length 3n partitions into codons. |
| Variants and assembly maps | Reference checked edits, transcript projection, effect predicates, and strand aware block maps for liftover. | An edit applies only when the reference allele matches; single block liftover preserves span length. |
| SO interpretation | A small hand written Sequence Ontology term layer over formal predicates. | Selected subclass relationships follow from Lean predicates instead of duplicated axioms. |

## Dependency Order

The package should compile after each phase. Later phases may import earlier phases, but the coordinate kernel must remain independent of biology names, file formats, and ontology identifiers.

| Phase | Build target | Depends on | Done when |
| --- | --- | --- | --- |
| 0 | Lean package and CI | none | Mathlib is pinned and CI rejects both build failures and committed sorry. |
| 1 | Coordinate primitives | 0 | Spans, regions, length, overlap, abutment, and containment are defined with elementary theorems. |
| 2 | Allen interval algebra | 1 | The 13 exact relations classify any two nonempty regions on the same coordinate space. |
| 3 | Genome Interval Algebra | 2 | GIA relations such as upstream, adjacent, overlapping, starts, and finishes are endpoint equivalent. |
| 4 | Strand and reverse maps | 1, 3 | Reverse coordinate projection is total on spans, length preserving, and involutive. |
| 5 | DNA sequences | 1, 4 | Complement, reverse complement, slicing, and codons compile with length proofs. |
| 6 | Transcript projection | 4, 5 | An exon chain projects to abutting cDNA spans that cover the mature transcript. |
| 7 | CDS and translation | 5, 6 | CDS spans have length divisible by 3 and partition into total codons. |
| 8 | Variant effects | 6, 7 | Abstract edits can be reference checked and projected through a transcript when fully exonic. |
| 9 | Assembly block maps | 4 | Single block and chain projections are partial, strand aware, and length preserving inside a block. |
| 10 | Sequence Ontology layer | 3, 6, 8 | A minimal term enum is interpreted by predicates with checked classification theorems. |

## Module Layout

| Area | Files |
| --- | --- |
| Entry point | GenomeLean.lean |
| Coordinates | Genome/Coord/Space.lean<br>Genome/Coord/Span.lean<br>Genome/Coord/Allen.lean<br>Genome/Coord/GIA.lean |
| Strands and sequences | Genome/Strand.lean<br>Genome/Seq/Base.lean<br>Genome/Seq/ReverseComplement.lean<br>Genome/Seq/Codon.lean<br>Genome/Seq/GeneticCode.lean |
| Features and transcripts | Genome/Feature/Basic.lean<br>Genome/Transcript/Splice.lean<br>Genome/Transcript/CDS.lean |
| Variants | Genome/Variant/Edit.lean<br>Genome/Variant/Effect.lean |
| Assembly maps | Genome/Assembly/Block.lean<br>Genome/Assembly/Chain.lean |
| Sequence Ontology | Genome/SO/Terms.lean<br>Genome/SO/Realizes.lean |
| Checked examples | Genome/Examples/ToyTranscript.lean |

## Foundational Types

Coordinates should be endpoint based. A span may be empty, which allows insertions and positions between bases. A region is a nonempty span, which is the right input for Allen and GIA interval relations.

```text
structure Space where
  name : String
  length : Nat

structure Span (S : Space) where
  lo : Nat
  hi : Nat
  ordered : lo <= hi
  bounded : hi <= S.length

structure Region (S : Space) where
  span : Span S
  nonempty : span.lo < span.hi
```

This split avoids a common genomic modeling error: using one location datatype both for an actual base interval and for a zero width edit point. Half open spans keep length arithmetic simple because the length of [lo, hi) is hi - lo.

## Phase Details

### Coordinate and interval relations

- Define `Span.len`, `Span.contains`, `Span.disjoint`, `Span.abuts`, and `Span.overlaps` over one `Space` parameter.

- Represent exact Allen relations with an `AllenRel` enum and a predicate `AllenRel.Holds`.

- Prove `classifyAllen_sound` and `allen_exactly_one` for any two `Region S` values.

- Define GIA relations as unions of Allen primitives, then prove `adjacent_comm`, `overlaps_comm`, `contains_trans`, `coextensive_iff_same_endpoints`, and upstream/downstream inverse laws.

### Strand and molecular sequence

Store every assembly interval in forward assembly coordinates and make orientation a property of a projection. The minus strand should reverse the endpoints of a half open interval using the ambient coordinate space length.

```text
-- [lo, hi) maps to [S.length - hi, S.length - lo)
def revSpan (x : Span S) : Span S := ...

theorem rev_len : (revSpan x).len = x.len := by ...
theorem rev_involutive : revSpan (revSpan x) = x := by ...
```

- Define `Base` as A, C, G, and T only in version 0.1.

- Make `Codon` a wrapper over `Vector Base 3`.

- Prove `complement_involutive`, `revcomp_involutive`, `revcomp_len`, `slice_len`, and concatenation over abutting slices.

### Transcript projection and CDS

A transcript should be a chain of exon projections rather than a tree of features. Each exon has a genomic region, a cDNA region, a strand, and a same length proof. The transcript itself carries the evidence that genomic spans are disjoint while cDNA spans abut and cover the mature transcript.

```text
structure ExonProjection (G Tx : Space) where
  genomic : Region G
  cdna : Region Tx
  strand : Strand
  same_len : genomic.span.len = cdna.span.len

structure CDS (Tx : Space) where
  span : Region Tx
  phase0 : span.span.len % 3 = 0
```

- Start with a conservative two way map between genomic points inside exons and cDNA points.

- Return `Option` from projection functions when an input falls in an intron, gap, or unsupported multi block edit.

- Prove that every cDNA coordinate inside a projected exon round trips back to its genomic source.

- Partition a valid CDS into codons and keep translation total by construction.

### Variants and assembly maps

The first variant layer should ignore VCF syntax and model reference checked edits directly. VCF, HGVS, and normalization can be adapters once the abstract edit semantics are stable.

```text
structure Edit (S : Space) where
  span : Span S
  ref : List Base
  alt : List Base
  ref_len : ref.length = span.len

structure BlockMap (A B : Space) where
  src : Region A
  dst : Region B
  strand : Strand
  same_len : src.span.len = dst.span.len
```

- Keep edit application partial until the reference allele is proven to match the reference slice.

- Classify only SNVs and simple indels in version 0.1.

- Project edits through transcripts only when the edited span is wholly inside one exon.

- Make contig to assembly liftover partial and chain based; a span crossing a gap or duplicated region should not pretend to have one total answer.

## Sequence Ontology Layer

The SO integration should begin as a small hand curated enum. The project can import OBO later, but importing every term before the core semantics exist would mostly create names without checked meaning.

```text
inductive SOTerm
| region
| gene
| transcript
| exon
| intron
| CDS
| synonymousVariant

def Realizes : FeatureModel -> SOTerm -> Prop := ...
```

- Use Lean predicates to prove selected subclass and relationship claims.

- Derive implicit introns between consecutive exons instead of requiring introns as asserted database rows.

- Define `synonymousVariant` as preservation of translated amino acid sequence after transcript projection.

## Version 0.1 Boundary

| Include | Defer |
| --- | --- |
| Linear finite contigs | Circular chromosomes and graph genomes |
| A, C, G, and T bases | IUPAC ambiguity, quality scores, and FASTQ details |
| Half open endpoint coordinates | Adapters for 1 based closed formats |
| Allen and GIA interval relations | Complete automated SO import |
| Plus and minus strand reverse maps | Trans splicing and programmed frameshifts |
| Two exon transcript examples | Full eukaryotic annotation edge cases |
| SNVs and simple indels | Full VCF normalization and HGVS rendering |
| Partial block based liftover | Alt loci, pangenome paths, and multi mapping policy |

## First Acceptance Demo

The first end to end example should be a tiny artificial gene with two exons separated by one intron. The cDNA projection should prove that the two exon projections abut in the processed molecule even though their genomic regions do not abut.

```text
example : Abuts exon1.cdna.span exon2.cdna.span := by ...

example :
    projectGenomeToCdna tx genomicLocus = some cdnaLocus := by ...

example :
    classifyCodingEffect tx variant = CodingEffect.synonymous := by ...

example :
    translate code before = translate code after := by ...
```

Once those examples compile without `sorry`, the library has crossed the important threshold: coordinate arithmetic, splicing, codons, edit projection, and a biological consequence all agree inside one machine checked model.
