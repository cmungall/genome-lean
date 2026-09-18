import VersoManual
import Genome.Examples.ToyTranscript
import Genome.Coord.Stranded

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Genome: from coordinates to a synonymous variant" =>
%%%
tag := "genome"
htmlSplit := .never
%%%

We will follow one small genomic example all the way from a DNA sequence to a
variant classification. The reference has two exons, a four-base intron, and a
two-base flank. A substitution in the second exon changes the mature coding
sequence while preserving its translation.

The examples use the definitions already maintained in
`Genome/Examples/ToyTranscript.lean`. This chapter imports that module; in a new
Lean file, start with `import Genome.Examples.ToyTranscript`. Opening a namespace
lets us use its shorter names without copying its definitions. The tutorial's
own small definitions live in a separate namespace.

```lean
open Genome Genome.Base Genome.Examples.ToyTranscript
namespace GenomeTutorial
```

# Start with a base, a value, and a proof

{docstring Genome.Base}

`Base` has exactly four constructors. Here, `A` is a value of type `Base`, rather
than a character in a string. In the source, `deriving DecidableEq, Repr,
Inhabited` asks Lean to supply an equality decision procedure, a printable
representation, and a default value. Those conveniences do not add more bases
to the alphabet.

The complement operation pairs `A` with `T` and `C` with `G`. A colon introduces
a type or a proposition; `:=` supplies its value or proof. A `theorem` gives a
proved statement a name that can be reused later.

```lean
theorem complement_a : A.complement = T := rfl

theorem complement_twice (b : Base) :
    b.complement.complement = b := by
  cases b <;> rfl
```

`b.complement` is function-call notation for `Base.complement b`. The second
example quantifies over any base `b`. `cases b` creates the four possible cases;
`<;>` applies `rfl` to each. In each case both sides compute to the same value,
which is exactly what `rfl` proves. The library already names this result
`Base.complement_involutive` and marks it with `@[simp]`, so simplification can
cancel a double complement in later proofs.

# A sequence carries its length requirement

{docstring Genome.Space}

The existing `genome` space is named `"toy-chromosome"` and has length 12;
`cdna` is named `"toy-transcript"` and has length 6. These are values of the
structure `Space`, not variables waiting to be filled in.

```lean (name := genomeSpaceLengths)
#eval (genome.length, cdna.length)
```

```leanOutput genomeSpaceLengths
(12, 6)
```

{docstring Genome.Sequence}

Read `Sequence (S : Space)` as a family of sequence types, indexed by a space
`S`. Its `bases` field is a list of DNA bases. Its `length_eq` field is evidence
that the list's length equals `S.length`. This is a small dependent type: the
required proof mentions both the chosen space and another field of the value.

The existing reference has the following bases and a length proof:

```lean
theorem reference_bases :
    reference.bases =
      [A, T, G, A, A, A, A, G, C, T, T, T] := rfl
theorem reference_length :
    reference.bases.length = genome.length :=
  reference.length_eq
```

In the source, it is constructed with `⟨[A, T, G, ...], by decide⟩`. Angle
brackets supply the structure's fields in order: first the list, then the
proof. `by decide` computes a decision procedure and produces checked evidence
for this concrete equality. It does not ask Lean to accept an unchecked claim.

We can spell out the same construction with field names. This repackages the
existing list; it does not introduce another biological fixture.

```lean
def repackagedReference : Sequence genome where
  bases := reference.bases
  length_eq := reference.length_eq

theorem any_sequence_length
    (S : Space) (seq : Sequence S) :
    seq.bases.length = S.length :=
  seq.length_eq
```

The last example works for every `S` and every `seq : Sequence S`. It simply
extracts the evidence stored in the sequence. A list of the wrong length cannot
be packaged as a `Sequence S` with these fields, because the required equality
would be false.

The `@[ext]` annotation on `structure Sequence` generates an extensionality
theorem, `Sequence.ext`. It lets us prove that two sequences in the same space
are equal by proving that their base lists are equal:

```lean
theorem sequences_equal_of_bases_equal
    (S : Space) (x y : Sequence S)
    (h : x.bases = y.bases) : x = y := by
  exact Sequence.ext h
```

Here `h` is the assumed equality of the lists. The length-proof fields add no
separate sequence identity: Lean treats proofs of the same proposition as
equal. We do not need to compare how those proofs were constructed. The
`deriving DecidableEq, Repr` clause also provides equality checking and a
printable representation for `Sequence S`.

# Endpoints are boundaries; regions contain bases

{docstring Genome.Span}

A `Span genome` has endpoints `lo` and `hi`, plus proofs of `lo ≤ hi` and
`hi ≤ genome.length`. Coordinates are zero based and intervals are half open:
`[0, 3)` contains positions 0, 1, and 2. Its endpoint 3 is excluded. For a
length-12 reference, the last base is at position 11, while 12 is a valid ending
boundary.

An empty span records a boundary without claiming that any base occupies it.

```lean
def emptySpan : Span genome where
  lo := 3
  hi := 3
  ordered := by decide
  bounded := by decide

theorem empty_span_length : emptySpan.len = 0 := rfl
theorem empty_span_slice :
    reference.slice emptySpan = [] := by decide
```

This is useful for insertions, whose reference allele has length zero. A
`Region`, in contrast, requires at least one base:

{docstring Genome.Region}

```lean
def nonemptyRegion : Region genome where
  span := ⟨0, 3, by decide, by decide⟩
  nonempty := by decide

theorem region_contains_two :
    nonemptyRegion.span.Mem 2 := by decide
theorem region_excludes_three :
    ¬ nonemptyRegion.span.Mem 3 := by decide
theorem region_slice :
    reference.slice nonemptyRegion.span = [A, T, G] :=
  by decide
theorem empty_span_not_nonempty :
    ¬ (emptySpan.lo < emptySpan.hi) := by decide
```

`¬` means “not.” The final example explains why `emptySpan` cannot serve as the
span of a `Region`: the extra field would require a proof of `3 < 3`. The
library uses nonempty regions for exons and coding regions, while general spans
also support edit boundaries.

Slicing is tied to the same coordinate space on both arguments. Its result is
a base list, with a theorem giving its length:

```lean
theorem slice_has_span_length
    (S : Space) (seq : Sequence S) (span : Span S) :
    (seq.slice span).length = span.len :=
  seq.slice_len span
```

# Two exons connect genomic and cDNA coordinates

The fixture lays out the reference as follows. The numeric ranges are half open.

```
genomic: [0,3) ATG | [3,7) AAAA | [7,10) GCT | [10,12) TT
                 exon 1   intron       exon 2       flank
cDNA:    [0,3) ATG | [3,6) GCT
```

Each `ExonProjection genome cdna` connects a genomic `Region genome` with a
`Region cdna`, records a strand, and supplies a proof that their lengths agree.
The fixture's two exons are on the plus strand. We can inspect the already
defined coordinates without rebuilding those records:

```lean (name := genomeExonCoordinates)
#eval [(exon1.genomic.span.lo, exon1.genomic.span.hi,
        exon1.cdna.span.lo, exon1.cdna.span.hi),
       (exon2.genomic.span.lo, exon2.genomic.span.hi,
        exon2.cdna.span.lo, exon2.cdna.span.hi)]
```

```leanOutput genomeExonCoordinates
[(0, 3, 0, 3), (7, 10, 3, 6)]
```

`Span genome` and `Span cdna` carry different space parameters. You cannot use
a cDNA span to slice the genomic reference directly. Likewise, splicing changes
the indexed result type:

```lean
def mature : Sequence cdna := transcript.splice reference

theorem mature_bases :
    mature.bases = [A, T, G, G, C, T] := removes_intron
theorem mature_length :
    mature.bases.length = cdna.length := mature.length_eq
```

`Transcript genome cdna` holds more than a list of exons: its evidence fields
require at least one exon, a consistent strand and ordering, and an exact
tiling of cDNA. Genomic disjointness follows from that ordering, and the
nonempty exon list forces a positive cDNA length. The exons have a gap in genomic
coordinates but touch in
cDNA coordinates. Splicing removes the intron and excludes the trailing flank.

```lean
theorem exons_have_genomic_gap :
    ¬ exon1.genomic.span.abuts exon2.genomic.span :=
  genomic_exons_do_not_abut
theorem exons_touch_in_cdna :
    exon1.cdna.span.abuts exon2.cdna.span := cdna_exons_abut
```

`:= removes_intron` and the other names above reuse existing proofs. In a tactic
block, `by exact removes_intron` would supply the same evidence. Reusing a
theorem makes the dependency on an existing result explicit.

Biological upstream also depends on strand. `GIA.upstreamOf` accepts that strand
explicitly; `GIA.downstreamOf` gives the opposite order. Looking at the same two
genomic regions from opposite strands reverses their relationship:

```lean (name := strandOrder)
#eval
  (decide (GIA.upstreamOf .plus
    exon1.genomic exon2.genomic),
   decide (GIA.upstreamOf .minus
    exon1.genomic exon2.genomic))
```

```leanOutput strandOrder
(true, false)
```

The stored coordinates remain forward coordinates. The shorter `GIA.upstream`
and `GIA.downstream` names describe forward-coordinate geometry without a
strand argument. Use the `Of` versions when interpreting a transcript's strand.

# Follow genomic position 9 into the transcript

On the second exon, the offset of genomic position 9 is `9 - 7 = 2`. Its cDNA
start is 3, so the corresponding cDNA position is `3 + 2 = 5`.

```lean (name := genomeProjectedPositions)
#eval (transcript.toCDNA 9, transcript.toGenomic 5,
       transcript.toCDNA 4)
```

```leanOutput genomeProjectedPositions
(some 5, some 9, none)
```

`Option Nat` has two forms: `some n` supplies a coordinate, and `none` means that
this query has no projection. Position 4 lies inside the intron, so it has no
cDNA coordinate. These query functions currently accept and return ordinary
natural numbers; those individual numbers do not carry a genomic or cDNA type
label. The transcript and the choice of conversion function give them meaning.

The fixture also records the successful conversion and its inverse as checked
equalities:

```lean
theorem projects_nine :
    transcript.toCDNA 9 = some 5 := projected_locus
theorem inverse_five :
    transcript.toGenomic 5 = some 9 := locus_roundtrip
theorem no_projection_for_four :
    transcript.toCDNA 4 = none := intron_does_not_project
```

# A substitution changes DNA while preserving translation

The existing `synonymousSNV : Edit genome` replaces the `T` in genomic span
`[9, 10)` with `C`. An edit stores its span, reference allele, alternative
allele, and a proof that the reference allele length matches the span length.
That last proof does not establish a match against an actual reference
sequence; applying the edit performs that additional check.

```lean
theorem edit_reference_allele :
    synonymousSNV.ref = [T] := rfl
theorem edit_alternative_allele :
    synonymousSNV.alt = [C] := rfl
theorem applies_substitution :
    synonymousSNV.apply reference =
      some editedReference.bases :=
  applies_genomic_snv
```

Projection produces an edit in cDNA span `[5, 6)` with the same alleles on this
plus-strand transcript. The nested angle brackets below construct the expected
`Edit cdna`: a span with its bounds evidence, two allele lists, and their
length evidence. The equality itself is the existing `projected_edit` theorem.

```lean
theorem projected_substitution :
    synonymousSNV.projectTranscript transcript =
      some ⟨⟨5, 6, by decide, by decide⟩,
        [T], [C], by decide⟩ := projected_edit

theorem coding_before_and_after :
    codingChange transcript coding reference synonymousSNV =
      some ([A, T, G, G, C, T], [A, T, G, G, C, C]) :=
  edits_coding_sequence
```

Here the coding region covers the entire six-base cDNA. Its type requires a
nonempty region whose length is divisible by three. The before and after
sequences are `ATG GCT` and `ATG GCC`. With the implemented standard nuclear
genetic code, both translate to methionine followed by alanine:

```lean
theorem original_translation :
    translateDNA GeneticCode.standard matureBefore =
    some [some .Met, some .Ala] := translation_before

theorem same_translation :
    translateDNA GeneticCode.standard matureBefore =
      translateDNA GeneticCode.standard matureAfter :=
  translation_preserved

theorem synonymous_classification :
    classifyCodingEffect
      transcript coding reference synonymousSNV =
        some .synonymous := classifies_synonymous
```

There are two uses of `Option` in a translation result. The outer `none` means
that a sequence does not divide into complete codons. An inner `none` represents
a stop codon at that position; this translator does not silently discard the
remaining codons. This example has complete codons and no stop codon.

The classification also has a semantic statement. `SynonymousVariant` requires
a successful coding-sequence change and a common translation for its before
and after sequences. We can obtain that evidence from the classifier's
equivalence theorem:

```lean
theorem synonymous_meaning :
    SynonymousVariant
      transcript coding reference synonymousSNV := by
  exact (classifyCodingEffect_synonymous_iff
    transcript coding reference synonymousSNV
    GeneticCode.standard).mp classifies_synonymous
```

An equivalence `P ↔ Q` has a forward direction `.mp`, which turns evidence of
`P` into evidence of `Q`. Here the input is the proved classification result;
the output is the translation-preservation claim expressed by the model. This
meaning of “synonymous” makes no claim about other possible biological effects.

# Why a projected reference allele still matches

The genomic reference check compares an edit's claimed allele with the bases at
its genomic span. After projection, the coordinates refer to cDNA, and a minus
strand also reverses and complements that allele. We need a general connection
between this projected edit and the sequence produced by splicing.

`Edit.projectTranscript_referenceMatches` supplies that connection. The next
checked theorem takes an arbitrary edit, transcript, reference sequence, and
projected edit. `hr` supplies a genomic reference match, while `hp` supplies the
successful projection. Applying the library theorem turns these two facts into
the reference match in the spliced transcript:

```lean
theorem projected_reference_is_coherent
    {G Tx : Space}
    (e : Edit G) (tx : Transcript G Tx)
    (ref : Sequence G) (p : Edit Tx)
    (hr : e.ReferenceMatches ref)
    (hp : e.projectTranscript tx = some p) :
    p.ReferenceMatches (tx.splice ref) :=
  e.projectTranscript_referenceMatches tx ref p hr hp
```

The binders `{G Tx : Space}` let Lean infer the genomic and cDNA coordinate
spaces from the edit and transcript. This theorem does not enumerate a few
selected variants. Its variables make the
claim apply to every successful projection in the model, on either strand. The
proof uses the transcript's exact cDNA tiling to recover each exon's bases, then
shows that contained slicing agrees with coordinate projection. On the minus
strand, reversing a slice also reverses its offset within the exon.

The named `projected_snv_reference_matches` theorem in
`Genome/Examples/MinusTranscript.lean` uses the exon-level version of this result:
a genomic `A` at `[8, 9)` becomes a cDNA `T` at `[2, 3)`. The fixture checks the
input reference and the independently specified projected edit, then obtains
the output reference match by applying the general theorem. This separates the
concrete input checks from the proof connecting them.

`codingChange` keeps its second runtime reference check. The theorem proves that
this check must pass once the first genomic reference check and projection have
succeeded on the same inputs. Proving that applying arbitrary edits commutes
with splicing would be a stronger statement and is not established here.

# Multi-base changes and stop-aware effects

An equal-length replacement can change several bases at once. The fixture's
`complexReplacement` replaces `GC` with `AA` inside the second exon. It now
has kind `mnv` and a checked coding effect:

```lean
theorem multibase_kind :
    complexReplacement.kind = .mnv :=
  complex_replacement_is_mnv

theorem multibase_effect :
    classifyCodingEffect
      transcript coding reference complexReplacement =
        some .aminoAcidChange :=
  classifies_multibase_replacement
```

An inversion is a more specific multi-base replacement: its alternative allele
is the reverse complement of its reference allele. The kind classifier gives
inversion precedence over MNV. Both use the same reference and containment
checks as the substitution above.

The coarse `aminoAcidChange` label includes stop gain and stop loss. A finer
classifier makes those consequences explicit while preserving the old result:

```lean
theorem nonsense_refinement :
    classifySequencesFine GeneticCode.standard
      [T, G, G] [T, G, A] = some .stopGained := by decide

theorem retained_stop_refinement :
    classifySequencesFine GeneticCode.standard
      [T, A, A] [T, A, G] = some .stopRetained := by decide

theorem fine_recovers_coarse
    (code : GeneticCode) (before after : List Base) :
    (classifySequencesFine code before after).map
      FineCodingEffect.coarse =
        classifySequences code before after :=
  classifySequencesFine_coarse _ _ _
```

`TGG` encodes tryptophan and `TGA` is a stop; this is not a missense change.
`TAA` and `TAG` are both stops, so the second substitution retains translation.
Stop-retained additionally requires the stop codon's DNA to change; an unchanged
stop elsewhere does not confer this label. Mixed events can gain a stop at one
position and lose another, and receive the explicit `stopChanged` label.

# Rejections are part of the model

The fixture's `wrongReference` is made from the same substitution with its
claimed reference allele changed to `[A]`. Position 9 actually contains `T`.
Its length still fits the span, but application and coding classification fail
the reference check:

```lean
theorem wrong_claimed_allele :
    wrongReference.ref = [A] := rfl
theorem wrong_reference_rejected :
    wrongReference.apply reference = none :=
  rejects_wrong_reference
theorem wrong_reference_unclassified :
    classifyCodingEffect
      transcript coding reference wrongReference = none :=
  rejects_wrong_reference_effect
```

The fixture's `intronicSNV` changes genomic position 4, in the intron. Its
projection is rejected because it is not wholly contained in an exon:

```lean
theorem intronic_edit_rejected :
    intronicSNV.projectTranscript transcript = none :=
  rejects_intronic_edit
```

In these APIs, `none` records an unavailable result. It is not a claim that the
variant is biologically harmless. The current coding-effect pipeline also
leaves certain boundary and mixed-length replacements unclassified; interpreting intronic
effects or splice-site disruption requires additional models.

To continue exploring, inspect `Genome/Examples/MinusTranscript.lean` for reverse
strand orientation, then compare the insertion and deletion cases later in
`Genome/Examples/ToyTranscript.lean`. Predict the coordinate or coding-effect
result first, then state it as a named `theorem`. For a finite concrete check,
`by decide` often suffices; for a general guarantee, reuse or prove a theorem
that states the relevant assumptions.

`Genome/Examples/Inversions.lean`, `Substitutions.lean`, and `StopEffects.lean`
continue this route with both-strand examples and explicit translated outcomes.

```lean
end GenomeTutorial
```
