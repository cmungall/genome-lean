import Genome.Variant.Projection
import Genome.Transcript.CDS

namespace Genome

/-- The coarse vocabulary, preserved for compatibility. Stop gains/losses are
amino-acid changes here; `FineCodingEffect` distinguishes them from missense. -/
inductive CodingEffect where
  | synonymous | aminoAcidChange | frameshift | inframeIndel
  deriving DecidableEq, Repr

/-- Complete translation only: no trailing one- or two-base fragment is discarded.
Stop codons remain `none` entries rather than terminating traversal. -/
def translateDNA (code : GeneticCode) (bases : List Base) : Option (List (Option AminoAcid)) :=
  if h : bases.length % 3 = 0 then some ((Codon.partition bases h).map code) else none

/-- Both inputs have complete codons and exactly the same translated sequence. -/
def Synonymous (code : GeneticCode) (before after : List Base) : Prop :=
  ∃ peptide, translateDNA code before = some peptide ∧ translateDNA code after = some peptide

def classifySequences (code : GeneticCode) (before after : List Base) : Option CodingEffect :=
  match translateDNA code before with
  | none => none
  | some beforeProtein =>
    match translateDNA code after with
    | none => some .frameshift
    | some afterProtein =>
      if beforeProtein = afterProtein then some .synonymous
      else if before.length = after.length then some .aminoAcidChange
      else some .inframeIndel

theorem classifySequences_synonymous_iff (code : GeneticCode) (before after : List Base) :
    classifySequences code before after = some .synonymous ↔ Synonymous code before after := by
  unfold classifySequences Synonymous
  cases hb : translateDNA code before with
  | none => simp
  | some bp =>
    cases ha : translateDNA code after with
    | none => simp
    | some ap =>
      by_cases hp : bp = ap
      · simp [hp]
      · by_cases hl : before.length = after.length <;> simp [hp, hl, eq_comm]

/-- Reference-check in genomic and transcript coordinates, then edit only the CDS slice.
The second reference check is retained at runtime; `Edit.projectTranscript_referenceMatches`
proves it redundant after a genomic reference match and successful projection with these inputs.
An insertion exactly at a CDS boundary is left unclassified because its coding membership
requires a boundary convention. SNVs, inversions, MNVs, and pure indels are
supported. Noncoding, splice-crossing, and mixed-length replacements return `none`. -/
def codingChange (tx : Transcript G Tx) (cds : CDS Tx) (reference : Sequence G)
    (edit : Edit G) : Option (List Base × List Base) := do
  if ¬ edit.ReferenceMatches reference then none else do
  if edit.kind = .unsupported then none else do
  let projected ← edit.projectTranscript tx
  let mature := tx.splice reference
  if ¬ projected.ReferenceMatches mature then none else do
  if ¬ cds.span.span.contains projected.span then none else do
  if projected.span.len = 0 ∧
      (projected.span.lo = cds.span.span.lo ∨ projected.span.lo = cds.span.span.hi) then none else do
  let before := cds.bases mature
  let offset := projected.span.lo - cds.span.span.lo
  let after := before.take offset ++ projected.alt ++ before.drop (offset + projected.ref.length)
  some (before, after)

def classifyCodingEffect (tx : Transcript G Tx) (cds : CDS Tx) (reference : Sequence G)
    (edit : Edit G) (code : GeneticCode := GeneticCode.standard) : Option CodingEffect := do
  let (before, after) ← codingChange tx cds reference edit
  classifySequences code before after

def SynonymousVariant (tx : Transcript G Tx) (cds : CDS Tx) (reference : Sequence G)
    (edit : Edit G) (code : GeneticCode := GeneticCode.standard) : Prop :=
  ∃ before after, codingChange tx cds reference edit = some (before, after) ∧
    Synonymous code before after

/-- Classification entails preservation of translation, not just a label on an edit. -/
theorem classifyCodingEffect_synonymous_iff (tx : Transcript G Tx) (cds : CDS Tx)
    (reference : Sequence G) (edit : Edit G) (code : GeneticCode) :
    classifyCodingEffect tx cds reference edit code = some .synonymous ↔
      SynonymousVariant tx cds reference edit code := by
  unfold classifyCodingEffect SynonymousVariant
  cases h : codingChange tx cds reference edit with
  | none => simp
  | some pair =>
    obtain ⟨before, after⟩ := pair
    simp [classifySequences_synonymous_iff]

end Genome
