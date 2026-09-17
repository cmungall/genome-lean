import Genome.Transcript.Splice
import Genome.Assembly.Block

namespace Genome

/-- An abstract replacement in forward coordinates; no VCF padding is implied. -/
structure Edit (S : Space) where
  span : Span S
  ref : List Base
  alt : List Base
  ref_len : ref.length = span.len
  deriving DecidableEq, Repr

inductive EditKind where
  | snv | insertion | deletion | unsupported
  deriving DecidableEq, Repr

namespace Edit

/-- No-op alleles and complex replacements are outside the first effect classifier. -/
def kind (e : Edit S) : EditKind :=
  if e.ref = e.alt then .unsupported
  else if e.ref.length = 1 ∧ e.alt.length = 1 then .snv
  else if e.ref.isEmpty then .insertion
  else if e.alt.isEmpty then .deletion
  else .unsupported

def ReferenceMatches (e : Edit S) (reference : Sequence S) : Prop :=
  e.ref = reference.slice e.span

instance (e : Edit S) (reference : Sequence S) : Decidable (e.ReferenceMatches reference) :=
  inferInstanceAs (Decidable (_ = _))

/-- Editing changes the sequence length, so the result is an unindexed base list. -/
def apply (e : Edit S) (reference : Sequence S) : Option (List Base) :=
  if e.ReferenceMatches reference then
    some (reference.bases.take e.span.lo ++ e.alt ++ reference.bases.drop e.span.hi)
  else none

theorem apply_requires_reference (e : Edit S) (reference : Sequence S) (result : List Base)
    (h : e.apply reference = some result) : e.ReferenceMatches reference := by
  unfold apply at h
  split at h
  next hr => exact hr
  next => contradiction

theorem apply_len (e : Edit S) (reference : Sequence S) (result : List Base)
    (h : e.apply reference = some result) :
    result.length = S.length - e.ref.length + e.alt.length := by
  unfold apply at h
  split at h
  next =>
    cases h
    have ho := e.span.ordered
    have hb := e.span.bounded
    have hr := e.ref_len
    simp only [List.length_append, List.length_take, List.length_drop, reference.length_eq]
    dsimp [Span.len] at hr
    omega
  next => contradiction

def orientAllele (strand : Strand) (bases : List Base) : List Base :=
  match strand with
  | .plus => bases
  | .minus => revcomp bases

@[simp] theorem orientAllele_len (strand : Strand) (bases : List Base) :
    (orientAllele strand bases).length = bases.length := by
  cases strand <;> simp [orientAllele]

/-- Project a wholly contained edit, including reverse-complementing both alleles.
Empty insertions must lie strictly inside an exon: splice-boundary membership is not inferred. -/
def projectExon (e : Edit G) (exon : ExonProjection G Tx) : Option (Edit Tx) :=
  let block : BlockMap G Tx := ⟨exon.genomic, exon.cdna, exon.strand, exon.same_len⟩
  if e.span.len = 0 ∧ ¬ (exon.genomic.span.lo < e.span.lo ∧ e.span.lo < exon.genomic.span.hi)
  then none
  else if h : block.src.span.contains e.span then
    some
      { span := block.mapContained e.span h
        ref := orientAllele exon.strand e.ref
        alt := orientAllele exon.strand e.alt
        ref_len := by rw [orientAllele_len, block.mapContained_len]; exact e.ref_len }
  else none

/-- Reject intronic, multi-exon, and ambiguous boundary edits. -/
def projectTranscript (e : Edit G) (tx : Transcript G Tx) : Option (Edit Tx) :=
  match tx.exons.filterMap e.projectExon with
  | [projected] => some projected
  | _ => none

end Edit
end Genome
