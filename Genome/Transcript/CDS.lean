import Genome.Transcript.Splice
import Genome.Seq.GeneticCode

namespace Genome

/-- A nonempty phase-zero coding region, with no incomplete terminal codon. -/
structure CDS (Tx : Space) where
  span : Region Tx
  phase0 : span.span.len % 3 = 0
  deriving DecidableEq, Repr

namespace CDS

def bases (cds : CDS Tx) (seq : Sequence Tx) : List Base := seq.slice cds.span.span

@[simp] theorem bases_length (cds : CDS Tx) (seq : Sequence Tx) :
    (cds.bases seq).length = cds.span.span.len := seq.slice_length cds.span.span

def codonCount (cds : CDS Tx) : Nat := cds.span.span.len / 3

/-- Every base in a CDS belongs to a bounded codon index. -/
def codonIndex (cds : CDS Tx) (offset : Fin cds.span.span.len) : Fin cds.codonCount :=
  ⟨offset.val / 3, by
    have hp := cds.phase0
    have ho := offset.isLt
    unfold codonCount
    omega⟩

/-- Offset zero, one, or two within the selected codon. -/
def codonOffset (offset : Nat) : Fin 3 := ⟨offset % 3, Nat.mod_lt _ (by decide)⟩

theorem codon_decomposition (cds : CDS Tx) (offset : Fin cds.span.span.len) :
    offset.val = 3 * (cds.codonIndex offset).val + (codonOffset offset.val).val := by
  simp only [codonIndex, codonOffset]
  omega

/-- The bounded three-base region for a codon in transcript coordinates. -/
def codonRegion (cds : CDS Tx) (i : Fin cds.codonCount) : Region Tx where
  span := {
    lo := cds.span.span.lo + 3 * i.val
    hi := cds.span.span.lo + 3 * i.val + 3
    ordered := by omega
    bounded := by
      have hi := i.isLt
      have hp := cds.phase0
      have hb := cds.span.span.bounded
      have ho := cds.span.span.ordered
      simp only [codonCount, Span.len] at *
      omega }
  nonempty := by dsimp; omega

@[simp] theorem codonRegion_length (cds : CDS Tx) (i : Fin cds.codonCount) :
    (cds.codonRegion i).span.len = 3 := by
  simp [codonRegion, Span.len]

theorem codonRegion_contained (cds : CDS Tx) (i : Fin cds.codonCount) :
    cds.span.span.contains (cds.codonRegion i).span := by
  have hi := i.isLt
  have hp := cds.phase0
  have ho := cds.span.span.ordered
  simp only [codonCount, Span.len] at *
  simp only [Span.contains, codonRegion]
  omega

/-- Partition the entire CDS; divisibility excludes partial trailing codons. -/
def codons (cds : CDS Tx) (seq : Sequence Tx) : List Codon :=
  Codon.partition (cds.bases seq) (by simpa using cds.phase0)

@[simp] theorem codons_length (cds : CDS Tx) (seq : Sequence Tx) :
    (cds.codons seq).length = cds.codonCount := by
  simp [codons, Codon.partition_length, codonCount]

/-- Flattening the codon partition recovers the exact CDS slice. -/
theorem codons_partition (cds : CDS Tx) (seq : Sequence Tx) :
    (cds.codons seq).flatMap Codon.toList = cds.bases seq := by
  exact Codon.partition_flatten _ _

/-- Codon lookup cannot fail: the index is bounded by the CDS codon count. -/
def codonAt (cds : CDS Tx) (seq : Sequence Tx) (i : Fin cds.codonCount) : Codon :=
  (cds.codons seq).get ⟨i.val, by simpa only [codons_length] using i.isLt⟩

/-- Translate every codon. `none` explicitly records a stop codon at its position;
    translation does not silently truncate at the first stop. -/
def translate (cds : CDS Tx) (seq : Sequence Tx)
    (code : GeneticCode := GeneticCode.standard) : List (Option AminoAcid) :=
  (cds.codons seq).map code

@[simp] theorem translate_length (cds : CDS Tx) (seq : Sequence Tx)
    (code : GeneticCode := GeneticCode.standard) :
    (cds.translate seq code).length = cds.codonCount := by
  simp [translate]

end CDS
end Genome
