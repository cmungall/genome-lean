import Genome.Variant.Inversion
import Genome.Variant.FineEffect

/-! Small complete single-exon fixtures. Inputs to `reference` and `edit` are
given in transcript orientation; the constructors place them into forward
genomic coordinates on either strand. Expectations in the example modules are
stated independently as explicit bases, peptides, and effects. -/

namespace Genome.Examples.VariantFixtures

def genome (n : Nat) : Space := ⟨"variant-chromosome", n⟩
def cdna (n : Nat) : Space := ⟨"variant-transcript", n⟩

def exon (n : Nat) (hn : 0 < n) (strand : Strand) : ExonProjection (genome n) (cdna n) where
  genomic := ⟨⟨0, n, Nat.zero_le n, le_rfl⟩, hn⟩
  cdna := ⟨⟨0, n, Nat.zero_le n, le_rfl⟩, hn⟩
  strand := strand
  same_len := rfl

def transcript (n : Nat) (hn : 0 < n) (strand : Strand) : Transcript (genome n) (cdna n) where
  exons := [exon n hn strand]
  strand := strand
  nonempty := by simp
  consistent_strand := by simp [exon]
  genomic_order := by simp
  cdna_tiling := by simp [cdnaTiles, exon, cdna]

def coding (n : Nat) (hn : 0 < n) (hc : n % 3 = 0) : CDS (cdna n) where
  span := ⟨⟨0, n, Nat.zero_le n, le_rfl⟩, hn⟩
  phase0 := by simpa [Span.len] using hc

def reference (n : Nat) (strand : Strand) (bases : List Base) (h : bases.length = n) :
    Sequence (genome n) :=
  ⟨Edit.orientAllele strand bases, by simpa [genome] using h⟩

def edit (n : Nat) (strand : Strand) (lo hi : Nat) (ho : lo ≤ hi) (hb : hi ≤ n)
    (ref alt : List Base) (hr : ref.length = hi - lo) : Edit (genome n) where
  span := match strand with
    | .plus => ⟨lo, hi, ho, hb⟩
    | .minus => ⟨n - hi, n - lo, by omega, by dsimp [genome]; omega⟩
  ref := Edit.orientAllele strand ref
  alt := Edit.orientAllele strand alt
  ref_len := by
    cases strand <;> simp only [Edit.orientAllele_len, Span.len]
    · exact hr
    · omega

end Genome.Examples.VariantFixtures
