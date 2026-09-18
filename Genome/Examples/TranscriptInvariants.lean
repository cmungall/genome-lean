import Genome.Feature.Basic

namespace Genome.Examples.TranscriptInvariants

/-- A transcript cannot inhabit a zero-length coordinate space. -/
theorem zero_length_rejected (G : Space) (name : String) :
    ¬ ∃ _ : Transcript G ⟨name, 0⟩, True := by
  rintro ⟨t, _⟩
  exact (Nat.lt_irrefl 0) t.length_pos

theorem empty_exons_rejected (t : Transcript G Tx) : t.exons ≠ [] := t.exons_ne_nil

open Base

private def genome : Space := ⟨"abutting-exons", 8⟩
private def cdna : Space := ⟨"abutting-transcript", 6⟩

private def reference : Sequence genome := ⟨[T, A, T, G, G, C, T, A], rfl⟩

private def leftExon : ExonProjection genome cdna where
  genomic := ⟨⟨1, 4, by decide, by decide⟩, by decide⟩
  cdna := ⟨⟨0, 3, by decide, by decide⟩, by decide⟩
  strand := .plus
  same_len := rfl

private def rightExon : ExonProjection genome cdna where
  genomic := ⟨⟨4, 7, by decide, by decide⟩, by decide⟩
  cdna := ⟨⟨3, 6, by decide, by decide⟩, by decide⟩
  strand := .plus
  same_len := rfl

private def plus : Transcript genome cdna where
  exons := [leftExon, rightExon]
  nonempty := by decide
  strand := .plus
  consistent_strand := by simp [leftExon, rightExon]
  genomic_order := by decide
  cdna_tiling := by decide

private def highMinus : ExonProjection genome cdna :=
  { rightExon with cdna := leftExon.cdna, strand := .minus }

private def lowMinus : ExonProjection genome cdna :=
  { leftExon with cdna := rightExon.cdna, strand := .minus }

private def minus : Transcript genome cdna where
  exons := [highMinus, lowMinus]
  nonempty := by decide
  strand := .minus
  consistent_strand := by simp [highMinus, lowMinus]
  genomic_order := by decide
  cdna_tiling := by decide

/-- Genomically abutting exons have no positive-length intron between them. -/
theorem plus_abutting_has_no_introns : plus.introns = [] := by decide
theorem minus_abutting_has_no_introns : minus.introns = [] := by decide
theorem plus_empty_gap : leftExon.intronBetween rightExon = none := by decide
theorem minus_empty_gap : highMinus.intronBetween lowMinus = none := by decide

theorem plus_spliced_bases :
    (plus.splice reference).bases = [A, T, G, G, C, T] := by decide
theorem minus_spliced_bases :
    (minus.splice reference).bases = [A, G, C, C, A, T] := by decide

theorem plus_exons_disjoint :
    plus.exons.Pairwise (fun a b => a.genomic.span.disjoint b.genomic.span) :=
  plus.genomic_disjoint
theorem minus_exons_disjoint :
    minus.exons.Pairwise (fun a b => a.genomic.span.disjoint b.genomic.span) :=
  minus.genomic_disjoint

private def envelope : Region genome := ⟨⟨1, 7, by decide, by decide⟩, by decide⟩

theorem plus_exact_envelope : TranscriptEnvelope plus envelope := by decide
theorem minus_exact_envelope : TranscriptEnvelope minus envelope := by decide

end Genome.Examples.TranscriptInvariants
