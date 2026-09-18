import Genome.Variant.Edit

/-!
# Projection preserves the reference sequence

Contained genomic edits project into the same bases that splicing puts at their
cDNA coordinates. The proof combines exact cDNA tiling, contained slicing, and
reverse-complemented slice coordinates. It includes both strands and empty edits
that satisfy the existing insertion-boundary policy.
-/

namespace Genome.Edit

private theorem slice_mapped_exon (reference : Sequence G) (exon : ExonProjection G Tx)
    (span : Span G) (contained : exon.genomic.span.contains span) :
    let block : BlockMap G Tx := ⟨exon.genomic, exon.cdna, exon.strand, exon.same_len⟩
    let projected := block.mapContained span contained
    ((exon.bases reference).drop (projected.lo - exon.cdna.span.lo)).take projected.len =
      orientAllele exon.strand (reference.slice span) := by
  dsimp only
  rw [BlockMap.mapContained_len]
  cases strand : exon.strand with
  | plus =>
      simp only [BlockMap.mapContained, strand, ExonProjection.bases, orientAllele,
        Nat.add_sub_cancel_left]
      exact reference.slice_contained exon.genomic.span span contained
  | minus =>
      simp only [BlockMap.mapContained, strand, ExonProjection.bases, orientAllele]
      have genomic_order := exon.genomic.span.ordered
      have cdna_order := exon.cdna.span.ordered
      have span_order := span.ordered
      have same_length := exon.same_len
      obtain ⟨left, right⟩ := contained
      have bounded : span.lo - exon.genomic.span.lo + span.len ≤
          (reference.slice exon.genomic.span).length := by
        rw [reference.slice_len]
        dsimp [Span.len] at *
        omega
      have offset :
          exon.cdna.span.hi - (span.hi - exon.genomic.span.lo) - exon.cdna.span.lo =
            (reference.slice exon.genomic.span).length -
              (span.lo - exon.genomic.span.lo + span.len) := by
        rw [reference.slice_len]
        dsimp [Span.len] at *
        omega
      rw [offset, ← revcomp_drop_take _ _ _ bounded,
        reference.slice_contained exon.genomic.span span ⟨left, right⟩]

/-- A genomic reference match remains a reference match after projection into
any member exon, for either strand and every supported contained edit span. -/
theorem projectExon_referenceMatches (edit : Edit G) (tx : Transcript G Tx)
    (reference : Sequence G) (exon : ExonProjection G Tx) (projected : Edit Tx)
    (member : exon ∈ tx.exons) (referenceMatches : edit.ReferenceMatches reference)
    (projection : edit.projectExon exon = some projected) :
    projected.ReferenceMatches (tx.splice reference) := by
  dsimp only [projectExon] at projection
  split at projection
  next => contradiction
  next =>
    split at projection
    next contained =>
      cases projection
      let block : BlockMap G Tx := ⟨exon.genomic, exon.cdna, exon.strand, exon.same_len⟩
      change orientAllele exon.strand edit.ref =
        (tx.splice reference).slice (block.mapContained edit.span contained)
      rw [referenceMatches]
      have mature_slice := (tx.splice reference).slice_contained exon.cdna.span
        (block.mapContained edit.span contained) (block.mapContained_in_dst edit.span contained)
      rw [tx.splice_slice_exon reference exon member] at mature_slice
      exact (slice_mapped_exon reference exon edit.span contained).symm.trans mature_slice
    next => contradiction

/-- A unique successful transcript projection inherits the genomic reference
match. The additional reference check in `codingChange` is therefore redundant
after its genomic check and successful projection, under these same inputs. -/
theorem projectTranscript_referenceMatches (edit : Edit G) (tx : Transcript G Tx)
    (reference : Sequence G) (projected : Edit Tx)
    (referenceMatches : edit.ReferenceMatches reference)
    (projection : edit.projectTranscript tx = some projected) :
    projected.ReferenceMatches (tx.splice reference) := by
  have projected_member : projected ∈ tx.exons.filterMap edit.projectExon := by
    unfold projectTranscript at projection
    split at projection
    next result shape =>
      cases projection
      rw [shape]
      exact List.mem_cons_self
    next => contradiction
  obtain ⟨exon, member, exon_projection⟩ := List.mem_filterMap.mp projected_member
  exact edit.projectExon_referenceMatches tx reference exon projected member referenceMatches exon_projection

end Genome.Edit
