import Genome.Variant.Edit
import Mathlib.Data.List.TakeDrop

/-! General preservation and inverse-application results for equal-length edits,
including inversions. The inverse swaps alleles: its reference is the sequence
inserted by the first edit, not the original reference allele. -/

namespace Genome.Edit

theorem inversion_length (e : Edit S) (h : e.IsInversion) : e.alt.length = e.ref.length := by
  rw [h.2.1, revcomp_len]

theorem apply_equal_length (e : Edit S) (he : e.alt.length = e.ref.length)
    (reference : Sequence S) (result : List Base) (h : e.apply reference = some result) :
    result.length = S.length := by
  have ha := e.apply_len reference result h
  have hb := e.span.bounded
  have ho := e.span.ordered
  have hr := e.ref_len
  unfold Span.len at hr
  omega

theorem apply_inversion_length (e : Edit S) (hi : e.IsInversion)
    (reference : Sequence S) (result : List Base) (h : e.apply reference = some result) :
    result.length = S.length := e.apply_equal_length (e.inversion_length hi) reference result h

/-- The same span, with the old and new alleles exchanged. Equal lengths let
the inverse use the original coordinate space and boundaries. -/
def inverse (e : Edit S) (he : e.alt.length = e.ref.length) : Edit S where
  span := e.span
  ref := e.alt
  alt := e.ref
  ref_len := he.trans e.ref_len

theorem inverse_isInversion (e : Edit S) (hi : e.IsInversion) :
    (e.inverse (e.inversion_length hi)).IsInversion := by
  refine ⟨?_, ?_, ?_⟩
  · change 1 < e.alt.length
    rw [e.inversion_length hi]
    exact hi.1
  · change e.ref = revcomp e.alt
    rw [hi.2.1, revcomp_involutive]
  · exact Ne.symm hi.2.2

/-- Any successful equal-length replacement is undone against the updated
sequence by the inverse edit. This includes edits touching either endpoint. -/
theorem apply_inverse (e : Edit S) (he : e.alt.length = e.ref.length)
    (reference updated : Sequence S) (h : e.apply reference = some updated.bases) :
    (e.inverse he).apply updated = some reference.bases := by
  have hr := e.apply_requires_reference reference updated.bases h
  have hnew : updated.bases =
      reference.bases.take e.span.lo ++ e.alt ++ reference.bases.drop e.span.hi := by
    simpa [apply, hr] using h.symm
  have hp : (reference.bases.take e.span.lo).length = e.span.lo := by
    exact List.length_take_of_le (reference.length_eq ▸ e.span.ordered.trans e.span.bounded)
  have halt : e.alt.length = e.span.len := he.trans e.ref_len
  have hends : e.span.lo + e.alt.length = e.span.hi := by
    have ho := e.span.ordered
    unfold Span.len at halt
    omega
  have hmatch : (e.inverse he).ReferenceMatches updated := by
    change e.alt = (updated.bases.drop e.span.lo).take e.span.len
    rw [hnew, ← hp, ← halt]
    simp
  have hprefix : updated.bases.take e.span.lo = reference.bases.take e.span.lo := by
    rw [hnew, ← hp]
    simp
  have hsuffix : updated.bases.drop e.span.hi = reference.bases.drop e.span.hi := by
    rw [hnew, ← hends, ← hp]
    simp [List.drop_append]
  have hold : reference.bases.take e.span.lo ++ e.ref ++
      reference.bases.drop e.span.hi = reference.bases := by
    change e.ref = (reference.bases.drop e.span.lo).take e.span.len at hr
    rw [hr, ← List.take_add]
    have hm : e.span.lo + e.span.len = e.span.hi := by
      have ho := e.span.ordered
      unfold Span.len
      omega
    rw [hm, List.take_append_drop]
  rw [apply, if_pos hmatch]
  change some (updated.bases.take e.span.lo ++ e.ref ++ updated.bases.drop e.span.hi) = _
  rw [hprefix, hsuffix, hold]

/-- Orientation commutes with reverse complementation on either strand. -/
theorem orientAllele_revcomp (strand : Strand) (bases : List Base) :
    orientAllele strand (revcomp bases) = revcomp (orientAllele strand bases) := by
  cases strand <;> rfl

theorem orientAllele_injective (strand : Strand) : Function.Injective (orientAllele strand) := by
  intro a b h
  cases strand with
  | plus => exact h
  | minus =>
      have := congrArg revcomp h
      simpa [orientAllele] using this

/-- The reverse-complement relationship survives projection on both strands. -/
theorem projectExon_revcomp (e : Edit G) (exon : ExonProjection G Tx) (projected : Edit Tx)
    (h : e.projectExon exon = some projected) (hi : e.alt = revcomp e.ref) :
    projected.alt = revcomp projected.ref := by
  obtain ⟨hr, ha⟩ := e.projectExon_alleles exon projected h
  rw [ha, hr, hi, orientAllele_revcomp]

theorem projectExon_isInversion (e : Edit G) (exon : ExonProjection G Tx)
    (projected : Edit Tx) (h : e.projectExon exon = some projected) (hi : e.IsInversion) :
    projected.IsInversion := by
  obtain ⟨hr, ha⟩ := e.projectExon_alleles exon projected h
  refine ⟨?_, e.projectExon_revcomp exon projected h hi.2.1, ?_⟩
  · simpa [hr] using hi.1
  · rw [hr, ha]
    exact fun he => hi.2.2 (orientAllele_injective exon.strand he)

end Genome.Edit
