import Genome.Examples.ToyTranscript
import Genome.Examples.MinusTranscript

/-!
# Codon lookup and translation in transcript coordinates

The independent fixture has a two-base prefix and a one-base suffix around
`ATG TAA GCT`. Its internal stop remains in the translation, and the codon after
the stop is still translated. Transcript examples check both genomic strands.
-/

namespace Genome.Examples.CodonCoordinates

open Base

private def space : Space := ⟨"offset-cds-transcript", 12⟩
private def reference : Sequence space :=
  ⟨[C, C, A, T, G, T, A, A, G, C, T, C], by decide⟩
private def coding : CDS space :=
  ⟨⟨⟨2, 11, by decide, by decide⟩, by decide⟩, by decide⟩

theorem cds_excludes_both_flanks : coding.bases reference = [A, T, G, T, A, A, G, C, T] := by
  decide

theorem offset_cds_has_three_codons : coding.codonCount = 3 := by decide

/-- CDS-relative offsets do not include the two-base transcript prefix. -/
theorem codon_indices_at_boundaries :
    (coding.codonIndex ⟨0, by decide⟩).val = 0 ∧
    (coding.codonIndex ⟨2, by decide⟩).val = 0 ∧
    (coding.codonIndex ⟨3, by decide⟩).val = 1 ∧
    (coding.codonIndex ⟨5, by decide⟩).val = 1 ∧
    (coding.codonIndex ⟨6, by decide⟩).val = 2 ∧
    (coding.codonIndex ⟨8, by decide⟩).val = 2 := by decide

theorem codon_offsets_reset_after_three_bases :
    ([0, 1, 2, 3, 4, 5, 6, 7, 8].map fun n => (CDS.codonOffset n).val) =
      [0, 1, 2, 0, 1, 2, 0, 1, 2] := by decide

/-- Every offset in this nonzero-start CDS is reconstructed from its codon and offset. -/
theorem cds_offsets_decompose (offset : Fin coding.span.span.len) :
    offset.val = 3 * (coding.codonIndex offset).val + (CDS.codonOffset offset.val).val :=
  coding.codon_decomposition offset

theorem last_offset_decomposition :
    8 = 3 * (coding.codonIndex ⟨8, by decide⟩).val + (CDS.codonOffset 8).val := by decide

theorem first_codon_region_includes_cds_start :
    coding.codonRegion ⟨0, by decide⟩ = ⟨⟨2, 5, by decide, by decide⟩, by decide⟩ := by decide

theorem middle_codon_region :
    coding.codonRegion ⟨1, by decide⟩ = ⟨⟨5, 8, by decide, by decide⟩, by decide⟩ := by decide

theorem last_codon_region_ends_at_cds_end :
    coding.codonRegion ⟨2, by decide⟩ = ⟨⟨8, 11, by decide, by decide⟩, by decide⟩ := by decide

theorem codon_lookup_preserves_triplet_order :
    coding.codonAt reference ⟨0, by decide⟩ = Codon.ofBases A T G ∧
    coding.codonAt reference ⟨1, by decide⟩ = Codon.ofBases T A A ∧
    coding.codonAt reference ⟨2, by decide⟩ = Codon.ofBases G C T := by decide

theorem complete_codon_partition :
    coding.codons reference =
      [Codon.ofBases A T G, Codon.ofBases T A A, Codon.ofBases G C T] := by decide

theorem translation_retains_internal_stop_and_following_codon :
    coding.translate reference = [some .Met, none, some .Ala] := by decide

/-- The code is an explicit parameter; this synthetic code checks that it is used. -/
private def allGlycine : GeneticCode := fun _ => some .Gly

theorem translation_uses_supplied_code :
    coding.translate reference allGlycine = [some .Gly, some .Gly, some .Gly] := by decide

theorem plus_transcript_first_codon :
    ToyTranscript.coding.codonAt (ToyTranscript.transcript.splice ToyTranscript.reference)
      ⟨0, by decide⟩ = Codon.ofBases A T G := by decide

theorem minus_transcript_codons_follow_transcript_order :
    MinusTranscript.fullCDS.codonAt
      (MinusTranscript.transcript.splice MinusTranscript.reference) ⟨0, by decide⟩ =
        Codon.ofBases G C T ∧
    MinusTranscript.fullCDS.codonAt
      (MinusTranscript.transcript.splice MinusTranscript.reference) ⟨1, by decide⟩ =
        Codon.ofBases T T T := by decide

theorem minus_transcript_nonzero_cds_start :
    MinusTranscript.secondCDS.codonRegion ⟨0, by decide⟩ =
      ⟨⟨3, 6, by decide, by decide⟩, by decide⟩ ∧
    MinusTranscript.secondCDS.codonAt
      (MinusTranscript.transcript.splice MinusTranscript.reference) ⟨0, by decide⟩ =
        Codon.ofBases T T T := by decide

end Genome.Examples.CodonCoordinates
