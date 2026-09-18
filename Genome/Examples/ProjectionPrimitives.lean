import Genome.Examples.ToyTranscript
import Genome.Examples.MinusTranscript

/-!
# Projection primitives on both strands

These checks exercise the lower-level operations directly, including their
half-open boundaries, before they are composed by transcripts and variant effects.
They reuse the same biological fixtures as the end-to-end examples.
-/

namespace Genome.Examples.ProjectionPrimitives

open Base

theorem plus_exon_coordinate_arithmetic :
    ToyTranscript.exon2.cdnaCoord 7 = 3 ∧ ToyTranscript.exon2.cdnaCoord 9 = 5 ∧
    ToyTranscript.exon2.genomicCoord 3 = 7 ∧ ToyTranscript.exon2.genomicCoord 5 = 9 := by decide

theorem minus_exon_coordinate_arithmetic :
    MinusTranscript.lowExon.cdnaCoord 1 = 5 ∧ MinusTranscript.lowExon.cdnaCoord 3 = 3 ∧
    MinusTranscript.lowExon.genomicCoord 3 = 3 ∧
    MinusTranscript.lowExon.genomicCoord 5 = 1 := by decide

/-- Genomic positions at the exclusive endpoint must not project to a base. -/
theorem plus_exon_projection_boundaries :
    ToyTranscript.exon2.toCDNA 6 = none ∧ ToyTranscript.exon2.toCDNA 7 = some 3 ∧
    ToyTranscript.exon2.toCDNA 9 = some 5 ∧ ToyTranscript.exon2.toCDNA 10 = none := by decide

theorem minus_exon_projection_boundaries :
    MinusTranscript.lowExon.toCDNA 0 = none ∧ MinusTranscript.lowExon.toCDNA 1 = some 5 ∧
    MinusTranscript.lowExon.toCDNA 3 = some 3 ∧ MinusTranscript.lowExon.toCDNA 4 = none := by decide

theorem plus_exon_inverse_projection_boundaries :
    ToyTranscript.exon2.toGenomic 2 = none ∧ ToyTranscript.exon2.toGenomic 3 = some 7 ∧
    ToyTranscript.exon2.toGenomic 5 = some 9 ∧ ToyTranscript.exon2.toGenomic 6 = none := by decide

theorem minus_exon_inverse_projection_boundaries :
    MinusTranscript.lowExon.toGenomic 2 = none ∧ MinusTranscript.lowExon.toGenomic 3 = some 3 ∧
    MinusTranscript.lowExon.toGenomic 5 = some 1 ∧
    MinusTranscript.lowExon.toGenomic 6 = none := by decide

theorem exon_bases_follow_strand :
    ToyTranscript.exon2.bases ToyTranscript.reference = [G, C, T] ∧
    MinusTranscript.highExon.bases MinusTranscript.reference = [G, C, T] := by decide

theorem plus_exon_list_projects_across_junction :
    Transcript.projectCDNA [ToyTranscript.exon1, ToyTranscript.exon2] 2 = some 2 ∧
    Transcript.projectCDNA [ToyTranscript.exon1, ToyTranscript.exon2] 3 = none ∧
    Transcript.projectCDNA [ToyTranscript.exon1, ToyTranscript.exon2] 7 = some 3 ∧
    Transcript.projectGenomic [ToyTranscript.exon1, ToyTranscript.exon2] 2 = some 2 ∧
    Transcript.projectGenomic [ToyTranscript.exon1, ToyTranscript.exon2] 3 = some 7 := by decide

theorem minus_exon_list_projects_across_junction :
    Transcript.projectCDNA [MinusTranscript.highExon, MinusTranscript.lowExon] 8 = some 2 ∧
    Transcript.projectCDNA [MinusTranscript.highExon, MinusTranscript.lowExon] 4 = none ∧
    Transcript.projectCDNA [MinusTranscript.highExon, MinusTranscript.lowExon] 3 = some 3 ∧
    Transcript.projectGenomic [MinusTranscript.highExon, MinusTranscript.lowExon] 2 = some 8 ∧
    Transcript.projectGenomic [MinusTranscript.highExon, MinusTranscript.lowExon] 3 = some 3 := by
  decide

theorem empty_exon_list_has_no_projection :
    Transcript.projectCDNA ([] : List (ExonProjection ToyTranscript.genome ToyTranscript.cdna))
      0 = none ∧
    Transcript.projectGenomic
      ([] : List (ExonProjection ToyTranscript.genome ToyTranscript.cdna)) 0 = none := by decide

theorem plus_raw_splicing_uses_transcript_order :
    Transcript.spliceBases [ToyTranscript.exon1, ToyTranscript.exon2] ToyTranscript.reference =
      [A, T, G, G, C, T] := by decide

theorem minus_raw_splicing_uses_transcript_order :
    Transcript.spliceBases [MinusTranscript.highExon, MinusTranscript.lowExon]
      MinusTranscript.reference = [G, C, T, T, T, T] := by decide

theorem plus_raw_introns_are_genomic_gaps :
    Transcript.intronsFrom [ToyTranscript.exon1, ToyTranscript.exon2] =
      [⟨⟨3, 7, by decide, by decide⟩, by decide⟩] := by decide

theorem minus_raw_introns_are_genomic_gaps :
    Transcript.intronsFrom [MinusTranscript.highExon, MinusTranscript.lowExon] =
      [⟨⟨4, 8, by decide, by decide⟩, by decide⟩] := by decide

theorem allele_orientation_preserves_plus_and_reverse_complements_minus :
    Edit.orientAllele .plus [A, G] = [A, G] ∧
    Edit.orientAllele .minus [A, G] = [C, T] ∧ Edit.orientAllele .minus [] = [] := by decide

theorem plus_single_exon_edit_projection :
    ToyTranscript.synonymousSNV.projectExon ToyTranscript.exon2 =
      some ⟨⟨5, 6, by decide, by decide⟩, [T], [C], by decide⟩ := by decide

theorem minus_single_exon_edit_projection :
    MinusTranscript.genomicSNV.projectExon MinusTranscript.highExon =
      some ⟨⟨2, 3, by decide, by decide⟩, [T], [C], by decide⟩ := by decide

theorem single_exon_projection_rejects_boundary_insertions_on_both_strands :
    ToyTranscript.boundaryInsertion.projectExon ToyTranscript.exon1 = none ∧
    MinusTranscript.exonBoundaryInsertion.projectExon MinusTranscript.highExon = none := by decide

theorem single_exon_projection_rejects_crossing_deletions :
    ToyTranscript.crossingDeletion.projectExon ToyTranscript.exon1 = none ∧
    MinusTranscript.crossingDeletion.projectExon MinusTranscript.highExon = none := by decide

theorem sequence_classifier_detects_synonymous_substitution :
    classifySequences GeneticCode.standard [G, C, T] [G, C, C] = some .synonymous := by decide

theorem sequence_classifier_detects_amino_acid_change :
    classifySequences GeneticCode.standard [G, C, T] [G, A, T] = some .aminoAcidChange := by decide

theorem sequence_classifier_detects_inframe_insertion :
    classifySequences GeneticCode.standard [A, T, G] [A, T, G, G, C, T] =
      some .inframeIndel := by decide

theorem sequence_classifier_detects_frameshift :
    classifySequences GeneticCode.standard [A, T, G] [A, T] = some .frameshift := by decide

theorem sequence_classifier_rejects_incomplete_reference :
    classifySequences GeneticCode.standard [A, T] [A, T, G] = none := by decide

end Genome.Examples.ProjectionPrimitives
