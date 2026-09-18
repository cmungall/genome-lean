import Genome.Variant.Effect

namespace Genome.Examples.MinusTranscript

open Base

def genome : Space := ⟨"minus-chromosome", 12⟩
def cdna : Space := ⟨"minus-transcript", 6⟩

/-- Forward assembly bases. The high exon is AGC; the low exon is AAA. -/
def reference : Sequence genome :=
  ⟨[A, A, A, A, C, C, C, C, A, G, C, A], rfl⟩

def highExon : ExonProjection genome cdna where
  genomic := ⟨⟨8, 11, by decide, by decide⟩, by decide⟩
  cdna := ⟨⟨0, 3, by decide, by decide⟩, by decide⟩
  strand := .minus
  same_len := rfl

def lowExon : ExonProjection genome cdna where
  genomic := ⟨⟨1, 4, by decide, by decide⟩, by decide⟩
  cdna := ⟨⟨3, 6, by decide, by decide⟩, by decide⟩
  strand := .minus
  same_len := rfl

def transcript : Transcript genome cdna where
  exons := [highExon, lowExon]
  strand := .minus
  nonempty := by decide
  consistent_strand := by simp [highExon, lowExon]
  genomic_order := by decide
  cdna_tiling := by decide

/-- Each exon is reverse complemented before concatenation in transcription order. -/
theorem spliced_bases : (transcript.splice reference).bases = [G, C, T, T, T, T] := by decide

theorem high_exon_projection : transcript.toCDNA 8 = some 2 := by decide

theorem low_exon_projection : transcript.toCDNA 1 = some 5 := by decide

theorem reverse_projection : transcript.toGenomic 0 = some 10 := by decide

theorem intron_rejected : transcript.toCDNA 5 = none := by decide

theorem minus_intron_endpoints :
    (transcript.introns.map (fun r => (r.span.lo, r.span.hi))) = [(4, 8)] := by decide

def fullCDS : CDS cdna where
  span := ⟨⟨0, 6, by decide, by decide⟩, by decide⟩
  phase0 := by decide

/-- A nonzero CDS start exercises the offset of an edit within the CDS slice. -/
def secondCDS : CDS cdna where
  span := ⟨⟨3, 6, by decide, by decide⟩, by decide⟩
  phase0 := by decide

def genomicSNV : Edit genome where
  span := ⟨8, 9, by decide, by decide⟩
  ref := [A]
  alt := [G]
  ref_len := rfl

/-- The A-to-G genomic edit becomes T-to-C at the reversed cDNA coordinate. -/
theorem projected_snv :
    (genomicSNV.projectTranscript transcript).map
      (fun e => (e.span.lo, e.span.hi, e.ref, e.alt)) = some (2, 3, [T], [C]) := by decide

/-- Independently specified cDNA edit: coordinates and alleles are both reversed. -/
def projectedSNV : Edit cdna where
  span := ⟨2, 3, by decide, by decide⟩
  ref := [T]
  alt := [C]
  ref_len := rfl

theorem genomic_snv_reference_matches : genomicSNV.ReferenceMatches reference := by decide

theorem snv_projects_to_high_exon : genomicSNV.projectExon highExon = some projectedSNV := by
  decide

theorem snv_projects_to_transcript :
    genomicSNV.projectTranscript transcript = some projectedSNV := by decide

/-- The general exon theorem supplies the spliced reference check on the minus strand. -/
theorem projected_snv_reference_matches :
    projectedSNV.ReferenceMatches (transcript.splice reference) := by
  exact genomicSNV.projectExon_referenceMatches transcript reference highExon projectedSNV
    (by decide) genomic_snv_reference_matches snv_projects_to_high_exon

/-- The transcript-level API derives the same match from its unique successful projection. -/
theorem transcript_projected_snv_reference_matches :
    projectedSNV.ReferenceMatches (transcript.splice reference) := by
  exact genomicSNV.projectTranscript_referenceMatches transcript reference projectedSNV
    genomic_snv_reference_matches snv_projects_to_transcript

theorem synonymous_snv :
    classifyCodingEffect transcript fullCDS reference genomicSNV = some .synonymous := by decide

theorem synonymous_snv_preserves_translation :
    SynonymousVariant transcript fullCDS reference genomicSNV := by
  exact (classifyCodingEffect_synonymous_iff _ _ _ _ _).1 synonymous_snv

def lowSNV : Edit genome where
  span := ⟨1, 2, by decide, by decide⟩
  ref := [A]
  alt := [G]
  ref_len := rfl

theorem coding_offset_bases :
    codingChange transcript secondCDS reference lowSNV = some ([T, T, T], [T, T, C]) := by decide

theorem coding_offset_synonymous :
    classifyCodingEffect transcript secondCDS reference lowSNV = some .synonymous := by decide

def mismatchedSNV : Edit genome where
  span := ⟨8, 9, by decide, by decide⟩
  ref := [C]
  alt := [G]
  ref_len := rfl

theorem mismatched_reference_rejected :
    classifyCodingEffect transcript fullCDS reference mismatchedSNV = none := by decide

def intronicSNV : Edit genome where
  span := ⟨5, 6, by decide, by decide⟩
  ref := [C]
  alt := [A]
  ref_len := rfl

theorem intronic_edit_rejected :
    classifyCodingEffect transcript fullCDS reference intronicSNV = none := by decide

theorem outside_cds_rejected :
    classifyCodingEffect transcript secondCDS reference genomicSNV = none := by decide

/-- The insertion is inside the high exon, away from CDS boundaries. -/
def insertion : Edit genome where
  span := ⟨9, 9, by decide, by decide⟩
  ref := []
  alt := [A]
  ref_len := rfl

theorem minus_insertion_allele :
    (insertion.projectTranscript transcript).map
      (fun e => (e.span.lo, e.span.hi, e.alt)) = some (2, 2, [T]) := by decide

theorem minus_insertion_frameshift :
    classifyCodingEffect transcript fullCDS reference insertion = some .frameshift := by decide

def inframeInsertion : Edit genome where
  span := ⟨9, 9, by decide, by decide⟩
  ref := []
  alt := [A, C, G]
  ref_len := rfl

theorem inframe_insertion_reversed :
    (inframeInsertion.projectTranscript transcript).map (fun e => e.alt) =
      some [C, G, T] := by decide

theorem minus_inframe_indel :
    classifyCodingEffect transcript fullCDS reference inframeInsertion = some .inframeIndel := by decide


/-- Exon-boundary insertions are excluded rather than assigning a splice-side convention. -/
def exonBoundaryInsertion : Edit genome where
  span := ⟨8, 8, by decide, by decide⟩
  ref := []
  alt := [A]
  ref_len := rfl

theorem exon_boundary_insertion_rejected :
    exonBoundaryInsertion.projectTranscript transcript = none := by decide

def crossingDeletion : Edit genome where
  span := ⟨3, 9, by decide, by decide⟩
  ref := [A, C, C, C, C, A]
  alt := []
  ref_len := rfl

theorem crossing_deletion_rejected :
    classifyCodingEffect transcript fullCDS reference crossingDeletion = none := by decide

def exonDeletion : Edit genome where
  span := ⟨8, 11, by decide, by decide⟩
  ref := [A, G, C]
  alt := []
  ref_len := rfl

theorem minus_exon_deletion_inframe :
    classifyCodingEffect transcript fullCDS reference exonDeletion = some .inframeIndel := by decide

end Genome.Examples.MinusTranscript
