import Genome.Variant.Effect
import Genome.Coord.GIA
import Genome.SO.Realizes

namespace Genome.Examples.ToyTranscript

open Base

def genome : Space := ⟨"toy-chromosome", 12⟩
def cdna : Space := ⟨"toy-transcript", 6⟩

/-- ATG | AAAA intron | GCT | TT flank. -/
def reference : Sequence genome := ⟨[A, T, G, A, A, A, A, G, C, T, T, T], by decide⟩

def exon1 : ExonProjection genome cdna where
  genomic := ⟨⟨0, 3, by decide, by decide⟩, by decide⟩
  cdna := ⟨⟨0, 3, by decide, by decide⟩, by decide⟩
  strand := .plus
  same_len := by decide

def exon2 : ExonProjection genome cdna where
  genomic := ⟨⟨7, 10, by decide, by decide⟩, by decide⟩
  cdna := ⟨⟨3, 6, by decide, by decide⟩, by decide⟩
  strand := .plus
  same_len := by decide

def transcript : Transcript genome cdna where
  exons := [exon1, exon2]
  strand := .plus
  nonempty := by decide
  consistent_strand := by simp [exon1, exon2]
  genomic_order := by decide
  cdna_tiling := by decide

def coding : CDS cdna := ⟨⟨⟨0, 6, by decide, by decide⟩, by decide⟩, by decide⟩

/-- Third position of GCT changes to GCC, both alanine. -/
def synonymousSNV : Edit genome := ⟨⟨9, 10, by decide, by decide⟩, [T], [C], by decide⟩

def matureBefore : List Base := [A, T, G, G, C, T]
def matureAfter : List Base := [A, T, G, G, C, C]

def editedReference : Sequence genome :=
  ⟨[A, T, G, A, A, A, A, G, C, C, T, T], by decide⟩

theorem applies_genomic_snv : synonymousSNV.apply reference = some editedReference.bases := by decide
theorem edit_and_splicing_agree : (transcript.splice editedReference).bases = matureAfter := by decide

theorem genomic_exons_do_not_abut : ¬ exon1.genomic.span.abuts exon2.genomic.span := by decide
theorem cdna_exons_abut : exon1.cdna.span.abuts exon2.cdna.span := by decide
theorem removes_intron : (transcript.splice reference).bases = matureBefore := by decide
theorem derived_intron : transcript.introns = [⟨⟨3, 7, by decide, by decide⟩, by decide⟩] := by decide
theorem intron_does_not_project : transcript.toCDNA 4 = none := by decide
theorem projected_locus : transcript.toCDNA 9 = some 5 := by decide
theorem locus_roundtrip : transcript.toGenomic 5 = some 9 := by decide

theorem projected_edit : synonymousSNV.projectTranscript transcript =
    some ⟨⟨5, 6, by decide, by decide⟩, [T], [C], by decide⟩ := by decide

theorem edits_coding_sequence : codingChange transcript coding reference synonymousSNV =
    some (matureBefore, matureAfter) := by decide

theorem classifies_synonymous :
    classifyCodingEffect transcript coding reference synonymousSNV = some .synonymous := by decide

theorem translation_before : translateDNA GeneticCode.standard matureBefore =
    some [some .Met, some .Ala] := by decide

theorem translation_preserved :
    translateDNA GeneticCode.standard matureBefore =
      translateDNA GeneticCode.standard matureAfter := by decide

/-- The acceptance result also follows as a semantic consequence of the classifier theorem. -/
theorem synonymous_evidence : SynonymousVariant transcript coding reference synonymousSNV :=
  (classifyCodingEffect_synonymous_iff _ _ _ _ _).mp classifies_synonymous

def wrongReference : Edit genome := { synonymousSNV with ref := [A] }
def intronicSNV : Edit genome := ⟨⟨4, 5, by decide, by decide⟩, [A], [T], by decide⟩
def crossingDeletion : Edit genome :=
  ⟨⟨2, 8, by decide, by decide⟩, [G, A, A, A, A, G], [], by decide⟩
def insertion : Edit genome := ⟨⟨8, 8, by decide, by decide⟩, [], [A], by decide⟩
def codonInsertion : Edit genome := ⟨⟨8, 8, by decide, by decide⟩, [], [G, C, T], by decide⟩
def codonDeletion : Edit genome := ⟨⟨7, 10, by decide, by decide⟩, [G, C, T], [], by decide⟩
def deletion : Edit genome := ⟨⟨8, 9, by decide, by decide⟩, [C], [], by decide⟩
def boundaryInsertion : Edit genome := ⟨⟨3, 3, by decide, by decide⟩, [], [A], by decide⟩
def noChange : Edit genome := { synonymousSNV with alt := [T] }
def complexReplacement : Edit genome :=
  ⟨⟨7, 9, by decide, by decide⟩, [G, C], [A, A], by decide⟩
def aminoAcidSNV : Edit genome := ⟨⟨8, 9, by decide, by decide⟩, [C], [A], by decide⟩

theorem rejects_wrong_reference : wrongReference.apply reference = none := by decide
theorem rejects_wrong_reference_effect :
    classifyCodingEffect transcript coding reference wrongReference = none := by decide
theorem rejects_intronic_edit : intronicSNV.projectTranscript transcript = none := by decide
theorem rejects_crossing_edit : crossingDeletion.projectTranscript transcript = none := by decide
theorem rejects_exon_boundary_insertion : boundaryInsertion.projectTranscript transcript = none := by decide
theorem insertion_frameshift :
    classifyCodingEffect transcript coding reference insertion = some .frameshift := by decide
theorem deletion_frameshift :
    classifyCodingEffect transcript coding reference deletion = some .frameshift := by decide
theorem insertion_inframe :
    classifyCodingEffect transcript coding reference codonInsertion = some .inframeIndel := by decide
theorem deletion_inframe :
    classifyCodingEffect transcript coding reference codonDeletion = some .inframeIndel := by decide
theorem amino_acid_change :
    classifyCodingEffect transcript coding reference aminoAcidSNV = some .aminoAcidChange := by decide
theorem rejects_no_change : classifyCodingEffect transcript coding reference noChange = none := by decide
theorem complex_replacement_is_mnv : complexReplacement.kind = .mnv := by decide
theorem classifies_multibase_replacement :
    classifyCodingEffect transcript coding reference complexReplacement = some .aminoAcidChange := by decide

def mixedLengthReplacement : Edit genome :=
  ⟨⟨7, 9, by decide, by decide⟩, [G, C], [A, A, A], by decide⟩

theorem rejects_mixed_length_replacement :
    classifyCodingEffect transcript coding reference mixedLengthReplacement = none := by decide

def geneExtent : Region genome := ⟨⟨0, 10, by decide, by decide⟩, by decide⟩
def intronExtent : Region genome := ⟨⟨3, 7, by decide, by decide⟩, by decide⟩

theorem realizes_transcript : Realizes (.genomic transcript geneExtent) .transcript := by decide
theorem realizes_gene : Realizes (.genomic transcript geneExtent) .gene := by decide
theorem realizes_exon : Realizes (.genomic transcript exon1.genomic) .exon := by decide
theorem realizes_intron : Realizes (.genomic transcript intronExtent) .intron := by decide
theorem realizes_cds : Realizes (.coding coding) .CDS := Realizes.coding_is_cds coding
theorem realizes_synonymous :
    Realizes (.variant transcript coding reference synonymousSNV) .synonymousVariant :=
  (Realizes.synonymous_iff_classified _ _ _ _).mpr classifies_synonymous
theorem realizes_sequence_variant :
    Realizes (.variant transcript coding reference synonymousSNV) .sequenceVariant :=
  Realizes.synonymous_is_sequenceVariant _ realizes_synonymous

end Genome.Examples.ToyTranscript
