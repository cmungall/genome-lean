import Genome.Feature.Basic
import Genome.SO.Terms
import Genome.Variant.Effect

namespace Genome

/-- A small structural interpretation of SO terms over checked feature evidence.
Exons come from the transcript chain, introns from the derived intervening gaps,
and synonymous variants require successful reference checks and preserved
translation. Unsupported model/term combinations are false. -/
def Realizes (model : FeatureModel) (term : SOTerm) : Prop :=
  match term, model with
  | .region, model => 0 < model.support.2.len
  | .gene, .genomic tx extent => SingleTranscriptGene tx extent
  | .transcript, .genomic tx extent => TranscriptEnvelope tx extent
  | .exon, .genomic tx extent => ∃ e ∈ tx.exons, extent = e.genomic
  | .intron, .genomic tx extent => extent ∈ tx.introns
  | .CDS, .coding cds => cds.span.span.len % 3 = 0
  | .sequenceVariant, .variant _ _ reference edit =>
      edit.ReferenceMatches reference ∧ edit.ref ≠ edit.alt
  | .synonymousVariant, .variant tx cds reference edit =>
      SynonymousVariant tx cds reference edit GeneticCode.standard
  | _, _ => False

/-- Even the semantic variant predicate is decidable through its verified classifier. -/
instance (model : FeatureModel) (term : SOTerm) : Decidable (Realizes model term) := by
  cases model <;> cases term <;> dsimp only [Realizes]
  all_goals try infer_instance
  exact decidable_of_iff
    (classifyCodingEffect _ _ _ _ GeneticCode.standard = some .synonymous)
    (classifyCodingEffect_synonymous_iff _ _ _ _ GeneticCode.standard)

namespace Realizes

theorem exon_is_region (model : FeatureModel) (h : Realizes model .exon) :
    Realizes model .region := by
  cases model with
  | genomic tx extent => exact extent.len_pos
  | coding cds => exact False.elim h
  | variant tx cds reference edit => exact False.elim h

theorem intron_is_region (model : FeatureModel) (h : Realizes model .intron) :
    Realizes model .region := by
  cases model with
  | genomic tx extent => exact extent.len_pos
  | coding cds => exact False.elim h
  | variant tx cds reference edit => exact False.elim h

theorem cds_is_region (model : FeatureModel) (h : Realizes model .CDS) :
    Realizes model .region := by
  cases model with
  | genomic tx extent => exact False.elim h
  | coding cds => exact cds.span.len_pos
  | variant tx cds reference edit => exact False.elim h

theorem transcript_is_region (model : FeatureModel) (h : Realizes model .transcript) :
    Realizes model .region := by
  cases model with
  | genomic tx extent => exact extent.len_pos
  | coding cds => exact False.elim h
  | variant tx cds reference edit => exact False.elim h

theorem gene_is_region (model : FeatureModel) (h : Realizes model .gene) :
    Realizes model .region := by
  cases model with
  | genomic tx extent => exact extent.len_pos
  | coding cds => exact False.elim h
  | variant tx cds reference edit => exact False.elim h

/-- Every correctly constructed CDS supplies the phase evidence for its interpretation. -/
theorem coding_is_cds (cds : CDS Tx) : Realizes (.coding cds) .CDS := cds.phase0

theorem exon_member (tx : Transcript G Tx) (e : ExonProjection G Tx) (h : e ∈ tx.exons) :
    Realizes (.genomic tx e.genomic) .exon := ⟨e, h, rfl⟩

theorem derived_intron (tx : Transcript G Tx) (extent : Region G) (h : extent ∈ tx.introns) :
    Realizes (.genomic tx extent) .intron := h

/-- Transcript realization entails the genomic containment relationship for every exon. -/
theorem transcript_contains_exons (tx : Transcript G Tx) (extent : Region G)
    (h : Realizes (.genomic tx extent) .transcript) :
    ∀ e ∈ tx.exons, extent.span.contains e.genomic.span := h.2.1

theorem gene_contains_exons (tx : Transcript G Tx) (extent : Region G)
    (h : Realizes (.genomic tx extent) .gene) :
    ∀ e ∈ tx.exons, extent.span.contains e.genomic.span := h.2.1

/-- An ontology-level synonymous claim is equivalent to the executable classifier,
whose correctness theorem connects that classification to translated sequences. -/
theorem synonymous_iff_classified (tx : Transcript G Tx) (cds : CDS Tx)
    (reference : Sequence G) (edit : Edit G) :
    Realizes (.variant tx cds reference edit) .synonymousVariant ↔
      classifyCodingEffect tx cds reference edit GeneticCode.standard = some .synonymous :=
  (classifyCodingEffect_synonymous_iff tx cds reference edit GeneticCode.standard).symm

theorem synonymous_is_sequenceVariant (model : FeatureModel)
    (h : Realizes model .synonymousVariant) : Realizes model .sequenceVariant := by
  cases model with
  | genomic tx extent => exact False.elim h
  | coding cds => exact False.elim h
  | variant tx cds reference edit =>
      obtain ⟨before, after, hc, _⟩ := h
      have hr : edit.ReferenceMatches reference := by
        by_contra hn
        simp [codingChange, hn] at hc
      have hk : edit.kind ≠ .unsupported := by
        intro hk
        simp [codingChange, hr, hk] at hc
      exact ⟨hr, by intro he; exact hk (by simp [Edit.kind, he])⟩

end Realizes
end Genome
