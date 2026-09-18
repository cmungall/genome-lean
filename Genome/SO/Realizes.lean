import Genome.Feature.Basic
import Genome.SO.Terms
import Genome.Variant.FineEffect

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
  | .codingSequenceVariant, .variant tx cds reference edit =>
      (classifyCodingEffect tx cds reference edit).isSome = true
  | .proteinAlteringVariant, .variant tx cds reference edit =>
      classifyCodingEffect tx cds reference edit = some .aminoAcidChange ∨
      classifyCodingEffect tx cds reference edit = some .frameshift ∨
      classifyCodingEffect tx cds reference edit = some .inframeIndel
  | .frameshiftVariant, .variant tx cds reference edit =>
      classifyCodingEffect tx cds reference edit = some .frameshift
  | .inframeIndel, .variant tx cds reference edit =>
      classifyCodingEffect tx cds reference edit = some .inframeIndel
  | .missenseVariant, .variant tx cds reference edit =>
      classifyCodingEffectFine tx cds reference edit = some .missense
  | .stopGained, .variant tx cds reference edit =>
      classifyCodingEffectFine tx cds reference edit = some .stopGained ∨
      classifyCodingEffectFine tx cds reference edit = some .stopChanged
  | .stopLost, .variant tx cds reference edit =>
      classifyCodingEffectFine tx cds reference edit = some .stopLost ∨
      classifyCodingEffectFine tx cds reference edit = some .stopChanged
  | .stopRetainedVariant, .variant tx cds reference edit =>
      classifyCodingEffectFine tx cds reference edit = some .stopRetained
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
    ∀ e ∈ tx.exons, extent.span.contains e.genomic.span := h.1

theorem gene_contains_exons (tx : Transcript G Tx) (extent : Region G)
    (h : Realizes (.genomic tx extent) .gene) :
    ∀ e ∈ tx.exons, extent.span.contains e.genomic.span := h.1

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

/-- Broad amino-acid changes map to protein-altering, not to missense: the
coarse class also contains stop gain and loss. -/
def CodingEffect.soTerm : CodingEffect → SOTerm
  | .synonymous => .synonymousVariant
  | .aminoAcidChange => .proteinAlteringVariant
  | .frameshift => .frameshiftVariant
  | .inframeIndel => .inframeIndel

namespace Realizes

/-- Every successful coarse outcome has an ontology interpretation. -/
theorem classified_effect (tx : Transcript G Tx) (cds : CDS Tx)
    (reference : Sequence G) (edit : Edit G) (effect : CodingEffect)
    (h : classifyCodingEffect tx cds reference edit = some effect) :
    Realizes (.variant tx cds reference edit) effect.soTerm := by
  cases effect with
  | synonymous => exact (classifyCodingEffect_synonymous_iff _ _ _ _ _).mp h
  | aminoAcidChange => exact Or.inl h
  | frameshift => exact h
  | inframeIndel => exact h

theorem frameshift_iff_classified (tx : Transcript G Tx) (cds : CDS Tx)
    (reference : Sequence G) (edit : Edit G) :
    Realizes (.variant tx cds reference edit) .frameshiftVariant ↔
      classifyCodingEffect tx cds reference edit = some .frameshift := Iff.rfl

theorem inframeIndel_iff_classified (tx : Transcript G Tx) (cds : CDS Tx)
    (reference : Sequence G) (edit : Edit G) :
    Realizes (.variant tx cds reference edit) .inframeIndel ↔
      classifyCodingEffect tx cds reference edit = some .inframeIndel := Iff.rfl

theorem missense_iff_classified (tx : Transcript G Tx) (cds : CDS Tx)
    (reference : Sequence G) (edit : Edit G) :
    Realizes (.variant tx cds reference edit) .missenseVariant ↔
      classifyCodingEffectFine tx cds reference edit = some .missense := Iff.rfl

theorem stopRetained_iff_classified (tx : Transcript G Tx) (cds : CDS Tx)
    (reference : Sequence G) (edit : Edit G) :
    Realizes (.variant tx cds reference edit) .stopRetainedVariant ↔
      classifyCodingEffectFine tx cds reference edit = some .stopRetained := Iff.rfl

theorem stopRetained_is_synonymous (model : FeatureModel)
    (h : Realizes model .stopRetainedVariant) : Realizes model .synonymousVariant := by
  cases model with
  | genomic _ _ => exact False.elim h
  | coding _ => exact False.elim h
  | variant tx cds reference edit => exact stopRetained_synonymous _ _ _ _ _ h

theorem frameshift_not_synonymous (model : FeatureModel)
    (h : Realizes model .frameshiftVariant) : ¬ Realizes model .synonymousVariant := by
  cases model with
  | genomic _ _ => exact False.elim h
  | coding _ => exact False.elim h
  | variant tx cds reference edit => exact Genome.frameshift_not_synonymous _ _ _ _ _ h

theorem missense_is_proteinAltering (model : FeatureModel)
    (h : Realizes model .missenseVariant) : Realizes model .proteinAlteringVariant := by
  cases model with
  | genomic _ _ => exact False.elim h
  | coding _ => exact False.elim h
  | variant tx cds reference edit =>
      exact Or.inl (fine_classification_coarse _ _ _ _ _ _ h)

theorem stopGained_is_proteinAltering (model : FeatureModel)
    (h : Realizes model .stopGained) : Realizes model .proteinAlteringVariant := by
  cases model with
  | genomic _ _ => exact False.elim h
  | coding _ => exact False.elim h
  | variant tx cds reference edit =>
      rcases h with h | h
      · exact Or.inl (fine_classification_coarse _ _ _ _ _ _ h)
      · exact Or.inl (fine_classification_coarse _ _ _ _ _ _ h)

theorem stopLost_is_proteinAltering (model : FeatureModel)
    (h : Realizes model .stopLost) : Realizes model .proteinAlteringVariant := by
  cases model with
  | genomic _ _ => exact False.elim h
  | coding _ => exact False.elim h
  | variant tx cds reference edit =>
      rcases h with h | h
      · exact Or.inl (fine_classification_coarse _ _ _ _ _ _ h)
      · exact Or.inl (fine_classification_coarse _ _ _ _ _ _ h)

end Realizes
end Genome
