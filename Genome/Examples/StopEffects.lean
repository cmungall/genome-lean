import Genome.Examples.VariantFixtures
import Genome.SO.Realizes

namespace Genome.Examples.StopEffects

/-- Broad amino-acid changes use the protein-altering parent in the SO mapping. -/
theorem coarse_ontology_terms :
    ([CodingEffect.synonymous, .aminoAcidChange, .frameshift, .inframeIndel].map
      CodingEffect.soTerm) =
        [.synonymousVariant, .proteinAlteringVariant, .frameshiftVariant, .inframeIndel] := by
  decide

open Base VariantFixtures

/-- A gain and a loss are directional, even for one aligned codon. -/
theorem gained_stop_only :
    gainsStop [some .Trp] [none] = true ∧ losesStop [some .Trp] [none] = false := by decide

theorem lost_stop_only :
    gainsStop [none] [some .Trp] = false ∧ losesStop [none] [some .Trp] = true := by decide

/-- Different aligned positions can gain and lose a stop in the same change. -/
theorem gained_and_lost_stops :
    gainsStop [some .Trp, none] [none, some .Trp] = true ∧
      losesStop [some .Trp, none] [none, some .Trp] = true := by decide

theorem unchanged_peptide_has_no_stop_change :
    gainsStop [some .Trp, none] [some .Trp, none] = false ∧
      losesStop [some .Trp, none] [some .Trp, none] = false := by decide

theorem sense_substitution_has_no_stop_change :
    gainsStop [some .Phe, none] [some .Leu, none] = false ∧
      losesStop [some .Phe, none] [some .Leu, none] = false := by decide

theorem changed_stop_dna_is_retained :
    changesRetainedStop GeneticCode.standard [T, A, A] [T, A, G] = true := by decide

theorem unchanged_stop_dna_is_not_a_change :
    changesRetainedStop GeneticCode.standard [T, A, A] [T, A, A] = false := by decide

/-- Changing a Ser codon does not change the unchanged stop in the next codon. -/
theorem ordinary_synonymous_dna_does_not_change_retained_stop :
    changesRetainedStop GeneticCode.standard [T, C, T, T, A, A] [A, G, T, T, A, A] =
      false := by decide

/-- Every refinement has an explicitly specified coarse outcome. -/
theorem coarse_outcomes :
    ([.synonymous, .stopRetained, .missense, .stopGained, .stopLost, .stopChanged,
      .frameshift, .inframeIndel] : List FineCodingEffect).map FineCodingEffect.coarse =
      [.synonymous, .synonymous, .aminoAcidChange, .aminoAcidChange, .aminoAcidChange,
        .aminoAcidChange, .frameshift, .inframeIndel] := by decide

def codonReference (strand : Strand) (a b c : Base) : Sequence (genome 3) :=
  reference 3 strand [a, b, c] rfl

/-- A single-base substitution in the last position of the transcript codon. -/
def lastBaseEdit (strand : Strand) (before after : Base) : Edit (genome 3) :=
  edit 3 strand 2 3 (by decide) (by decide) [before] [after] rfl

def effect (strand : Strand) (a b c d : Base) : Option FineCodingEffect :=
  classifyCodingEffectFine (transcript 3 (by decide) strand) (coding 3 (by decide) (by decide))
    (codonReference strand a b c) (lastBaseEdit strand c d)

def model (strand : Strand) (a b c d : Base) : FeatureModel :=
  .variant (transcript 3 (by decide) strand) (coding 3 (by decide) (by decide))
    (codonReference strand a b c) (lastBaseEdit strand c d)

theorem stop_gain_is_snv (strand : Strand) : (lastBaseEdit strand G A).kind = .snv := by
  cases strand <;> decide

theorem stop_gain (strand : Strand) : effect strand T G G A = some .stopGained := by
  cases strand <;> decide
theorem stop_loss (strand : Strand) : effect strand T G A G = some .stopLost := by
  cases strand <;> decide
theorem stop_retained (strand : Strand) : effect strand T A A G = some .stopRetained := by
  cases strand <;> decide
theorem missense (strand : Strand) : effect strand T T T A = some .missense := by
  cases strand <;> decide
theorem ordinary_synonymous (strand : Strand) : effect strand T C T C = some .synonymous := by
  cases strand <;> decide

theorem stop_gain_peptides :
    translateDNA GeneticCode.standard [T, G, G] = some [some .Trp] ∧
    translateDNA GeneticCode.standard [T, G, A] = some [none] := by decide
theorem stop_loss_peptides :
    translateDNA GeneticCode.standard [T, G, A] = some [none] ∧
    translateDNA GeneticCode.standard [T, G, G] = some [some .Trp] := by decide
theorem retained_stop_peptides :
    translateDNA GeneticCode.standard [T, A, A] = some [none] ∧
    translateDNA GeneticCode.standard [T, A, G] = some [none] := by decide
theorem missense_peptides :
    translateDNA GeneticCode.standard [T, T, T] = some [some .Phe] ∧
    translateDNA GeneticCode.standard [T, T, A] = some [some .Leu] := by decide

theorem stop_gain_so (strand : Strand) : Realizes (model strand T G G A) .stopGained := by
  cases strand <;> decide
theorem stop_loss_so (strand : Strand) : Realizes (model strand T G A G) .stopLost := by
  cases strand <;> decide
theorem stop_retained_so (strand : Strand) : Realizes (model strand T A A G) .stopRetainedVariant := by
  cases strand <;> decide
theorem missense_so (strand : Strand) : Realizes (model strand T T T A) .missenseVariant := by
  cases strand <;> decide
theorem stop_gain_not_missense (strand : Strand) : ¬ Realizes (model strand T G G A) .missenseVariant := by
  cases strand <;> decide
theorem stop_retained_synonymous_so (strand : Strand) :
    Realizes (model strand T A A G) .synonymousVariant :=
  Realizes.stopRetained_is_synonymous _ (stop_retained_so strand)

/-- An unchanged stop elsewhere does not make a synonymous MNV stop-retained. -/
theorem unchanged_stop_not_retained :
    classifySequencesFine GeneticCode.standard [T, C, T, T, A, A] [A, G, T, T, A, A] =
      some .synonymous := by decide

def mixedReference (strand : Strand) : Sequence (genome 6) :=
  reference 6 strand [T, G, G, T, A, A] rfl
def mixedEdit (strand : Strand) : Edit (genome 6) :=
  edit 6 strand 0 6 (by decide) (by decide) [T, G, G, T, A, A] [T, G, A, T, G, G] rfl
def mixedModel (strand : Strand) : FeatureModel :=
  .variant (transcript 6 (by decide) strand) (coding 6 (by decide) (by decide))
    (mixedReference strand) (mixedEdit strand)

theorem mixed_stop_peptides :
    translateDNA GeneticCode.standard [T, G, G, T, A, A] = some [some .Trp, none] ∧
    translateDNA GeneticCode.standard [T, G, A, T, G, G] = some [none, some .Trp] := by decide
theorem mixed_stop_effect (strand : Strand) :
    classifyCodingEffectFine (transcript 6 (by decide) strand) (coding 6 (by decide) (by decide))
      (mixedReference strand) (mixedEdit strand) = some .stopChanged := by
  cases strand <;> decide
theorem mixed_stop_so (strand : Strand) :
    Realizes (mixedModel strand) .stopGained ∧ Realizes (mixedModel strand) .stopLost := by
  cases strand <;> decide

def insertion (strand : Strand) (alt : List Base) : Edit (genome 3) :=
  edit 3 strand 1 1 (by decide) (by decide) [] alt rfl
def insertionModel (strand : Strand) (alt : List Base) : FeatureModel :=
  .variant (transcript 3 (by decide) strand) (coding 3 (by decide) (by decide))
    (codonReference strand T T T) (insertion strand alt)

theorem frameshift_so (strand : Strand) :
    Realizes (insertionModel strand [A]) .frameshiftVariant := by
  cases strand <;> decide
theorem inframe_so (strand : Strand) :
    Realizes (insertionModel strand [A, A, A]) .inframeIndel := by
  cases strand <;> decide

end Genome.Examples.StopEffects
