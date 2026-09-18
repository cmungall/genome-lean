import Genome.Variant.Effect
import Mathlib.Tactic.SplitIfs

/-! A conservative refinement of the existing coding-effect vocabulary.
Stop status is compared at aligned codon positions; translation still retains
all codons. Mixed gain/loss events have their own label. Start-loss inference
requires an initiation model and is deliberately not inferred from position zero.
-/

namespace Genome

/-- Fine outcomes retain a total map to the established coarse outcomes. -/
inductive FineCodingEffect where
  | synonymous | stopRetained | missense | stopGained | stopLost | stopChanged
  | frameshift | inframeIndel
  deriving DecidableEq, Repr

def FineCodingEffect.coarse : FineCodingEffect → CodingEffect
  | .synonymous | .stopRetained => .synonymous
  | .missense | .stopGained | .stopLost | .stopChanged => .aminoAcidChange
  | .frameshift => .frameshift
  | .inframeIndel => .inframeIndel

/-- A sense codon becomes a stop at an aligned translated position. -/
def gainsStop (before after : List (Option AminoAcid)) : Bool :=
  (before.zip after).any fun (b, a) => b.isSome && a.isNone

/-- A stop becomes a sense codon at an aligned translated position. -/
def losesStop (before after : List (Option AminoAcid)) : Bool := gainsStop after before

/-- Some aligned stop codon actually changes its DNA. Merely having an unchanged
stop elsewhere in a synonymous sequence is insufficient. -/
def changesRetainedStop (code : GeneticCode) : List Base → List Base → Bool
  | a :: b :: c :: rest, x :: y :: z :: tail =>
      (decide ([a, b, c] ≠ [x, y, z]) &&
        (code (Codon.ofBases a b c)).isNone && (code (Codon.ofBases x y z)).isNone) ||
      changesRetainedStop code rest tail
  | _, _ => false

/-- Refine equal-length translated changes using stop positions. Coarse indels
and frameshifts keep their labels; they are not compared using truncated zips.
Stop-retained requires both a changed stop codon and unchanged full translation. -/
def classifySequencesFine (code : GeneticCode) (before after : List Base) : Option FineCodingEffect :=
  match classifySequences code before after with
  | none => none
  | some .synonymous =>
      some (if changesRetainedStop code before after then .stopRetained else .synonymous)
  | some .frameshift => some .frameshift
  | some .inframeIndel => some .inframeIndel
  | some .aminoAcidChange =>
      let b := (translateDNA code before).getD []
      let a := (translateDNA code after).getD []
      some (if gainsStop b a then
        if losesStop b a then .stopChanged else .stopGained
      else if losesStop b a then .stopLost else .missense)

/-- Forgetting the refinement exactly recovers the original classifier. -/
theorem classifySequencesFine_coarse (code : GeneticCode) (before after : List Base) :
    (classifySequencesFine code before after).map FineCodingEffect.coarse =
      classifySequences code before after := by
  unfold classifySequencesFine
  cases h : classifySequences code before after with
  | none => rfl
  | some effect =>
      cases effect with
      | synonymous =>
          simp only [Option.map_some]
          split_ifs <;> rfl
      | aminoAcidChange =>
          simp only [Option.map_some]
          split_ifs <;> rfl
      | frameshift => rfl
      | inframeIndel => rfl

def classifyCodingEffectFine (tx : Transcript G Tx) (cds : CDS Tx) (reference : Sequence G)
    (edit : Edit G) (code : GeneticCode := GeneticCode.standard) : Option FineCodingEffect := do
  let (before, after) ← codingChange tx cds reference edit
  classifySequencesFine code before after

theorem classifyCodingEffectFine_coarse (tx : Transcript G Tx) (cds : CDS Tx)
    (reference : Sequence G) (edit : Edit G) (code : GeneticCode) :
    (classifyCodingEffectFine tx cds reference edit code).map FineCodingEffect.coarse =
      classifyCodingEffect tx cds reference edit code := by
  unfold classifyCodingEffectFine classifyCodingEffect
  cases h : codingChange tx cds reference edit with
  | none => rfl
  | some pair => exact classifySequencesFine_coarse code pair.1 pair.2

theorem fine_classification_coarse (tx : Transcript G Tx) (cds : CDS Tx)
    (reference : Sequence G) (edit : Edit G) (code : GeneticCode) (effect : FineCodingEffect)
    (h : classifyCodingEffectFine tx cds reference edit code = some effect) :
    classifyCodingEffect tx cds reference edit code = some effect.coarse := by
  rw [← classifyCodingEffectFine_coarse, h]
  rfl

theorem stopRetained_synonymous (tx : Transcript G Tx) (cds : CDS Tx)
    (reference : Sequence G) (edit : Edit G) (code : GeneticCode)
    (h : classifyCodingEffectFine tx cds reference edit code = some .stopRetained) :
    SynonymousVariant tx cds reference edit code :=
  (classifyCodingEffect_synonymous_iff _ _ _ _ _).mp
    (fine_classification_coarse _ _ _ _ _ _ h)

theorem stopGained_aminoAcidChange (tx : Transcript G Tx) (cds : CDS Tx)
    (reference : Sequence G) (edit : Edit G) (code : GeneticCode)
    (h : classifyCodingEffectFine tx cds reference edit code = some .stopGained) :
    classifyCodingEffect tx cds reference edit code = some .aminoAcidChange :=
  fine_classification_coarse _ _ _ _ _ _ h

theorem stopLost_aminoAcidChange (tx : Transcript G Tx) (cds : CDS Tx)
    (reference : Sequence G) (edit : Edit G) (code : GeneticCode)
    (h : classifyCodingEffectFine tx cds reference edit code = some .stopLost) :
    classifyCodingEffect tx cds reference edit code = some .aminoAcidChange :=
  fine_classification_coarse _ _ _ _ _ _ h

theorem frameshift_not_synonymous (tx : Transcript G Tx) (cds : CDS Tx)
    (reference : Sequence G) (edit : Edit G) (code : GeneticCode)
    (h : classifyCodingEffect tx cds reference edit code = some .frameshift) :
    ¬ SynonymousVariant tx cds reference edit code := by
  intro hs
  have := (classifyCodingEffect_synonymous_iff _ _ _ _ _).mpr hs
  rw [h] at this
  contradiction

end Genome
