import Biochemistry.Examples.Reactions
import Biochemistry.Reaction.Partial

/-!
# Combining equations and preserving unknown metadata

The formal hydrogen dissociation and ionization equations below demonstrate
stoichiometric combination, not a claim about a mechanism or reaction conditions.
Neutral hydrogen is produced in one step and consumed in the other. Addition
retains it on both sides while its net coefficient cancels.
-/

namespace Biochemistry.Examples.Combination

open Reactions

/-- H₂ → 2 H, expressed over the existing example species and compositions. -/
def dissociation : Reaction Species where
  reactants := fun | .hydrogenGas => 1 | _ => 0
  products := fun | .hydrogenAtom => 2 | _ => 0

theorem dissociation_balanced : dissociation.Balanced composition := by decide

theorem ionization_balanced : ionization.Balanced composition := by decide

/-- Combine H₂ → 2 H with twice H → H⁺ + e⁻. -/
def ionizationPathway : Reaction Species := dissociation.add (ionization.scale 2)

theorem ionizationPathway_balanced : ionizationPathway.Balanced composition :=
  dissociation_balanced.add (ionization_balanced.scale 2)

/-- The expected combined sides are stated independently of `Reaction.add`. -/
theorem ionizationPathway_reactants : ionizationPathway.reactants =
    (fun | .hydrogenGas => 1 | .hydrogenAtom => 2 | _ => 0) := by
  funext s
  cases s <;> rfl

theorem ionizationPathway_products : ionizationPathway.products =
    (fun | .hydrogenAtom | .proton | .electron => 2 | _ => 0) := by
  funext s
  cases s <;> rfl

/-- The overall net equation is H₂ → 2 H⁺ + 2 e⁻. -/
theorem ionizationPathway_net : ionizationPathway.net =
    (fun | .hydrogenGas => (-1 : Int) | .proton | .electron => 2 | _ => 0) := by
  funext s
  cases s <;> rfl

theorem ionizationPathway_accepted : ionizationPathway.checkBalance composition = true := by decide

/-- One missing composition, with every other species retaining its exact metadata. -/
def metadataExcept (missing : Species) : PartialComposition Species Element :=
  fun s => if s = missing then none else some (composition s)

theorem metadataExcept_extends (missing : Species) :
    (metadataExcept missing).Extends composition := by
  intro s c entry
  by_cases same : s = missing
  · simp [metadataExcept, same] at entry
  · simpa [metadataExcept, same] using entry

theorem total_metadata_balanced :
    waterFormation.checkPartialBalance (fun s => some (composition s)) = .balanced := by decide

theorem total_metadata_unbalanced :
    missingWaterCoefficient.checkPartialBalance (fun s => some (composition s)) = .unbalanced := by
  decide

/-- A missing product composition makes even a known balanced equation unknown. -/
theorem unknown_product :
    waterFormation.checkPartialBalance (metadataExcept .water) = .unknown := by decide

/-- The same coverage requirement applies independently to reactants. -/
theorem unknown_reactant :
    waterFormation.checkPartialBalance (metadataExcept .hydrogenGas) = .unknown := by decide

/-- A missing electron composition includes its unknown charge, not just atom counts. -/
theorem unknown_electron :
    ionization.checkPartialBalance (metadataExcept .electron) = .unknown := by decide

theorem unchanged_participant_has_zero_net : unchangedParticipant.net .water = 0 := by decide

/-- Presence on either side counts, including an intermediate with zero net. -/
theorem participants_include_products_and_cancelled_intermediates :
    waterFormation.Participates .hydrogenGas ∧
    waterFormation.Participates .water ∧
    ionizationPathway.Participates .hydrogenAtom ∧
    ¬ waterFormation.Participates .ethanol := by decide

/-- Coverage ignores absent species but still requires cancelled intermediates. -/
theorem metadata_coverage_distinguishes_absence_from_cancellation :
    waterFormation.KnownParticipants (metadataExcept .ethanol) ∧
    ¬ ionizationPathway.KnownParticipants (metadataExcept .hydrogenAtom) := by decide

/-- Zero net coefficient does not excuse missing metadata for a participant. -/
theorem unknown_unchanged_participant :
    unchangedParticipant.checkPartialBalance (metadataExcept .water) = .unknown := by decide

/-- Intermediates retained on both sides must also have known metadata. -/
theorem unknown_pathway_intermediate :
    ionizationPathway.checkPartialBalance (metadataExcept .hydrogenAtom) = .unknown := by decide

/-- Missing metadata for an absent species is irrelevant to acceptance. -/
theorem absent_unknown_balanced :
    waterFormation.checkPartialBalance (metadataExcept .ethanol) = .balanced := by decide

/-- Missing metadata for an absent species does not hide a genuine imbalance. -/
theorem absent_unknown_unbalanced :
    missingWaterCoefficient.checkPartialBalance (metadataExcept .ethanol) = .unbalanced := by decide

/-- Unknown takes precedence when a participant is missing even in a negative fixture. -/
theorem participant_unknown_in_unbalanced_fixture :
    missingWaterCoefficient.checkPartialBalance (metadataExcept .water) = .unknown := by decide

/-- The empty equation has no metadata obligations. -/
theorem empty_unknown_metadata_balanced :
    (waterFormation.scale 0).checkPartialBalance (fun _ => (none : Option (Composition Element))) =
      .balanced := by decide

/-- A three-valued acceptance gives the ordinary conservation proposition for
the original compatible formulas, even with an absent species left unknown. -/
theorem partial_acceptance_is_sound : waterFormation.Balanced composition :=
  waterFormation.checkPartialBalance_balanced_sound (metadataExcept .ethanol) composition
    (metadataExcept_extends .ethanol) absent_unknown_balanced

end Biochemistry.Examples.Combination
