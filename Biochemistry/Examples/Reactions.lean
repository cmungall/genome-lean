import Biochemistry.Reaction.Balance
import Mathlib.Tactic.DeriveFintype

/-!
# Small conservation examples

Water formation exercises integer multiplicities and atom conservation.
Hydrogen ionization exercises signed charge and a species (the electron) with
no atoms. Equal formulas do not identify distinct molecular species. These
examples assert stoichiometric conservation only, not reaction feasibility.
-/

namespace Biochemistry.Examples.Reactions

inductive Element where
  | H | C | O
  deriving DecidableEq, Repr, Fintype

inductive Species where
  | hydrogenGas | oxygenGas | water | hydrogenAtom | proton | electron
  | ethanol | dimethylEther
  deriving DecidableEq, Repr, Fintype

open Element Species

/-- Exact formulas; both ethanol and dimethyl ether have composition C₂H₆O. -/
def composition : Species → Composition Element
  | hydrogenGas => ⟨fun | H => 2 | _ => 0, 0⟩
  | oxygenGas => ⟨fun | O => 2 | _ => 0, 0⟩
  | water => ⟨fun | H => 2 | O => 1 | C => 0, 0⟩
  | hydrogenAtom => ⟨fun | H => 1 | _ => 0, 0⟩
  | proton => ⟨fun | H => 1 | _ => 0, 1⟩
  | electron => ⟨fun _ => 0, -1⟩
  | ethanol | dimethylEther => ⟨fun | H => 6 | C => 2 | O => 1, 0⟩

/-- 2 H₂ + O₂ → 2 H₂O. -/
def waterFormation : Reaction Species where
  reactants := fun | hydrogenGas => 2 | oxygenGas => 1 | _ => 0
  products := fun | water => 2 | _ => 0

theorem waterFormation_accepted : waterFormation.checkBalance composition = true := by decide
theorem waterFormation_balanced : waterFormation.Balanced composition := by decide
theorem waterFormation_net_hydrogen : waterFormation.net hydrogenGas = -2 := by decide
theorem waterFormation_net_oxygen : waterFormation.net oxygenGas = -1 := by decide
theorem waterFormation_net_water : waterFormation.net water = 2 := by decide
theorem waterFormation_reactant_hydrogen : Reaction.atomTotal composition waterFormation.reactants H = 4 := by decide
theorem waterFormation_product_oxygen : Reaction.atomTotal composition waterFormation.products O = 2 := by decide

theorem waterFormation_reverse_balanced : waterFormation.reverse.Balanced composition :=
  (Reaction.balanced_reverse_iff waterFormation composition).mpr waterFormation_balanced

theorem waterFormation_scaled_balanced : (waterFormation.scale 3).Balanced composition := waterFormation_balanced.scale 3

/-- H₂ + O₂ → H₂O conserves charge but loses an oxygen atom. -/
def missingWaterCoefficient : Reaction Species where
  reactants := fun | hydrogenGas | oxygenGas => 1 | _ => 0
  products := fun | water => 1 | _ => 0

theorem missingWaterCoefficient_charge_balanced : missingWaterCoefficient.ChargeBalanced composition := by decide
theorem missingWaterCoefficient_atoms_unbalanced : ¬ missingWaterCoefficient.AtomBalanced composition := by decide
theorem missingWaterCoefficient_rejected : missingWaterCoefficient.checkBalance composition = false := by decide
theorem missingWaterCoefficient_scaled_rejected : (missingWaterCoefficient.scale 2).checkBalance composition = false := by decide

/-- Zero scaling intentionally erases an imbalance; cancellation requires a
strictly positive multiplier in `balanced_scale_iff`. -/
theorem zero_scaling_erases_imbalance : (missingWaterCoefficient.scale 0).checkBalance composition = true := by decide

/-- H → H⁺ has matching atoms but omits the electron needed to conserve charge. -/
def missingElectron : Reaction Species where
  reactants := fun | hydrogenAtom => 1 | _ => 0
  products := fun | proton => 1 | _ => 0

theorem missingElectron_atoms_balanced : missingElectron.AtomBalanced composition := by decide
theorem missingElectron_charge_unbalanced : ¬ missingElectron.ChargeBalanced composition := by decide
theorem missingElectron_rejected : missingElectron.checkBalance composition = false := by decide

/-- H → H⁺ + e⁻ conserves both atoms and charge. -/
def ionization : Reaction Species where
  reactants := fun | hydrogenAtom => 1 | _ => 0
  products := fun | proton | electron => 1 | _ => 0

theorem ionization_accepted : ionization.checkBalance composition = true := by decide
theorem ionization_balanced : ionization.Balanced composition := by decide
theorem ionization_product_charge_zero : Reaction.chargeTotal composition ionization.products = 0 := by decide

/-- Identical formulas do not collapse species identity. -/
theorem isomers_same_composition : composition ethanol = composition dimethylEther := rfl
theorem isomers_distinct : ethanol ≠ dimethylEther := by decide

/-- Participation on both sides is retained even when the net coefficient is zero. -/
def unchangedParticipant : Reaction Species where
  reactants := fun | water => 1 | _ => 0
  products := fun | water => 1 | _ => 0

theorem unchangedParticipant_reactant : unchangedParticipant.reactants water = 1 := by decide
theorem unchangedParticipant_product : unchangedParticipant.products water = 1 := by decide
theorem unchangedParticipant_net_zero : unchangedParticipant.net water = 0 := by decide
theorem unchangedParticipant_balanced : unchangedParticipant.Balanced composition := by decide

end Biochemistry.Examples.Reactions
