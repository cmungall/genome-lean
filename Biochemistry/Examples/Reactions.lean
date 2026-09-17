import Biochemistry.Reaction.Balance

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

example : waterFormation.checkBalance composition = true := by decide
theorem waterFormation_balanced : waterFormation.Balanced composition := by decide
example : waterFormation.net hydrogenGas = -2 := by decide
example : waterFormation.net oxygenGas = -1 := by decide
example : waterFormation.net water = 2 := by decide
example : Reaction.atomTotal composition waterFormation.reactants H = 4 := by decide
example : Reaction.atomTotal composition waterFormation.products O = 2 := by decide

example : waterFormation.reverse.Balanced composition :=
  (Reaction.balanced_reverse_iff waterFormation composition).mpr waterFormation_balanced

example : (waterFormation.scale 3).Balanced composition := waterFormation_balanced.scale 3

/-- H₂ + O₂ → H₂O conserves charge but loses an oxygen atom. -/
def missingWaterCoefficient : Reaction Species where
  reactants := fun | hydrogenGas | oxygenGas => 1 | _ => 0
  products := fun | water => 1 | _ => 0

example : missingWaterCoefficient.ChargeBalanced composition := by decide
example : ¬ missingWaterCoefficient.AtomBalanced composition := by decide
example : missingWaterCoefficient.checkBalance composition = false := by decide
example : (missingWaterCoefficient.scale 2).checkBalance composition = false := by decide

/-- Zero scaling intentionally erases an imbalance; cancellation requires a
strictly positive multiplier in `balanced_scale_iff`. -/
example : (missingWaterCoefficient.scale 0).checkBalance composition = true := by decide

/-- H → H⁺ has matching atoms but omits the electron needed to conserve charge. -/
def missingElectron : Reaction Species where
  reactants := fun | hydrogenAtom => 1 | _ => 0
  products := fun | proton => 1 | _ => 0

example : missingElectron.AtomBalanced composition := by decide
example : ¬ missingElectron.ChargeBalanced composition := by decide
example : missingElectron.checkBalance composition = false := by decide

/-- H → H⁺ + e⁻ conserves both atoms and charge. -/
def ionization : Reaction Species where
  reactants := fun | hydrogenAtom => 1 | _ => 0
  products := fun | proton | electron => 1 | _ => 0

example : ionization.checkBalance composition = true := by decide
example : ionization.Balanced composition := by decide
example : Reaction.chargeTotal composition ionization.products = 0 := by decide

/-- Identical formulas do not collapse species identity. -/
example : composition ethanol = composition dimethylEther := rfl
example : ethanol ≠ dimethylEther := by decide

/-- Participation on both sides is retained even when the net coefficient is zero. -/
def unchangedParticipant : Reaction Species where
  reactants := fun | water => 1 | _ => 0
  products := fun | water => 1 | _ => 0

example : unchangedParticipant.reactants water = 1 := by decide
example : unchangedParticipant.products water = 1 := by decide
example : unchangedParticipant.net water = 0 := by decide
example : unchangedParticipant.Balanced composition := by decide

end Biochemistry.Examples.Reactions
