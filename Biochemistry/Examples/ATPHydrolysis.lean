import Biochemistry.Reaction.Balance
import Mathlib.Tactic.DeriveFintype

/-!
# ATP hydrolysis with explicit protonation states

The equation is ATP(4-) + H2O -> ADP(3-) + HPO4(2-) + H+.
The stoichiometry and molecular formulas follow RHEA:13066:
https://www.rhea-db.org/rhea/13066

Composition sources (accessed 2026-09-16):
* ATP(4-), C10H12N5O13P3, charge -4: https://www.ebi.ac.uk/chebi/CHEBI:30616
* Water, H2O, charge 0: https://www.ebi.ac.uk/chebi/CHEBI:15377
* ADP(3-), C10H12N5O10P2, charge -3: https://www.ebi.ac.uk/chebi/CHEBI:456216
* Hydrogenphosphate, HPO4, charge -2: https://www.ebi.ac.uk/chebi/CHEBI:43474
* Hydron, H, charge +1: https://www.ebi.ac.uk/chebi/CHEBI:15378

`proton` denotes the H+ participant without distinguishing hydrogen isotopes.
The finite element type contains every element occurring in these formulas.
These results concern elemental and charge balance for the stated species.
-/

namespace Biochemistry.Examples.ATPHydrolysis

/-- All elements present in the five participants. -/
inductive Element where
  | C | H | N | O | P
  deriving DecidableEq, Repr, Fintype

/-- Species with the fixed protonation states documented above. -/
inductive Species where
  | atp | water | adp | phosphate | proton
  deriving DecidableEq, Repr, Fintype

/-- Explicit molecular formulas and integer charges from ChEBI. -/
def composition : Species → Composition Element
  | .atp =>
      { atoms := fun | .C => 10 | .H => 12 | .N => 5 | .O => 13 | .P => 3
        charge := -4 }
  | .water =>
      { atoms := fun | .H => 2 | .O => 1 | _ => 0
        charge := 0 }
  | .adp =>
      { atoms := fun | .C => 10 | .H => 12 | .N => 5 | .O => 10 | .P => 2
        charge := -3 }
  | .phosphate =>
      { atoms := fun | .H => 1 | .O => 4 | .P => 1 | _ => 0
        charge := -2 }
  | .proton =>
      { atoms := fun | .H => 1 | _ => 0
        charge := 1 }

/-- ATP(4-) + H2O -> ADP(3-) + HPO4(2-) + H+. -/
def hydrolysis : Reaction Species where
  reactants := fun | .atp | .water => 1 | _ => 0
  products := fun | .adp | .phosphate | .proton => 1 | _ => 0

theorem accepts_hydrolysis : hydrolysis.checkBalance composition = true := by decide

theorem hydrolysis_balanced : hydrolysis.Balanced composition :=
  (Reaction.checkBalance_eq_true hydrolysis composition).mp accepts_hydrolysis

/-- Negative coefficients mean consumption; positive coefficients mean production. -/
theorem hydrolysis_net : hydrolysis.net =
    (fun | .atp | .water => (-1 : Int) | .adp | .phosphate | .proton => 1) := by
  funext s
  cases s <;> rfl

theorem hydrolysis_charge_totals :
    Reaction.chargeTotal composition hydrolysis.reactants = -4 ∧
      Reaction.chargeTotal composition hydrolysis.products = -4 := by decide

/-- Products minus reactants, using signed arithmetic to retain deficits. -/
def atomResidual (r : Reaction Species) (e : Element) : Int :=
  (Reaction.atomTotal composition r.products e : Int) -
    (Reaction.atomTotal composition r.reactants e : Int)

/-- Products minus reactants for total charge. -/
def chargeResidual (r : Reaction Species) : Int :=
  Reaction.chargeTotal composition r.products - Reaction.chargeTotal composition r.reactants

/-- Omitting the water reactant introduces surplus hydrogen and oxygen. -/
def missingWater : Reaction Species :=
  { hydrolysis with reactants := fun | .atp => 1 | _ => 0 }

theorem rejects_missing_water : missingWater.checkBalance composition = false := by decide

theorem missing_water_unbalanced : ¬ missingWater.Balanced composition := by decide

theorem missing_water_hydrogen_residual : atomResidual missingWater .H = 2 := by decide

theorem missing_water_oxygen_residual : atomResidual missingWater .O = 1 := by decide

/-- Charge alone cannot detect the missing neutral water molecule. -/
theorem missing_water_charge_residual : chargeResidual missingWater = 0 := by decide

/-- Omitting the H+ product introduces a hydrogen deficit and a charge deficit. -/
def missingProton : Reaction Species :=
  { hydrolysis with products := fun | .adp | .phosphate => 1 | _ => 0 }

theorem rejects_missing_proton : missingProton.checkBalance composition = false := by decide

theorem missing_proton_unbalanced : ¬ missingProton.Balanced composition := by decide

theorem missing_proton_hydrogen_residual : atomResidual missingProton .H = -1 := by decide

theorem missing_proton_charge_residual : chargeResidual missingProton = -1 := by decide

end Biochemistry.Examples.ATPHydrolysis
