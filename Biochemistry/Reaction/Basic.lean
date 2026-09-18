import Biochemistry.Composition
import Mathlib.Algebra.Ring.Int.Defs

/-!
# Integer stoichiometry

A reaction keeps reactant and product multiplicities separately. Species are
identities, independent of their chemical compositions. Coefficients are exact
nonnegative integers; rational stoichiometry can be encoded after clearing
denominators. A species can occur on both sides, so catalysts are not discarded.

Zero coefficients and the empty reaction are allowed. Reversing a reaction is
an algebraic operation and makes no assertion about physical reversibility.
-/

namespace Biochemistry

/-- A directed reaction over a caller-supplied species type. -/
@[ext] structure Reaction (Species : Type*) where
  reactants : Species → Nat
  products : Species → Nat

namespace Reaction

variable {Species : Type*}

/-- Product minus reactant multiplicity, the signed stoichiometric coefficient. -/
def net (r : Reaction Species) (s : Species) : Int :=
  (r.products s : Int) - (r.reactants s : Int)

/-- Exchange reactants and products without asserting thermodynamic feasibility. -/
def reverse (r : Reaction Species) : Reaction Species :=
  ⟨r.products, r.reactants⟩

/-- Multiply every multiplicity by `n`. Scaling by zero gives an empty reaction. -/
def scale (r : Reaction Species) (n : Nat) : Reaction Species :=
  ⟨fun s => n * r.reactants s, fun s => n * r.products s⟩

/-- Combine two equations by adding coefficients on each side. A participant
appearing on both sides is retained; cancellation is visible through `net`. -/
def add (r q : Reaction Species) : Reaction Species :=
  ⟨fun s => r.reactants s + q.reactants s, fun s => r.products s + q.products s⟩

/-- Combining equations adds their signed stoichiometric coefficients. -/
@[simp] theorem net_add (r q : Reaction Species) (s : Species) :
    (r.add q).net s = r.net s + q.net s := by
  simp only [net, add, Nat.cast_add, add_sub_add_comm]

theorem add_comm (r q : Reaction Species) : r.add q = q.add r := by
  ext s <;> simp [add, Nat.add_comm]

theorem add_assoc (r q t : Reaction Species) : (r.add q).add t = r.add (q.add t) := by
  ext s <;> simp [add, Nat.add_assoc]

@[simp] theorem reverse_reverse (r : Reaction Species) : r.reverse.reverse = r := rfl

@[simp] theorem net_reverse (r : Reaction Species) (s : Species) :
    r.reverse.net s = -r.net s := by
  simp [net, reverse]

@[simp] theorem net_scale (r : Reaction Species) (n : Nat) (s : Species) :
    (r.scale n).net s = (n : Int) * r.net s := by
  simp [net, scale, mul_sub]

@[simp] theorem scale_one (r : Reaction Species) : r.scale 1 = r := by
  cases r
  simp [scale]

@[simp] theorem scale_scale (r : Reaction Species) (m n : Nat) :
    (r.scale m).scale n = r.scale (n * m) := by
  simp [scale, Nat.mul_assoc]

@[simp] theorem reverse_scale (r : Reaction Species) (n : Nat) :
    (r.scale n).reverse = r.reverse.scale n := rfl

end Reaction
end Biochemistry
