import Biochemistry.Reaction.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Atom and charge conservation

Balance is relative to a supplied exact composition for every species, over
finite species and element types. It certifies conservation of those elements
and electric charge, not thermodynamic feasibility, reaction direction, rate,
or correctness of the supplied formulas. Missing composition data must not be
represented as a zero formula. The empty reaction is balanced intentionally.
-/

namespace Biochemistry.Reaction

variable {Species Element : Type*} [Fintype Species]

/-- Total atoms of one element on one side of a reaction. -/
def atomTotal (composition : Species → Composition Element)
    (side : Species → Nat) (e : Element) : Nat :=
  ∑ s, side s * (composition s).atoms e

/-- Total signed electric charge on one side of a reaction. -/
def chargeTotal (composition : Species → Composition Element)
    (side : Species → Nat) : Int :=
  ∑ s, (side s : Int) * (composition s).charge

/-- Every represented element has the same atom count on both sides. -/
def AtomBalanced (r : Reaction Species) (composition : Species → Composition Element) : Prop :=
  ∀ e, atomTotal composition r.reactants e = atomTotal composition r.products e

/-- Electric charge is conserved independently of atom counts. -/
def ChargeBalanced (r : Reaction Species) (composition : Species → Composition Element) : Prop :=
  chargeTotal composition r.reactants = chargeTotal composition r.products

/-- Atom counts and electric charge are both conserved. -/
def Balanced (r : Reaction Species) (composition : Species → Composition Element) : Prop :=
  r.AtomBalanced composition ∧ r.ChargeBalanced composition

instance [Fintype Element] (r : Reaction Species) (composition : Species → Composition Element) :
    Decidable (r.AtomBalanced composition) :=
  inferInstanceAs (Decidable (∀ e,
    atomTotal composition r.reactants e = atomTotal composition r.products e))

instance (r : Reaction Species) (composition : Species → Composition Element) :
    Decidable (r.ChargeBalanced composition) :=
  inferInstanceAs (Decidable
    (chargeTotal composition r.reactants = chargeTotal composition r.products))

instance [Fintype Element] (r : Reaction Species) (composition : Species → Composition Element) :
    Decidable (r.Balanced composition) :=
  inferInstanceAs (Decidable (r.AtomBalanced composition ∧ r.ChargeBalanced composition))

/-- A finite executable check of all element totals and the charge total. -/
def checkBalance [Fintype Element] (r : Reaction Species)
    (composition : Species → Composition Element) : Bool :=
  decide (∀ e, atomTotal composition r.reactants e = atomTotal composition r.products e) &&
  decide (chargeTotal composition r.reactants = chargeTotal composition r.products)

/-- The executable check accepts exactly the reactions satisfying conservation. -/
@[simp] theorem checkBalance_eq_true [Fintype Element] (r : Reaction Species)
    (composition : Species → Composition Element) :
    r.checkBalance composition = true ↔ r.Balanced composition := by
  simp [checkBalance, Balanced, AtomBalanced, ChargeBalanced]

@[simp] theorem balanced_reverse_iff (r : Reaction Species)
    (composition : Species → Composition Element) :
    r.reverse.Balanced composition ↔ r.Balanced composition := by
  simp only [Balanced, AtomBalanced, ChargeBalanced, reverse]
  constructor <;> rintro ⟨ha, hc⟩
  · exact ⟨fun e => (ha e).symm, hc.symm⟩
  · exact ⟨fun e => (ha e).symm, hc.symm⟩

theorem atomTotal_scale (composition : Species → Composition Element)
    (side : Species → Nat) (n : Nat) (e : Element) :
    atomTotal composition (fun s => n * side s) e = n * atomTotal composition side e := by
  simp only [atomTotal, Nat.mul_assoc, Finset.mul_sum]

theorem chargeTotal_scale (composition : Species → Composition Element)
    (side : Species → Nat) (n : Nat) :
    chargeTotal composition (fun s => n * side s) = (n : Int) * chargeTotal composition side := by
  simp only [chargeTotal, Nat.cast_mul, mul_assoc, Finset.mul_sum]

theorem atomTotal_add (composition : Species → Composition Element)
    (left right : Species → Nat) (e : Element) :
    atomTotal composition (fun s => left s + right s) e =
      atomTotal composition left e + atomTotal composition right e := by
  simp [atomTotal, Nat.add_mul, Finset.sum_add_distrib]

theorem chargeTotal_add (composition : Species → Composition Element)
    (left right : Species → Nat) :
    chargeTotal composition (fun s => left s + right s) =
      chargeTotal composition left + chargeTotal composition right := by
  simp [chargeTotal, add_mul, Finset.sum_add_distrib]

/-- The combination of two balanced equations is balanced under the same
composition assignment, without requiring cancellation of intermediates. -/
theorem Balanced.add {r q : Reaction Species} {composition : Species → Composition Element}
    (hr : r.Balanced composition) (hq : q.Balanced composition) :
    (r.add q).Balanced composition := by
  rcases hr with ⟨hra, hrc⟩
  rcases hq with ⟨hqa, hqc⟩
  constructor
  · intro e
    change atomTotal composition (fun s => r.reactants s + q.reactants s) e =
      atomTotal composition (fun s => r.products s + q.products s) e
    rw [atomTotal_add, atomTotal_add, hra e, hqa e]
  · change chargeTotal composition (fun s => r.reactants s + q.reactants s) =
      chargeTotal composition (fun s => r.products s + q.products s)
    rw [chargeTotal_add, chargeTotal_add, hrc, hqc]

/-- Multiplying coefficients preserves conservation, including the zero multiplier. -/
theorem Balanced.scale {r : Reaction Species} {composition : Species → Composition Element}
    (h : r.Balanced composition) (n : Nat) : (r.scale n).Balanced composition := by
  rcases h with ⟨ha, hc⟩
  constructor
  · intro e
    change atomTotal composition (fun s => n * r.reactants s) e =
      atomTotal composition (fun s => n * r.products s) e
    rw [atomTotal_scale, atomTotal_scale]
    exact congrArg (n * ·) (ha e)
  · change chargeTotal composition (fun s => n * r.reactants s) =
      chargeTotal composition (fun s => n * r.products s)
    rw [chargeTotal_scale, chargeTotal_scale]
    exact congrArg ((n : Int) * ·) hc

/-- Scaling by zero is balanced even when the original reaction is not. -/
@[simp] theorem balanced_scale_zero (r : Reaction Species)
    (composition : Species → Composition Element) :
    (r.scale 0).Balanced composition := by
  constructor <;> simp [AtomBalanced, ChargeBalanced, scale, atomTotal, chargeTotal]

/-- Positive scaling neither creates nor destroys conservation. -/
theorem balanced_scale_iff (r : Reaction Species)
    (composition : Species → Composition Element) (n : Nat) (hn : 0 < n) :
    (r.scale n).Balanced composition ↔ r.Balanced composition := by
  constructor
  · rintro ⟨ha, hc⟩
    constructor
    · intro e
      have h := ha e
      simp only [scale, atomTotal_scale] at h
      exact Nat.eq_of_mul_eq_mul_left hn h
    · change chargeTotal composition r.reactants = chargeTotal composition r.products
      change chargeTotal composition (fun s => n * r.reactants s) =
        chargeTotal composition (fun s => n * r.products s) at hc
      rw [chargeTotal_scale, chargeTotal_scale] at hc
      exact mul_left_cancel₀ (by exact_mod_cast Nat.ne_of_gt hn) hc
  · intro h
    exact h.scale n

/-- Signed net stoichiometry reproduces product minus reactant atom totals. -/
theorem net_atom_sum (r : Reaction Species) (composition : Species → Composition Element)
    (e : Element) :
    (∑ s, r.net s * ((composition s).atoms e : Int)) =
      (atomTotal composition r.products e : Int) -
      (atomTotal composition r.reactants e : Int) := by
  simp [net, atomTotal, sub_mul, Finset.sum_sub_distrib]

/-- Signed net stoichiometry reproduces product minus reactant charge totals. -/
theorem net_charge_sum (r : Reaction Species) (composition : Species → Composition Element) :
    (∑ s, r.net s * (composition s).charge) =
      chargeTotal composition r.products - chargeTotal composition r.reactants := by
  simp [net, chargeTotal, sub_mul, Finset.sum_sub_distrib]

/-- Conservation can equivalently be expressed as zero net production of
every element and zero net production of charge. -/
theorem balanced_iff_net (r : Reaction Species) (composition : Species → Composition Element) :
    r.Balanced composition ↔
      (∀ e, (∑ s, r.net s * ((composition s).atoms e : Int)) = 0) ∧
      (∑ s, r.net s * (composition s).charge) = 0 := by
  simp only [Balanced, AtomBalanced, ChargeBalanced, net_atom_sum, net_charge_sum,
    sub_eq_zero, Nat.cast_inj]
  constructor <;> rintro ⟨ha, hc⟩
  · exact ⟨fun e => (ha e).symm, hc.symm⟩
  · exact ⟨fun e => (ha e).symm, hc.symm⟩

end Biochemistry.Reaction
