import Kinship.Pedigree
import Mathlib.Logic.Relation

/-!
# Ancestry

`AncestorOf` is the transitive closure of `ParentOf`. `ancestorSearch` is an executable
fuel-bounded search, written by structural recursion on the fuel because definitions
by well-founded recursion do not reduce under `decide`. `ancestorSearch_iff` proves the
search agrees with the closure once the fuel reaches the descendant's generation, which
gives decidability. `Consanguineous` means two distinct individuals with a common
ancestor-or-self.
-/

namespace Kinship
namespace Pedigree

variable {Ind : Type*} (P : Pedigree Ind)

/-- `a` is a strict ancestor of `c`: a nonempty chain of parent links. -/
def AncestorOf (a c : Ind) : Prop := Relation.TransGen P.ParentOf a c

theorem parentOf_ancestorOf {a c : Ind} (h : P.ParentOf a c) : P.AncestorOf a c :=
  Relation.TransGen.single h

theorem ancestorOf_trans {a b c : Ind} (h₁ : P.AncestorOf a b) (h₂ : P.AncestorOf b c) :
    P.AncestorOf a c :=
  Relation.TransGen.trans h₁ h₂

theorem ancestorOf_generation_lt {a c : Ind} (h : P.AncestorOf a c) :
    P.generation a < P.generation c := by
  induction h with
  | single h => exact P.parentOf_generation_lt h
  | tail _ h ih => exact lt_trans ih (P.parentOf_generation_lt h)

theorem ancestorOf_irrefl (x : Ind) : ¬ P.AncestorOf x x :=
  fun h => lt_irrefl _ (P.ancestorOf_generation_lt h)

theorem ancestorOf_asymm {a c : Ind} (h : P.AncestorOf a c) : ¬ P.AncestorOf c a :=
  fun h' => lt_asymm (P.ancestorOf_generation_lt h) (P.ancestorOf_generation_lt h')

/-- An ancestor is a parent or an ancestor of a parent. -/
theorem ancestorOf_iff_parentOf_or {a c : Ind} :
    P.AncestorOf a c ↔ P.ParentOf a c ∨ ∃ p, P.ParentOf p c ∧ P.AncestorOf a p := by
  constructor
  · intro h
    cases h with
    | single h => exact Or.inl h
    | tail h₁ h₂ => exact Or.inr ⟨_, h₂, h₁⟩
  · rintro (h | ⟨p, hp, ha⟩)
    · exact Relation.TransGen.single h
    · exact Relation.TransGen.tail ha hp

theorem founder_no_ancestor {x a : Ind} (hx : P.Founder x) : ¬ P.AncestorOf a x := by
  intro h
  rcases P.ancestorOf_iff_parentOf_or.mp h with h | ⟨p, hp, _⟩
  · exact P.founder_not_child hx h
  · exact P.founder_not_child hx hp

section
variable [Fintype Ind] [DecidableEq Ind]

/-- Fuel-bounded search for `a` among the ancestors of `c`. Structural recursion on the
fuel lets the kernel evaluate it inside `decide`. -/
def ancestorSearch : Nat → Ind → Ind → Bool
  | 0, _, _ => false
  | n + 1, a, c =>
      decide (P.ParentOf a c) || decide (∃ p, P.ParentOf p c ∧ ancestorSearch n a p = true)

/-- With fuel at least the descendant's generation, the search is exact. -/
theorem ancestorSearch_iff {a : Ind} : ∀ {fuel : Nat} {c : Ind}, P.generation c ≤ fuel →
    (P.ancestorSearch fuel a c = true ↔ P.AncestorOf a c)
  | 0, c, hc => by
      simp only [ancestorSearch, Bool.false_eq_true, false_iff]
      intro h
      have := P.ancestorOf_generation_lt h
      omega
  | n + 1, c, hc => by
      rw [P.ancestorOf_iff_parentOf_or]
      simp only [ancestorSearch, Bool.or_eq_true, decide_eq_true_eq]
      apply or_congr_right
      apply exists_congr
      intro p
      apply and_congr_right
      intro hp
      have hpg := P.parentOf_generation_lt hp
      exact ancestorSearch_iff (by omega)

instance (a c : Ind) : Decidable (P.AncestorOf a c) :=
  decidable_of_iff (P.ancestorSearch (P.generation c) a c = true) (P.ancestorSearch_iff le_rfl)

end

/-- Reflexive closure of `AncestorOf`. -/
def AncestorOrSelf (a c : Ind) : Prop := a = c ∨ P.AncestorOf a c

/-- Distinct individuals sharing a common ancestor-or-self. -/
def Consanguineous (a b : Ind) : Prop :=
  a ≠ b ∧ ∃ x, P.AncestorOrSelf x a ∧ P.AncestorOrSelf x b

section
variable [Fintype Ind] [DecidableEq Ind]

instance (a c : Ind) : Decidable (P.AncestorOrSelf a c) := inferInstanceAs (Decidable (_ ∨ _))
instance (a b : Ind) : Decidable (P.Consanguineous a b) := inferInstanceAs (Decidable (_ ∧ _))

end

theorem ancestorOrSelf_refl (x : Ind) : P.AncestorOrSelf x x := Or.inl rfl

theorem consanguineous_symm {a b : Ind} (h : P.Consanguineous a b) : P.Consanguineous b a :=
  ⟨h.1.symm, let ⟨x, hx⟩ := h.2; ⟨x, hx.2, hx.1⟩⟩

theorem consanguineous_irrefl (x : Ind) : ¬ P.Consanguineous x x := fun h => h.1 rfl

theorem parentOf_consanguineous {p c : Ind} (h : P.ParentOf p c) : P.Consanguineous p c :=
  ⟨fun e => P.parentOf_irrefl c (e ▸ h), p, P.ancestorOrSelf_refl p,
    Or.inr (P.parentOf_ancestorOf h)⟩

theorem ancestorOf_consanguineous {a c : Ind} (h : P.AncestorOf a c) : P.Consanguineous a c :=
  ⟨fun e => P.ancestorOf_irrefl c (e ▸ h), a, P.ancestorOrSelf_refl a, Or.inr h⟩

end Pedigree
end Kinship
