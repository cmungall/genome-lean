import Mathlib.Tactic

/-!
# Pedigrees as genetic parentage graphs

A `Pedigree` records, for each individual of a caller-supplied type, an optional egg
parent and an optional sperm parent, together with a `generation` function that
strictly increases from parent to child. That witness rules out cycles by
construction and is decidable over a finite individual type.

Design choices for generality: unknown parents are `none`; the egg and sperm parent
may be the same individual, so selfing pedigrees are representable; nothing refers
to sex. Multiple-birth data is optional (`Kinship.MultipleBirth`).

The GA4GH Pedigree Standard v1 draft and the KIN ontology v1 draft are the source of
requirements; `Kinship.KIN` interprets KIN terms over the relations derived here.
-/

namespace Kinship

/-- A genetic pedigree over individuals `Ind`. `birth` and `zygote` label multiple-birth
events and zygotes; `none` means unknown or not recorded. A shared zygote forces a shared
birth and identical genetic parents. A shared birth forces neither, because embryo
transfer can produce multiple-birth siblings with different genetic parents. -/
structure Pedigree (Ind : Type*) where
  eggParent : Ind → Option Ind
  spermParent : Ind → Option Ind
  generation : Ind → Nat
  birth : Ind → Option Nat
  zygote : Ind → Option Nat
  eggParent_generation : ∀ c p, eggParent c = some p → generation p < generation c
  spermParent_generation : ∀ c p, spermParent c = some p → generation p < generation c
  zygote_birth : ∀ a b, zygote a ≠ none → zygote a = zygote b →
    birth a = birth b ∧ birth a ≠ none
  zygote_parents : ∀ a b, zygote a ≠ none → zygote a = zygote b →
    eggParent a = eggParent b ∧ spermParent a = spermParent b

namespace Pedigree

variable {Ind : Type*} (P : Pedigree Ind)

/-- `p` contributed the egg from which `c` developed. -/
def EggParentOf (p c : Ind) : Prop := P.eggParent c = some p

/-- `p` contributed the sperm from which `c` developed. -/
def SpermParentOf (p c : Ind) : Prop := P.spermParent c = some p

/-- `p` is a genetic parent of `c`, in either role. -/
def ParentOf (p c : Ind) : Prop := P.EggParentOf p c ∨ P.SpermParentOf p c

/-- The converse of `ParentOf`, in the subject-to-object order used by KIN. -/
def ChildOf (c p : Ind) : Prop := P.ParentOf p c

/-- An individual with no recorded parent. -/
def Founder (x : Ind) : Prop := P.eggParent x = none ∧ P.spermParent x = none

section
variable [DecidableEq Ind]

instance (p c : Ind) : Decidable (P.EggParentOf p c) := inferInstanceAs (Decidable (_ = _))
instance (p c : Ind) : Decidable (P.SpermParentOf p c) := inferInstanceAs (Decidable (_ = _))
instance (p c : Ind) : Decidable (P.ParentOf p c) := inferInstanceAs (Decidable (_ ∨ _))
instance (c p : Ind) : Decidable (P.ChildOf c p) := inferInstanceAs (Decidable (P.ParentOf p c))
instance (x : Ind) : Decidable (P.Founder x) := inferInstanceAs (Decidable (_ ∧ _))

end

/-- Each individual has at most one egg parent. -/
theorem eggParentOf_unique {p q c : Ind} (hp : P.EggParentOf p c) (hq : P.EggParentOf q c) :
    p = q := by
  unfold EggParentOf at hp hq
  rw [hp] at hq
  exact Option.some.inj hq

/-- Each individual has at most one sperm parent. -/
theorem spermParentOf_unique {p q c : Ind} (hp : P.SpermParentOf p c)
    (hq : P.SpermParentOf q c) : p = q := by
  unfold SpermParentOf at hp hq
  rw [hp] at hq
  exact Option.some.inj hq

theorem parentOf_generation_lt {p c : Ind} (h : P.ParentOf p c) :
    P.generation p < P.generation c := by
  rcases h with h | h
  · exact P.eggParent_generation c p h
  · exact P.spermParent_generation c p h

theorem parentOf_irrefl (x : Ind) : ¬ P.ParentOf x x :=
  fun h => lt_irrefl _ (P.parentOf_generation_lt h)

theorem parentOf_asymm {p c : Ind} (h : P.ParentOf p c) : ¬ P.ParentOf c p :=
  fun h' => lt_asymm (P.parentOf_generation_lt h) (P.parentOf_generation_lt h')

theorem founder_not_child {x p : Ind} (hx : P.Founder x) : ¬ P.ParentOf p x := by
  rintro (h | h)
  · simp [EggParentOf, hx.1] at h
  · simp [SpermParentOf, hx.2] at h

end Pedigree
end Kinship
