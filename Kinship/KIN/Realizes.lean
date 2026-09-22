import Kinship.MultipleBirth
import Kinship.KIN.Terms

/-!
# KIN interpretation

`Realizes P term a b` maps a KIN term and an ordered pair, subject `a` to object `b`, to
the derived relation. `biologicalRelative` is interpreted as consanguineous or
monozygotic, because monozygotic siblings with unrecorded parents share a genome but no
recorded ancestor. Mother and father are interpreted as egg and sperm parent; the
gestational component of KIN's mother is outside this genetic-only version.

The theorems check the axioms the KIN v1 draft states, inverse pairs, symmetry,
transitivity for distinct individuals, property chains and subproperty edges, against
the model instead of restating them. Divergences are documented in `docs/kinship.md` and
checked as counterexamples in `Kinship.Examples`.
-/

namespace Kinship

variable {Ind : Type*}

def Realizes (P : Pedigree Ind) : KINTerm → Ind → Ind → Prop
  | .biologicalRelative, a, b => P.Consanguineous a b ∨ P.MonozygoticSiblingOf a b
  | .biologicalParent, a, b => P.ParentOf a b
  | .biologicalChild, a, b => P.ChildOf a b
  | .biologicalMother, a, b => P.EggParentOf a b
  | .biologicalFather, a, b => P.SpermParentOf a b
  | .biologicalSibling, a, b => P.SiblingOf a b
  | .fullSibling, a, b => P.FullSiblingOf a b
  | .halfSibling, a, b => P.HalfSiblingOf a b
  | .maternalHalfSibling, a, b => P.MaternalHalfSiblingOf a b
  | .paternalHalfSibling, a, b => P.PaternalHalfSiblingOf a b
  | .multipleBirthSibling, a, b => P.MultipleBirthSiblingOf a b
  | .monozygoticMultipleBirthSibling, a, b => P.MonozygoticSiblingOf a b
  | .polyzygoticMultipleBirthSibling, a, b => P.PolyzygoticSiblingOf a b
  | .biologicalGrandparent, a, b => P.GrandparentOf a b
  | .biologicalMaternalGrandparent, a, b => P.MaternalGrandparentOf a b
  | .biologicalPaternalGrandparent, a, b => P.PaternalGrandparentOf a b
  | .biologicalGrandchild, a, b => P.GrandchildOf a b
  | .biologicalGreatGrandparent, a, b => P.GreatGrandparentOf a b
  | .biologicalMaternalGreatGrandparent, a, b => P.MaternalGreatGrandparentOf a b
  | .biologicalPaternalGreatGrandparent, a, b => P.PaternalGreatGrandparentOf a b
  | .biologicalGreatGrandchild, a, b => P.GreatGrandchildOf a b
  | .biologicalParentalSibling, a, b => P.ParentalSiblingOf a b
  | .biologicalMaternalParentalSibling, a, b => P.MaternalParentalSiblingOf a b
  | .biologicalPaternalParentalSibling, a, b => P.PaternalParentalSiblingOf a b
  | .biologicalNibling, a, b => P.NiblingOf a b
  | .biologicalCousin, a, b => P.CousinOf a b
  | .biologicalMaternalCousin, a, b => P.MaternalCousinOf a b
  | .biologicalPaternalCousin, a, b => P.PaternalCousinOf a b

instance [Fintype Ind] [DecidableEq Ind] (P : Pedigree Ind) (t : KINTerm) (a b : Ind) :
    Decidable (Realizes P t a b) := by
  cases t <;> dsimp only [Realizes] <;> infer_instance

namespace Realizes

variable (P : Pedigree Ind)

/-! ### Inverse pairs declared by KIN v1 -/

theorem parent_child_inverse (a b : Ind) :
    Realizes P .biologicalParent a b ↔ Realizes P .biologicalChild b a := Iff.rfl

theorem grandparent_grandchild_inverse (a b : Ind) :
    Realizes P .biologicalGrandparent a b ↔ Realizes P .biologicalGrandchild b a := Iff.rfl

theorem greatGrandparent_greatGrandchild_inverse (a b : Ind) :
    Realizes P .biologicalGreatGrandparent a b ↔ Realizes P .biologicalGreatGrandchild b a :=
  Iff.rfl

theorem parentalSibling_nibling_inverse (a b : Ind) :
    Realizes P .biologicalParentalSibling a b ↔ Realizes P .biologicalNibling b a := Iff.rfl

/-! ### Symmetry declared by KIN v1 and holding here -/

theorem relative_symm {a b : Ind} (h : Realizes P .biologicalRelative a b) :
    Realizes P .biologicalRelative b a :=
  h.elim (fun h => Or.inl (P.consanguineous_symm h))
    (fun h => Or.inr (P.monozygoticSiblingOf_symm h))
theorem sibling_symm {a b : Ind} (h : Realizes P .biologicalSibling a b) :
    Realizes P .biologicalSibling b a := P.siblingOf_symm h
theorem fullSibling_symm {a b : Ind} (h : Realizes P .fullSibling a b) :
    Realizes P .fullSibling b a := P.fullSiblingOf_symm h
theorem halfSibling_symm {a b : Ind} (h : Realizes P .halfSibling a b) :
    Realizes P .halfSibling b a := P.halfSiblingOf_symm h
theorem maternalHalfSibling_symm {a b : Ind} (h : Realizes P .maternalHalfSibling a b) :
    Realizes P .maternalHalfSibling b a := P.maternalHalfSiblingOf_symm h
theorem paternalHalfSibling_symm {a b : Ind} (h : Realizes P .paternalHalfSibling a b) :
    Realizes P .paternalHalfSibling b a := P.paternalHalfSiblingOf_symm h
theorem multipleBirthSibling_symm {a b : Ind} (h : Realizes P .multipleBirthSibling a b) :
    Realizes P .multipleBirthSibling b a := P.multipleBirthSiblingOf_symm h
theorem monozygotic_symm {a b : Ind} (h : Realizes P .monozygoticMultipleBirthSibling a b) :
    Realizes P .monozygoticMultipleBirthSibling b a := P.monozygoticSiblingOf_symm h
theorem polyzygotic_symm {a b : Ind} (h : Realizes P .polyzygoticMultipleBirthSibling a b) :
    Realizes P .polyzygoticMultipleBirthSibling b a := P.polyzygoticSiblingOf_symm h
theorem cousin_symm {a b : Ind} (h : Realizes P .biologicalCousin a b) :
    Realizes P .biologicalCousin b a := P.cousinOf_symm h

/-! ### Transitivity declared by KIN v1, for distinct individuals -/

theorem fullSibling_trans {a b c : Ind} (hab : Realizes P .fullSibling a b)
    (hbc : Realizes P .fullSibling b c) (hac : a ≠ c) : Realizes P .fullSibling a c :=
  P.fullSiblingOf_trans hab hbc hac
theorem multipleBirthSibling_trans {a b c : Ind} (hab : Realizes P .multipleBirthSibling a b)
    (hbc : Realizes P .multipleBirthSibling b c) (hac : a ≠ c) :
    Realizes P .multipleBirthSibling a c := P.multipleBirthSiblingOf_trans hab hbc hac
theorem monozygotic_trans {a b c : Ind} (hab : Realizes P .monozygoticMultipleBirthSibling a b)
    (hbc : Realizes P .monozygoticMultipleBirthSibling b c) (hac : a ≠ c) :
    Realizes P .monozygoticMultipleBirthSibling a c := P.monozygoticSiblingOf_trans hab hbc hac

/-! ### Property chains declared by KIN v1 -/

theorem grandparent_chain {a b c : Ind} (h₁ : Realizes P .biologicalParent a b)
    (h₂ : Realizes P .biologicalParent b c) : Realizes P .biologicalGrandparent a c :=
  ⟨b, h₁, h₂⟩
theorem maternalGrandparent_chain {a b c : Ind} (h₁ : Realizes P .biologicalParent a b)
    (h₂ : Realizes P .biologicalMother b c) : Realizes P .biologicalMaternalGrandparent a c :=
  ⟨b, h₁, h₂⟩
theorem paternalGrandparent_chain {a b c : Ind} (h₁ : Realizes P .biologicalParent a b)
    (h₂ : Realizes P .biologicalFather b c) : Realizes P .biologicalPaternalGrandparent a c :=
  ⟨b, h₁, h₂⟩
theorem greatGrandparent_chain {a b c : Ind} (h₁ : Realizes P .biologicalGrandparent a b)
    (h₂ : Realizes P .biologicalParent b c) : Realizes P .biologicalGreatGrandparent a c :=
  ⟨b, h₁, h₂⟩
theorem cousin_chain {a p q b : Ind} (h₁ : Realizes P .biologicalChild a p)
    (h₂ : Realizes P .biologicalSibling p q) (h₃ : Realizes P .biologicalParent q b) :
    Realizes P .biologicalCousin a b := ⟨p, q, h₁, h₂, h₃⟩

/-! ### Subproperty edges among interpreted terms -/

theorem parent_of_mother {a b : Ind} (h : Realizes P .biologicalMother a b) :
    Realizes P .biologicalParent a b := Or.inl h
theorem parent_of_father {a b : Ind} (h : Realizes P .biologicalFather a b) :
    Realizes P .biologicalParent a b := Or.inr h
theorem sibling_of_fullSibling {a b : Ind} (h : Realizes P .fullSibling a b) :
    Realizes P .biologicalSibling a b := P.fullSiblingOf_siblingOf h
theorem sibling_of_halfSibling {a b : Ind} (h : Realizes P .halfSibling a b) :
    Realizes P .biologicalSibling a b := h.1
theorem halfSibling_of_maternalHalfSibling {a b : Ind}
    (h : Realizes P .maternalHalfSibling a b) : Realizes P .halfSibling a b :=
  P.maternalHalfSiblingOf_halfSiblingOf h
theorem halfSibling_of_paternalHalfSibling {a b : Ind}
    (h : Realizes P .paternalHalfSibling a b) : Realizes P .halfSibling a b :=
  P.paternalHalfSiblingOf_halfSiblingOf h
theorem multipleBirthSibling_of_monozygotic {a b : Ind}
    (h : Realizes P .monozygoticMultipleBirthSibling a b) :
    Realizes P .multipleBirthSibling a b := P.monozygoticSiblingOf_multipleBirthSiblingOf h
theorem fullSibling_of_monozygotic {a b : Ind}
    (h : Realizes P .monozygoticMultipleBirthSibling a b) (he : P.eggParent a ≠ none)
    (hs : P.spermParent a ≠ none) : Realizes P .fullSibling a b :=
  P.monozygoticSiblingOf_fullSiblingOf h he hs
theorem multipleBirthSibling_of_polyzygotic {a b : Ind}
    (h : Realizes P .polyzygoticMultipleBirthSibling a b) :
    Realizes P .multipleBirthSibling a b := h.1
theorem grandparent_of_maternalGrandparent {a b : Ind}
    (h : Realizes P .biologicalMaternalGrandparent a b) :
    Realizes P .biologicalGrandparent a b := P.maternalGrandparentOf_grandparentOf h
theorem grandparent_of_paternalGrandparent {a b : Ind}
    (h : Realizes P .biologicalPaternalGrandparent a b) :
    Realizes P .biologicalGrandparent a b := P.paternalGrandparentOf_grandparentOf h
theorem greatGrandparent_of_maternalGreatGrandparent {a b : Ind}
    (h : Realizes P .biologicalMaternalGreatGrandparent a b) :
    Realizes P .biologicalGreatGrandparent a b :=
  P.maternalGreatGrandparentOf_greatGrandparentOf h
theorem greatGrandparent_of_paternalGreatGrandparent {a b : Ind}
    (h : Realizes P .biologicalPaternalGreatGrandparent a b) :
    Realizes P .biologicalGreatGrandparent a b :=
  P.paternalGreatGrandparentOf_greatGrandparentOf h
theorem parentalSibling_of_maternalParentalSibling {a b : Ind}
    (h : Realizes P .biologicalMaternalParentalSibling a b) :
    Realizes P .biologicalParentalSibling a b := P.maternalParentalSiblingOf_parentalSiblingOf h
theorem parentalSibling_of_paternalParentalSibling {a b : Ind}
    (h : Realizes P .biologicalPaternalParentalSibling a b) :
    Realizes P .biologicalParentalSibling a b := P.paternalParentalSiblingOf_parentalSiblingOf h
theorem cousin_of_maternalCousin {a b : Ind} (h : Realizes P .biologicalMaternalCousin a b) :
    Realizes P .biologicalCousin a b := P.maternalCousinOf_cousinOf h
theorem cousin_of_paternalCousin {a b : Ind} (h : Realizes P .biologicalPaternalCousin a b) :
    Realizes P .biologicalCousin a b := P.paternalCousinOf_cousinOf h

/-- Every interpreted term except the two birth-event terms implies `biologicalRelative`.
The `a ≠ b` hypothesis matters only for the parental-sibling, nibling and cousin terms,
which are not irreflexive. -/
theorem relative_of {t : KINTerm} (ht₁ : t ≠ .multipleBirthSibling)
    (ht₂ : t ≠ .polyzygoticMultipleBirthSibling) {a b : Ind} (hne : a ≠ b)
    (h : Realizes P t a b) : Realizes P .biologicalRelative a b := by
  cases t <;> simp only [Realizes] at h ⊢
  case biologicalRelative => exact h
  case biologicalParent => exact Or.inl (P.parentOf_consanguineous h)
  case biologicalChild => exact Or.inl (P.consanguineous_symm (P.parentOf_consanguineous h))
  case biologicalMother => exact Or.inl (P.parentOf_consanguineous (Or.inl h))
  case biologicalFather => exact Or.inl (P.parentOf_consanguineous (Or.inr h))
  case biologicalSibling => exact Or.inl (P.siblingOf_consanguineous h)
  case fullSibling => exact Or.inl (P.siblingOf_consanguineous (P.fullSiblingOf_siblingOf h))
  case halfSibling => exact Or.inl (P.siblingOf_consanguineous h.1)
  case maternalHalfSibling =>
    exact Or.inl (P.siblingOf_consanguineous (P.maternalHalfSiblingOf_halfSiblingOf h).1)
  case paternalHalfSibling =>
    exact Or.inl (P.siblingOf_consanguineous (P.paternalHalfSiblingOf_halfSiblingOf h).1)
  case multipleBirthSibling => exact absurd rfl ht₁
  case monozygoticMultipleBirthSibling => exact Or.inr h
  case polyzygoticMultipleBirthSibling => exact absurd rfl ht₂
  case biologicalGrandparent => exact Or.inl (P.grandparentOf_consanguineous h)
  case biologicalMaternalGrandparent =>
    exact Or.inl (P.grandparentOf_consanguineous (P.maternalGrandparentOf_grandparentOf h))
  case biologicalPaternalGrandparent =>
    exact Or.inl (P.grandparentOf_consanguineous (P.paternalGrandparentOf_grandparentOf h))
  case biologicalGrandchild =>
    exact Or.inl (P.consanguineous_symm (P.grandparentOf_consanguineous h))
  case biologicalGreatGrandparent =>
    exact Or.inl (P.ancestorOf_consanguineous (P.greatGrandparentOf_ancestorOf h))
  case biologicalMaternalGreatGrandparent =>
    exact Or.inl (P.ancestorOf_consanguineous
      (P.greatGrandparentOf_ancestorOf (P.maternalGreatGrandparentOf_greatGrandparentOf h)))
  case biologicalPaternalGreatGrandparent =>
    exact Or.inl (P.ancestorOf_consanguineous
      (P.greatGrandparentOf_ancestorOf (P.paternalGreatGrandparentOf_greatGrandparentOf h)))
  case biologicalGreatGrandchild =>
    exact Or.inl (P.consanguineous_symm
      (P.ancestorOf_consanguineous (P.greatGrandparentOf_ancestorOf h)))
  case biologicalParentalSibling => exact Or.inl (P.parentalSiblingOf_consanguineous h hne)
  case biologicalMaternalParentalSibling =>
    exact Or.inl (P.parentalSiblingOf_consanguineous
      (P.maternalParentalSiblingOf_parentalSiblingOf h) hne)
  case biologicalPaternalParentalSibling =>
    exact Or.inl (P.parentalSiblingOf_consanguineous
      (P.paternalParentalSiblingOf_parentalSiblingOf h) hne)
  case biologicalNibling =>
    exact Or.inl (P.consanguineous_symm (P.parentalSiblingOf_consanguineous h hne.symm))
  case biologicalCousin => exact Or.inl (P.cousinOf_consanguineous h hne)
  case biologicalMaternalCousin =>
    exact Or.inl (P.cousinOf_consanguineous (P.maternalCousinOf_cousinOf h) hne)
  case biologicalPaternalCousin =>
    exact Or.inl (P.cousinOf_consanguineous (P.paternalCousinOf_cousinOf h) hne)

end Realizes
end Kinship
