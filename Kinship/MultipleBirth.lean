import Kinship.Relations

/-!
# Multiple births

Relations on the optional `birth` and `zygote` labels. Twins with unknown zygosity are
multiple-birth siblings and neither monozygotic nor polyzygotic. Under this pairwise
reading polyzygotic is not transitive (a monozygotic pair plus a third triplet), and
multiple-birth siblings need not be full siblings (embryo transfer); both are checked
in `Kinship.Examples.Triplets`.
-/

namespace Kinship
namespace Pedigree

variable {Ind : Type*} (P : Pedigree Ind)

/-- Distinct individuals from the same recorded birth event. -/
def MultipleBirthSiblingOf (a b : Ind) : Prop :=
  a ≠ b ∧ P.birth a ≠ none ∧ P.birth a = P.birth b

/-- Distinct individuals from the same recorded zygote. -/
def MonozygoticSiblingOf (a b : Ind) : Prop :=
  a ≠ b ∧ P.zygote a ≠ none ∧ P.zygote a = P.zygote b

/-- Multiple-birth siblings with known, distinct zygotes. -/
def PolyzygoticSiblingOf (a b : Ind) : Prop :=
  P.MultipleBirthSiblingOf a b ∧ P.zygote a ≠ none ∧ P.zygote b ≠ none ∧
    P.zygote a ≠ P.zygote b

section
variable [DecidableEq Ind]

instance (a b : Ind) : Decidable (P.MultipleBirthSiblingOf a b) :=
  inferInstanceAs (Decidable (_ ∧ _))
instance (a b : Ind) : Decidable (P.MonozygoticSiblingOf a b) :=
  inferInstanceAs (Decidable (_ ∧ _))
instance (a b : Ind) : Decidable (P.PolyzygoticSiblingOf a b) :=
  inferInstanceAs (Decidable (_ ∧ _))

end

theorem multipleBirthSiblingOf_symm {a b : Ind} (h : P.MultipleBirthSiblingOf a b) :
    P.MultipleBirthSiblingOf b a :=
  ⟨h.1.symm, by rw [← h.2.2]; exact h.2.1, h.2.2.symm⟩

/-- Transitivity for distinct individuals. -/
theorem multipleBirthSiblingOf_trans {a b c : Ind} (hab : P.MultipleBirthSiblingOf a b)
    (hbc : P.MultipleBirthSiblingOf b c) (hac : a ≠ c) : P.MultipleBirthSiblingOf a c :=
  ⟨hac, hab.2.1, hab.2.2.trans hbc.2.2⟩

theorem monozygoticSiblingOf_symm {a b : Ind} (h : P.MonozygoticSiblingOf a b) :
    P.MonozygoticSiblingOf b a :=
  ⟨h.1.symm, by rw [← h.2.2]; exact h.2.1, h.2.2.symm⟩

/-- Transitivity for distinct individuals. -/
theorem monozygoticSiblingOf_trans {a b c : Ind} (hab : P.MonozygoticSiblingOf a b)
    (hbc : P.MonozygoticSiblingOf b c) (hac : a ≠ c) : P.MonozygoticSiblingOf a c :=
  ⟨hac, hab.2.1, hab.2.2.trans hbc.2.2⟩

theorem monozygoticSiblingOf_multipleBirthSiblingOf {a b : Ind}
    (h : P.MonozygoticSiblingOf a b) : P.MultipleBirthSiblingOf a b :=
  let hb := P.zygote_birth a b h.2.1 h.2.2
  ⟨h.1, hb.2, hb.1⟩

theorem monozygoticSiblingOf_shares_parents {a b : Ind} (h : P.MonozygoticSiblingOf a b) :
    P.eggParent a = P.eggParent b ∧ P.spermParent a = P.spermParent b :=
  P.zygote_parents a b h.2.1 h.2.2

/-- Monozygotic siblings with known parents are full siblings. -/
theorem monozygoticSiblingOf_fullSiblingOf {a b : Ind} (h : P.MonozygoticSiblingOf a b)
    (he : P.eggParent a ≠ none) (hs : P.spermParent a ≠ none) : P.FullSiblingOf a b :=
  ⟨h.1, he, hs, Or.inl (P.monozygoticSiblingOf_shares_parents h)⟩

theorem polyzygoticSiblingOf_symm {a b : Ind} (h : P.PolyzygoticSiblingOf a b) :
    P.PolyzygoticSiblingOf b a :=
  ⟨P.multipleBirthSiblingOf_symm h.1, h.2.2.1, h.2.1, h.2.2.2.symm⟩

theorem polyzygoticSiblingOf_multipleBirthSiblingOf {a b : Ind}
    (h : P.PolyzygoticSiblingOf a b) : P.MultipleBirthSiblingOf a b := h.1

theorem not_monozygoticSiblingOf_of_polyzygoticSiblingOf {a b : Ind}
    (h : P.PolyzygoticSiblingOf a b) : ¬ P.MonozygoticSiblingOf a b :=
  fun hm => h.2.2.2 hm.2.2

end Pedigree
end Kinship
