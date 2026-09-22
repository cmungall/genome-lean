import Kinship.Ancestry

/-!
# Derived family relations

Every relation here is defined from `ParentOf`, `EggParentOf` and `SpermParentOf`.
Full sibling means the same two parents in either role, so the children of a
reciprocal cross are full siblings. Half sibling is sibling and not full sibling; the
maternal and paternal refinements are role-based and do not cover a parent shared in
different roles. Cousin follows the KIN chain child ∘ sibling ∘ parent, so half cousins
are cousins. Maternal and paternal cousin are directed from the subject's perspective
and are not symmetric. Cousin and parental sibling are not irreflexive after
consanguineous matings, so their consanguinity theorems take `a ≠ b`.
-/

namespace Kinship
namespace Pedigree

variable {Ind : Type*} (P : Pedigree Ind)

/-- Distinct individuals sharing at least one known parent. -/
def SiblingOf (a b : Ind) : Prop := a ≠ b ∧ ∃ p, P.ParentOf p a ∧ P.ParentOf p b

/-- Distinct individuals with the same two known parents, in either role. -/
def FullSiblingOf (a b : Ind) : Prop :=
  a ≠ b ∧ P.eggParent a ≠ none ∧ P.spermParent a ≠ none ∧
    ((P.eggParent a = P.eggParent b ∧ P.spermParent a = P.spermParent b) ∨
      (P.eggParent a = P.spermParent b ∧ P.spermParent a = P.eggParent b))

/-- Siblings that are not full siblings. -/
def HalfSiblingOf (a b : Ind) : Prop := P.SiblingOf a b ∧ ¬ P.FullSiblingOf a b

/-- Half siblings sharing their egg parent. -/
def MaternalHalfSiblingOf (a b : Ind) : Prop :=
  a ≠ b ∧ P.eggParent a = P.eggParent b ∧ P.eggParent a ≠ none ∧ ¬ P.FullSiblingOf a b

/-- Half siblings sharing their sperm parent. -/
def PaternalHalfSiblingOf (a b : Ind) : Prop :=
  a ≠ b ∧ P.spermParent a = P.spermParent b ∧ P.spermParent a ≠ none ∧ ¬ P.FullSiblingOf a b

def GrandparentOf (g c : Ind) : Prop := ∃ p, P.ParentOf g p ∧ P.ParentOf p c
/-- A parent of the egg parent. -/
def MaternalGrandparentOf (g c : Ind) : Prop := ∃ m, P.ParentOf g m ∧ P.EggParentOf m c
/-- A parent of the sperm parent. -/
def PaternalGrandparentOf (g c : Ind) : Prop := ∃ f, P.ParentOf g f ∧ P.SpermParentOf f c
def GrandchildOf (c g : Ind) : Prop := P.GrandparentOf g c

def GreatGrandparentOf (g c : Ind) : Prop := ∃ p, P.GrandparentOf g p ∧ P.ParentOf p c
def MaternalGreatGrandparentOf (g c : Ind) : Prop :=
  ∃ m, P.GrandparentOf g m ∧ P.EggParentOf m c
def PaternalGreatGrandparentOf (g c : Ind) : Prop :=
  ∃ f, P.GrandparentOf g f ∧ P.SpermParentOf f c
def GreatGrandchildOf (c g : Ind) : Prop := P.GreatGrandparentOf g c

/-- A sibling of a parent (aunt or uncle). -/
def ParentalSiblingOf (u c : Ind) : Prop := ∃ p, P.SiblingOf u p ∧ P.ParentOf p c
def MaternalParentalSiblingOf (u c : Ind) : Prop := ∃ m, P.SiblingOf u m ∧ P.EggParentOf m c
def PaternalParentalSiblingOf (u c : Ind) : Prop := ∃ f, P.SiblingOf u f ∧ P.SpermParentOf f c
/-- A child of a sibling (niece or nephew). -/
def NiblingOf (n u : Ind) : Prop := P.ParentalSiblingOf u n

/-- First cousins: a parent of `a` is a sibling of a parent of `b`. -/
def CousinOf (a b : Ind) : Prop := ∃ p q, P.ParentOf p a ∧ P.SiblingOf p q ∧ P.ParentOf q b
/-- A cousin through the egg parent of `a`; directed, not symmetric. -/
def MaternalCousinOf (a b : Ind) : Prop :=
  ∃ m q, P.EggParentOf m a ∧ P.SiblingOf m q ∧ P.ParentOf q b
/-- A cousin through the sperm parent of `a`; directed, not symmetric. -/
def PaternalCousinOf (a b : Ind) : Prop :=
  ∃ f q, P.SpermParentOf f a ∧ P.SiblingOf f q ∧ P.ParentOf q b

section
variable [Fintype Ind] [DecidableEq Ind]

instance (a b : Ind) : Decidable (P.SiblingOf a b) := inferInstanceAs (Decidable (_ ∧ _))
instance (a b : Ind) : Decidable (P.FullSiblingOf a b) := inferInstanceAs (Decidable (_ ∧ _))
instance (a b : Ind) : Decidable (P.HalfSiblingOf a b) := inferInstanceAs (Decidable (_ ∧ _))
instance (a b : Ind) : Decidable (P.MaternalHalfSiblingOf a b) :=
  inferInstanceAs (Decidable (_ ∧ _))
instance (a b : Ind) : Decidable (P.PaternalHalfSiblingOf a b) :=
  inferInstanceAs (Decidable (_ ∧ _))
instance (g c : Ind) : Decidable (P.GrandparentOf g c) := inferInstanceAs (Decidable (∃ _, _))
instance (g c : Ind) : Decidable (P.MaternalGrandparentOf g c) :=
  inferInstanceAs (Decidable (∃ _, _))
instance (g c : Ind) : Decidable (P.PaternalGrandparentOf g c) :=
  inferInstanceAs (Decidable (∃ _, _))
instance (c g : Ind) : Decidable (P.GrandchildOf c g) :=
  inferInstanceAs (Decidable (P.GrandparentOf g c))
instance (g c : Ind) : Decidable (P.GreatGrandparentOf g c) :=
  inferInstanceAs (Decidable (∃ _, _))
instance (g c : Ind) : Decidable (P.MaternalGreatGrandparentOf g c) :=
  inferInstanceAs (Decidable (∃ _, _))
instance (g c : Ind) : Decidable (P.PaternalGreatGrandparentOf g c) :=
  inferInstanceAs (Decidable (∃ _, _))
instance (c g : Ind) : Decidable (P.GreatGrandchildOf c g) :=
  inferInstanceAs (Decidable (P.GreatGrandparentOf g c))
instance (u c : Ind) : Decidable (P.ParentalSiblingOf u c) :=
  inferInstanceAs (Decidable (∃ _, _))
instance (u c : Ind) : Decidable (P.MaternalParentalSiblingOf u c) :=
  inferInstanceAs (Decidable (∃ _, _))
instance (u c : Ind) : Decidable (P.PaternalParentalSiblingOf u c) :=
  inferInstanceAs (Decidable (∃ _, _))
instance (n u : Ind) : Decidable (P.NiblingOf n u) :=
  inferInstanceAs (Decidable (P.ParentalSiblingOf u n))
instance (a b : Ind) : Decidable (P.CousinOf a b) := inferInstanceAs (Decidable (∃ _, _))
instance (a b : Ind) : Decidable (P.MaternalCousinOf a b) := inferInstanceAs (Decidable (∃ _, _))
instance (a b : Ind) : Decidable (P.PaternalCousinOf a b) := inferInstanceAs (Decidable (∃ _, _))

end

theorem siblingOf_symm {a b : Ind} (h : P.SiblingOf a b) : P.SiblingOf b a :=
  ⟨h.1.symm, let ⟨p, hp⟩ := h.2; ⟨p, hp.2, hp.1⟩⟩

theorem siblingOf_irrefl (x : Ind) : ¬ P.SiblingOf x x := fun h => h.1 rfl

theorem fullSiblingOf_irrefl (x : Ind) : ¬ P.FullSiblingOf x x := fun h => h.1 rfl

theorem fullSiblingOf_symm {a b : Ind} (h : P.FullSiblingOf a b) : P.FullSiblingOf b a := by
  obtain ⟨hne, he, hs, hcase⟩ := h
  refine ⟨hne.symm, ?_, ?_, ?_⟩
  all_goals rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rwa [← h1]
  · rwa [← h2]
  · rwa [← h2]
  · rwa [← h1]
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩

/-- Transitivity for distinct individuals; `a ≠ c` is unavoidable for an irreflexive
symmetric relation, since `a R b` and `b R a` would otherwise give `a R a`. -/
theorem fullSiblingOf_trans {a b c : Ind} (hab : P.FullSiblingOf a b) (hbc : P.FullSiblingOf b c)
    (hac : a ≠ c) : P.FullSiblingOf a c := by
  obtain ⟨_, he, hs, h₁⟩ := hab
  obtain ⟨_, _, _, h₂⟩ := hbc
  refine ⟨hac, he, hs, ?_⟩
  rcases h₁ with ⟨e₁, s₁⟩ | ⟨e₁, s₁⟩ <;> rcases h₂ with ⟨e₂, s₂⟩ | ⟨e₂, s₂⟩
  · exact Or.inl ⟨e₁.trans e₂, s₁.trans s₂⟩
  · exact Or.inr ⟨e₁.trans e₂, s₁.trans s₂⟩
  · exact Or.inr ⟨e₁.trans s₂, s₁.trans e₂⟩
  · exact Or.inl ⟨e₁.trans s₂, s₁.trans e₂⟩

theorem fullSiblingOf_siblingOf {a b : Ind} (h : P.FullSiblingOf a b) : P.SiblingOf a b := by
  obtain ⟨hne, he, _, hcase⟩ := h
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp he
  refine ⟨hne, p, Or.inl hp, ?_⟩
  rcases hcase with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Or.inl (by unfold EggParentOf; rw [← h1]; exact hp)
  · exact Or.inr (by unfold SpermParentOf; rw [← h1]; exact hp)

theorem halfSiblingOf_symm {a b : Ind} (h : P.HalfSiblingOf a b) : P.HalfSiblingOf b a :=
  ⟨P.siblingOf_symm h.1, fun h' => h.2 (P.fullSiblingOf_symm h')⟩

theorem halfSiblingOf_irrefl (x : Ind) : ¬ P.HalfSiblingOf x x := fun h => h.1.1 rfl

theorem halfSiblingOf_siblingOf {a b : Ind} (h : P.HalfSiblingOf a b) : P.SiblingOf a b := h.1

theorem maternalHalfSiblingOf_symm {a b : Ind} (h : P.MaternalHalfSiblingOf a b) :
    P.MaternalHalfSiblingOf b a :=
  ⟨h.1.symm, h.2.1.symm, by rw [← h.2.1]; exact h.2.2.1,
    fun h' => h.2.2.2 (P.fullSiblingOf_symm h')⟩

theorem paternalHalfSiblingOf_symm {a b : Ind} (h : P.PaternalHalfSiblingOf a b) :
    P.PaternalHalfSiblingOf b a :=
  ⟨h.1.symm, h.2.1.symm, by rw [← h.2.1]; exact h.2.2.1,
    fun h' => h.2.2.2 (P.fullSiblingOf_symm h')⟩

theorem maternalHalfSiblingOf_halfSiblingOf {a b : Ind} (h : P.MaternalHalfSiblingOf a b) :
    P.HalfSiblingOf a b := by
  obtain ⟨hne, heq, hn, hnf⟩ := h
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hn
  exact ⟨⟨hne, p, Or.inl hp, Or.inl (by unfold EggParentOf; rw [← heq]; exact hp)⟩, hnf⟩

theorem paternalHalfSiblingOf_halfSiblingOf {a b : Ind} (h : P.PaternalHalfSiblingOf a b) :
    P.HalfSiblingOf a b := by
  obtain ⟨hne, heq, hn, hnf⟩ := h
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hn
  exact ⟨⟨hne, p, Or.inr hp, Or.inr (by unfold SpermParentOf; rw [← heq]; exact hp)⟩, hnf⟩

theorem grandparentOf_of_parentOf_parentOf {g p c : Ind} (h₁ : P.ParentOf g p)
    (h₂ : P.ParentOf p c) : P.GrandparentOf g c := ⟨p, h₁, h₂⟩

theorem maternalGrandparentOf_of_parentOf_eggParentOf {g m c : Ind} (h₁ : P.ParentOf g m)
    (h₂ : P.EggParentOf m c) : P.MaternalGrandparentOf g c := ⟨m, h₁, h₂⟩

theorem paternalGrandparentOf_of_parentOf_spermParentOf {g f c : Ind} (h₁ : P.ParentOf g f)
    (h₂ : P.SpermParentOf f c) : P.PaternalGrandparentOf g c := ⟨f, h₁, h₂⟩

theorem maternalGrandparentOf_grandparentOf {g c : Ind} (h : P.MaternalGrandparentOf g c) :
    P.GrandparentOf g c := let ⟨m, h₁, h₂⟩ := h; ⟨m, h₁, Or.inl h₂⟩

theorem paternalGrandparentOf_grandparentOf {g c : Ind} (h : P.PaternalGrandparentOf g c) :
    P.GrandparentOf g c := let ⟨f, h₁, h₂⟩ := h; ⟨f, h₁, Or.inr h₂⟩

theorem grandparentOf_ancestorOf {g c : Ind} (h : P.GrandparentOf g c) : P.AncestorOf g c :=
  let ⟨_, h₁, h₂⟩ := h; Relation.TransGen.tail (Relation.TransGen.single h₁) h₂

theorem greatGrandparentOf_of_grandparentOf_parentOf {g p c : Ind} (h₁ : P.GrandparentOf g p)
    (h₂ : P.ParentOf p c) : P.GreatGrandparentOf g c := ⟨p, h₁, h₂⟩

theorem maternalGreatGrandparentOf_greatGrandparentOf {g c : Ind}
    (h : P.MaternalGreatGrandparentOf g c) : P.GreatGrandparentOf g c :=
  let ⟨m, h₁, h₂⟩ := h; ⟨m, h₁, Or.inl h₂⟩

theorem paternalGreatGrandparentOf_greatGrandparentOf {g c : Ind}
    (h : P.PaternalGreatGrandparentOf g c) : P.GreatGrandparentOf g c :=
  let ⟨f, h₁, h₂⟩ := h; ⟨f, h₁, Or.inr h₂⟩

theorem greatGrandparentOf_ancestorOf {g c : Ind} (h : P.GreatGrandparentOf g c) :
    P.AncestorOf g c :=
  let ⟨_, h₁, h₂⟩ := h; Relation.TransGen.tail (P.grandparentOf_ancestorOf h₁) h₂

theorem maternalParentalSiblingOf_parentalSiblingOf {u c : Ind}
    (h : P.MaternalParentalSiblingOf u c) : P.ParentalSiblingOf u c :=
  let ⟨m, h₁, h₂⟩ := h; ⟨m, h₁, Or.inl h₂⟩

theorem paternalParentalSiblingOf_parentalSiblingOf {u c : Ind}
    (h : P.PaternalParentalSiblingOf u c) : P.ParentalSiblingOf u c :=
  let ⟨f, h₁, h₂⟩ := h; ⟨f, h₁, Or.inr h₂⟩

theorem cousinOf_of_childOf_siblingOf_parentOf {a p q b : Ind} (h₁ : P.ChildOf a p)
    (h₂ : P.SiblingOf p q) (h₃ : P.ParentOf q b) : P.CousinOf a b := ⟨p, q, h₁, h₂, h₃⟩

theorem cousinOf_symm {a b : Ind} (h : P.CousinOf a b) : P.CousinOf b a :=
  let ⟨p, q, hp, hs, hq⟩ := h; ⟨q, p, hq, P.siblingOf_symm hs, hp⟩

theorem maternalCousinOf_cousinOf {a b : Ind} (h : P.MaternalCousinOf a b) : P.CousinOf a b :=
  let ⟨m, q, hm, hs, hq⟩ := h; ⟨m, q, Or.inl hm, hs, hq⟩

theorem paternalCousinOf_cousinOf {a b : Ind} (h : P.PaternalCousinOf a b) : P.CousinOf a b :=
  let ⟨f, q, hf, hs, hq⟩ := h; ⟨f, q, Or.inr hf, hs, hq⟩

theorem siblingOf_consanguineous {a b : Ind} (h : P.SiblingOf a b) : P.Consanguineous a b :=
  let ⟨hne, p, hpa, hpb⟩ := h
  ⟨hne, p, Or.inr (P.parentOf_ancestorOf hpa), Or.inr (P.parentOf_ancestorOf hpb)⟩

theorem grandparentOf_consanguineous {g c : Ind} (h : P.GrandparentOf g c) :
    P.Consanguineous g c :=
  P.ancestorOf_consanguineous (P.grandparentOf_ancestorOf h)

theorem parentalSiblingOf_consanguineous {u c : Ind} (h : P.ParentalSiblingOf u c)
    (hne : u ≠ c) : P.Consanguineous u c :=
  let ⟨_, ⟨_, r, hru, hrp⟩, hpc⟩ := h
  ⟨hne, r, Or.inr (P.parentOf_ancestorOf hru),
    Or.inr (Relation.TransGen.tail (Relation.TransGen.single hrp) hpc)⟩

theorem cousinOf_consanguineous {a b : Ind} (h : P.CousinOf a b) (hne : a ≠ b) :
    P.Consanguineous a b :=
  let ⟨_, _, hpa, ⟨_, r, hrp, hrq⟩, hqb⟩ := h
  ⟨hne, r, Or.inr (Relation.TransGen.tail (Relation.TransGen.single hrp) hpa),
    Or.inr (Relation.TransGen.tail (Relation.TransGen.single hrq) hqb)⟩

end Pedigree
end Kinship
