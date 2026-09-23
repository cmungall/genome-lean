import Kinship.KIN.Realizes

/-!
Father `f1` has `a` with `m1` and `b` with `m2`; `m2` also has `c` with `f2`. `a` and `b`
are paternal half siblings, `b` and `c` maternal half siblings, and `a` and `c` are
unrelated, which is the counterexample to transitivity of sibling and half sibling.
`a1` and `b1`, children of `a` and `b` with founders, are half cousins.
-/

namespace Kinship.Examples.HalfSiblings

inductive Person where
  | f1 | f2 | m1 | m2 | x | y | a | b | c | a1 | b1
  deriving DecidableEq, Fintype, Repr

open Person

def family : Kinship.Pedigree Person where
  eggParent := fun | a => some m1 | b | c => some m2 | a1 => some x | b1 => some y | _ => none
  spermParent := fun | a | b => some f1 | c => some f2 | a1 => some a | b1 => some b | _ => none
  generation := fun | f1 | f2 | m1 | m2 | x | y => 0 | a | b | c => 1 | a1 | b1 => 2
  birth := fun _ => none
  zygote := fun _ => none
  eggParent_generation := by decide
  spermParent_generation := by decide
  zygote_birth := by decide
  zygote_parents := by decide

theorem acyclic : ∀ p, ¬ family.AncestorOf p p := by decide

theorem paternal_half : family.PaternalHalfSiblingOf a b := by decide
theorem not_maternal_half : ¬ family.MaternalHalfSiblingOf a b := by decide
theorem maternal_half : family.MaternalHalfSiblingOf b c := by decide
theorem half : family.HalfSiblingOf a b := by decide
theorem not_full : ¬ family.FullSiblingOf a b := by decide

theorem sibling_not_transitive :
    family.SiblingOf a b ∧ family.SiblingOf b c ∧ ¬ family.SiblingOf a c := by decide
theorem half_sibling_not_transitive :
    family.HalfSiblingOf a b ∧ family.HalfSiblingOf b c ∧ ¬ family.HalfSiblingOf a c := by
  decide

/-- Half cousins are cousins under the KIN chain, which goes through `SiblingOf`. -/
theorem half_cousins : family.CousinOf a1 b1 := by decide
theorem half_cousins_consanguineous : family.Consanguineous a1 b1 := by decide
theorem unrelated_mothers : ¬ family.Consanguineous m1 m2 := by decide

theorem realizes_paternal_half :
    Kinship.Realizes family .paternalHalfSibling a b := by decide

end Kinship.Examples.HalfSiblings
