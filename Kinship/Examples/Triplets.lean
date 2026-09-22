import Kinship.KIN.Realizes

/-!
`m` and `f` have triplets `t1`, `t2`, `t3`, where `t1` and `t2` share a zygote, and twins
`u1`, `u2` of unknown zygosity. `e1` and `e2` are born together after transfer of two
embryos with different genetic parents.
-/

namespace Kinship.Examples.Triplets

inductive Person where
  | m | f | t1 | t2 | t3 | u1 | u2 | p | q | r | s | e1 | e2
  deriving DecidableEq, Fintype, Repr

open Person

def births : Kinship.Pedigree Person where
  eggParent := fun | t1 | t2 | t3 | u1 | u2 => some m | e1 => some p | e2 => some r | _ => none
  spermParent := fun | t1 | t2 | t3 | u1 | u2 => some f | e1 => some q | e2 => some s | _ => none
  generation := fun | m | f | p | q | r | s => 0 | _ => 1
  birth := fun | t1 | t2 | t3 => some 1 | u1 | u2 => some 2 | e1 | e2 => some 3 | _ => none
  zygote := fun | t1 | t2 => some 1 | t3 => some 2 | e1 => some 3 | e2 => some 4 | _ => none
  eggParent_generation := by decide
  spermParent_generation := by decide
  zygote_birth := by decide
  zygote_parents := by decide

theorem acyclic : ∀ x, ¬ births.AncestorOf x x := by decide

theorem monozygotic : births.MonozygoticSiblingOf t1 t2 := by decide
theorem multiple_birth : births.MultipleBirthSiblingOf t1 t3 := by decide
theorem monozygotic_full_siblings : births.FullSiblingOf t1 t2 :=
  births.monozygoticSiblingOf_fullSiblingOf monozygotic (by decide) (by decide)

/-- KIN v1 declares polyzygotic transitive; under the pairwise reading it is not. -/
theorem polyzygotic_not_transitive :
    births.PolyzygoticSiblingOf t1 t3 ∧ births.PolyzygoticSiblingOf t3 t2 ∧
      ¬ births.PolyzygoticSiblingOf t1 t2 := by decide

theorem unknown_zygosity :
    births.MultipleBirthSiblingOf u1 u2 ∧ ¬ births.MonozygoticSiblingOf u1 u2 ∧
      ¬ births.PolyzygoticSiblingOf u1 u2 := by decide

/-- KIN v1 places multiple-birth sibling under full sibling; embryo transfer breaks it. -/
theorem embryo_transfer :
    births.MultipleBirthSiblingOf e1 e2 ∧ ¬ births.FullSiblingOf e1 e2 ∧
      ¬ births.SiblingOf e1 e2 ∧ ¬ births.Consanguineous e1 e2 := by decide
theorem not_relative : ¬ Kinship.Realizes births .biologicalRelative e1 e2 := by decide

theorem realizes_polyzygotic :
    Kinship.Realizes births .polyzygoticMultipleBirthSibling t1 t3 := by decide

end Kinship.Examples.Triplets
