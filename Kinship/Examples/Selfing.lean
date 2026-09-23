import Kinship.KIN.Realizes

/-!
A plant pedigree. Founder `x` selfs to give `s1` and `s2`; `s1` selfs to give `s3`.
`r1` and `r2` are a reciprocal cross of `x` and `y`. `c1` has egg parent `x` and sperm
parent `z`; `c2` has egg parent `w` and sperm parent `x`, so `c1` and `c2` share `x` in
different roles.
-/

namespace Kinship.Examples.Selfing

inductive Plant where
  | x | y | z | w | s1 | s2 | s3 | r1 | r2 | c1 | c2
  deriving DecidableEq, Fintype, Repr

open Plant

def garden : Kinship.Pedigree Plant where
  eggParent := fun
    | s1 | s2 | r1 | c1 => some x | s3 => some s1 | r2 => some y | c2 => some w | _ => none
  spermParent := fun
    | s1 | s2 | r2 | c2 => some x | s3 => some s1 | r1 => some y | c1 => some z | _ => none
  generation := fun | x | y | z | w => 0 | s1 | s2 | r1 | r2 | c1 | c2 => 1 | s3 => 2
  birth := fun _ => none
  zygote := fun _ => none
  eggParent_generation := by decide
  spermParent_generation := by decide
  zygote_birth := by decide
  zygote_parents := by decide

theorem acyclic : ∀ p, ¬ garden.AncestorOf p p := by decide

theorem selfed : garden.EggParentOf x s1 ∧ garden.SpermParentOf x s1 := by decide
theorem same_parent_both_roles : garden.eggParent s1 = garden.spermParent s1 := by decide
theorem selfed_full_siblings : garden.FullSiblingOf s1 s2 := by decide
/-- The children of a reciprocal cross share both parents. -/
theorem reciprocal_full_siblings : garden.FullSiblingOf r1 r2 := by decide
theorem grandchild_through_both_lines :
    garden.MaternalGrandparentOf x s3 ∧ garden.PaternalGrandparentOf x s3 := by decide
theorem ancestor : garden.AncestorOf x s3 := by decide

/-- A parent shared in different roles gives a half sibling that is neither maternal
nor paternal. -/
theorem cross_role_half_siblings :
    garden.HalfSiblingOf c1 c2 ∧ ¬ garden.MaternalHalfSiblingOf c1 c2 ∧
      ¬ garden.PaternalHalfSiblingOf c1 c2 := by decide
theorem maternal_half_siblings : garden.MaternalHalfSiblingOf c1 s1 := by decide

theorem consanguineous : garden.Consanguineous s1 r1 := by decide
theorem founders_unrelated : ¬ garden.Consanguineous x y := by decide

end Kinship.Examples.Selfing
