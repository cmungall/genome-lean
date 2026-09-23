import Kinship.KIN.Realizes

/-!
Two founder grandparents `gm` and `gf` have a daughter `mo` and a son `un`. `mo` and the
founder `fa` have children `ch1` and `ch2`; `un` and the founder `au` have `cz`. Every
expected value below is stated independently of the definitions.
-/

namespace Kinship.Examples.ThreeGenerations

inductive Person where
  | gm | gf | mo | un | fa | au | ch1 | ch2 | cz
  deriving DecidableEq, Fintype, Repr

open Person

def family : Kinship.Pedigree Person where
  eggParent := fun | mo | un => some gm | ch1 | ch2 => some mo | cz => some au | _ => none
  spermParent := fun | mo | un => some gf | ch1 | ch2 => some fa | cz => some un | _ => none
  generation := fun | gm | gf | fa | au => 0 | mo | un => 1 | ch1 | ch2 | cz => 2
  birth := fun _ => none
  zygote := fun _ => none
  eggParent_generation := by decide
  spermParent_generation := by decide
  zygote_birth := by decide
  zygote_parents := by decide

theorem acyclic : ∀ x, ¬ family.AncestorOf x x := by decide

theorem parent : family.ParentOf mo ch1 := by decide
theorem not_parent : ¬ family.ParentOf fa mo := by decide
theorem egg_parent : family.EggParentOf gm mo := by decide
theorem sperm_parent : family.SpermParentOf gf mo := by decide
theorem generation_ch1 : family.generation ch1 = 2 := by decide
theorem founder_gm : family.Founder gm := by decide
theorem not_founder_mo : ¬ family.Founder mo := by decide

theorem gm_ancestor : family.AncestorOf gm ch1 := by decide
theorem not_descendant : ¬ family.AncestorOf ch1 gm := by decide
theorem not_ancestor : ¬ family.AncestorOf fa cz := by decide

theorem full_siblings : family.FullSiblingOf ch1 ch2 := by decide
theorem parents_full_siblings : family.FullSiblingOf mo un := by decide
theorem not_siblings : ¬ family.SiblingOf ch1 cz := by decide
theorem not_half_siblings : ¬ family.HalfSiblingOf ch1 ch2 := by decide

theorem grandparent : family.GrandparentOf gm ch1 := by decide
theorem maternal_grandparent : family.MaternalGrandparentOf gm ch1 := by decide
theorem not_paternal_grandparent : ¬ family.PaternalGrandparentOf gm ch1 := by decide
theorem paternal_grandparent : family.PaternalGrandparentOf gf cz := by decide
theorem not_maternal_grandparent : ¬ family.MaternalGrandparentOf gf cz := by decide
theorem no_great_grandparents : ∀ g c, ¬ family.GreatGrandparentOf g c := by decide

theorem parental_sibling : family.ParentalSiblingOf un ch1 := by decide
theorem maternal_parental_sibling : family.MaternalParentalSiblingOf un ch1 := by decide
theorem nibling : family.NiblingOf ch1 un := by decide
theorem not_parental_sibling : ¬ family.ParentalSiblingOf fa cz := by decide

theorem cousins : family.CousinOf ch1 cz := by decide
theorem maternal_cousin : family.MaternalCousinOf ch1 cz := by decide
/-- KIN v1 declares maternal cousin symmetric; from `cz`'s side the line is paternal. -/
theorem maternal_cousin_not_symmetric : ¬ family.MaternalCousinOf cz ch1 := by decide
theorem paternal_cousin_back : family.PaternalCousinOf cz ch1 := by decide

theorem cousins_consanguineous : family.Consanguineous ch1 cz := by decide
theorem founders_unrelated : ¬ family.Consanguineous gm gf := by decide
theorem in_laws_unrelated : ¬ family.Consanguineous fa au := by decide

theorem realizes_cousin : Kinship.Realizes family .biologicalCousin ch1 cz := by decide
theorem realizes_maternal_grandparent :
    Kinship.Realizes family .biologicalMaternalGrandparent gm ch1 := by decide
theorem realizes_nibling : Kinship.Realizes family .biologicalNibling ch1 un := by decide
theorem not_realizes_maternal_cousin :
    ¬ Kinship.Realizes family .biologicalMaternalCousin cz ch1 := by decide
theorem realizes_child : Kinship.Realizes family .biologicalChild ch1 mo :=
  (Kinship.Realizes.parent_child_inverse family mo ch1).mp parent
theorem realizes_relative : Kinship.Realizes family .biologicalRelative ch1 cz :=
  Kinship.Realizes.relative_of family (by decide) (by decide) (by decide) realizes_cousin

end Kinship.Examples.ThreeGenerations
