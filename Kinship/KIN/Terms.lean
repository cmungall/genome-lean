/-!
# Interpreted KIN terms

The subset of the KIN ontology v1 draft that `Kinship.KIN.Realizes` interprets. Names
follow the KIN labels without the `is` prefix and `Of` suffix; identifiers are listed in
`docs/kinship.md`. Donor, gestational-carrier, mitochondrial-donor, social and deprecated
terms are not interpreted.
-/

namespace Kinship

inductive KINTerm where
  | biologicalRelative
  | biologicalParent | biologicalChild | biologicalMother | biologicalFather
  | biologicalSibling | fullSibling | halfSibling | maternalHalfSibling | paternalHalfSibling
  | multipleBirthSibling | monozygoticMultipleBirthSibling | polyzygoticMultipleBirthSibling
  | biologicalGrandparent | biologicalMaternalGrandparent | biologicalPaternalGrandparent
  | biologicalGrandchild
  | biologicalGreatGrandparent | biologicalMaternalGreatGrandparent
  | biologicalPaternalGreatGrandparent | biologicalGreatGrandchild
  | biologicalParentalSibling | biologicalMaternalParentalSibling
  | biologicalPaternalParentalSibling | biologicalNibling
  | biologicalCousin | biologicalMaternalCousin | biologicalPaternalCousin
  deriving DecidableEq, Repr

end Kinship
