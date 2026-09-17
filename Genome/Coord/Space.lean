import Mathlib.Tactic

namespace Genome

/-- A named finite linear coordinate space. Coordinates are zero based. -/
structure Space where
  name : String
  length : Nat
  deriving DecidableEq, Repr

/-- A base coordinate, excluding the endpoint after the last base. -/
abbrev Locus (S : Space) := Fin S.length

end Genome
