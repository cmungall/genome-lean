import Mathlib.Tactic

namespace Genome

/-- A named finite linear coordinate space. Coordinates are zero based. -/
structure Space where
  /-- Reference identifier. Use distinct names for distinct assemblies or contigs. -/
  name : String
  /-- Number of base positions; the boundary after the final base is `length`. -/
  length : Nat
  deriving DecidableEq, Repr

/-- A base coordinate, excluding the endpoint after the last base. -/
abbrev Locus (S : Space) := Fin S.length

end Genome
