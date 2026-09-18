import Mathlib.Tactic.TypeStar

/-!
# Chemical composition

A composition records atom counts and signed electric charge. The element type
is supplied by the caller; the type should distinguish every element relevant to
the intended conservation claim. Isotopes may be represented separately if needed.

A composition is not a molecular identity: distinct species may have the same
composition. Structure, compartments, protonation conventions, and unknown or
symbolic formulas require additional modeling. All formulas here are exact.
-/

namespace Biochemistry

/-- Exact atom counts and net charge, in units of the elementary charge. -/
@[ext] structure Composition (Element : Type*) where
  atoms : Element → Nat
  charge : Int

end Biochemistry
