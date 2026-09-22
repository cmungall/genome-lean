import Base
import ../../Biochemistry.bend as B

def catalog() -> List<&2, B.Species>:
  [B.Species{"hydrogen", B.Composition{[B.Atom{"H", 2n}], B.Integer{0n, 0n}}},
   B.Species{"oxygen", B.Composition{[B.Atom{"O", 2n}], B.Integer{0n, 0n}}},
   B.Species{"water", B.Composition{[B.Atom{"H", 2n}, B.Atom{"O", 1n}], B.Integer{0n, 0n}}},
   B.Species{"proton", B.Composition{[B.Atom{"H", 1n}], B.Integer{1n, 0n}}},
   B.Species{"neutral-hydrogen", B.Composition{[B.Atom{"H", 1n}], B.Integer{0n, 0n}}}]

def water() -> B.Reaction:
  B.Reaction{[B.Term{"hydrogen", 2n}, B.Term{"oxygen", 1n}], [B.Term{"water", 2n}]}

def wrongCoefficient() -> B.Reaction:
  B.Reaction{[B.Term{"hydrogen", 1n}, B.Term{"oxygen", 1n}], [B.Term{"water", 2n}]}

def chargeOnlyFailure() -> B.Reaction:
  B.Reaction{[B.Term{"proton", 1n}], [B.Term{"neutral-hydrogen", 1n}]}
