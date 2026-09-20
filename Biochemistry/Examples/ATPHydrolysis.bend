# RHEA:13066, with the explicit ionic compositions in docs/biochemistry.md.
import Base
import ../../Biochemistry.bend as B

def catalog() -> List<&2, B.Species>:
  [B.Species{"atp", B.Composition{[B.Atom{"C", 10n}, B.Atom{"H", 12n}, B.Atom{"N", 5n}, B.Atom{"O", 13n}, B.Atom{"P", 3n}], B.Integer{0n, 4n}}},
   B.Species{"water", B.Composition{[B.Atom{"H", 2n}, B.Atom{"O", 1n}], B.Integer{0n, 0n}}},
   B.Species{"adp", B.Composition{[B.Atom{"C", 10n}, B.Atom{"H", 12n}, B.Atom{"N", 5n}, B.Atom{"O", 10n}, B.Atom{"P", 2n}], B.Integer{0n, 3n}}},
   B.Species{"phosphate", B.Composition{[B.Atom{"H", 1n}, B.Atom{"O", 4n}, B.Atom{"P", 1n}], B.Integer{0n, 2n}}},
   B.Species{"proton", B.Composition{[B.Atom{"H", 1n}], B.Integer{1n, 0n}}}]

def hydrolysis() -> B.Reaction:
  B.Reaction{[B.Term{"atp", 1n}, B.Term{"water", 1n}],
    [B.Term{"adp", 1n}, B.Term{"phosphate", 1n}, B.Term{"proton", 1n}]}

def missingWater() -> B.Reaction:
  B.Reaction{[B.Term{"atp", 1n}],
    [B.Term{"adp", 1n}, B.Term{"phosphate", 1n}, B.Term{"proton", 1n}]}

def missingProton() -> B.Reaction:
  B.Reaction{[B.Term{"atp", 1n}, B.Term{"water", 1n}],
    [B.Term{"adp", 1n}, B.Term{"phosphate", 1n}]}
