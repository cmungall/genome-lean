import Base
import ./LAWS.bend as Laws
import ./Genome/Coord.bend as C
import ./Genome/Seq.bend as S
import ./Genome/Variant.bend as V
import ./Biochemistry.bend as B

def Laws.complement_involutive(b):
  match b:
    case S.A{}: {==}
    case S.C{}: {==}
    case S.G{}: {==}
    case S.T{}: {==}

def Laws.complement_all_involutive(xs):
  match xs:
    case Nil{}: {==}
    case Con{h, t}:
      %Laws.complement_involutive(h) :
        {S.complement(S.complement(h)) <> S.complementAll(S.complementAll(t)) == _ <> t : List<&2, S.Base>}
      %Laws.complement_all_involutive(t) :
        {S.complement(S.complement(h)) <> S.complementAll(S.complementAll(t)) == S.complement(S.complement(h)) <> _ : List<&2, S.Base>}
      {==}

def Laws.converse_involutive(r):
  match r:
    case C.Before{}: {==}
    case C.Meets{}: {==}
    case C.Overlaps{}: {==}
    case C.Starts{}: {==}
    case C.During{}: {==}
    case C.Finishes{}: {==}
    case C.Equal{}: {==}
    case C.FinishedBy{}: {==}
    case C.Contains{}: {==}
    case C.StartedBy{}: {==}
    case C.OverlappedBy{}: {==}
    case C.MetBy{}: {==}
    case C.After{}: {==}

def Laws.strand_reflexive(s):
  match s:
    case C.Plus{}: {==}
    case C.Minus{}: {==}

def Laws.reaction_reverse_involutive(r):
  B.Reaction{a, b} = r
  {==}

def Laws.reaction_reverse_scale(r, n):
  B.Reaction{a, b} = r
  {==}

def Laws.integer_negation_involutive(x):
  B.Integer{p, n} = x
  {==}

def Laws.balance_contract(catalog, r):
  {==}

def Laws.classify_equal_synonymous(sameProtein, sameLength):
  match sameProtein sameLength:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def Laws.classify_proteins_synonymous(before, after, sameLength):
  match before after:
    case None{} _: {==}
    case Some{bp} None{}: {==}
    case Some{bp} Some{ap}:
      Laws.classify_equal_synonymous(String.eq(S.showProtein(bp), S.showProtein(ap)), sameLength)

def Laws.classify_sequences_synonymous(before, after):
  Laws.classify_proteins_synonymous(S.translateDNA(~S.standard, before), S.translateDNA(~S.standard, after),
    Nat.is_eq(S.length(before), S.length(after)))
