# Exact nonnegative stoichiometry and signed charge. Species identity is a
# caller-chosen string, independent of formula. Every referenced species must
# have a unique, complete composition in the catalog; unknown is never zero.
import Base

# Integer = positive - negative. This avoids saturating Nat subtraction and
# fixed-width signed wraparound. Equality compares mathematical values.
type Integer is Data:
  Integer{positive: Nat, negative: Nat}

type Atom is Data:
  Atom{element: String, count: Nat}

type Composition is Data:
  Composition{atoms: List<&2, Atom>, charge: Integer}

type Species is Data:
  Species{name: String, composition: Composition}

type Term is Data:
  Term{species: String, coefficient: Nat}

type Reaction is Data:
  Reaction{reactants: List<&2, Term>, products: List<&2, Term>}

def integerEq(a: Integer, b: Integer) -> Bool:
  Integer{ap, an} = a
  Integer{bp, bn} = b
  Nat.is_eq(ap + bn, bp + an)

def integerAdd(a: Integer, b: Integer) -> Integer:
  Integer{ap, an} = a
  Integer{bp, bn} = b
  Integer{ap + bp, an + bn}

def integerNegate(a: Integer) -> Integer:
  Integer{p, n} = a
  Integer{n, p}

def integerScale(a: Integer, +n: Nat) -> Integer:
  Integer{p, m} = a
  Integer{p * n, m * n}

def integerShowOrdered(cmp: Cmp, +p: Nat, +n: Nat) -> String:
  match cmp:
    case LT{}: "-" ++ Nat.show(n - p)
    case EQ{}: "0"
    case GT{}: Nat.show(p - n)

def integerShow(a: Integer) -> String:
  Integer{+p, +n} = a
  integerShowOrdered(Nat.cmp(p, n), p, n)

def reverse(r: Reaction) -> Reaction:
  Reaction{a, b} = r
  Reaction{b, a}

def scaleSide(ts: List<&2, Term>, +n: Nat) -> List<&2, Term>:
  match ts:
    case Nil{}: []
    case Con{Term{s, k}, rest}: Term{s, n * k} <> scaleSide(rest, n)

def scale(r: Reaction, +n: Nat) -> Reaction:
  Reaction{a, b} = r
  left right = scaleSide(a, n) scaleSide(b, n)
  Reaction{left, right}

def reactants(r: Reaction) -> List<&2, Term>:
  Reaction{a, b} = r
  a

def products(r: Reaction) -> List<&2, Term>:
  Reaction{a, b} = r
  b

def countIf(ok: Bool, n: Nat) -> Nat:
  match ok:
    case True{}: n
    case False{}: 0n

# Repeated terms denote additive multiplicities, including catalysts on both sides.
def coefficient(ts: List<&2, Term>, +name: String) -> Nat:
  match ts:
    case Nil{}: 0n
    case Con{Term{s, n}, rest}: countIf(String.eq(s, name), n) + coefficient(rest, name)

def net(r: Reaction, +name: String) -> Integer:
  Reaction{a, b} = r
  Integer{coefficient(b, name), coefficient(a, name)}

def hasElement(atoms: List<&2, Atom>, +name: String) -> Bool:
  match atoms:
    case Nil{}: False{}
    case Con{Atom{e, n}, rest}: String.eq(e, name) || hasElement(rest, name)

def validAtoms(atoms: List<&2, Atom>) -> Bool:
  match atoms:
    case Nil{}: True{}
    case Con{Atom{e, n}, +rest}: Bool.not(hasElement(rest, e)) && validAtoms(rest)

def hasSpecies(catalog: List<&2, Species>, +name: String) -> Bool:
  match catalog:
    case Nil{}: False{}
    case Con{Species{s, c}, rest}: String.eq(s, name) || hasSpecies(rest, name)

def validCatalog(catalog: List<&2, Species>) -> Bool:
  match catalog:
    case Nil{}: True{}
    case Con{Species{s, Composition{atoms, charge}}, +rest}:
      validAtoms(atoms) && Bool.not(hasSpecies(rest, s)) && validCatalog(rest)

def knownTerms(ts: List<&2, Term>, +catalog: List<&2, Species>) -> Bool:
  match ts:
    case Nil{}: True{}
    case Con{Term{s, n}, rest}: hasSpecies(catalog, s) && knownTerms(rest, catalog)

def valid(+catalog: List<&2, Species>, r: Reaction) -> Bool:
  Reaction{a, b} = r
  validCatalog(catalog) && knownTerms(a, catalog) && knownTerms(b, catalog)

def atomCount(atoms: List<&2, Atom>, +element: String) -> Nat:
  match atoms:
    case Nil{}: 0n
    case Con{Atom{e, n}, rest}: countIf(String.eq(e, element), n) + atomCount(rest, element)

# Totals below are arithmetic helpers; checkBalance and the checked residual
# functions validate catalog identity/completeness before accepting a result.
def atomTotal(catalog: List<&2, Species>, +side: List<&2, Term>, +element: String) -> Nat:
  match catalog:
    case Nil{}: 0n
    case Con{Species{s, Composition{atoms, charge}}, rest}:
      coefficient(side, s) * atomCount(atoms, element) + atomTotal(rest, side, element)

def chargeTotal(catalog: List<&2, Species>, +side: List<&2, Term>) -> Integer:
  match catalog:
    case Nil{}: Integer{0n, 0n}
    case Con{Species{s, Composition{atoms, charge}}, rest}:
      integerAdd(integerScale(charge, coefficient(side, s)), chargeTotal(rest, side))

# Traverse every element occurring in the complete catalog, so callers cannot
# accidentally omit an element from a separate finite enumeration.
def balancedElements(atoms: List<&2, Atom>, +catalog: List<&2, Species>, +r: Reaction) -> Bool:
  match atoms:
    case Nil{}: True{}
    case Con{Atom{+e, n}, rest}:
      Nat.is_eq(atomTotal(catalog, reactants(r), e), atomTotal(catalog, products(r), e)) &&
        balancedElements(rest, catalog, r)

def balancedSpecies(species: List<&2, Species>, +catalog: List<&2, Species>, +r: Reaction) -> Bool:
  match species:
    case Nil{}: True{}
    case Con{Species{s, Composition{atoms, charge}}, rest}:
      balancedElements(atoms, catalog, r) && balancedSpecies(rest, catalog, r)

def atomBalancedChecked(ok: Bool, +catalog: List<&2, Species>, r: Reaction) -> Bool:
  match ok:
    case False{}: False{}
    case True{}: balancedSpecies(catalog, catalog, r)

def atomBalanced(+catalog: List<&2, Species>, +r: Reaction) -> Bool:
  atomBalancedChecked(valid(catalog, r), catalog, r)

def chargeBalancedChecked(ok: Bool, +catalog: List<&2, Species>, +r: Reaction) -> Bool:
  match ok:
    case False{}: False{}
    case True{}: integerEq(chargeTotal(catalog, reactants(r)), chargeTotal(catalog, products(r)))

def chargeBalanced(+catalog: List<&2, Species>, +r: Reaction) -> Bool:
  chargeBalancedChecked(valid(catalog, r), catalog, r)

def checkBalance(+catalog: List<&2, Species>, +r: Reaction) -> Bool:
  atoms charge = atomBalanced(catalog, r) chargeBalanced(catalog, r)
  atoms && charge

def atomResidualChecked(ok: Bool, +catalog: List<&2, Species>, +r: Reaction, +element: String) -> Maybe<&2, Integer>:
  match ok:
    case False{}: None{}
    case True{}: Some{Integer{atomTotal(catalog, products(r), element), atomTotal(catalog, reactants(r), element)}}

def atomResidual(+catalog: List<&2, Species>, +r: Reaction, +element: String) -> Maybe<&2, Integer>:
  atomResidualChecked(valid(catalog, r), catalog, r, element)

def chargeResidualChecked(ok: Bool, +catalog: List<&2, Species>, +r: Reaction) -> Maybe<&2, Integer>:
  match ok:
    case False{}: None{}
    case True{}: Some{integerAdd(chargeTotal(catalog, products(r)), integerNegate(chargeTotal(catalog, reactants(r))))}

def chargeResidual(+catalog: List<&2, Species>, +r: Reaction) -> Maybe<&2, Integer>:
  chargeResidualChecked(valid(catalog, r), catalog, r)
