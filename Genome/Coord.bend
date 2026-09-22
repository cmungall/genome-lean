# Named, finite, forward coordinate spaces. All public predicates reject
# malformed spans and mismatched spaces; empty spans are geometric boundaries.
import Base

type Space is Data:
  Space{name: String, length: Nat}

type Span is Data:
  Span{space: Space, lo: Nat, hi: Nat}

type Strand is Data:
  Plus{}
  Minus{}

def spaceName(s: Space) -> String:
  Space{name, length} = s
  name

def spaceLength(s: Space) -> Nat:
  Space{name, length} = s
  length

def spaceEq(a: Space, b: Space) -> Bool:
  Space{an, al} = a
  Space{bn, bl} = b
  String.eq(an, bn) && Nat.is_eq(al, bl)

def spanSpace(x: Span) -> Space:
  Span{s, lo, hi} = x
  s

def spanLo(x: Span) -> Nat:
  Span{s, lo, hi} = x
  lo

def spanHi(x: Span) -> Nat:
  Span{s, lo, hi} = x
  hi

def spanLength(x: Span) -> Nat:
  Span{s, lo, hi} = x
  hi - lo

def valid(x: Span) -> Bool:
  Span{s, +lo, +hi} = x
  (lo <= hi) && (hi <= spaceLength(s))

def region(+x: Span) -> Bool:
  valid(x) && (spanLo(x) < spanHi(x))

def compatible(+x: Span, +y: Span) -> Bool:
  valid(x) && valid(y) && spaceEq(spanSpace(x), spanSpace(y))

def isEq(+x: Span, +y: Span) -> Bool:
  compatible(x, y) && Nat.is_eq(spanLo(x), spanLo(y)) && Nat.is_eq(spanHi(x), spanHi(y))

def contains(+x: Span, +y: Span) -> Bool:
  compatible(x, y) && (spanLo(x) <= spanLo(y)) && (spanHi(y) <= spanHi(x))

def mem(+x: Span, +p: Nat) -> Bool:
  valid(x) && (spanLo(x) <= p) && (p < spanHi(x))

def overlaps(+x: Span, +y: Span) -> Bool:
  compatible(x, y) && (Nat.max(spanLo(x), spanLo(y)) < Nat.min(spanHi(x), spanHi(y)))

def disjoint(+x: Span, +y: Span) -> Bool:
  compatible(x, y) && Bool.not(overlaps(x, y))

def abuts(+x: Span, +y: Span) -> Bool:
  compatible(x, y) && Nat.is_eq(spanHi(x), spanLo(y))

def makeResult(+x: Span, ok: Bool) -> Maybe<&2, Span>:
  match ok:
    case True{}: Some{x}
    case False{}: None{}

def make(s: Space, lo: Nat, hi: Nat) -> Maybe<&2, Span>:
  +x = {Span{s, lo, hi} : Span}
  makeResult(x, valid(x))

def makeRegion(s: Space, lo: Nat, hi: Nat) -> Maybe<&2, Span>:
  +x = {Span{s, lo, hi} : Span}
  makeResult(x, region(x))

def append(+x: Span, +y: Span) -> Maybe<&2, Span>:
  makeResult(Span{spanSpace(x), spanLo(x), spanHi(y)}, abuts(x, y))

def reverse(+x: Span) -> Maybe<&2, Span>:
  +n = spaceLength(spanSpace(x))
  makeResult(Span{spanSpace(x), n - spanHi(x), n - spanLo(x)}, valid(x))

def orient(s: Strand, +x: Span) -> Maybe<&2, Span>:
  match s:
    case Plus{}: makeResult(x, valid(x))
    case Minus{}: reverse(x)

def strandEq(a: Strand, b: Strand) -> Bool:
  match a b:
    case Plus{} Plus{}: True{}
    case Minus{} Minus{}: True{}
    case _ _: False{}

type AllenRel is Data:
  Before{}
  Meets{}
  Overlaps{}
  Starts{}
  During{}
  Finishes{}
  Equal{}
  FinishedBy{}
  Contains{}
  StartedBy{}
  OverlappedBy{}
  MetBy{}
  After{}

def converse(r: AllenRel) -> AllenRel:
  match r:
    case Before{}: After{}
    case Meets{}: MetBy{}
    case Overlaps{}: OverlappedBy{}
    case Starts{}: StartedBy{}
    case During{}: Contains{}
    case Finishes{}: FinishedBy{}
    case Equal{}: Equal{}
    case FinishedBy{}: Finishes{}
    case Contains{}: During{}
    case StartedBy{}: Starts{}
    case OverlappedBy{}: Overlaps{}
    case MetBy{}: Meets{}
    case After{}: Before{}

# A separate endpoint specification used to check the classifier.
def holdsEndpoints(r: AllenRel, +a: Nat, +b: Nat, +c: Nat, +d: Nat) -> Bool:
  match r:
    case Before{}: b < c
    case Meets{}: Nat.is_eq(b, c)
    case Overlaps{}: (a < c) && (c < b) && (b < d)
    case Starts{}: Nat.is_eq(a, c) && (b < d)
    case During{}: (c < a) && (b < d)
    case Finishes{}: (c < a) && Nat.is_eq(b, d)
    case Equal{}: Nat.is_eq(a, c) && Nat.is_eq(b, d)
    case FinishedBy{}: (a < c) && Nat.is_eq(b, d)
    case Contains{}: (a < c) && (d < b)
    case StartedBy{}: Nat.is_eq(a, c) && (d < b)
    case OverlappedBy{}: (c < a) && (a < d) && (d < b)
    case MetBy{}: Nat.is_eq(d, a)
    case After{}: d < a

def holds(r: AllenRel, +x: Span, +y: Span) -> Bool:
  compatible(x, y) && region(x) && region(y) &&
    holdsEndpoints(r, spanLo(x), spanHi(x), spanLo(y), spanHi(y))

def classifyLeft(order: Cmp) -> AllenRel:
  match order:
    case LT{}: Overlaps{}
    case EQ{}: FinishedBy{}
    case GT{}: Contains{}

def classifyEqual(order: Cmp) -> AllenRel:
  match order:
    case LT{}: Starts{}
    case EQ{}: Equal{}
    case GT{}: StartedBy{}

def classifyRight(order: Cmp) -> AllenRel:
  match order:
    case LT{}: During{}
    case EQ{}: Finishes{}
    case GT{}: OverlappedBy{}

def classifyEnd(order: Cmp, b: Nat, d: Nat) -> AllenRel:
  match order:
    case LT{}: classifyRight(Nat.cmp(b, d))
    case EQ{}: MetBy{}
    case GT{}: After{}

def classifyStart(order: Cmp, a: Nat, b: Nat, +d: Nat) -> AllenRel:
  match order:
    case LT{}: classifyLeft(Nat.cmp(b, d))
    case EQ{}: classifyEqual(Nat.cmp(b, d))
    case GT{}: classifyEnd(Nat.cmp(a, d), b, d)

def classifyGap(order: Cmp, +a: Nat, b: Nat, c: Nat, d: Nat) -> AllenRel:
  match order:
    case LT{}: Before{}
    case EQ{}: Meets{}
    case GT{}: classifyStart(Nat.cmp(a, c), a, b, d)

def classifyChecked(ok: Bool, +x: Span, +y: Span) -> Maybe<&2, AllenRel>:
  match ok:
    case False{}: None{}
    case True{}:
      Some{classifyGap(Nat.cmp(spanHi(x), spanLo(y)), spanLo(x), spanHi(x), spanLo(y), spanHi(y))}

def classifyAllen(+x: Span, +y: Span) -> Maybe<&2, AllenRel>:
  classifyChecked(compatible(x, y) && region(x) && region(y), x, y)

type GIA is Data:
  Upstream{}
  Downstream{}
  Adjacent{}
  Intersects{}
  Includes{}
  Within{}
  Prefix{}
  Suffix{}
  Coextensive{}
  Disjoint{}

def giaEndpoints(r: GIA, +a: Nat, +b: Nat, +c: Nat, +d: Nat) -> Bool:
  match r:
    case Upstream{}: b <= c
    case Downstream{}: d <= a
    case Adjacent{}: Nat.is_eq(b, c) || Nat.is_eq(d, a)
    case Intersects{}: (a < d) && (c < b)
    case Includes{}: (a <= c) && (d <= b)
    case Within{}: (c <= a) && (b <= d)
    case Prefix{}: Nat.is_eq(a, c) && (b <= d)
    case Suffix{}: (c <= a) && Nat.is_eq(b, d)
    case Coextensive{}: Nat.is_eq(a, c) && Nat.is_eq(b, d)
    case Disjoint{}: (b <= c) || (d <= a)

def gia(r: GIA, +x: Span, +y: Span) -> Bool:
  compatible(x, y) && region(x) && region(y) &&
    giaEndpoints(r, spanLo(x), spanHi(x), spanLo(y), spanHi(y))
