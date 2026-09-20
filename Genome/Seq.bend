# Unambiguous DNA, exact triplets, and the standard nuclear genetic code.
import Base
import ./Coord.bend as C

type Base is Data:
  A{}
  C{}
  G{}
  T{}

type Sequence is Data:
  Sequence{space: C.Space, bases: List<&2, Base>}

type Codon is Data:
  Codon{first: Base, second: Base, third: Base}

type AminoAcid is Data:
  Ala{}
  Arg{}
  Asn{}
  Asp{}
  Cys{}
  Gln{}
  Glu{}
  Gly{}
  His{}
  Ile{}
  Leu{}
  Lys{}
  Met{}
  Phe{}
  Pro{}
  Ser{}
  Thr{}
  Trp{}
  Tyr{}
  Val{}

def complement(b: Base) -> Base:
  match b:
    case A{}: T{}
    case C{}: G{}
    case G{}: C{}
    case T{}: A{}

def baseEq(a: Base, b: Base) -> Bool:
  match a b:
    case A{} A{}: True{}
    case C{} C{}: True{}
    case G{} G{}: True{}
    case T{} T{}: True{}
    case _ _: False{}

def basesEq(a: List<&2, Base>, b: List<&2, Base>) -> Bool:
  match a b:
    case Nil{} Nil{}: True{}
    case Con{a, as} Con{b, bs}: baseEq(a, b) && basesEq(as, bs)
    case _ _: False{}

def length(xs: List<&2, Base>) -> Nat:
  List.length(&2, Base, xs)

def append(xs: List<&2, Base>, ys: List<&2, Base>) -> List<&2, Base>:
  List.append(&2, Base, xs, ys)

def take(xs: List<&2, Base>, n: Nat) -> List<&2, Base>:
  List.take(&2, Base, xs, n)

def drop(xs: List<&2, Base>, n: Nat) -> List<&2, Base>:
  List.drop(&2, Base, xs, n)

def sliceBases(xs: List<&2, Base>, +lo: Nat, hi: Nat) -> List<&2, Base>:
  take(drop(xs, lo), hi - lo)

def complementAll(xs: List<&2, Base>) -> List<&2, Base>:
  match xs:
    case Nil{}: []
    case Con{h, t}: complement(h) <> complementAll(t)

def revcomp(xs: List<&2, Base>) -> List<&2, Base>:
  complementAll(List.reverse(&2, Base, xs))

def orient(s: C.Strand, xs: List<&2, Base>) -> List<&2, Base>:
  match s:
    case C.Plus{}: xs
    case C.Minus{}: revcomp(xs)

def sequenceSpace(s: Sequence) -> C.Space:
  Sequence{space, bases} = s
  space

def sequenceBases(s: Sequence) -> List<&2, Base>:
  Sequence{space, bases} = s
  bases

def valid(s: Sequence) -> Bool:
  Sequence{space, bases} = s
  Nat.is_eq(C.spaceLength(space), length(bases))

def sequenceResult(s: Sequence, ok: Bool) -> Maybe<&2, Sequence>:
  match ok:
    case True{}: Some{s}
    case False{}: None{}

def make(space: C.Space, bases: List<&2, Base>) -> Maybe<&2, Sequence>:
  +s = {Sequence{space, bases} : Sequence}
  sequenceResult(s, valid(s))

def basesResult(xs: List<&2, Base>, ok: Bool) -> Maybe<&2, List<&2, Base>>:
  match ok:
    case True{}: Some{xs}
    case False{}: None{}

def slice(+s: Sequence, +span: C.Span) -> Maybe<&2, List<&2, Base>>:
  basesResult(sliceBases(sequenceBases(s), C.spanLo(span), C.spanHi(span)),
    valid(s) && C.valid(span) && C.spaceEq(sequenceSpace(s), C.spanSpace(span)))

def reverseComplement(+s: Sequence) -> Maybe<&2, Sequence>:
  sequenceResult(Sequence{sequenceSpace(s), revcomp(sequenceBases(s))}, valid(s))

def baseChar(b: Base) -> Char:
  match b:
    case A{}: 'A'
    case C{}: 'C'
    case G{}: 'G'
    case T{}: 'T'

def show(xs: List<&2, Base>) -> String:
  match xs:
    case Nil{}: ""
    case Con{h, t}: SCon{baseChar(h), show(t)}

def parseBase(c: Char) -> Maybe<&2, Base>:
  match c:
    case 'A': Some{A{}}
    case 'C': Some{C{}}
    case 'G': Some{G{}}
    case 'T': Some{T{}}
    case _: None{}

def parse(s: String) -> Maybe<&2, List<&2, Base>>:
  match s:
    case SNil{}: Some{[]}
    case SCon{h, t}:
      do Maybe<&2, List<&2, Base>>:
        b : Base <- parseBase(h)
        rest : List<&2, Base> <- parse(t)
        return b <> rest

def aminoChar(a: AminoAcid) -> Char:
  match a:
    case Ala{}: 'A'
    case Arg{}: 'R'
    case Asn{}: 'N'
    case Asp{}: 'D'
    case Cys{}: 'C'
    case Gln{}: 'Q'
    case Glu{}: 'E'
    case Gly{}: 'G'
    case His{}: 'H'
    case Ile{}: 'I'
    case Leu{}: 'L'
    case Lys{}: 'K'
    case Met{}: 'M'
    case Phe{}: 'F'
    case Pro{}: 'P'
    case Ser{}: 'S'
    case Thr{}: 'T'
    case Trp{}: 'W'
    case Tyr{}: 'Y'
    case Val{}: 'V'

def residueChar(a: Maybe<&2, AminoAcid>) -> Char:
  match a:
    case None{}: '*'
    case Some{aa}: aminoChar(aa)

def showProtein(xs: List<&2, Maybe<&2, AminoAcid>>) -> String:
  match xs:
    case Nil{}: ""
    case Con{h, t}: SCon{residueChar(h), showProtein(t)}

def codonBases(c: Codon) -> List<&2, Base>:
  Codon{a, b, c} = c
  [a, b, c]

# Incomplete terminal codons fail; no trailing fragment is discarded.
def partition(xs: List<&2, Base>) -> Maybe<&2, List<&2, Codon>>:
  match xs:
    case Nil{}: Some{[]}
    case Con{a, Con{b, Con{c, rest}}}:
      do Maybe<&2, List<&2, Codon>>:
        tail : List<&2, Codon> <- partition(rest)
        return Codon{a, b, c} <> tail
    case _: None{}

def flatten(cs: List<&2, Codon>) -> List<&2, Base>:
  match cs:
    case Nil{}: []
    case Con{c, rest}: append(codonBases(c), flatten(rest))

# NCBI translation table 1, internal codon assignments; stops are None.
# https://www.ncbi.nlm.nih.gov/Taxonomy/Utils/wprintgc.cgi?chapter=tgencodes#SG1
def standard(codon: Codon) -> Maybe<&2, AminoAcid>:
  Codon{a, b, c} = codon
  match a b c:
    case T{} T{} T{}: Some{Phe{}}
    case T{} T{} C{}: Some{Phe{}}
    case T{} T{} A{}: Some{Leu{}}
    case T{} T{} G{}: Some{Leu{}}
    case T{} C{} _: Some{Ser{}}
    case T{} A{} T{}: Some{Tyr{}}
    case T{} A{} C{}: Some{Tyr{}}
    case T{} A{} A{}: None{}
    case T{} A{} G{}: None{}
    case T{} G{} T{}: Some{Cys{}}
    case T{} G{} C{}: Some{Cys{}}
    case T{} G{} A{}: None{}
    case T{} G{} G{}: Some{Trp{}}
    case C{} T{} _: Some{Leu{}}
    case C{} C{} _: Some{Pro{}}
    case C{} A{} T{}: Some{His{}}
    case C{} A{} C{}: Some{His{}}
    case C{} A{} A{}: Some{Gln{}}
    case C{} A{} G{}: Some{Gln{}}
    case C{} G{} _: Some{Arg{}}
    case A{} T{} T{}: Some{Ile{}}
    case A{} T{} C{}: Some{Ile{}}
    case A{} T{} A{}: Some{Ile{}}
    case A{} T{} G{}: Some{Met{}}
    case A{} C{} _: Some{Thr{}}
    case A{} A{} T{}: Some{Asn{}}
    case A{} A{} C{}: Some{Asn{}}
    case A{} A{} A{}: Some{Lys{}}
    case A{} A{} G{}: Some{Lys{}}
    case A{} G{} T{}: Some{Ser{}}
    case A{} G{} C{}: Some{Ser{}}
    case A{} G{} A{}: Some{Arg{}}
    case A{} G{} G{}: Some{Arg{}}
    case G{} T{} _: Some{Val{}}
    case G{} C{} _: Some{Ala{}}
    case G{} A{} T{}: Some{Asp{}}
    case G{} A{} C{}: Some{Asp{}}
    case G{} A{} A{}: Some{Glu{}}
    case G{} A{} G{}: Some{Glu{}}
    case G{} G{} _: Some{Gly{}}

# A template accepts a custom total code without copying an affine closure.
def translateCodons(~code: Codon -> Maybe<&2, AminoAcid>, cs: List<&2, Codon>) -> List<&2, Maybe<&2, AminoAcid>>:
  match cs:
    case Nil{}: []
    case Con{c, rest}: code(c) <> translateCodons(~code, rest)

def translateDNA(~code: Codon -> Maybe<&2, AminoAcid>, xs: List<&2, Base>) -> Maybe<&2, List<&2, Maybe<&2, AminoAcid>>>:
  do Maybe<&2, List<&2, Maybe<&2, AminoAcid>>>:
    cs : List<&2, Codon> <- partition(xs)
    return translateCodons(~code, cs)
