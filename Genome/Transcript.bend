# Exons tile cDNA exactly in transcription order. CDS regions are phase zero.
import Base
import ./Coord.bend as C
import ./Seq.bend as S
import ./Assembly.bend as A

type Exon is Data:
  Exon{genomic: C.Span, cdna: C.Span, strand: C.Strand}

type Transcript is Data:
  Transcript{genome: C.Space, cdna: C.Space, strand: C.Strand, exons: List<&2, Exon>}

type CDS is Data:
  CDS{span: C.Span}

def genomic(e: Exon) -> C.Span:
  Exon{g, t, s} = e
  g

def cdna(e: Exon) -> C.Span:
  Exon{g, t, s} = e
  t

def strand(e: Exon) -> C.Strand:
  Exon{g, t, s} = e
  s

def block(e: Exon) -> A.Block:
  Exon{g, t, s} = e
  A.Block{g, t, s}

def validExon(e: Exon) -> Bool:
  A.valid(block(e))

def genomeSpace(tx: Transcript) -> C.Space:
  Transcript{g, t, s, es} = tx
  g

def cdnaSpace(tx: Transcript) -> C.Space:
  Transcript{g, t, s, es} = tx
  t

def exons(tx: Transcript) -> List<&2, Exon>:
  Transcript{g, t, s, es} = tx
  es

def ordered(s: C.Strand, prev: C.Span, next: C.Span) -> Bool:
  match s:
    case C.Plus{}: C.spanHi(prev) <= C.spanLo(next)
    case C.Minus{}: C.spanHi(next) <= C.spanLo(prev)

def follows(prev: Maybe<&2, C.Span>, next: C.Span, s: C.Strand) -> Bool:
  match prev:
    case None{}: True{}
    case Some{p}: ordered(s, p, next)

# Ordered consecutive nonempty exons imply pairwise genomic disjointness.
def validExons(es: List<&2, Exon>, +g: C.Space, +t: C.Space, +s: C.Strand,
    offset: Nat, prev: Maybe<&2, C.Span>) -> Bool:
  match es:
    case Nil{}: Nat.is_eq(offset, C.spaceLength(t))
    case Con{+e, rest}:
      validExon(e) && C.spaceEq(C.spanSpace(genomic(e)), g) &&
        C.spaceEq(C.spanSpace(cdna(e)), t) && C.strandEq(strand(e), s) &&
        Nat.is_eq(C.spanLo(cdna(e)), offset) && follows(prev, genomic(e), s) &&
        validExons(rest, g, t, s, C.spanHi(cdna(e)), Some{genomic(e)})

def valid(tx: Transcript) -> Bool:
  Transcript{g, t, s, es} = tx
  validExons(es, g, t, s, 0n, None{})

def transcriptResult(tx: Transcript, ok: Bool) -> Maybe<&2, Transcript>:
  match ok:
    case True{}: Some{tx}
    case False{}: None{}

def make(g: C.Space, t: C.Space, s: C.Strand, es: List<&2, Exon>) -> Maybe<&2, Transcript>:
  +tx = {Transcript{g, t, s, es} : Transcript}
  transcriptResult(tx, valid(tx))

def cdnaCoord(e: Exon, +p: Nat) -> Nat:
  Exon{+g, t, s} = e
  match s:
    case C.Plus{}: C.spanLo(t) + (p - C.spanLo(g))
    case C.Minus{}: C.spanLo(t) + (C.spanHi(g) - 1n - p)

def genomicCoord(e: Exon, +p: Nat) -> Nat:
  Exon{+g, t, s} = e
  match s:
    case C.Plus{}: C.spanLo(g) + (p - C.spanLo(t))
    case C.Minus{}: C.spanHi(g) - 1n - (p - C.spanLo(t))

def natResult(n: Nat, ok: Bool) -> Maybe<&2, Nat>:
  match ok:
    case True{}: Some{n}
    case False{}: None{}

def cdnaPointChecked(ok: Bool, e: Exon, p: Nat) -> Maybe<&2, Nat>:
  match ok:
    case False{}: None{}
    case True{}: Some{cdnaCoord(e, p)}

def exonToCDNA(+e: Exon, +p: Nat) -> Maybe<&2, Nat>:
  cdnaPointChecked(validExon(e) && C.mem(genomic(e), p), e, p)

def genomicPointChecked(ok: Bool, e: Exon, p: Nat) -> Maybe<&2, Nat>:
  match ok:
    case False{}: None{}
    case True{}: Some{genomicCoord(e, p)}

def exonToGenomic(+e: Exon, +p: Nat) -> Maybe<&2, Nat>:
  genomicPointChecked(validExon(e) && C.mem(cdna(e), p), e, p)

def firstNat(hit: Maybe<&2, Nat>, rest: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match hit:
    case None{}: rest
    case Some{p}: Some{p}

def projectCDNA(es: List<&2, Exon>, +p: Nat) -> Maybe<&2, Nat>:
  match es:
    case Nil{}: None{}
    case Con{e, rest}: firstNat(exonToCDNA(e, p), projectCDNA(rest, p))

def projectGenomic(es: List<&2, Exon>, +p: Nat) -> Maybe<&2, Nat>:
  match es:
    case Nil{}: None{}
    case Con{e, rest}: firstNat(exonToGenomic(e, p), projectGenomic(rest, p))

def checkedNat(ok: Bool, hit: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match ok:
    case True{}: hit
    case False{}: None{}

def toCDNA(+tx: Transcript, p: Nat) -> Maybe<&2, Nat>:
  checkedNat(valid(tx), projectCDNA(exons(tx), p))

def toGenomic(+tx: Transcript, p: Nat) -> Maybe<&2, Nat>:
  checkedNat(valid(tx), projectGenomic(exons(tx), p))

def exonBases(e: Exon, reference: S.Sequence) -> List<&2, S.Base>:
  Exon{+g, t, s} = e
  S.orient(s, S.sliceBases(S.sequenceBases(reference), C.spanLo(g), C.spanHi(g)))

def spliceBases(es: List<&2, Exon>, +reference: S.Sequence) -> List<&2, S.Base>:
  match es:
    case Nil{}: []
    case Con{e, rest}:
      head tail = exonBases(e, reference) spliceBases(rest, reference)
      S.append(head, tail)

def splice(+tx: Transcript, +reference: S.Sequence) -> Maybe<&2, S.Sequence>:
  S.sequenceResult(S.Sequence{cdnaSpace(tx), spliceBases(exons(tx), reference)},
    valid(tx) && S.valid(reference) && C.spaceEq(genomeSpace(tx), S.sequenceSpace(reference)))

def intronBetween(+a: Exon, +b: Exon) -> Maybe<&2, C.Span>:
  Exon{+g, t, s} = a
  match s:
    case C.Plus{}: C.makeRegion(C.spanSpace(g), C.spanHi(g), C.spanLo(genomic(b)))
    case C.Minus{}: C.makeRegion(C.spanSpace(g), C.spanHi(genomic(b)), C.spanLo(g))

def intronsTail(es: List<&2, Exon>, +prev: Exon) -> List<&2, C.Span>:
  match es:
    case Nil{}: []
    case Con{+e, rest}: A.addCandidate(intronBetween(prev, e), intronsTail(rest, e))

def intronsFrom(es: List<&2, Exon>) -> List<&2, C.Span>:
  match es:
    case Nil{}: []
    case Con{e, rest}: intronsTail(rest, e)

def intronsChecked(ok: Bool, tx: Transcript) -> Maybe<&2, List<&2, C.Span>>:
  match ok:
    case True{}: Some{intronsFrom(exons(tx))}
    case False{}: None{}

def introns(+tx: Transcript) -> Maybe<&2, List<&2, C.Span>>:
  intronsChecked(valid(tx), tx)

def cdsSpan(c: CDS) -> C.Span:
  CDS{span} = c
  span

def validCDS(+c: CDS) -> Bool:
  C.region(cdsSpan(c)) && Nat.is_eq(C.spanLength(cdsSpan(c)) % 3n, 0n)

def cdsResult(c: CDS, ok: Bool) -> Maybe<&2, CDS>:
  match ok:
    case True{}: Some{c}
    case False{}: None{}

def makeCDS(span: C.Span) -> Maybe<&2, CDS>:
  +c = {CDS{span} : CDS}
  cdsResult(c, validCDS(c))

def cdsBases(+c: CDS, +seq: S.Sequence) -> Maybe<&2, List<&2, S.Base>>:
  S.basesResult(S.sliceBases(S.sequenceBases(seq), C.spanLo(cdsSpan(c)), C.spanHi(cdsSpan(c))),
    validCDS(c) && S.valid(seq) && C.spaceEq(C.spanSpace(cdsSpan(c)), S.sequenceSpace(seq)))

def codonCount(c: CDS) -> Nat:
  C.spanLength(cdsSpan(c)) / 3n

def codonIndex(+c: CDS, +offset: Nat) -> Maybe<&2, Nat>:
  natResult(offset / 3n, validCDS(c) && (offset < C.spanLength(cdsSpan(c))))

def codonOffset(offset: Nat) -> Nat:
  offset % 3n

def codonRegionChecked(ok: Bool, +c: CDS, i: Nat) -> Maybe<&2, C.Span>:
  match ok:
    case False{}: None{}
    case True{}:
      +start = C.spanLo(cdsSpan(c)) + 3n * i
      Some{C.Span{C.spanSpace(cdsSpan(c)), start, start + 3n}}

def codonRegion(+c: CDS, +i: Nat) -> Maybe<&2, C.Span>:
  codonRegionChecked(validCDS(c) && (i < codonCount(c)), c, i)

def codons(c: CDS, seq: S.Sequence) -> Maybe<&2, List<&2, S.Codon>>:
  do Maybe<&2, List<&2, S.Codon>>:
    xs : List<&2, S.Base> <- cdsBases(c, seq)
    S.partition(xs)

def codonAt(c: CDS, seq: S.Sequence, i: Nat) -> Maybe<&2, S.Codon>:
  do Maybe<&2, S.Codon>:
    cs : List<&2, S.Codon> <- codons(c, seq)
    List.get(&2, S.Codon, cs, i)

def translate(~code: S.Codon -> Maybe<&2, S.AminoAcid>, c: CDS, seq: S.Sequence) -> Maybe<&2, List<&2, Maybe<&2, S.AminoAcid>>>:
  do Maybe<&2, List<&2, Maybe<&2, S.AminoAcid>>>:
    cs : List<&2, S.Codon> <- codons(c, seq)
    return S.translateCodons(~code, cs)
