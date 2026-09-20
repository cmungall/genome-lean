# Small structural SO interpretation; gene means one transcript's exact envelope.
import Base
import ./Coord.bend as C
import ./Seq.bend as S
import ./Transcript.bend as T
import ./Variant.bend as V

type Feature is Data:
  Genomic{transcript: T.Transcript, extent: C.Span}
  Coding{cds: T.CDS}
  Variant{transcript: T.Transcript, cds: T.CDS, reference: S.Sequence, edit: V.Edit}

type SOTerm is Data:
  Region{}
  Gene{}
  Transcript{}
  Exon{}
  Intron{}
  CDS{}
  SequenceVariant{}
  SynonymousVariant{}

def support(model: Feature) -> C.Span:
  match model:
    case Genomic{tx, extent}: extent
    case Coding{cds}: T.cdsSpan(cds)
    case Variant{tx, cds, reference, e}: V.editSpan(e)

def valid(model: Feature) -> Bool:
  match model:
    case Genomic{+tx, +extent}:
      T.valid(tx) && C.region(extent) && C.spaceEq(T.genomeSpace(tx), C.spanSpace(extent))
    case Coding{cds}: T.validCDS(cds)
    case Variant{+tx, +cds, +reference, +e}:
      T.valid(tx) && T.validCDS(cds) && S.valid(reference) && V.valid(e) &&
        C.spaceEq(T.genomeSpace(tx), S.sequenceSpace(reference)) &&
        C.spaceEq(T.genomeSpace(tx), C.spanSpace(V.editSpan(e))) &&
        C.spaceEq(T.cdnaSpace(tx), C.spanSpace(T.cdsSpan(cds)))

def containsExons(es: List<&2, T.Exon>, +extent: C.Span) -> Bool:
  match es:
    case Nil{}: True{}
    case Con{e, rest}: C.contains(extent, T.genomic(e)) && containsExons(rest, extent)

def hasStart(es: List<&2, T.Exon>, +p: Nat) -> Bool:
  match es:
    case Nil{}: False{}
    case Con{e, rest}: Nat.is_eq(C.spanLo(T.genomic(e)), p) || hasStart(rest, p)

def hasEnd(es: List<&2, T.Exon>, +p: Nat) -> Bool:
  match es:
    case Nil{}: False{}
    case Con{e, rest}: Nat.is_eq(C.spanHi(T.genomic(e)), p) || hasEnd(rest, p)

def envelope(+tx: T.Transcript, +extent: C.Span) -> Bool:
  T.valid(tx) && C.region(extent) && containsExons(T.exons(tx), extent) &&
    hasStart(T.exons(tx), C.spanLo(extent)) && hasEnd(T.exons(tx), C.spanHi(extent))

def exonMember(es: List<&2, T.Exon>, +extent: C.Span) -> Bool:
  match es:
    case Nil{}: False{}
    case Con{e, rest}: C.isEq(T.genomic(e), extent) || exonMember(rest, extent)

def spanMember(xs: List<&2, C.Span>, +extent: C.Span) -> Bool:
  match xs:
    case Nil{}: False{}
    case Con{x, rest}: C.isEq(x, extent) || spanMember(rest, extent)

def interpret(term: SOTerm, model: Feature) -> Bool:
  match term model:
    case Region{} model: C.region(support(model))
    case Gene{} Genomic{tx, extent}: envelope(tx, extent)
    case Transcript{} Genomic{tx, extent}: envelope(tx, extent)
    case Exon{} Genomic{tx, extent}: exonMember(T.exons(tx), extent)
    case Intron{} Genomic{tx, extent}: spanMember(T.intronsFrom(T.exons(tx)), extent)
    case CDS{} Coding{cds}: T.validCDS(cds)
    case SequenceVariant{} Variant{tx, cds, reference, +e}:
      V.referenceMatches(e, reference) && Bool.not(S.basesEq(V.referenceAllele(e), V.alternateAllele(e)))
    case SynonymousVariant{} Variant{tx, cds, reference, e}:
      V.isSynonymous(V.classifyCodingEffect(~S.standard, tx, cds, reference, e))
    case _ _: False{}

def realizes(+model: Feature, term: SOTerm) -> Bool:
  valid(model) && interpret(term, model)
