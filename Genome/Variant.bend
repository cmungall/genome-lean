# Abstract replacements in forward coordinates, with exact reference checks.
import Base
import ./Coord.bend as C
import ./Seq.bend as S
import ./Transcript.bend as T
import ./Assembly.bend as A

type Edit is Data:
  Edit{span: C.Span, ref: List<&2, S.Base>, alt: List<&2, S.Base>}

type EditKind is Data:
  SNV{}
  Insertion{}
  Deletion{}
  Unsupported{}

type CodingEffect is Data:
  Synonymous{}
  AminoAcidChange{}
  Frameshift{}
  InframeIndel{}

type Change is Data:
  Change{before: List<&2, S.Base>, after: List<&2, S.Base>}

def editSpan(e: Edit) -> C.Span:
  Edit{x, r, a} = e
  x

def referenceAllele(e: Edit) -> List<&2, S.Base>:
  Edit{x, r, a} = e
  r

def alternateAllele(e: Edit) -> List<&2, S.Base>:
  Edit{x, r, a} = e
  a

def valid(+e: Edit) -> Bool:
  C.valid(editSpan(e)) && Nat.is_eq(C.spanLength(editSpan(e)), S.length(referenceAllele(e)))

def editResult(e: Edit, ok: Bool) -> Maybe<&2, Edit>:
  match ok:
    case True{}: Some{e}
    case False{}: None{}

def make(x: C.Span, r: List<&2, S.Base>, a: List<&2, S.Base>) -> Maybe<&2, Edit>:
  +e = {Edit{x, r, a} : Edit}
  editResult(e, valid(e))

def kindLengths(refLen: Nat, altLen: Nat) -> EditKind:
  match refLen altLen:
    case 0n _: Insertion{}
    case _ 0n: Deletion{}
    case 1n 1n: SNV{}
    case _ _: Unsupported{}

def kindChecked(ok: Bool, +e: Edit) -> EditKind:
  match ok:
    case False{}: Unsupported{}
    case True{}: kindLengths(S.length(referenceAllele(e)), S.length(alternateAllele(e)))

def kind(+e: Edit) -> EditKind:
  kindChecked(valid(e) && Bool.not(S.basesEq(referenceAllele(e), alternateAllele(e))), e)

def supported(k: EditKind) -> Bool:
  match k:
    case Unsupported{}: False{}
    case _: True{}

def referenceMatches(+e: Edit, +reference: S.Sequence) -> Bool:
  valid(e) && S.valid(reference) && C.spaceEq(C.spanSpace(editSpan(e)), S.sequenceSpace(reference)) &&
    S.basesEq(referenceAllele(e), S.sliceBases(S.sequenceBases(reference), C.spanLo(editSpan(e)), C.spanHi(editSpan(e))))

def apply(+e: Edit, +reference: S.Sequence) -> Maybe<&2, List<&2, S.Base>>:
  S.basesResult(S.append(S.take(S.sequenceBases(reference), C.spanLo(editSpan(e))),
    S.append(alternateAllele(e), S.drop(S.sequenceBases(reference), C.spanHi(editSpan(e))))),
    referenceMatches(e, reference))

def guard(ok: Bool) -> Maybe<&2, Unit>:
  match ok:
    case True{}: Some{Unit{}}
    case False{}: None{}

# Insertions must be strictly interior; a boundary has no implicit splice side.
def interiorInsertion(+e: Edit, +extent: C.Span) -> Bool:
  Bool.not(Nat.is_eq(C.spanLength(editSpan(e)), 0n)) ||
    ((C.spanLo(extent) < C.spanLo(editSpan(e))) && (C.spanLo(editSpan(e)) < C.spanHi(extent)))

def projectExon(+e: Edit, +exon: T.Exon) -> Maybe<&2, Edit>:
  do Maybe<&2, Edit>:
    guard(valid(e) && T.validExon(exon) && interiorInsertion(e, T.genomic(exon)))
    mapped : C.Span <- A.mapSpan(T.block(exon), editSpan(e))
    return Edit{mapped, S.orient(T.strand(exon), referenceAllele(e)), S.orient(T.strand(exon), alternateAllele(e))}

def addProjection(hit: Maybe<&2, Edit>, rest: List<&2, Edit>) -> List<&2, Edit>:
  match hit:
    case None{}: rest
    case Some{e}: e <> rest

def projections(es: List<&2, T.Exon>, +e: Edit) -> List<&2, Edit>:
  match es:
    case Nil{}: []
    case Con{exon, rest}: addProjection(projectExon(e, exon), projections(rest, e))

def uniqueProjection(hits: List<&2, Edit>) -> Maybe<&2, Edit>:
  match hits:
    case Con{e, Nil{}}: Some{e}
    case _: None{}

def projectTranscript(+e: Edit, +tx: T.Transcript) -> Maybe<&2, Edit>:
  do Maybe<&2, Edit>:
    guard(valid(e) && T.valid(tx) && C.spaceEq(C.spanSpace(editSpan(e)), T.genomeSpace(tx)))
    uniqueProjection(projections(T.exons(tx), e))

def classifyEqual(equalProtein: Bool, equalLength: Bool) -> CodingEffect:
  match equalProtein equalLength:
    case True{} _: Synonymous{}
    case False{} True{}: AminoAcidChange{}
    case False{} False{}: InframeIndel{}

def classifyProteins(before: Maybe<&2, List<&2, Maybe<&2, S.AminoAcid>>>,
    after: Maybe<&2, List<&2, Maybe<&2, S.AminoAcid>>>, sameLength: Bool) -> Maybe<&2, CodingEffect>:
  match before after:
    case None{} _: None{}
    case Some{bp} None{}: Some{Frameshift{}}
    case Some{bp} Some{ap}: Some{classifyEqual(String.eq(S.showProtein(bp), S.showProtein(ap)), sameLength)}

def classifySequences(~code: S.Codon -> Maybe<&2, S.AminoAcid>, +before: List<&2, S.Base>, +after: List<&2, S.Base>) -> Maybe<&2, CodingEffect>:
  bp ap = S.translateDNA(~code, before) S.translateDNA(~code, after)
  classifyProteins(bp, ap, Nat.is_eq(S.length(before), S.length(after)))

def codingChange(+tx: T.Transcript, +cds: T.CDS, +reference: S.Sequence, +e: Edit) -> Maybe<&2, Change>:
  do Maybe<&2, Change>:
    guard(referenceMatches(e, reference) && supported(kind(e)))
    +projected : Edit <- projectTranscript(e, tx)
    +mature : S.Sequence <- T.splice(tx, reference)
    guard(referenceMatches(projected, mature) && T.validCDS(cds) &&
      C.contains(T.cdsSpan(cds), editSpan(projected)) && interiorInsertion(projected, T.cdsSpan(cds)))
    +before : List<&2, S.Base> <- T.cdsBases(cds, mature)
    +offset : Nat = C.spanLo(editSpan(projected)) - C.spanLo(T.cdsSpan(cds))
    return Change{before, S.append(S.take(before, offset),
      S.append(alternateAllele(projected), S.drop(before, offset + S.length(referenceAllele(projected)))))}

def classifyChange(~code: S.Codon -> Maybe<&2, S.AminoAcid>, change: Change) -> Maybe<&2, CodingEffect>:
  Change{before, after} = change
  classifySequences(~code, before, after)

def classifyCodingEffect(~code: S.Codon -> Maybe<&2, S.AminoAcid>, tx: T.Transcript, cds: T.CDS,
    reference: S.Sequence, e: Edit) -> Maybe<&2, CodingEffect>:
  do Maybe<&2, CodingEffect>:
    change : Change <- codingChange(tx, cds, reference, e)
    classifyChange(~code, change)

def isSynonymous(effect: Maybe<&2, CodingEffect>) -> Bool:
  match effect:
    case Some{Synonymous{}}: True{}
    case _: False{}

def synonymousProteins(a: Maybe<&2, List<&2, Maybe<&2, S.AminoAcid>>>,
    b: Maybe<&2, List<&2, Maybe<&2, S.AminoAcid>>>) -> Bool:
  match a b:
    case Some{ap} Some{bp}: String.eq(S.showProtein(ap), S.showProtein(bp))
    case _ _: False{}

def synonymous(~code: S.Codon -> Maybe<&2, S.AminoAcid>, before: List<&2, S.Base>, after: List<&2, S.Base>) -> Bool:
  synonymousProteins(S.translateDNA(~code, before), S.translateDNA(~code, after))
