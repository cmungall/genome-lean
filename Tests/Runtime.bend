# Executed on both JS and native C backends, not only normalized as proofs.
import Base
import ../Genome/Coord.bend as C
import ../Genome/Seq.bend as S
import ../Genome/Transcript.bend as T
import ../Genome/Variant.bend as V
import ../Genome/Assembly.bend as A
import ../Genome/Feature.bend as F
import ../Genome/Examples/ToyTranscript.bend as P
import ../Genome/Examples/MinusTranscript.bend as M
import ../Biochemistry.bend as B
import ../Biochemistry/Examples/ATPHydrolysis.bend as ATP
import ./Acceptance.bend as E

def check(name: String, ok: Bool) -> IO(Unit):
  match ok:
    case True{}: IO.pure(Unit, Unit{})
    case False{}: IO.die(Unit, 1, "FAILED: " ++ name)

def sequenceIs(seq: Maybe<&2, S.Sequence>, expected: String) -> Bool:
  match seq:
    case None{}: False{}
    case Some{s}: String.eq(S.show(S.sequenceBases(s)), expected)

def isFrameshift(effect: Maybe<&2, V.CodingEffect>) -> Bool:
  match effect:
    case Some{V.Frameshift{}}: True{}
    case _: False{}

def isInframe(effect: Maybe<&2, V.CodingEffect>) -> Bool:
  match effect:
    case Some{V.InframeIndel{}}: True{}
    case _: False{}

# Construct the limit arithmetically: a huge unary Nat literal is expensive
# for this compiler to elaborate.
def largestNat() -> Nat:
  +half = Nat.pow(2n, 47n)
  half + (half - 1n)

# Force overflow if rejected data is evaluated before the validation branch.
def highExon() -> T.Exon:
  T.Exon{C.Span{C.Space{"tiny", 3n}, 0n, 3n}, C.Span{C.Space{"offset", 6n}, 3n, 6n}, C.Plus{}}

def largeInvalidCatalog() -> List<&2, B.Species>:
  [B.Species{"x", B.Composition{[B.Atom{"H", largestNat()}, B.Atom{"H", largestNat()}], B.Integer{0n, 0n}}}]

def main() -> IO(Unit):
  do IO<Unit>:
    check("plus splice", sequenceIs(P.mature(), "ATGGCT"))
    check("minus splice", sequenceIs(T.splice(M.transcript(), M.reference()), "GCTTTT"))
    check("synonymous", V.isSynonymous(P.effect()))
    check("minus synonymous", V.isSynonymous(M.classify(M.fullCDS(), M.snv())))
    check("CDS offset", V.isSynonymous(M.classify(M.secondCDS(), M.lowSNV())))
    check("frameshift", isFrameshift(M.classify(M.fullCDS(), M.insertion())))
    check("in-frame insertion", isInframe(M.classify(M.fullCDS(), M.inframeInsertion())))
    check("assembly partial duplicate", Maybe.is_none(&2, C.Span,
      A.mapChain(E.chain([E.block(C.Plus{}), E.interiorDuplicate()]), E.span(2n, 8n))))
    check("empty overlap", Bool.not(C.overlaps(E.span(5n, 5n), E.span(2n, 8n))))
    check("ontology synonymy", F.realizes(F.Variant{P.transcript(), P.cds(), P.reference(), P.snv()}, F.SynonymousVariant{}))
    check("ATP balance", B.checkBalance(ATP.catalog(), ATP.hydrolysis()))
    check("missing water", Bool.not(B.checkBalance(ATP.catalog(), ATP.missingWater())))
    check("missing proton", Bool.not(B.checkBalance(ATP.catalog(), ATP.missingProton())))
    check("signed residual", E.doValue(B.chargeResidual(ATP.catalog(), ATP.missingProton()), B.Integer{0n, 1n}))
    check("positive scaling", B.checkBalance(ATP.catalog(), B.scale(ATP.hydrolysis(), 7n)))
    check("zero scaling", B.checkBalance(ATP.catalog(), B.scale(ATP.missingProton(), 0n)))
    check("large rejected genomic locus", Maybe.is_none(&2, Nat, T.exonToCDNA(highExon(), largestNat())))
    check("large rejected codon index", Maybe.is_none(&2, C.Span, T.codonRegion(M.fullCDS(), largestNat())))
    check("large rejected block span", Maybe.is_none(&2, C.Span,
      A.mapSpan(E.block(C.Plus{}), C.Span{C.Space{"source", 20n}, largestNat(), largestNat()})))
    check("reject malformed catalog before summing", Bool.not(B.checkBalance(largeInvalidCatalog(),
      B.Reaction{[B.Term{"x", 1n}], [B.Term{"x", 1n}]})))
    IO.print("20 compiled Bend checks passed.")
