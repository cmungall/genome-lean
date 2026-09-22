import Base
import ../Coord.bend as C
import ../Seq.bend as S
import ../Transcript.bend as T
import ../Variant.bend as V

def genome() -> C.Space:
  C.Space{"minus-chromosome", 12n}

def cdna() -> C.Space:
  C.Space{"minus-transcript", 6n}

def reference() -> S.Sequence:
  S.Sequence{genome(), [S.A{}, S.A{}, S.A{}, S.A{}, S.C{}, S.C{}, S.C{}, S.C{}, S.A{}, S.G{}, S.C{}, S.A{}]}

def transcript() -> T.Transcript:
  T.Transcript{genome(), cdna(), C.Minus{}, [
    T.Exon{C.Span{genome(), 8n, 11n}, C.Span{cdna(), 0n, 3n}, C.Minus{}},
    T.Exon{C.Span{genome(), 1n, 4n}, C.Span{cdna(), 3n, 6n}, C.Minus{}}]}

def fullCDS() -> T.CDS:
  T.CDS{C.Span{cdna(), 0n, 6n}}

def secondCDS() -> T.CDS:
  T.CDS{C.Span{cdna(), 3n, 6n}}

def snv() -> V.Edit:
  V.Edit{C.Span{genome(), 8n, 9n}, [S.A{}], [S.G{}]}

def lowSNV() -> V.Edit:
  V.Edit{C.Span{genome(), 1n, 2n}, [S.A{}], [S.G{}]}

def insertion() -> V.Edit:
  V.Edit{C.Span{genome(), 9n, 9n}, [], [S.A{}]}

def inframeInsertion() -> V.Edit:
  V.Edit{C.Span{genome(), 9n, 9n}, [], [S.A{}, S.C{}, S.G{}]}

def classify(cds: T.CDS, edit: V.Edit) -> Maybe<&2, V.CodingEffect>:
  V.classifyCodingEffect(~S.standard, transcript(), cds, reference(), edit)
