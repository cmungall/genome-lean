import Base
import ../Coord.bend as C
import ../Seq.bend as S
import ../Transcript.bend as T
import ../Variant.bend as V

def genome() -> C.Space:
  C.Space{"toy-chromosome", 12n}

def cdna() -> C.Space:
  C.Space{"toy-transcript", 6n}

def reference() -> S.Sequence:
  S.Sequence{genome(), [S.A{}, S.T{}, S.G{}, S.A{}, S.A{}, S.A{}, S.A{}, S.G{}, S.C{}, S.T{}, S.T{}, S.T{}]}

def transcript() -> T.Transcript:
  T.Transcript{genome(), cdna(), C.Plus{}, [
    T.Exon{C.Span{genome(), 0n, 3n}, C.Span{cdna(), 0n, 3n}, C.Plus{}},
    T.Exon{C.Span{genome(), 7n, 10n}, C.Span{cdna(), 3n, 6n}, C.Plus{}}]}

def cds() -> T.CDS:
  T.CDS{C.Span{cdna(), 0n, 6n}}

def snv() -> V.Edit:
  V.Edit{C.Span{genome(), 9n, 10n}, [S.T{}], [S.C{}]}

def mature() -> Maybe<&2, S.Sequence>:
  T.splice(transcript(), reference())

def effect() -> Maybe<&2, V.CodingEffect>:
  V.classifyCodingEffect(~S.standard, transcript(), cds(), reference(), snv())
