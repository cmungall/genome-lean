# Concrete template instantiations for compiled-backend differential tests.
import Base
import ../Genome/Coord.bend as C
import ../Genome/Transcript.bend as T
import ../Genome/Assembly.bend as A
import ../Genome/Feature.bend as F
import ../Biochemistry.bend as B
import ../Genome.bend as G
import ../Genome/Seq.bend as S
import ../Genome/Variant.bend as V

def translate(xs: List<&2, S.Base>) -> Maybe<&2, List<&2, Maybe<&2, S.AminoAcid>>>:
  S.translateDNA(~S.standard, xs)

def classify(before: List<&2, S.Base>, after: List<&2, S.Base>) -> Maybe<&2, V.CodingEffect>:
  V.classifySequences(~S.standard, before, after)

def synonymous(before: List<&2, S.Base>, after: List<&2, S.Base>) -> Bool:
  V.synonymous(~S.standard, before, after)

def allMethionine(c: S.Codon) -> Maybe<&2, S.AminoAcid>:
  Some{S.Met{}}

def customTranslate(xs: List<&2, S.Base>) -> Maybe<&2, List<&2, Maybe<&2, S.AminoAcid>>>:
  S.translateDNA(~allMethionine, xs)
