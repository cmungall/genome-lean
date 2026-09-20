# Public facade for the two end-to-end genomic operations. The imported domain
# modules expose coordinates, sequences, transcripts, variants, assembly and SO.
import Base
import ./Genome/Coord.bend as Coord
import ./Genome/Seq.bend as Seq
import ./Genome/Transcript.bend as Transcript
import ./Genome/Variant.bend as Variant
import ./Genome/Assembly.bend as Assembly
import ./Genome/Feature.bend as Feature

def splice(tx: Transcript.Transcript, reference: Seq.Sequence) -> Maybe<&2, Seq.Sequence>:
  Transcript.splice(tx, reference)

def classifyCodingEffect(tx: Transcript.Transcript, cds: Transcript.CDS,
    reference: Seq.Sequence, edit: Variant.Edit) -> Maybe<&2, Variant.CodingEffect>:
  Variant.classifyCodingEffect(~Seq.standard, tx, cds, reference, edit)

def mapAssembly(chain: Assembly.Chain, span: Coord.Span) -> Maybe<&2, Coord.Span>:
  Assembly.mapChain(chain, span)

def realizes(model: Feature.Feature, term: Feature.SOTerm) -> Bool:
  Feature.realizes(model, term)
