import Genome.Transcript.CDS
import Genome.Variant.Edit

namespace Genome

/-- Evidence-bearing feature contexts, rather than asserted ontology labels.
Genomic features are interpreted relative to a checked transcript chain; coding
features carry a valid CDS; variants carry the reference sequence and edit. -/
inductive FeatureModel where
  | genomic {G Tx : Space} (transcript : Transcript G Tx) (extent : Region G)
  | coding {Tx : Space} (cds : CDS Tx)
  | variant {G Tx : Space} (transcript : Transcript G Tx) (cds : CDS Tx)
      (reference : Sequence G) (edit : Edit G)

namespace FeatureModel

/-- The coordinate space and span supporting a modeled feature.
A variant support may be empty, since insertions occupy boundaries. -/
def support : FeatureModel → Σ S : Space, Span S
  | .genomic (G := G) _ extent => ⟨G, extent.span⟩
  | .coding (Tx := Tx) cds => ⟨Tx, cds.span.span⟩
  | .variant (G := G) _ _ _ edit => ⟨G, edit.span⟩

end FeatureModel

/-- A transcript's genomic envelope contains every exon and has both endpoints
attained by exons. Endpoint witnesses make this an exact envelope, not padding. -/
def TranscriptEnvelope (tx : Transcript G Tx) (extent : Region G) : Prop :=
  tx.exons ≠ [] ∧
  (∀ e ∈ tx.exons, extent.span.contains e.genomic.span) ∧
  (∃ e ∈ tx.exons, extent.span.lo = e.genomic.span.lo) ∧
  (∃ e ∈ tx.exons, extent.span.hi = e.genomic.span.hi)

instance (tx : Transcript G Tx) (extent : Region G) :
    Decidable (TranscriptEnvelope tx extent) := by
  unfold TranscriptEnvelope
  infer_instance

/-- Version 0.1 models a gene locus only in the single-transcript case, with the
transcript's exact genomic envelope. This structural interpretation makes no
claim to capture all SO gene semantics, gene function, or alternative isoforms. -/
def SingleTranscriptGene (tx : Transcript G Tx) (extent : Region G) : Prop :=
  TranscriptEnvelope tx extent

instance (tx : Transcript G Tx) (extent : Region G) :
    Decidable (SingleTranscriptGene tx extent) := by
  unfold SingleTranscriptGene
  infer_instance

end Genome
