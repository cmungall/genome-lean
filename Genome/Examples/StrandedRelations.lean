import Genome.Coord.Stranded
import Genome.Examples.MinusTranscript
import Genome.Feature.Basic

namespace Genome.Examples.StrandedRelations

open MinusTranscript GIA

private def envelope : Region genome := ⟨⟨1, 11, by decide, by decide⟩, by decide⟩
private def lowFlank : Region genome := ⟨⟨0, 1, by decide, by decide⟩, by decide⟩
private def highFlank : Region genome := ⟨⟨11, 12, by decide, by decide⟩, by decide⟩

theorem actual_transcript_envelope : TranscriptEnvelope transcript envelope := by decide

theorem minus_high_is_upstream : upstreamOf transcript.strand highFlank envelope := by decide
theorem minus_low_is_downstream : downstreamOf transcript.strand lowFlank envelope := by decide
theorem minus_low_not_upstream : ¬ upstreamOf transcript.strand lowFlank envelope := by decide
theorem minus_high_not_downstream :
    ¬ downstreamOf transcript.strand highFlank envelope := by decide

/-- Forward-coordinate order alone gives the opposite answer on the minus strand. -/
theorem high_not_forward_upstream : ¬ upstream highFlank envelope := by decide
theorem high_forward_downstream : downstream highFlank envelope := by decide

theorem plus_low_is_upstream : upstreamOf .plus lowFlank envelope := by decide
theorem plus_high_is_downstream : downstreamOf .plus highFlank envelope := by decide
theorem plus_high_not_upstream : ¬ upstreamOf .plus highFlank envelope := by decide
theorem plus_low_not_downstream : ¬ downstreamOf .plus lowFlank envelope := by decide

theorem minus_upstream_uses_reversed_geometry :
    upstream (revRegion highFlank) (revRegion envelope) :=
  (upstreamOf_minus_iff_reversed highFlank envelope).mp minus_high_is_upstream

theorem minus_downstream_uses_reversed_geometry :
    downstream (revRegion lowFlank) (revRegion envelope) :=
  (downstreamOf_minus_iff_reversed lowFlank envelope).mp minus_low_is_downstream

end Genome.Examples.StrandedRelations
