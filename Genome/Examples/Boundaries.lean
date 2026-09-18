import Genome.Assembly.Chain
import Genome.Seq.ReverseComplement

namespace Genome.Examples.Boundaries

private def source : Space := ⟨"boundary-source", 20⟩
private def target : Space := ⟨"boundary-target", 30⟩

private def interval : Span source := ⟨2, 8, by decide, by decide⟩
private def interiorPoint : Span source := ⟨5, 5, by decide, by decide⟩

/-- An insertion point is not a nonempty overlap, even when inside an interval. -/
theorem interiorPoint_does_not_overlap_interval : ¬ interiorPoint.overlaps interval := by decide
theorem interval_does_not_overlap_interiorPoint : ¬ interval.overlaps interiorPoint := by decide
theorem interiorPoint_disjoint_interval : interiorPoint.disjoint interval := by decide
theorem interval_contains_interiorPoint : interval.contains interiorPoint := by decide
theorem interiorPoint_length_zero : interiorPoint.len = 0 := by decide

private def startPoint : Span source := ⟨0, 0, by decide, by decide⟩
private def endPoint : Span source := ⟨20, 20, by decide, by decide⟩
private def whole : Span source := ⟨0, 20, by decide, by decide⟩
private def prefixSpan : Span source := ⟨0, 4, by decide, by decide⟩
private def suffix : Span source := ⟨16, 20, by decide, by decide⟩

theorem reverse_startPoint : revSpan startPoint = endPoint := by decide
theorem reverse_endPoint : revSpan endPoint = startPoint := by decide
theorem reverse_whole : revSpan whole = whole := by decide
theorem reverse_prefix : revSpan prefixSpan = suffix := by decide
theorem reverse_suffix : revSpan suffix = prefixSpan := by decide

private def plusBlock : BlockMap source target where
  src := ⟨interval, by decide⟩
  dst := ⟨⟨10, 16, by decide, by decide⟩, by decide⟩
  strand := .plus
  same_len := by decide

private def minusBlock : BlockMap source target := { plusBlock with strand := .minus }
private def exactEnd : Span source := ⟨7, 8, by decide, by decide⟩
private def rightBoundary : Span source := ⟨8, 8, by decide, by decide⟩
private def leftBoundary : Span source := ⟨2, 2, by decide, by decide⟩

theorem plus_maps_interval : plusBlock.mapSpan interval = some ⟨10, 16, by decide, by decide⟩ := by decide
theorem minus_maps_interval : minusBlock.mapSpan interval = some ⟨10, 16, by decide, by decide⟩ := by decide
theorem plus_maps_exactEnd : plusBlock.mapSpan exactEnd = some ⟨15, 16, by decide, by decide⟩ := by decide
theorem minus_maps_exactEnd : minusBlock.mapSpan exactEnd = some ⟨10, 11, by decide, by decide⟩ := by decide

/-- Empty edits at either endpoint remain valid boundaries and reverse orientation. -/
theorem plus_maps_rightBoundary : plusBlock.mapSpan rightBoundary = some ⟨16, 16, by decide, by decide⟩ := by decide
theorem minus_maps_rightBoundary : minusBlock.mapSpan rightBoundary = some ⟨10, 10, by decide, by decide⟩ := by decide
theorem plus_maps_leftBoundary : plusBlock.mapSpan leftBoundary = some ⟨10, 10, by decide, by decide⟩ := by decide
theorem minus_maps_leftBoundary : minusBlock.mapSpan leftBoundary = some ⟨16, 16, by decide, by decide⟩ := by decide

private def laterBlock : BlockMap source target where
  src := ⟨⟨10, 13, by decide, by decide⟩, by decide⟩
  dst := ⟨⟨20, 23, by decide, by decide⟩, by decide⟩
  strand := .plus
  same_len := by decide

private def gappedChain : AssemblyChain source target := ⟨[plusBlock, laterBlock]⟩
private def crossing : Span source := ⟨7, 11, by decide, by decide⟩
private def gap : Span source := ⟨8, 10, by decide, by decide⟩
private def gapPoint : Span source := ⟨9, 9, by decide, by decide⟩
private def outside : Span source := ⟨0, 1, by decide, by decide⟩

theorem block_rejects_crossing : plusBlock.mapSpan crossing = none := by decide
theorem chain_rejects_crossing : gappedChain.mapSpan crossing = none := by decide
theorem chain_rejects_gap : gappedChain.mapSpan gap = none := by decide
theorem chain_rejects_gapPoint : gappedChain.mapSpan gapPoint = none := by decide
theorem chain_rejects_outside : gappedChain.mapSpan outside = none := by decide
theorem chain_maps_exactEnd : gappedChain.mapSpan exactEnd = some ⟨15, 16, by decide, by decide⟩ := by decide

/-- Equal destinations do not eliminate the ambiguity of two distinct block hits. -/
private def duplicatedChain : AssemblyChain source target := ⟨[plusBlock, plusBlock]⟩

theorem duplicated_candidates_count : (duplicatedChain.candidates interval).length = 2 := by decide
theorem duplicated_rejects_interval : duplicatedChain.mapSpan interval = none := by decide
theorem duplicated_rejects_boundary : duplicatedChain.mapSpan rightBoundary = none := by decide

/-- A duplicate interior subregion is ambiguous even if only one block contains
the entire input. Full-span candidates are therefore diagnostic, not decisive. -/
private def interiorDuplicate : BlockMap source target where
  src := ⟨⟨4, 6, by decide, by decide⟩, by decide⟩
  dst := ⟨⟨24, 26, by decide, by decide⟩, by decide⟩
  strand := .plus
  same_len := by decide

private def partiallyDuplicatedChain : AssemblyChain source target :=
  ⟨[plusBlock, interiorDuplicate]⟩

theorem partial_duplicate_candidates_count : (partiallyDuplicatedChain.candidates interval).length = 1 := by decide
theorem partial_duplicate_source_hits_count : (partiallyDuplicatedChain.sourceHits interval).length = 2 := by decide
theorem partial_duplicate_rejects_interval : partiallyDuplicatedChain.mapSpan interval = none := by decide

/-- Merely touching another block's boundary shares no bases with a nonempty span. -/
private def adjacentBlock : BlockMap source target where
  src := ⟨⟨8, 10, by decide, by decide⟩, by decide⟩
  dst := ⟨⟨16, 18, by decide, by decide⟩, by decide⟩
  strand := .plus
  same_len := by decide

private def adjacentChain : AssemblyChain source target := ⟨[plusBlock, adjacentBlock]⟩

theorem adjacent_source_hits_count : (adjacentChain.sourceHits interval).length = 1 := by decide
theorem adjacent_maps_interval : adjacentChain.mapSpan interval = some ⟨10, 16, by decide, by decide⟩ := by decide
theorem adjacent_maps_exactEnd : adjacentChain.mapSpan exactEnd = some ⟨15, 16, by decide, by decide⟩ := by decide

/-- An empty span at the shared boundary has two possible owning blocks. -/
theorem adjacent_boundary_source_hits_count : (adjacentChain.sourceHits rightBoundary).length = 2 := by decide
theorem adjacent_rejects_boundary : adjacentChain.mapSpan rightBoundary = none := by decide

end Genome.Examples.Boundaries
