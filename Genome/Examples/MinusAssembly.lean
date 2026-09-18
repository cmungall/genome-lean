import Genome.Assembly.Chain

/-!
# Reverse-oriented assembly mapping at gaps and boundaries

Source [2,8) maps to target [10,16) in reverse orientation. A neighboring
source block [8,10) maps to target [8,10), so the shared source boundary maps to
target boundary 10 from either side. It remains ambiguous which block owns an
empty input there, even though both target coordinates agree.
-/

namespace Genome.Examples.MinusAssembly

private def source : Space := ⟨"minus-assembly-source", 20⟩
private def target : Space := ⟨"minus-assembly-target", 30⟩

private def block : BlockMap source target where
  src := ⟨⟨2, 8, by decide, by decide⟩, by decide⟩
  dst := ⟨⟨10, 16, by decide, by decide⟩, by decide⟩
  strand := .minus
  same_len := by decide

private def laterBlock : BlockMap source target where
  src := ⟨⟨10, 13, by decide, by decide⟩, by decide⟩
  dst := ⟨⟨20, 23, by decide, by decide⟩, by decide⟩
  strand := .minus
  same_len := by decide

private def gappedChain : AssemblyChain source target := ⟨[block, laterBlock]⟩

theorem minus_chain_maps_first_base :
    gappedChain.mapSpan ⟨2, 3, by decide, by decide⟩ =
      some ⟨15, 16, by decide, by decide⟩ := by decide

theorem minus_chain_maps_last_base :
    gappedChain.mapSpan ⟨7, 8, by decide, by decide⟩ =
      some ⟨10, 11, by decide, by decide⟩ := by decide

theorem minus_chain_maps_later_block :
    gappedChain.mapSpan ⟨10, 11, by decide, by decide⟩ =
      some ⟨22, 23, by decide, by decide⟩ := by decide

theorem minus_chain_maps_isolated_end_boundary :
    gappedChain.mapSpan ⟨8, 8, by decide, by decide⟩ =
      some ⟨10, 10, by decide, by decide⟩ := by decide

theorem minus_chain_rejects_gap :
    gappedChain.mapSpan ⟨8, 10, by decide, by decide⟩ = none := by decide

theorem minus_chain_rejects_gap_point :
    gappedChain.mapSpan ⟨9, 9, by decide, by decide⟩ = none := by decide

theorem minus_chain_rejects_gap_crossing :
    gappedChain.mapSpan ⟨7, 11, by decide, by decide⟩ = none := by decide

theorem minus_chain_rejects_outside_span :
    gappedChain.mapSpan ⟨0, 1, by decide, by decide⟩ = none := by decide

private def adjacentBlock : BlockMap source target where
  src := ⟨⟨8, 10, by decide, by decide⟩, by decide⟩
  dst := ⟨⟨8, 10, by decide, by decide⟩, by decide⟩
  strand := .minus
  same_len := by decide

private def adjacentChain : AssemblyChain source target := ⟨[block, adjacentBlock]⟩

theorem minus_adjacent_chain_maps_left_last_base :
    adjacentChain.mapSpan ⟨7, 8, by decide, by decide⟩ =
      some ⟨10, 11, by decide, by decide⟩ := by decide

theorem minus_adjacent_chain_maps_right_first_base :
    adjacentChain.mapSpan ⟨8, 9, by decide, by decide⟩ =
      some ⟨9, 10, by decide, by decide⟩ := by decide

theorem minus_shared_boundary_has_two_source_hits :
    (adjacentChain.sourceHits ⟨8, 8, by decide, by decide⟩).length = 2 := by decide

theorem minus_shared_boundary_rejected_despite_same_destination :
    block.mapSpan ⟨8, 8, by decide, by decide⟩ = some ⟨10, 10, by decide, by decide⟩ ∧
    adjacentBlock.mapSpan ⟨8, 8, by decide, by decide⟩ = some ⟨10, 10, by decide, by decide⟩ ∧
    adjacentChain.mapSpan ⟨8, 8, by decide, by decide⟩ = none := by decide

theorem minus_inverse_recovers_source_base :
    block.inverse.mapSpan ⟨10, 11, by decide, by decide⟩ =
      some ⟨7, 8, by decide, by decide⟩ := by decide

theorem minus_inverse_recovers_source_boundary :
    block.inverse.mapSpan ⟨16, 16, by decide, by decide⟩ =
      some ⟨2, 2, by decide, by decide⟩ := by decide

private def plusBlock : BlockMap source target := { block with strand := .plus }

theorem plus_inverse_recovers_source_base :
    plusBlock.inverse.mapSpan ⟨10, 11, by decide, by decide⟩ =
      some ⟨2, 3, by decide, by decide⟩ := by decide

theorem inverse_rejects_target_outside_block :
    block.inverse.mapSpan ⟨9, 11, by decide, by decide⟩ = none ∧
    plusBlock.inverse.mapSpan ⟨9, 11, by decide, by decide⟩ = none := by decide

end Genome.Examples.MinusAssembly
