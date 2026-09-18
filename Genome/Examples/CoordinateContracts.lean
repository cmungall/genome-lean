import Genome.Examples.AllenRelations

/-!
# Base positions, strand orientation, and interval predicates

These expected coordinates distinguish a base position from an insertion boundary,
and inclusive GIA predicates from the strict Allen relations underneath them.
-/

namespace Genome.Examples.CoordinateContracts

open AllenRelations

/-- A `Locus` names an existing base, using zero-based coordinates. -/
private def firstBase : Locus space := ⟨0, by decide⟩
private def lastBase : Locus space := ⟨11, by decide⟩

theorem first_and_last_base_indices : firstBase.val = 0 ∧ lastBase.val = 11 := by decide

/-- Coordinate 12 is a legal empty-span boundary, but never a base of this space. -/
theorem terminal_boundary_is_not_a_locus (p : Locus space) : p.val ≠ 12 := by
  have h := p.isLt
  change p.val < 12 at h
  omega

theorem empty_space_has_no_locus (p : Locus emptySpace) : False := by
  have h := p.isLt
  change p.val < 0 at h
  omega

theorem reverse_noncentral_region :
    revRegion startedByRegion = interval 6 8 (by decide) (by decide) := by decide

theorem plus_orientation_preserves_coordinates :
    Strand.plus.orient startedByRegion.span = ⟨4, 6, by decide, by decide⟩ := by decide

theorem minus_orientation_reverses_coordinates :
    Strand.minus.orient startedByRegion.span = ⟨6, 8, by decide, by decide⟩ := by decide

theorem orientation_of_terminal_boundary :
    Strand.plus.orient finalBoundary = ⟨12, 12, by decide, by decide⟩ ∧
    Strand.minus.orient finalBoundary = ⟨0, 0, by decide, by decide⟩ := by decide

/-- The compatibility spelling retains inclusive intersection, including equality. -/
theorem overlapping_accepts_intersection_containment_and_equality :
    GIA.overlapping anchor overlapsRegion ∧ GIA.overlapping anchor containsRegion ∧
      GIA.overlapping anchor anchor := by decide

theorem overlapping_rejects_abutment_and_separation :
    ¬ GIA.overlapping anchor meetsRegion ∧ ¬ GIA.overlapping anchor beforeRegion := by decide

theorem within_accepts_strict_prefix_suffix_and_equal_cases :
    GIA.within containsRegion anchor ∧ GIA.within startedByRegion anchor ∧
      GIA.within finishedByRegion anchor ∧ GIA.within anchor anchor := by decide

theorem within_rejects_partial_overlap_and_outer_interval :
    ¬ GIA.within overlapsRegion anchor ∧ ¬ GIA.within duringRegion anchor := by decide

theorem downstream_accepts_gap_and_abutment :
    GIA.downstream beforeRegion anchor ∧ GIA.downstream meetsRegion anchor := by decide

theorem downstream_rejects_overlap_and_reverse_order :
    ¬ GIA.downstream overlapsRegion anchor ∧ ¬ GIA.downstream anchor meetsRegion := by decide

theorem coextensive_requires_both_endpoints :
    GIA.coextensive anchor anchor ∧ ¬ GIA.coextensive anchor startsRegion ∧
      ¬ GIA.coextensive anchor finishesRegion := by decide

theorem disjoint_accepts_gap_and_abutment_in_both_orders :
    GIA.disjoint anchor beforeRegion ∧ GIA.disjoint beforeRegion anchor ∧
      GIA.disjoint anchor meetsRegion ∧ GIA.disjoint meetsRegion anchor := by decide

theorem disjoint_rejects_overlap_containment_and_equality :
    ¬ GIA.disjoint anchor overlapsRegion ∧ ¬ GIA.disjoint anchor containsRegion ∧
      ¬ GIA.disjoint anchor anchor := by decide

/-- Check the complete converse table, rather than only its involution property. -/
theorem allen_converse_table :
    ([.before, .meets, .overlaps, .starts, .during, .finishes, .equal,
      .finishedBy, .contains, .startedBy, .overlappedBy, .metBy, .after] : List AllenRel).map
        AllenRel.converse =
      [.after, .metBy, .overlappedBy, .startedBy, .contains, .finishedBy, .equal,
        .finishes, .during, .starts, .overlaps, .meets, .before] := by decide

end Genome.Examples.CoordinateContracts
