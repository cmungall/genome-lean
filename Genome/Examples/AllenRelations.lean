import Genome.Coord.GIA
import Genome.Strand

namespace Genome.Examples.AllenRelations

def space : Space := ⟨"allen-witnesses", 12⟩

/-- A helper whose explicit inequalities make every witness bounded and nonempty. -/
def interval (lo hi : Nat) (ordered : lo < hi) (bounded : hi ≤ 12) : Region space :=
  ⟨⟨lo, hi, Nat.le_of_lt ordered, bounded⟩, ordered⟩

def anchor : Region space := interval 4 8 (by decide) (by decide)
def beforeRegion : Region space := interval 10 12 (by decide) (by decide)
def meetsRegion : Region space := interval 8 12 (by decide) (by decide)
def overlapsRegion : Region space := interval 6 10 (by decide) (by decide)
def startsRegion : Region space := interval 4 10 (by decide) (by decide)
def duringRegion : Region space := interval 2 10 (by decide) (by decide)
def finishesRegion : Region space := interval 2 8 (by decide) (by decide)
def finishedByRegion : Region space := interval 6 8 (by decide) (by decide)
def containsRegion : Region space := interval 5 7 (by decide) (by decide)
def startedByRegion : Region space := interval 4 6 (by decide) (by decide)
def overlappedByRegion : Region space := interval 2 6 (by decide) (by decide)
def metByRegion : Region space := interval 0 4 (by decide) (by decide)
def afterRegion : Region space := interval 0 2 (by decide) (by decide)

theorem classify_before : classifyAllen anchor beforeRegion = .before := by decide
theorem classify_meets : classifyAllen anchor meetsRegion = .meets := by decide
theorem classify_overlaps : classifyAllen anchor overlapsRegion = .overlaps := by decide
theorem classify_starts : classifyAllen anchor startsRegion = .starts := by decide
theorem classify_during : classifyAllen anchor duringRegion = .during := by decide
theorem classify_finishes : classifyAllen anchor finishesRegion = .finishes := by decide
theorem classify_equal : classifyAllen anchor anchor = .equal := by decide
theorem classify_finishedBy : classifyAllen anchor finishedByRegion = .finishedBy := by decide
theorem classify_contains : classifyAllen anchor containsRegion = .contains := by decide
theorem classify_startedBy : classifyAllen anchor startedByRegion = .startedBy := by decide
theorem classify_overlappedBy : classifyAllen anchor overlappedByRegion = .overlappedBy := by decide
theorem classify_metBy : classifyAllen anchor metByRegion = .metBy := by decide
theorem classify_after : classifyAllen anchor afterRegion = .after := by decide

theorem adjacent_is_upstream : GIA.upstream anchor meetsRegion := by decide
theorem adjacent_is_symmetric :
    GIA.adjacent anchor meetsRegion ∧ GIA.adjacent meetsRegion anchor := by decide
theorem upstream_is_directional : ¬ GIA.upstream meetsRegion anchor := by decide
theorem adjacency_excludes_overlap : ¬ GIA.overlaps anchor meetsRegion := by decide
theorem abutment_is_directional :
    anchor.span.abuts meetsRegion.span ∧ ¬ meetsRegion.span.abuts anchor.span := by decide

theorem inclusive_starts : GIA.starts anchor anchor := by decide
theorem inclusive_finishes : GIA.finishes anchor anchor := by decide
theorem strict_allen_starts : ¬ AllenRel.starts.Holds anchor anchor := by decide
theorem strict_allen_finishes : ¬ AllenRel.finishes.Holds anchor anchor := by decide
theorem starts_is_prefix : GIA.starts anchor startsRegion ∧ ¬ GIA.starts startsRegion anchor := by
  decide
theorem finishes_is_suffix :
    GIA.finishes anchor finishesRegion ∧ ¬ GIA.finishes finishesRegion anchor := by decide
theorem containment_includes_overlap :
    GIA.contains anchor containsRegion ∧ GIA.overlaps anchor containsRegion := by decide

def emptyInside : Span space := ⟨6, 6, by decide, by decide⟩
def emptyAtEnd : Span space := ⟨8, 8, by decide, by decide⟩
def finalBoundary : Span space := ⟨12, 12, by decide, by decide⟩

/-- The endpoint-only overlap test needs nonempty regions. -/
theorem interior_empty_does_not_overlap :
    anchor.span.lo < emptyInside.hi ∧ emptyInside.lo < anchor.span.hi ∧
      ¬ anchor.span.overlaps emptyInside := by decide

theorem empty_containment_is_endpoint_containment :
    anchor.span.contains emptyInside ∧ anchor.span.contains emptyAtEnd := by decide

theorem empty_has_no_members (p : Nat) : ¬ emptyInside.Mem p := by
  simp only [Span.Mem, emptyInside]
  omega

theorem final_boundary_has_zero_length : finalBoundary.len = 0 := by decide
theorem final_boundary_is_not_a_base : ¬ (12 < space.length) := by decide
theorem reverse_final_boundary : (revSpan finalBoundary).lo = 0 ∧ (revSpan finalBoundary).hi = 0 := by
  decide

def emptySpace : Space := ⟨"empty", 0⟩

theorem no_region_in_empty_space (x : Region emptySpace) : False := by
  have hn := x.nonempty
  have hb := x.span.bounded
  change x.span.hi ≤ 0 at hb
  omega

end Genome.Examples.AllenRelations
