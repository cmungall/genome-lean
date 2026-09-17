import Genome.Assembly.Block

namespace Genome

/-- An assembly map may have gaps or competing blocks. No uniqueness is assumed. -/
structure AssemblyChain (A B : Space) where
  blocks : List (BlockMap A B)

namespace AssemblyChain

/-- Diagnostic projections from blocks containing the entire input. These alone
cannot establish uniqueness: a competing block may overlap only part of the input. -/
def candidates (c : AssemblyChain A B) (x : Span A) : List (Span B) :=
  c.blocks.filterMap (fun b => b.mapSpan x)

/-- Every block sharing any input base is a source hit. For an empty span,
endpoint containment records all blocks that could own that boundary. -/
def sourceHits (c : AssemblyChain A B) (x : Span A) : List (BlockMap A B) :=
  if x.len = 0 then
    c.blocks.filter (fun b => decide (b.src.span.contains x))
  else
    c.blocks.filter (fun b => decide (b.src.span.overlaps x))

/-- Require exactly one source hit and full containment in that block. Partial
duplicate overlaps, gaps, and multi-block crossings are rejected. Coincident
duplicate blocks remain ambiguous, including at empty boundary spans. -/
def mapSpan (c : AssemblyChain A B) (x : Span A) : Option (Span B) :=
  match c.sourceHits x with
  | [b] => b.mapSpan x
  | _ => none

theorem candidates_len (c : AssemblyChain A B) (x : Span A) (y : Span B)
    (h : y ∈ c.candidates x) : y.len = x.len := by
  obtain ⟨b, _, hb⟩ := List.mem_filterMap.mp h
  exact b.mapSpan_len x y hb

/-- A successful projection has one source hit, which maps the entire input. -/
theorem mapSpan_unique_source_hit (c : AssemblyChain A B) (x : Span A) (y : Span B)
    (h : c.mapSpan x = some y) :
    ∃ b, c.sourceHits x = [b] ∧ b.mapSpan x = some y := by
  unfold mapSpan at h
  split at h
  next b hb => exact ⟨b, hb, h⟩
  next => contradiction

theorem mapSpan_len (c : AssemblyChain A B) (x : Span A) (y : Span B)
    (h : c.mapSpan x = some y) : y.len = x.len := by
  obtain ⟨b, _, hb⟩ := mapSpan_unique_source_hit c x y h
  exact b.mapSpan_len x y hb

end AssemblyChain
end Genome
