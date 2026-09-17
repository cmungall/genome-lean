import Genome.Strand

namespace Genome

/-- A single, ungapped, orientation-aware assembly alignment block. -/
structure BlockMap (A B : Space) where
  src : Region A
  dst : Region B
  strand : Strand
  same_len : src.span.len = dst.span.len
  deriving Repr

namespace BlockMap

/-- Transport a span known to lie entirely in the source block. -/
def mapContained (b : BlockMap A B) (x : Span A) (h : b.src.span.contains x) : Span B :=
  match b.strand with
  | .plus =>
    { lo := b.dst.span.lo + (x.lo - b.src.span.lo)
      hi := b.dst.span.lo + (x.hi - b.src.span.lo)
      ordered := by have := x.ordered; omega
      bounded := by
        have := b.same_len; have := b.dst.span.bounded
        have := b.src.span.ordered; have := b.dst.span.ordered
        have := x.ordered
        dsimp [Span.contains] at h
        dsimp [Span.len] at *
        omega }
  | .minus =>
    { lo := b.dst.span.hi - (x.hi - b.src.span.lo)
      hi := b.dst.span.hi - (x.lo - b.src.span.lo)
      ordered := by have := x.ordered; omega
      bounded := by have := b.dst.span.bounded; omega }

theorem mapContained_len (b : BlockMap A B) (x : Span A)
    (h : b.src.span.contains x) : (b.mapContained x h).len = x.len := by
  have := b.same_len
  have := b.src.span.ordered
  have := b.dst.span.ordered
  have := x.ordered
  dsimp [Span.contains] at h
  dsimp [Span.len] at *
  cases hs : b.strand <;> simp [mapContained, hs] <;> omega

theorem mapContained_in_dst (b : BlockMap A B) (x : Span A)
    (h : b.src.span.contains x) : b.dst.span.contains (b.mapContained x h) := by
  have := b.same_len
  have := b.src.span.ordered
  have := b.dst.span.ordered
  have := x.ordered
  dsimp [Span.contains] at h
  dsimp [Span.len] at *
  cases hs : b.strand <;> simp [mapContained, hs, Span.contains] <;> omega

/-- Crossing a block boundary is unsupported, including crossings into gaps. -/
def mapSpan (b : BlockMap A B) (x : Span A) : Option (Span B) :=
  if h : b.src.span.contains x then some (b.mapContained x h) else none

theorem mapSpan_len (b : BlockMap A B) (x : Span A) (y : Span B)
    (h : b.mapSpan x = some y) : y.len = x.len := by
  unfold mapSpan at h
  split at h
  · cases h
    exact mapContained_len _ _ _
  · contradiction

def inverse (b : BlockMap A B) : BlockMap B A :=
  ⟨b.dst, b.src, b.strand, b.same_len.symm⟩

theorem mapContained_inverse (b : BlockMap A B) (x : Span A)
    (h : b.src.span.contains x) :
    b.inverse.mapContained (b.mapContained x h) (b.mapContained_in_dst x h) = x := by
  have := b.same_len
  have := b.src.span.ordered
  have := b.dst.span.ordered
  have := x.ordered
  dsimp [Span.contains] at h
  dsimp [Span.len] at *
  cases hs : b.strand <;> apply Span.ext <;>
    simp [mapContained, inverse, hs] <;> omega

theorem mapSpan_roundtrip (b : BlockMap A B) (x : Span A) (y : Span B)
    (h : b.mapSpan x = some y) : b.inverse.mapSpan y = some x := by
  unfold mapSpan at h
  split at h
  next hc =>
    cases h
    unfold mapSpan
    split
    next => exact congrArg some (b.mapContained_inverse x hc)
    next hd => exact False.elim (hd (b.mapContained_in_dst x hc))
  next => contradiction

end BlockMap
end Genome
