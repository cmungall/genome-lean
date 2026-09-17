import Genome.Coord.Span

namespace Genome

/-- Orientation of a projection; stored coordinates always use the forward space. -/
inductive Strand where
  | plus
  | minus
  deriving DecidableEq, Repr

/-- Reverse a half-open span in its finite ambient coordinate space. -/
def revSpan (x : Span S) : Span S where
  lo := S.length - x.hi
  hi := S.length - x.lo
  ordered := Nat.sub_le_sub_left x.ordered S.length
  bounded := Nat.sub_le _ _

@[simp] theorem revSpan_lo (x : Span S) : (revSpan x).lo = S.length - x.hi := rfl
@[simp] theorem revSpan_hi (x : Span S) : (revSpan x).hi = S.length - x.lo := rfl

@[simp] theorem rev_len (x : Span S) : (revSpan x).len = x.len := by
  have ho := x.ordered
  have hb := x.bounded
  simp only [Span.len, revSpan_lo, revSpan_hi]
  omega

@[simp] theorem rev_involutive (x : Span S) : revSpan (revSpan x) = x := by
  have ho := x.ordered
  have hb := x.bounded
  apply Span.ext <;> simp only [revSpan_lo, revSpan_hi] <;> omega

def revRegion (x : Region S) : Region S where
  span := revSpan x.span
  nonempty := by
    have hn := x.nonempty
    have hb := x.span.bounded
    simp only [revSpan_lo, revSpan_hi]
    omega

@[simp] theorem revRegion_involutive (x : Region S) : revRegion (revRegion x) = x := by
  apply Region.ext
  exact rev_involutive x.span

namespace Strand

/-- View a span in the chosen orientation. -/
def orient (s : Strand) (x : Span S) : Span S :=
  match s with
  | .plus => x
  | .minus => revSpan x

@[simp] theorem orient_len (s : Strand) (x : Span S) : (s.orient x).len = x.len := by
  cases s <;> simp [orient]

@[simp] theorem orient_involutive (s : Strand) (x : Span S) : s.orient (s.orient x) = x := by
  cases s <;> simp [orient]

end Strand
end Genome
