import Genome.Coord.Space
import Mathlib.Data.Nat.Basic
import Mathlib.Order.Basic

namespace Genome

/-- A bounded half-open interval. Empty spans represent edit boundaries. -/
@[ext] structure Span (S : Space) where
  /-- Inclusive lower boundary in zero-based coordinates. -/
  lo : Nat
  /-- Exclusive upper boundary; equality with `lo` represents an empty span. -/
  hi : Nat
  /-- The lower boundary does not lie after the upper boundary. -/
  ordered : lo ≤ hi
  /-- The upper boundary lies within the coordinate space. -/
  bounded : hi ≤ S.length
  deriving DecidableEq, Repr

/-- Allen relations apply only to nonempty spans. -/
@[ext] structure Region (S : Space) where
  /-- The bounded half-open span occupied by this region. -/
  span : Span S
  /-- A region occupies at least one base position. -/
  nonempty : span.lo < span.hi
  deriving DecidableEq, Repr

namespace Span

def len (x : Span S) : Nat := x.hi - x.lo
def contains (x y : Span S) : Prop := x.lo ≤ y.lo ∧ y.hi ≤ x.hi
def Mem (x : Span S) (p : Nat) : Prop := x.lo ≤ p ∧ p < x.hi
def overlaps (x y : Span S) : Prop := max x.lo y.lo < min x.hi y.hi
def disjoint (x y : Span S) : Prop := ¬ x.overlaps y
def abuts (x y : Span S) : Prop := x.hi = y.lo

instance (x y : Span S) : Decidable (x.contains y) := inferInstanceAs (Decidable (_ ∧ _))
instance (x : Span S) (p : Nat) : Decidable (x.Mem p) := inferInstanceAs (Decidable (_ ∧ _))
instance (x y : Span S) : Decidable (x.overlaps y) := inferInstanceAs (Decidable (_ < _))
instance (x y : Span S) : Decidable (x.disjoint y) := inferInstanceAs (Decidable (¬ _))
instance (x y : Span S) : Decidable (x.abuts y) := inferInstanceAs (Decidable (_ = _))

@[simp] theorem len_eq_zero (x : Span S) : x.len = 0 ↔ x.lo = x.hi := by
  have h := x.ordered
  simp only [len]
  omega

theorem lo_le_length (x : Span S) : x.lo ≤ S.length :=
  x.ordered.trans x.bounded

@[simp] theorem contains_refl (x : Span S) : x.contains x := ⟨le_rfl, le_rfl⟩

theorem contains_trans {x y z : Span S} (hxy : x.contains y) (hyz : y.contains z) :
    x.contains z := ⟨hxy.1.trans hyz.1, hyz.2.trans hxy.2⟩

theorem contains_antisymm {x y : Span S} (hxy : x.contains y) (hyx : y.contains x) :
    x = y := by
  apply Span.ext
  · exact Nat.le_antisymm hxy.1 hyx.1
  · exact Nat.le_antisymm hyx.2 hxy.2

theorem mem_of_contains {x y : Span S} {p : Nat} (hxy : x.contains y) (hp : y.Mem p) :
    x.Mem p := ⟨hxy.1.trans hp.1, hp.2.trans_le hxy.2⟩

theorem overlaps_comm (x y : Span S) : x.overlaps y ↔ y.overlaps x := by
  simp only [overlaps, max_comm, min_comm]

theorem overlaps_iff_common_point (x y : Span S) :
    x.overlaps y ↔ ∃ p, x.Mem p ∧ y.Mem p := by
  simp only [overlaps, Mem]
  constructor
  · intro h
    refine ⟨max x.lo y.lo, ?_⟩
    omega
  · rintro ⟨p, hp, hq⟩
    omega

theorem disjoint_comm (x y : Span S) : x.disjoint y ↔ y.disjoint x :=
  not_congr (overlaps_comm x y)

theorem abuts_disjoint {x y : Span S} (h : x.abuts y) : x.disjoint y := by
  simp only [abuts] at h
  simp only [disjoint, overlaps]
  omega

theorem empty_disjoint {x y : Span S} (h : x.len = 0) : x.disjoint y := by
  have he := (len_eq_zero x).mp h
  simp only [disjoint, overlaps]
  omega

theorem contains_len_le {x y : Span S} (h : x.contains y) : y.len ≤ x.len := by
  have ho := y.ordered
  simp only [contains, len] at *
  omega

/-- Concatenate two abutting spans, including empty boundary spans. -/
def append (x y : Span S) (h : x.abuts y) : Span S where
  lo := x.lo
  hi := y.hi
  ordered := by
    have hx := x.ordered
    have hy := y.ordered
    simp only [abuts] at h
    omega
  bounded := y.bounded

@[simp] theorem append_lo (x y : Span S) (h : x.abuts y) : (x.append y h).lo = x.lo := rfl
@[simp] theorem append_hi (x y : Span S) (h : x.abuts y) : (x.append y h).hi = y.hi := rfl

@[simp] theorem append_len (x y : Span S) (h : x.abuts y) :
    (x.append y h).len = x.len + y.len := by
  have hx := x.ordered
  have hy := y.ordered
  simp only [len, append_lo, append_hi]
  simp only [abuts] at h
  omega

end Span

namespace Region

theorem len_pos (x : Region S) : 0 < x.span.len := by
  have h := x.nonempty
  simp only [Span.len]
  omega

theorem overlaps_iff_endpoints (x y : Region S) :
    x.span.overlaps y.span ↔ x.span.lo < y.span.hi ∧ y.span.lo < x.span.hi := by
  have hx := x.nonempty
  have hy := y.nonempty
  simp only [Span.overlaps]
  omega

end Region
end Genome
