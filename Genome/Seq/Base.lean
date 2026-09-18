import Genome.Coord.Span

namespace Genome

/-- The unambiguous DNA alphabet. RNA and ambiguity codes are outside version 0.1. -/
inductive Base where
  /-- Adenine. -/
  | A
  /-- Cytosine. -/
  | C
  /-- Guanine. -/
  | G
  /-- Thymine. -/
  | T
  deriving DecidableEq, Repr, Inhabited

namespace Base

def complement : Base → Base
  | A => T
  | C => G
  | G => C
  | T => A

@[simp] theorem complement_involutive (b : Base) : b.complement.complement = b := by
  cases b <;> rfl

end Base

/-- DNA whose length agrees with its coordinate space. -/
@[ext] structure Sequence (S : Space) where
  /-- DNA bases stored in the forward orientation of the coordinate space. -/
  bases : List Base
  /-- The stored number of bases agrees with the length of the coordinate space. -/
  length_eq : bases.length = S.length
  deriving DecidableEq, Repr

namespace Sequence

/-- Extract the bases in a bounded half-open interval. Empty spans give the empty list. -/
def slice (seq : Sequence S) (span : Span S) : List Base :=
  (seq.bases.drop span.lo).take span.len

@[simp] theorem slice_len (seq : Sequence S) (span : Span S) :
    (seq.slice span).length = span.len := by
  simp only [slice, List.length_take, List.length_drop, seq.length_eq]
  apply Nat.min_eq_left
  have hb := span.bounded
  unfold Span.len
  omega

theorem slice_length (seq : Sequence S) (span : Span S) :
    (seq.slice span).length = span.len := slice_len seq span

/-- Adjacent half-open slices concatenate without a duplicated or missing base. -/
theorem slice_abutting (seq : Sequence S) (x y : Span S) (h : x.abuts y) :
    seq.slice x ++ seq.slice y = seq.slice (x.append y h) := by
  have hmid : x.lo + x.len = y.lo := by
    have ho := x.ordered
    simp only [Span.abuts] at h
    simp only [Span.len]
    omega
  simp only [slice, Span.append_lo, Span.append_len, List.take_add, List.drop_drop, hmid]

end Sequence
end Genome
