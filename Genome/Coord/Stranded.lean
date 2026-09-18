import Genome.Coord.GIA
import Genome.Strand

namespace Genome.GIA

/-- Biological upstream relative to the supplied strand; abutment is included.
Stored coordinates remain in the forward assembly orientation. -/
def upstreamOf (strand : Strand) (x y : Region S) : Prop :=
  match strand with
  | .plus => upstream x y
  | .minus => downstream x y

/-- Biological downstream relative to the supplied strand; abutment is included. -/
def downstreamOf (strand : Strand) (x y : Region S) : Prop :=
  match strand with
  | .plus => downstream x y
  | .minus => upstream x y

instance (strand : Strand) (x y : Region S) : Decidable (upstreamOf strand x y) := by
  cases strand <;> dsimp [upstreamOf] <;> infer_instance

instance (strand : Strand) (x y : Region S) : Decidable (downstreamOf strand x y) := by
  cases strand <;> dsimp [downstreamOf] <;> infer_instance

@[simp] theorem upstreamOf_plus (x y : Region S) :
    upstreamOf .plus x y ↔ upstream x y := Iff.rfl

@[simp] theorem upstreamOf_minus (x y : Region S) :
    upstreamOf .minus x y ↔ downstream x y := Iff.rfl

@[simp] theorem downstreamOf_plus (x y : Region S) :
    downstreamOf .plus x y ↔ downstream x y := Iff.rfl

@[simp] theorem downstreamOf_minus (x y : Region S) :
    downstreamOf .minus x y ↔ upstream x y := Iff.rfl

theorem upstreamOf_iff_endpoints (strand : Strand) (x y : Region S) :
    upstreamOf strand x y ↔ match strand with
      | .plus => x.span.hi ≤ y.span.lo
      | .minus => y.span.hi ≤ x.span.lo := by
  cases strand
  · exact upstream_iff_endpoints x y
  · exact downstream_iff_endpoints x y

theorem downstreamOf_iff_endpoints (strand : Strand) (x y : Region S) :
    downstreamOf strand x y ↔ match strand with
      | .plus => y.span.hi ≤ x.span.lo
      | .minus => x.span.hi ≤ y.span.lo := by
  cases strand
  · exact downstream_iff_endpoints x y
  · exact upstream_iff_endpoints x y

theorem upstreamOf_iff_downstreamOf (strand : Strand) (x y : Region S) :
    upstreamOf strand x y ↔ downstreamOf strand y x := by
  cases strand
  · exact upstream_iff_downstream x y
  · exact downstream_iff_upstream x y

/-- Minus-strand upstream is forward upstream after reversing both regions. -/
theorem upstreamOf_minus_iff_reversed (x y : Region S) :
    upstreamOf .minus x y ↔ upstream (revRegion x) (revRegion y) := by
  rw [upstreamOf_minus, downstream_iff_endpoints, upstream_iff_endpoints]
  change y.span.hi ≤ x.span.lo ↔ S.length - x.span.lo ≤ S.length - y.span.hi
  have hx := x.span.ordered.trans x.span.bounded
  have hy := y.span.bounded
  omega

/-- Minus-strand downstream is forward downstream after reversing both regions. -/
theorem downstreamOf_minus_iff_reversed (x y : Region S) :
    downstreamOf .minus x y ↔ downstream (revRegion x) (revRegion y) := by
  rw [downstreamOf_minus, upstream_iff_endpoints, downstream_iff_endpoints]
  change x.span.hi ≤ y.span.lo ↔ S.length - y.span.lo ≤ S.length - x.span.hi
  have hx := x.span.bounded
  have hy := y.span.ordered.trans y.span.bounded
  omega

end Genome.GIA
