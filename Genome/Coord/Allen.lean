import Genome.Coord.Span
import Mathlib.Tactic.SplitIfs

namespace Genome

/-- The thirteen mutually exclusive Allen relations on nonempty intervals. -/
inductive AllenRel where
  | before | meets | overlaps | starts | during | finishes | equal
  | finishedBy | contains | startedBy | overlappedBy | metBy | after
  deriving DecidableEq, Repr, Inhabited

namespace AllenRel

def Holds (r : AllenRel) (x y : Region S) : Prop :=
  match r with
  | .before => x.span.hi < y.span.lo
  | .meets => x.span.hi = y.span.lo
  | .overlaps => x.span.lo < y.span.lo ∧ y.span.lo < x.span.hi ∧ x.span.hi < y.span.hi
  | .starts => x.span.lo = y.span.lo ∧ x.span.hi < y.span.hi
  | .during => y.span.lo < x.span.lo ∧ x.span.hi < y.span.hi
  | .finishes => y.span.lo < x.span.lo ∧ x.span.hi = y.span.hi
  | .equal => x.span.lo = y.span.lo ∧ x.span.hi = y.span.hi
  | .finishedBy => x.span.lo < y.span.lo ∧ x.span.hi = y.span.hi
  | .contains => x.span.lo < y.span.lo ∧ y.span.hi < x.span.hi
  | .startedBy => x.span.lo = y.span.lo ∧ y.span.hi < x.span.hi
  | .overlappedBy => y.span.lo < x.span.lo ∧ x.span.lo < y.span.hi ∧ y.span.hi < x.span.hi
  | .metBy => y.span.hi = x.span.lo
  | .after => y.span.hi < x.span.lo

instance (r : AllenRel) (x y : Region S) : Decidable (r.Holds x y) := by
  cases r <;> unfold Holds <;> infer_instance

/-- Reverse the order of the two operands of an Allen relation. -/
def converse : AllenRel → AllenRel
  | .before => .after
  | .meets => .metBy
  | .overlaps => .overlappedBy
  | .starts => .startedBy
  | .during => .contains
  | .finishes => .finishedBy
  | .equal => .equal
  | .finishedBy => .finishes
  | .contains => .during
  | .startedBy => .starts
  | .overlappedBy => .overlaps
  | .metBy => .meets
  | .after => .before

@[simp] theorem converse_involutive (r : AllenRel) : r.converse.converse = r := by
  cases r <;> rfl

theorem converse_holds (r : AllenRel) (x y : Region S) :
    r.converse.Holds x y ↔ r.Holds y x := by
  cases r <;> simp only [converse, Holds] <;> omega

theorem holds_unique {r q : AllenRel} {x y : Region S}
    (hr : r.Holds x y) (hq : q.Holds x y) : r = q := by
  have hx := x.nonempty
  have hy := y.nonempty
  cases r <;> cases q <;> simp only [Holds] at hr hq <;> first | rfl | (exfalso; omega)

end AllenRel

/-- Executable endpoint classification. Nonemptiness rules out degenerate ambiguities. -/
def classifyAllen (x y : Region S) : AllenRel :=
  if x.span.hi < y.span.lo then .before
  else if x.span.hi = y.span.lo then .meets
  else if x.span.lo < y.span.lo then
    if x.span.hi < y.span.hi then .overlaps
    else if x.span.hi = y.span.hi then .finishedBy
    else .contains
  else if x.span.lo = y.span.lo then
    if x.span.hi < y.span.hi then .starts
    else if x.span.hi = y.span.hi then .equal
    else .startedBy
  else if x.span.lo < y.span.hi then
    if x.span.hi < y.span.hi then .during
    else if x.span.hi = y.span.hi then .finishes
    else .overlappedBy
  else if x.span.lo = y.span.hi then .metBy
  else .after

theorem classifyAllen_sound (x y : Region S) : (classifyAllen x y).Holds x y := by
  have hx := x.nonempty
  have hy := y.nonempty
  unfold classifyAllen
  split_ifs <;> simp only [AllenRel.Holds] <;> omega

theorem allen_exactly_one (x y : Region S) : ∃! r : AllenRel, r.Holds x y := by
  refine ⟨classifyAllen x y, classifyAllen_sound x y, ?_⟩
  intro r hr
  exact AllenRel.holds_unique hr (classifyAllen_sound x y)

theorem holds_iff_classifyAllen_eq (r : AllenRel) (x y : Region S) :
    r.Holds x y ↔ classifyAllen x y = r := by
  constructor
  · intro h
    exact AllenRel.holds_unique (classifyAllen_sound x y) h
  · intro h
    simpa only [h] using classifyAllen_sound x y

end Genome
