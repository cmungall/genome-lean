import Genome.Coord.Allen

/-!
# Genome Interval Algebra

Genomic interval predicates expressed as unions of Allen relations.

## Reference

Mungall, C. *Formalization of Genome Interval Relations*.
bioRxiv preprint, 2014. DOI: [10.1101/006650](https://doi.org/10.1101/006650).
-/

namespace Genome.GIA

/-- Forward-coordinate upstream, including abutment and independently of strand.
Use `upstreamOf` from `Genome.Coord.Stranded` for biological strand-relative order. -/
def upstream (x y : Region S) : Prop :=
  AllenRel.before.Holds x y ∨ AllenRel.meets.Holds x y

/-- Forward-coordinate downstream. Use `downstreamOf` for strand-relative order. -/
def downstream (x y : Region S) : Prop :=
  AllenRel.after.Holds x y ∨ AllenRel.metBy.Holds x y

def adjacent (x y : Region S) : Prop :=
  AllenRel.meets.Holds x y ∨ AllenRel.metBy.Holds x y

/-- Intersection in at least one base, including containment and equality. -/
def overlaps (x y : Region S) : Prop :=
  AllenRel.overlaps.Holds x y ∨ AllenRel.starts.Holds x y ∨
  AllenRel.during.Holds x y ∨ AllenRel.finishes.Holds x y ∨
  AllenRel.equal.Holds x y ∨ AllenRel.finishedBy.Holds x y ∨
  AllenRel.contains.Holds x y ∨ AllenRel.startedBy.Holds x y ∨
  AllenRel.overlappedBy.Holds x y

/-- Compatibility spelling for inclusive interval intersection; identical to `overlaps`. -/
abbrev overlapping := @overlaps

/-- Inclusive containment, permitting either or both shared endpoints. -/
def contains (x y : Region S) : Prop :=
  AllenRel.contains.Holds x y ∨ AllenRel.finishedBy.Holds x y ∨
  AllenRel.startedBy.Holds x y ∨ AllenRel.equal.Holds x y

def within (x y : Region S) : Prop :=
  AllenRel.during.Holds x y ∨ AllenRel.finishes.Holds x y ∨
  AllenRel.starts.Holds x y ∨ AllenRel.equal.Holds x y

/-- Inclusive prefix relation. -/
def starts (x y : Region S) : Prop :=
  AllenRel.starts.Holds x y ∨ AllenRel.equal.Holds x y

/-- Inclusive suffix relation. -/
def finishes (x y : Region S) : Prop :=
  AllenRel.finishes.Holds x y ∨ AllenRel.equal.Holds x y

def coextensive (x y : Region S) : Prop := AllenRel.equal.Holds x y

def disjoint (x y : Region S) : Prop :=
  AllenRel.before.Holds x y ∨ AllenRel.meets.Holds x y ∨
  AllenRel.metBy.Holds x y ∨ AllenRel.after.Holds x y

instance (x y : Region S) : Decidable (upstream x y) :=
  inferInstanceAs (Decidable (_ ∨ _))
instance (x y : Region S) : Decidable (downstream x y) :=
  inferInstanceAs (Decidable (_ ∨ _))
instance (x y : Region S) : Decidable (adjacent x y) :=
  inferInstanceAs (Decidable (_ ∨ _))
instance (x y : Region S) : Decidable (overlaps x y) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _))
instance (x y : Region S) : Decidable (contains x y) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))
instance (x y : Region S) : Decidable (within x y) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))
instance (x y : Region S) : Decidable (starts x y) :=
  inferInstanceAs (Decidable (_ ∨ _))
instance (x y : Region S) : Decidable (finishes x y) :=
  inferInstanceAs (Decidable (_ ∨ _))
instance (x y : Region S) : Decidable (coextensive x y) :=
  inferInstanceAs (Decidable (AllenRel.equal.Holds x y))
instance (x y : Region S) : Decidable (disjoint x y) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

theorem upstream_iff_endpoints (x y : Region S) : upstream x y ↔ x.span.hi ≤ y.span.lo := by
  simp only [upstream, AllenRel.Holds]
  omega

theorem downstream_iff_endpoints (x y : Region S) : downstream x y ↔ y.span.hi ≤ x.span.lo := by
  simp only [downstream, AllenRel.Holds]
  omega

theorem adjacent_iff_endpoints (x y : Region S) :
    adjacent x y ↔ x.span.hi = y.span.lo ∨ y.span.hi = x.span.lo := Iff.rfl

theorem overlaps_iff_endpoints (x y : Region S) :
    overlaps x y ↔ x.span.lo < y.span.hi ∧ y.span.lo < x.span.hi := by
  have hx := x.nonempty
  have hy := y.nonempty
  simp only [overlaps, AllenRel.Holds]
  omega

theorem contains_iff_endpoints (x y : Region S) :
    contains x y ↔ x.span.lo ≤ y.span.lo ∧ y.span.hi ≤ x.span.hi := by
  simp only [contains, AllenRel.Holds]
  omega

theorem within_iff_endpoints (x y : Region S) :
    within x y ↔ y.span.lo ≤ x.span.lo ∧ x.span.hi ≤ y.span.hi := by
  simp only [within, AllenRel.Holds]
  omega

theorem starts_iff_endpoints (x y : Region S) :
    starts x y ↔ x.span.lo = y.span.lo ∧ x.span.hi ≤ y.span.hi := by
  simp only [starts, AllenRel.Holds]
  omega

theorem finishes_iff_endpoints (x y : Region S) :
    finishes x y ↔ y.span.lo ≤ x.span.lo ∧ x.span.hi = y.span.hi := by
  simp only [finishes, AllenRel.Holds]
  omega

theorem coextensive_iff_same_endpoints (x y : Region S) :
    coextensive x y ↔ x.span.lo = y.span.lo ∧ x.span.hi = y.span.hi := Iff.rfl

theorem disjoint_iff_endpoints (x y : Region S) :
    disjoint x y ↔ x.span.hi ≤ y.span.lo ∨ y.span.hi ≤ x.span.lo := by
  simp only [disjoint, AllenRel.Holds]
  omega

theorem overlaps_iff_span_overlaps (x y : Region S) :
    overlaps x y ↔ x.span.overlaps y.span :=
  (overlaps_iff_endpoints x y).trans (Region.overlaps_iff_endpoints x y).symm

theorem contains_iff_span_contains (x y : Region S) :
    contains x y ↔ x.span.contains y.span := contains_iff_endpoints x y

theorem disjoint_iff_not_overlaps (x y : Region S) : disjoint x y ↔ ¬ overlaps x y := by
  rw [disjoint_iff_endpoints, overlaps_iff_endpoints]
  omega

theorem adjacent_comm (x y : Region S) : adjacent x y ↔ adjacent y x := by
  rw [adjacent_iff_endpoints, adjacent_iff_endpoints]
  exact or_comm

theorem overlaps_comm (x y : Region S) : overlaps x y ↔ overlaps y x := by
  rw [overlaps_iff_endpoints, overlaps_iff_endpoints]
  exact and_comm

theorem contains_trans {x y z : Region S} (hxy : contains x y) (hyz : contains y z) :
    contains x z := by
  rw [contains_iff_endpoints] at *
  exact ⟨hxy.1.trans hyz.1, hyz.2.trans hxy.2⟩

theorem coextensive_iff_eq (x y : Region S) : coextensive x y ↔ x = y := by
  constructor
  · intro h
    obtain ⟨hl, hh⟩ := (coextensive_iff_same_endpoints x y).mp h
    exact Region.ext (Span.ext hl hh)
  · rintro rfl
    exact ⟨rfl, rfl⟩

theorem upstream_iff_downstream (x y : Region S) : upstream x y ↔ downstream y x := by
  rw [upstream_iff_endpoints, downstream_iff_endpoints]

theorem downstream_iff_upstream (x y : Region S) : downstream x y ↔ upstream y x := by
  rw [downstream_iff_endpoints, upstream_iff_endpoints]

theorem within_iff_contains (x y : Region S) : within x y ↔ contains y x := by
  rw [within_iff_endpoints, contains_iff_endpoints]

theorem adjacent_disjoint {x y : Region S} (h : adjacent x y) : disjoint x y := by
  rw [adjacent_iff_endpoints] at h
  rw [disjoint_iff_endpoints]
  omega

end Genome.GIA
