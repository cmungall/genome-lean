import Biochemistry.Reaction.Balance

/-!
# Conservation with incomplete composition metadata

`none` records an unknown formula or charge, not an empty formula. The checker
requires known metadata for every species occurring on either side, including
unchanged participants with zero net coefficient. Unknown metadata for species
absent from both sides does not affect the result. This conservative policy
does not attempt to infer missing formulas from an otherwise balanced equation.
-/

namespace Biochemistry

/-- Exact compositions where known; `none` preserves missing metadata explicitly. -/
abbrev PartialComposition (Species Element : Type*) := Species → Option (Composition Element)

/-- A conservation verdict distinguishes missing information from an imbalance. -/
inductive BalanceResult where
  | balanced | unbalanced | unknown
  deriving DecidableEq, Repr

namespace PartialComposition

/-- A total assignment agrees with every composition explicitly supplied. -/
def Extends (metadata : PartialComposition Species Element)
    (composition : Species → Composition Element) : Prop :=
  ∀ s c, metadata s = some c → composition s = c

end PartialComposition

namespace Reaction

variable {Species Element : Type*}

/-- A species participates when either side contains it, even if its net is zero. -/
def Participates (r : Reaction Species) (s : Species) : Prop :=
  r.reactants s ≠ 0 ∨ r.products s ≠ 0

instance (r : Reaction Species) (s : Species) : Decidable (r.Participates s) :=
  inferInstanceAs (Decidable (r.reactants s ≠ 0 ∨ r.products s ≠ 0))

/-- Every actual participant has a supplied exact composition. -/
def KnownParticipants (r : Reaction Species) (metadata : PartialComposition Species Element) : Prop :=
  ∀ s, r.Participates s → (metadata s).isSome = true

instance [Fintype Species] (r : Reaction Species)
    (metadata : PartialComposition Species Element) : Decidable (r.KnownParticipants metadata) :=
  inferInstanceAs (Decidable (∀ s, r.Participates s → (metadata s).isSome = true))

-- Used only after checking coverage: every missing entry then has coefficient
-- zero on both sides, so its internal placeholder contributes to neither total.
private def fillAbsent (metadata : PartialComposition Species Element) :
    Species → Composition Element :=
  fun s => (metadata s).getD ⟨fun _ => 0, 0⟩

/-- Check conservation when every participant's composition is known; otherwise
return `unknown`, even if the unknown species occurs equally on both sides. -/
def checkPartialBalance [Fintype Species] [Fintype Element] (r : Reaction Species)
    (metadata : PartialComposition Species Element) : BalanceResult :=
  if r.KnownParticipants metadata then
    if r.checkBalance (fillAbsent metadata) then .balanced else .unbalanced
  else .unknown

variable [Fintype Species]

/-- Only the compositions of participating species affect conservation. -/
theorem balanced_congr (r : Reaction Species) (left right : Species → Composition Element)
    (agree : ∀ s, r.Participates s → left s = right s) :
    r.Balanced left ↔ r.Balanced right := by
  have atoms (side : Species → Nat) (support : ∀ s, side s ≠ 0 → r.Participates s)
      (e : Element) : atomTotal left side e = atomTotal right side e := by
    apply Finset.sum_congr rfl
    intro s _
    by_cases zero : side s = 0
    · simp [zero]
    · rw [agree s (support s zero)]
  have charges (side : Species → Nat) (support : ∀ s, side s ≠ 0 → r.Participates s) :
      chargeTotal left side = chargeTotal right side := by
    apply Finset.sum_congr rfl
    intro s _
    by_cases zero : side s = 0
    · simp [zero]
    · rw [agree s (support s zero)]
  have reactants : ∀ s, r.reactants s ≠ 0 → r.Participates s := fun _ h => Or.inl h
  have products : ∀ s, r.products s ≠ 0 → r.Participates s := fun _ h => Or.inr h
  simp only [Balanced, AtomBalanced, ChargeBalanced,
    atoms r.reactants reactants, atoms r.products products,
    charges r.reactants reactants, charges r.products products]

omit [Fintype Species] in
private theorem fillAbsent_agrees (r : Reaction Species)
    (metadata : PartialComposition Species Element) (composition : Species → Composition Element)
    (known : r.KnownParticipants metadata) (compatible : metadata.Extends composition) :
    ∀ s, r.Participates s → fillAbsent metadata s = composition s := by
  intro s participates
  cases entry : metadata s with
  | none =>
      have h := known s participates
      simp [entry] at h
  | some c =>
      simp only [fillAbsent, entry, Option.getD_some]
      exact (compatible s c entry).symm

/-- With participant coverage, any total assignment extending the known metadata
gives exactly the same balanced/unbalanced decision. -/
theorem checkPartialBalance_of_known [Fintype Element] (r : Reaction Species)
    (metadata : PartialComposition Species Element) (composition : Species → Composition Element)
    (known : r.KnownParticipants metadata) (compatible : metadata.Extends composition) :
    r.checkPartialBalance metadata =
      if r.checkBalance composition then .balanced else .unbalanced := by
  have agree := fillAbsent_agrees r metadata composition known compatible
  have checks : r.checkBalance (fillAbsent metadata) = r.checkBalance composition := by
    apply Bool.eq_iff_iff.mpr
    simpa only [checkBalance_eq_true] using r.balanced_congr _ _ agree
  simp only [checkPartialBalance, known, ↓reduceIte, checks]

/-- The three-valued checker agrees with the existing checker on total metadata. -/
@[simp] theorem checkPartialBalance_total [Fintype Element] (r : Reaction Species)
    (composition : Species → Composition Element) :
    r.checkPartialBalance (fun s => some (composition s)) =
      if r.checkBalance composition then .balanced else .unbalanced := by
  apply r.checkPartialBalance_of_known _ composition
  · intro s _
    rfl
  · intro s c h
    exact Option.some.inj h

/-- Unknown is reported exactly when at least one participant lacks metadata. -/
@[simp] theorem checkPartialBalance_eq_unknown [Fintype Element] (r : Reaction Species)
    (metadata : PartialComposition Species Element) :
    r.checkPartialBalance metadata = .unknown ↔ ¬ r.KnownParticipants metadata := by
  by_cases known : r.KnownParticipants metadata
  · cases result : r.checkBalance (fillAbsent metadata) <;>
      simp [checkPartialBalance, known, result]
  · simp [checkPartialBalance, known]

/-- Missing participant metadata always produces the unknown verdict. -/
theorem checkPartialBalance_unknown_of_missing [Fintype Element] (r : Reaction Species)
    (metadata : PartialComposition Species Element) (s : Species)
    (participates : r.Participates s) (missing : metadata s = none) :
    r.checkPartialBalance metadata = .unknown := by
  apply (r.checkPartialBalance_eq_unknown metadata).mpr
  intro known
  have h := known s participates
  simp [missing] at h

/-- An accepted reaction is balanced for every total assignment consistent with
the supplied compositions; absent species may have arbitrary compositions. -/
theorem checkPartialBalance_balanced_sound [Fintype Element] (r : Reaction Species)
    (metadata : PartialComposition Species Element) (composition : Species → Composition Element)
    (compatible : metadata.Extends composition) (accepted : r.checkPartialBalance metadata = .balanced) :
    r.Balanced composition := by
  have known : r.KnownParticipants metadata := by
    by_contra missing
    have h := (r.checkPartialBalance_eq_unknown metadata).mpr missing
    rw [accepted] at h
    cases h
  rw [r.checkPartialBalance_of_known metadata composition known compatible] at accepted
  apply (r.checkBalance_eq_true composition).mp
  cases result : r.checkBalance composition <;> simp_all

/-- A rejected reaction is unbalanced for every compatible total assignment. -/
theorem checkPartialBalance_unbalanced_sound [Fintype Element] (r : Reaction Species)
    (metadata : PartialComposition Species Element) (composition : Species → Composition Element)
    (compatible : metadata.Extends composition) (rejected : r.checkPartialBalance metadata = .unbalanced) :
    ¬ r.Balanced composition := by
  have known : r.KnownParticipants metadata := by
    by_contra missing
    have h := (r.checkPartialBalance_eq_unknown metadata).mpr missing
    rw [rejected] at h
    cases h
  rw [r.checkPartialBalance_of_known metadata composition known compatible] at rejected
  intro balanced
  have result := (r.checkBalance_eq_true composition).mpr balanced
  simp [result] at rejected

end Reaction
end Biochemistry
