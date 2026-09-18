import VersoManual
import Biochemistry.Examples.ATPHydrolysis
import Biochemistry.Examples.Reactions
import Biochemistry.Examples.Combination

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

-- Verso creates synthetic command syntax without ranges for this analysis pass.
-- Kernel checking and the separate proof-dependency audit remain enabled.
set_option linter.tacticAnalysis.introMerge false

#doc (Manual) "Biochemistry: exact reaction balance" =>
%%%
tag := "biochemistry"
htmlSplit := .never
%%%

A reaction equation makes several different claims. It identifies its participants,
assigns them coefficients, and may conserve atoms and electric charge. GenomeLean
keeps these concerns separate. This chapter follows an existing ATP hydrolysis
example from its molecular formulas to a checked conservation result, then explores
what happens when a participant is omitted.

The examples below import the library's existing reaction data. They do not define
a second copy of the formulas. Each Lean block is checked when this manual is built.

```lean
open Biochemistry
open Biochemistry.Examples
open ATPHydrolysis
```

# Start with a chemically explicit equation

Our running equation is:

ATP⁴⁻ + H₂O → ADP³⁻ + HPO₄²⁻ + H⁺

These are specific ionic species. Here, `phosphate` means hydrogenphosphate,
HPO₄²⁻, and `proton` means H⁺. Replacing a participant with a different
protonation state changes both its formula and its charge. The equation and
participant identities follow [RHEA:13066](https://www.rhea-db.org/rhea/13066).
The [example source](https://github.com/cmungall/genome-lean/blob/main/Biochemistry/Examples/ATPHydrolysis.lean)
records the corresponding ChEBI entries and their formulas.

We first need three types of information:

* `Element` is the finite set of elements present: C, H, N, O, and P.
* `Species` is the finite set of participants: ATP, water, ADP, hydrogenphosphate,
  and proton, with the fixed ionic states above.
* `Composition Element` stores an atom count for each element and an integer charge.

```lean
def tutorialPhosphorus : Element := .P
def tutorialATP : Species := .atp
def tutorialATPComposition : Composition Element :=
  composition .atp
```

Read `def` as "define", the colon as "has type", and `:=` as "is given by".
These three definitions name values of different types; they are not conservation proofs. The leading
dot in `.atp` lets Lean infer the constructor's namespace from the expected type.

The existing `composition` definition is a function from species to compositions.
Its ATP entry records three phosphorus atoms and charge minus four:

```lean (name := atpCompositionOutput)
#eval ((composition .atp).atoms .P,
  (composition .atp).charge)
```

```leanOutput atpCompositionOutput
(3, -4)
```

The parentheses select ATP's composition first. The `.atoms` field is itself a
function, which we apply to phosphorus. Atom counts use `Nat`, the nonnegative
integers; charge uses `Int`, because it can be negative. A count of zero means
that the element is absent, not that its count is unknown.

# Identity is more than a formula

`Species` is separate from `Composition`. This matters for isomers, and later
will also matter when distinguishing chemically similar species in different
compartments. Two species need not become equal because their formulas agree.

The smaller reaction example includes ethanol and dimethyl ether, both C₂H₆O:

```lean
theorem tutorialSameFormula :
    Reactions.composition .ethanol =
    Reactions.composition .dimethylEther := rfl

theorem tutorialDistinctSpecies :
    Reactions.Species.ethanol ≠
      Reactions.Species.dimethylEther := by decide
```

The keyword `theorem` names a proposition and supplies its proof. The first
statement compares compositions; the second compares species identities.
`rfl` proves equality when the two sides reduce to the same expression. `by decide`
constructs a proof using a decision procedure for the stated proposition. Here
the two species are distinct constructors, so Lean can decide their inequality.
Neither example asserts that the two compounds interconvert under any particular
conditions.

# A reaction stores coefficients as functions

The type `Reaction Species` has two fields, `reactants` and `products`.
Each is a function from a species to its nonnegative integer coefficient.
Think of a function here as a complete lookup table: ask about a species and
receive its multiplicity, including zero when it is absent from that side.

```lean
def tutorialReactants : Species → Nat :=
  hydrolysis.reactants

theorem tutorialWaterReactant :
    hydrolysis.reactants .water = 1 := by decide
theorem tutorialProtonNotReactant :
    hydrolysis.reactants .proton = 0 := by decide
theorem tutorialProtonProduct :
    hydrolysis.products .proton = 1 := by decide
```

The arrow in `Species → Nat` denotes a function type, not a reaction arrow.
Keeping the two sides separately means that a participant can occur on both
sides. It is still recorded even if its net coefficient will be zero.

Coefficients count occurrences, not concentrations or fluxes. This MVP uses
integer coefficients; a rational equation can first be multiplied through by
a common denominator. No reaction rate is encoded by that scaling.

# A property, a computation, and a proof

Three related expressions do different jobs:

* `hydrolysis` is reaction data.
* `hydrolysis.Balanced composition` is a proposition, with type `Prop`.
* `hydrolysis.checkBalance composition` is a computation returning a `Bool`.

The proposition says that every represented element has equal totals on both
sides, and that the charge totals also agree. The computation enumerates the
finite element type, compares the corresponding totals, and checks charge.
The finite species type lets it sum over all participants. Those finite
enumerations are supplied by the examples' `Fintype` instances.

For charge, the reactants contribute minus four plus zero; the products contribute
minus three, minus two, and plus one. Both totals are minus four. The symbol `∧`
joins the two equalities in this reusable statement:

```lean
theorem tutorialChargeTotals :
    Reaction.chargeTotal composition
      hydrolysis.reactants = -4 ∧
    Reaction.chargeTotal composition
      hydrolysis.products = -4 :=
  hydrolysis_charge_totals
```

```lean (name := atpBalanceOutput)
#eval hydrolysis.checkBalance composition
```

```leanOutput atpBalanceOutput
true
```

This output is useful feedback, but the library also provides a theorem linking
the executable result to the declarative property. The next statement applies
to any reaction over this species set:

```lean
theorem tutorialBalanceEquivalence (r : Reaction Species) :
    r.checkBalance composition = true ↔
      r.Balanced composition :=
  Reaction.checkBalance_eq_true r composition
```

`↔` means "if and only if". Reading left to right, an accepted reaction satisfies
the conservation property. Reading right to left, every reaction satisfying
the property is accepted. These guarantees are relative to the supplied formulas,
charges, and element set.

Here is the bridge used step by step for ATP hydrolysis:

```lean
theorem tutorialHydrolysisBalanced :
    hydrolysis.Balanced composition := by
  have accepted :
      hydrolysis.checkBalance composition = true :=
    by decide
  exact (Reaction.checkBalance_eq_true
    hydrolysis composition).mp accepted
```

The `have` line gives a name to a proof that this particular check returns true.
The general equivalence's `.mp` direction turns that proof into the desired
conservation proof. `exact` supplies a proof of precisely the remaining goal.
All of these proof terms are checked by Lean; the final result is stronger than
an unexamined display of `true`.

We can also use the equivalence in reverse. The existing example's named
`hydrolysis_balanced` theorem supplies the conservation proof here:

```lean
theorem tutorialHydrolysisAccepted :
    hydrolysis.checkBalance composition = true :=
  (Reaction.checkBalance_eq_true
    hydrolysis composition).mpr hydrolysis_balanced
```

This illustrates how a theorem can be reused as an argument, much as a computed
value can be passed to a function.

# Diagnose omissions with signed residuals

A rejected equation is more useful when we can explain the discrepancy. The
ATP example defines an atom residual as the product total minus the reactant
total, using signed integers. A positive residual means a surplus on the product
side; a negative residual means a deficit. Charge uses the same convention.

The existing `missingWater` value removes water from the reactants while leaving
the rest of the equation unchanged:

```lean
theorem tutorialMissingWaterRejected :
    missingWater.checkBalance composition = false :=
  rejects_missing_water
theorem tutorialMissingWaterUnbalanced :
    ¬ missingWater.Balanced composition :=
  missing_water_unbalanced
```

The negation symbol `¬` is part of the proposition: we are proving that this
equation is unbalanced. This is a checked rejection case, not a code example
that fails to compile.

```lean (name := missingWaterResidualOutput)
#eval (atomResidual missingWater .H,
  atomResidual missingWater .O, chargeResidual missingWater)
```

```leanOutput missingWaterResidualOutput
(2, 1, 0)
```

Removing neutral H₂O from the reactants leaves two surplus hydrogen atoms and
one surplus oxygen atom on the product side. Charge remains balanced, so a
charge-only validator would miss this omission.

Removing the proton product gives a different signature:

```lean
theorem tutorialMissingProtonRejected :
    missingProton.checkBalance composition = false :=
  rejects_missing_proton
theorem tutorialMissingProtonUnbalanced :
    ¬ missingProton.Balanced composition :=
  missing_proton_unbalanced
```

```lean (name := missingProtonResidualOutput)
#eval (atomResidual missingProton .H,
  chargeResidual missingProton)
```

```leanOutput missingProtonResidualOutput
(-1, -1)
```

There is now a deficit of one hydrogen atom and one unit of charge. We use `Int`
for these differences because subtraction on `Nat` stops at zero: it cannot
represent a deficit.

Atom and charge checks are independent requirements. The small reaction example
also contains H → H⁺ without its electron. Its atom counts agree, but its charges
do not:

```lean
theorem tutorialMissingElectronAtoms :
    Reactions.missingElectron.AtomBalanced
      Reactions.composition := by decide
theorem tutorialMissingElectronCharge :
    ¬ Reactions.missingElectron.ChargeBalanced
      Reactions.composition := by decide
```

# Net coefficients connect reactions to linear algebra

`net` subtracts each reactant coefficient from its product coefficient. Negative
values indicate consumption and positive values indicate production:

```lean (name := atpNetOutput)
#eval (hydrolysis.net .atp, hydrolysis.net .water,
  hydrolysis.net .proton)
```

```leanOutput atpNetOutput
(-1, -1, 1)
```

A zero net coefficient does not tell us whether the species was absent or occurred
equally on both sides. The two original fields preserve that distinction:

```lean
theorem tutorialRetainedReactant :
    Reactions.unchangedParticipant.reactants .water = 1 :=
  by decide
theorem tutorialRetainedProduct :
    Reactions.unchangedParticipant.products .water = 1 :=
  by decide
theorem tutorialParticipantNetZero :
    Reactions.unchangedParticipant.net .water = 0 :=
  by decide
```

The general `balanced_iff_net` theorem connects the two-sided conservation
definition to zero net production of every element and of charge. For example,
the charge part of ATP hydrolysis follows directly from its balance proof:

```lean
theorem tutorialNetChargeConserved :
    (∑ s, hydrolysis.net s * (composition s).charge) = 0 :=
  ((Reaction.balanced_iff_net
    hydrolysis composition).mp hydrolysis_balanced).2
```

The sum ranges over every species. Each net coefficient weights that species'
charge. The equivalence returns a conjunction of elemental and charge claims;
`.2` selects its second component.

# Reverse, scale, and inspect the zero case

Reversing an equation swaps its two sides. The conservation property is unchanged:

```lean
theorem tutorialReverseBalance (r : Reaction Species) :
    r.reverse.Balanced composition ↔
      r.Balanced composition :=
  Reaction.balanced_reverse_iff r composition
```

This is an algebraic statement. It does not say the reverse reaction is
thermodynamically favorable or that an enzyme catalyzes it.

Multiplying all coefficients of a balanced equation also preserves balance:

```lean
theorem tutorialTripleHydrolysis :
    (hydrolysis.scale 3).Balanced composition :=
  hydrolysis_balanced.scale 3
```

For a strictly positive multiplier, the converse holds too:

```lean
theorem tutorialPositiveScaling
    (r : Reaction Species) (n : Nat) (positive : 0 < n) :
    (r.scale n).Balanced composition ↔
      r.Balanced composition :=
  Reaction.balanced_scale_iff r composition n positive
```

The hypothesis `positive` is essential. Multiplying every coefficient by zero
erases the equation, so even the unbalanced missing-water example becomes balanced:

```lean
theorem tutorialOriginalStillUnbalanced :
    ¬ missingWater.Balanced composition :=
  missing_water_unbalanced
theorem tutorialZeroScalingErasesImbalance :
    (missingWater.scale 0).Balanced composition :=
  Reaction.balanced_scale_zero missingWater composition
```

This boundary case explains why a precise theorem includes assumptions that a
casual description of scaling might leave unstated.

# Combine steps without losing participants

An overall stoichiometric equation can be assembled from balanced steps.
`Reaction.add` adds the reactant coefficients and product coefficients separately.
For a shared composition assignment, balance follows from the two input proofs:

```lean
theorem tutorialAdditionPreservesBalance
    (r q : Reaction Species)
    (hr : r.Balanced composition)
    (hq : q.Balanced composition) :
    (r.add q).Balanced composition := hr.add hq
```

The new combination example reuses the small hydrogen species model. It adds
H₂ → 2 H to twice H → H⁺ + e⁻. These are formal stoichiometric steps; their
combination makes no assertion about reaction conditions or a physical mechanism.

```lean
open Combination

theorem tutorialCombinedEquationBalanced :
    ionizationPathway.Balanced Reactions.composition :=
  ionizationPathway_balanced

theorem tutorialCombinedHydrogenGas :
    ionizationPathway.net .hydrogenGas = -1 := by decide

theorem tutorialCombinedProtons :
    ionizationPathway.net .proton = 2 := by decide

theorem tutorialCombinedElectrons :
    ionizationPathway.net .electron = 2 := by decide
```

The net equation is H₂ → 2 H⁺ + 2 e⁻. Neutral H is an intermediate: one step
produces it and the other consumes it. It remains recorded on both sides of
the combined equation, even though its net coefficient is zero:

```lean
theorem tutorialRetainedIntermediate :
    ionizationPathway.reactants .hydrogenAtom = 2 ∧
      ionizationPathway.products .hydrogenAtom = 2 :=
  by decide

theorem tutorialIntermediateCancelsInNet :
    ionizationPathway.net .hydrogenAtom = 0 := by decide
```

The general `net_add` theorem relates these two views: the net coefficient of
each species in a sum is the sum of its net coefficients. Addition is associative
and commutative as an operation on equations; it does not record pathway order.

# Preserve missing composition as missing information

A species may have an identity before its formula and charge are known.
`PartialComposition Species Element` represents this honestly as a function to
`Option (Composition Element)`: `some c` supplies an exact composition, while
`none` supplies no composition. The combination example's `metadataExcept`
keeps every existing composition except the selected missing entry.

```lean
def tutorialMissingWaterComposition :
    PartialComposition
      Reactions.Species Reactions.Element :=
  metadataExcept .water

theorem tutorialUnknownWaterProduct :
    Reactions.waterFormation.checkPartialBalance
      tutorialMissingWaterComposition = .unknown :=
  by decide
```

`checkPartialBalance` returns one of three values: `balanced`, `unbalanced`, or
`unknown`. Unlike omitting water from the equation, this example keeps its
coefficient and records that its metadata is missing. The checker cannot use
the ordinary atom and charge totals until all participants have metadata.

The coverage rule includes any species occurring on either side. Zero net
coefficient does not excuse an unknown intermediate or unchanged participant:

```lean
theorem tutorialUnknownIntermediate :
    ionizationPathway.checkPartialBalance
      (metadataExcept .hydrogenAtom) = .unknown := by decide

theorem tutorialUnknownUnchangedParticipant :
    Reactions.unchangedParticipant.checkPartialBalance
      tutorialMissingWaterComposition = .unknown :=
  by decide
```

This is a deliberately conservative metadata policy. Cancellation might suffice
to prove a particular equation balanced mathematically, but the checker still
reports incomplete participant metadata as `unknown`. Unknown species absent
from both sides have no effect on either acceptance or rejection:

```lean
theorem tutorialAbsentUnknownAccepted :
    Reactions.waterFormation.checkPartialBalance
      (metadataExcept .ethanol) = .balanced :=
  absent_unknown_balanced

theorem tutorialAbsentUnknownRejected :
    Reactions.missingWaterCoefficient.checkPartialBalance
      (metadataExcept .ethanol) = .unbalanced :=
  absent_unknown_unbalanced
```

When all metadata is supplied, the new checker agrees with the existing Boolean
checker, with `true` becoming `balanced` and `false` becoming `unbalanced`:

```lean
theorem tutorialPartialCheckerAgreement
    (r : Reaction Species) :
    r.checkPartialBalance (fun s => some (composition s)) =
      if r.checkBalance composition then .balanced
      else .unbalanced :=
  Reaction.checkPartialBalance_total r composition
```

The soundness theorems say more: an accepted or rejected result remains correct
under every total composition assignment that agrees with the supplied entries.
Arbitrary compositions assigned to absent species cannot change that result.
The checker does not infer the formulas or charges of missing participants.

# What this establishes before genome-scale models

The checker establishes exact atom and charge conservation for the represented
participants. It does not establish that the supplied formulas are correct,
that all relevant elements were included, or that an equation is feasible.
Unknown formulas can now be preserved as missing metadata. Unspecified
protonation, compartments, and boundary exchanges still need explicit modeling
policies. Filling unknown data with zero would change the scientific claim.

Signed net coefficients provide a natural starting point for a stoichiometric
matrix whose columns are reactions. That is still distinct from a flux model.
The current theorems conserve elements and charge within an individual reaction;
a steady-state condition would instead constrain the net production of each
modeled species across a collection of reactions and their fluxes.

A genome-scale metabolic model would add that collection, compartment identities,
exchange conventions, flux bounds, gene associations, and objectives. Those
layers can build on this exact core while stating their own assumptions and
proof obligations.
