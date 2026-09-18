# Biochemistry MVP

The first biochemical domain models reaction equations and checks conservation
of elemental composition and electric charge. It is independent of genomic
coordinates, sequence data, and gene annotations.

## Representation

`Composition Element` supplies the number of atoms of each element and a signed
integer charge. `Element` is a type chosen by the caller; it is not a built-in
list of six biologically common elements. A concrete model must include every
element present in its species.

Species identity is a separate type, with a function assigning each species its
composition. Equal formulas do not imply equal species: isomers, protonation
states, or compartment-specific species may have distinct identities. The MVP
does not infer identities from formulas or parse chemical formula strings.

`Reaction Species` records nonnegative integer reactant and product coefficients.
The balance checker operates over finite species and element types. Natural
numbers on each side keep the two sides explicit; net coefficients are signed
integers, with products positive and reactants negative. Exact arithmetic avoids
rounding tolerances.

For reactant coefficients `a`, product coefficients `b`, atom counts `n`, and
species charges `q`, balance means:

```text
for every element e:  sum_s a(s) * n(s,e) = sum_s b(s) * n(s,e)
charge:               sum_s a(s) * q(s)   = sum_s b(s) * q(s)
```

The executable checker is proved equivalent to these conditions. This is a
claim about the supplied compositions and coefficients; it does not certify
that imported chemical metadata is correct or complete. Unknown composition
must not be encoded as zero composition and treated as a successful validation.

## Incomplete composition metadata

`PartialComposition Species Element` is a species-to-`Option` map. `some c`
supplies an exact composition and charge; `none` explicitly records missing
information. The ordinary `checkBalance` remains available for total assignments.
`checkPartialBalance` returns a `BalanceResult`:

- `unknown` when any species with a nonzero coefficient on either side lacks
  metadata. This includes intermediates and unchanged participants whose net
  coefficient is zero. Missing metadata takes precedence over a possible
  imbalance in the known part of the equation.
- `balanced` or `unbalanced` when every participant has metadata, according to
  the same atom and charge conditions as `checkBalance`.

Unknown metadata for a species absent from both sides is irrelevant. In
particular, the empty equation is balanced even if every species is unknown.
The coverage requirement intentionally checks actual participants rather than
only nonzero net coefficients: `unknown` is a conservative metadata-policy
verdict, not a claim that cancellation could never establish conservation.

Theorems establish agreement with `checkBalance` when every entry is `some`,
and that `unknown` occurs exactly when participant coverage fails. Every
`balanced` or `unbalanced` result is sound for every total composition assignment
that extends the supplied metadata. Arbitrary formulas for absent species cannot
change that verdict. The checker does not infer unknown formulas or charges.

Separating composition and charge follows the concepts used for reaction
validation in [SBML FBC version 2, section 3.4](https://sbml.org/specifications/sbml-level-3/version-1/fbc/sbml-fbc-version-2-release-1.pdf).
This model is not an SBML implementation or a claim of format conformance.

## Operations and examples

Reaction reversal swaps the two sides. Scaling multiplies both sides by a
natural-number coefficient. `Reaction.add` sums each side pointwise to combine
equations over the same species type. Addition is associative and commutative;
`net_add` establishes that the signed net coefficients add. `Balanced.add`
proves that adding two balanced equations preserves balance under a shared
composition assignment. Intermediates remain recorded on both sides; addition
does not cancel or normalize the displayed equation.

Balance is also preserved by reversal and scaling. These algebraic operations
do not assert physical feasibility, a catalytic mechanism, or pathway order.

The zero equation is permitted and conserves everything. Scaling by zero can
therefore erase an imbalance, so any converse from scaled balance to original
balance must require a positive scale. Likewise, a species present equally on
both sides has zero net coefficient. Its presence alone does not prove a
catalytic mechanism.

`Biochemistry/Examples/` contains checked equations and counterexamples:

- Water formation: `2 H2 + O2 -> 2 H2O`, checking multiplicities and rejecting
  an incorrect coefficient.
- ATP hydrolysis with explicit ionic forms:
  `ATP(4-) + H2O -> ADP(3-) + HPO4(2-) + H(+)`.
  Omitting water or the proton must fail conservation checks.
- A charge-only failure, showing that conserving elemental composition does
  not suffice to establish reaction balance.
- Combined dissociation and ionization, reusing the existing formulas:
  `H2 -> 2 H` plus twice `H -> H(+) + e(-)` has net coefficients for
  `H2 -> 2 H(+) + 2 e(-)`. The checked combined sides retain neutral H as
  both a product and a reactant.
- Missing participant metadata returns `unknown`, including for a retained
  intermediate with zero net coefficient. Unknown absent species preserve
  both positive and negative balance results.

These examples are imported by `Tests.All` and checked by `just test`. Public
`import Biochemistry` provides the library without importing example data.

The ATP example uses the participant formulas and charges recorded in
[Rhea reaction 13066](https://www.rhea-db.org/rhea/13066):

| Species | Formula | Charge |
| --- | --- | --- |
| ATP | C10H12N5O13P3 | -4 |
| Water | H2O | 0 |
| ADP | C10H12N5O10P2 | -3 |
| Hydrogenphosphate | HO4P | -2 |
| Hydron | H | +1 |

Explicit ionic forms matter: dropping the product proton loses both one
hydrogen atom and one unit of positive charge. Dropping reactant water instead
creates a surplus of two hydrogen atoms and one oxygen atom on the product side,
while charge remains balanced.

## Toward genome-scale metabolic models

A later network layer can collect reactions into a stoichiometric matrix using
their signed net coefficients. That provides a basis for steady-state equations,
flux bounds, and gene-product associations. An optimization layer could then
check feasible flux vectors or certificates produced by an external solver.

Those layers are not part of this MVP. It has no kinetic laws, thermodynamic
constraints, flux optimization, SBML adapters, or genome-scale performance claim.
It also has no explicit compartment model or policy distinguishing closed
internal reactions from exchange, sink, demand,
and biomass reactions. Such boundary and aggregate reactions need explicit
semantics rather than a blanket requirement that every network column describe
a closed, atom-balanced chemical equation.
