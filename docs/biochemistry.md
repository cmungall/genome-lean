# Biochemistry MVP

The first biochemical domain models reaction equations and checks conservation
of elemental composition and electric charge. It is independent of genomic
coordinates, sequence data, and gene annotations.

## Representation

In Bend, `Composition` supplies a list of `Atom{element, count}` entries and a
signed `Integer{positive, negative}` charge, interpreted as positive minus
negative. Element identifiers are arbitrary caller-chosen strings, not a fixed
list of common elements. Element keys must be unique within a composition.
A concrete model must include every element present in its species. The Lean
reference expresses the same mathematical information as `Composition Element`,
with a caller-chosen element type and an `Int` charge.

Species identity is a separate string key, with a finite catalog assigning each
species its composition. Catalog keys must be unique, and every reaction term
must resolve to a catalog entry, including zero-coefficient terms. Equal formulas do not imply equal species:
isomers, protonation
states, or compartment-specific species may have distinct identities. The MVP
does not infer identities from formulas or parse chemical formula strings.

`Reaction` records lists of nonnegative integer reactant and product terms.
Repeated terms add their multiplicities. The balance checker validates the
catalog and checks all elements found in its compositions. In the Lean reference,
`Reaction Species` uses functions over finite species and element types. Natural
numbers on each side keep the two sides explicit; net coefficients are signed
integers, with products positive and reactants negative. Exact arithmetic avoids
rounding tolerances.

For reactant coefficients `a`, product coefficients `b`, atom counts `n`, and
species charges `q`, balance means:

```text
for every element e:  sum_s a(s) * n(s,e) = sum_s b(s) * n(s,e)
charge:               sum_s a(s) * q(s)   = sum_s b(s) * q(s)
```

The Bend checker computes these totals, with a checked law equating its result
to the conjunction of the atom and charge checks and independent runtime
regressions. The complete conservation algebra remains proved in the Lean
reference; see [the migration coverage](bend.md). These are claims about the
supplied compositions and coefficients; they do not certify
that imported chemical metadata is correct or complete. Unknown composition
must not be encoded as zero composition and treated as a successful validation.

Separating composition and charge follows the concepts used for reaction
validation in [SBML FBC version 2, section 3.4](https://sbml.org/specifications/sbml-level-3/version-1/fbc/sbml-fbc-version-2-release-1.pdf).
This model is not an SBML implementation or a claim of format conformance.

## Operations and examples

Reaction reversal swaps the two sides. Scaling multiplies both sides by a
natural-number coefficient. Balance is preserved by these operations; reversal
does not assert that the reverse reaction is physically feasible.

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

The Bend examples are imported by `Tests/All.bend` and checked by `just test`.
Public `Biochemistry.bend` provides the library without example data. The `.lean`
examples remain in `Tests.All`, checked by `just lean-test`. Native Bend natural
numbers and intermediates must fit in `2^48 - 1`; overflow aborts instead of
wrapping. This runtime bound differs from the arbitrary mathematical naturals
and integers in Lean.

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
It also has no explicit compartment model, incomplete-composition metadata, or
policy distinguishing closed internal reactions from exchange, sink, demand,
and biomass reactions. Such boundary and aggregate reactions need explicit
semantics rather than a blanket requirement that every network column describe
a closed, atom-balanced chemical equation.
