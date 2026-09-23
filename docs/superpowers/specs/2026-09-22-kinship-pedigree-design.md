# Kinship domain design: checked pedigrees

Date: 2026-09-22. Status: approved design, awaiting implementation plan.

## Goal

Add a third independent domain, `Kinship`, that models a pedigree as a
genetic parentage graph and derives family relations from it with proofs.
The GA4GH Pedigree Standard v1 draft ([ga4gh/pedigree#50](https://github.com/ga4gh/pedigree/pull/50))
and the KIN ontology v1 draft ([ga4gh/pedigree_family_history_terminology#55](https://github.com/ga4gh/pedigree_family_history_terminology/pull/55))
are the requirements source and the vocabulary to interpret. They are not
the storage model: the module is tree-first, and KIN terms are an
interpretation layer over derived relations, in the same way `Genome/SO`
interprets SO terms over checked genomic evidence.

The library must be generally useful beyond human clinical pedigrees:
unknown parents are allowed, an individual may be both egg and sperm
source of the same offspring (selfing), nothing depends on sex, and
individuals are a caller-supplied finite type.

## Non-goals for version 1

Deferred, each attachable without changing the core:

- Social and legal relations (KIN `isSocialLegalRelativeOf` subtree).
- Gestational carrier, ovum donor, sperm donor, surrogate ovum donor and
  mitochondrial donor roles. Version 1 is genetic only.
- Sex, gender, names, dates, ages, population descriptors, external
  identifiers, pedigree status and narrative.
- GA4GH `Relationship` records, the tree-versus-relationship consistency
  rule, and reduced-form normalization.
- PED and other file formats.
- Kinship and inbreeding coefficients, and Mendelian consistency checks
  against `Genome.Variant`.

## Layout

```text
Kinship.lean                      public imports
Kinship/
  Pedigree.lean                   structure, parent relations, founders
  Ancestry.lean                   ancestor closure, executable search, consanguinity
  Relations.lean                  siblings, grandparents, parental siblings, cousins
  MultipleBirth.lean              birth and zygote relations
  KIN/Terms.lean                  interpreted KIN vocabulary
  KIN/Realizes.lean               term interpretation and KIN axiom theorems
  Examples/ThreeGenerations.lean  positive checks across three generations
  Examples/HalfSiblings.lean      half siblings, half cousins, non-transitivity
  Examples/Selfing.lean           one individual as both parents
  Examples/Triplets.lean          multiple births and their counterexamples
docs/kinship.md                   model contract and KIN mapping table
```

`lakefile.toml` gains a `Kinship` library with globs `["Kinship", "Kinship.+"]`
and adds it to `defaultTargets`. Every module is imported directly in
`Tests/All.lean`. `README.md` and `docs/organization.md` gain a short
section each. No change to `scripts/` is needed: sources are discovered
automatically and every check is by `decide` on small finite types.

Naming follows `AGENTS.md`: `UpperCamelCase` for types, modules and
Prop-valued relations (as in `Biochemistry.Reaction.Balanced`), `lowerCamelCase`
for functions, descriptive theorem names.

## Core structure (`Kinship/Pedigree.lean`)

```lean
namespace Kinship

structure Pedigree (Ind : Type*) where
  eggParent : Ind → Option Ind
  spermParent : Ind → Option Ind
  generation : Ind → Nat
  birth : Ind → Option Nat
  zygote : Ind → Option Nat
  eggParent_generation : ∀ c p, eggParent c = some p → generation p < generation c
  spermParent_generation : ∀ c p, spermParent c = some p → generation p < generation c
  zygote_birth : ∀ a b z, zygote a = some z → zygote b = some z →
    birth a = birth b ∧ birth a ≠ none
  zygote_parents : ∀ a b z, zygote a = some z → zygote b = some z →
    eggParent a = eggParent b ∧ spermParent a = spermParent b
```

- `generation` is an explicit acyclicity witness: every parent has a
  strictly smaller generation than its child. It is decidable with
  `[Fintype Ind]`, cheap to supply in examples, and useful in itself.
- `birth` labels a multiple-birth event; `zygote` labels the zygote.
  `none` means unknown or not recorded. A pedigree with no twin data sets
  both to `fun _ => none` and discharges the two twin proofs trivially.
- A shared zygote forces a shared birth and identical genetic parents.
  A shared birth does not force shared parents: embryo transfer can
  produce multiple-birth siblings with different genetic parents.

Relations in `namespace Kinship.Pedigree`, so `P.ParentOf p c`:

| Relation | Definition |
| --- | --- |
| `EggParentOf p c` | `eggParent c = some p` |
| `SpermParentOf p c` | `spermParent c = some p` |
| `ParentOf p c` | `EggParentOf p c ∨ SpermParentOf p c` |
| `ChildOf c p` | `ParentOf p c` |
| `Founder x` | `eggParent x = none ∧ spermParent x = none` |

Theorems: `eggParentOf_unique`, `spermParentOf_unique` (at most one of
each), `parentOf_generation_lt`, `parentOf_irrefl`, `parentOf_asymm`,
`founder_not_child` (a founder has no parent). Every relation gets a
`Decidable` instance under `[DecidableEq Ind]`, plus `[Fintype Ind]`
where a quantifier is involved.

## Ancestry (`Kinship/Ancestry.lean`)

- `AncestorOf a c := Relation.TransGen P.ParentOf a c` is the declarative
  definition.
- `ancestorSearch : Nat → Ind → Ind → Bool` is a fuel-bounded structural
  recursion: with fuel `n + 1`, `a` is found if it is a parent of `c` or
  an ancestor, with fuel `n`, of some parent of `c`. Structural recursion
  on fuel is required because definitions by well-founded recursion do not
  reduce under `decide`. A scratch probe on the pinned toolchain confirmed
  that `decide` evaluates this search, including a universally quantified
  acyclicity check, over a seven-individual type in a few seconds.
- `ancestorSearch_iff : P.generation c ≤ fuel → (P.ancestorSearch fuel a c = true ↔ P.AncestorOf a c)`.
- `instance : Decidable (P.AncestorOf a c)` via `decidable_of_iff` with
  fuel `P.generation c`.
- `AncestorOrSelf a c := a = c ∨ AncestorOf a c`.
- `Consanguineous a b := a ≠ b ∧ ∃ x, AncestorOrSelf x a ∧ AncestorOrSelf x b`.

Theorems: `parentOf_ancestorOf`, `ancestorOf_trans`,
`ancestorOf_generation_lt`, `ancestorOf_irrefl`, `ancestorOf_asymm`,
`founder_no_ancestor`, `consanguineous_symm`, `consanguineous_irrefl`,
`parentOf_consanguineous`, `ancestorOf_consanguineous`.

## Derived relations (`Kinship/Relations.lean`)

All in `namespace Kinship.Pedigree`. "Known" means the `Option` is `some`.

| Relation | Definition |
| --- | --- |
| `SiblingOf a b` | `a ≠ b ∧ ∃ p, ParentOf p a ∧ ParentOf p b` |
| `FullSiblingOf a b` | `a ≠ b ∧ eggParent a ≠ none ∧ spermParent a ≠ none ∧ ((eggParent a = eggParent b ∧ spermParent a = spermParent b) ∨ (eggParent a = spermParent b ∧ spermParent a = eggParent b))` |
| `HalfSiblingOf a b` | `SiblingOf a b ∧ ¬ FullSiblingOf a b` |
| `MaternalHalfSiblingOf a b` | `a ≠ b ∧ eggParent a = eggParent b ∧ eggParent a ≠ none ∧ ¬ FullSiblingOf a b` |
| `PaternalHalfSiblingOf a b` | `a ≠ b ∧ spermParent a = spermParent b ∧ spermParent a ≠ none ∧ ¬ FullSiblingOf a b` |
| `GrandparentOf g c` | `∃ p, ParentOf g p ∧ ParentOf p c` |
| `MaternalGrandparentOf g c` | `∃ m, ParentOf g m ∧ EggParentOf m c` |
| `PaternalGrandparentOf g c` | `∃ f, ParentOf g f ∧ SpermParentOf f c` |
| `GrandchildOf c g` | `GrandparentOf g c` |
| `GreatGrandparentOf g c` | `∃ p, GrandparentOf g p ∧ ParentOf p c` |
| `MaternalGreatGrandparentOf g c` | `∃ m, GrandparentOf g m ∧ EggParentOf m c` |
| `PaternalGreatGrandparentOf g c` | `∃ f, GrandparentOf g f ∧ SpermParentOf f c` |
| `GreatGrandchildOf c g` | `GreatGrandparentOf g c` |
| `ParentalSiblingOf u c` | `∃ p, SiblingOf u p ∧ ParentOf p c` |
| `MaternalParentalSiblingOf u c` | `∃ m, SiblingOf u m ∧ EggParentOf m c` |
| `PaternalParentalSiblingOf u c` | `∃ f, SiblingOf u f ∧ SpermParentOf f c` |
| `NiblingOf n u` | `ParentalSiblingOf u n` |
| `CousinOf a b` | `∃ p q, ParentOf p a ∧ SiblingOf p q ∧ ParentOf q b` |
| `MaternalCousinOf a b` | `∃ m q, EggParentOf m a ∧ SiblingOf m q ∧ ParentOf q b` |
| `PaternalCousinOf a b` | `∃ f q, SpermParentOf f a ∧ SiblingOf f q ∧ ParentOf q b` |

Full sibling means the same two parents in either role, so the children
of a reciprocal cross (X as egg parent with Y, and Y as egg parent with X)
are full siblings. Half sibling is the difference between sibling and full
sibling. In a pedigree where one individual is an egg parent of `a` and a
sperm parent of `b`, `a` and `b` are half siblings that are neither maternal
nor paternal; the docs say so and the selfing example checks it. Cousin
uses `SiblingOf`, which includes half siblings, matching the KIN chain;
half cousins are therefore cousins, and the docs say so. Maternal and
paternal cousin are directed from `a`'s perspective and are not symmetric.

Theorems:

- Symmetry: `siblingOf_symm`, `fullSiblingOf_symm`,
  `maternalHalfSiblingOf_symm`, `paternalHalfSiblingOf_symm`,
  `halfSiblingOf_symm`, `cousinOf_symm`.
- Irreflexivity: `siblingOf_irrefl`, `fullSiblingOf_irrefl`,
  `halfSiblingOf_irrefl`. Cousin and parental sibling are not irreflexive:
  after a mating between siblings an individual is its own cousin, and
  after a mating between parent and child an individual is its own
  parental sibling. The docs record this, and theorems about those
  relations take `a ≠ b` as a hypothesis where it is needed.
- Transitivity for distinct individuals:
  `fullSiblingOf_trans : FullSiblingOf a b → FullSiblingOf b c → a ≠ c → FullSiblingOf a c`.
  The `a ≠ c` hypothesis is unavoidable for any irreflexive symmetric
  relation, since `a R b` and `b R a` would otherwise give `a R a`.
- Structure: `fullSiblingOf_siblingOf`, `halfSiblingOf_siblingOf`,
  `maternalHalfSiblingOf_halfSiblingOf`, `paternalHalfSiblingOf_halfSiblingOf`,
  `maternalGrandparentOf_grandparentOf`, `paternalGrandparentOf_grandparentOf`,
  `maternalGreatGrandparentOf_greatGrandparentOf`, the paternal twin,
  `maternalParentalSiblingOf_parentalSiblingOf`, the paternal twin,
  `maternalCousinOf_cousinOf`, `paternalCousinOf_cousinOf`.
- Chains as stated by KIN v1: `grandparentOf_of_parentOf_parentOf`,
  `maternalGrandparentOf_of_parentOf_eggParentOf`,
  `paternalGrandparentOf_of_parentOf_spermParentOf`,
  `greatGrandparentOf_of_grandparentOf_parentOf`,
  `cousinOf_of_childOf_siblingOf_parentOf`.
- Ancestry: `grandparentOf_ancestorOf`, `greatGrandparentOf_ancestorOf`.
- Consanguinity: `siblingOf_consanguineous`, `grandparentOf_consanguineous`,
  and with an `a ≠ b` hypothesis `parentalSiblingOf_consanguineous` and
  `cousinOf_consanguineous`.

Checked counterexamples (in `Examples/`): `SiblingOf` and `HalfSiblingOf`
are not transitive; `MaternalCousinOf` is not symmetric.

## Multiple births (`Kinship/MultipleBirth.lean`)

| Relation | Definition |
| --- | --- |
| `MultipleBirthSiblingOf a b` | `a ≠ b ∧ birth a ≠ none ∧ birth a = birth b` |
| `MonozygoticSiblingOf a b` | `a ≠ b ∧ zygote a ≠ none ∧ zygote a = zygote b` |
| `PolyzygoticSiblingOf a b` | `MultipleBirthSiblingOf a b ∧ zygote a ≠ none ∧ zygote b ≠ none ∧ zygote a ≠ zygote b` |

Twins with unknown zygosity are multiple-birth siblings and neither
monozygotic nor polyzygotic.

Theorems: `multipleBirthSiblingOf_symm`, `multipleBirthSiblingOf_trans`
(for distinct individuals, as with full siblings), `monozygoticSiblingOf_symm`,
`monozygoticSiblingOf_trans` (likewise),
`monozygoticSiblingOf_multipleBirthSiblingOf`,
`monozygoticSiblingOf_shares_parents`,
`monozygoticSiblingOf_fullSiblingOf` (given both parents of `a` known),
`polyzygoticSiblingOf_symm`, `polyzygoticSiblingOf_multipleBirthSiblingOf`,
`not_monozygoticSiblingOf_of_polyzygoticSiblingOf`.

Checked counterexamples: `PolyzygoticSiblingOf` is not transitive
(monozygotic pair A, B plus a third triplet C from a second zygote);
`MultipleBirthSiblingOf` does not imply `FullSiblingOf` or
`Consanguineous` (embryo transfer with two genetically unrelated embryos).

## KIN interpretation (`Kinship/KIN/`)

`KINTerm` is an inductive type with one constructor per interpreted term,
named after the KIN label without the `is` prefix and `Of` suffix, for
example `biologicalParent`, `fullSibling`, `maternalCousin`. Identifiers
live only in the documentation table.

`Realizes (P : Pedigree Ind) (term : KINTerm) (a b : Ind) : Prop` maps
each term to the relation above, ordered from subject `a` to object `b`
as GA4GH directs its `Relationship` records. `biologicalRelative`
(KIN_002) is interpreted as `Consanguineous a b ∨ MonozygoticSiblingOf a b`,
since monozygotic twins with unrecorded parents share a genome but no
recorded ancestor. `Realizes` has a `Decidable` instance.

Interpreted terms and their draft v1 identifiers:

| Term | KIN id | Relation |
| --- | --- | --- |
| biologicalRelative | KIN_002 | `Consanguineous ∨ MonozygoticSiblingOf` |
| biologicalParent | KIN_200 | `ParentOf` |
| biologicalChild | KIN_032 | `ChildOf` |
| biologicalMother | KIN_027 | `EggParentOf` |
| biologicalFather | KIN_028 | `SpermParentOf` |
| biologicalSibling | KIN_007 | `SiblingOf` |
| fullSibling | KIN_008 | `FullSiblingOf` |
| halfSibling | KIN_012 | `HalfSiblingOf` |
| maternalHalfSibling | KIN_054 | `MaternalHalfSiblingOf` |
| paternalHalfSibling | KIN_055 | `PaternalHalfSiblingOf` |
| multipleBirthSibling | KIN_009 | `MultipleBirthSiblingOf` |
| monozygoticMultipleBirthSibling | KIN_010 | `MonozygoticSiblingOf` |
| polyzygoticMultipleBirthSibling | KIN_011 | `PolyzygoticSiblingOf` |
| biologicalGrandparent | KIN_207 | `GrandparentOf` |
| biologicalMaternalGrandparent | KIN_208 | `MaternalGrandparentOf` |
| biologicalPaternalGrandparent | KIN_209 | `PaternalGrandparentOf` |
| biologicalGrandchild | KIN_036 | `GrandchildOf` |
| biologicalGreatGrandparent | KIN_210 | `GreatGrandparentOf` |
| biologicalMaternalGreatGrandparent | KIN_211 | `MaternalGreatGrandparentOf` |
| biologicalPaternalGreatGrandparent | KIN_212 | `PaternalGreatGrandparentOf` |
| biologicalGreatGrandchild | KIN_047 | `GreatGrandchildOf` |
| biologicalParentalSibling | KIN_201 | `ParentalSiblingOf` |
| biologicalMaternalParentalSibling | KIN_202 | `MaternalParentalSiblingOf` |
| biologicalPaternalParentalSibling | KIN_203 | `PaternalParentalSiblingOf` |
| biologicalNibling | KIN_215 | `NiblingOf` |
| biologicalCousin | KIN_204 | `CousinOf` |
| biologicalMaternalCousin | KIN_205 | `MaternalCousinOf` |
| biologicalPaternalCousin | KIN_206 | `PaternalCousinOf` |

Documented approximation: KIN defines biological mother as egg provider
and gestational carrier, and separates ovum and sperm donors from mother
and father. Version 1 records genetic parentage only, so mother means egg
parent and father means sperm parent, and maternal and paternal variants
follow the egg and sperm lines. Not interpreted: `isRelativeOf` (KIN_001,
includes social relatives), sperm donor (KIN_004), gestational carrier
(KIN_005), surrogate ovum donor (KIN_006), mitochondrial donor (KIN_029),
ovum donor (KIN_038), the social subtree under KIN_019, and all deprecated
terms. The docs list these explicitly.

Theorems in `KIN/Realizes.lean`, each stated over `Realizes` so that the
KIN axioms are checked against the model rather than restated:

- Inverse pairs held by KIN v1: parent and child, grandparent and
  grandchild, great-grandparent and great-grandchild, parental sibling and
  nibling.
- Symmetry declared by KIN v1 and holding here: KIN_002, 007, 008, 009,
  010, 011, 012, 054, 055, 204.
- Transitivity declared by KIN v1 and holding here for distinct
  individuals: KIN_008, 009, 010.
- Property chains: the five chains in KIN v1.
- Subproperty edges among interpreted terms that hold: every interpreted
  term except KIN_009 and KIN_011 implies `biologicalRelative`, with an
  `a ≠ b` hypothesis for the parental-sibling, nibling and cousin terms; the
  sibling, grandparent, great-grandparent, parental-sibling and cousin
  refinements imply their parents; KIN_010 implies KIN_009; KIN_010
  implies KIN_008 when parents are known.

Divergences from the KIN v1 draft, each with a checked counterexample and
recorded in `docs/kinship.md` for feedback on the KIN pull request:

1. KIN_205 and KIN_206 (maternal and paternal cousin) are declared
   symmetric. From the other cousin's perspective the line may differ, so
   the model treats them as directed.
2. KIN_011 (polyzygotic multiple-birth sibling) is declared transitive.
   Under the pairwise reading it is not; under a birth-event reading it
   would be, and the draft does not say which is meant.
3. KIN_009 (multiple-birth sibling) is a subproperty of KIN_008 (full
   sibling). Embryo transfer breaks this; the model keeps them independent.
4. The GA4GH docs say an OWL reasoner can detect parent-child cycles.
   OWL 2 DL cannot declare a transitive ancestor relation irreflexive, so
   the model carries acyclicity as the `generation` witness instead.
5. KIN_008, 009 and 010 are declared symmetric and transitive. Under OWL
   semantics anyone with a full sibling is then their own full sibling.
   The model keeps these relations irreflexive and states transitivity
   for distinct individuals only.

## Examples

Each example defines an inductive individual type deriving `DecidableEq`
and `Fintype`, a `Pedigree` whose proof fields are discharged by `decide`,
and named theorems with independently stated expected results. Every
example includes the acyclicity check `∀ x, ¬ P.AncestorOf x x` and at
least one negative check per relation it exercises.

- `ThreeGenerations`: two founder grandparents, their daughter and son,
  the daughter's partner (a founder), the daughter's two children, the
  son's child. Checks parent, egg and sperm parent uniqueness, ancestor
  and non-ancestor, generation values, founders, full siblings,
  grandparents with maternal and paternal variants, great-grandparent
  absence, parental sibling and nibling, cousin, maternal cousin in one
  direction and paternal in the other (the KIN_205 counterexample),
  consanguinity between cousins and its absence between the founders, and
  `Realizes` for each interpreted term used.
- `HalfSiblings`: one father with children by two mothers, one of whom
  has a child by another father. Checks maternal and paternal half
  siblings, `halfSiblingOf_iff`, the sibling and half-sibling
  non-transitivity counterexamples, and half cousins classified as cousins.
- `Selfing`: a founder plant X that is both egg and sperm parent of two
  offspring, one offspring selfed again, a second founder Y with a
  reciprocal cross against X, and a cross in which X is the egg parent of
  one individual and the sperm parent of another whose other parents
  differ. Checks that egg and sperm parent coincide, the selfed offspring
  are full siblings, the reciprocal-cross children are full siblings, the
  cross-role pair are half siblings that are neither maternal nor
  paternal, the second-generation individual is X's grandchild through
  both lines, and consanguinity.
- `Triplets`: a monozygotic pair and a third triplet from a second zygote,
  a twin pair with unknown zygosity, and an embryo-transfer twin pair with
  distinct genetic parents. Checks the multiple-birth theorems on concrete
  data and the three multiple-birth counterexamples.

## Documentation

`docs/kinship.md` states the representation and its generality choices,
the relation definitions, the KIN mapping table with the approximation
note and the uninterpreted terms, the four divergences, and the deferred
features with a sentence on how each attaches. `README.md` gains a
"Kinship" section; `docs/organization.md`
adds the domain to its tree and dependency paragraph. `AGENTS.md` needs
no change.

## Verification

`just test` is the only gate: discovery, forbidden-construct grep, full
build with warnings as errors, and the axiom audit cover the new modules
automatically. No new tooling, scripts, or CI changes.

## Follow-ons, in likely order

1. Gestational carrier and donor roles, making KIN_004, 005, 006, 027,
   028, 029 and 038 exact.
2. Kinship and inbreeding coefficients over `ℚ` by recursion on
   `generation`, with `Consanguineous a b ↔ 0 < kinship a b` for known
   pedigrees.
3. GA4GH `Relationship` records, tree consistency, reduced form and a
   round-trip theorem, once the v1 PR lands.
4. Mendelian consistency of genotypes against `Genome.Variant`, as an
   explicit integration module.
5. A PED format adapter under `Kinship/Format/`, which then needs sex.
