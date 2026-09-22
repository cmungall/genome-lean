# Kinship model

`Kinship.Pedigree Ind` records genetic parentage over a caller-supplied individual
type: an optional egg parent and an optional sperm parent per individual, and a
`generation` function that strictly increases from parent to child. The generation
witness makes the parent graph acyclic by construction and is decidable over a
finite type. Optional `birth` and `zygote` labels record multiple births.

The GA4GH Pedigree Standard v1 draft and the KIN ontology v1 draft supplied the
requirements and the vocabulary. The model is tree-first; KIN terms are an
interpretation over derived relations, as `Genome/SO` does for SO terms.

## Generality choices

- Unknown parents are `none`. A founder has both parents unknown.
- The egg and sperm parent may be the same individual, so selfing is representable.
- Nothing refers to sex. Mother and father in the KIN interpretation mean egg
  parent and sperm parent.
- A shared zygote forces a shared birth and identical genetic parents. A shared
  birth forces neither, because embryo transfer can produce multiple-birth
  siblings with different genetic parents.

## Relations

All relations are in `namespace Kinship.Pedigree` and are decidable given
`DecidableEq Ind`, plus `Fintype Ind` where a quantifier is involved. "Known"
means the `Option` is `some`.

| Relation | Meaning |
| --- | --- |
| `EggParentOf p c`, `SpermParentOf p c` | `p` is the egg or sperm parent of `c` |
| `ParentOf p c` | either role; `ChildOf` is its converse |
| `AncestorOf a c` | transitive closure of `ParentOf`; decided by `ancestorSearch` |
| `AncestorOrSelf a c` | `a = c` or ancestor |
| `Consanguineous a b` | distinct, with a common ancestor-or-self |
| `SiblingOf a b` | distinct, sharing at least one known parent |
| `FullSiblingOf a b` | distinct, the same two known parents in either role |
| `HalfSiblingOf a b` | sibling and not full sibling |
| `MaternalHalfSiblingOf`, `PaternalHalfSiblingOf` | half siblings sharing the egg or sperm parent |
| `GrandparentOf g c` and maternal/paternal variants | parent of a parent; the variant names the line through `c`'s egg or sperm parent |
| `GreatGrandparentOf g c` and variants | grandparent of a parent |
| `GrandchildOf`, `GreatGrandchildOf` | converses |
| `ParentalSiblingOf u c` and variants | sibling of a parent of `c` |
| `NiblingOf n u` | converse of `ParentalSiblingOf` |
| `CousinOf a b` and maternal/paternal variants | a parent of `a` is a sibling of a parent of `b`; the variant names `a`'s line and is directed |
| `MultipleBirthSiblingOf a b` | distinct, same recorded birth |
| `MonozygoticSiblingOf a b` | distinct, same recorded zygote |
| `PolyzygoticSiblingOf a b` | same birth, known and distinct zygotes |

Consequences worth knowing:

- Full sibling includes the children of a reciprocal cross.
- A parent shared in different roles gives a half sibling that is neither
  maternal nor paternal (`Kinship.Examples.Selfing`).
- Cousin goes through `SiblingOf`, which includes half siblings, so half cousins
  are cousins.
- Cousin and parental sibling are not irreflexive: after a mating between
  siblings an individual is its own cousin, and after a mating between parent
  and child an individual is its own parental sibling. Theorems about those
  relations take `a ≠ b` where needed.
- Transitivity of full sibling, multiple-birth sibling and monozygotic sibling
  is stated for distinct individuals, which is unavoidable for an irreflexive
  symmetric relation.
- Twins with unknown zygosity are multiple-birth siblings and neither
  monozygotic nor polyzygotic.

## KIN interpretation

`Kinship.Realizes P term a b` is ordered from subject `a` to object `b`, as
GA4GH directs its `Relationship` records. Identifiers are from the KIN v1 draft
([ga4gh/pedigree_family_history_terminology#55](https://github.com/ga4gh/pedigree_family_history_terminology/pull/55)).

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

Approximation: KIN defines biological mother as egg provider and gestational
carrier, and separates ovum and sperm donors from mother and father. This
version records genetic parentage only, so mother means egg parent, father
means sperm parent, and maternal and paternal variants follow the egg and sperm
lines. `biologicalRelative` includes monozygotic siblings because they share a
genome even when no ancestor is recorded.

Not interpreted: `isRelativeOf` (KIN_001, includes social relatives), sperm
donor (KIN_004), gestational carrier (KIN_005), surrogate ovum donor (KIN_006),
mitochondrial donor (KIN_029), ovum donor (KIN_038), the social subtree under
`isSocialLegalRelativeOf` (KIN_019), and all deprecated terms.

`Kinship/KIN/Realizes.lean` checks, against the model, the inverse pairs, the
symmetry and transitivity declarations that hold, the five property chains, and
the subproperty edges among interpreted terms.

## Divergences from the KIN and GA4GH v1 drafts

The first three are backed by checked counterexamples in `Kinship/Examples/`;
the last two are consequences of the representation.

1. KIN_205 and KIN_206 (maternal and paternal cousin) are declared symmetric.
   From the other cousin's perspective the line may differ, so the model treats
   them as directed (`ThreeGenerations.maternal_cousin_not_symmetric`).
2. KIN_011 (polyzygotic multiple-birth sibling) is declared transitive. Under
   the pairwise reading it is not; under a birth-event reading it would be, and
   the draft does not say which is meant (`Triplets.polyzygotic_not_transitive`).
3. KIN_009 (multiple-birth sibling) is a subproperty of KIN_008 (full sibling).
   Embryo transfer breaks this; the model keeps them independent
   (`Triplets.embryo_transfer`).
4. The GA4GH documentation says an OWL reasoner can detect parent-child cycles.
   OWL 2 DL cannot declare a transitive ancestor relation irreflexive, so the
   model carries acyclicity as the `generation` witness instead.
5. KIN_008, 009 and 010 are declared symmetric and transitive. Under OWL
   semantics anyone with a full sibling is then their own full sibling. The
   model keeps these relations irreflexive and states transitivity for distinct
   individuals only.

## Deferred

- Gestational carrier and donor roles, which would make KIN_004, 005, 006, 027,
  028, 029 and 038 exact; they attach as further optional parent fields.
- Social and legal relations (KIN_019 subtree), as a separate relation set.
- Sex, gender, names, dates, population descriptors, external identifiers,
  pedigree status and narrative, as attributes outside the relational core.
- GA4GH `Relationship` records, the tree-versus-relationship consistency rule,
  and reduced-form normalization, as an adapter once the v1 draft lands.
- Kinship and inbreeding coefficients over `ℚ` by recursion on `generation`.
- Mendelian consistency of genotypes against `Genome.Variant`, as an explicit
  integration module.
- A PED format adapter under `Kinship/Format/`.
