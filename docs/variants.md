# Variant kinds and coding effects

Edits are replacements in zero-based, half-open, forward genomic coordinates.
Applying an edit first checks its complete reference allele against the supplied
sequence. This representation does not parse or normalize HGVS expressions.

## Equal-length replacements

`Edit.IsInversion` requires more than one reference base, an alternative allele
equal to the reference's reverse complement, and an actual sequence change.
The convention follows the [HGVS inversion recommendations](https://hgvs-nomenclature.org/stable/recommendations/DNA/inversion/):
`AAGC -> GCTT` is an inversion; reversing alone (`CGAA`) or complementing alone
(`TTCG`) is not. A single-base `A -> T` is an SNV. An unchanged
reverse-complement palindrome remains an unsupported no-op.

`Edit.IsMNV` describes every changed equal-length replacement of more than one
base, including inversions. The executable kind chooses the more specific
`inversion` before `mnv`; `kind_inversion_iff`, `kind_mnv_iff`, and
`kind_mnv_or_inversion_iff` specify this precedence. Pure insertions and deletions
retain their existing meanings. Mixed-length replacements with both alleles
nonempty remain unsupported.

`Genome/Variant/Inversion.lean` proves general results rather than only checking
particular strings:

- Successful equal-length application preserves the coordinate-space length.
- The inverse edit swaps the alleles and keeps the span. Applying it to the
  updated sequence restores the original sequence, including at either endpoint.
- Exon projection preserves the reverse-complement relationship and inversion
  predicate on either strand. Both alleles are oriented together.

Coding classification requires reference agreement both before and after
projection, and containment within one exon and the CDS. Exon or CDS crossings
and intronic inversions remain unclassified. Insertion-boundary rules are unchanged.

## Refinement without changing the coarse API

`CodingEffect` retains its four outcomes. `FineCodingEffect` adds stop-aware
detail, and its `coarse` map recovers the original result exactly; this is proved
for both the sequence and transcript classifiers.

For an equal-length amino-acid change, the fine classifier compares aligned
peptide positions. A sense-to-stop change gives `stopGained`, a stop-to-sense
change gives `stopLost`, and an event containing both gives `stopChanged`.
With neither kind of stop transition, the change is `missense`.

`stopRetained` requires unchanged **complete translation** and an actual DNA
change at an aligned codon that is a stop before and after. An unchanged stop
elsewhere does not give a synonymous substitution this label. Theorems establish
that stop-retained is synonymous, stop gain/loss coarsen to amino-acid change,
and frameshift cannot be synonymous.

Translation retains stop markers and does not truncate at the first one. These
are positional codon-level consequences in a fixed CDS, not a prediction of the
length of a mature protein or a reconstructed extension beyond the CDS.
Initiation is not modeled, so the fine classifier does not infer `startLost`.

## Sequence Ontology interpretation

The [Sequence Ontology source](https://github.com/The-Sequence-Ontology/SO-Ontologies/blob/master/Ontology_Files/so.obo)
distinguishes these consequence terms (checked 2026-09-17). `Realizes` gives them
a restricted interpretation through the checked classifiers:

| Term | SO identifier | Interpretation in this model |
| --- | --- | --- |
| coding sequence variant | SO:0001580 | Any successful coarse classification |
| synonymous variant | SO:0001819 | Same complete translated sequence |
| protein-altering variant | SO:0001818 | Any nonsynonymous coarse outcome |
| frameshift variant | SO:0001589 | Coarse frameshift |
| in-frame indel | SO:0001820 | Coarse in-frame indel |
| missense variant | SO:0001583 | Fine missense, excluding stop transitions |
| stop gained | SO:0001587 | Fine gain, including mixed gain/loss |
| stop lost | SO:0001578 | Fine loss, including mixed gain/loss |
| stop-retained variant | SO:0001567 | Fine retained stop; implies synonymous |

`Realizes.classified_effect` covers every coarse outcome. The broad
`aminoAcidChange` outcome maps to `proteinAlteringVariant`, not `missenseVariant`.
The implementation is a documented SO subset, not a full ontology reasoner.

## Checked examples

`Genome/Examples/Inversions.lean` checks both orientations, updated-reference
roundtrips, full-reference and endpoint edits, palindromes, single-base and empty
cases, reverse-only/complement-only replacements, mismatches, and crossings.
`Substitutions.lean` checks the synonymous `TCT -> AGT` two-base MNV and an MNV
across a codon boundary on both strands. `StopEffects.lean` checks `TGG -> TGA`,
the inverse stop loss, `TAA -> TAG`, ordinary missense, mixed stop changes,
SO realization, and the unchanged-stop counterexample with explicit peptides.
