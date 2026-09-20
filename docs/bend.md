# Bend implementation and verification

## Toolchain

The port targets Bend 2.0.5 at
[`0b7e2b11c1054f5d0f4eb955cadb47997ef1115d`](https://github.com/bendlang/bend/tree/0b7e2b11c1054f5d0f4eb955cadb47997ef1115d),
the supplied upstream's `main` revision inspected for this rewrite.
The [upstream guide](https://github.com/bendlang/bend/blob/0b7e2b11c1054f5d0f4eb955cadb47997ef1115d/guide/GUIDE.md)
describes affine values, dependent equality proofs, templates, and the JS/native
backends. `just setup` installs that source in `.bend/toolchain`; no global
compiler installation or package registry resolution is used. Bun runs the
compiler; clang builds the native executable. Build products are ignored.

## Representations and validation

The biological contracts are shared with the Lean reference. The Bend API uses
explicit algebraic data and validation instead of carrying every Lean proof in
each object. Constructors therefore create **candidate records**, not validation
certificates. Use the following operations at the boundary of an application:

| Data | Validator / checked construction | Validated operations |
| --- | --- | --- |
| Span / region | `Coord.valid`, `region`, `make`, `makeRegion` | Interval predicates, `classifyAllen`, `gia`, `append`, `reverse`, `orient` |
| Sequence | `Seq.valid`, `make`, `parse` | `slice`, `reverseComplement` |
| Exon / transcript | `Transcript.validExon`, `valid`, `make` | `exonToCDNA`, `exonToGenomic`, `toCDNA`, `toGenomic`, `splice`, `introns` |
| CDS | `Transcript.validCDS`, `makeCDS` | `cdsBases`, `codonIndex`, `codonRegion`, `codons`, `codonAt`, `translate` |
| Edit | `Variant.valid`, `make` | `referenceMatches`, `apply`, `projectExon`, `projectTranscript`, `codingChange`, `classifyCodingEffect` |
| Block / chain | `Assembly.valid`, `validChain` | `mapSpan`, `mapChain` |
| Feature | `Feature.valid` | `realizes` |
| Reaction / catalog | `Biochemistry.validCatalog`, `valid` | `atomBalanced`, `chargeBalanced`, `checkBalance`, `atomResidual`, `chargeResidual` |

`None` denotes a rejected operation; Boolean predicates return `False` for
invalid input. Coordinate projection, codon lookup, and chemical totals defer
arithmetic until after validation, so rejected extreme values cannot overflow
while computing an unused result. The alphabet and three-field codons are enforced by their data
types. Sequence parsers accept only uppercase A/C/G/T. Space identity is the
pair of name and length, preserving the original structural identity rule.

Low-level helpers such as `Coord.spanLength`, `Seq.sliceBases`,
`Transcript.cdnaCoord`, `spliceBases`, `intronsFrom`, `Assembly.mapContained`,
`sourceHits`, `candidates`, and biochemical `atomTotal` / `chargeTotal` operate
on already validated data. `*Result` and `*Checked` helpers implement internal
control flow; supplying an arbitrary Boolean is not validation evidence.
Use the checked operations listed above for external input. Bend currently has
no module visibility modifier, so these helpers remain technically importable.

Natural numbers avoid unsigned subtraction errors in validated geometry;
signed chemical values use `Integer{positive, negative}`, denoting their
mathematical difference. Distinct pairs may denote the same integer: use
`integerEq` for numerical equality and `integerShow` for a normalized display.
There is no floating-point arithmetic. The native runtime bounds each natural
number and intermediate to `2^48 - 1` and aborts on overflow; this is a runtime
limit absent from Lean's mathematical `Nat`/`Int` model. It is not arbitrary-
precision production chemistry or chromosome processing.

Species and element identities are caller-supplied strings. Each species has
one composition in a finite catalog, and each composition has unique element
keys. Repeated reaction terms add their multiplicities. Missing species,
duplicate species identities, and duplicate element keys are rejected, even
when the affected coefficient is zero. Balance checks all elements occurring
in the catalog; absent element counts are zero. Callers remain responsible for
supplying complete, correct formulas, including distinguishing unknown formulas
from known empty compositions. These representation choices replace Lean's
finite species/element types and total composition functions.

## Model correspondence

| Original Lean modules | Bend implementation |
| --- | --- |
| `Coord/Space`, `Span`, `Allen`, `GIA`, `Strand` | `Genome/Coord.bend` |
| `Seq/Base`, `ReverseComplement`, `Codon`, `GeneticCode` | `Genome/Seq.bend` |
| `Transcript/Splice`, `CDS` | `Genome/Transcript.bend` |
| `Variant/Edit`, `Effect` | `Genome/Variant.bend` |
| `Assembly/Block`, `Chain` | `Genome/Assembly.bend` |
| `Feature/Basic`, `SO/Terms`, `SO/Realizes` | `Genome/Feature.bend` |
| `Composition`, `Reaction/Basic`, `Balance` | `Biochemistry.bend` |

GIA constructors use distinct names to avoid confusion with strict Allen
relations: `Intersects` = GIA overlaps, `Includes` = contains, `Prefix` = starts,
and `Suffix` = finishes. `Within`, `Upstream`, `Downstream`, `Adjacent`,
`Coextensive`, and `Disjoint` retain their meanings. All use forward coordinates.

The standard genetic code follows the internal-codon assignments in
[NCBI table 1](https://www.ncbi.nlm.nih.gov/Taxonomy/Utils/wprintgc.cgi?chapter=tgencodes#SG1),
reviewed again for this port on 2026-09-18. Every assignment is independently
checked against the published amino-acid row. Alternative initiation rules are
not modeled. Translation continues after stops, and a template argument allows
other total codes. The ATP example retains the documented ionic states for
[Rhea 13066](https://www.rhea-db.org/rhea/13066); no biochemical assumptions were
changed to accommodate the new language.

## Proof and test coverage

`LAWS.bend` states eleven universal laws and `PROOF.bend` supplies checked
implementations: complement and pointwise complement involution; Allen converse
involution; strand equality reflexivity; reaction reversal involution and its
commutation with scaling; signed negation involution; the Boolean atom/charge
balance contract; and three layers connecting synonymy classification to equal
complete translations. No unchecked recursion, open holes, or foreign proof
implementations are allowed in first-party Bend sources.

`Tests/Acceptance.bend` contains 192 checked concrete equalities. These cover
all codons, interval outcomes, reference examples, and rejection cases. They
prove those particular computations, not universal generalizations.

`Tests/runtime.ts` uses the upstream compiler's JS bridge to execute the Bend
library. Its independent BigInt/string oracles cover every pair of valid spans
in an eight-base space; both strands over several exon layouts; every possible
edit interval in those small genomes; block inversion and competing mappings;
and generated reactions, signed residuals, scaling, and malformed catalogs.
A small transport adapter accounts for namespaced Bend constructors; the
biological implementation remains entirely in `.bend` files.
`Tests/Runtime.bend` runs 20 end-to-end checks on both JS and native C backends.
`Tests/All.bend` directly imports every first-party Bend module, enforced by the
source checker. The gate also verifies rejection of a deliberately false proof.

The complete Lean theorem suite has **not** been translated. In particular,
the general interval uniqueness/soundness proofs, arithmetic projection
roundtrips, splice length and tiling theorems, partition theorems, ontology
implications, and reaction scaling/conservation algebra remain in the `.lean`
reference. Their Bend counterparts have the finite/executable checks described
above, not a theorem establishing implementation equivalence between languages.
The Bend compiler and runtime also have a different trust base from Lean plus
its audited standard axioms. Do not describe the two verification suites as
formally equivalent.

## Scope

This remains a small library, not an annotation pipeline or a metabolic solver.
Circular/graph genomes, ambiguous DNA, trans-splicing, programmed frameshifts,
full SO semantics, alternative loci, normalization, VCF/HGVS/GFF/SBML adapters,
kinetics, thermodynamics, flux optimization, and GPU performance validation are
outside the implementation. Pure independent branches use Bend parallel lets
where practical; no claim about speedup is made.
