# Coordinate contract

`Space` names a finite linear coordinate space and records its length. `Locus S`
is `Fin S.length`: it identifies an existing base, so the coordinate immediately
after the final base is not a locus.

`Span S` is a bounded, zero-based, half-open interval `[lo, hi)`, with
`0 ≤ lo ≤ hi ≤ S.length`. Its length is `hi - lo`, and `Span.Mem x p` means
`x.lo ≤ p < x.hi`. A `Region S` additionally proves `lo < hi`. Allen and GIA
relations require regions; general span operations also support empty spans.

## Empty spans and boundaries

`[p, p)` has length zero and contains no bases. It can describe a boundary,
including `[S.length, S.length)` after the last base. Empty spaces admit spans
but no regions.

`Span.contains x y` is **endpoint containment**:
`x.lo ≤ y.lo ∧ y.hi ≤ x.hi`. Thus `[4, 8)` contains the boundary span `[8, 8)`,
although base coordinate `8` is not a member of `[4, 8)`. Empty spans retain their
positions: this predicate does not treat every empty span as contained everywhere.

`Span.overlaps x y` means `max x.lo y.lo < min x.hi y.hi`, equivalent to sharing
a base coordinate. Every empty span is disjoint from every span, even when its
boundary lies inside the other span. The shorter formula
`x.lo < y.hi ∧ y.lo < x.hi` is equivalent only when both spans are nonempty;
`Region.overlaps_iff_endpoints` records that requirement.

`Span.abuts x y` is directional: `x.hi = y.lo`. Abutting spans are disjoint.
`Span.append x y h` joins spans with evidence `h : x.abuts y`; its length is the
sum of their lengths. These statements also hold for empty spans.

## Exact Allen relations

`classifyAllen x y` returns one of the thirteen `AllenRel` constructors.
`AllenRel.Holds` gives their endpoint definitions. `classifyAllen_sound` proves
that the result holds, and `allen_exactly_one` proves existence and uniqueness
for every pair of regions in the same space. `AllenRel.converse` exchanges the
operands and is involutive.

The Allen relations `starts`, `finishes`, `during`, and `contains` are strict:
their endpoint inequalities exclude equality of the entire intervals. Equality
has its own constructor, `equal`.

## GIA conventions

The `Genome.GIA` predicates are explicit unions of Allen primitives. Their
endpoint equivalence theorems define the public contract. The table uses
`a = x.span` and `b = y.span`.

| Predicate | Equivalent endpoint condition |
| --- | --- |
| `upstream x y` | `a.hi ≤ b.lo` |
| `downstream x y` | `b.hi ≤ a.lo` |
| `adjacent x y` | `a.hi = b.lo ∨ b.hi = a.lo` |
| `overlaps x y` / `overlapping x y` | `a.lo < b.hi ∧ b.lo < a.hi` |
| `contains x y` | `a.lo ≤ b.lo ∧ b.hi ≤ a.hi` |
| `within x y` | `b.lo ≤ a.lo ∧ a.hi ≤ b.hi` |
| `starts x y` | `a.lo = b.lo ∧ a.hi ≤ b.hi` |
| `finishes x y` | `b.lo ≤ a.lo ∧ a.hi = b.hi` |
| `coextensive x y` | `a.lo = b.lo ∧ a.hi = b.hi` |
| `disjoint x y` | `a.hi ≤ b.lo ∨ b.hi ≤ a.lo` |

**Use `GIA.upstreamOf strand` and `GIA.downstreamOf strand` for biological order.**
The shorter `upstream` and `downstream` names in the table describe only forward
coordinates and include adjacency; they do not inspect strand. On the plus
strand `upstreamOf` means `a.hi ≤ b.lo`, while on the minus strand it means
`b.hi ≤ a.lo`. `downstreamOf` reverses these conditions. The endpoint theorems
make both relations decidable without changing the stored coordinate convention.

`upstreamOf_minus_iff_reversed` and `downstreamOf_minus_iff_reversed` identify
minus-strand order with forward order after applying `revRegion` to both
operands. [`StrandedRelations.lean`](../Genome/Examples/StrandedRelations.lean)
checks both strands, including a high-coordinate flank upstream of a minus
transcript. Adjacent flanks are included on either strand.

GIA `starts` is an inclusive prefix relation; `finishes` is
an inclusive suffix relation. Both hold when `x = y`. GIA overlap includes
containment and coextensiveness, and excludes adjacency. These named conventions
are choices of this library and are made explicit to avoid ambiguity.

## Orientation

Stored spans use forward coordinates. `revSpan x` maps `[lo, hi)` to
`[S.length - hi, S.length - lo)`. It preserves length, handles both boundary
endpoints and empty spans, and is involutive. `Strand.orient` selects the identity
for `plus` and this reversal for `minus`.

## Transcript invariants

A `Transcript G Tx` requires at least one nonempty exon. Consequently `Tx.length`
is positive: empty exon lists and zero-length transcript spaces are rejected.
Exons appear in transcription order on a consistent strand; this order implies
their genomic spans are disjoint, so callers do not supply a second disjointness
proof. `Transcript.exons_ne_nil`, `length_pos`, and `genomic_disjoint` expose
these facts. The exon projections must tile the whole cDNA coordinate space.

Adjacent genomic exons are permitted on either strand. Their gap is empty and
does not produce an intron. `TranscriptEnvelope` only checks exact envelope
containment and attained endpoints; exon nonemptiness is already guaranteed by
the transcript type. Checked witnesses live in
[`TranscriptInvariants.lean`](../Genome/Examples/TranscriptInvariants.lean).

Executable witnesses for all thirteen Allen outcomes and the boundary cases
above are checked in
[`Genome/Examples/AllenRelations.lean`](../Genome/Examples/AllenRelations.lean).

## Reference coherence of projected edits

`Edit.projectExon_referenceMatches` proves that a genomic reference allele still
matches after projection into any exon belonging to the transcript. Its inputs
are a genomic reference match, exon membership, and a successful exon projection.
`Edit.projectTranscript_referenceMatches` gives the corresponding guarantee for
the transcript's unique successful projection, without requiring the caller to
identify the exon.

Both statements compare against `tx.splice reference` using the same reference
and transcript. Exact cDNA tiling recovers each member exon's oriented bases at
its cDNA span. Contained genomic slices then agree with their projected slices;
on the minus strand this reverses slice offsets and complements the alleles.
The proof also covers empty reference alleles when projection succeeds. It does
not change the policy that insertions exactly at exon boundaries are rejected.

`codingChange` retains its second runtime reference check. The transcript theorem
proves that this check must pass after the first genomic reference check and a
successful projection. This is a reference-coherence guarantee; a general
theorem that applying edits commutes with splicing remains separate future work.
[`MinusTranscript.lean`](../Genome/Examples/MinusTranscript.lean) derives a
minus-strand reference match from both general theorems, with an independently
specified projected edit.
