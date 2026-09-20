# Universal claims. PROOF.bend supplies their implementations; regression
# equalities in Tests/Acceptance.bend use independently stated expected values.
import Base
import ./Genome/Coord.bend as C
import ./Genome/Seq.bend as S
import ./Genome/Variant.bend as V
import ./Biochemistry.bend as B

law complement_involutive:
  for b: S.Base
  {S.complement(S.complement(b)) == b : S.Base}

law complement_all_involutive:
  for xs: List<&2, S.Base>
  {S.complementAll(S.complementAll(xs)) == xs : List<&2, S.Base>}

law converse_involutive:
  for r: C.AllenRel
  {C.converse(C.converse(r)) == r : C.AllenRel}

law strand_reflexive:
  for s: C.Strand
  {C.strandEq(s, s) == True{} : Bool}

law reaction_reverse_involutive:
  for r: B.Reaction
  {B.reverse(B.reverse(r)) == r : B.Reaction}

law reaction_reverse_scale:
  for r: B.Reaction
  for n: Nat
  {B.reverse(B.scale(r, n)) == B.scale(B.reverse(r), n) : B.Reaction}

law integer_negation_involutive:
  for x: B.Integer
  {B.integerNegate(B.integerNegate(x)) == x : B.Integer}

law balance_contract:
  for catalog: List<&2, B.Species>
  for r: B.Reaction
  {B.checkBalance(catalog, r) == Bool.and(B.atomBalanced(catalog, r), B.chargeBalanced(catalog, r)) : Bool}

law classify_equal_synonymous:
  for sameProtein: Bool
  for sameLength: Bool
  {V.isSynonymous(Some{V.classifyEqual(sameProtein, sameLength)}) == sameProtein : Bool}

law classify_proteins_synonymous:
  for before: Maybe<&2, List<&2, Maybe<&2, S.AminoAcid>>>
  for after: Maybe<&2, List<&2, Maybe<&2, S.AminoAcid>>>
  for sameLength: Bool
  {V.isSynonymous(V.classifyProteins(before, after, sameLength)) == V.synonymousProteins(before, after) : Bool}

law classify_sequences_synonymous:
  for +before: List<&2, S.Base>
  for +after: List<&2, S.Base>
  {V.isSynonymous(V.classifySequences(~S.standard, before, after)) == V.synonymous(~S.standard, before, after) : Bool}
