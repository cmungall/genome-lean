import Genome.Seq.Base

namespace Genome

/-- Reverse orientation and complement every DNA base. -/
def revcomp (bases : List Base) : List Base :=
  bases.reverse.map Base.complement

@[simp] theorem revcomp_len (bases : List Base) : (revcomp bases).length = bases.length := by
  simp [revcomp]

@[simp] theorem revcomp_involutive (bases : List Base) : revcomp (revcomp bases) = bases := by
  simp [revcomp, List.map_reverse, List.map_map, Function.comp_def]

theorem revcomp_append (a b : List Base) : revcomp (a ++ b) = revcomp b ++ revcomp a := by
  simp [revcomp]

/-- Reverse complementation reflects a bounded slice's offset while preserving
its length, including the zero-length case. -/
theorem revcomp_drop_take (bases : List Base) (offset count : Nat)
    (bounded : offset + count ≤ bases.length) :
    revcomp ((bases.drop offset).take count) =
      ((revcomp bases).drop (bases.length - (offset + count))).take count := by
  have start : bases.length - offset - count = bases.length - (offset + count) := by omega
  have size : bases.length - offset - (bases.length - (offset + count)) = count := by omega
  simp only [revcomp, List.reverse_take, List.reverse_drop, List.length_drop,
    List.drop_take, ← List.map_drop, ← List.map_take, start, size]

namespace Sequence

/-- The reverse complement uses the same length and named coordinate space. -/
def reverseComplement (seq : Sequence S) : Sequence S :=
  ⟨revcomp seq.bases, by simpa using seq.length_eq⟩

@[simp] theorem reverseComplement_involutive (seq : Sequence S) :
    seq.reverseComplement.reverseComplement = seq := by
  apply Sequence.ext
  exact revcomp_involutive seq.bases

end Sequence
end Genome
