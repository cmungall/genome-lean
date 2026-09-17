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
