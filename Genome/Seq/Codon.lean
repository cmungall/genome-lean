import Genome.Seq.Base

namespace Genome

/-- A codon has exactly three DNA bases by construction. -/
@[ext] structure Codon where
  bases : Vector Base 3
  deriving DecidableEq, Repr

namespace Codon

def ofBases (a b c : Base) : Codon := ⟨#v[a, b, c]⟩

def ofList (xs : List Base) (h : xs.length = 3) : Codon :=
  ⟨⟨xs.toArray, by simpa using h⟩⟩

def toList (codon : Codon) : List Base := codon.bases.toList

@[simp] theorem toList_length (codon : Codon) : codon.toList.length = 3 := by
  simp [toList]

@[simp] theorem toList_ofBases (a b c : Base) : (ofBases a b c).toList = [a, b, c] := rfl

@[simp] theorem toList_ofList (xs : List Base) (h : xs.length = 3) :
    (ofList xs h).toList = xs := by
  simp [ofList, toList]

/-- Split an in-frame sequence into codons, with no discarded trailing bases. -/
def partition : (xs : List Base) → xs.length % 3 = 0 → List Codon
  | [], _ => []
  | [_], h => False.elim (by simp at h)
  | [_, _], h => False.elim (by simp at h)
  | a :: b :: c :: xs, h =>
      ofBases a b c :: partition xs (by simp only [List.length_cons] at h; omega)

theorem partition_flatten : (xs : List Base) → (h : xs.length % 3 = 0) →
    (partition xs h).flatMap toList = xs
  | [], _ => rfl
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | a :: b :: c :: xs, h => by
      simp only [partition, List.flatMap_cons, toList_ofBases,
        List.cons_append, List.nil_append]
      rw [partition_flatten]

theorem partition_length : (xs : List Base) → (h : xs.length % 3 = 0) →
    (partition xs h).length = xs.length / 3
  | [], _ => rfl
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | a :: b :: c :: xs, h => by
      simp only [partition, List.length_cons]
      rw [partition_length]
      omega

end Codon
end Genome
