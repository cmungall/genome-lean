import Genome.Examples.VariantFixtures
import Genome.Examples.ToyTranscript

namespace Genome.Examples.Inversions

open Base VariantFixtures

def original (strand : Strand) : Sequence (genome 6) :=
  reference 6 strand [A, A, G, C, A, A] rfl

def inverted (strand : Strand) : Sequence (genome 6) :=
  reference 6 strand [G, C, T, T, A, A] rfl

def inversion (strand : Strand) : Edit (genome 6) :=
  edit 6 strand 0 4 (by decide) (by decide) [A, A, G, C] [G, C, T, T] rfl

theorem inversion_recognized (strand : Strand) : (inversion strand).kind = .inversion := by
  cases strand <;> decide

theorem inversion_applies (strand : Strand) :
    (inversion strand).apply (original strand) = some (inverted strand).bases := by
  cases strand <;> decide

theorem inversion_preserves_length (strand : Strand) :
    (inverted strand).bases.length = (genome 6).length :=
  (inversion strand).apply_inversion_length
    ((Edit.kind_inversion_iff _).mp (inversion_recognized strand))
    _ _ (inversion_applies strand)

theorem inverse_roundtrip (strand : Strand) :
    ((inversion strand).inverse (by cases strand <;> rfl)).apply (inverted strand) =
      some (original strand).bases :=
  Edit.apply_inverse _ _ _ _ (inversion_applies strand)

theorem inversion_projected (strand : Strand) :
    ((inversion strand).projectTranscript (transcript 6 (by decide) strand)).map
      (fun e => (e.span.lo, e.span.hi, e.ref, e.alt, e.kind)) =
      some (0, 4, [A, A, G, C], [G, C, T, T], .inversion) := by
  cases strand <;> decide

theorem coding_inversion (strand : Strand) :
    codingChange (transcript 6 (by decide) strand) (coding 6 (by decide) (by decide))
      (original strand) (inversion strand) =
      some ([A, A, G, C, A, A], [G, C, T, T, A, A]) := by
  cases strand <;> decide

theorem inversion_peptides :
    translateDNA GeneticCode.standard [A, A, G, C, A, A] = some [some .Lys, some .Gln] ∧
    translateDNA GeneticCode.standard [G, C, T, T, A, A] = some [some .Ala, none] := by decide

theorem inversion_effect (strand : Strand) :
    classifyCodingEffectFine (transcript 6 (by decide) strand)
      (coding 6 (by decide) (by decide)) (original strand) (inversion strand) =
      some .stopGained := by
  cases strand <;> decide

def wrongReference : Edit (genome 6) :=
  { inversion .plus with ref := [A, A, A, A], alt := [T, T, T, T] }

theorem mismatched_edit_is_inversion : wrongReference.kind = .inversion := by decide
theorem mismatch_rejected : wrongReference.apply (original .plus) = none := by decide

theorem mismatch_effect_rejected :
    classifyCodingEffect (transcript 6 (by decide) .plus) (coding 6 (by decide) (by decide))
      (original .plus) wrongReference = none := by decide

def palindrome : Edit (genome 6) :=
  edit 6 .plus 0 4 (by decide) (by decide) [A, C, G, T] [A, C, G, T] rfl
def singleBase : Edit (genome 6) :=
  edit 6 .plus 0 1 (by decide) (by decide) [A] [T] rfl
def empty : Edit (genome 6) := edit 6 .plus 0 0 (by decide) (by decide) [] [] rfl
def emptyInsertion : Edit (genome 6) := edit 6 .plus 0 0 (by decide) (by decide) [] [A] rfl
def onlyReverse : Edit (genome 6) :=
  edit 6 .plus 0 4 (by decide) (by decide) [A, A, G, C] [C, G, A, A] rfl
def onlyComplement : Edit (genome 6) :=
  edit 6 .plus 0 4 (by decide) (by decide) [A, A, G, C] [T, T, C, G] rfl

theorem palindrome_unchanged : revcomp palindrome.ref = palindrome.ref := by decide
theorem palindrome_unsupported : palindrome.kind = .unsupported := by decide
theorem single_base_is_snv : singleBase.kind = .snv := by decide
theorem empty_unsupported : empty.kind = .unsupported := by decide
theorem empty_insertion_is_insertion : emptyInsertion.kind = .insertion := by decide
theorem reverse_is_only_mnv : onlyReverse.kind = .mnv := by decide
theorem complement_is_only_mnv : onlyComplement.kind = .mnv := by decide

def wholeReferenceInversion : Edit (genome 6) :=
  edit 6 .plus 0 6 (by decide) (by decide) [A, A, G, C, A, A] [T, T, G, C, T, T] rfl

theorem whole_reference_recognized : wholeReferenceInversion.kind = .inversion := by decide
theorem whole_reference_applies :
    wholeReferenceInversion.apply (original .plus) = some [T, T, G, C, T, T] := by decide

def secondCodon : CDS (cdna 6) := ⟨⟨⟨3, 6, by decide, by decide⟩, by decide⟩, by decide⟩

theorem crossing_cds_rejected (strand : Strand) :
    classifyCodingEffect (transcript 6 (by decide) strand) secondCodon
      (original strand) (inversion strand) = none := by
  cases strand <;> decide

def crossingExons : Edit ToyTranscript.genome :=
  ⟨⟨2, 8, by decide, by decide⟩, [G, A, A, A, A, G], [C, T, T, T, T, C], rfl⟩
def intronic : Edit ToyTranscript.genome :=
  ⟨⟨3, 7, by decide, by decide⟩, [A, A, A, A], [T, T, T, T], rfl⟩

theorem crossing_is_inversion : crossingExons.kind = .inversion := by decide
theorem crossing_exons_rejected :
    crossingExons.projectTranscript ToyTranscript.transcript = none := by decide
theorem crossing_exons_effect_rejected :
    classifyCodingEffect ToyTranscript.transcript ToyTranscript.coding ToyTranscript.reference
      crossingExons = none := by decide
theorem intronic_inversion_rejected :
    classifyCodingEffect ToyTranscript.transcript ToyTranscript.coding ToyTranscript.reference
      intronic = none := by decide

end Genome.Examples.Inversions
