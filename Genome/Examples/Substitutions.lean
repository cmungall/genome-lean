import Genome.Examples.VariantFixtures

namespace Genome.Examples.Substitutions

open Base VariantFixtures

def serineReference (strand : Strand) : Sequence (genome 3) :=
  reference 3 strand [T, C, T] rfl

def serineMNV (strand : Strand) : Edit (genome 3) :=
  edit 3 strand 0 2 (by decide) (by decide) [T, C] [A, G] rfl

theorem mnv_recognized (strand : Strand) : (serineMNV strand).kind = .mnv := by
  cases strand <;> decide

theorem mnv_projected (strand : Strand) :
    ((serineMNV strand).projectTranscript (transcript 3 (by decide) strand)).map
      (fun e => (e.span.lo, e.span.hi, e.ref, e.alt)) = some (0, 2, [T, C], [A, G]) := by
  cases strand <;> decide

/-- The minus-strand genomic alleles are GA -> CT, which project as TC -> AG. -/
theorem minus_mnv_forward_alleles :
    (serineMNV .minus).ref = [G, A] ∧ (serineMNV .minus).alt = [C, T] := by decide

theorem mnv_coding_sequences (strand : Strand) :
    codingChange (transcript 3 (by decide) strand) (coding 3 (by decide) (by decide))
      (serineReference strand) (serineMNV strand) = some ([T, C, T], [A, G, T]) := by
  cases strand <;> decide

theorem serine_peptides :
    translateDNA GeneticCode.standard [T, C, T] = some [some .Ser] ∧
    translateDNA GeneticCode.standard [A, G, T] = some [some .Ser] := by decide

theorem synonymous_mnv (strand : Strand) :
    classifyCodingEffect (transcript 3 (by decide) strand) (coding 3 (by decide) (by decide))
      (serineReference strand) (serineMNV strand) = some .synonymous := by
  cases strand <;> decide

def boundaryReference (strand : Strand) : Sequence (genome 6) :=
  reference 6 strand [A, T, G, G, C, T] rfl
def boundaryMNV (strand : Strand) : Edit (genome 6) :=
  edit 6 strand 2 4 (by decide) (by decide) [G, G] [A, A] rfl

theorem codon_boundary_mnv (strand : Strand) : (boundaryMNV strand).kind = .mnv := by
  cases strand <;> decide

theorem codon_boundary_sequences (strand : Strand) :
    codingChange (transcript 6 (by decide) strand) (coding 6 (by decide) (by decide))
      (boundaryReference strand) (boundaryMNV strand) =
      some ([A, T, G, G, C, T], [A, T, A, A, C, T]) := by
  cases strand <;> decide

theorem codon_boundary_peptides :
    translateDNA GeneticCode.standard [A, T, G, G, C, T] = some [some .Met, some .Ala] ∧
    translateDNA GeneticCode.standard [A, T, A, A, C, T] = some [some .Ile, some .Thr] := by decide

theorem codon_boundary_missense (strand : Strand) :
    classifyCodingEffectFine (transcript 6 (by decide) strand) (coding 6 (by decide) (by decide))
      (boundaryReference strand) (boundaryMNV strand) = some .missense := by
  cases strand <;> decide

end Genome.Examples.Substitutions
