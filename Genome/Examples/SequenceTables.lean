import Genome.Seq.ReverseComplement
import Genome.Seq.GeneticCode

/-!
# Independently specified sequence tables

Algebraic laws alone do not select the biological complement or translation table.
These literal expectations pin their entries, ordering, and sequence orientation.
-/

namespace Genome.Examples.SequenceTables

open Base

theorem dna_complement_table :
    [A, C, G, T].map Base.complement = [T, G, C, A] := by decide

private def space : Space := ⟨"nonpalindromic-dna", 4⟩
private def sequence : Sequence space := ⟨[A, A, C, G], by decide⟩

theorem sequence_reverse_complement_has_expected_bases :
    sequence.reverseComplement = ⟨[C, G, T, T], by decide⟩ := by decide

theorem codon_from_list_preserves_order :
    Codon.ofList [G, A, T] (by decide) = Codon.ofBases G A T := by decide

theorem codon_to_list_preserves_order :
    (Codon.ofList [G, A, T] (by decide)).toList = [G, A, T] := by decide

theorem amino_acid_letter_table :
    ([.Ala, .Arg, .Asn, .Asp, .Cys, .Gln, .Glu, .Gly, .His, .Ile,
      .Leu, .Lys, .Met, .Phe, .Pro, .Ser, .Thr, .Trp, .Tyr, .Val] : List AminoAcid).map
        AminoAcid.toChar = "ARNDCQEGHILKMFPSTWYV".toList := by decide

/-- Third position varies fastest; changing each larger position crosses a row boundary. -/
theorem genetic_code_table_order :
    ([0, 1, 2, 3, 4, 15, 16, 31, 32, 47, 48, 63].map fun i =>
      (GeneticCode.standardTableCodons[i]?).map Codon.toList) =
        [some [T, T, T], some [T, T, C], some [T, T, A], some [T, T, G],
          some [T, C, T], some [T, G, G], some [C, T, T], some [C, G, G],
          some [A, T, T], some [A, G, G], some [G, T, T], some [G, G, G]] := by decide

theorem genetic_code_table_has_no_sixty_fifth_entry :
    GeneticCode.standardTableCodons[64]? = none := by decide

/-- The complete independent row is the NCBI reference recorded by the library. -/
theorem published_standard_reference_row :
    GeneticCode.standardReference =
      "FFLLSSSSYY**CC*WLLLLPPPPHHQQRRRRIIIMTTTTNNKKSSRRVVVVAAAADDEEGGGG" := by decide

theorem standard_assigns_methionine_and_all_three_stops :
    GeneticCode.standardBases A T G = some .Met ∧
    GeneticCode.standardBases T A A = none ∧
    GeneticCode.standardBases T A G = none ∧
    GeneticCode.standardBases T G A = none := by decide

end Genome.Examples.SequenceTables
