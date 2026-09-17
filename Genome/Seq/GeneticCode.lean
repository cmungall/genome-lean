import Genome.Seq.Codon

namespace Genome

/-- The twenty amino acids in the standard genetic code. Termination is represented by `none`. -/
inductive AminoAcid where
  | Ala | Arg | Asn | Asp | Cys | Gln | Glu | Gly | His | Ile
  | Leu | Lys | Met | Phe | Pro | Ser | Thr | Trp | Tyr | Val
  deriving DecidableEq, Repr, Inhabited

namespace AminoAcid

/-- Standard single-letter amino-acid symbols. -/
def toChar : AminoAcid → Char
  | .Ala => 'A'
  | .Arg => 'R'
  | .Asn => 'N'
  | .Asp => 'D'
  | .Cys => 'C'
  | .Gln => 'Q'
  | .Glu => 'E'
  | .Gly => 'G'
  | .His => 'H'
  | .Ile => 'I'
  | .Leu => 'L'
  | .Lys => 'K'
  | .Met => 'M'
  | .Phe => 'F'
  | .Pro => 'P'
  | .Ser => 'S'
  | .Thr => 'T'
  | .Trp => 'W'
  | .Tyr => 'Y'
  | .Val => 'V'

end AminoAcid

/-- A total codon lookup: `some aa` encodes an amino acid; `none` encodes a stop codon.
There is no unknown-codon case because the input alphabet is unambiguous DNA. -/
abbrev GeneticCode := Codon → Option AminoAcid

namespace GeneticCode

/-- Standard nuclear code, NCBI translation table 1, using DNA T in place of RNA U.
Source: https://www.ncbi.nlm.nih.gov/Taxonomy/Utils/wprintgc.cgi?chapter=tgencodes#SG1
(table last updated 2024-09-23, checked 2026-09-16).
This is the ordinary internal-codon assignment; alternative initiation is not modeled. -/
def standardBases : Base → Base → Base → Option AminoAcid
  | .T, .T, .T => some .Phe
  | .T, .T, .C => some .Phe
  | .T, .T, .A => some .Leu
  | .T, .T, .G => some .Leu
  | .T, .C, _ => some .Ser
  | .T, .A, .T => some .Tyr
  | .T, .A, .C => some .Tyr
  | .T, .A, .A => none
  | .T, .A, .G => none
  | .T, .G, .T => some .Cys
  | .T, .G, .C => some .Cys
  | .T, .G, .A => none
  | .T, .G, .G => some .Trp
  | .C, .T, _ => some .Leu
  | .C, .C, _ => some .Pro
  | .C, .A, .T => some .His
  | .C, .A, .C => some .His
  | .C, .A, .A => some .Gln
  | .C, .A, .G => some .Gln
  | .C, .G, _ => some .Arg
  | .A, .T, .T => some .Ile
  | .A, .T, .C => some .Ile
  | .A, .T, .A => some .Ile
  | .A, .T, .G => some .Met
  | .A, .C, _ => some .Thr
  | .A, .A, .T => some .Asn
  | .A, .A, .C => some .Asn
  | .A, .A, .A => some .Lys
  | .A, .A, .G => some .Lys
  | .A, .G, .T => some .Ser
  | .A, .G, .C => some .Ser
  | .A, .G, .A => some .Arg
  | .A, .G, .G => some .Arg
  | .G, .T, _ => some .Val
  | .G, .C, _ => some .Ala
  | .G, .A, .T => some .Asp
  | .G, .A, .C => some .Asp
  | .G, .A, .A => some .Glu
  | .G, .A, .G => some .Glu
  | .G, .G, _ => some .Gly

def standard : GeneticCode := fun codon =>
  standardBases codon.bases[0] codon.bases[1] codon.bases[2]

@[simp] theorem standard_ofBases (a b c : Base) :
    standard (Codon.ofBases a b c) = standardBases a b c := rfl

/-- The three and only three termination triplets in the standard code. -/
theorem standard_stop_iff (a b c : Base) :
    standard (Codon.ofBases a b c) = none ↔
      (a = .T ∧ b = .A ∧ c = .A) ∨
      (a = .T ∧ b = .A ∧ c = .G) ∨
      (a = .T ∧ b = .G ∧ c = .A) := by
  cases a <;> cases b <;> cases c <;> decide

theorem standard_start : standard (Codon.ofBases .A .T .G) = some .Met := rfl

/-- GCT and GCC give a convenient synonymous third-position substitution. -/
theorem alanine_third_position :
    standard (Codon.ofBases .G .C .T) = standard (Codon.ofBases .G .C .C) := rfl

/-- NCBI's table order is T, C, A, G at each position, with position three varying fastest. -/
def standardTableCodons : List Codon :=
  let order : List Base := [.T, .C, .A, .G]
  order.flatMap fun a => order.flatMap fun b => order.map fun c => Codon.ofBases a b c

/-- The independent published amino-acid row of NCBI translation table 1.
The `*` symbol denotes termination, as in the cited NCBI source. -/
def standardReference : String :=
  "FFLLSSSSYY**CC*WLLLLPPPPHHQQRRRRIIIMTTTTNNKKSSRRVVVVAAAADDEEGGGG"

theorem standardTableCodons_length : standardTableCodons.length = 64 := by decide

theorem standardTableCodons_nodup : standardTableCodons.Nodup := by decide

/-- Check every codon assignment against the independent published table row. -/
theorem standard_matches_ncbi_table :
    (standardTableCodons.map fun c => (standard c).elim '*' AminoAcid.toChar) =
      standardReference.toList := by decide

end GeneticCode
end Genome
