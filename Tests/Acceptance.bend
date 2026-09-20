# Independent concrete regression claims, checked by normalization.
import Base
import ../Genome/Coord.bend as C
import ../Genome/Seq.bend as S
import ../Genome/Assembly.bend as A
import ../Genome/Transcript.bend as T
import ../Genome/Variant.bend as V
import ../Genome/Feature.bend as F
import ../Biochemistry.bend as B
import ../Genome/Examples/ToyTranscript.bend as P
import ../Genome/Examples/MinusTranscript.bend as M
import ../Biochemistry/Examples/Reactions.bend as R
import ../Biochemistry/Examples/ATPHydrolysis.bend as ATP

def doValue(x: Maybe<&2, B.Integer>, expected: B.Integer) -> Bool:
  match x:
    case None{}: False{}
    case Some{i}: B.integerEq(i, expected)

def sourceSpace() -> C.Space:
  C.Space{"source", 20n}

def targetSpace() -> C.Space:
  C.Space{"target", 30n}

def span(lo: Nat, hi: Nat) -> C.Span:
  C.Span{sourceSpace(), lo, hi}

def block(strand: C.Strand) -> A.Block:
  A.Block{span(2n, 8n), C.Span{targetSpace(), 10n, 16n}, strand}

def later() -> A.Block:
  A.Block{span(10n, 13n), C.Span{targetSpace(), 20n, 23n}, C.Plus{}}

def adjacent() -> A.Block:
  A.Block{span(8n, 10n), C.Span{targetSpace(), 16n, 18n}, C.Plus{}}

def interiorDuplicate() -> A.Block:
  A.Block{span(4n, 6n), C.Span{targetSpace(), 24n, 26n}, C.Plus{}}

def chain(blocks: List<&2, A.Block>) -> A.Chain:
  A.Chain{sourceSpace(), targetSpace(), blocks}

def empty_disjoint() -> {C.disjoint(span(5n, 5n), span(2n, 8n)) == True{} : Bool}:
  {==}

def empty_no_overlap() -> {C.overlaps(span(2n, 8n), span(5n, 5n)) == False{} : Bool}:
  {==}

def endpoint_containment() -> {C.contains(span(2n, 8n), span(8n, 8n)) == True{} : Bool}:
  {==}

def endpoint_not_base() -> {C.mem(span(2n, 8n), 8n) == False{} : Bool}:
  {==}

def reject_reversed() -> {C.valid(span(8n, 2n)) == False{} : Bool}:
  {==}

def reject_outside() -> {C.valid(span(0n, 21n)) == False{} : Bool}:
  {==}

def reject_space_mix() -> {C.contains(span(0n, 20n), C.Span{C.Space{"other", 20n}, 2n, 8n}) == False{} : Bool}:
  {==}

def empty_not_region() -> {C.region(span(5n, 5n)) == False{} : Bool}:
  {==}

def gia_inclusive_prefix() -> {C.gia(C.Prefix{}, span(2n, 8n), span(2n, 8n)) == True{} : Bool}:
  {==}

def gia_upstream_meets() -> {C.gia(C.Upstream{}, span(2n, 8n), span(8n, 10n)) == True{} : Bool}:
  {==}

def gia_adjacent_disjoint() -> {C.gia(C.Disjoint{}, span(2n, 8n), span(8n, 10n)) == True{} : Bool}:
  {==}

def reverse_start() -> {C.reverse(span(0n, 0n)) == Some{span(20n, 20n)} : Maybe<&2, C.Span>}:
  {==}

def reverse_end() -> {C.reverse(span(20n, 20n)) == Some{span(0n, 0n)} : Maybe<&2, C.Span>}:
  {==}

def reverse_prefix() -> {C.reverse(span(0n, 4n)) == Some{span(16n, 20n)} : Maybe<&2, C.Span>}:
  {==}

def append_abutting() -> {C.append(span(0n, 4n), span(4n, 8n)) == Some{span(0n, 8n)} : Maybe<&2, C.Span>}:
  {==}

def append_gap() -> {C.append(span(0n, 4n), span(5n, 8n)) == None{} : Maybe<&2, C.Span>}:
  {==}

def allen_before() -> {C.classifyAllen(span(1n, 3n), span(5n, 7n)) == Some{C.Before{}} : Maybe<&2, C.AllenRel>}:
  {==}

def allen_meets() -> {C.classifyAllen(span(1n, 3n), span(3n, 7n)) == Some{C.Meets{}} : Maybe<&2, C.AllenRel>}:
  {==}

def allen_overlaps() -> {C.classifyAllen(span(1n, 5n), span(3n, 7n)) == Some{C.Overlaps{}} : Maybe<&2, C.AllenRel>}:
  {==}

def allen_starts() -> {C.classifyAllen(span(1n, 3n), span(1n, 7n)) == Some{C.Starts{}} : Maybe<&2, C.AllenRel>}:
  {==}

def allen_during() -> {C.classifyAllen(span(3n, 5n), span(1n, 7n)) == Some{C.During{}} : Maybe<&2, C.AllenRel>}:
  {==}

def allen_finishes() -> {C.classifyAllen(span(3n, 7n), span(1n, 7n)) == Some{C.Finishes{}} : Maybe<&2, C.AllenRel>}:
  {==}

def allen_equal() -> {C.classifyAllen(span(1n, 7n), span(1n, 7n)) == Some{C.Equal{}} : Maybe<&2, C.AllenRel>}:
  {==}

def allen_finishedby() -> {C.classifyAllen(span(1n, 7n), span(3n, 7n)) == Some{C.FinishedBy{}} : Maybe<&2, C.AllenRel>}:
  {==}

def allen_contains() -> {C.classifyAllen(span(1n, 7n), span(3n, 5n)) == Some{C.Contains{}} : Maybe<&2, C.AllenRel>}:
  {==}

def allen_startedby() -> {C.classifyAllen(span(1n, 7n), span(1n, 3n)) == Some{C.StartedBy{}} : Maybe<&2, C.AllenRel>}:
  {==}

def allen_overlappedby() -> {C.classifyAllen(span(3n, 7n), span(1n, 5n)) == Some{C.OverlappedBy{}} : Maybe<&2, C.AllenRel>}:
  {==}

def allen_metby() -> {C.classifyAllen(span(3n, 7n), span(1n, 3n)) == Some{C.MetBy{}} : Maybe<&2, C.AllenRel>}:
  {==}

def allen_after() -> {C.classifyAllen(span(5n, 7n), span(1n, 3n)) == Some{C.After{}} : Maybe<&2, C.AllenRel>}:
  {==}

def allen_empty_rejected() -> {C.classifyAllen(span(3n, 3n), span(1n, 7n)) == None{} : Maybe<&2, C.AllenRel>}:
  {==}

def dna_reverse_complement() -> {S.revcomp([S.A{}, S.T{}, S.G{}, S.C{}]) == [S.G{}, S.C{}, S.A{}, S.T{}] : List<&2, S.Base>}:
  {==}

def dna_ambiguity_rejected() -> {S.parse("ACNT") == None{} : Maybe<&2, List<&2, S.Base>>}:
  {==}

def dna_rna_rejected() -> {S.parse("AUG") == None{} : Maybe<&2, List<&2, S.Base>>}:
  {==}

def sequence_length_rejected() -> {S.make(C.Space{"x", 4n}, [S.A{}, S.C{}, S.G{}]) == None{} : Maybe<&2, S.Sequence>}:
  {==}

def incomplete_codon_rejected() -> {S.partition([S.A{}, S.T{}, S.G{}, S.A{}]) == None{} : Maybe<&2, List<&2, S.Codon>>}:
  {==}

def empty_translation() -> {S.translateDNA(~S.standard, []) == Some{[]} : Maybe<&2, List<&2, Maybe<&2, S.AminoAcid>>>}:
  {==}

def stop_does_not_truncate() -> {S.translateDNA(~S.standard, [S.A{}, S.T{}, S.G{}, S.T{}, S.A{}, S.A{}, S.G{}, S.C{}, S.T{}]) == Some{[Some{S.Met{}}, None{}, Some{S.Ala{}}]} : Maybe<&2, List<&2, Maybe<&2, S.AminoAcid>>>}:
  {==}

def code_TTT() -> {S.residueChar(S.standard(S.Codon{S.T{}, S.T{}, S.T{}})) == 'F' : Char}:
  {==}

def code_TTC() -> {S.residueChar(S.standard(S.Codon{S.T{}, S.T{}, S.C{}})) == 'F' : Char}:
  {==}

def code_TTA() -> {S.residueChar(S.standard(S.Codon{S.T{}, S.T{}, S.A{}})) == 'L' : Char}:
  {==}

def code_TTG() -> {S.residueChar(S.standard(S.Codon{S.T{}, S.T{}, S.G{}})) == 'L' : Char}:
  {==}

def code_TCT() -> {S.residueChar(S.standard(S.Codon{S.T{}, S.C{}, S.T{}})) == 'S' : Char}:
  {==}

def code_TCC() -> {S.residueChar(S.standard(S.Codon{S.T{}, S.C{}, S.C{}})) == 'S' : Char}:
  {==}

def code_TCA() -> {S.residueChar(S.standard(S.Codon{S.T{}, S.C{}, S.A{}})) == 'S' : Char}:
  {==}

def code_TCG() -> {S.residueChar(S.standard(S.Codon{S.T{}, S.C{}, S.G{}})) == 'S' : Char}:
  {==}

def code_TAT() -> {S.residueChar(S.standard(S.Codon{S.T{}, S.A{}, S.T{}})) == 'Y' : Char}:
  {==}

def code_TAC() -> {S.residueChar(S.standard(S.Codon{S.T{}, S.A{}, S.C{}})) == 'Y' : Char}:
  {==}

def code_TAA() -> {S.residueChar(S.standard(S.Codon{S.T{}, S.A{}, S.A{}})) == '*' : Char}:
  {==}

def code_TAG() -> {S.residueChar(S.standard(S.Codon{S.T{}, S.A{}, S.G{}})) == '*' : Char}:
  {==}

def code_TGT() -> {S.residueChar(S.standard(S.Codon{S.T{}, S.G{}, S.T{}})) == 'C' : Char}:
  {==}

def code_TGC() -> {S.residueChar(S.standard(S.Codon{S.T{}, S.G{}, S.C{}})) == 'C' : Char}:
  {==}

def code_TGA() -> {S.residueChar(S.standard(S.Codon{S.T{}, S.G{}, S.A{}})) == '*' : Char}:
  {==}

def code_TGG() -> {S.residueChar(S.standard(S.Codon{S.T{}, S.G{}, S.G{}})) == 'W' : Char}:
  {==}

def code_CTT() -> {S.residueChar(S.standard(S.Codon{S.C{}, S.T{}, S.T{}})) == 'L' : Char}:
  {==}

def code_CTC() -> {S.residueChar(S.standard(S.Codon{S.C{}, S.T{}, S.C{}})) == 'L' : Char}:
  {==}

def code_CTA() -> {S.residueChar(S.standard(S.Codon{S.C{}, S.T{}, S.A{}})) == 'L' : Char}:
  {==}

def code_CTG() -> {S.residueChar(S.standard(S.Codon{S.C{}, S.T{}, S.G{}})) == 'L' : Char}:
  {==}

def code_CCT() -> {S.residueChar(S.standard(S.Codon{S.C{}, S.C{}, S.T{}})) == 'P' : Char}:
  {==}

def code_CCC() -> {S.residueChar(S.standard(S.Codon{S.C{}, S.C{}, S.C{}})) == 'P' : Char}:
  {==}

def code_CCA() -> {S.residueChar(S.standard(S.Codon{S.C{}, S.C{}, S.A{}})) == 'P' : Char}:
  {==}

def code_CCG() -> {S.residueChar(S.standard(S.Codon{S.C{}, S.C{}, S.G{}})) == 'P' : Char}:
  {==}

def code_CAT() -> {S.residueChar(S.standard(S.Codon{S.C{}, S.A{}, S.T{}})) == 'H' : Char}:
  {==}

def code_CAC() -> {S.residueChar(S.standard(S.Codon{S.C{}, S.A{}, S.C{}})) == 'H' : Char}:
  {==}

def code_CAA() -> {S.residueChar(S.standard(S.Codon{S.C{}, S.A{}, S.A{}})) == 'Q' : Char}:
  {==}

def code_CAG() -> {S.residueChar(S.standard(S.Codon{S.C{}, S.A{}, S.G{}})) == 'Q' : Char}:
  {==}

def code_CGT() -> {S.residueChar(S.standard(S.Codon{S.C{}, S.G{}, S.T{}})) == 'R' : Char}:
  {==}

def code_CGC() -> {S.residueChar(S.standard(S.Codon{S.C{}, S.G{}, S.C{}})) == 'R' : Char}:
  {==}

def code_CGA() -> {S.residueChar(S.standard(S.Codon{S.C{}, S.G{}, S.A{}})) == 'R' : Char}:
  {==}

def code_CGG() -> {S.residueChar(S.standard(S.Codon{S.C{}, S.G{}, S.G{}})) == 'R' : Char}:
  {==}

def code_ATT() -> {S.residueChar(S.standard(S.Codon{S.A{}, S.T{}, S.T{}})) == 'I' : Char}:
  {==}

def code_ATC() -> {S.residueChar(S.standard(S.Codon{S.A{}, S.T{}, S.C{}})) == 'I' : Char}:
  {==}

def code_ATA() -> {S.residueChar(S.standard(S.Codon{S.A{}, S.T{}, S.A{}})) == 'I' : Char}:
  {==}

def code_ATG() -> {S.residueChar(S.standard(S.Codon{S.A{}, S.T{}, S.G{}})) == 'M' : Char}:
  {==}

def code_ACT() -> {S.residueChar(S.standard(S.Codon{S.A{}, S.C{}, S.T{}})) == 'T' : Char}:
  {==}

def code_ACC() -> {S.residueChar(S.standard(S.Codon{S.A{}, S.C{}, S.C{}})) == 'T' : Char}:
  {==}

def code_ACA() -> {S.residueChar(S.standard(S.Codon{S.A{}, S.C{}, S.A{}})) == 'T' : Char}:
  {==}

def code_ACG() -> {S.residueChar(S.standard(S.Codon{S.A{}, S.C{}, S.G{}})) == 'T' : Char}:
  {==}

def code_AAT() -> {S.residueChar(S.standard(S.Codon{S.A{}, S.A{}, S.T{}})) == 'N' : Char}:
  {==}

def code_AAC() -> {S.residueChar(S.standard(S.Codon{S.A{}, S.A{}, S.C{}})) == 'N' : Char}:
  {==}

def code_AAA() -> {S.residueChar(S.standard(S.Codon{S.A{}, S.A{}, S.A{}})) == 'K' : Char}:
  {==}

def code_AAG() -> {S.residueChar(S.standard(S.Codon{S.A{}, S.A{}, S.G{}})) == 'K' : Char}:
  {==}

def code_AGT() -> {S.residueChar(S.standard(S.Codon{S.A{}, S.G{}, S.T{}})) == 'S' : Char}:
  {==}

def code_AGC() -> {S.residueChar(S.standard(S.Codon{S.A{}, S.G{}, S.C{}})) == 'S' : Char}:
  {==}

def code_AGA() -> {S.residueChar(S.standard(S.Codon{S.A{}, S.G{}, S.A{}})) == 'R' : Char}:
  {==}

def code_AGG() -> {S.residueChar(S.standard(S.Codon{S.A{}, S.G{}, S.G{}})) == 'R' : Char}:
  {==}

def code_GTT() -> {S.residueChar(S.standard(S.Codon{S.G{}, S.T{}, S.T{}})) == 'V' : Char}:
  {==}

def code_GTC() -> {S.residueChar(S.standard(S.Codon{S.G{}, S.T{}, S.C{}})) == 'V' : Char}:
  {==}

def code_GTA() -> {S.residueChar(S.standard(S.Codon{S.G{}, S.T{}, S.A{}})) == 'V' : Char}:
  {==}

def code_GTG() -> {S.residueChar(S.standard(S.Codon{S.G{}, S.T{}, S.G{}})) == 'V' : Char}:
  {==}

def code_GCT() -> {S.residueChar(S.standard(S.Codon{S.G{}, S.C{}, S.T{}})) == 'A' : Char}:
  {==}

def code_GCC() -> {S.residueChar(S.standard(S.Codon{S.G{}, S.C{}, S.C{}})) == 'A' : Char}:
  {==}

def code_GCA() -> {S.residueChar(S.standard(S.Codon{S.G{}, S.C{}, S.A{}})) == 'A' : Char}:
  {==}

def code_GCG() -> {S.residueChar(S.standard(S.Codon{S.G{}, S.C{}, S.G{}})) == 'A' : Char}:
  {==}

def code_GAT() -> {S.residueChar(S.standard(S.Codon{S.G{}, S.A{}, S.T{}})) == 'D' : Char}:
  {==}

def code_GAC() -> {S.residueChar(S.standard(S.Codon{S.G{}, S.A{}, S.C{}})) == 'D' : Char}:
  {==}

def code_GAA() -> {S.residueChar(S.standard(S.Codon{S.G{}, S.A{}, S.A{}})) == 'E' : Char}:
  {==}

def code_GAG() -> {S.residueChar(S.standard(S.Codon{S.G{}, S.A{}, S.G{}})) == 'E' : Char}:
  {==}

def code_GGT() -> {S.residueChar(S.standard(S.Codon{S.G{}, S.G{}, S.T{}})) == 'G' : Char}:
  {==}

def code_GGC() -> {S.residueChar(S.standard(S.Codon{S.G{}, S.G{}, S.C{}})) == 'G' : Char}:
  {==}

def code_GGA() -> {S.residueChar(S.standard(S.Codon{S.G{}, S.G{}, S.A{}})) == 'G' : Char}:
  {==}

def code_GGG() -> {S.residueChar(S.standard(S.Codon{S.G{}, S.G{}, S.G{}})) == 'G' : Char}:
  {==}

def plus_transcript_valid() -> {T.valid(P.transcript()) == True{} : Bool}:
  {==}

def plus_splicing() -> {P.mature() == Some{S.Sequence{P.cdna(), [S.A{}, S.T{}, S.G{}, S.G{}, S.C{}, S.T{}]}} : Maybe<&2, S.Sequence>}:
  {==}

def plus_projection() -> {T.toCDNA(P.transcript(), 9n) == Some{5n} : Maybe<&2, Nat>}:
  {==}

def plus_intron_rejected() -> {T.toCDNA(P.transcript(), 4n) == None{} : Maybe<&2, Nat>}:
  {==}

def plus_synonymous() -> {P.effect() == Some{V.Synonymous{}} : Maybe<&2, V.CodingEffect>}:
  {==}

def plus_apply() -> {V.apply(P.snv(), P.reference()) == Some{[S.A{}, S.T{}, S.G{}, S.A{}, S.A{}, S.A{}, S.A{}, S.G{}, S.C{}, S.C{}, S.T{}, S.T{}]} : Maybe<&2, List<&2, S.Base>>}:
  {==}

def plus_introns() -> {T.introns(P.transcript()) == Some{[C.Span{P.genome(), 3n, 7n}]} : Maybe<&2, List<&2, C.Span>>}:
  {==}

def minus_transcript_valid() -> {T.valid(M.transcript()) == True{} : Bool}:
  {==}

def minus_splicing() -> {T.splice(M.transcript(), M.reference()) == Some{S.Sequence{M.cdna(), [S.G{}, S.C{}, S.T{}, S.T{}, S.T{}, S.T{}]}} : Maybe<&2, S.Sequence>}:
  {==}

def high_projection() -> {T.toCDNA(M.transcript(), 8n) == Some{2n} : Maybe<&2, Nat>}:
  {==}

def low_projection() -> {T.toCDNA(M.transcript(), 1n) == Some{5n} : Maybe<&2, Nat>}:
  {==}

def reverse_projection() -> {T.toGenomic(M.transcript(), 0n) == Some{10n} : Maybe<&2, Nat>}:
  {==}

def minus_intron_rejected() -> {T.toCDNA(M.transcript(), 5n) == None{} : Maybe<&2, Nat>}:
  {==}

def cdna_end_rejected() -> {T.toGenomic(M.transcript(), 6n) == None{} : Maybe<&2, Nat>}:
  {==}

def minus_introns() -> {T.introns(M.transcript()) == Some{[C.Span{M.genome(), 4n, 8n}]} : Maybe<&2, List<&2, C.Span>>}:
  {==}

def minus_alleles() -> {V.projectTranscript(M.snv(), M.transcript()) == Some{V.Edit{C.Span{M.cdna(), 2n, 3n}, [S.T{}], [S.C{}]}} : Maybe<&2, V.Edit>}:
  {==}

def minus_synonymous() -> {M.classify(M.fullCDS(), M.snv()) == Some{V.Synonymous{}} : Maybe<&2, V.CodingEffect>}:
  {==}

def minus_offset_synonymous() -> {M.classify(M.secondCDS(), M.lowSNV()) == Some{V.Synonymous{}} : Maybe<&2, V.CodingEffect>}:
  {==}

def cds_offset_bases() -> {V.codingChange(M.transcript(), M.secondCDS(), M.reference(), M.lowSNV()) == Some{V.Change{[S.T{}, S.T{}, S.T{}], [S.T{}, S.T{}, S.C{}]}} : Maybe<&2, V.Change>}:
  {==}

def wrong_reference() -> {M.classify(M.fullCDS(), V.Edit{C.Span{M.genome(), 8n, 9n}, [S.C{}], [S.G{}]}) == None{} : Maybe<&2, V.CodingEffect>}:
  {==}

def intronic_edit() -> {M.classify(M.fullCDS(), V.Edit{C.Span{M.genome(), 5n, 6n}, [S.C{}], [S.A{}]}) == None{} : Maybe<&2, V.CodingEffect>}:
  {==}

def noncoding_edit() -> {M.classify(M.secondCDS(), M.snv()) == None{} : Maybe<&2, V.CodingEffect>}:
  {==}

def minus_frameshift() -> {M.classify(M.fullCDS(), M.insertion()) == Some{V.Frameshift{}} : Maybe<&2, V.CodingEffect>}:
  {==}

def minus_inframe() -> {M.classify(M.fullCDS(), M.inframeInsertion()) == Some{V.InframeIndel{}} : Maybe<&2, V.CodingEffect>}:
  {==}

def insertion_allele_reverse() -> {V.projectTranscript(M.inframeInsertion(), M.transcript()) == Some{V.Edit{C.Span{M.cdna(), 2n, 2n}, [], [S.C{}, S.G{}, S.T{}]}} : Maybe<&2, V.Edit>}:
  {==}

def boundary_insertion() -> {M.classify(M.fullCDS(), V.Edit{C.Span{M.genome(), 8n, 8n}, [], [S.A{}]}) == None{} : Maybe<&2, V.CodingEffect>}:
  {==}

def crossing_deletion() -> {M.classify(M.fullCDS(), V.Edit{C.Span{M.genome(), 3n, 9n}, [S.A{}, S.C{}, S.C{}, S.C{}, S.C{}, S.A{}], []}) == None{} : Maybe<&2, V.CodingEffect>}:
  {==}

def exon_deletion() -> {M.classify(M.fullCDS(), V.Edit{C.Span{M.genome(), 8n, 11n}, [S.A{}, S.G{}, S.C{}], []}) == Some{V.InframeIndel{}} : Maybe<&2, V.CodingEffect>}:
  {==}

def noop_rejected() -> {M.classify(M.fullCDS(), V.Edit{C.Span{M.genome(), 8n, 9n}, [S.A{}], [S.A{}]}) == None{} : Maybe<&2, V.CodingEffect>}:
  {==}

def complex_replacement() -> {M.classify(M.fullCDS(), V.Edit{C.Span{M.genome(), 8n, 10n}, [S.A{}, S.G{}], [S.C{}, S.C{}]}) == None{} : Maybe<&2, V.CodingEffect>}:
  {==}

def cds_invalid_phase() -> {T.validCDS(T.CDS{C.Span{M.cdna(), 0n, 5n}}) == False{} : Bool}:
  {==}

def cds_empty() -> {T.validCDS(T.CDS{C.Span{M.cdna(), 3n, 3n}}) == False{} : Bool}:
  {==}

def codon_index_offset() -> {T.codonIndex(M.fullCDS(), 5n) == Some{1n} : Maybe<&2, Nat>}:
  {==}

def codon_index_boundary() -> {T.codonIndex(M.fullCDS(), 6n) == None{} : Maybe<&2, Nat>}:
  {==}

def codon_region_offset() -> {T.codonRegion(M.secondCDS(), 0n) == Some{C.Span{M.cdna(), 3n, 6n}} : Maybe<&2, C.Span>}:
  {==}

def codon_region_boundary() -> {T.codonRegion(M.secondCDS(), 1n) == None{} : Maybe<&2, C.Span>}:
  {==}

def block_Plus_2_8() -> {A.mapSpan(block(C.Plus{}), span(2n, 8n)) == Some{C.Span{targetSpace(), 10n, 16n}} : Maybe<&2, C.Span>}:
  {==}

def block_Minus_2_8() -> {A.mapSpan(block(C.Minus{}), span(2n, 8n)) == Some{C.Span{targetSpace(), 10n, 16n}} : Maybe<&2, C.Span>}:
  {==}

def block_Plus_7_8() -> {A.mapSpan(block(C.Plus{}), span(7n, 8n)) == Some{C.Span{targetSpace(), 15n, 16n}} : Maybe<&2, C.Span>}:
  {==}

def block_Minus_7_8() -> {A.mapSpan(block(C.Minus{}), span(7n, 8n)) == Some{C.Span{targetSpace(), 10n, 11n}} : Maybe<&2, C.Span>}:
  {==}

def block_Plus_8_8() -> {A.mapSpan(block(C.Plus{}), span(8n, 8n)) == Some{C.Span{targetSpace(), 16n, 16n}} : Maybe<&2, C.Span>}:
  {==}

def block_Minus_8_8() -> {A.mapSpan(block(C.Minus{}), span(8n, 8n)) == Some{C.Span{targetSpace(), 10n, 10n}} : Maybe<&2, C.Span>}:
  {==}

def block_Plus_2_2() -> {A.mapSpan(block(C.Plus{}), span(2n, 2n)) == Some{C.Span{targetSpace(), 10n, 10n}} : Maybe<&2, C.Span>}:
  {==}

def block_Minus_2_2() -> {A.mapSpan(block(C.Minus{}), span(2n, 2n)) == Some{C.Span{targetSpace(), 16n, 16n}} : Maybe<&2, C.Span>}:
  {==}

def chain_crossing() -> {A.mapChain(chain([block(C.Plus{}), later()]), span(7n, 11n)) == None{} : Maybe<&2, C.Span>}:
  {==}

def chain_gap() -> {A.mapChain(chain([block(C.Plus{}), later()]), span(8n, 10n)) == None{} : Maybe<&2, C.Span>}:
  {==}

def chain_gap_point() -> {A.mapChain(chain([block(C.Plus{}), later()]), span(9n, 9n)) == None{} : Maybe<&2, C.Span>}:
  {==}

def chain_outside() -> {A.mapChain(chain([block(C.Plus{}), later()]), span(0n, 1n)) == None{} : Maybe<&2, C.Span>}:
  {==}

def chain_duplicate() -> {A.mapChain(chain([block(C.Plus{}), block(C.Plus{})]), span(2n, 8n)) == None{} : Maybe<&2, C.Span>}:
  {==}

def chain_duplicate_boundary() -> {A.mapChain(chain([block(C.Plus{}), block(C.Plus{})]), span(8n, 8n)) == None{} : Maybe<&2, C.Span>}:
  {==}

def chain_partial_duplicate() -> {A.mapChain(chain([block(C.Plus{}), interiorDuplicate()]), span(2n, 8n)) == None{} : Maybe<&2, C.Span>}:
  {==}

def chain_adjacent_boundary() -> {A.mapChain(chain([block(C.Plus{}), adjacent()]), span(8n, 8n)) == None{} : Maybe<&2, C.Span>}:
  {==}

def chain_adjacent_crossing() -> {A.mapChain(chain([block(C.Plus{}), adjacent()]), span(7n, 9n)) == None{} : Maybe<&2, C.Span>}:
  {==}

def chain_adjacent_valid() -> {A.mapChain(chain([block(C.Plus{}), adjacent()]), span(2n, 8n)) == Some{C.Span{targetSpace(), 10n, 16n}} : Maybe<&2, C.Span>}:
  {==}

def so_Gene_0_10() -> {F.realizes(F.Genomic{P.transcript(), C.Span{P.genome(), 0n, 10n}}, F.Gene{}) == True{} : Bool}:
  {==}

def so_Transcript_0_10() -> {F.realizes(F.Genomic{P.transcript(), C.Span{P.genome(), 0n, 10n}}, F.Transcript{}) == True{} : Bool}:
  {==}

def so_Gene_0_12() -> {F.realizes(F.Genomic{P.transcript(), C.Span{P.genome(), 0n, 12n}}, F.Gene{}) == False{} : Bool}:
  {==}

def so_Exon_0_3() -> {F.realizes(F.Genomic{P.transcript(), C.Span{P.genome(), 0n, 3n}}, F.Exon{}) == True{} : Bool}:
  {==}

def so_Intron_3_7() -> {F.realizes(F.Genomic{P.transcript(), C.Span{P.genome(), 3n, 7n}}, F.Intron{}) == True{} : Bool}:
  {==}

def so_Exon_3_7() -> {F.realizes(F.Genomic{P.transcript(), C.Span{P.genome(), 3n, 7n}}, F.Exon{}) == False{} : Bool}:
  {==}

def so_CDS_0_10() -> {F.realizes(F.Genomic{P.transcript(), C.Span{P.genome(), 0n, 10n}}, F.CDS{}) == False{} : Bool}:
  {==}

def so_snv_SequenceVariant() -> {F.realizes(F.Variant{P.transcript(), P.cds(), P.reference(), P.snv()}, F.SequenceVariant{}) == True{} : Bool}:
  {==}

def so_snv_SynonymousVariant() -> {F.realizes(F.Variant{P.transcript(), P.cds(), P.reference(), P.snv()}, F.SynonymousVariant{}) == True{} : Bool}:
  {==}

def so_snv_Region() -> {F.realizes(F.Variant{P.transcript(), P.cds(), P.reference(), P.snv()}, F.Region{}) == True{} : Bool}:
  {==}

def so_insertion_not_region() -> {F.realizes(F.Variant{M.transcript(), M.fullCDS(), M.reference(), M.insertion()}, F.Region{}) == False{} : Bool}:
  {==}

def reaction_water() -> {B.checkBalance(R.catalog(), R.water()) == True{} : Bool}:
  {==}

def reaction_water_coefficient() -> {B.checkBalance(R.catalog(), R.wrongCoefficient()) == False{} : Bool}:
  {==}

def reaction_charge_only() -> {B.checkBalance(R.catalog(), R.chargeOnlyFailure()) == False{} : Bool}:
  {==}

def reaction_atp() -> {B.checkBalance(ATP.catalog(), ATP.hydrolysis()) == True{} : Bool}:
  {==}

def reaction_missing_water() -> {B.checkBalance(ATP.catalog(), ATP.missingWater()) == False{} : Bool}:
  {==}

def reaction_missing_proton() -> {B.checkBalance(ATP.catalog(), ATP.missingProton()) == False{} : Bool}:
  {==}

def reaction_reverse() -> {B.checkBalance(ATP.catalog(), B.reverse(ATP.hydrolysis())) == True{} : Bool}:
  {==}

def reaction_scale() -> {B.checkBalance(ATP.catalog(), B.scale(ATP.hydrolysis(), 3n)) == True{} : Bool}:
  {==}

def reaction_zero_scale() -> {B.checkBalance(R.catalog(), B.scale(R.wrongCoefficient(), 0n)) == True{} : Bool}:
  {==}

def reaction_positive_scale_failure() -> {B.checkBalance(R.catalog(), B.scale(R.wrongCoefficient(), 3n)) == False{} : Bool}:
  {==}

def reaction_empty() -> {B.checkBalance([], B.Reaction{[], []}) == True{} : Bool}:
  {==}

def reaction_unknown() -> {B.checkBalance([], B.Reaction{[B.Term{"unknown", 1n}], [B.Term{"unknown", 1n}]}) == False{} : Bool}:
  {==}

def charge_only_atoms_conserved() -> {B.atomBalanced(R.catalog(), R.chargeOnlyFailure()) == True{} : Bool}:
  {==}

def missing_water_HValue() -> Bool:
  doValue(B.atomResidual(ATP.catalog(), ATP.missingWater(), "H"), B.Integer{2n, 0n})

def missing_water_H() -> {missing_water_HValue() == True{} : Bool}:
  {==}

def missing_water_OValue() -> Bool:
  doValue(B.atomResidual(ATP.catalog(), ATP.missingWater(), "O"), B.Integer{1n, 0n})

def missing_water_O() -> {missing_water_OValue() == True{} : Bool}:
  {==}

def missing_proton_HValue() -> Bool:
  doValue(B.atomResidual(ATP.catalog(), ATP.missingProton(), "H"), B.Integer{0n, 1n})

def missing_proton_H() -> {missing_proton_HValue() == True{} : Bool}:
  {==}


def missing_water_charge() -> {doValue(B.chargeResidual(ATP.catalog(), ATP.missingWater()), B.Integer{0n, 0n}) == True{} : Bool}:
  {==}

def missing_proton_charge() -> {doValue(B.chargeResidual(ATP.catalog(), ATP.missingProton()), B.Integer{0n, 1n}) == True{} : Bool}:
  {==}

def net_atp() -> {B.integerShow(B.net(ATP.hydrolysis(), "atp")) == "-1" : String}:
  {==}

def net_proton() -> {B.integerShow(B.net(ATP.hydrolysis(), "proton")) == "1" : String}:
  {==}

# A CDS boundary can lie inside an exon; it is still excluded for insertions.
def oneExon() -> T.Transcript:
  T.Transcript{C.Space{"one-exon", 6n}, C.Space{"one-cdna", 6n}, C.Plus{},
    [T.Exon{C.Span{C.Space{"one-exon", 6n}, 0n, 6n}, C.Span{C.Space{"one-cdna", 6n}, 0n, 6n}, C.Plus{}}]}

def innerCDS() -> T.CDS:
  T.CDS{C.Span{C.Space{"one-cdna", 6n}, 1n, 4n}}

def innerBoundaryEffect(+p: Nat) -> Maybe<&2, V.CodingEffect>:
  V.classifyCodingEffect(~S.standard, oneExon(), innerCDS(),
    S.Sequence{C.Space{"one-exon", 6n}, [S.A{}, S.A{}, S.A{}, S.A{}, S.A{}, S.A{}]},
    V.Edit{C.Span{C.Space{"one-exon", 6n}, p, p}, [], [S.G{}]})

def cds_start_insertion_rejected() -> {innerBoundaryEffect(1n) == None{} : Maybe<&2, V.CodingEffect>}:
  {==}

def cds_end_insertion_rejected() -> {innerBoundaryEffect(4n) == None{} : Maybe<&2, V.CodingEffect>}:
  {==}

def cds_interior_insertion_accepted() -> {innerBoundaryEffect(2n) == Some{V.Frameshift{}} : Maybe<&2, V.CodingEffect>}:
  {==}

def malformed_edit_length_rejected() -> {V.make(C.Span{P.genome(), 0n, 2n}, [S.A{}], []) == None{} : Maybe<&2, V.Edit>}:
  {==}

def stop_gain_amino_acid_change() -> {V.classifySequences(~S.standard, [S.T{}, S.G{}, S.G{}], [S.T{}, S.G{}, S.A{}]) == Some{V.AminoAcidChange{}} : Maybe<&2, V.CodingEffect>}:
  {==}

def stop_loss_amino_acid_change() -> {V.classifySequences(~S.standard, [S.T{}, S.G{}, S.A{}], [S.T{}, S.G{}, S.G{}]) == Some{V.AminoAcidChange{}} : Maybe<&2, V.CodingEffect>}:
  {==}
