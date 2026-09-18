/-! The coding-effect subset follows the identifiers and distinctions in the
Sequence Ontology source, checked 2026-09-17:
https://github.com/The-Sequence-Ontology/SO-Ontologies/blob/master/Ontology_Files/so.obo
Interpretations are restricted to this library's complete-codon, fixed-CDS model.
-/

namespace Genome

/-- A hand-curated vocabulary for the checked version 0.1 interpretations.
This is neither a complete SO import nor a claim of equivalence to all SO axioms. -/
inductive SOTerm where
  | region
  | gene
  | transcript
  | exon
  | intron
  | CDS
  | sequenceVariant
  | synonymousVariant
  /-- SO:0001580, interpreted through a successful coding classifier result. -/
  | codingSequenceVariant
  /-- SO:0001818, the broad parent used for all nonsynonymous coarse outcomes. -/
  | proteinAlteringVariant
  /-- SO:0001583; excludes stop gain/loss in the fine classifier. -/
  | missenseVariant
  /-- SO:0001589. -/
  | frameshiftVariant
  /-- SO:0001820. -/
  | inframeIndel
  /-- SO:0001587; includes mixed events that both gain and lose stop positions. -/
  | stopGained
  /-- SO:0001578; includes mixed events that both gain and lose stop positions. -/
  | stopLost
  /-- SO:0001567, a synonymous change that changes a retained stop codon's DNA. -/
  | stopRetainedVariant
  deriving DecidableEq, Repr

end Genome
