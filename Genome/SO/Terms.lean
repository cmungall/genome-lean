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
  deriving DecidableEq, Repr

end Genome
