import Genome
import GenomeLean
import Genome.Coord.Space
import Genome.Coord.Span
import Genome.Coord.Allen
import Genome.Coord.GIA
import Genome.Strand
import Genome.Seq.Base
import Genome.Seq.ReverseComplement
import Genome.Seq.Codon
import Genome.Seq.GeneticCode
import Genome.Transcript.Splice
import Genome.Transcript.CDS
import Genome.Variant.Edit
import Genome.Variant.Effect
import Genome.Assembly.Block
import Genome.Assembly.Chain
import Genome.Feature.Basic
import Genome.SO.Terms
import Genome.SO.Realizes
import Genome.Examples.AllenRelations
import Genome.Examples.Boundaries
import Genome.Examples.ToyTranscript
import Genome.Examples.MinusTranscript
import Biochemistry
import Biochemistry.Composition
import Biochemistry.Reaction.Basic
import Biochemistry.Reaction.Balance
import Biochemistry.Examples.Reactions
import Biochemistry.Examples.ATPHydrolysis
import Kinship
import Kinship.Pedigree
import Kinship.Ancestry
import Kinship.Relations
import Kinship.MultipleBirth
import Kinship.KIN.Terms
import Kinship.KIN.Realizes
import Kinship.Examples.ThreeGenerations
import Kinship.Examples.HalfSiblings
import Kinship.Examples.Selfing
import Kinship.Examples.Triplets

/-!
Exhaustive first-party imports for CI, including examples alongside their domains.
The validation script requires every source module to appear explicitly here.
-/
