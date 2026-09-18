import Genome
import GenomeLean
import Genome.Coord.Space
import Genome.Coord.Span
import Genome.Coord.Allen
import Genome.Coord.GIA
import Genome.Coord.Stranded
import Genome.Strand
import Genome.Seq.Base
import Genome.Seq.ReverseComplement
import Genome.Seq.Codon
import Genome.Seq.GeneticCode
import Genome.Transcript.Splice
import Genome.Transcript.CDS
import Genome.Variant.Edit
import Genome.Variant.Projection
import Genome.Variant.Inversion
import Genome.Variant.Effect
import Genome.Variant.FineEffect
import Genome.Assembly.Block
import Genome.Assembly.Chain
import Genome.Feature.Basic
import Genome.SO.Terms
import Genome.SO.Realizes
import Genome.Examples.AllenRelations
import Genome.Examples.Boundaries
import Genome.Examples.ToyTranscript
import Genome.Examples.MinusTranscript
import Genome.Examples.TranscriptInvariants
import Genome.Examples.StrandedRelations
import Genome.Examples.CoordinateContracts
import Genome.Examples.CodonCoordinates
import Genome.Examples.SequenceTables
import Genome.Examples.MinusAssembly
import Genome.Examples.FeatureSupport
import Genome.Examples.ProjectionPrimitives
import Genome.Examples.VariantFixtures
import Genome.Examples.Inversions
import Genome.Examples.Substitutions
import Genome.Examples.StopEffects
import Biochemistry
import Biochemistry.Composition
import Biochemistry.Reaction.Basic
import Biochemistry.Reaction.Balance
import Biochemistry.Reaction.Partial
import Biochemistry.Examples.Reactions
import Biochemistry.Examples.ATPHydrolysis
import Biochemistry.Examples.Combination

/-!
Exhaustive first-party imports for CI, including examples alongside their domains.
The validation script requires every source module to appear explicitly here.
-/
