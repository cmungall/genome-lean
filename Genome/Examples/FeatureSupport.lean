import Genome.Examples.ToyTranscript

/-!
# Feature support keeps its coordinate space

Genomic extents and variants retain genomic coordinates, whereas a coding
feature occupies transcript coordinates. Insertion support is an empty span.
-/

namespace Genome.Examples.FeatureSupport

open ToyTranscript

theorem genomic_feature_support :
    (FeatureModel.genomic transcript geneExtent).support =
      ⟨⟨"toy-chromosome", 12⟩, ⟨0, 10, by decide, by decide⟩⟩ := rfl

theorem coding_feature_support :
    (FeatureModel.coding coding).support =
      ⟨⟨"toy-transcript", 6⟩, ⟨0, 6, by decide, by decide⟩⟩ := rfl

theorem substitution_feature_support :
    (FeatureModel.variant transcript coding reference synonymousSNV).support =
      ⟨⟨"toy-chromosome", 12⟩, ⟨9, 10, by decide, by decide⟩⟩ := rfl

theorem insertion_feature_support_is_empty_genomic_span :
    (FeatureModel.variant transcript coding reference insertion).support =
      ⟨⟨"toy-chromosome", 12⟩, ⟨8, 8, by decide, by decide⟩⟩ := rfl

end Genome.Examples.FeatureSupport
