import Canon.TangleGeneral.Slices.Proofs.SlicedLabels
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The labels of slices are second countable

The labels of sliced tangles are a plane and a path of planes, so they form a second countable
space; in particular every open cover has a countable subcover.

## Main results

* `TangleGeneral.Slices.secondCountableTopology_slicedLabels`
-/

noncomputable section

namespace TangleGeneral.Slices

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {d : ℕ}

/-- The labels of sliced tangles have a countable basis. -/
instance secondCountableTopology_slicedLabels (ι : F →ₗᵢ[ℝ] E) (B : RealGrassmannian d E) :
    SecondCountableTopology (SlicedLabels ι B) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

end TangleGeneral.Slices
