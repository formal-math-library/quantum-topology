/-
Path independence of sutured Floer groups.
-/
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.CappedWeights
import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.DataPartners

/-!
# Sutured Floer groups do not depend on the generic path

The weights of tamed families give chain maps between generic paths with the same data.

## Main results

* `FarFloer.Sutured.hasPathIndependence_balanced`: the group of a system for generic paths.
-/

open scoped Manifold ContDiff
open Set Sutured

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The group of a coherent system does not depend on the generic path. -/
theorem hasPathIndependence_balanced (γ : SuturedManifold o) : HasPathIndependence γ :=
  Signs.hasPathIndependence_of_tamedWeights (Based.hasTamedWeights γ)

end FarFloer.Sutured

end
