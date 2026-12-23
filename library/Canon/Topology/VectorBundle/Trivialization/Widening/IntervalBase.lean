import Canon.Topology.VectorBundle.Trivialization
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Basic

open Bundle Set
open scoped ContDiff Manifold

namespace Bundle.SmoothBundleWidening

/-- The interval `[0, 1]` is nondegenerate, `0 < 1`: this is what gives it its charts.
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Definition 2.1.23; Bauer, Characteristic
classes in topology, geometry, and algebra; Michor, Topics in Differential Geometry.

Catalogue: ht-def-smooth-vector-bundle. -/
instance fact_zero_lt_one : Fact ((0 : ℝ) < 1) :=
  ⟨zero_lt_one⟩

/-- Outside the usual regime: the trivial line bundle `[0, 1] × ℝ` over the manifold with
boundary `[0, 1]` (model `𝓡∂ 1`, smooth of every order) is a smooth vector bundle.
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Definition 2.1.23; Bauer, Characteristic
classes in topology, geometry, and algebra; Michor, Topics in Differential Geometry.
Catalogue: ht-def-smooth-vector-bundle. -/
theorem contMDiffVectorBundle_interval :
    IsManifold (𝓡∂ 1) ∞ (Icc (0 : ℝ) 1) ∧
      ContMDiffVectorBundle ∞ ℝ (Trivial (Icc (0 : ℝ) 1) ℝ) (𝓡∂ 1) :=
  ⟨inferInstance, inferInstance⟩

/-- The usual standing assumption fails of the base `[0, 1]`: its boundary is the two end
points, so, with the model `𝓡∂ 1`, it is not a manifold without boundary.
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Definition 2.1.23; Bauer, Characteristic
classes in topology, geometry, and algebra; Michor, Topics in Differential Geometry.
Catalogue: ht-def-smooth-vector-bundle. -/
theorem interval_has_boundary :
    (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) = {⊥, ⊤} ∧
      ¬ BoundarylessManifold (𝓡∂ 1) (Icc (0 : ℝ) 1) := by
  refine ⟨boundary_Icc, fun h => ?_⟩
  have hb : (⊥ : Icc (0 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := Icc_isBoundaryPoint_bot
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
  exact hb

end Bundle.SmoothBundleWidening
