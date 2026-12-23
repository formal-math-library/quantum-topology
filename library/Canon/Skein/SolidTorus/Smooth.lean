import Canon.Geometry.Manifold.Instances.OpenInterval
import Canon.Geometry.Manifold.Instances.TorusAnnulus
import Mathlib.Geometry.Manifold.Instances.Sphere

open scoped Manifold ContDiff

namespace OpenAnnulus

/-- The model with corners of the open annulus `S¹ × (-1,1)` as a smooth surface without boundary:
the product of the model `𝓡 1` of the circle and the model of the open interval.
See more: gilmer-masbaum-skein-surface-times-circle, §5, unnumbered
Catalogue: infrastructure. -/
noncomputable abbrev model : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)
    (ModelProd (EuclideanSpace ℝ (Fin 1)) ℝ) :=
  (𝓡 1).prod 𝓘(ℝ, ℝ)

end OpenAnnulus

/-- The model vector space `ℝ¹ × ℝ` of the open annulus has dimension `2`.
See more: none (infrastructure, linear algebra).
Catalogue: infrastructure. -/
instance fact_finrank_openAnnulus :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) = 2) :=
  ⟨by simp only [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin,
    Module.finrank_self, Nat.reduceAdd]⟩

/-- The ambient space `E³` of the 2-sphere has dimension `2 + 1`: the hypothesis under which
Mathlib charts the unit sphere `S²` on `E²` and makes it a smooth manifold.
See more: none (infrastructure, linear algebra).
Catalogue: infrastructure. -/
instance fact_finrank_euclideanSpace_three_eq_two_add_one :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩

namespace CircleTimesSphere

/-- The model with corners of `S¹ × S²` as a smooth 3-manifold without boundary: the product of
the model `𝓡 1` of the circle and the model `𝓡 2` of the 2-sphere.
See more: frohman-gelca-lofaro-a-polynomial, §4, unnumbered
Catalogue: infrastructure. -/
noncomputable abbrev model :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))
      (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2))) :=
  (𝓡 1).prod (𝓡 2)

end CircleTimesSphere

/-- The model vector space `ℝ¹ × E²` of `S¹ × S²` has dimension `3`.
See more: none (infrastructure, linear algebra).
Catalogue: infrastructure. -/
instance fact_finrank_circleTimesSphere :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) = 3) :=
  ⟨by simp only [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin, Nat.reduceAdd]⟩
