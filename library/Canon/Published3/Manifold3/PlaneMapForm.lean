/-
Maps of 3-manifolds to the plane in local coordinates, and their singular points.
-/
import Canon.Geometry.Manifold.GenericMap.Singularity
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Maps of 3-manifolds to the plane in local coordinates

## Main definitions

* `Published3.PlaneMap.HasForm F x G`: in suitable local coordinates the map `F` is `G` near `x`.
* `Published3.PlaneMap.singularPoints F U`: the singular points of `F` in `U`.
-/

open scoped Manifold ContDiff Topology

namespace Published3.PlaneMap

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The map `F` of a 3-manifold to the plane takes the form `G` near the point `x`, in suitable
smooth local coordinates.  The coordinates are given by parametrizations: `κ` maps a neighbourhood
of the origin of `ℝ³` onto a neighbourhood of `x`, and `η` maps one of the origin of the plane onto
one of `F x`, both diffeomorphically, and `F (κ p) = η (G p)` for `p` near the origin. -/
def HasForm (F : M → ℝ × ℝ) (x : M) (G : ℝ × ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∃ (κ : ℝ × ℝ × ℝ → M) (η : ℝ × ℝ → ℝ × ℝ),
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ κ 0 ∧ κ 0 = x ∧
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ η 0 ∧ η 0 = F x ∧
    ∀ᶠ p in 𝓝 0, F (κ p) = η (G p)

/-- The **singular points** of the map `F` in the subset `U` of the 3-manifold: the points of `U` at
which the differential of `F` is not onto. -/
def singularPoints (F : M → ℝ × ℝ) (U : Set M) : Set M :=
  U ∩ Manifold.criticalSet (𝓡 3) 𝓘(ℝ, ℝ × ℝ) F

end Published3.PlaneMap
