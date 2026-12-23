/-
Normal framings of immersed manifolds, given as immersions of the product with the fibre.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Normal framings of immersions

A framing of the normal bundle of an immersion `f : A → M` of codimension `q` thickens `f` to
an immersion of `A × ℝ^q`.  For compact `A` the thickened immersion and the trivialisation of
the normal bundle determine one another up to homotopy, so the thickened immersion is taken as
the framing.

## Main definition

* `TopologicalFour.IsNormalFraming IA I f F`: the map `F` is a normal framing of `f`.
-/

open scoped Manifold ContDiff

namespace TopologicalFour

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type*}
  [TopologicalSpace HA] (IA : ModelWithCorners ℝ EA HA) {A : Type*} [TopologicalSpace A]
  [ChartedSpace HA A] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {q : ℕ}

/-- The map `F : A × ℝ^q → M` is a *normal framing* of the map `f : A → M`: it is smooth, its
differential is bijective at every point, it restricts to `f` on `A × 0`, and it takes a point
to the boundary of `M` exactly when that point lies over the boundary of `A`.

The images under the differential of the coordinate vectors of `ℝ^q` are then a trivialisation
of the normal bundle of `f`, and `f` is a neat immersion of codimension `q`.

See more: standard textbooks
Convention: a framing of the normal bundle is given by the immersion of `A × ℝ^q` that it exponentiates to, the same up to homotopy for compact `A`; immersions are neat, boundary to boundary and interior to interior; meant for smooth manifolds `A`, `M`, read in preferred charts otherwise. -/
def IsNormalFraming (f : A → M) (F : A × EuclideanSpace ℝ (Fin q) → M) : Prop :=
  ContMDiff (IA.prod (𝓡 q)) I ∞ F ∧
    (∀ p, Function.Bijective (mfderiv (IA.prod (𝓡 q)) I F p)) ∧
    (∀ x, F (x, 0) = f x) ∧
    ∀ p, I.IsBoundaryPoint (F p) ↔ IA.IsBoundaryPoint p.1

end TopologicalFour
