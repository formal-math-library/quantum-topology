/-
Crossings of the graphic of a map of a 3-manifold to the plane.
-/
import Canon.Published3.Manifold3.PlaneMap

/-!
# Crossings of the graphic

The graphic of a map of a 3-manifold to the plane is the set of the values at its singular points.
Near the value of a fold point it contains an arc, the image of a line of fold points.  For a
generic map two such arcs meet only in crossings.

## Main definitions

* `Published3.PlaneMap.IsCrossing`: two arcs of the graphic cross each other at a point.
-/

open Set
open scoped Manifold ContDiff

namespace Published3.PlaneMap

/-- The point `p` of the plane is a **crossing of the graphic** of the smooth map `F` to the plane,
defined on the open subset `U` of a 3-manifold.  Exactly two singular points have the value `p`.
Both are fold points, and the images of the two lines of fold points through them cross at `p`
transversally.  The tangent of such an image is the image of the differential at the fold point.

See more: standard textbooks
Convention: a map defined on `U` is a map of the whole manifold of which only the values on `U` matter. -/
structure IsCrossing {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (F : M → ℝ × ℝ) (U : Set M) (p : ℝ × ℝ) : Prop where
  /-- The set `U` is open. -/
  isOpen : IsOpen U
  /-- The map is smooth on `U`. -/
  contMDiffOn : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ F U
  /-- The singular points with the value `p` are two fold points with different tangents. -/
  exists_folds : ∃ x y, singularPoints F U ∩ F ⁻¹' {p} = {x, y} ∧
    (IsDefiniteFold F x ∨ IsIndefiniteFold F x) ∧ (IsDefiniteFold F y ∨ IsIndefiniteFold F y) ∧
    range (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) F x) ≠ range (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) F y)

end Published3.PlaneMap
