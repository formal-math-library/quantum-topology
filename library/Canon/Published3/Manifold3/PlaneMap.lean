/-
Maps of 3-manifolds to the plane: folds and cusps.
-/
import Canon.Published3.Manifold3.PlaneMapForm

/-!
# Maps of 3-manifolds to the plane

Two real functions `f` and `g` on a 3-manifold form a map `F = (f, g)` to the plane.  Its singular
points are the points at which a level surface of `f` is tangent to one of `g`, and its graphic is
the set of the values of `F` at these points.  For a generic pair of functions every tangency is a
fold or, at isolated points, a cusp.

## Main definitions

* `Published3.PlaneMap.IsDefiniteFold`, `Published3.PlaneMap.IsIndefiniteFold`,
  `Published3.PlaneMap.IsCusp`: the three kinds of singular points of a generic map.
* `Published3.PlaneMap.HasFoldsAndCusps`: over a part of the plane the map has only folds and cusps.
-/

open scoped Manifold ContDiff

namespace Published3.PlaneMap

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The point `x` of a 3-manifold is a **definite fold point** of the map `F` to the plane: in
suitable smooth local coordinates of the manifold, centred at `x`, and of the plane, centred at
`F x`, the map is `(u, v, w) ↦ (u, v² + w²)`.

See more: standard textbooks -/
def IsDefiniteFold (F : M → ℝ × ℝ) (x : M) : Prop :=
  HasForm F x fun p => (p.1, p.2.1 ^ 2 + p.2.2 ^ 2)

/-- The point `x` of a 3-manifold is an **indefinite fold point** of the map `F` to the plane: in
suitable smooth local coordinates of the manifold, centred at `x`, and of the plane, centred at
`F x`, the map is `(u, v, w) ↦ (u, v w)`.

See more: standard textbooks
Convention: the quadratic form is written as `v w`, which is `v² - w²` in other coordinates. -/
def IsIndefiniteFold (F : M → ℝ × ℝ) (x : M) : Prop :=
  HasForm F x fun p => (p.1, p.2.1 * p.2.2)

/-- The point `x` of a 3-manifold is a **cusp** of the map `F` to the plane: in suitable smooth
local coordinates of the manifold, centred at `x`, and of the plane, centred at `F x`, the map is
`(u, v, w) ↦ (u, v³ + u v + w²)`.

See more: standard textbooks -/
def IsCusp (F : M → ℝ × ℝ) (x : M) : Prop :=
  HasForm F x fun p => (p.1, p.2.1 ^ 3 + p.1 * p.2.1 + p.2.2 ^ 2)

/-- The map `F` to the plane, defined on the open subset `U` of a 3-manifold, **has only folds and
cusps over** the part `W` of the plane: it is smooth, and every singular point with value in `W` is
a fold point or a cusp.

See more: standard textbooks
Convention: a map defined on `U` is a map of the whole manifold of which only the values on `U` matter; nothing is asked about singular points with the same value, nor about the angle at which the images of two lines of folds meet. -/
structure HasFoldsAndCusps (F : M → ℝ × ℝ) (U : Set M) (W : Set (ℝ × ℝ)) : Prop where
  /-- The set `U` is open. -/
  isOpen : IsOpen U
  /-- The map is smooth on `U`. -/
  contMDiffOn : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ F U
  /-- Every singular point over `W` is a fold point or a cusp. -/
  fold_or_cusp : ∀ x ∈ singularPoints F U, F x ∈ W →
    IsDefiniteFold F x ∨ IsIndefiniteFold F x ∨ IsCusp F x

end Published3.PlaneMap
