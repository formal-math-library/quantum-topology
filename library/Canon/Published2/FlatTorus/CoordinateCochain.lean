/-
Winding cochains of the coordinates of a torus and their cup products.
-/
import Canon.AlgebraicTopology.CochainCup
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Lemmas.Links2.FlatTorus.CoordinateLift
import Canon.Lemmas.SingularCohomology.Simplex

/-!
# The cochains `dxᵢ` and `dxᵢ ∧ dxⱼ` of a torus

The cohomology ring of the torus `ℝᵈ / ℤᵈ` is the exterior algebra on the classes of its `d`
coordinates.  Here the classes are given by singular cochains.

## Main definitions

* `Published2.FlatTorus.windingCochain i`: the `1`-cochain that measures by how much the `i`-th
  coordinate increases along a singular simplex.
* `Published2.FlatTorus.windingPairCochain i j`: the cup product of two of these cochains.
-/

noncomputable section

namespace Published2.FlatTorus

open AlgebraicTopology

variable {d : ℕ}

/-- The **winding cochain** of the `i`-th coordinate of the torus `ℝᵈ / ℤᵈ`: the real singular
`1`-cochain whose value on a singular `1`-simplex `σ` is `x (v₁) - x (v₀)`, where `v₀` and `v₁`
are the end points of the standard simplex and `x` is a continuous real function on it whose class
modulo one is the `i`-th coordinate of `σ`.  All such functions differ by integer constants, so
the value does not depend on `x`.  On a smooth simplex it is the integral of the form `dxᵢ`, and
on a loop it is the number of times that the loop winds around the `i`-th circle.

See more: standard textbooks -/
def windingCochain (i : Fin d) : singularCochain (Manifold.FlatTorus d) ℝ 1 := fun σ =>
  let x := Classical.choose (exists_coordinate_lift i (SingularSimplex.toMap σ))
  x (stdSimplex.vertex 1) - x (stdSimplex.vertex 0)

/-- The real singular `2`-cochain of the torus `ℝᵈ / ℤᵈ` that represents the class of the form
`dxᵢ ∧ dxⱼ`: the cup product of the winding cochains of the coordinates `i` and `j`.

See more: standard textbooks
Convention: the cup product is the one of Alexander and Whitney without a sign, the value of the first cochain on the front edge of a simplex times the value of the second on its back edge. -/
def windingPairCochain (i j : Fin d) : singularCochain (Manifold.FlatTorus d) ℝ 2 :=
  cochainCup (LinearMap.mul ℝ ℝ) 1 1 (windingCochain i) (windingCochain j)

end Published2.FlatTorus
