/-
The unit square, cut into two triangles, as a cycle of the torus of dimension two.
-/
import Canon.AlgebraicTopology.SingularChain
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.SingularCohomology.Simplex

/-!
# The square as a cycle of the torus

Gluing opposite sides of the unit square gives the torus `ℝ² / ℤ²`.  The diagonal from `(0, 0)` to
`(1, 1)` cuts the square into two triangles, and the torus into a Δ-complex with one vertex, three
edges and two triangles.  Each edge is a side of both triangles, and the difference of the
triangles is a cycle, which represents the fundamental class of the torus.

## Main definition

* `Published2.FlatTorus.squareCycle`: the difference of the two triangles.
-/

noncomputable section

namespace Published2.FlatTorus

open AlgebraicTopology

/-- The **square cycle** of the torus `ℝ² / ℤ²`: the singular `2`-chain *lower triangle minus upper
triangle*.  The diagonal from `(0, 0)` to `(1, 1)` cuts the unit square into the lower triangle with
the vertices `(0, 0)`, `(1, 0)`, `(1, 1)` and the upper triangle with the vertices `(0, 0)`,
`(0, 1)`, `(1, 1)`; the singular simplices of the chain are these two straight triangles, with the
vertices in this order, followed by the projection of the plane onto the torus.

See more: standard textbooks
Convention: the lower triangle, whose vertices run counterclockwise, has the coefficient `1`, so that the chain is a fundamental cycle for the standard orientation of the torus. -/
def squareCycle : singularChain (Manifold.FlatTorus 2) 2 :=
  let π : C(EuclideanSpace ℝ (Fin 2), Manifold.FlatTorus 2) :=
    ⟨Manifold.FlatTorus.proj, Manifold.FlatTorus.continuous_proj⟩
  Finsupp.single (SingularSimplex.tri π !₂[0, 0] !₂[1, 0] !₂[1, 1]) 1 -
    Finsupp.single (SingularSimplex.tri π !₂[0, 0] !₂[0, 1] !₂[1, 1]) 1

end Published2.FlatTorus
