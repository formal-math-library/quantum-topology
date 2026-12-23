/-
Locally flat subpolyhedra of PL 4-manifolds.
-/
import Canon.Topology.PiecewiseLinear.Spine

/-!
# Locally flat subpolyhedra

Turaev calls a subpolyhedron of a PL 4-manifold locally flat when each of its points has a PL
chart of the manifold that carries the polyhedron near the point into a hyperplane.  The image
need not fill the hyperplane: the polyhedra in view are 2-dimensional shadows, and the notion
differs from local flatness of a submanifold, where the pair is a standard pair of cubes.

## Main definitions

* `Geometry.SimplicialComplex.IsLocallyFlatInHyperplane`: this condition.
-/

noncomputable section

namespace Geometry.SimplicialComplex

open Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `X` is locally flat in `W` in Turaev's sense for subpolyhedra: every point `x` of `X` has a
PL chart of `W`, centred at `x`, that carries the points of `X` in its domain into the hyperplane
`ℝ³ × {0}`, possibly onto a proper part of it.  The chart is given by its inverse `g`, a PL
embedding of the cube `[-1, 1]⁴` in `W` onto a neighbourhood of `x` with `g 0 = x`, such that the
points of the cube that go to `X` have last coordinate `0`.

Convention: chart onto `ℝ⁴` given on a closed cube; its restriction to the open cube, PL ≅ `(ℝ⁴, ℝ³ × {0})`, is one, and a chart onto `ℝ⁴` restricts to a cube, so `X` avoids the boundary of `W`. Any subset `X`, meant a subpolyhedron (Turaev IX.1); inclusion in the hyperplane is asked, never equality.

See more: standard textbooks -/
def IsLocallyFlatInHyperplane (X W : Set E) : Prop :=
  ∀ x ∈ X, ∃ g : (Fin 4 → ℝ) → E, IsPLEmbeddingOn (Icc (-1) 1) g ∧ g 0 = x ∧
    g '' Icc (-1) 1 ⊆ W ∧ g '' Icc (-1) 1 ∈ 𝓝[W] x ∧
      ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, g p ∈ X → p 3 = 0

end Geometry.SimplicialComplex
