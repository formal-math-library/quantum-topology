import Canon.QuantumTeichmuller.OrderedTriangulation
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The space of an ordered triangulation

An ordered triangulation gives a topological space, the quotient of its tetrahedra by the gluings of
their sides.

## Main definitions

* `OrderedTriangulation.space`: the space of a triangulation.
* `OrderedTriangulation.vertices`: the set of its vertices.
-/

namespace QuantumTeichmuller

namespace OrderedTriangulation

variable (X : OrderedTriangulation)

/-- One gluing step on the points of the tetrahedra, in barycentric coordinates: a point of the
side opposite to the vertex `i` goes to the point of the partner of that side whose coordinate at
its `k`-th vertex is that of the first point at the `k`-th vertex of the first side.  A point of a
side in the boundary goes to itself. -/
def PointStep (p q : Σ _ : X.Tet, stdSimplex ℝ (Fin 4)) : Prop :=
  ∃ i : Fin 4, (p.2 : Fin 4 → ℝ) i = 0 ∧ q.1 = (X.partner (p.1, i)).1 ∧
    (q.2 : Fin 4 → ℝ) (X.partner (p.1, i)).2 = 0 ∧
    ∀ k : Fin 3, (q.2 : Fin 4 → ℝ) ((X.partner (p.1, i)).2.succAbove k) =
      (p.2 : Fin 4 → ℝ) (i.succAbove k)

/-- The **space** of the triangulation: the quotient of the disjoint union of the tetrahedra by
the affine gluings of their sides.

See more: andersen-kashaev-tqft-quantum-teichmuller p.4 -/
def space : TopCat.{0} :=
  TopCat.of (Quot X.PointStep)

/-- The set `Δ₀(X)` of the **vertices** of the triangulation, as points of its space.

See more: andersen-kashaev-tqft-quantum-teichmuller p.4 -/
def vertices : Set X.space :=
  {z | ∃ (t : X.Tet) (x : stdSimplex ℝ (Fin 4)) (i : Fin 4),
    (x : Fin 4 → ℝ) i = 1 ∧ Quot.mk _ ⟨t, x⟩ = z}

end OrderedTriangulation

end QuantumTeichmuller
