/-
The space of an ordered triangulation.
-/
import Canon.QuantumTeichmuller.OrderedTriangulation
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The space of a triangulation

The space of an oriented triangulated pseudo 3-manifold is the quotient of the disjoint union of
its tetrahedra by the gluings of their sides.

## Main definitions

* `StatementNotions.TriangulatedSpace X`: the space of the triangulation `X`.
* `StatementNotions.TriangulatedSpace.vertices X`: its vertices.
-/

open QuantumTeichmuller

namespace StatementNotions

variable (X : OrderedTriangulation)

/-- One gluing step on the points of the tetrahedra: a point of the side opposite to the vertex `i`
goes to the point of the partner of this side with the same barycentric coordinates at the vertices
of the side, taken in their order. -/
def GluesPoints (p q : Σ _ : X.Tet, stdSimplex ℝ (Fin 4)) : Prop :=
  ∃ i : Fin 4, q.1 = (X.partner (p.1, i)).1 ∧ p.2 i = 0 ∧ q.2 (X.partner (p.1, i)).2 = 0 ∧
    ∀ k : Fin 3, q.2 ((X.partner (p.1, i)).2.succAbove k) = p.2 (i.succAbove k)

/-- The **space of an oriented triangulated pseudo 3-manifold**: the quotient of the disjoint union
of its tetrahedra by the affine maps that glue their sides in pairs and preserve the order of the
vertices, with the quotient topology.

See more: andersen-kashaev-tqft-quantum-teichmuller p.4 -/
def TriangulatedSpace : TopCat :=
  .of (Quot (GluesPoints X))

/-- The **vertices** of the space of a triangulation: the images of the vertices of the tetrahedra.

See more: andersen-kashaev-tqft-quantum-teichmuller p.4 -/
def TriangulatedSpace.vertices : Set (TriangulatedSpace X) :=
  {v | ∃ (t : X.Tet) (a : Fin 4), v = Quot.mk _ ⟨t, stdSimplex.vertex a⟩}

end StatementNotions
