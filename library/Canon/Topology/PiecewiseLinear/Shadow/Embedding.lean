/-
Simple polyhedra embedded in PL 4-manifolds as shadows are.
-/
import Canon.Topology.PiecewiseLinear.SimplePolyhedron

/-!
# Flat embeddings of simple polyhedra, and regions

A closed simple polyhedron sits flatly in a 4-manifold when each of its points has a chart in
which the polyhedron is one of the three models in a hyperplane.

## Main definitions

* `Geometry.SimplicialComplex.IsFlatSimpleSubpolyhedron`: such polyhedra.
* `Geometry.SimplicialComplex.discPoints`, `Geometry.SimplicialComplex.regionAt`: the complement of
  the singular set and its components, the regions.
-/

noncomputable section

namespace Geometry.SimplicialComplex

open Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `X` is a simple polyhedron without boundary, locally flat in `W`: each point `x` of `X` has a
PL chart of `W`, a PL embedding `g` of the cube `[-1, 1]⁴` onto a neighbourhood of `x` with
`g 0 = x`, in which `X` is the product of `{0}` with one of the three models `P`, a flat disc,
three half discs along a diameter or the cone on the edges of a tetrahedron.

Convention: the pair (B³ × (-1,1), P × {0}) is taken on closed cubes; the chart gives in particular that X avoids the boundary of a manifold W.

See more: standard textbooks -/
def IsFlatSimpleSubpolyhedron (X W : Set E) : Prop :=
  IsClosedPLSimplePolyhedron X ∧ ∀ x ∈ X, ∃ (g : (Fin 4 → ℝ) → E) (m : Set (Fin 3 → ℝ)),
    m ∈ ({SpineModel.disc, SpineModel.tripleLine, SpineModel.vertexCone} : Set _) ∧
      IsPLEmbeddingOn (Icc (-1) 1) g ∧ g 0 = x ∧ g '' Icc (-1) 1 ⊆ W ∧
        g '' Icc (-1) 1 ∈ 𝓝[W] x ∧
          ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, g p ∈ X ↔ ![p 0, p 1, p 2] ∈ m ∧ p 3 = 0

/-- The points of `X` with a disc neighbourhood; the other points form the singular set of a simple
polyhedron.

See more: standard textbooks -/
def discPoints (X : Set E) : Set E :=
  {x ∈ X | IsPLPointOfKind X SpineModel.disc x}

/-- The region of the simple polyhedron `X` at the point `x`: its connected component in the set
of points with disc neighbourhoods, empty when `x` has none.

Convention: regions are named by their points; the source's regions are the nonempty values.

See more: standard textbooks -/
def regionAt (X : Set E) (x : E) : Set E :=
  connectedComponentIn (discPoints X) x

end Geometry.SimplicialComplex
