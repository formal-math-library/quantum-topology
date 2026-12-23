import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic
import Canon.SimplicialComplex.SingularManifold

/-!
# Singular 3-manifolds among geometric simplicial complexes

A singular 3-manifold is a finite simplicial complex of dimension at most three whose edges
have circles as their links and whose triangles have pairs of points as their links. It is a
closed 3-manifold with singularities at its vertices: a vertex has a closed surface as its link,
not necessarily a sphere.

`Geometry.SimplicialComplex.IsSingularThreeManifold K` states this for a geometric complex `K`,
Mathlib's `Geometry.SimplicialComplex ℝ E`, with the links of
`Geometry.SimplicialComplex.link`. The same condition on an abstract complex is
`PreAbstractSimplicialComplex.IsSingularManifold`; a geometric complex is a singular 3-manifold
exactly when the abstract complex of its faces is one.
-/

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- The complex `K` is a singular 3-manifold: it has finitely many faces, every face has at most
four vertices (dimension at most three), each edge has a circle as its link, and each triangle
has a pair of points as its link. A circle is a closed polygon: `n ≥ 3` distinct vertices in
cyclic order, the `n` edges that join neighbours, and no other face. A pair of points is a
complex with two vertices and no other face.

Convention: a simplicial complex homeomorphic to the circle is a closed polygon with at least three vertices, and the links of edges are asked to be such polygons; nothing is asked of the links of vertices, so that a finite set of points, which has no edges, is a singular 3-manifold.

See more: barrett-westbury-pl-invariants p.19
See more: douglas-reutter-fusion-2-categories-4-manifolds p.59
See more: barrett-westbury-pl-invariants p.19 -/
def IsSingularThreeManifold (K : SimplicialComplex ℝ E) : Prop :=
  K.faces.Finite ∧ (∀ s ∈ K.faces, s.card ≤ 4) ∧
    (∀ e ∈ K.faces, e.card = 2 → (K.link e).toPreAbstractSimplicialComplex.IsCircle) ∧
    (∀ f ∈ K.faces, f.card = 3 → (K.link f).toPreAbstractSimplicialComplex.IsTwoPoints)

end Geometry.SimplicialComplex
