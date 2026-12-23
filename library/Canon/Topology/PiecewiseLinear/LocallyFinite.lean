import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic
import Canon.Topology.PiecewiseLinear.PiecewiseLinearMap
import Canon.Topology.PiecewiseLinear.Subdivision

/-!
# Polyhedra of simplicial complexes and triangulations

The piecewise linear vocabulary for complexes that may have infinitely many simplices.

* `Geometry.SimplicialComplex.Polyhedron K`: the underlying space of `K`, with the weak topology.
* `Geometry.SimplicialComplex.IsStarFinite K`: every vertex lies in finitely many simplices.
* `Geometry.SimplicialComplex.IsSubdivisionOf K' K`: `K'` is a subdivision of `K`, with the same
  underlying space.
* `Geometry.SimplicialComplex.IsPLHomeomorphism e`: a bijection of underlying spaces which is
  piecewise linear in both directions.
* `Geometry.SimplicialComplex.IsLocallyPLBall K n`: every point has a closed neighbourhood that is
  piecewise linearly an `n`-simplex.
* `SpaceTriangulation X E`: a triangulation of `X` by a simplicial complex in `E`.
-/

noncomputable section

open Filter Topology

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The polyhedron `|K|` of a simplicial complex `K` of a real normed space: the union of the
simplices of `K`, given the weak topology, in which a set is open exactly when its trace on every
simplex is open in that simplex.

Convention: the ambient real vector space carries a norm, which serves only to topologise each simplex; for finitely many vertices any norm gives the simplex its usual topology.

See more: standard textbooks
See more: rst-traversing-three-manifold p.3 -/
def Polyhedron (K : SimplicialComplex ℝ E) : Type _ := K.space

/-- The weak topology on a polyhedron. -/
instance instTopologicalSpacePolyhedron (K : SimplicialComplex ℝ E) :
    TopologicalSpace K.Polyhedron :=
  K.weakTopology

/-- A simplicial complex is locally finite when each of its vertices lies in finitely many of its
simplices. The complex itself may be infinite.

See more: standard textbooks -/
def IsStarFinite (K : SimplicialComplex ℝ E) : Prop :=
  ∀ v ∈ K.vertices, {s ∈ K.faces | v ∈ s}.Finite

/-- `K'` is a subdivision of `K` in the same space: it has the same underlying space, every
simplex of `K'` lies in a simplex of `K`, and every simplex of `K` contains only finitely many
simplices of `K'`. These are the subdivisions `Subdivision` by a simplexwise linear homeomorphism
for which it is the identity (`isSubdivisionOf_iff_subdivision`), and the homeomorphism of any other
one carries it to one of these (`Subdivision.exists_isSubdivisionOf`).

Convention: the last clause says that the identity is a homeomorphism of the two polyhedra for their weak topologies; without it the complex of all points of a segment would subdivide the segment.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.59
See more: standard textbooks -/
def IsSubdivisionOf (K' K : SimplicialComplex ℝ E) : Prop :=
  K'.space = K.space ∧
    (∀ s ∈ K'.faces, ∃ t ∈ K.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)) ∧
    ∀ t ∈ K.faces,
      {s ∈ K'.faces | convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)}.Finite

/-- A bijection `e` between the polyhedra of `K` and `L` is a piecewise linear homeomorphism when
`e` and its inverse are both piecewise linear (`Geometry.SimplicialComplex.IsPiecewiseLinear`):
each is simplexwise linear on a subdivision of its source. Such a bijection is a homeomorphism of
the weak topologies. For finite complexes it is the notion of piecewise linearly homeomorphic
complexes by which combinatorial balls and spheres are defined (proved in the tests). The page on
piecewise linear manifolds introduces it on the way to that notion, which is `PLManifold`.

Convention: continuity of the map and of its inverse, for the weak topologies, follows from the two conditions (proved in the tests); complexes may be infinite.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.59
See more: standard textbooks
See more: douglas-reutter-fusion-2-categories-4-manifolds p.60
See more: douglas-reutter-fusion-2-categories-4-manifolds p.59 -/
def IsPLHomeomorphism {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    (e : K.space ≃ L.space) : Prop :=
  K.IsPiecewiseLinear L e ∧ L.IsPiecewiseLinear K e.symm

/-- Every point of the polyhedron of `K` has a closed neighbourhood in it that is piecewise
linearly homeomorphic to the standard `n`-simplex. The neighbourhood is given by a complex `A`,
a combinatorial `n`-ball, each simplex of which lies in a simplex of `K`; being finite, it is
closed in the polyhedron. For a locally finite `K` this says that `K` is a piecewise linear
`n`-manifold, possibly with boundary.

See more: standard textbooks
See more: fnop-foundations-four-manifolds p.17 -/
def IsLocallyPLBall (K : SimplicialComplex ℝ E) (n : ℕ) : Prop :=
  ∀ x : K.Polyhedron, ∃ A : SimplicialComplex ℝ E, A.IsCombinatorialBall n ∧
    (∀ s ∈ A.faces, ∃ t ∈ K.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)) ∧
    {y : K.Polyhedron | y.1 ∈ A.space} ∈ 𝓝 x

end Geometry.SimplicialComplex

/-- A triangulation of a space `X`: a simplicial complex `K` of a real normed space `E` and a
homeomorphism from its polyhedron, with the weak topology, onto `X`. The complex may be infinite,
so `X` need not be compact; it is locally finite exactly when `X` is locally compact, as when `X`
is a manifold (proved in the tests).

See more: standard textbooks
See more: rst-traversing-three-manifold p.3 -/
structure SpaceTriangulation (X : Type*) [TopologicalSpace X] (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] where
  /-- The complex. -/
  complex : Geometry.SimplicialComplex ℝ E
  /-- The homeomorphism from the polyhedron onto the space. -/
  homeo : complex.Polyhedron ≃ₜ X
