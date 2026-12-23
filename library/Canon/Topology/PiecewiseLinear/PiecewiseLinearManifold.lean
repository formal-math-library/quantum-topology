import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Homeomorph.Defs

/-!
# Piecewise linear manifolds

A piecewise linear manifold is a space with a triangulation by a finite simplicial complex whose
vertex links are combinatorial spheres or balls.

* `Geometry.SimplicialComplex.standardRealization K`: the standard geometric realisation of a
  complex `K` on a finite vertex type `V`, as a geometric complex in `V → ℝ` whose vertices are
  the basis vectors.
* `PiecewiseLinearManifold n M`: the structures of piecewise linear `n`-manifold on the space
  `M`, each given by a finite complex and a homeomorphism from its standard realisation onto `M`.
-/

namespace Geometry.SimplicialComplex

/-- The standard geometric realisation of a complex `K` on a finite vertex type `V`: the
geometric complex in `ℝ^V = V → ℝ` whose faces are the sets of basis vectors `e_v`, `v ∈ σ`, for
the simplices `σ` of `K`. Its polyhedron is the union of the convex hulls of these sets. -/
noncomputable def standardRealization {V : Type*} [Fintype V] [DecidableEq V]
    (K : PreAbstractSimplicialComplex V) : SimplicialComplex ℝ (V → ℝ) :=
  ofAffineIndependent (K.map fun v => (Pi.single v 1 : V → ℝ)) <| by
    refine (Pi.linearIndependent_single_one V ℝ).affineIndependent.range.mono fun x hx => ?_
    simp only [Set.mem_iUnion, Finset.mem_coe] at hx
    obtain ⟨_, ⟨s, -, rfl⟩, hx⟩ := hx
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    exact Set.mem_range_self v

end Geometry.SimplicialComplex

open Geometry.SimplicialComplex in
/-- A structure of piecewise linear manifold of dimension `n` on the topological space `M`: a
finite simplicial complex `K`, in which the link of every vertex is a combinatorial
`(n - 1)`-sphere or a combinatorial `(n - 1)`-ball, and a homeomorphism `φ` from the standard
geometric realisation of `K` onto `M`. The complex is a family of nonempty sets of vertices,
closed under nonempty subsets, that contains all singletons, on a finite vertex set; its standard
realisation is the union in `ℝ^Vertex` of the convex hulls of the basis vectors of its simplices.
The condition on the links is that of a combinatorial `n`-manifold with boundary
(`Geometry.SimplicialComplex.IsCombinatorialManifoldWithBoundary`), asked of the realisation; for
`n = 0` it says that the complex has no simplex with more than one vertex.

Convention: the space `M` with this structure is the triple `(M, K, φ)`; that `M` is a topological `n`-manifold with boundary is not asked apart: a space homeomorphic to the polyhedron of such a complex is one.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.60
See more: douglas-reutter-fusion-2-categories-4-manifolds p.59
See more: douglas-reutter-fusion-2-categories-4-manifolds p.60 -/
structure PiecewiseLinearManifold (n : ℕ) (M : Type*) [TopologicalSpace M] where
  /-- The vertex set `K₀` of the complex. -/
  Vertex : Type
  /-- The vertex set is finite. -/
  [fintypeVertex : Fintype Vertex]
  /-- Equality of vertices is decidable. -/
  [decidableEqVertex : DecidableEq Vertex]
  /-- The simplicial complex `K`. -/
  complex : AbstractSimplicialComplex Vertex
  /-- Every vertex has a combinatorial `(n - 1)`-sphere or `(n - 1)`-ball as its link. -/
  isCombinatorialManifoldWithBoundary :
    (standardRealization
      complex.toPreAbstractSimplicialComplex).IsCombinatorialManifoldWithBoundary n
  /-- The homeomorphism `φ` from the standard realisation of `K` onto `M`. -/
  homeo : (standardRealization complex.toPreAbstractSimplicialComplex).space ≃ₜ M

/-- The vertex set of the complex of a piecewise linear manifold is finite. -/
instance PiecewiseLinearManifold.instFintypeVertex {n : ℕ} {M : Type*} [TopologicalSpace M]
    (X : PiecewiseLinearManifold n M) : Fintype X.Vertex :=
  X.fintypeVertex

/-- Equality of vertices of the complex of a piecewise linear manifold is decidable. -/
instance PiecewiseLinearManifold.instDecidableEqVertex {n : ℕ} {M : Type*} [TopologicalSpace M]
    (X : PiecewiseLinearManifold n M) : DecidableEq X.Vertex :=
  X.decidableEqVertex
