/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Topology.PiecewiseLinear.Bistellar
import Canon.SimplicialComplex.SingularManifold

/-!
# Closed combinatorial manifolds and their moves

The vocabulary of Pachner's theorem on abstract simplicial complexes: their standard geometric
realisations, closed combinatorial manifolds, bistellar moves of a given dimension and simplicial
isomorphisms between complexes on any two vertex types.

## Main definitions

* `PreAbstractSimplicialComplex.realization`: the standard geometric realisation.
* `PreAbstractSimplicialComplex.PLTriangulation`: triangulations of a polyhedron by a finite
  complex.
* `PreAbstractSimplicialComplex.IsBistellarMoveOfDim`: one complex arises from another by a
  bistellar move on `n + 2` vertices.
* `PreAbstractSimplicialComplex.IsIsomorphic`: simplicial isomorphism.
* `PreAbstractSimplicialComplex.IsClosedCombinatorialManifold`: closed combinatorial manifolds,
  as abstract complexes.
-/

noncomputable section

universe u v

namespace PreAbstractSimplicialComplex

variable {V : Type u} {W : Type v} [DecidableEq V]

/-- The standard geometric realisation `|K|` of `K`: the geometric complex in `V →₀ ℝ` with one
simplex for each simplex of `K`, spanned by the basis vectors of its vertices.  Its polyhedron is
the union of these simplices.

Convention: the basis vectors lie in the finitely supported functions on the vertex type, which is the coordinate space on the vertices when that type is finite; the empty simplex is left out, as in Mathlib.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.59 -/
abbrev realization (K : PreAbstractSimplicialComplex V) :
    Geometry.SimplicialComplex ℝ (V →₀ ℝ) :=
  Geometry.SimplicialComplex.onFinsupp K

/-- A triangulation of the polyhedron of the geometric complex `M` by the abstract simplicial
complex `K`: `K` is a finite simplicial complex and comes with a piecewise linear homeomorphism
from its polyhedron `|K|` onto that of `M`.

Convention: the source's triangulation, kept to finite simplicial complexes, its genuine triangulations of compact PL spaces, each given by a complex in a real vector space; the homeomorphism is directed from `|K|` onto `M`.

See more: coward-lackenby-upper-bound p.5 -/
structure PLTriangulation {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : PreAbstractSimplicialComplex V) (M : Geometry.SimplicialComplex ℝ E) where
  /-- The complex has finitely many simplices. -/
  finite_faces : K.faces.Finite
  /-- The piecewise linear homeomorphism from the polyhedron of the complex onto `M`. -/
  toPLEquiv : Geometry.SimplicialComplex.PLEquiv K.realization M

/-- `L` is obtained from `K` by one bistellar (Pachner) move of dimension `n`: there are disjoint
sets `A` and `B` of vertices, `B` nonempty, with `n + 2` vertices in all, such that `A` is a
simplex of `K`, `B` is not one, the link of `A` consists exactly of the nonempty proper subsets of
`B`, and `L` is the flip of `K` along `(A, B)`, that is, `K` with `A * ∂B` replaced by `∂A * B`.

For a single vertex `B = {b}` this says that `A` is maximal and `b` is no vertex of `K`.

Convention: the move is written in link form, replacing `A * ∂B` by `∂A * B`, without the empty simplex, and `K` is any complex, the standard generalisation; on a closed combinatorial `n`-manifold it is the move of the sources and gives one again.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.61
See more: lackenby-algorithms-3-manifold-theory p.8 -/
def IsBistellarMoveOfDim (n : ℕ) (K L : PreAbstractSimplicialComplex V) : Prop :=
  ∃ A B : Finset V, A ∈ K.faces ∧ B.Nonempty ∧ Disjoint A B ∧ B ∉ K.faces ∧
    (K.link A).faces = {t : Finset V | t.Nonempty ∧ t ⊂ B} ∧
    A.card + B.card = n + 2 ∧ L = K.bistellarFlip A B

omit [DecidableEq V] in
/-- `K` and `L` are isomorphic as simplicial complexes: some bijection between their vertex sets
carries the simplices of `K` exactly onto those of `L`.

See more: lackenby-algorithms-3-manifold-theory p.8 -/
def IsIsomorphic (K : PreAbstractSimplicialComplex V) (L : PreAbstractSimplicialComplex W) :
    Prop :=
  ∃ e : K.vertices ≃ L.vertices, ∀ s : Finset K.vertices,
    s.map (Function.Embedding.subtype _) ∈ K.faces ↔
      s.map (e.toEmbedding.trans (Function.Embedding.subtype _)) ∈ L.faces

open Geometry.SimplicialComplex in
/-- `K` is a closed combinatorial `n`-manifold: a finite complex in which every simplex is a face
of an `n`-simplex and in which the link of each vertex, realised on the basis vectors, is
piecewise linearly homeomorphic to the boundary of the standard `n`-simplex.

Convention: the purity that follows from the condition on the links is kept as a clause; for `n = 0` it says that `K` is a finite set of points.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.59 -/
def IsClosedCombinatorialManifold (K : PreAbstractSimplicialComplex V) (n : ℕ) : Prop :=
  K.faces.Finite ∧ (∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = n + 1) ∧
    ∀ v ∈ K.vertices,
      Nonempty (PLEquiv (K.link {v}).realization (stdSimplexBoundary n))

end PreAbstractSimplicialComplex
