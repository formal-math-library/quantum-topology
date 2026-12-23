/-
Trivialized X-manifolds and their colourings.
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum
import Canon.DefectTQFT.HQFT.StateSumTheory

/-!
# Trivialized X-manifolds

A state sum construction of a homotopy quantum field theory with target `X = K(G, 1)` first gives a
space to a manifold over `X` with some extra choices: a triangulation, and a description of the map
to `X` by elements of the fundamental group on the edges.  Such a manifold is called trivialized.
The space has a basis of colourings of the triangulation.

The simple objects of a `G`-graded spherical fusion category are represented by a family
`S a i`, `i < n a`, for the degrees `a` in `G`.

## Main definitions

* `Published3.IsCharacteristicSystem T f B g`: the elements `g` on the edges describe the map `f`.
* `Published3.XTrivialization M`: a trivialization of the X-manifold `M`.
* `Published3.XTrivialization.EdgeColouring τ φ n`: a colouring of the edges by simple objects.
* `Published3.XTrivialization.Colouring τ φ S`: a colouring of the edges and of the triangles.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold

universe u v w w' v₁ u₁

namespace Published3

variable {X : Type v} [TopologicalSpace X] {x : X} {d : ℕ}

/-- The elements `g` of the fundamental group of `X` at `x`, one for every edge of the triangulation
`T` of `M`, are a **characteristic system** of the map `f` from `M` to `X`, which sends the set `B`
of base points to `x`.  That is, `f` is homotopic, relative to `B`, to a map that sends all vertices
to `x` and every edge, run from its smaller vertex to the larger one, to a loop of the class `g`.

See more: turaev-hqft-dimension-2-group-algebras p.44
See more: turaev-hqft-dimension-2-group-algebras p.45
Convention: a triangulation with numbered vertices for a regular CW-decomposition, each edge with one orientation, the other one having the inverse; loops are multiplied in the order in which they are run; the product over the boundary of a triangle is then one. -/
def IsCharacteristicSystem {M : Type*} [TopologicalSpace M] (T : TriangulationB M) (f : C(M, X))
    (B : Set M) (g : T.complex.toPreAbstractSimplicialComplex.OrdEdge →
      FundamentalGroup.Concat X x) : Prop :=
  ∃ f' : C(M, X), f.HomotopicRel f' B ∧ (∀ v, f' (T.vertex v) = x) ∧
    HQFT.HasEdgeHolonomy T f' (MulEquiv.refl _) g

/-- A **trivialization** of the X-manifold `M`: a triangulation of class `C¹` of `M` with the base
points among its vertices, and a characteristic system for it.

See more: turaev-hqft-dimension-2-group-algebras p.46
Convention: a triangulation of class `C¹` with numbered vertices for a regular CW-decomposition; the source has manifolds of dimension one, here the dimension is arbitrary. -/
structure XTrivialization (M : HQFT.XManifold.{u} X x d) where
  /-- The triangulation. -/
  T : TriangulationB M.M
  /-- It is of class `C¹`. -/
  isOfClass : T.IsOfClass (𝓡 d) 1
  /-- The base points are vertices. -/
  basepoints_subset : M.basepoints ⊆ Set.range T.vertex
  /-- The elements of the fundamental group on the edges. -/
  system : T.complex.toPreAbstractSimplicialComplex.OrdEdge → FundamentalGroup.Concat X x
  /-- They describe the map to `X`. -/
  isCharacteristicSystem : IsCharacteristicSystem T M.charMap M.basepoints system

namespace XTrivialization

variable {M : HQFT.XManifold.{u} X x d} (τ : XTrivialization M) {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

/-- The holonomy of an edge of a trivialized X-manifold: its element of the fundamental group, which
`φ` identifies with `G`. -/
noncomputable def holonomy (e : τ.T.complex.toPreAbstractSimplicialComplex.OrdEdge) : G :=
  φ (τ.system e)

/-- A `G`-**colouring** of the edges of a trivialized X-manifold, for a `G`-graded category with
`n a` simple objects of degree `a`: every edge gets one of the simple objects of its degree.  The
degree of the edge from `i` to `j`, `i < j`, is the inverse of its holonomy.

See more: turaev-virelizier-3-dimensional-homotopy p.37
Convention: the faces of the source's skeleton are dual to the edges of the triangulation, and a face is oriented so that the edge from the larger to the smaller vertex crosses it positively; simple objects are given by their numbers. -/
abbrev EdgeColouring (n : G → ℕ) : Type w' :=
  ∀ e, {j : Σ a, Fin (n a) // j ∈ DefectTQFT.allowed n (τ.holonomy φ) e}

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {n : G → ℕ}

/-- A **colouring** of a trivialized X-surface: a `G`-colouring of the edges by the simple objects
`S a i` and, for every triangle, the number of a vector of a basis of its space of morphisms.  For
the triangle `i < j < l` with the objects `a`, `b`, `c` on the edges `jl`, `il`, `ij` this is the
space of morphisms from `b` to `a ⊗ c`.

The colourings number a basis of the state space of the surface, the sum over the `G`-colourings of
the edges of the tensor products of the spaces of the triangles.

See more: ohtsuki-problems-invariants p.137
Convention: for a surface, and over a group: the colour of an edge has the degree of the edge (the source colours a closed 3-manifold, and has no group); simple objects and basis vectors are given by their numbers. -/
abbrev Colouring (S : ∀ a, Fin (n a) → {Y : C // IsSimpleObject k Y}) : Type w' :=
  DefectTQFT.Colouring k (fun j : Σ a, Fin (n a) => S j.1 j.2)
    τ.T.complex.toPreAbstractSimplicialComplex (DefectTQFT.allowed n (τ.holonomy φ))

end XTrivialization

end Published3
