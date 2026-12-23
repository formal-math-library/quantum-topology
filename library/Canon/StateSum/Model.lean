/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.SimplicialComplex.Ordered
import Canon.SimplicialComplex.SingularManifold
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Data.Fin.VecNotation

/-!
# State sum models and their simplicial invariant

The data of a state sum model in the sense of Barrett and Westbury (section 1 of their paper):
a set of labels, a state space for each labelled triangle and a partition function for each
labelled tetrahedron of either orientation.  For a complex in which every simplex is ordered,
compatibly with passing to faces, with an orientation and a labelling of its edges, the
simplicial invariant contracts the partition functions of all tetrahedra along the triangles
they share.
-/

open scoped TensorProduct

universe u v w

namespace StateSum

/-- The data of a state sum model over the field `k` with set of labels `I`: a finite-dimensional
state space `H a b c` for the standard triangle `(012)` whose edges `(12)`, `(02)`, `(01)` carry
the labels `a`, `b`, `c`, and for labels `a, b, c, d, e, f` on the edges
`(01), (02), (12), (23), (13), (03)` of the standard tetrahedron `(0123)` the partition function
`pos` of the positively oriented tetrahedron, from the state spaces of the faces `(023)` and
`(012)` to those of `(123)` and `(013)`, and the partition function `neg` of the negatively
oriented one, in the opposite direction.

Convention: every state space is finite-dimensional, which the source assumes of all vector spaces (start of its Section 1); the state space of the oppositely oriented triangle is the dual space of `H a b c` and is not a separate field.

See more: barrett-westbury-pl-invariants p.3 -/
structure Model (k : Type u) [Field k] (I : Type v) where
  /-- The state space of a labelled triangle. -/
  H : I → I → I → Type w
  /-- State spaces are abelian groups. -/
  addCommGroup : ∀ a b c, AddCommGroup (H a b c)
  /-- State spaces are vector spaces. -/
  module : ∀ a b c, Module k (H a b c)
  /-- State spaces are finite-dimensional. -/
  finite : ∀ a b c, Module.Finite k (H a b c)
  /-- The partition function of the positively oriented tetrahedron. -/
  pos : ∀ a b c d e f : I, H d f b ⊗[k] H c b a →ₗ[k] H d e c ⊗[k] H e f a
  /-- The partition function of the negatively oriented tetrahedron. -/
  neg : ∀ a b c d e f : I, H d e c ⊗[k] H e f a →ₗ[k] H d f b ⊗[k] H c b a

namespace Model

variable {k : Type u} [Field k] {I : Type v} (M : Model.{u, v, w} k I)

instance instAddCommGroupH (a b c : I) : AddCommGroup (M.H a b c) := M.addCommGroup a b c

instance instModuleH (a b c : I) : Module k (M.H a b c) := M.module a b c

instance instFiniteH (a b c : I) : Module.Finite k (M.H a b c) := M.finite a b c

end Model

open PreAbstractSimplicialComplex

variable {k : Type u} [Field k] {I : Type v} {V : Type*} [LT V] [DecidableEq V]
  {K : PreAbstractSimplicialComplex V}

open Classical in
/-- The contribution of one ordered tetrahedron `σ = (0123)` to a state of a labelled complex
whose simplices are ordered: the matrix coefficient, in the bases `b`, of its partition function
between the basis vectors that the state `s` puts on its four faces.  The tetrahedron is
positively oriented if its ordering belongs to `P`; then the faces `∂₁σ = (023)` and
`∂₃σ = (012)` are the inputs of `pos` and `∂₀σ = (123)`, `∂₂σ = (013)` its outputs, and otherwise
`neg` goes the other way. -/
noncomputable def Model.tetrahedronWeight [K.IsOrdered] (M : Model.{u, v, w} k I)
    {ι : I → I → I → Type*} (b : ∀ x y z : I, Module.Basis (ι x y z) k (M.H x y z))
    (P : Set (Fin 4 → V)) (ℓ : K.OrdEdge → I)
    (s : ∀ t : K.OrdTriangle, ι (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
    (σ : K.OrdTetrahedron) : k :=
  if σ.toFun ∈ P then
    ((b _ _ _).tensorProduct (b _ _ _)).repr
      (M.pos (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0)
        (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)
        (b _ _ _ (s σ.face1) ⊗ₜ[k] b _ _ _ (s σ.face3))) (s σ.face0, s σ.face2)
  else
    ((b _ _ _).tensorProduct (b _ _ _)).repr
      (M.neg (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0)
        (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)
        (b _ _ _ (s σ.face0) ⊗ₜ[k] b _ _ _ (s σ.face2))) (s σ.face1, s σ.face3)

/-- The contraction of the partition functions of a labelled oriented complex whose simplices
are ordered, computed in a family `b` of bases of the state spaces: the sum over all states, a
state being a choice of a basis vector for every ordered triangle, of the product over all
ordered tetrahedra of their matrix coefficients. -/
noncomputable def Model.contraction (M : Model.{u, v, w} k I)
    {ι : I → I → I → Type*} (b : ∀ x y z : I, Module.Basis (ι x y z) k (M.H x y z))
    (K : PreAbstractSimplicialComplex V) [K.IsOrdered] (P : Set (Fin 4 → V))
    (ℓ : K.OrdEdge → I) : k :=
  ∑ᶠ s : ∀ t : K.OrdTriangle, ι (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2),
    ∏ᶠ σ : K.OrdTetrahedron, M.tetrahedronWeight b P ℓ s σ

open Classical in
/-- The simplicial invariant `Z(M, ℓ)` of a state sum model on a labelled oriented simplicial
singular manifold.  The vertices of the complex `K` carry a relation `<` that is a strict total
order on the vertices of every simplex, so that every simplex is ordered and the order of a
face is that of the simplex; the relation need not be transitive across simplices, and a total
order of all the vertices is one case.  Further `K` is a singular manifold, the set `P` of its
positively ordered tetrahedra is an orientation of it, and `ℓ` labels the ordered edges; the
closed simplicial manifolds of the source are of this kind.  Every triangle is then an input of
one tetrahedron and an output of another, and `Z(M, ℓ)` is the trace of the composite of the
partition functions of all tetrahedra on the tensor product of the state spaces of all
triangles.  It is computed as the sum over states, in a basis of each state space, of the
product of the matrix coefficients of the tetrahedra; the bases do not matter.  For every other
`K`, `<` and `P` the value is zero.

Convention: zero unless `<` is a strict total order on every simplex of `K`, `K` is a singular manifold and `P` an orientation of it; the source's closed manifolds are singular manifolds. The trace is summed over states in the bases `Module.finBasis`; it is the same in all bases.

See more: barrett-westbury-pl-invariants p.3 ; barrett-westbury-pl-invariants p.4 -/
noncomputable def simplicialInvariant (M : Model.{u, v, w} k I)
    (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V)) (ℓ : K.OrdEdge → I) : k :=
  if h : K.IsVertexOrder (· < ·) ∧ K.IsSingularManifold ∧ K.IsOrientation P then
    haveI : K.IsOrdered := ⟨h.1⟩
    M.contraction (fun x y z => Module.finBasis k (M.H x y z)) K P ℓ
  else 0

end StateSum
