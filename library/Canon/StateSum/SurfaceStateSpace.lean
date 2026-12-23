/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.SimplicialComplex.Ordered
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The state space of an oriented labelled simplicial surface

In the state sum models of Barrett and Westbury the edges of a simplicial complex carry labels
from a set with an involution `a ↦ â`, and every labelled triangle has a state space.  The state
spaces are given by a family `H`: the space `H a b c` belongs to the standard triangle `+(012)`
whose edges `∂₀ = (12)`, `∂₁ = (02)`, `∂₂ = (01)` carry the labels `a`, `b`, `c`.  A surface made
of labelled triangles, with an orientation, has the tensor product of the state spaces of its
triangles as its state space, a triangle on which the orientation is opposite to the order of
its vertices contributing the dual space.

The labels are here the elements of a type with an involutive `star`.

## Main definitions

* `StateSum.symmetricTriangleSpace H a b c`: the space `V(a, b, c) = H(a, b̂, c)`, the symmetric
  notation for the state space of a triangle.
* `StateSum.surfaceStateSpace H K P ℓ`: the state space `V(T)` of the surface `K` with the
  orientation `P` and the labelling `ℓ`.
* `StateSum.surfaceStateSpaceMap H θ F σ hP hℓ`: the linear isomorphism `V(T) → V(U)` induced by
  a combinatorial isomorphism of oriented labelled surfaces, given on the triangles by the
  bijection `F` and the permutations `σ`, for the family `θ` of isomorphisms of the state
  spaces of the triangles.
-/

open scoped TensorProduct

universe u v

namespace StateSum

variable {k : Type u} [Field k] {I : Type v} [InvolutiveStar I] {V : Type*} [LinearOrder V]

/-- The symmetric notation for the state space of a labelled triangle: `V(a, b, c)` is the space
`H(a, b̂, c)`, the state space of the standard triangle `(012)` whose edges `∂₀`, `∂₁`, `∂₂`
carry the labels `a`, `b̂`, `c`. -/
abbrev symmetricTriangleSpace (H : I → I → I → ModuleCat.{u} k) (a b c : I) : ModuleCat.{u} k :=
  H a (star b) c

open Classical in
/-- The state space `V(T)` of an oriented labelled simplicial surface `T`.  The surface is the
complex `K`, whose vertices are totally ordered, so that the vertices `x < y < z` of every
triangle `t` of `K` have an order, which makes `t` a copy of the standard triangle `(012)`; the
label of every edge is given by `ℓ`, and `P` is the set of the positive orderings of the
triangles for the orientation of `T`.  Let `a`, `b̂`, `c` be the labels of the edges
`∂₀ t = (y, z)`, `∂₁ t = (x, z)`, `∂₂ t = (x, y)`, so that `b` is the dual of the label of `∂₁ t`.
The state space `V(t)` of the triangle is `V(a, b, c) = H(a, b̂, c)` if the ordering `(x, y, z)`
is positive, that is, if `T` is oriented on `t` as `+(012)`, and it is the dual space of
`V(a, b, c)` otherwise.  The state space of `T` is the tensor product of the spaces `V(t)` over
all triangles `t` of `T`.  The isomorphism `V(T) → V(U)` of the state spaces that a combinatorial
isomorphism `T → U` induces is `StateSum.surfaceStateSpaceMap`.

See more: barrett-westbury-pl-invariants p.14
See more: barrett-westbury-pl-invariants p.15
Convention: `K` may be any complex with ordered vertices, `P` any set of orderings. The source's `a`, `b̂`, `c` are the labels of `∂₀ t`, `∂₁ t`, `∂₂ t` themselves, so `V(t) = H(a, b̂, c)` is `H` at these labels; the involution is `star`. The induced isomorphism `V(T) → V(U)` is a separate definition. -/
noncomputable def surfaceStateSpace (H : I → I → I → ModuleCat.{u} k)
    (K : PreAbstractSimplicialComplex V) (P : Set (Fin 3 → V)) (ℓ : K.OrdEdge → I) : Type _ :=
  ⨂[k] t : K.OrdTriangle,
    (if ![t.1.1, t.1.2.1, t.1.2.2] ∈ P then
      symmetricTriangleSpace H (ℓ t.edge0) (star (ℓ t.edge1)) (ℓ t.edge2)
    else ModuleCat.of k
      (Module.Dual k (symmetricTriangleSpace H (ℓ t.edge0) (star (ℓ t.edge1)) (ℓ t.edge2))) :
      ModuleCat.{u} k)

noncomputable instance surfaceStateSpace.instAddCommGroup (H : I → I → I → ModuleCat.{u} k)
    (K : PreAbstractSimplicialComplex V) (P : Set (Fin 3 → V)) (ℓ : K.OrdEdge → I) :
    AddCommGroup (surfaceStateSpace H K P ℓ) := by
  delta surfaceStateSpace
  infer_instance

noncomputable instance surfaceStateSpace.instModule (H : I → I → I → ModuleCat.{u} k)
    (K : PreAbstractSimplicialComplex V) (P : Set (Fin 3 → V)) (ℓ : K.OrdEdge → I) :
    Module k (surfaceStateSpace H K P ℓ) := by
  delta surfaceStateSpace
  infer_instance

/-- The state space of a triangle with its orientation: the space `A` for a triangle oriented
as `+(012)`, which is the case `pos`, and the dual space of `A` for a triangle oriented as
`-(012)`. -/
abbrev orientedSpace (pos : Prop) [Decidable pos] (A : ModuleCat.{u} k) : ModuleCat.{u} k :=
  if pos then A else ModuleCat.of k (Module.Dual k A)

/-- The labels, in the symmetric notation, of a triangle after the permutation `p` of its
vertices, which takes the vertex `i` to the place `p i`.  The labels `(a, b, c)` of a triangle
in the symmetric notation, for which its state space is `V(a, b, c)`, are the labels of its
edges `(12)`, `(20)`, `(01)`, each directed as on the boundary of `+(012)`.  The edge opposite
to the vertex `i` becomes the edge opposite to the vertex `p i`; an even permutation keeps the
directions of the three edges and an odd one reverses them, and a reversed edge has the dual
label. -/
def permLabels (p : Equiv.Perm (Fin 3)) (lam : Fin 3 → I) : Fin 3 → I :=
  if Equiv.Perm.sign p = 1 then lam ∘ p.symm else star ∘ lam ∘ p.symm

/-- The linear isomorphism between the state spaces of two oriented triangles which a linear
isomorphism `e` of the state space `A` of the first triangle for the orientation `+(012)`
determines.  In the case `q` of an even permutation `e` has its values in the state space `B`
of the second triangle for the orientation `+(012)`, and in the other case in the dual space of
`B`.  On `A` the isomorphism is `e`; on the dual space of `A` it is the inverse of the adjoint
of `e`, a map from the dual space of `A` to the dual space of `B` or, for an odd permutation, to
the double dual of `B`, which is `B` since `B` is finite-dimensional.  The hypothesis `h` says
that the second triangle has the orientation `+(012)` if and only if the first one has it and
the permutation is even or the first one has not and the permutation is odd. -/
noncomputable def orientedSpaceEquiv {p p' q : Prop} [Decidable p] [Decidable p'] [Decidable q]
    {A B : ModuleCat.{u} k} [Module.Finite k B] (e : A ≃ₗ[k] orientedSpace q B)
    (h : p' ↔ (p ↔ q)) : orientedSpace p A ≃ₗ[k] orientedSpace p' B :=
  if hp : p then
    ((CategoryTheory.eqToIso (if_pos hp)).toLinearEquiv.trans e).trans
      (CategoryTheory.eqToIso (show orientedSpace q B = orientedSpace p' B by
        by_cases hq : q
        · rw [orientedSpace, orientedSpace, if_pos hq, if_pos (h.2 ⟨fun _ => hq, fun _ => hp⟩)]
        · rw [orientedSpace, orientedSpace, if_neg hq, if_neg fun h' => hq ((h.1 h').1 hp)]
        )).toLinearEquiv
  else if hq : q then
    ((CategoryTheory.eqToIso (if_neg hp)).toLinearEquiv.trans
      (e.trans (CategoryTheory.eqToIso (if_pos hq)).toLinearEquiv).symm.dualMap).trans
      (CategoryTheory.eqToIso
        (if_neg fun h' => hp ((h.1 h').2 hq) : orientedSpace p' B = _).symm).toLinearEquiv
  else
    (((CategoryTheory.eqToIso (if_neg hp)).toLinearEquiv.trans
      (e.trans (CategoryTheory.eqToIso (if_neg hq)).toLinearEquiv).symm.dualMap).trans
      (Module.evalEquiv k B).symm).trans
      (CategoryTheory.eqToIso
        (if_pos (h.2 ⟨fun h' => absurd h' hp, fun h' => absurd h' hq⟩) :
          orientedSpace p' B = _).symm).toLinearEquiv

variable {V' : Type*} [LinearOrder V']

open Classical in
/-- The linear isomorphism `V(T) → V(U)` induced by a combinatorial isomorphism `f : T → U` of
oriented labelled simplicial surfaces that preserves the orientation and respects the
labellings; `T`, `U` are `K`, `K'` with the orientations `P`, `P'` and the labellings `ℓ`, `ℓ'`.
On a triangle `t`, `f` is the permutation `σ t` of `S₃` followed by the simplicial map onto the
triangle `F t = f(t)`: it takes the `i`-th vertex of `t` to the `σ t i`-th vertex of `F t`.
`hP`: `f` preserves the orientation, so `F t` is positive iff `t` is positive and `σ t` even, or
`t` negative and `σ t` odd.  `hℓ`: `f` respects the labellings, so the labels `(a, b, c)` of
`F t` in the symmetric notation are those of `t` permuted by `σ t`, and dualised if `σ t` is
odd (`permLabels`).  `θ` is the fixed family of isomorphisms of the triangle spaces: `θ p` maps
`V(a, b, c)` to the space `V` of the permuted labels for even `p`, to its dual for odd `p`.
The isomorphism `V(t) → V(F t)` is `θ (σ t)` if `t` is positive and the inverse of its adjoint
if `t` is negative (`orientedSpaceEquiv`).  The induced map is the tensor product of these over
the triangles of `T`, followed by the reordering of the factors along `F`.

The state spaces are finite-dimensional, which an odd `σ t` on a negative triangle uses.  `F` and
`σ` may be any bijection of the triangles and any permutations for which `hP` and `hℓ` hold;
those of a combinatorial isomorphism `f` are determined by `f`. -/
noncomputable def surfaceStateSpaceMap (H : I → I → I → ModuleCat.{u} k)
    [∀ a b c, Module.Finite k (H a b c)]
    (θ : ∀ (p : Equiv.Perm (Fin 3)) (lam : Fin 3 → I),
      symmetricTriangleSpace H (lam 0) (lam 1) (lam 2) ≃ₗ[k]
        orientedSpace (Equiv.Perm.sign p = 1) (symmetricTriangleSpace H (permLabels p lam 0)
          (permLabels p lam 1) (permLabels p lam 2)))
    {K : PreAbstractSimplicialComplex V} {K' : PreAbstractSimplicialComplex V'}
    {P : Set (Fin 3 → V)} {P' : Set (Fin 3 → V')} {ℓ : K.OrdEdge → I} {ℓ' : K'.OrdEdge → I}
    (F : K.OrdTriangle ≃ K'.OrdTriangle) (σ : K.OrdTriangle → Equiv.Perm (Fin 3))
    (hP : ∀ t : K.OrdTriangle, ![(F t).1.1, (F t).1.2.1, (F t).1.2.2] ∈ P' ↔
      (![t.1.1, t.1.2.1, t.1.2.2] ∈ P ↔ Equiv.Perm.sign (σ t) = 1))
    (hℓ : ∀ t : K.OrdTriangle, ![ℓ' (F t).edge0, star (ℓ' (F t).edge1), ℓ' (F t).edge2] =
      permLabels (σ t) ![ℓ t.edge0, star (ℓ t.edge1), ℓ t.edge2]) :
    surfaceStateSpace H K P ℓ ≃ₗ[k] surfaceStateSpace H K' P' ℓ' :=
  ((PiTensorProduct.congr fun t : K.OrdTriangle =>
      orientedSpaceEquiv (p := ![t.1.1, t.1.2.1, t.1.2.2] ∈ P)
        (p' := ![(F t).1.1, (F t).1.2.1, (F t).1.2.2] ∈ P')
        ((θ (σ t) ![ℓ t.edge0, star (ℓ t.edge1), ℓ t.edge2]).trans (LinearEquiv.cast (R := k)
          (M := fun lam : Fin 3 → I => orientedSpace (Equiv.Perm.sign (σ t) = 1)
            (symmetricTriangleSpace H (lam 0) (lam 1) (lam 2))) (hℓ t).symm)) (hP t)).trans
    (PiTensorProduct.reindex k _ F)).trans
    (PiTensorProduct.congr fun t' : K'.OrdTriangle => LinearEquiv.cast (R := k)
      (M := fun s : K'.OrdTriangle => orientedSpace (![s.1.1, s.1.2.1, s.1.2.2] ∈ P')
        (symmetricTriangleSpace H (ℓ' s.edge0) (star (ℓ' s.edge1)) (ℓ' s.edge2)))
      (F.apply_symm_apply t'))

end StateSum
