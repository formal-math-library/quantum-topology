/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.StateSum.Spherical

/-!
# The linear functional of a labelled tetrahedron

Barrett and Westbury attach to a tetrahedron whose edges are labelled by objects of a spherical
category a linear functional of four morphisms, one for each face: the trace of their composite.
A face on one side of the tetrahedron contributes a vector of its state space `b ⟶ a ⊗ c`, a face
on the other side a morphism `a ⊗ c ⟶ b` in the opposite direction, which the trace pairing turns
into a linear form on that state space.  The functional is the `6j`-symbol of the tetrahedron
before a basis or an identification of dual spaces is chosen; the partition function of the
labelled tetrahedron in the state sum model of the category is the linear map that it gives.

## Main definitions

* `Published3.posTetrahedronForm`: the functional of the positively oriented tetrahedron.
* `Published3.negTetrahedronForm`: the functional of the negatively oriented tetrahedron.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe w v u

namespace Published3

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

/-- The linear functional of the positively oriented tetrahedron `(0123)` whose edges `(01)`,
`(02)`, `(12)`, `(23)`, `(13)`, `(03)` carry the objects `a`, `b`, `c`, `d`, `e`, `f` of an additive
spherical category over the field `k`.  It takes a state `β : f ⟶ d ⊗ b` of the face `(023)`, a
state `δ : b ⟶ c ⊗ a` of the face `(012)`, and dual states `α : d ⊗ c ⟶ e` of the face `(123)` and
`γ : e ⊗ a ⟶ f` of the face `(013)` to the trace of the composite of `β`, `1 ⊗ δ`, `α ⊗ 1` and `γ`,
in this order, an endomorphism of `f`.

See more: barrett-westbury-pl-invariants p.9
Convention: the category need not be strict, so an associator stands between `1 ⊗ δ` and `α ⊗ 1`; the six labels may be any objects, the source taking simple ones. -/
noncomputable def posTetrahedronForm (a b c d e f : C) :
    ((d ⊗ c ⟶ e) ⊗[k] (f ⟶ d ⊗ b)) ⊗[k] ((e ⊗ a ⟶ f) ⊗[k] (b ⟶ c ⊗ a)) →ₗ[k] k :=
  TensorProduct.lift (StateSum.posForm (StateSum.sphericalTrace k) a b c d e f).flip ∘ₗ
    (TensorProduct.tensorTensorTensorComm k (d ⊗ c ⟶ e) (f ⟶ d ⊗ b) (e ⊗ a ⟶ f)
      (b ⟶ c ⊗ a)).toLinearMap

/-- The linear functional of the negatively oriented tetrahedron, minus `(0123)`, whose edges
`(01)`, `(02)`, `(12)`, `(23)`, `(13)`, `(03)` carry the objects `a`, `b`, `c`, `d`, `e`, `f` of an
additive spherical category over the field `k`.  It takes a state `α : e ⟶ d ⊗ c` of the face
`(123)`, a state `γ : f ⟶ e ⊗ a` of the face `(013)`, and dual states `β : d ⊗ b ⟶ f` of the face
`(023)` and `δ : c ⊗ a ⟶ b` of the face `(012)` to the trace of the composite of `γ`, `α ⊗ 1`,
`1 ⊗ δ` and `β`, in this order, an endomorphism of `f`.

See more: barrett-westbury-pl-invariants p.9
Convention: the category need not be strict, so an associator stands between `α ⊗ 1` and `1 ⊗ δ`; the six labels may be any objects, the source taking simple ones. -/
noncomputable def negTetrahedronForm (a b c d e f : C) :
    ((e ⟶ d ⊗ c) ⊗[k] (d ⊗ b ⟶ f)) ⊗[k] ((f ⟶ e ⊗ a) ⊗[k] (c ⊗ a ⟶ b)) →ₗ[k] k :=
  TensorProduct.lift (StateSum.negForm (StateSum.sphericalTrace k) a b c d e f) ∘ₗ
    (TensorProduct.tensorTensorTensorComm k (e ⟶ d ⊗ c) (d ⊗ b ⟶ f) (f ⟶ e ⊗ a)
      (c ⊗ a ⟶ b)).toLinearMap

end Published3
