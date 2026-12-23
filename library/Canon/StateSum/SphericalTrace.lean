/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.TensorCat.AdditiveSpherical
import Canon.Lemmas.TensorCat.PivotalCyclic

/-!
# The trace of an additive spherical category as a family of linear forms

In an additive spherical category over a field `k` the scalars are the endomorphisms of the unit
object, so that the trace of an endomorphism, which is an endomorphism of the unit object, is a
scalar and depends linearly on the endomorphism.  `StateSum.sphericalTrace k X` is this trace as
a linear form on the endomorphisms of `X`; it is the trace from which the state sum model of a
spherical category is built, and its value on an identity is the dimension of the object.
-/

universe w v u

namespace StateSum

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

attribute [local simp] PivotalCategoryB.leftTrace_add PivotalCategoryB.leftTrace_smul
  PivotalCategoryB.rightTrace_add PivotalCategoryB.rightTrace_smul

/-- The trace of an additive spherical category over the field `k` on the endomorphisms of an
object `X`, as a linear form with values in `k`: an endomorphism `f` is sent to the scalar whose
multiple of the identity of the unit object is the left trace of `f`; there is exactly one such
scalar, because the scalars are the endomorphisms of the unit object.  The category being
spherical, this is the trace `tr_L = tr_R` of Barrett and Westbury, with values in their ground
field; its value on the identity of `X` is the dimension of `X`.

See more: barrett-westbury-pl-invariants p.6 -/
noncomputable def sphericalTrace (X : C) : (X ⟶ X) →ₗ[k] k :=
  (LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C)))
      (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C))).symm.toLinearMap ∘ₗ
    { toFun := fun f => (PivotalCategoryB.leftTrace f : End (𝟙_ C))
      map_add' := fun f g => by simp
      map_smul' := fun a f => by simp }

end StateSum
