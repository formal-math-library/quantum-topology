/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.StateSum.Model
import Canon.StateSum.SphericalTrace
import Canon.TensorCat.SemisimpleSpherical
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The state sum model of a spherical category

Barrett and Westbury's state sum model (section 3 of their paper) of an additive spherical
category: the labels are the simple objects, the state space of a triangle is a space of
morphisms, and the partition function of a tetrahedron is the trace of a composite of four
morphisms, turned into a linear map by the trace pairing.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u v w u₁ v₁

namespace StateSum

variable {k : Type u} [Field k]

section Inverse

variable {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  (φ : A →ₗ[k] B)

open Classical in
/-- The inverse of a bijective linear map; for a map that is not bijective, the zero map. -/
noncomputable def inverseOrZero : B →ₗ[k] A :=
  if h : Function.Bijective φ
  then (LinearEquiv.ofBijective φ h).symm.toLinearMap
  else 0

end Inverse

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

section Forms

variable (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k)

/-- The trace pairing `Θ(f, g) = tr (f ≫ g)` between the morphisms `X ⟶ Y` and `Y ⟶ X`, for a
family `tr` of linear forms on the endomorphisms of every object. -/
def tracePairing (X Y : C) : (X ⟶ Y) →ₗ[k] (Y ⟶ X) →ₗ[k] k :=
  (Linear.comp X Y X).compr₂ (tr X)

/-- The pairing of `(X ⟶ Y) ⊗ (Z ⟶ W)` with `(Y ⟶ X) ⊗ (W ⟶ Z)` that multiplies the two trace
pairings, as a map into the dual space. -/
noncomputable def tracePairing₂ (X Y Z W : C) :
    (X ⟶ Y) ⊗[k] (Z ⟶ W) →ₗ[k] Module.Dual k ((Y ⟶ X) ⊗[k] (W ⟶ Z)) :=
  (TensorProduct.dualDistrib k (Y ⟶ X) (W ⟶ Z)) ∘ₗ
    TensorProduct.map (tracePairing tr X Y) (tracePairing tr Z W)

/-- The linear form `α ⊗ γ ↦ tr (β ≫ (d ◁ δ) ≫ (α ▷ a) ≫ γ)` (with the associator in the middle)
that defines the partition function of the positively oriented tetrahedron, as a linear map in
`β ⊗ δ`. -/
noncomputable def posForm (a b c d e f : C) :
    (f ⟶ d ⊗ b) ⊗[k] (b ⟶ c ⊗ a) →ₗ[k] Module.Dual k ((d ⊗ c ⟶ e) ⊗[k] (e ⊗ a ⟶ f)) :=
  TensorProduct.lift <| LinearMap.mk₂ k
    (fun β δ => TensorProduct.lift <| LinearMap.mk₂ k
      (fun α γ => tr f (β ≫ d ◁ δ ≫ (α_ d c a).inv ≫ α ▷ a ≫ γ))
      (by intros; simp [Preadditive.add_comp, Preadditive.comp_add])
      (by intros; simp [Linear.smul_comp, Linear.comp_smul])
      (by intros; simp [Preadditive.comp_add])
      (by intros; simp [Linear.comp_smul]))
    (by intros; ext; simp [Preadditive.add_comp])
    (by intros; ext; simp [Linear.smul_comp])
    (by intros; ext; simp [Preadditive.add_comp, Preadditive.comp_add])
    (by intros; ext; simp [Linear.smul_comp, Linear.comp_smul])

/-- The linear form `β ⊗ δ ↦ tr (γ ≫ (α ▷ a) ≫ (d ◁ δ) ≫ β)` (with the associator in the middle)
that defines the partition function of the negatively oriented tetrahedron, as a linear map in
`α ⊗ γ`. -/
noncomputable def negForm (a b c d e f : C) :
    (e ⟶ d ⊗ c) ⊗[k] (f ⟶ e ⊗ a) →ₗ[k] Module.Dual k ((d ⊗ b ⟶ f) ⊗[k] (c ⊗ a ⟶ b)) :=
  TensorProduct.lift <| LinearMap.mk₂ k
    (fun α γ => TensorProduct.lift <| LinearMap.mk₂ k
      (fun β δ => tr f (γ ≫ α ▷ a ≫ (α_ d c a).hom ≫ d ◁ δ ≫ β))
      (by intros; simp [Preadditive.comp_add])
      (by intros; simp [Linear.comp_smul])
      (by intros; simp [Preadditive.add_comp, Preadditive.comp_add])
      (by intros; simp [Linear.smul_comp, Linear.comp_smul]))
    (by intros; ext; simp [Preadditive.add_comp, Preadditive.comp_add])
    (by intros; ext; simp [Linear.smul_comp, Linear.comp_smul])
    (by intros; ext; simp [Preadditive.add_comp])
    (by intros; ext; simp [Linear.smul_comp])

end Forms

variable (k) (C) [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]

/-- The state sum model of an additive spherical category `C` over the field `k`.  The set of
labels is the set of simple objects of `C`.  The state space of the triangle with labels
`a, b, c` is the space of morphisms `b ⟶ a ⊗ c`.  The partition function of the positively
oriented tetrahedron corresponds, under the trace pairing, to the linear form
`α ⊗ β ⊗ γ ⊗ δ ↦ tr (β ≫ (1 ⊗ δ) ≫ (α ⊗ 1) ≫ γ)`, and that of the negatively oriented one to
`α ⊗ β ⊗ γ ⊗ δ ↦ tr (γ ≫ (α ⊗ 1) ≫ (1 ⊗ δ) ≫ β)`, where `tr` is the trace of the category.

Convention: where a trace pairing is not perfect, which the source excludes by non-degeneracy, the partition function is zero.

See more: barrett-westbury-pl-invariants p.9 -/
noncomputable def categoryModel : Model.{u, u₁, v₁} k {X : C // IsSimpleObject k X} where
  H a b c := (b : C) ⟶ (a : C) ⊗ (c : C)
  addCommGroup _ _ _ := inferInstance
  module _ _ _ := inferInstance
  finite _ _ _ := IsAdditiveSpherical.finite_hom _ _
  pos a b c d e f :=
    inverseOrZero (tracePairing₂ (sphericalTrace k) (e : C) ((d : C) ⊗ (c : C)) (f : C)
        ((e : C) ⊗ (a : C))) ∘ₗ
      posForm (sphericalTrace k) (a : C) (b : C) (c : C) (d : C) (e : C) (f : C)
  neg a b c d e f :=
    inverseOrZero (tracePairing₂ (sphericalTrace k) (f : C) ((d : C) ⊗ (b : C)) (b : C)
        ((c : C) ⊗ (a : C))) ∘ₗ
      negForm (sphericalTrace k) (a : C) (b : C) (c : C) (d : C) (e : C) (f : C)

end StateSum
