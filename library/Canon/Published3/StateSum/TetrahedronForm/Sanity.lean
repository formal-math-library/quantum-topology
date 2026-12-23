/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Published3.StateSum.TetrahedronForm
import Canon.Lemmas.StateSum.TracePairing
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Tests for the linear functional of a labelled tetrahedron

* In a non-degenerate category the functional is the partition function of the state sum model,
  read through the trace pairing (`tracePairing₂_pos`, `tracePairing₂_neg`).
* When the edge `(01)` carries the unit object and the two faces at it their canonical states, the
  functional is the trace pairing of the other two morphisms (`pos_unit`, `neg_unit`).
* In the pointed category of an abelian group it is the product of the four scalars and the
  dimension of the label of `(03)` (`pos_pointed`, `neg_pointed`); the sign character of `ZMod 2`
  gives the value `-30` for either orientation (`pos_sign`, `neg_sign`).
-/

namespace Published3

namespace TetrahedronFormSanity

open CategoryTheory MonoidalCategory TensorCat
open scoped TensorProduct

universe w v u

/-- For a bijective linear map `inverseOrZero` is the inverse. -/
theorem apply_inverseOrZero {k A B : Type*} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] {φ : A →ₗ[k] B} (h : Function.Bijective φ) (y : B) :
    φ (StateSum.inverseOrZero φ y) = y := by
  unfold StateSum.inverseOrZero
  rw [dif_pos h]
  exact (LinearEquiv.ofBijective φ h).apply_symm_apply y

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

/-- The value of the functional of the positive tetrahedron on the tensor of four morphisms. -/
theorem pos_tmul {a b c d e f : C} (α : d ⊗ c ⟶ e) (β : f ⟶ d ⊗ b) (γ : e ⊗ a ⟶ f)
    (δ : b ⟶ c ⊗ a) :
    posTetrahedronForm k a b c d e f ((α ⊗ₜ β) ⊗ₜ (γ ⊗ₜ δ)) =
      StateSum.sphericalTrace k f (β ≫ d ◁ δ ≫ (α_ d c a).inv ≫ α ▷ a ≫ γ) := by
  simp [posTetrahedronForm, StateSum.posForm]

/-- The value of the functional of the negative tetrahedron on the tensor of four morphisms. -/
theorem neg_tmul {a b c d e f : C} (α : e ⟶ d ⊗ c) (β : d ⊗ b ⟶ f) (γ : f ⟶ e ⊗ a)
    (δ : c ⊗ a ⟶ b) :
    negTetrahedronForm k a b c d e f ((α ⊗ₜ β) ⊗ₜ (γ ⊗ₜ δ)) =
      StateSum.sphericalTrace k f (γ ≫ α ▷ a ≫ (α_ d c a).hom ≫ d ◁ δ ≫ β) := by
  simp [negTetrahedronForm, StateSum.negForm]

/-- In a non-degenerate category the product of two trace pairings is perfect. -/
theorem tracePairing₂_bijective (hC : IsNonDegenerate C) (X Y Z W : C) :
    Function.Bijective (StateSum.tracePairing₂ (StateSum.sphericalTrace k) X Y Z W) := by
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => IsAdditiveSpherical.finite_hom X Y
  have hb : ∀ X Y : C, Function.Bijective
      (StateSum.tracePairing (StateSum.sphericalTrace (C := C) k) X Y) := by
    intro X Y
    have hl : Function.Injective
        (StateSum.tracePairing (StateSum.sphericalTrace (C := C) k) X Y) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      exact fun f hf => (hC X Y).1 f fun g => (StateSum.sphericalTrace_eq_zero_iff k (f ≫ g)).1
        (LinearMap.congr_fun hf g)
    have hr : Function.Injective
        (StateSum.tracePairing (StateSum.sphericalTrace (C := C) k) X Y).flip := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      exact fun g hg => (hC X Y).2 g fun f => (StateSum.sphericalTrace_eq_zero_iff k (f ≫ g)).1
        (LinearMap.congr_fun hg f)
    exact (LinearMap.IsPerfPair.of_injective hl hr).bijective_left
  exact StateSum.dualDistrib_map_bijective _ _ (hb X Y) (hb Z W)

/-- In a non-degenerate category the functional of the positively oriented tetrahedron is the
partition function of the state sum model of the category, paired with the two dual states by the
trace pairing. -/
theorem tracePairing₂_pos (hC : IsNonDegenerate C) (a b c d e f : {X : C // IsSimpleObject k X})
    (α : d.1 ⊗ c.1 ⟶ e.1) (β : f.1 ⟶ d.1 ⊗ b.1) (γ : e.1 ⊗ a.1 ⟶ f.1) (δ : b.1 ⟶ c.1 ⊗ a.1) :
    StateSum.tracePairing₂ (StateSum.sphericalTrace k) e.1 (d.1 ⊗ c.1) f.1 (e.1 ⊗ a.1)
        ((StateSum.categoryModel k C).pos a b c d e f (β ⊗ₜ[k] δ)) (α ⊗ₜ[k] γ) =
      posTetrahedronForm k a.1 b.1 c.1 d.1 e.1 f.1 ((α ⊗ₜ β) ⊗ₜ (γ ⊗ₜ δ)) := by
  refine (LinearMap.congr_fun (apply_inverseOrZero
    (tracePairing₂_bijective k hC e.1 (d.1 ⊗ c.1) f.1 (e.1 ⊗ a.1))
    (StateSum.posForm (StateSum.sphericalTrace k) a.1 b.1 c.1 d.1 e.1 f.1 (β ⊗ₜ[k] δ))) _).trans ?_
  simp [posTetrahedronForm]

/-- In a non-degenerate category the functional of the negatively oriented tetrahedron is the
partition function of the state sum model of the category, paired with the two dual states by the
trace pairing. -/
theorem tracePairing₂_neg (hC : IsNonDegenerate C) (a b c d e f : {X : C // IsSimpleObject k X})
    (α : e.1 ⟶ d.1 ⊗ c.1) (β : d.1 ⊗ b.1 ⟶ f.1) (γ : f.1 ⟶ e.1 ⊗ a.1) (δ : c.1 ⊗ a.1 ⟶ b.1) :
    StateSum.tracePairing₂ (StateSum.sphericalTrace k) f.1 (d.1 ⊗ b.1) b.1 (c.1 ⊗ a.1)
        ((StateSum.categoryModel k C).neg a b c d e f (α ⊗ₜ[k] γ)) (β ⊗ₜ[k] δ) =
      negTetrahedronForm k a.1 b.1 c.1 d.1 e.1 f.1 ((α ⊗ₜ β) ⊗ₜ (γ ⊗ₜ δ)) := by
  refine (LinearMap.congr_fun (apply_inverseOrZero
    (tracePairing₂_bijective k hC f.1 (d.1 ⊗ b.1) b.1 (c.1 ⊗ a.1))
    (StateSum.negForm (StateSum.sphericalTrace k) a.1 b.1 c.1 d.1 e.1 f.1 (α ⊗ₜ[k] γ))) _).trans ?_
  simp [negTetrahedronForm]

/-- When the edge `(01)` carries the unit object and the faces `(012)` and `(013)` at it carry the
unit isomorphisms, the functional of the positive tetrahedron is the trace pairing of the states
of the other two faces. -/
theorem pos_unit {b d e : C} (α : d ⊗ b ⟶ e) (β : e ⟶ d ⊗ b) :
    posTetrahedronForm k (𝟙_ C) b b d e e ((α ⊗ₜ β) ⊗ₜ ((ρ_ e).hom ⊗ₜ (ρ_ b).inv)) =
      StateSum.sphericalTrace k e (β ≫ α) := by
  rw [pos_tmul]
  congr 2
  simp

/-- When the edge `(01)` carries the unit object and the faces `(012)` and `(013)` at it carry the
unit isomorphisms, the functional of the negative tetrahedron is the trace pairing of the states
of the other two faces. -/
theorem neg_unit {b d e : C} (α : e ⟶ d ⊗ b) (β : d ⊗ b ⟶ e) :
    negTetrahedronForm k (𝟙_ C) b b d e e ((α ⊗ₜ β) ⊗ₜ ((ρ_ e).inv ⊗ₜ (ρ_ b).hom)) =
      StateSum.sphericalTrace k e (α ≫ β) := by
  rw [neg_tmul]
  congr 1
  simp

end General

section Pointed

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] (χ : Bicharacter G k)
  [PivotalCategoryB (Pointed χ)] [IsAdditiveSpherical k (Pointed χ)]

/-- In the pointed category of an abelian group the functional of the positive tetrahedron is the
product of the scalars of the four morphisms and of the dimension of the label of `(03)`. -/
theorem pos_pointed {a b c d e f : Pointed χ} (α : d ⊗ c ⟶ e) (β : f ⟶ d ⊗ b) (γ : e ⊗ a ⟶ f)
    (δ : b ⟶ c ⊗ a) :
    posTetrahedronForm k a b c d e f ((α ⊗ₜ β) ⊗ₜ (γ ⊗ₜ δ)) =
      StateSum.sphericalTrace k f (𝟙 f) *
        (Pointed.scalar α * Pointed.scalar β * Pointed.scalar γ * Pointed.scalar δ) := by
  rw [pos_tmul, Pointed.sphericalTrace_eq_scalar_mul,
    Pointed.sphericalTrace_eq_scalar_mul]
  simp only [Pointed.scalar_comp, Pointed.scalar_whiskerLeft, Pointed.scalar_whiskerRight,
    Pointed.scalar_associator_inv, Pointed.scalar_id]
  ring

/-- In the pointed category of an abelian group the functional of the negative tetrahedron is the
product of the scalars of the four morphisms and of the dimension of the label of `(03)`. -/
theorem neg_pointed {a b c d e f : Pointed χ} (α : e ⟶ d ⊗ c) (β : d ⊗ b ⟶ f) (γ : f ⟶ e ⊗ a)
    (δ : c ⊗ a ⟶ b) :
    negTetrahedronForm k a b c d e f ((α ⊗ₜ β) ⊗ₜ (γ ⊗ₜ δ)) =
      StateSum.sphericalTrace k f (𝟙 f) *
        (Pointed.scalar α * Pointed.scalar β * Pointed.scalar γ * Pointed.scalar δ) := by
  rw [neg_tmul, Pointed.sphericalTrace_eq_scalar_mul,
    Pointed.sphericalTrace_eq_scalar_mul]
  simp only [Pointed.scalar_comp, Pointed.scalar_whiskerLeft, Pointed.scalar_whiskerRight,
    Pointed.scalar_associator_hom, Pointed.scalar_id]
  ring

end Pointed

section Sign

/-- The pivotal structure of the sign character on the pointed category of `ZMod 2` over `ℚ`, for
which the object of degree `1` has dimension `-1`. -/
@[reducible] noncomputable def signPivotal :
    PivotalCategoryB (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) :=
  Pointed.pivotalOfCharacter Pointed.signCharacter Pointed.signCharacter_add

attribute [local instance] signPivotal

/-- The pointed category of `ZMod 2` over `ℚ` with the pivotal structure of the sign character is
an additive spherical category. -/
theorem isAdditiveSpherical_sign :
    IsAdditiveSpherical ℚ (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) where
  toIsSpherical := Pointed.isSpherical_pivotalOfCharacter _ _ Pointed.signCharacter_mul_self
  algebraMap_bijective := Pointed.bijective_algebraMap_end _
  finite_hom := Pointed.finite_hom

attribute [local instance] isAdditiveSpherical_sign

/-- The object of degree `1` has dimension `-1`. -/
theorem sphericalTrace_id_sign :
    StateSum.sphericalTrace ℚ (⟨1⟩ : Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) (𝟙 _) =
      -1 := by
  rw [Pointed.sphericalTrace_eq_scalar_mul, Pointed.scalar_id, mul_one]
  change (((Pointed.signCharacter 1)⁻¹ : ℚˣ) : ℚ) = -1
  rw [Pointed.signCharacter_one]
  simp

/-- For the labels `a = b = c = 0` and `d = e = f = 1` of the sign character and morphisms of the
scalars `2`, `3`, `5`, `1` the functional of the positive tetrahedron has the value `-30`. -/
theorem pos_sign :
    posTetrahedronForm ℚ (⟨0⟩ : Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) ⟨0⟩ ⟨0⟩ ⟨1⟩ ⟨1⟩
        ⟨1⟩ ((Pointed.ofScalar 2 rfl ⊗ₜ Pointed.ofScalar 3 rfl) ⊗ₜ
          (Pointed.ofScalar 5 rfl ⊗ₜ Pointed.ofScalar 1 rfl)) = -30 := by
  rw [pos_pointed, sphericalTrace_id_sign]
  simp only [Pointed.scalar_ofScalar]
  norm_num

/-- For the labels `a = b = c = 0` and `d = e = f = 1` of the sign character and morphisms of the
scalars `2`, `3`, `5`, `1` the functional of the negative tetrahedron has the value `-30`. -/
theorem neg_sign :
    negTetrahedronForm ℚ (⟨0⟩ : Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) ⟨0⟩ ⟨0⟩ ⟨1⟩ ⟨1⟩
        ⟨1⟩ ((Pointed.ofScalar 2 rfl ⊗ₜ Pointed.ofScalar 3 rfl) ⊗ₜ
          (Pointed.ofScalar 5 rfl ⊗ₜ Pointed.ofScalar 1 rfl)) = -30 := by
  rw [neg_pointed, sphericalTrace_id_sign]
  simp only [Pointed.scalar_ofScalar]
  norm_num

end Sign

end TetrahedronFormSanity

end Published3
