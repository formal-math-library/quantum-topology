/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.TensorCat.SphericalQuantumDim
import Canon.TensorCat.Pivotal.Sanity
import Canon.TensorCat.Modular
import Canon.Lemmas.TensorCat.SphericalExamples
import Canon.Lemmas.TensorCat.TwistPivotalTrace
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the quantum dimension

The quantum dimension `CategoryTheory.PivotalCategoryB.quantumDim X` is tested as follows.

* The links: it is the dimension `CategoryTheory.PivotalCategoryB.dim X` of the object; its scalar
  is `CategoryTheory.PivotalCategoryB.scalarDim`; and for the spherical pivotal structure of a
  ribbon structure `θ` of a braided category it is the dimension `TensorCat.ribbonDim θ X` with
  respect to `θ`, with scalar `TensorCat.ribbonScalarDim`.
* The properties of the source, in a spherical category: an object and its dual have the same
  quantum dimension, the quantum dimension of a tensor product is the product of the quantum
  dimensions, and the quantum dimension is also the right trace of the identity.
* Further properties, in every pivotal category: the unit object has quantum dimension the
  identity, isomorphic objects have the same quantum dimension, the quantum dimension of the
  dual is the right trace of the identity, the quantum dimension is additive on direct sums,
  and the left trace of a multiple of the identity is that multiple of the quantum dimension.
* Values: the quantum dimension of a finite-dimensional vector space is its dimension, so that
  it is not the identity for a plane and vanishes for a plane in characteristic two; in the
  pointed category of a group with the pivotal structure of a character `κ`, the object of
  degree `g` has quantum dimension `(κ g)⁻¹`, which is `-1` in degree one for the sign character
  of `ℤ/2`, a spherical category.
* Outside spherical categories the side of the trace matters: for the character `n ↦ 2 ^ n` of
  `ℤ` the object of degree one has quantum dimension `1/2`, while the right trace of its
  identity is `2`.
-/

namespace CategoryTheory

namespace SphericalQuantumDimSanity

open MonoidalCategory TensorCat PivotalCategoryB

universe w v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- **The link.**  The quantum dimension is the dimension of the object in the pivotal
category. -/
theorem quantumDim_eq_dim (X : C) : quantumDim X = dim X :=
  rfl

/-- The unit object has quantum dimension the identity. -/
theorem quantumDim_unit : quantumDim (𝟙_ C) = 𝟙 (𝟙_ C) :=
  PivotalSanity.dim_unit

/-- Isomorphic objects have the same quantum dimension. -/
theorem quantumDim_eq_of_iso {X Y : C} (e : X ≅ Y) : quantumDim X = quantumDim Y :=
  PivotalSanity.dim_eq_of_iso e

/-- The quantum dimension of the dual of an object is the right trace of the identity of the
object. -/
theorem quantumDim_rightDual (X : C) : quantumDim (Xᘁ : C) = rightTrace (𝟙 X) :=
  PivotalSanity.dim_rightDual X

/-- An object and its double dual have the same quantum dimension. -/
theorem quantumDim_doubleDual (X : C) : quantumDim ((Xᘁ : C)ᘁ : C) = quantumDim X :=
  PivotalSanity.dim_doubleDual X

/-- In a spherical category the quantum dimension is also the right trace of the identity. -/
theorem quantumDim_eq_rightTrace_id [IsSpherical C] (X : C) :
    quantumDim X = rightTrace (𝟙 X) :=
  PivotalSanity.dim_eq_rightTrace_id X

/-- In a spherical category an object and its dual have the same quantum dimension. -/
theorem quantumDim_rightDual_of_isSpherical [IsSpherical C] (X : C) :
    quantumDim (Xᘁ : C) = quantumDim X :=
  PivotalSanity.dim_rightDual_of_isSpherical X

/-- In a spherical category the quantum dimension of a tensor product is the product, in the
endomorphisms of the unit object, of the quantum dimensions. -/
theorem quantumDim_tensor_of_isSpherical [IsSpherical C] (X Y : C) :
    quantumDim (X ⊗ Y) = quantumDim X ≫ quantumDim Y :=
  PivotalSanity.dim_tensor_of_isSpherical X Y

end General

section Additive

open Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [MonoidalPreadditive C]

/-- The quantum dimension is additive on direct sums. -/
theorem quantumDim_biprod [HasBinaryBiproducts C] (X Y : C) :
    quantumDim (X ⊞ Y) = quantumDim X + quantumDim Y :=
  PivotalSanity.dim_biprod X Y

/-- The left trace of a multiple of the identity of an object is that multiple of the quantum
dimension of the object. -/
theorem leftTrace_smul_id {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C] (c : k)
    (X : C) : leftTrace (c • 𝟙 X) = c • quantumDim X :=
  PivotalSanity.leftTrace_smul c (𝟙 X)

omit [MonoidalPreadditive C] in
/-- **The link with the scalar dimension.**  Over a field `k`, the scalar of the quantum
dimension is the dimension of the object as an element of `k`. -/
theorem endScalar_quantumDim (k : Type w) [Field k] [Linear k C] (X : C) :
    endScalar k (quantumDim X) = scalarDim k X :=
  rfl

end Additive

section Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- **The link with ribbon categories.**  For a ribbon structure `θ` of a braided category, the
quantum dimension of an object for the pivotal structure of `θ`, which is spherical, is the
dimension of the object with respect to `θ`. -/
theorem quantumDim_twistPivotal {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) (X : C) :
    @IsSpherical C _ _ _ (twistPivotal θ h.1) ∧
      @quantumDim C _ _ _ (twistPivotal θ h.1) X = ribbonDim θ X :=
  ⟨isSpherical_twistPivotal h, (h.ribbonTrace_eq_leftTrace_twistPivotal (𝟙 X)).symm⟩

/-- The same link for scalars: over a field `k`, the scalar of the quantum dimension for the
pivotal structure of a ribbon structure `θ` is the scalar dimension with respect to `θ`. -/
theorem endScalar_quantumDim_twistPivotal (k : Type w) [Field k] [Preadditive C] [Linear k C]
    {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) (X : C) :
    endScalar k (@quantumDim C _ _ _ (twistPivotal θ h.1) X) = ribbonScalarDim k θ X :=
  congrArg (endScalar k) (quantumDim_twistPivotal h X).2

end Ribbon

section Vec

variable {K : Type u} [Field K] [PivotalCategoryB (FGModuleCat.{u} K)]

/-- The quantum dimension of a finite-dimensional vector space is its dimension, as a scalar
endomorphism of the ground field. -/
theorem quantumDim_vec (V : FGModuleCat.{u} K) :
    quantumDim V = (Module.finrank K V : K) • 𝟙 (𝟙_ (FGModuleCat.{u} K)) :=
  PivotalSanity.dim_vec V

/-- The quantum dimension of the plane over `ℚ` is twice the identity, and not the identity:
the quantum dimension is not the same for all objects. -/
theorem quantumDim_vec_plane [PivotalCategoryB (FGModuleCat.{0} ℚ)] :
    quantumDim (FGModuleCat.of ℚ (Fin 2 → ℚ)) = (2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) ∧
      quantumDim (FGModuleCat.of ℚ (Fin 2 → ℚ)) ≠ 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) := by
  have h : quantumDim (FGModuleCat.of ℚ (Fin 2 → ℚ)) =
      (2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) := by
    rw [quantumDim_vec]
    simp
  refine ⟨h, fun h1 => ?_⟩
  have h2 := fgModuleCat_smul_id_unit_injective ℚ ((h.symm.trans h1).trans (one_smul ℚ _).symm)
  norm_num at h2

/-- A nonzero object can have quantum dimension zero: the plane in characteristic two. -/
theorem quantumDim_vec_plane_zmod_two [PivotalCategoryB (FGModuleCat.{0} (ZMod 2))] :
    quantumDim (FGModuleCat.of (ZMod 2) (Fin 2 → ZMod 2)) = 0 := by
  have h : Module.finrank (ZMod 2) (FGModuleCat.of (ZMod 2) (Fin 2 → ZMod 2)) = 2 := by
    simp
  rw [quantumDim_vec, h, show ((2 : ℕ) : ZMod 2) = 0 from by decide, zero_smul]

end Vec

section Pointed

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {c : Bicharacter G k}

/-- In the pointed category of the group `G` with the pivotal structure of a character `κ`, the
object of degree `g` has quantum dimension the scalar `(κ g)⁻¹`. -/
theorem scalar_quantumDim_pivotalOfCharacter (κ : G → kˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v)
    (x : Pointed c) :
    Pointed.scalar (@quantumDim _ _ _ _ (Pointed.pivotalOfCharacter κ hκ) x) =
      ↑(κ x.deg)⁻¹ := by
  unfold quantumDim
  rw [Pointed.scalar_leftTrace, Pointed.scalar_id, mul_one]

/-- A quantum dimension in a spherical category can be negative: for the sign character of
`ℤ/2`, whose pivotal structure is spherical, the object of degree one has quantum dimension
`-1`. -/
theorem scalar_quantumDim_sign_one :
    let P := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ (ZMod 2))
      Pointed.signCharacter Pointed.signCharacter_add
    @IsSpherical _ _ _ _ P ∧
      Pointed.scalar (@quantumDim _ _ _ _ P
        (⟨1⟩ : Pointed (Pointed.trivialBicharacter ℚ (ZMod 2)))) = -1 := by
  refine ⟨Pointed.isSpherical_pivotalOfCharacter _ _ Pointed.signCharacter_mul_self, ?_⟩
  rw [scalar_quantumDim_pivotalOfCharacter, Pointed.signCharacter_one]
  norm_num

/-- Outside spherical categories the side of the trace matters: for the character `n ↦ 2 ^ n` of
`ℤ` the object of degree one has quantum dimension `1/2`, and the right trace of its identity
is `2`. -/
theorem scalar_quantumDim_twoPow_one :
    let P := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ ℤ)
      Pointed.twoPowCharacter Pointed.twoPowCharacter_add
    Pointed.scalar (@quantumDim _ _ _ _ P (⟨1⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ))) =
        1 / 2 ∧
      Pointed.scalar (@rightTrace _ _ _ _ P (⟨1⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ))
        (𝟙 _)) = 2 := by
  refine ⟨?_, ?_⟩
  · rw [scalar_quantumDim_pivotalOfCharacter]
    simp [Pointed.twoPowCharacter]
  · rw [Pointed.scalar_rightTrace]
    simp [Pointed.twoPowCharacter]

end Pointed

end SphericalQuantumDimSanity

end CategoryTheory
