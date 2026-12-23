import Canon.RingTheory.HopfAlgebra.Integral.Fourier
import Mathlib.CategoryTheory.Limits.Types.Images
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Data.ZMod.Defs
import Canon.RingTheory.HopfAlgebra.Integral
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.Ideal.Quotient.Operations

universe v u

namespace CategoryTheory.FourierSanity

open MonoidalCategory Limits

section Abstract

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] [HasKernels C]

/-- A morphism `x : X → F` is a left integral iff it factors through `Int_l ↪ F`.
Catalogue: qt-def-object-of-left-integrals-intl. -/
theorem isLeftIntegral_iff_exists_lift {F : C} [HasLeftDual F] (m : F ⊗ F ⟶ F) (ε : F ⟶ 𝟙_ C)
    {X : C} (x : X ⟶ F) :
    IsLeftIntegral m ε x ↔ ∃ y : X ⟶ leftIntegralObject m ε, y ≫ leftIntegralObject.ι m ε = x := by
  have h1 : (tensorLeftHomEquiv X (ᘁF) F F).symm (x ≫ leftIntegralDefect m ε) =
      F ◁ x ≫ (m - ε ▷ F ≫ (λ_ F).hom) := by
    rw [leftIntegralDefect, tensorLeftHomEquiv_symm_naturality, Equiv.symm_apply_apply]
  have h0 : (tensorLeftHomEquiv X (ᘁF) F F).symm 0 = 0 := by
    simp [tensorLeftHomEquiv]
  have key : x ≫ leftIntegralDefect m ε = 0 ↔ IsLeftIntegral m ε x := by
    rw [← (tensorLeftHomEquiv X (ᘁF) F F).symm.injective.eq_iff, h1, h0, Preadditive.comp_sub,
      sub_eq_zero, whisker_exchange_assoc, leftUnitor_naturality, IsLeftIntegral]
  rw [← key]
  constructor
  · intro h
    exact ⟨kernel.lift _ x h, kernel.lift_ι _ _ _⟩
  · rintro ⟨y, rfl⟩
    rw [Category.assoc, leftIntegralObject.ι_comp_leftIntegralDefect, Limits.comp_zero]

/-- For the trivial Hopf object `𝟙` (multiplication `λ_𝟙`, counit `id`) every morphism is a left
integral, so `Int_l ↪ 𝟙` is an isomorphism.
Catalogue: qt-def-object-of-left-integrals-intl. -/
theorem isIso_leftIntegralObject_ι_unit [HasLeftDual (𝟙_ C)] :
    IsIso (leftIntegralObject.ι (λ_ (𝟙_ C)).hom (𝟙 (𝟙_ C))) :=
  kernel.ι_of_zero (by simp [leftIntegralDefect, tensorLeftHomEquiv])

end Abstract

section Fourier

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- If `P` is idempotent and commutes with `S_-(α)`, the quantum Fourier transform is the
restriction of `S_-(α)` to `Im P`: `S ≫ (Im P ↪ F) = (Im P ↪ F) ≫ S_-(α)`.
Catalogue: qt-def-quantum-fourier-transform. -/
theorem quantumFourierTransform_comp_ι [HasEqualizers C] {F : C} (ε : F ⟶ 𝟙_ C)
    (Ω : F ⊗ F ≅ F ⊗ F) (α : 𝟙_ C ⟶ F) [HasImage (fourierProjection ε Ω α)]
    (hP : fourierProjection ε Ω α ≫ fourierProjection ε Ω α = fourierProjection ε Ω α)
    (hS : fourierProjection ε Ω α ≫ sTransformMinus ε Ω α =
      sTransformMinus ε Ω α ≫ fourierProjection ε Ω α) :
    quantumFourierTransform ε Ω α ≫ image.ι (fourierProjection ε Ω α) =
      image.ι (fourierProjection ε Ω α) ≫ sTransformMinus ε Ω α := by
  have hι : image.ι (fourierProjection ε Ω α) ≫ fourierProjection ε Ω α =
      image.ι (fourierProjection ε Ω α) := by
    rw [← cancel_epi (factorThruImage (fourierProjection ε Ω α)), image.fac_assoc, image.fac, hP]
  simp only [quantumFourierTransform, Category.assoc, image.fac]
  rw [← hS, ← Category.assoc, hι]

/-- On `𝟙` with `ε = 𝟙` and `Ω = id`, each half transform is the scalar `a`, so `P = a ≫ a`.
Catalogue: qt-not-the-projection-p. -/
theorem fourierProjection_unit (a : 𝟙_ C ⟶ 𝟙_ C) :
    fourierProjection (𝟙 (𝟙_ C)) (Iso.refl _) a = a ≫ a := by
  simp [fourierProjection, sTransformMinus, sTransformPlus]
  simp only [unitors_equal, Iso.inv_hom_id_assoc]

end Fourier

section FourierPreadditive

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

/-- `P` vanishes when the lift `α` is zero.
Catalogue: qt-not-the-projection-p. -/
theorem fourierProjection_zero_lift {F : C} (ε : F ⟶ 𝟙_ C) (Ω : F ⊗ F ≅ F ⊗ F) :
    fourierProjection ε Ω 0 = 0 := by
  simp [fourierProjection, sTransformMinus, sTransformPlus]

/-- The quantum Fourier transform vanishes when the lift `α` is zero.
Catalogue: qt-def-quantum-fourier-transform. -/
theorem quantumFourierTransform_zero_lift {F : C} (ε : F ⟶ 𝟙_ C) (Ω : F ⊗ F ≅ F ⊗ F)
    [HasImage (fourierProjection ε Ω 0)] :
    quantumFourierTransform ε Ω 0 = 0 := by
  simp [quantumFourierTransform, sTransformMinus]

end FourierPreadditive

section Toy

/-- The group `ℤ/3`, as an object of `Type`. -/
abbrev Z3 : Type := ZMod 3

/-- The unique map `ℤ/3 → 𝟙` (the counit in `Type`). -/
def toyCounit : Z3 ⟶ 𝟙_ (Type) := TypeCat.ofHom fun _ => PUnit.unit

/-- The shear `Ω (x, y) = (x, y + x)` of `ℤ/3 × ℤ/3`, with inverse `(x, y) ↦ (x, y - x)`. -/
def toyShear : (Z3 ⊗ Z3 : Type) ≅ Z3 ⊗ Z3 :=
  Equiv.toIso
    { toFun := fun p : Z3 × Z3 => (p.1, p.2 + p.1)
      invFun := fun p : Z3 × Z3 => (p.1, p.2 - p.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }

/-- The point `1 : 𝟙 → ℤ/3`. -/
def toyPoint : 𝟙_ (Type) ⟶ Z3 := TypeCat.ofHom fun _ => 1

/-- The projection `P` of the toy. -/
abbrev toyP : Z3 ⟶ Z3 := fourierProjection toyCounit toyShear toyPoint

/-- In the toy, `P = S_+(1) S_-(1)` is `x ↦ 1 - (1 + x) = -x` (not `P₂ : x ↦ 2 - x`).
Catalogue: qt-not-the-projection-p. -/
theorem fourierProjection_toy (x : Z3) : toyP x = -x := by
  change (1 : Z3) - (1 + x) = -x
  ring

/-- In the toy, `P 1 = 2`: `P` fixes no nonzero point (`P₂ 1 = 1`, `S_-(1)² 1 = 0`).
Catalogue: qt-not-the-projection-p. -/
theorem fourierProjection_toy_one : toyP 1 = 2 := by
  rw [fourierProjection_toy]
  decide

/-- In the toy, the quantum Fourier transform sends the class of `P y` to that of `P (1 + P y)`:
`ι (S (P y)) = y - 1` (the compression of `S_+(1)` would give `-y - 1`).
Catalogue: qt-def-quantum-fourier-transform. -/
theorem quantumFourierTransform_toy (y : Z3) :
    image.ι toyP (quantumFourierTransform toyCounit toyShear toyPoint (factorThruImage toyP y)) =
      y - 1 := by
  have h (z : Z3) : image.ι toyP (factorThruImage toyP z) = toyP z :=
    ConcreteCategory.congr_hom (image.fac toyP) z
  change image.ι toyP (factorThruImage toyP
    (sTransformMinus toyCounit toyShear toyPoint (image.ι toyP (factorThruImage toyP y)))) = y - 1
  rw [h, h, fourierProjection_toy, fourierProjection_toy]
  change -(1 + -y) = y - 1
  ring

/-- In the toy, the quantum Fourier transform at the class of `P 1 = 2` is the class of `0`.
Catalogue: qt-def-quantum-fourier-transform. -/
theorem quantumFourierTransform_toy_one :
    image.ι toyP (quantumFourierTransform toyCounit toyShear toyPoint (factorThruImage toyP 1)) =
      0 := by
  rw [quantumFourierTransform_toy]
  decide

/-- `0 : 𝟙 → ℤ/3` is a left integral of the multiplicative monoid `ℤ/3`: `h · 0 = 0`.
Catalogue: qt-def-object-of-left-integrals-intl. -/
theorem isLeftIntegral_zero_toy :
    IsLeftIntegral (TypeCat.ofHom fun p : Z3 × Z3 => p.1 * p.2) toyCounit
      (TypeCat.ofHom fun _ : PUnit.{1} => (0 : Z3)) := by
  ext p
  change p.1 * 0 = 0
  exact mul_zero _

/-- `1 : 𝟙 → ℤ/3` is not a left integral of the multiplicative monoid `ℤ/3`: `2 · 1 ≠ 1`.
Catalogue: qt-def-object-of-left-integrals-intl. -/
theorem not_isLeftIntegral_one_toy :
    ¬ IsLeftIntegral (TypeCat.ofHom fun p : Z3 × Z3 => p.1 * p.2) toyCounit
      (TypeCat.ofHom fun _ : PUnit.{1} => (1 : Z3)) := by
  intro h
  have h' : (2 : Z3) * 1 = 1 := ConcreteCategory.congr_hom h
    (((2 : Z3), PUnit.unit) : Z3 × PUnit.{1})
  exact absurd h' (by decide)

/-- For the right-projection multiplication `(a, b) ↦ b`, the point `1` is a left integral
(`h · 1 = 1`) although it is not a right one (`1 · h = h`): the side is not symmetric.
Catalogue: qt-def-object-of-left-integrals-intl. -/
theorem isLeftIntegral_rightProjection_toy :
    IsLeftIntegral (TypeCat.ofHom fun p : Z3 × Z3 => p.2) toyCounit
      (TypeCat.ofHom fun _ : PUnit.{1} => (1 : Z3)) := by
  ext p
  rfl

end Toy

section Agreement

/-- Agreement of Habiro's residue projection `π : O_p → O_p / P_p` with `Ideal.Quotient.mk`: the
quotient map by an ideal `P` is surjective with kernel exactly `P`.
Catalogue: qt-not-residue-field-projection. -/
theorem residueProjection_agreement {O : Type*} [CommRing O] (P : Ideal O) :
    Function.Surjective (Ideal.Quotient.mk P) ∧ RingHom.ker (Ideal.Quotient.mk P) = P :=
  ⟨Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩

end Agreement

end CategoryTheory.FourierSanity
