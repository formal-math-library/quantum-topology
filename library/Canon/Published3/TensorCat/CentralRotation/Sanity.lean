/-
Tests for the rotation of morphisms around an object of the Drinfeld centre.
-/
import Canon.Lemmas.FrobeniusSchur.PointedThirteen
import Canon.Published3.TensorCat.CentralRotation
import Canon.Published3.TensorCat.Rotation

/-!
# Tests for `Published3.centralRotate`, `centralRotateBack` and `centralRotation`

In the pointed category of `ℤ/12` over the field with thirteen elements every rotation is a scalar,
the inverse of the product of the pivotal scalar and the scalar of the half-braiding.  The two
rotations are inverse to each other.  Around the unit object of the centre the first is the rotation
of the morphisms from the unit object.  It is natural, and it takes a morphism with a single factor
to its composite with the inverse twist.  The operator is the rotation of the first factor followed
by the reassociation of the tensor power, its powers have the generalized Frobenius–Schur indicators
as traces, and as many rotations as there are factors compose with the inverse twist.
-/

namespace Published3.CentralRotationSanity

universe w v u

open CategoryTheory MonoidalCategory FrobeniusSchur TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

section Values

open Pointed

section

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}
  [PivotalCategoryB (Pointed b)] (χ : G → Rˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v) (g : G)
  {x y : Pointed b}

/-- Value. In a pointed category the rotation of a factor `x` around the object of degree `g` with
the half-braidings `χ` multiplies scalars by the inverse of the pivotal scalar of `x` and of `χ`. -/
theorem scalar_centralRotate_centerObj (f : (Pointed.centerObj (b := b) g χ hχ).1 ⟶ x ⊗ y) :
    scalar (centralRotate (Pointed.centerObj g χ hχ) f) =
      scalar (pivotalIso x).inv * ↑(χ x.deg)⁻¹ * scalar f := by
  simp [centralRotate, rightCoevaluation]
  ring

/-- Value. In a pointed category the inverse rotation multiplies scalars by the pivotal scalar of
`x` and by `χ`. -/
theorem scalar_centralRotateBack_centerObj (f : (Pointed.centerObj (b := b) g χ hχ).1 ⟶ y ⊗ x) :
    scalar (centralRotateBack (Pointed.centerObj g χ hχ) f) =
      scalar (pivotalIso x).hom * χ x.deg * scalar f := by
  simp [centralRotateBack, rightEvaluation]
  ring

end

attribute [local instance] Thirteen.fact_prime Thirteen.pivotal

/-- Value. In the pointed category of `ℤ/12` over `ℤ/13`, with pivotal scalars `3^x`, the rotation
of a factor of degree `x` around the central object of degree `g` with the half-braidings `2^x`
multiplies the scalar of a morphism by the inverse of `3^x 2^x`. -/
theorem scalar_centralRotate (g x y : ZMod 12)
    (f : (Thirteen.centerObj g).1 ⟶ Thirteen.obj x ⊗ Thirteen.obj y) :
    scalar (centralRotate (Thirteen.centerObj g) f) =
      ((Thirteen.pivotalCharacter x * Thirteen.character x)⁻¹ : (ZMod 13)ˣ) * scalar f := by
  refine (scalar_centralRotate_centerObj Thirteen.character Thirteen.character_add g f).trans ?_
  rw [mul_inv, Units.val_mul]
  rfl

/-- Value. In the same category the inverse rotation multiplies the scalar of a morphism by
`3^x 2^x`. -/
theorem scalar_centralRotateBack (g x y : ZMod 12)
    (f : (Thirteen.centerObj g).1 ⟶ Thirteen.obj y ⊗ Thirteen.obj x) :
    scalar (centralRotateBack (Thirteen.centerObj g) f) =
      (Thirteen.pivotalCharacter x * Thirteen.character x : (ZMod 13)ˣ) * scalar f := by
  refine (scalar_centralRotateBack_centerObj Thirteen.character Thirteen.character_add g f).trans ?_
  rw [Units.val_mul]
  rfl

/-- Value. In the same category the rotation operator of a tensor power of the object of degree `x`
multiplies scalars by the inverse of `3^x 2^x`. -/
theorem scalar_centralRotation (g x : ZMod 12) (n : ℕ)
    (f : (Thirteen.centerObj g).1 ⟶ BraidRep.tensorPow (Thirteen.obj x) (n + 1)) :
    scalar ((centralRotation (ZMod 13) (Thirteen.centerObj g) (Thirteen.obj x) n).val f) =
      ((Thirteen.pivotalCharacter x * Thirteen.character x)⁻¹ : (ZMod 13)ˣ) * scalar f := by
  refine (genIndicator.scalar_rotate_centerObj Thirteen.character Thirteen.character_add g
    (Thirteen.obj x) (n + 1) f).trans ?_
  rw [mul_inv, Units.val_mul]
  rfl

end Values

section Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The rotation is the bijection `HalfBraiding.rotateEquiv` for the two-sided dual of the pivotal
structure. -/
theorem centralRotate_eq (X : Center C) {V W : C} (f : X.1 ⟶ V ⊗ W) :
    centralRotate X f = @HalfBraiding.rotateEquiv C _ _ X.1 X.2 V (Vᘁ : C) W _
      (PivotalCategoryB.leftDualPairing V) f := by
  rw [HalfBraiding.rotateEquiv_apply, PivotalCategoryB.leftDualPairing_coevaluation]
  rfl

/-- The inverse rotation is the inverse of the same bijection. -/
theorem centralRotateBack_eq (X : Center C) {V W : C} (f : X.1 ⟶ W ⊗ V) :
    centralRotateBack X f = (@HalfBraiding.rotateEquiv C _ _ X.1 X.2 V (Vᘁ : C) W _
      (PivotalCategoryB.leftDualPairing V)).symm f := by
  rw [HalfBraiding.rotateEquiv_symm_apply, PivotalCategoryB.leftDualPairing_evaluation]
  rfl

/-- Property. The inverse rotation undoes the rotation. -/
theorem centralRotateBack_centralRotate (X : Center C) {V W : C} (f : X.1 ⟶ V ⊗ W) :
    centralRotateBack X (centralRotate X f) = f := by
  rw [centralRotateBack_eq, centralRotate_eq, Equiv.symm_apply_apply]

/-- Property. The rotation undoes the inverse rotation. -/
theorem centralRotate_centralRotateBack (X : Center C) {V W : C} (g : X.1 ⟶ W ⊗ V) :
    centralRotate X (centralRotateBack X g) = g := by
  rw [centralRotateBack_eq, centralRotate_eq, Equiv.apply_symm_apply]

/-- Around the unit object of the centre it is the rotation of the morphisms from the unit
object. -/
theorem centralRotate_unit {V W : C} (f : 𝟙_ C ⟶ V ⊗ W) :
    centralRotate (𝟙_ (Center C)) f = rotateHom f := by
  have hβ : ((𝟙_ (Center C)).2.β V).inv = (ρ_ V).hom ≫ (λ_ V).inv := by
    rw [Center.tensorUnit_β]; rfl
  unfold centralRotate rotateHom FrobeniusSchur.rotate rightCoevaluation
  rw [hβ]
  change (λ_ (𝟙_ C)).inv ≫ _ ▷ 𝟙_ C ≫ (α_ (Vᘁ : C) V (𝟙_ C)).hom ≫ _ = _
  monoidal

/-- Property. The rotation is natural in the object of the centre. -/
theorem centralRotate_comp {X Y : Center C} (φ : Y ⟶ X) {V W : C} (f : X.1 ⟶ V ⊗ W) :
    centralRotate Y (φ.f ≫ f) = φ.f ≫ centralRotate X f := by
  have h : (Y.2.β V).inv ≫ φ.f ▷ V = V ◁ φ.f ≫ (X.2.β V).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, φ.comm]
  unfold centralRotate
  calc
    _ = 𝟙 _ ⊗≫ rightCoevaluation V ▷ Y.1 ⊗≫ (Vᘁ : C) ◁ ((Y.2.β V).inv ≫ φ.f ▷ V) ⊗≫
          (Vᘁ : C) ◁ f ▷ V ⊗≫ ε_ V (Vᘁ : C) ▷ (W ⊗ V) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (rightCoevaluation V ▷ Y.1 ≫ ((Vᘁ : C) ⊗ V) ◁ φ.f) ⊗≫ (Vᘁ : C) ◁ (X.2.β V).inv ⊗≫
          (Vᘁ : C) ◁ f ▷ V ⊗≫ ε_ V (Vᘁ : C) ▷ (W ⊗ V) ⊗≫ 𝟙 _ := by
      rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ φ.f ≫ rightCoevaluation V ▷ X.1) ⊗≫ (Vᘁ : C) ◁ (X.2.β V).inv ⊗≫
          (Vᘁ : C) ◁ f ▷ V ⊗≫ ε_ V (Vᘁ : C) ▷ (W ⊗ V) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

/-- Property. The rotation is natural in the factor that stays. -/
theorem centralRotate_comp_whiskerLeft (X : Center C) {V W W' : C} (f : X.1 ⟶ V ⊗ W) (b : W ⟶ W') :
    centralRotate X (f ≫ V ◁ b) = centralRotate X f ≫ b ▷ V := by
  unfold centralRotate
  calc
    _ = 𝟙 _ ⊗≫ rightCoevaluation V ▷ X.1 ⊗≫ (Vᘁ : C) ◁ ((X.2.β V).inv ≫ f ▷ V) ⊗≫
          (((Vᘁ : C) ⊗ V) ◁ b ≫ ε_ V (Vᘁ : C) ▷ W') ▷ V ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ rightCoevaluation V ▷ X.1 ⊗≫ (Vᘁ : C) ◁ ((X.2.β V).inv ≫ f ▷ V) ⊗≫
          (ε_ V (Vᘁ : C) ▷ W ≫ 𝟙_ C ◁ b) ▷ V ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

/-- Property. The rotation is natural in the factor that moves. -/
theorem centralRotate_comp_whiskerRight (X : Center C) {V V' W : C} (f : X.1 ⟶ V ⊗ W) (a : V ⟶ V') :
    centralRotate X (f ≫ a ▷ W) = centralRotate X f ≫ W ◁ a := by
  have h1 : (V'ᘁ : C) ◁ a ≫ ε_ V' (V'ᘁ : C) = (aᘁ) ▷ V ≫ ε_ V (Vᘁ : C) :=
    (rightAdjointMate_comp_evaluation a).symm
  have h0 : (pivotalIso V).inv ≫ a = (aᘁᘁ) ≫ (pivotalIso V').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, pivotalIso_naturality]
  have h2 : rightCoevaluation V' ≫ (aᘁ) ▷ V' = rightCoevaluation V ≫ (Vᘁ : C) ◁ a := by
    rw [rightCoevaluation, rightCoevaluation, Category.assoc, whisker_exchange, Category.assoc,
      ← whiskerLeft_comp, h0, whiskerLeft_comp, ← Category.assoc, ← Category.assoc,
      coevaluation_comp_rightAdjointMate]
  have h3 : a ▷ X.1 ≫ (X.2.β V').inv = (X.2.β V).inv ≫ X.1 ◁ a := by
    rw [Iso.comp_inv_eq, Category.assoc, X.2.naturality a, Iso.inv_hom_id_assoc]
  unfold centralRotate
  calc
    _ = 𝟙 _ ⊗≫ rightCoevaluation V' ▷ X.1 ⊗≫ (V'ᘁ : C) ◁ ((X.2.β V').inv ≫ f ▷ V') ⊗≫
          ((V'ᘁ : C) ◁ a ≫ ε_ V' (V'ᘁ : C)) ▷ (W ⊗ V') ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ rightCoevaluation V' ▷ X.1 ⊗≫ ((V'ᘁ : C) ◁ ((X.2.β V').inv ≫ f ▷ V') ≫
          (aᘁ) ▷ ((V ⊗ W) ⊗ V')) ⊗≫ ε_ V (Vᘁ : C) ▷ (W ⊗ V') ⊗≫ 𝟙 _ := by
      rw [h1]; monoidal
    _ = 𝟙 _ ⊗≫ (rightCoevaluation V' ≫ (aᘁ) ▷ V') ▷ X.1 ⊗≫ (Vᘁ : C) ◁ ((X.2.β V').inv ≫ f ▷ V') ⊗≫
          ε_ V (Vᘁ : C) ▷ (W ⊗ V') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ rightCoevaluation V ▷ X.1 ⊗≫ (Vᘁ : C) ◁ (a ▷ X.1 ≫ (X.2.β V').inv) ⊗≫
          (Vᘁ : C) ◁ f ▷ V' ⊗≫ ε_ V (Vᘁ : C) ▷ (W ⊗ V') ⊗≫ 𝟙 _ := by
      rw [h2]; monoidal
    _ = 𝟙 _ ⊗≫ rightCoevaluation V ▷ X.1 ⊗≫ (Vᘁ : C) ◁ (X.2.β V).inv ⊗≫
          (Vᘁ : C) ◁ (X.1 ◁ a ≫ f ▷ V') ⊗≫ ε_ V (Vᘁ : C) ▷ (W ⊗ V') ⊗≫ 𝟙 _ := by
      rw [h3]; monoidal
    _ = 𝟙 _ ⊗≫ rightCoevaluation V ▷ X.1 ⊗≫ (Vᘁ : C) ◁ (X.2.β V).inv ⊗≫
          (Vᘁ : C) ◁ f ▷ V ⊗≫ (((Vᘁ : C) ⊗ V) ◁ W ◁ a ≫ ε_ V (Vᘁ : C) ▷ (W ⊗ V')) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ rightCoevaluation V ▷ X.1 ⊗≫ (Vᘁ : C) ◁ (X.2.β V).inv ⊗≫
          (Vᘁ : C) ◁ f ▷ V ⊗≫ (ε_ V (Vᘁ : C) ▷ (W ⊗ V) ≫ 𝟙_ C ◁ W ◁ a) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

end Pivotal

section Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]

/-- Property. When there is only one factor, its rotation is the inverse of the twist of `X` in the
Drinfeld centre followed by the morphism. -/
theorem centralRotate_comp_rightUnitor (X : DrinfeldCenter C) {V : C}
    (f : (DrinfeldCenter.forget C).obj X ⟶ V) :
    centralRotate (W := 𝟙_ C) (show Center C from X) (f ≫ (ρ_ V).inv) =
      (DrinfeldCenter.forget C).map ((pivotalTwist (DrinfeldCenter C)
        pivotalIso pivotalIso_naturality).inv.app X) ≫ f ≫ (λ_ V).inv := by
  rw [centralRotate_eq, DrinfeldCenter.forget_map_pivotalTwist_inv_app]
  exact @HalfBraiding.rotateEquiv_unit C _ _ ((DrinfeldCenter.forget C).obj X)
    (show Center C from X).2 (((DrinfeldCenter.forget C).obj X)ᘁ : C) V (Vᘁ : C) _
    (PivotalCategoryB.leftDualPairing _) _ (PivotalCategoryB.leftDualPairing V) f
    (PivotalCategoryB.matesAgree _)

end Twist

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The rotation operator rotates the first factor of the tensor power around `X` and brackets the
result again as a tensor power. -/
theorem centralRotation_apply [RightRigidCategory C] [PivotalCategoryB C] (X : Center C) (V : C)
    (n : ℕ) (f : X.1 ⟶ V ⊗ BraidRep.tensorPow V n) :
    (centralRotation k X V n).val f = centralRotate X f ≫ (tensorPowShift V n).hom := by
  rw [centralRotate_eq]
  exact genIndicator.rotate_succ X V n f

/-- For the unit object of the centre the rotation operator is that of the morphisms from the unit
object to the tensor power. -/
theorem centralRotation_unit [RightRigidCategory C] [PivotalCategoryB C] (V : C) (n : ℕ) :
    (centralRotation k (𝟙_ (Center C)) V n).val = tensorPowerRotation k V (n + 1) :=
  genIndicator.rotation_unit_succ k V n

/-- Property of the source. The traces of the powers of the rotation operator are the generalized
Frobenius–Schur indicators. -/
theorem trace_centralRotation_zpow [RightRigidCategory C] [PivotalCategoryB C] (X : Center C)
    (V : C) (n : ℕ) (l : ℤ) :
    LinearMap.trace k _ (centralRotation k X V n ^ l).val =
      genIndicator k X V ((n + 1 : ℕ) : ℤ) l := by
  refine congrArg (LinearMap.trace k (X.1 ⟶ BraidRep.tensorPow V (n + 1))) ?_
  obtain ⟨m, rfl | rfl⟩ := l.eq_nat_or_neg
  · rw [zpow_natCast, Units.val_pow_eq_pow_val]
    exact (genIndicator.rotationPow_natCast k X V (n + 1) m).symm
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    exact (genIndicator.rotationPow_neg_natCast k X V (n + 1) m).symm

/-- Property of the source. As many rotations as there are tensor factors compose with the inverse
of the twist of `X` in the Drinfeld centre. -/
theorem centralRotation_pow [RigidCategory C] [PivotalCategoryB C] (X : DrinfeldCenter C) (V : C)
    (n : ℕ) :
    (centralRotation k (show Center C from X) V n ^ (n + 1)).val =
      Linear.leftComp k (BraidRep.tensorPow V (n + 1)) ((DrinfeldCenter.forget C).map
        ((pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app X)) :=
  (Units.val_pow_eq_pow_val _ _).trans (genIndicator.rotation_pow_self k X V (n + 1))

end Linear

end Published3.CentralRotationSanity
