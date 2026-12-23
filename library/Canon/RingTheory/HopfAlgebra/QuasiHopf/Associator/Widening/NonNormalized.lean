import Canon.RingTheory.HopfAlgebra.QuasiHopf.Associator
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.Algebra.Category.FGModuleCat.Colimits

noncomputable section

open CategoryTheory MonoidalCategory

namespace AssociatorWideningNonNormalized

/-- The sign representation of `ℤˣ = {±1}` on `ℚ`: `u` acts by the scalar `u`. -/
def sgnRep : Action (FGModuleCat.{0} ℚ) ℤˣ where
  V := 𝟙_ (FGModuleCat.{0} ℚ)
  ρ :=
    { toFun := fun u => ((u : ℤ) : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))
      map_one' := by
        rw [Units.val_one, Int.cast_one, one_smul]
        rfl
      map_mul' := fun u v => by
        change _ = (((v : ℤ) : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) ≫
          (((u : ℤ) : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)))
        rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, Units.val_mul,
          Int.cast_mul, mul_comm] }

/-- The forgetful functor on representations of `ℤˣ` over `ℚ`, `F(1) = k`, with the twisted
`J_{X,Y} = ρ_X(-1) ⊗ id_{F Y}`. -/
def signTwistFiber : QuasiFiberFunctor ℚ (Action (FGModuleCat.{0} ℚ) ℤˣ) where
  toFunctor := Action.forget _ _
  unitIso := Iso.refl _
  tensorIso := NatIso.ofComponents (fun XY => whiskerRightIso (XY.1.ρAut (-1)) XY.2.V) (by
    rintro ⟨X, Y⟩ ⟨X', Y'⟩ ⟨f, g⟩
    change (f.hom ⊗ₘ g.hom) ≫ X'.ρ (-1) ▷ Y'.V = X.ρ (-1) ▷ Y.V ≫ (f.hom ⊗ₘ g.hom)
    rw [MonoidalCategory.tensorHom_comp_whiskerRight,
      MonoidalCategory.whiskerRight_comp_tensorHom, f.comm])

/-- The action of `-1`, `a_X = ρ_X(-1)`, as an element of `End(F)`. -/
def signAction : End signTwistFiber.toFunctor where
  app X := X.ρ (-1)
  naturality _ _ f := (f.comm (-1)).symm

/-- The source's assumption fails of the instance: `(F, J)` is not normalized, since
`J_{sign,1} = ρ_sign(-1) ⊗ id = -1` while normalization asks the right unitor, `id`. -/
theorem not_isNormalized : ¬ signTwistFiber.IsNormalized := by
  intro h
  have h1 := h.2 sgnRep
  rw [show signTwistFiber.toFunctor.map (ρ_ sgnRep).inv = (ρ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv from
    Action.rightUnitor_inv_hom _] at h1
  change ((((-1 : ℤˣ) : ℤ) : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) ▷ 𝟙_ (FGModuleCat.{0} ℚ) =
    𝟙_ (FGModuleCat.{0} ℚ) ◁ 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) ≫ (ρ_ (𝟙_ (FGModuleCat.{0} ℚ))).hom ≫
      (ρ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv at h1
  rw [MonoidalLinear.smul_whiskerRight, MonoidalCategory.id_whiskerRight,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id] at h1
  have h2 := congrArg (fun f : (𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ (FGModuleCat.{0} ℚ) ⟶
      𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ (FGModuleCat.{0} ℚ)) => TensorProduct.lid ℚ ℚ
    (((forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).map f).hom
      ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)))) h1
  simp only [Functor.map_smul, ModuleCat.hom_smul, LinearMap.smul_apply] at h2
  change TensorProduct.lid ℚ ℚ ((((-1 : ℤˣ) : ℤ) : ℚ) • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) =
    TensorProduct.lid ℚ ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) at h2
  norm_num [TensorProduct.lid_tmul] at h2

/-- `associator` at the instance: `Φ_{sign,1,1} = -1`, where every fiber functor gives `id`. -/
theorem associator_app :
    signTwistFiber.associator.hom.app (sgnRep, 𝟙_ _, 𝟙_ _) = (-1 : ℚ) • 𝟙 _ := by
  simp only [QuasiFiberFunctor.associator, NatIso.ofComponents_hom_app, Iso.trans_hom,
    Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.app_hom, Iso.app_inv,
    Functor.mapIso_hom]
  rw [show signTwistFiber.toFunctor.map (α_ sgnRep (𝟙_ (Action (FGModuleCat.{0} ℚ) ℤˣ))
      (𝟙_ (Action (FGModuleCat.{0} ℚ) ℤˣ))).hom =
      (α_ (𝟙_ (FGModuleCat.{0} ℚ)) (𝟙_ (FGModuleCat.{0} ℚ)) (𝟙_ (FGModuleCat.{0} ℚ))).hom from
    Action.associator_hom_hom _ _ _]
  change (α_ (𝟙_ (FGModuleCat.{0} ℚ)) (𝟙_ (FGModuleCat.{0} ℚ)) (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫
      (((((-1 : ℤˣ) : ℤ) : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) ▷ 𝟙_ (FGModuleCat.{0} ℚ)) ▷
        𝟙_ (FGModuleCat.{0} ℚ) ≫
      (((((-1 : ℤˣ) : ℤ) : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) ⊗ₘ 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) ▷
        𝟙_ (FGModuleCat.{0} ℚ) ≫
      (α_ (𝟙_ (FGModuleCat.{0} ℚ)) (𝟙_ (FGModuleCat.{0} ℚ)) (𝟙_ (FGModuleCat.{0} ℚ))).hom ≫
      (((((-1 : ℤˣ)⁻¹ : ℤˣ) : ℤ) : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) ▷
        (𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ (FGModuleCat.{0} ℚ) : FGModuleCat.{0} ℚ) ≫
      𝟙_ (FGModuleCat.{0} ℚ) ◁ (𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) ▷ 𝟙_ (FGModuleCat.{0} ℚ)) =
    (-1 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ) ⊗ (𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ (FGModuleCat.{0} ℚ) :
      FGModuleCat.{0} ℚ) : FGModuleCat.{0} ℚ)
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalCategory.id_whiskerRight,
    MonoidalCategory.tensorHom_id, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Category.comp_id, Iso.inv_hom_id, smul_smul,
    Int.units_inv_eq_self, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  norm_num

/-- `endComul` at the instance: `Δ̂(ρ(-1))_{sign,1} = -1`. -/
theorem endComul_app :
    (signTwistFiber.endComul signAction).app (sgnRep, 𝟙_ _) = (-1 : ℚ) • 𝟙 _ := by
  change (((((-1 : ℤˣ) : ℤ) : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) ▷ 𝟙_ (FGModuleCat.{0} ℚ)) ≫
    ((((-1 : ℤˣ) : ℤ) : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) ⊗ₘ 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) ≫
    ((((((-1 : ℤˣ)⁻¹ : ℤˣ) : ℤ) : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) ▷ 𝟙_ (FGModuleCat.{0} ℚ)) =
    (-1 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ (FGModuleCat.{0} ℚ) : FGModuleCat.{0} ℚ)
  simp only [MonoidalCategory.tensorHom_id, MonoidalLinear.smul_whiskerRight,
    MonoidalCategory.id_whiskerRight, Linear.comp_smul, Category.comp_id, smul_smul,
    Int.units_inv_eq_self, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  norm_num

/-- `endCounit` at the instance: `ε(ρ(-1) + 2) = 1 + 2 = 3`, read on `F(1) = k`. -/
theorem endCounit_app : signTwistFiber.endCounit (signAction + 2) = 3 := by
  have h : signTwistFiber.endCounit signAction = 1 := rfl
  rw [map_add, h, map_ofNat]
  norm_num

end AssociatorWideningNonNormalized
