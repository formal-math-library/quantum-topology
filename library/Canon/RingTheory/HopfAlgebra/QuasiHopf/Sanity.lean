import Canon.RingTheory.HopfAlgebra.QuasiHopf
import Canon.Hopf.QuasiBialgebra
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.Tactic.LinearCombination

noncomputable section

open scoped TensorProduct
open Algebra.TensorProduct (map includeRight)
open CategoryTheory MonoidalCategory

namespace QuasiHopfSanity

/-- The group `ℤ`, multiplicatively. -/
abbrev Gm := Multiplicative ℤ

/-- The group algebra `ℚ[ℤ]`. -/
abbrev HG := MonoidAlgebra ℚ Gm

/-- The generator `g = ofAdd 1` of `ℤ`. -/
abbrev g : Gm := Multiplicative.ofAdd 1

/-- `Φ = g ⊗ 1 ⊗ 1 ∈ ℚ[ℤ]^{⊗3}`, invertible. -/
def Φg : (HG ⊗[ℚ] (HG ⊗[ℚ] HG))ˣ :=
  ⟨MonoidAlgebra.of ℚ Gm g ⊗ₜ 1, MonoidAlgebra.of ℚ Gm g⁻¹ ⊗ₜ 1,
    by rw [Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, mul_inv_cancel, map_one, mul_one,
      ← Algebra.TensorProduct.one_def],
    by rw [Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, inv_mul_cancel, map_one, mul_one,
      ← Algebra.TensorProduct.one_def]⟩

/-- The group algebra with associator `g ⊗ 1 ⊗ 1` in place of `1`. -/
def Q3 : QuasiBialgebraStruct ℚ HG :=
  { Bialgebra.toQuasiBialgebraStruct ℚ HG with assoc := Φg }

/-- `ℚ × ℚ` with `Δ(x) = 1 ⊗ x`, `ε = fst`, `Φ = 1`. -/
def Q2 : QuasiBialgebraStruct ℚ (ℚ × ℚ) := ⟨includeRight, AlgHom.fst ℚ ℚ ℚ, 1⟩

end QuasiHopfSanity

open QuasiHopfSanity

section Bialg

variable (k H : Type*) [CommSemiring k] [Semiring H] [Bialgebra k H]

private theorem counit_left_apply (x : H) : Algebra.TensorProduct.lid k H
    (map (Bialgebra.counitAlgHom k H) (.id k H) (Bialgebra.comulAlgHom k H x)) = x :=
  (congrArg (TensorProduct.lid k H) (Coalgebra.rTensor_counit_comul (R := k) x)).trans (by simp)

private theorem counit_right_apply (x : H) : Algebra.TensorProduct.rid k k H
    (map (.id k H) (Bialgebra.counitAlgHom k H) (Bialgebra.comulAlgHom k H x)) = x :=
  (congrArg (TensorProduct.rid k H) (Coalgebra.lTensor_counit_comul (R := k) x)).trans (by simp)

/-- A bialgebra, with `Φ = 1`, is a quasi-bialgebra. -/
theorem Bialgebra.isQuasiBialgebra_toQuasiBialgebraStruct :
    (Bialgebra.toQuasiBialgebraStruct k H).IsQuasiBialgebra where
  comul_comul h := by
    simp only [Bialgebra.toQuasiBialgebraStruct, Units.val_one, inv_one, one_mul, mul_one]
    exact (Coalgebra.coassoc_apply (R := k) h).symm
  pentagon := by
    simp [Bialgebra.toQuasiBialgebraStruct, ← Algebra.TensorProduct.one_def]
    all_goals simp only [Algebra.TensorProduct.one_def, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one]
  counit_left h := counit_left_apply k H h
  counit_right h := counit_right_apply k H h
  assoc_counit := by simp [Bialgebra.toQuasiBialgebraStruct]

/-- A Hopf algebra gives the antipode `(S, α, β) = (S, 1, 1)` of `H` with `Φ = 1`. -/
theorem HopfAlgebra.isAntipode_toQuasiBialgebraStruct (k H : Type*) [CommSemiring k] [Semiring H]
    [HopfAlgebra k H] : (Bialgebra.toQuasiBialgebraStruct k H).IsAntipode
      (HopfAlgebra.antipodeAlgHomOp k H) 1 1 := by
  have hS : (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ
      (HopfAlgebra.antipodeAlgHomOp k H).toLinearMap = HopfAlgebra.antipode k := by
    ext x; simp
  refine ⟨fun a => ?_, fun a => ?_, ?_, ?_⟩
  · rw [QuasiBialgebraStruct.antipodeLeftMap, hS, LinearMap.mulRight_one, LinearMap.id_comp]
    exact (HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) a).trans
      (Algebra.algebraMap_eq_smul_one _)
  · rw [QuasiBialgebraStruct.antipodeRightMap, hS, LinearMap.mulRight_one]
    exact (HopfAlgebra.mul_antipode_lTensor_comul_apply (R := k) a).trans
      (Algebra.algebraMap_eq_smul_one _)
  · simp [QuasiBialgebraStruct.antipodeLeftMap, Bialgebra.toQuasiBialgebraStruct,
      Algebra.TensorProduct.one_def]
  · simp [QuasiBialgebraStruct.antipodeRightMap, Bialgebra.toQuasiBialgebraStruct,
      Algebra.TensorProduct.one_def]

/-- A Hopf algebra with bijective antipode is a quasi-Hopf algebra. -/
theorem HopfAlgebra.isQuasiHopf_toQuasiBialgebraStruct (k H : Type*) [CommSemiring k]
    [Semiring H] [HopfAlgebra k H] (h : Function.Bijective (HopfAlgebra.antipode k (A := H))) :
    (Bialgebra.toQuasiBialgebraStruct k H).IsQuasiHopf :=
  ⟨Bialgebra.isQuasiBialgebra_toQuasiBialgebraStruct k H, _, 1, 1,
    HopfAlgebra.isAntipode_toQuasiBialgebraStruct k H, MulOpposite.opEquiv.bijective.comp h⟩

end Bialg

/-- Non-instance: `Δ(x) = 1 ⊗ x` on `ℚ × ℚ` is left but not right counital. -/
theorem QuasiHopfSanity.not_isQuasiBialgebra_Q2 : ¬ Q2.IsQuasiBialgebra := fun h => by
  have h' := h.counit_right ((0, 1) : ℚ × ℚ)
  simp [Q2, Prod.ext_iff] at h'

/-- Non-instance: `Φ = g ⊗ 1 ⊗ 1` on `ℚ[ℤ]` fails `(id ⊗ ε ⊗ id)(Φ) = 1` (its other legs are 1). -/
theorem QuasiHopfSanity.not_isQuasiBialgebra_Q3 : ¬ Q3.IsQuasiBialgebra := fun h => by
  have h' := congrArg (Algebra.TensorProduct.lmul' ℚ (S := HG)) h.assoc_counit
  simp only [Q3, Φg, Bialgebra.toQuasiBialgebraStruct, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, map_one, Algebra.TensorProduct.lmul'_apply_tmul, mul_one] at h'
  exact absurd (MonoidAlgebra.of_injective (R := ℚ) (h'.trans (map_one _).symm)) (by decide)

namespace Bialgebra

variable {k H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]

/-- The gauge transformation `v = 1` relates a twist to itself. -/
theorem isGaugeTransformation_one (J : (H ⊗[k] H)ˣ) : IsGaugeTransformation 1 J J := by
  simp [IsGaugeTransformation, ← Algebra.TensorProduct.one_def]

end Bialgebra

namespace CategoryTheory.Functor

variable {k C : Type*} [CommRing k] [Category C] [MonoidalCategory C] [RightRigidCategory C]
  (F : C ⥤ ModuleCat k) (J : F.prod F ⋙ tensor (ModuleCat k) ≅ tensor C ⋙ F)
  (e : F.obj (𝟙_ C) ≅ 𝟙_ (ModuleCat k)) (ξ : ∀ X : C, F.obj X ≃ₗ[k] Module.Dual k (F.obj Xᘁ))

/-- Degenerate case: the antipode is unital, `S(1) = 1`. -/
theorem quasiFiberAntipodeApp_id (X : C) : F.quasiFiberAntipodeApp ξ (𝟙 F) X = LinearMap.id := by
  ext x; simp [quasiFiberAntipodeApp]

/-- Degenerate case: `S(0) = 0` (fails if `S(a)` does not depend on `a`). -/
theorem quasiFiberAntipodeApp_zero (X : C) : F.quasiFiberAntipodeApp ξ 0 X = 0 := by
  ext x; simp [quasiFiberAntipodeApp, LinearMap.dualMap_apply']

/-- Characterisation: `S` is an antihomomorphism, `S(a ≫ b) = S(a) ∘ S(b)` on components. -/
theorem quasiFiberAntipodeApp_comp (a b : End F) (X : C) :
    F.quasiFiberAntipodeApp ξ (a ≫ b) X =
      F.quasiFiberAntipodeApp ξ a X ∘ₗ F.quasiFiberAntipodeApp ξ b X := by
  ext x; simp [quasiFiberAntipodeApp, LinearMap.dualMap_apply', LinearMap.comp_assoc]

/-- Characterisation: `⟨y, ξ_V(α_V x)⟩ = ev(y ⊗ x)`, the pairing through `J` and `F(ev_V)`. -/
theorem quasiFiberAlphaApp_apply (X : C) (x : F.obj X) (y : F.obj Xᘁ) :
    ξ X (F.quasiFiberAlphaApp J e ξ X x) y =
      (J.hom.app (Xᘁ, X) ≫ F.map (ε_ X Xᘁ) ≫ e.hom).hom (y ⊗ₜ[k] x) := by
  simp [quasiFiberAlphaApp]

/-- Characterisation: if the copairing is `t = y ⊗ z` then `β_V(x) = ⟨z, ξ_V x⟩ y`. -/
theorem quasiFiberBetaApp_of_tmul (X : C) (y : F.obj X) (z : F.obj Xᘁ)
    (h : (e.inv ≫ F.map (η_ X Xᘁ) ≫ J.inv.app (X, Xᘁ)).hom (1 : k) = y ⊗ₜ[k] z) (x : F.obj X) :
    F.quasiFiberBetaApp J e ξ X x = ξ X x z • y := by
  show TensorProduct.rid k (F.obj X) (LinearMap.lTensor (F.obj X) (ξ X x)
    ((e.inv ≫ F.map (η_ X Xᘁ) ≫ J.inv.app (X, Xᘁ)).hom (1 : k))) = _
  rw [h, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

/-- Characterisation: rescaling `ξ` to `c • ξ` by a unit `c` rescales `α` to `c⁻¹ • α`. -/
theorem quasiFiberAlphaApp_smul (c : kˣ) (X : C) :
    F.quasiFiberAlphaApp J e (fun X => (ξ X).trans (LinearEquiv.smulOfUnit c)) X =
      (↑c⁻¹ : k) • F.quasiFiberAlphaApp J e ξ X := by
  ext x
  apply ((ξ X).trans (LinearEquiv.smulOfUnit c)).injective
  simp [quasiFiberAlphaApp, LinearEquiv.smulOfUnit, Units.smul_def, smul_smul]

/-- Characterisation: rescaling `ξ` to `c • ξ` by a unit `c` rescales `β` to `c • β`. -/
theorem quasiFiberBetaApp_smul (c : kˣ) (X : C) :
    F.quasiFiberBetaApp J e (fun X => (ξ X).trans (LinearEquiv.smulOfUnit c)) X =
      (c : k) • F.quasiFiberBetaApp J e ξ X := by
  ext x
  simp [quasiFiberBetaApp, LinearEquiv.smulOfUnit, Units.smul_def]

section Monoidal

open LaxMonoidal OplaxMonoidal

variable [F.Monoidal]

/-- For a fiber functor (`J` and `F(1) ≅ k` its monoidal structure) `β_V ∘ α_V = id`,
for every `ξ`, by the zigzag identity of `(F(V), F(V*))`. -/
theorem quasiFiberBetaApp_comp_alphaApp (X : C) :
    F.quasiFiberBetaApp (Monoidal.μNatIso F) (Monoidal.εIso F).symm ξ X ∘ₗ
      F.quasiFiberAlphaApp (Monoidal.μNatIso F) (Monoidal.εIso F).symm ξ X = LinearMap.id := by
  ext x
  have h : (ε F ≫ F.map (η_ X Xᘁ) ≫ δ F X Xᘁ) ▷ F.obj X ≫ (α_ _ _ _).hom ≫
      F.obj X ◁ (μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F) = (λ_ _).hom ≫ (ρ_ _).inv :=
    (F.dualPairing X).evaluation_coevaluation'
  have hz := congrArg (fun g => TensorProduct.rid k (F.obj X) (g.hom ((1 : k) ⊗ₜ[k] x))) h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply, ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
    ModuleCat.MonoidalCategory.rightUnitor_inv_apply, one_smul, TensorProduct.rid_tmul] at hz
  refine Eq.trans ?_ hz
  change TensorProduct.rid k (F.obj X) (LinearMap.lTensor (F.obj X)
      (ξ X ((ξ X).symm ((TensorProduct.curry (μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F).hom).flip x)))
      ((ε F ≫ F.map (η_ X Xᘁ) ≫ δ F X Xᘁ).hom (1 : k))) = _
  rw [LinearEquiv.apply_symm_apply]
  generalize (ε F ≫ F.map (η_ X Xᘁ) ≫ δ F X Xᘁ).hom (1 : k) = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add a b ha hb =>
    simp only [TensorProduct.add_tmul, LinearMap.map_add, LinearEquiv.map_add, ha, hb]

/-- For a fiber functor `α_V ∘ β_V = id`, for every `ξ`, by the other zigzag identity. -/
theorem quasiFiberAlphaApp_comp_betaApp (X : C) :
    F.quasiFiberAlphaApp (Monoidal.μNatIso F) (Monoidal.εIso F).symm ξ X ∘ₗ
      F.quasiFiberBetaApp (Monoidal.μNatIso F) (Monoidal.εIso F).symm ξ X = LinearMap.id := by
  ext x
  apply (ξ X).injective
  ext y
  have h : F.obj Xᘁ ◁ (ε F ≫ F.map (η_ X Xᘁ) ≫ δ F X Xᘁ) ≫ (α_ _ _ _).inv ≫
      (μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F) ▷ F.obj Xᘁ = (ρ_ _).hom ≫ (λ_ _).inv :=
    (F.dualPairing X).coevaluation_evaluation'
  have hz := congrArg (fun g => TensorProduct.lid k (F.obj Xᘁ) (g.hom (y ⊗ₜ[k] (1 : k)))) h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply, ModuleCat.MonoidalCategory.rightUnitor_hom_apply,
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply, one_smul, TensorProduct.lid_tmul] at hz
  refine Eq.trans ?_ (congrArg (ξ X x) hz)
  rw [LinearMap.comp_apply, quasiFiberAlphaApp, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  change (μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F).hom (y ⊗ₜ[k] TensorProduct.rid k (F.obj X)
      (LinearMap.lTensor (F.obj X) (ξ X x) ((ε F ≫ F.map (η_ X Xᘁ) ≫ δ F X Xᘁ).hom (1 : k)))) = _
  generalize (ε F ≫ F.map (η_ X Xᘁ) ≫ δ F X Xᘁ).hom (1 : k) = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    show (μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F).hom (y ⊗ₜ[k] (ξ X x b • a)) =
      ξ X x ((μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F).hom (y ⊗ₜ[k] a) • b)
    rw [TensorProduct.tmul_smul, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul,
      mul_comm]
  | add a b ha hb =>
    simp only [TensorProduct.tmul_add, LinearMap.map_add, LinearEquiv.map_add, ha, hb]

/-- For a fiber functor the assembled `α, β ∈ End(F)` satisfy `β α = 1` (`α ≫ β = 𝟙`). -/
theorem quasiFiberBeta_mul_quasiFiberAlpha (hξ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
    (ξ Y).toLinearMap ∘ₗ (F.map f).hom =
      (F.map (rightAdjointMate f)).hom.dualMap ∘ₗ (ξ X).toLinearMap) :
    F.quasiFiberBeta (Monoidal.μNatIso F) (Monoidal.εIso F).symm ξ hξ *
      F.quasiFiberAlpha (Monoidal.μNatIso F) (Monoidal.εIso F).symm ξ hξ = 1 :=
  NatTrans.ext <| funext fun X => ModuleCat.hom_ext <| F.quasiFiberBetaApp_comp_alphaApp ξ X

/-- For a fiber functor the assembled `α, β ∈ End(F)` satisfy `α β = 1` (`β ≫ α = 𝟙`). -/
theorem quasiFiberAlpha_mul_quasiFiberBeta (hξ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
    (ξ Y).toLinearMap ∘ₗ (F.map f).hom =
      (F.map (rightAdjointMate f)).hom.dualMap ∘ₗ (ξ X).toLinearMap) :
    F.quasiFiberAlpha (Monoidal.μNatIso F) (Monoidal.εIso F).symm ξ hξ *
      F.quasiFiberBeta (Monoidal.μNatIso F) (Monoidal.εIso F).symm ξ hξ = 1 :=
  NatTrans.ext <| funext fun X => ModuleCat.hom_ext <| F.quasiFiberAlphaApp_comp_betaApp ξ X

end Monoidal

/-- Characterisation: the assembled antipode is antimultiplicative, `S(a b) = S(b) S(a)`. -/
theorem quasiFiberAntipode_mul (hξ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
    (ξ Y).toLinearMap ∘ₗ (F.map f).hom =
      (F.map (rightAdjointMate f)).hom.dualMap ∘ₗ (ξ X).toLinearMap) (a b : End F) :
    F.quasiFiberAntipode ξ hξ (a * b) =
      F.quasiFiberAntipode ξ hξ b * F.quasiFiberAntipode ξ hξ a :=
  NatTrans.ext <| funext fun X => ModuleCat.hom_ext <| F.quasiFiberAntipodeApp_comp ξ b a X

end CategoryTheory.Functor

namespace QuasiHopfSanity.Omega

/-- The group `ℤ/2`, multiplicatively. -/
abbrev C₂ := Multiplicative (ZMod 2)

/-- The group algebra `ℚ[C₂]`. -/
abbrev HC := MonoidAlgebra ℚ C₂

/-- The generator of `C₂`. -/
def gen : C₂ := Multiplicative.ofAdd 1

theorem gen_mul_gen : gen * gen = 1 := rfl

/-- The idempotent `e = (1 - g)/2`. -/
def e : HC := algebraMap ℚ HC (1 / 2) * (1 - MonoidAlgebra.of ℚ C₂ gen)

theorem two_mul_half : (2 : HC) * algebraMap ℚ HC (1 / 2) = 1 := by
  rw [← map_ofNat (algebraMap ℚ HC) 2, ← map_mul, show (2 : ℚ) * (1 / 2) = 1 by norm_num, map_one]

theorem of_gen_mul_of_gen : MonoidAlgebra.of ℚ C₂ gen * MonoidAlgebra.of ℚ C₂ gen = 1 := by
  rw [← map_mul, gen_mul_gen, map_one]

theorem of_gen_eq : MonoidAlgebra.of ℚ C₂ gen = 1 - 2 * e := by
  unfold e
  linear_combination (1 - MonoidAlgebra.of ℚ C₂ gen) * two_mul_half

theorem e_mul_e : e * e = e := by
  unfold e
  linear_combination (algebraMap ℚ HC (1 / 2)) ^ 2 * of_gen_mul_of_gen +
    algebraMap ℚ HC (1 / 2) * (1 - MonoidAlgebra.of ℚ C₂ gen) * two_mul_half

theorem counit_e : Bialgebra.counitAlgHom ℚ HC e = 0 := by
  simp [e, MonoidAlgebra.of_apply, MonoidAlgebra.counit_single]

theorem counit_e' : Coalgebra.counit (R := ℚ) e = 0 := by simpa using counit_e

theorem comul_of_gen : Bialgebra.comulAlgHom ℚ HC (MonoidAlgebra.of ℚ C₂ gen) =
    MonoidAlgebra.of ℚ C₂ gen ⊗ₜ[ℚ] MonoidAlgebra.of ℚ C₂ gen := by
  simp [MonoidAlgebra.of_apply]

theorem comul_e : Bialgebra.comulAlgHom ℚ HC e = (1 - e) ⊗ₜ[ℚ] e + e ⊗ₜ[ℚ] (1 - e) := by
  have key : ∀ a b : HC, a ⊗ₜ[ℚ] b =
      Algebra.TensorProduct.includeLeft (S := ℚ) a * Algebra.TensorProduct.includeRight b := by
    intro a b
    rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hc : (2 : HC ⊗[ℚ] HC) * algebraMap ℚ (HC ⊗[ℚ] HC) (1 / 2) = 1 := by
    rw [← map_ofNat (algebraMap ℚ (HC ⊗[ℚ] HC)) 2, ← map_mul,
      show (2 : ℚ) * (1 / 2) = 1 by norm_num, map_one]
  unfold e
  simp only [map_mul, map_sub, map_one, AlgHom.commutes, comul_of_gen]
  simp only [key, map_mul, map_sub, map_one, AlgHom.commutes]
  linear_combination algebraMap ℚ (HC ⊗[ℚ] HC) (1 / 2) *
    (1 - Algebra.TensorProduct.includeLeft (S := ℚ) (MonoidAlgebra.of ℚ C₂ gen)) *
    (1 - Algebra.TensorProduct.includeRight (A := HC) (MonoidAlgebra.of ℚ C₂ gen)) * hc

theorem antipode_e : HopfAlgebra.antipode ℚ e = e := by
  have hg : gen⁻¹ = gen := rfl
  rw [e, ← Algebra.smul_def, map_smul, map_sub, HopfAlgebra.antipode_one, MonoidAlgebra.of_apply,
    MonoidAlgebra.antipode_single, hg, HopfAlgebra.antipode_one]

/-- `P = e ⊗ e ⊗ e ∈ ℚ[C₂]^{⊗3}`, an idempotent. -/
def P : HC ⊗[ℚ] (HC ⊗[ℚ] HC) := e ⊗ₜ[ℚ] (e ⊗ₜ[ℚ] e)

theorem P_mul_P : P * P = P := by
  simp only [P, Algebra.TensorProduct.tmul_mul_tmul, e_mul_e]

/-- The associator `Φ = 1 - 2 P = Σ ω(a, b, c) δ_a ⊗ δ_b ⊗ δ_c`, `ω(a, b, c) = (-1)^{abc}`; it is
its own inverse. -/
def assocOmega : (HC ⊗[ℚ] (HC ⊗[ℚ] HC))ˣ :=
  ⟨1 - (P + P), 1 - (P + P), by linear_combination 4 * P_mul_P,
    by linear_combination 4 * P_mul_P⟩

section Legs

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- First leg of `A^{⊗4}`. -/
def L1 (a : A) : A ⊗[ℚ] (A ⊗[ℚ] (A ⊗[ℚ] A)) := a ⊗ₜ[ℚ] (1 : A ⊗[ℚ] (A ⊗[ℚ] A))
/-- Second leg of `A^{⊗4}`. -/
def L2 (a : A) : A ⊗[ℚ] (A ⊗[ℚ] (A ⊗[ℚ] A)) := (1 : A) ⊗ₜ[ℚ] (a ⊗ₜ[ℚ] (1 : A ⊗[ℚ] A))
/-- Third leg of `A^{⊗4}`. -/
def L3 (a : A) : A ⊗[ℚ] (A ⊗[ℚ] (A ⊗[ℚ] A)) :=
  (1 : A) ⊗ₜ[ℚ] ((1 : A) ⊗ₜ[ℚ] (a ⊗ₜ[ℚ] (1 : A)))
/-- Fourth leg of `A^{⊗4}`. -/
def L4 (a : A) : A ⊗[ℚ] (A ⊗[ℚ] (A ⊗[ℚ] A)) :=
  (1 : A) ⊗ₜ[ℚ] ((1 : A) ⊗ₜ[ℚ] ((1 : A) ⊗ₜ[ℚ] a))

theorem tmul4 (a b c d : A) :
    a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] (c ⊗ₜ[ℚ] d)) = L1 a * L2 b * L3 c * L4 d := by
  simp only [L1, L2, L3, L4, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

theorem L1_one : L1 (1 : A) = 1 := by simp only [L1, Algebra.TensorProduct.one_def]
theorem L2_one : L2 (1 : A) = 1 := by simp only [L2, Algebra.TensorProduct.one_def]
theorem L3_one : L3 (1 : A) = 1 := by simp only [L3, Algebra.TensorProduct.one_def]
theorem L4_one : L4 (1 : A) = 1 := by simp only [L4, Algebra.TensorProduct.one_def]

theorem L1_idem {a : A} (h : a * a = a) : L1 a * L1 a = L1 a := by
  simp only [L1, Algebra.TensorProduct.tmul_mul_tmul, h, one_mul]
theorem L2_idem {a : A} (h : a * a = a) : L2 a * L2 a = L2 a := by
  simp only [L2, Algebra.TensorProduct.tmul_mul_tmul, h, one_mul]
theorem L3_idem {a : A} (h : a * a = a) : L3 a * L3 a = L3 a := by
  simp only [L3, Algebra.TensorProduct.tmul_mul_tmul, h, one_mul]

end Legs

/-- The 3-cocycle identity of `ω`, written for commuting idempotents `E₁, …, E₄`. -/
theorem pentagon_ring {R : Type*} [CommRing R] (E1 E2 E3 E4 : R) (h1 : E1 * E1 = E1)
    (h2 : E2 * E2 = E2) (h3 : E3 * E3 = E3) :
    (1 - 2 * (E1 * E2 * (1 - E3) * E4 + E1 * E2 * E3 * (1 - E4))) *
      (1 - 2 * ((1 - E1) * E2 * E3 * E4 + E1 * (1 - E2) * E3 * E4)) =
    (1 - 2 * (E2 * E3 * E4)) * (1 - 2 * (E1 * ((1 - E2) * E3 + E2 * (1 - E3)) * E4)) *
      (1 - 2 * (E1 * E2 * E3)) := by
  linear_combination (4*E2*E3*E4^2 - 8*E2*E3^2*E4^2 - 4*E2^2*E3*E4 - 8*E2^2*E3*E4^2 +
    16*E2^2*E3^2*E4^2 + 8*E2^2*E3^3*E4^2 + 8*E2^3*E3^2*E4^2 - 16*E2^3*E3^3*E4^2) * h1 +
    (-4*E1*E3*E4 - 8*E1*E3*E4^2 + 24*E1*E3^2*E4^2 - 8*E1*E3^3*E4^2 + 8*E1*E2*E3^2*E4^2 -
    16*E1*E2*E3^3*E4^2) * h2 + (4*E1*E2*E4^2 - 8*E1*E2*E3*E4^2) * h3

/-- The group `ℤ`, multiplicatively. -/
abbrev Zm := Multiplicative ℤ

/-- Reduction mod 2, `ℤ → ℤ/2`, multiplicatively. -/
def reduce : Zm →* C₂ := AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))

/-- The quasi-bialgebra `ℚ[C₂]` with its group-algebra `Δ`, `ε` and the cocycle associator
`Φ = 1 - 2 e⊗e⊗e` of `ω(a, b, c) = (-1)^{abc}` (the quasi-Hopf algebra of `Vec_{C₂}^ω`).
Catalogue: qt-def-quasi-bialgebra. -/
def quasiBialgebra_prepWitness : QuasiBialgebraStruct ℚ HC :=
  ⟨Bialgebra.comulAlgHom ℚ HC, Bialgebra.counitAlgHom ℚ HC, assocOmega⟩

/-- `ℚ[C₂]` with `Φ = 1 - 2 e⊗e⊗e` satisfies the quasi-bialgebra laws; the pentagon is the
3-cocycle identity of `ω`. Catalogue: qt-def-quasi-bialgebra. -/
theorem isQuasiBialgebra_prepWitness : quasiBialgebra_prepWitness.IsQuasiBialgebra where
  comul_comul h := by
    dsimp only [quasiBialgebra_prepWitness]
    rw [mul_comm assocOmega.val, mul_assoc, Units.mul_inv, mul_one]
    exact (Coalgebra.coassoc_apply (R := ℚ) h).symm
  pentagon := by
    dsimp only [quasiBialgebra_prepWitness, assocOmega]
    simp only [P, map_sub, map_add, map_one, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      comul_e, Algebra.TensorProduct.assoc_tmul, AlgEquiv.coe_toAlgHom,
      TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.tmul_sub,
      TensorProduct.sub_tmul, Algebra.TensorProduct.one_def]
    simp only [tmul4, L1_one, L2_one, L3_one, L4_one]
    linear_combination pentagon_ring (L1 e) (L2 e) (L3 e) (L4 e) (L1_idem e_mul_e)
      (L2_idem e_mul_e) (L3_idem e_mul_e)
  counit_left h := by
    dsimp only [quasiBialgebra_prepWitness]
    exact (congrArg (TensorProduct.lid ℚ HC) (Coalgebra.rTensor_counit_comul (R := ℚ) h)).trans
      (by simp)
  counit_right h := by
    dsimp only [quasiBialgebra_prepWitness]
    exact (congrArg (TensorProduct.rid ℚ HC) (Coalgebra.lTensor_counit_comul (R := ℚ) h)).trans
      (by simp)
  assoc_counit := by
    dsimp only [quasiBialgebra_prepWitness, assocOmega]
    simp [P, counit_e']

/-- `(S, α, β) = (S, 1, g)` is an antipode of `ℚ[C₂]` with `Φ = 1 - 2 e⊗e⊗e` (for `k^G_ω`:
`α = 1`, `β = Σ ω(a, a⁻¹, a) δ_a`, here `δ_1 - δ_g = g`). Catalogue: qt-def-quasi-hopf-algebra. -/
theorem isAntipode_prepWitness :
    quasiBialgebra_prepWitness.IsAntipode (HopfAlgebra.antipodeAlgHomOp ℚ HC) 1
      (MonoidAlgebra.of ℚ C₂ gen) := by
  have hS : (MulOpposite.opLinearEquiv ℚ).symm.toLinearMap ∘ₗ
      (HopfAlgebra.antipodeAlgHomOp ℚ HC).toLinearMap = HopfAlgebra.antipode ℚ := by
    ext x; simp
  refine ⟨fun a => ?_, fun a => ?_, ?_, ?_⟩
  · dsimp only [quasiBialgebra_prepWitness]
    rw [QuasiBialgebraStruct.antipodeLeftMap, hS, LinearMap.mulRight_one, LinearMap.id_comp]
    exact (HopfAlgebra.mul_antipode_rTensor_comul_apply (R := ℚ) a).trans
      (Algebra.algebraMap_eq_smul_one _)
  · dsimp only [quasiBialgebra_prepWitness]
    have hR : QuasiBialgebraStruct.antipodeRightMap (HopfAlgebra.antipodeAlgHomOp ℚ HC)
        (MonoidAlgebra.of ℚ C₂ gen) = LinearMap.mulRight ℚ (MonoidAlgebra.of ℚ C₂ gen) ∘ₗ
          LinearMap.mul' ℚ HC ∘ₗ LinearMap.lTensor HC (HopfAlgebra.antipode ℚ) := by
      refine TensorProduct.ext' fun x y => ?_
      simp [QuasiBialgebraStruct.antipodeRightMap, mul_right_comm]
    rw [hR, LinearMap.comp_apply, LinearMap.comp_apply, Bialgebra.comulAlgHom_apply,
      HopfAlgebra.mul_antipode_lTensor_comul_apply, LinearMap.mulRight_apply,
      ← Algebra.smul_def]
    rfl
  · dsimp only [quasiBialgebra_prepWitness, assocOmega]
    simp [P, Algebra.TensorProduct.one_def, QuasiBialgebraStruct.antipodeLeftMap, antipode_e]
    rw [show MonoidAlgebra.single gen (1 : ℚ) = MonoidAlgebra.of ℚ C₂ gen from rfl, of_gen_eq]
    linear_combination (4 * e ^ 2 + 2 * e + 2) * e_mul_e
  · dsimp only [quasiBialgebra_prepWitness, assocOmega]
    simp [P, Algebra.TensorProduct.one_def, QuasiBialgebraStruct.antipodeRightMap, antipode_e]
    rw [show MonoidAlgebra.single gen (1 : ℚ) = MonoidAlgebra.of ℚ C₂ gen from rfl, of_gen_eq]
    linear_combination (4 * e ^ 2 + 2 * e + 2) * e_mul_e

/-- Reduction mod 2 `ℚ[ℤ] → ℚ[C₂]` is a homomorphism of quasi-bialgebras (`Φ = 1` on both sides,
the bialgebras as quasi-bialgebras); it is surjective and not injective.
Catalogue: qt-def-quasi-bialgebra. -/
def homReduce_prepWitness : (Bialgebra.toQuasiBialgebraStruct ℚ (MonoidAlgebra ℚ Zm)).Hom
    (Bialgebra.toQuasiBialgebraStruct ℚ HC) where
  toAlgHom := (MonoidAlgebra.mapDomainBialgHom ℚ reduce : MonoidAlgebra ℚ Zm →ₐ[ℚ] HC)
  map_comul x := by
    have h : (Bialgebra.comulAlgHom ℚ HC).comp
        (MonoidAlgebra.mapDomainBialgHom ℚ reduce : MonoidAlgebra ℚ Zm →ₐ[ℚ] HC) =
        (map (MonoidAlgebra.mapDomainBialgHom ℚ reduce : MonoidAlgebra ℚ Zm →ₐ[ℚ] HC)
          (MonoidAlgebra.mapDomainBialgHom ℚ reduce : MonoidAlgebra ℚ Zm →ₐ[ℚ] HC)).comp
          (Bialgebra.comulAlgHom ℚ (MonoidAlgebra ℚ Zm)) :=
      MonoidAlgebra.algHom_ext (fun m => by simp) (Subsingleton.elim _ _)
    exact AlgHom.congr_fun h x
  map_counit x := by
    have h : (Bialgebra.counitAlgHom ℚ HC).comp
        (MonoidAlgebra.mapDomainBialgHom ℚ reduce : MonoidAlgebra ℚ Zm →ₐ[ℚ] HC) =
        Bialgebra.counitAlgHom ℚ (MonoidAlgebra ℚ Zm) :=
      MonoidAlgebra.algHom_ext (fun m => by simp) (Subsingleton.elim _ _)
    exact AlgHom.congr_fun h x
  map_assoc := by simp [Bialgebra.toQuasiBialgebraStruct]

end QuasiHopfSanity.Omega

end

noncomputable section

open scoped TensorProduct
open Algebra.TensorProduct (map)
open QuasiHopfSanity.Omega

namespace HopfAlgebraQuasiHopfModels

/-- Reduction mod 2, `ℚ[ℤ] → ℚ[ℤ/2]`, `g ↦ gen`, as a homomorphism of quasi-bialgebras between the
group algebras with `Φ = 1` (Definition 5.12.5: a bialgebra is a quasi-bialgebra with `Φ = 1`).
Witness: uncited. -/
def homReduce : QuasiBialgebraStruct.Hom
    (Bialgebra.toQuasiBialgebraStruct ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)))
    (Bialgebra.toQuasiBialgebraStruct ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) :=
  homReduce_prepWitness

/-- EGNO, Tensor categories, Definition 5.12.5 (p. 111) at `homReduce`: it is unital, sends the
grouplike `g` to the grouplike `gen`, preserves `Δ` and `ε` on it and carries
`Φ = 1 ⊗ 1 ⊗ 1` of `ℚ[ℤ]` to the associator of `ℚ[ℤ/2]`. -/
theorem homReduce_first_preserves :
    homReduce.toAlgHom 1 = 1 ∧
    homReduce.toAlgHom (MonoidAlgebra.of ℚ Zm (Multiplicative.ofAdd 1)) =
      MonoidAlgebra.of ℚ C₂ gen ∧
    Bialgebra.comulAlgHom ℚ HC (homReduce.toAlgHom (MonoidAlgebra.of ℚ Zm (Multiplicative.ofAdd 1)))
      = MonoidAlgebra.of ℚ C₂ gen ⊗ₜ[ℚ] MonoidAlgebra.of ℚ C₂ gen ∧
    Bialgebra.counitAlgHom ℚ HC
      (homReduce.toAlgHom (MonoidAlgebra.of ℚ Zm (Multiplicative.ofAdd 1))) = 1 ∧
    map homReduce.toAlgHom (map homReduce.toAlgHom homReduce.toAlgHom)
      (Bialgebra.toQuasiBialgebraStruct ℚ (MonoidAlgebra ℚ Zm)).assoc.val =
      (Bialgebra.toQuasiBialgebraStruct ℚ HC).assoc.val := by
  have h : homReduce.toAlgHom (MonoidAlgebra.of ℚ Zm (Multiplicative.ofAdd 1)) =
      MonoidAlgebra.of ℚ C₂ gen := by
    simp [homReduce, homReduce_prepWitness, MonoidAlgebra.of_apply, reduce, gen]
  refine ⟨map_one _, h, ?_, ?_, homReduce.map_assoc⟩
  · rw [h, comul_of_gen]
  · rw [h]; simp [MonoidAlgebra.of_apply]

/-- Separation: `homReduce` is not injective, it identifies `g²` with `1`. -/
theorem homReduce_sep_not_injective : ¬ Function.Injective homReduce.toAlgHom := by
  intro hinj
  have h : homReduce.toAlgHom (MonoidAlgebra.of ℚ Zm (Multiplicative.ofAdd 2)) =
      homReduce.toAlgHom 1 := by
    rw [map_one]
    simp [homReduce, homReduce_prepWitness, MonoidAlgebra.of_apply, reduce]
    rfl
  have h2 := MonoidAlgebra.of_injective (R := ℚ) ((hinj h).trans (map_one _).symm)
  exact absurd h2 (by decide)

/-- The sign character `ℤ/2 → ℚ`, `gen ↦ -1`. -/
def sign : C₂ →* ℚ where
  toFun a := if a = 1 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    induction a using Multiplicative.rec with | ofAdd a => ?_
    induction b using Multiplicative.rec with | ofAdd b => ?_
    fin_cases a <;> fin_cases b <;> simp <;> rfl

/-- The algebra map `ℚ[ℤ/2]^{⊗3} → ℚ`, `a ⊗ b ⊗ c ↦ χ(a) χ(b) χ(c)` for the sign character `χ`. -/
def signEval : HC ⊗[ℚ] (HC ⊗[ℚ] HC) →ₐ[ℚ] ℚ :=
  (Algebra.TensorProduct.lmul' ℚ).comp (map (MonoidAlgebra.lift ℚ ℚ C₂ sign)
    ((Algebra.TensorProduct.lmul' ℚ).comp
      (map (MonoidAlgebra.lift ℚ ℚ C₂ sign) (MonoidAlgebra.lift ℚ ℚ C₂ sign))))

/-- The sign character takes the value `1` on the idempotent `e = (1 - g)/2`. -/
theorem sign_e : MonoidAlgebra.lift ℚ ℚ C₂ sign e = 1 := by
  have hs : sign gen = -1 := by decide
  simp [e, hs]
  norm_num

theorem homReduce_sep_assoc_ne_one : assocOmega.val ≠ 1 := by
  intro h
  have h' := congrArg signEval h
  simp [signEval, assocOmega, P, sign_e] at h'

/-- Separation: no homomorphism of quasi-bialgebras goes from `ℚ[ℤ]` with `Φ = 1` (the source of
`homReduce`) to the quasi-bialgebra Omega, since `map_assoc` would force `Φ_ω = 1`. -/
theorem homReduce_sep_no_hom_to_omega :
    IsEmpty (QuasiBialgebraStruct.Hom
      (Bialgebra.toQuasiBialgebraStruct ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)))
      quasiBialgebra_prepWitness) := by
  refine ⟨fun f => homReduce_sep_assoc_ne_one ?_⟩
  have h := f.map_assoc
  simp only [Bialgebra.toQuasiBialgebraStruct, Units.val_one, map_one] at h
  exact h.symm

def omega : QuasiBialgebraStruct ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) :=
  quasiBialgebra_prepWitness

/-- The laws of a quasi-bialgebra (EGNO Proposition 5.12.4, Definition 5.12.5, p. 111) hold for
Omega; the pentagon is the 3-cocycle identity of `ω` (restates `isQuasiBialgebra_prepWitness`). -/
theorem omegaLaws : QuasiBialgebraStruct.IsQuasiBialgebra omega :=
  isQuasiBialgebra_prepWitness

/-- An antipode of Omega: `(S, α, β) = (S, 1, g)` with `S` the group-algebra antipode
(EGNO Definition 5.13.2, p. 113; restates `isAntipode_prepWitness`). Witness: uncited. -/
theorem omegaAntipode : QuasiBialgebraStruct.IsAntipode omega
    (HopfAlgebra.antipodeAlgHomOp ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) 1
    (MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)) gen) :=
  isAntipode_prepWitness

/-- Separation (the card's check): the associator of Omega is not `1`. -/
theorem omega_sep_assoc_ne_one : omega.assoc ≠ 1 := fun h =>
  homReduce_sep_assoc_ne_one (congrArg Units.val h)

/-- Separation: the `β = g` of `omegaAntipode` is not `1`, so the antipode data are not those of a
Hopf algebra (`α = β = 1`). -/
theorem omegaAntipode_sep_beta_ne_one : MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)) gen ≠ 1 := by
  intro h
  rw [← map_one (MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)))] at h
  exact absurd (MonoidAlgebra.of_injective h) (by decide)

/-- Separation: Omega with `Φ = 1 - 2 e⊗e⊗e` is not the group algebra `ℚ[ℤ/2]` viewed as a
quasi-bialgebra with `Φ = 1` (Definition 5.12.5). -/
theorem omega_sep_ne_bialgebra :
    omega ≠ Bialgebra.toQuasiBialgebraStruct ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) :=
  fun h => omega_sep_assoc_ne_one (congrArg QuasiBialgebraStruct.assoc h)

/-- The antipode `S` of `omegaAntipode` is bijective (it is an involution, `S(g) = g⁻¹`), so Omega
is a quasi-Hopf algebra in the sense of EGNO Definition 5.13.2 (p. 113). -/
theorem omegaAntipode_first_isQuasiHopf : omega.IsQuasiHopf := by
  have h' (x : MonoidAlgebra ℚ (Multiplicative (ZMod 2))) :
      HopfAlgebra.antipode ℚ (HopfAlgebra.antipode ℚ x) = x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single a b => simp [MonoidAlgebra.antipode_single]
  refine ⟨omegaLaws, _, _, _, omegaAntipode, fun x y hxy => ?_,
    fun y => ⟨HopfAlgebra.antipode ℚ y.unop, ?_⟩⟩
  · have := congrArg (fun z => HopfAlgebra.antipode ℚ z.unop) hxy
    simpa [h'] using this
  · apply MulOpposite.unop_injective; simp [h']

/-- `x ↦ ε(x) 1`, from Omega (`Fun(ℤ/2, ℚ)_ω`, `Φ = 1 - 2 e⊗e⊗e`) to the group algebra `ℚ[ℤ/2]`
with `Φ = 1`: a homomorphism of quasi-bialgebras, since `ε(e) = 0` sends `Φ_ω` to `1`. -/
def homCounit : QuasiBialgebraStruct.Hom omega
    (Bialgebra.toQuasiBialgebraStruct ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) where
  toAlgHom := (Algebra.ofId ℚ HC).comp (Bialgebra.counitAlgHom ℚ HC)
  map_comul x := by
    have h : (Bialgebra.comulAlgHom ℚ HC).comp
        ((Algebra.ofId ℚ HC).comp (Bialgebra.counitAlgHom ℚ HC)) =
        (map ((Algebra.ofId ℚ HC).comp (Bialgebra.counitAlgHom ℚ HC))
          ((Algebra.ofId ℚ HC).comp (Bialgebra.counitAlgHom ℚ HC))).comp
          (Bialgebra.comulAlgHom ℚ HC) :=
      MonoidAlgebra.algHom_ext (fun m => by simp [Algebra.ofId_apply]) (Subsingleton.elim _ _)
    exact AlgHom.congr_fun h x
  map_counit x := by
    simp [omega, quasiBialgebra_prepWitness, Bialgebra.toQuasiBialgebraStruct, Algebra.ofId_apply]
  map_assoc := by
    simp [omega, quasiBialgebra_prepWitness, Bialgebra.toQuasiBialgebraStruct, assocOmega, P,
      counit_e', Algebra.ofId_apply]

/-- `homCounit` sends the group-like `g` to `1`: it is `x ↦ ε(x) 1`. -/
theorem homCounit_of_gen : homCounit.toAlgHom (MonoidAlgebra.of ℚ C₂ gen) = 1 := by
  simp [homCounit, Algebra.ofId_apply, MonoidAlgebra.one_def]

/-- `homCounit` is not injective: `g` and `1` have the same image. -/
theorem homCounit_not_injective : ¬ Function.Injective homCounit.toAlgHom := fun hinj =>
  omegaAntipode_sep_beta_ne_one (hinj (homCounit_of_gen.trans (map_one _).symm))

/-- A homomorphism of quasi-bialgebras carries `Φ` to `Φ'`: there is none from `ℚ[ℤ]` with
`Φ = 1` to `ℚ[ℤ]` with `Φ = g ⊗ 1 ⊗ 1`, although the identity preserves `Δ` and `ε`. -/
theorem no_hom_bialgebra_to_Q3 :
    IsEmpty (QuasiBialgebraStruct.Hom (Bialgebra.toQuasiBialgebraStruct ℚ QuasiHopfSanity.HG)
      QuasiHopfSanity.Q3) := by
  refine ⟨fun f => ?_⟩
  have h := congrArg (Algebra.TensorProduct.lmul' ℚ (S := QuasiHopfSanity.HG) ∘
    map (AlgHom.id ℚ QuasiHopfSanity.HG) (Algebra.TensorProduct.lmul' ℚ)) f.map_assoc
  simp only [Bialgebra.toQuasiBialgebraStruct, Units.val_one, map_one, QuasiHopfSanity.Q3,
    QuasiHopfSanity.Φg, Function.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Algebra.TensorProduct.lmul'_apply_tmul, mul_one] at h
  exact absurd (MonoidAlgebra.of_injective (R := ℚ) (h.symm.trans (map_one _).symm)) (by decide)

/-- The identity of `ℚ[ℤ/2]` is a homomorphism of the group algebra, as a quasi-bialgebra, to
itself. -/
def homId : QuasiBialgebraStruct.Hom
    (Bialgebra.toQuasiBialgebraStruct ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))
    (Bialgebra.toQuasiBialgebraStruct ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) where
  toAlgHom := AlgHom.id ℚ _
  map_comul x := by simp
  map_counit x := rfl
  map_assoc := by simp

/-- The group algebra `ℚ[ℤ/2]` with `Φ = 1` is a quasi-bialgebra (Definition 5.12.5: a bialgebra
is a quasi-bialgebra with trivial associator). -/
theorem isQuasiBialgebra_toQuasiBialgebraStruct_zmodTwo :
    (Bialgebra.toQuasiBialgebraStruct ℚ
      (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))).IsQuasiBialgebra :=
  Bialgebra.isQuasiBialgebra_toQuasiBialgebraStruct ℚ _

/-- The coproduct of the group algebra as a quasi-bialgebra is the group-algebra coproduct: the
group element `g` is group-like. -/
theorem toQuasiBialgebraStruct_comul_of_gen :
    (Bialgebra.toQuasiBialgebraStruct ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))).comul
      (MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1)) =
    MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1) ⊗ₜ[ℚ]
      MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1) :=
  comul_of_gen

/-- The associator of a quasi-bialgebra is invertible, with a two-sided inverse in `H ⊗ H ⊗ H`
(here over the ground field itself). -/
theorem assoc_mul_inv_rat (Q : QuasiBialgebraStruct ℚ ℚ) :
    Units.val Q.assoc * Units.val Q.assoc⁻¹ = 1 ∧ Units.val Q.assoc⁻¹ * Units.val Q.assoc = 1 :=
  ⟨Q.assoc.mul_inv, Q.assoc.inv_mul⟩

/-- The data of a quasi-bialgebra are read off from its three fields (Omega). -/
theorem omega_fields : omega.comul = Bialgebra.comulAlgHom ℚ HC ∧
    omega.counit = Bialgebra.counitAlgHom ℚ HC ∧ omega.assoc.val = 1 - (P + P) :=
  ⟨rfl, rfl, rfl⟩

/-- `P' = e ⊗ e ⊗ 1 ∈ ℚ[C₂]^{⊗3}`, an idempotent. -/
def P' : HC ⊗[ℚ] (HC ⊗[ℚ] HC) := e ⊗ₜ[ℚ] (e ⊗ₜ[ℚ] 1)

theorem P'_mul_P' : P' * P' = P' := by
  simp only [P', Algebra.TensorProduct.tmul_mul_tmul, e_mul_e, mul_one]

/-- The element `1 - 2 e ⊗ e ⊗ 1` of `ℚ[C₂]^{⊗3}`, `Σ ω'(a, b, c) δ_a ⊗ δ_b ⊗ δ_c` for
`ω'(a, b, c) = (-1)^{ab}`, a normalised 3-cochain of `ℤ/2` that is not a 3-cocycle; it is its own
inverse. -/
def assocNonCocycle : (HC ⊗[ℚ] (HC ⊗[ℚ] HC))ˣ :=
  ⟨1 - (P' + P'), 1 - (P' + P'), by linear_combination 4 * P'_mul_P',
    by linear_combination 4 * P'_mul_P'⟩

/-- `ℚ[C₂]` with its group-algebra `Δ`, `ε` and `Φ = 1 - 2 e ⊗ e ⊗ 1`. -/
def nonCocycle : QuasiBialgebraStruct ℚ HC :=
  ⟨Bialgebra.comulAlgHom ℚ HC, Bialgebra.counitAlgHom ℚ HC, assocNonCocycle⟩

set_option maxSynthPendingDepth 5 in
/-- The algebra map `ℚ[ℤ/2]^{⊗4} → ℚ`, `a ⊗ b ⊗ c ⊗ d ↦ χ(a) χ(b) χ(c) χ(d)` for the sign
character `χ`. -/
def signEval₄ : HC ⊗[ℚ] (HC ⊗[ℚ] (HC ⊗[ℚ] HC)) →ₐ[ℚ] ℚ :=
  (Algebra.TensorProduct.lmul' ℚ).comp (map (MonoidAlgebra.lift ℚ ℚ C₂ sign) signEval)

/-- `nonCocycle` satisfies every law of a quasi-bialgebra but the pentagon:
quasi-coassociativity (the algebra is commutative and `Δ` coassociative), the counit laws and
the normalisation `(id ⊗ ε ⊗ id)(Φ) = 1`. -/
theorem nonCocycle_laws :
    (∀ h, map (.id ℚ HC) nonCocycle.comul (nonCocycle.comul h) =
      nonCocycle.assoc.val * Algebra.TensorProduct.assoc ℚ ℚ ℚ HC HC HC
        (map nonCocycle.comul (.id ℚ HC) (nonCocycle.comul h)) * nonCocycle.assoc⁻¹.val) ∧
    (∀ h, Algebra.TensorProduct.lid ℚ HC
      (map nonCocycle.counit (.id ℚ HC) (nonCocycle.comul h)) = h) ∧
    (∀ h, Algebra.TensorProduct.rid ℚ ℚ HC
      (map (.id ℚ HC) nonCocycle.counit (nonCocycle.comul h)) = h) ∧
    map (.id ℚ HC) ((Algebra.TensorProduct.lid ℚ HC).toAlgHom.comp
      (map nonCocycle.counit (.id ℚ HC))) nonCocycle.assoc.val = 1 := by
  refine ⟨fun h => ?_, isQuasiBialgebra_prepWitness.counit_left,
    isQuasiBialgebra_prepWitness.counit_right, ?_⟩
  · dsimp only [nonCocycle]
    rw [mul_comm assocNonCocycle.val, mul_assoc, Units.mul_inv, mul_one]
    exact (Coalgebra.coassoc_apply (R := ℚ) h).symm
  · dsimp only [nonCocycle, assocNonCocycle]
    simp [P', counit_e']

set_option maxSynthPendingDepth 5 in
theorem signEval₄_legs (a : HC) :
    signEval₄ (L1 a) = MonoidAlgebra.lift ℚ ℚ C₂ sign a ∧
    signEval₄ (L2 a) = MonoidAlgebra.lift ℚ ℚ C₂ sign a ∧
    signEval₄ (L3 a) = MonoidAlgebra.lift ℚ ℚ C₂ sign a ∧
    signEval₄ (L4 a) = MonoidAlgebra.lift ℚ ℚ C₂ sign a := by
  simp [signEval₄, signEval, L1, L2, L3, L4, Algebra.TensorProduct.one_def]

set_option maxSynthPendingDepth 5 in
/-- `nonCocycle` is not a quasi-bialgebra: the pentagon fails. Under the character `χ⊗χ⊗χ⊗χ` its
two sides take the values `ω'(χ,χ,1) ω'(1,χ,χ) = -1` and `ω'(χ,χ,χ) ω'(χ,1,χ) ω'(χ,χ,χ) = 1`. -/
theorem not_isQuasiBialgebra_nonCocycle : ¬ nonCocycle.IsQuasiBialgebra := fun h => by
  have h' := h.pentagon
  dsimp only [nonCocycle, assocNonCocycle] at h'
  simp only [P', map_sub, map_add, map_one, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    comul_e, Algebra.TensorProduct.assoc_tmul, AlgEquiv.coe_toAlgHom,
    TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.tmul_sub,
    TensorProduct.sub_tmul, Algebra.TensorProduct.one_def] at h'
  simp only [tmul4, L1_one, L2_one, L3_one, L4_one] at h'
  have h'' := congrArg signEval₄ h'
  simp only [map_mul, map_sub, map_add, map_one, (signEval₄_legs _).1, (signEval₄_legs _).2.1,
    (signEval₄_legs _).2.2.1, sign_e] at h''
  norm_num at h''

end HopfAlgebraQuasiHopfModels

namespace QuasiHopfPolynomialModels

open scoped Polynomial
open Polynomial (X C aeval aeval_X aeval_C)

/-- `ℚ[X]` with the comultiplication `Δ(X) = a`, the counit `ε(X) = 1` and `Φ = 1`. -/
def polyStruct (a : ℚ[X] ⊗[ℚ] ℚ[X]) : QuasiBialgebraStruct ℚ ℚ[X] :=
  ⟨aeval a, aeval (1 : ℚ), 1⟩

/-- Evaluation of `ℚ[X] ⊗ ℚ[X]` at a point `(x, y)` of the plane. -/
def ev₂ (x y : ℚ) : ℚ[X] ⊗[ℚ] ℚ[X] →ₐ[ℚ] ℚ :=
  (Algebra.TensorProduct.lmul' ℚ).comp (map (aeval x) (aeval y))

/-- Evaluation of `ℚ[X] ⊗ (ℚ[X] ⊗ ℚ[X])` at a point `(x, y, z)`. -/
def ev₃ (x y z : ℚ) : ℚ[X] ⊗[ℚ] (ℚ[X] ⊗[ℚ] ℚ[X]) →ₐ[ℚ] ℚ :=
  (Algebra.TensorProduct.lmul' ℚ).comp (map (aeval x) (ev₂ y z))

theorem ev₂_tmul (x y : ℚ) (p q : ℚ[X]) : ev₂ x y (p ⊗ₜ[ℚ] q) = aeval x p * aeval y q := by
  simp [ev₂]

theorem ev₃_tmul (x y z : ℚ) (p : ℚ[X]) (t : ℚ[X] ⊗[ℚ] ℚ[X]) :
    ev₃ x y z (p ⊗ₜ[ℚ] t) = aeval x p * ev₂ y z t := by
  simp [ev₃]

theorem ev₃_assoc_tmul (x y z : ℚ) (t : ℚ[X] ⊗[ℚ] ℚ[X]) (r : ℚ[X]) :
    ev₃ x y z (Algebra.TensorProduct.assoc ℚ ℚ ℚ ℚ[X] ℚ[X] ℚ[X] (t ⊗ₜ[ℚ] r)) =
      ev₂ x y t * aeval z r := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [ev₃_tmul, ev₂_tmul, mul_assoc]
  | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht, add_mul]

/-- The laws of a quasi-bialgebra for `ℚ[X]` with `Δ(X) = a`, `ε(X) = 1`, `Φ = 1` say that
`a` is coassociative, `(id ⊗ Δ)(a) = (Δ ⊗ id)(a)`, and counital on both sides. -/
theorem isQuasiBialgebra_polyStruct_iff (a : ℚ[X] ⊗[ℚ] ℚ[X]) :
    (polyStruct a).IsQuasiBialgebra ↔
      map (.id ℚ ℚ[X]) (aeval a) a =
        Algebra.TensorProduct.assoc ℚ ℚ ℚ ℚ[X] ℚ[X] ℚ[X] (map (aeval a) (.id ℚ ℚ[X]) a) ∧
      Algebra.TensorProduct.lid ℚ ℚ[X] (map (aeval (1 : ℚ)) (.id ℚ ℚ[X]) a) = X ∧
      Algebra.TensorProduct.rid ℚ ℚ ℚ[X] (map (.id ℚ ℚ[X]) (aeval (1 : ℚ)) a) = X := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [polyStruct] using h.comul_comul X
    · simpa [polyStruct] using h.counit_left X
    · simpa [polyStruct] using h.counit_right X
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun h => ?_, ?_, fun h => ?_, fun h => ?_, ?_⟩
    · have key : (map (.id ℚ ℚ[X]) (aeval a)).comp (aeval a) =
          ((Algebra.TensorProduct.assoc ℚ ℚ ℚ ℚ[X] ℚ[X] ℚ[X]).toAlgHom.comp
            (map (aeval a) (.id ℚ ℚ[X]))).comp (aeval a) :=
        Polynomial.algHom_ext (by simpa using h₁)
      simpa [polyStruct] using AlgHom.congr_fun key h
    · simp [polyStruct, ← Algebra.TensorProduct.one_def]
      all_goals simp only [Algebra.TensorProduct.one_def, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one]
    · have key : (Algebra.TensorProduct.lid ℚ ℚ[X]).toAlgHom.comp
          ((map (aeval (1 : ℚ)) (.id ℚ ℚ[X])).comp (aeval a)) = AlgHom.id ℚ ℚ[X] :=
        Polynomial.algHom_ext (by simpa using h₂)
      simpa [polyStruct] using AlgHom.congr_fun key h
    · have key : (Algebra.TensorProduct.rid ℚ ℚ ℚ[X]).toAlgHom.comp
          ((map (.id ℚ ℚ[X]) (aeval (1 : ℚ))).comp (aeval a)) = AlgHom.id ℚ ℚ[X] :=
        Polynomial.algHom_ext (by simpa using h₃)
      simpa [polyStruct] using AlgHom.congr_fun key h
    · simp [polyStruct]

/-- The monoid algebra of `ℕ`: `ℚ[X]` with `X` group-like, `Δ(X) = X ⊗ X`, `ε(X) = 1`, `Φ = 1`. -/
def polyGrouplike : QuasiBialgebraStruct ℚ ℚ[X] := polyStruct (X ⊗ₜ[ℚ] X)

/-- The monoid algebra of `ℕ` is a quasi-bialgebra with `Φ = 1`. -/
theorem isQuasiBialgebra_polyGrouplike : polyGrouplike.IsQuasiBialgebra :=
  (isQuasiBialgebra_polyStruct_iff _).2 ⟨by simp, by simp, by simp⟩

/-- `ℚ[X]` with `Δ(X) = X ⊗ X + (X² - X) ⊗ (X² - X)`, `ε(X) = 1`, `Φ = 1`: the comultiplication
dual to the product `x ∗ y = x y + (x² - x)(y² - y)` on the line, which has the unit `1` and is
not associative. -/
def polyTwisted : QuasiBialgebraStruct ℚ ℚ[X] :=
  polyStruct (X ⊗ₜ[ℚ] X + (X ^ 2 - X) ⊗ₜ[ℚ] (X ^ 2 - X))

/-- `polyTwisted` satisfies every law of a quasi-bialgebra but quasi-coassociativity: the counit
laws, the pentagon and the normalisation of `Φ` hold. -/
theorem polyTwisted_laws :
    (∀ h, Algebra.TensorProduct.lid ℚ ℚ[X]
      (map polyTwisted.counit (.id ℚ ℚ[X]) (polyTwisted.comul h)) = h) ∧
    (∀ h, Algebra.TensorProduct.rid ℚ ℚ ℚ[X]
      (map (.id ℚ ℚ[X]) polyTwisted.counit (polyTwisted.comul h)) = h) ∧
    map (.id ℚ ℚ[X]) ((Algebra.TensorProduct.lid ℚ ℚ[X]).toAlgHom.comp
      (map polyTwisted.counit (.id ℚ ℚ[X]))) polyTwisted.assoc.val = 1 := by
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have key : (Algebra.TensorProduct.lid ℚ ℚ[X]).toAlgHom.comp
        ((map polyTwisted.counit (.id ℚ ℚ[X])).comp polyTwisted.comul) = AlgHom.id ℚ ℚ[X] :=
      Polynomial.algHom_ext (by simp [polyTwisted, polyStruct])
    exact AlgHom.congr_fun key h
  · have key : (Algebra.TensorProduct.rid ℚ ℚ ℚ[X]).toAlgHom.comp
        ((map (.id ℚ ℚ[X]) polyTwisted.counit).comp polyTwisted.comul) = AlgHom.id ℚ ℚ[X] :=
      Polynomial.algHom_ext (by simp [polyTwisted, polyStruct])
    exact AlgHom.congr_fun key h
  · simp [polyTwisted, polyStruct]

/-- `polyTwisted` is not a quasi-bialgebra: with `Φ = 1` quasi-coassociativity is
coassociativity, which fails at the point `(2, 2, 3)`, where `(2 ∗ 2) ∗ 3 = 360` and
`2 ∗ (2 ∗ 3) = 648`. -/
theorem not_isQuasiBialgebra_polyTwisted : ¬ polyTwisted.IsQuasiBialgebra := fun h => by
  have h₁ := congrArg (ev₃ 2 2 3) ((isQuasiBialgebra_polyStruct_iff _).1 h).1
  simp only [map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, aeval_X, ev₃_tmul,
    ev₃_assoc_tmul, ev₂_tmul, map_sub, map_pow] at h₁
  norm_num at h₁

/-- `X ↦ X²`, the algebra map of the monoid map `n ↦ 2 n` of `ℕ`, is a homomorphism of
quasi-bialgebras from the monoid algebra of `ℕ` to itself, and it is not the identity. -/
def homSquare : polyGrouplike.Hom polyGrouplike where
  toAlgHom := aeval (X ^ 2 : ℚ[X])
  map_comul x := by
    have key : polyGrouplike.comul.comp (aeval (X ^ 2 : ℚ[X])) =
        (map (aeval (X ^ 2 : ℚ[X])) (aeval (X ^ 2 : ℚ[X]))).comp polyGrouplike.comul :=
      Polynomial.algHom_ext (by simp [polyGrouplike, polyStruct, Algebra.TensorProduct.tmul_pow])
    exact AlgHom.congr_fun key x
  map_counit x := by
    have key : polyGrouplike.counit.comp (aeval (X ^ 2 : ℚ[X])) = polyGrouplike.counit :=
      Polynomial.algHom_ext (by simp [polyGrouplike, polyStruct])
    exact AlgHom.congr_fun key x
  map_assoc := by simp [polyGrouplike, polyStruct]

theorem homSquare_X : homSquare.toAlgHom X = X ^ 2 := by simp [homSquare]

/-- `p ↦ p(0)`, the algebra map `ℚ[X] → ℚ[X]` with `X ↦ 0`. -/
def polyEvalZero : ℚ[X] →ₐ[ℚ] ℚ[X] := aeval (0 : ℚ[X])

/-- `p ↦ p(0)` commutes with the comultiplication of the monoid algebra of `ℕ` and preserves
its associator `Φ = 1`. -/
theorem polyEvalZero_comul_assoc :
    (∀ p, polyGrouplike.comul (polyEvalZero p) =
      map polyEvalZero polyEvalZero (polyGrouplike.comul p)) ∧
    map polyEvalZero (map polyEvalZero polyEvalZero) polyGrouplike.assoc.val =
      polyGrouplike.assoc.val := by
  refine ⟨fun p => ?_, by simp [polyGrouplike, polyStruct]⟩
  have key : polyGrouplike.comul.comp polyEvalZero =
      (map polyEvalZero polyEvalZero).comp polyGrouplike.comul :=
    Polynomial.algHom_ext (by simp [polyGrouplike, polyStruct, polyEvalZero])
  exact AlgHom.congr_fun key p

/-- But `p ↦ p(0)` is not a homomorphism of quasi-bialgebras: it does not preserve the counit,
`ε(X) = 1` and `ε(0) = 0`. -/
theorem not_exists_hom_polyEvalZero :
    ¬ ∃ F : polyGrouplike.Hom polyGrouplike, F.toAlgHom = polyEvalZero := by
  rintro ⟨F, hF⟩
  have h := F.map_counit X
  rw [hF] at h
  simp [polyGrouplike, polyStruct, polyEvalZero] at h

/-- The algebra map `ℚ[X] → ℚ[X]` with `X ↦ (X + X²)/2`. -/
def polyAverage : ℚ[X] →ₐ[ℚ] ℚ[X] := aeval (C (1 / 2 : ℚ) * (X + X ^ 2))

/-- `X ↦ (X + X²)/2` commutes with the counit of the monoid algebra of `ℕ` and preserves its
associator `Φ = 1`. -/
theorem polyAverage_counit_assoc :
    (∀ p, polyGrouplike.counit (polyAverage p) = polyGrouplike.counit p) ∧
    map polyAverage (map polyAverage polyAverage) polyGrouplike.assoc.val =
      polyGrouplike.assoc.val := by
  refine ⟨fun p => ?_, by simp [polyGrouplike, polyStruct]⟩
  have key : polyGrouplike.counit.comp polyAverage = polyGrouplike.counit :=
    Polynomial.algHom_ext (by simp [polyGrouplike, polyStruct, polyAverage]; norm_num)
  exact AlgHom.congr_fun key p

/-- But `X ↦ (X + X²)/2` is not a homomorphism of quasi-bialgebras: it does not commute with
the comultiplication, as the average of two group-like elements is not group-like (the two
sides of `map_comul` at `X` take the values `10` and `9` at the point `(2, 2)`). -/
theorem not_exists_hom_polyAverage :
    ¬ ∃ F : polyGrouplike.Hom polyGrouplike, F.toAlgHom = polyAverage := by
  rintro ⟨F, hF⟩
  have h := congrArg (ev₂ 2 2) (F.map_comul X)
  rw [hF] at h
  simp only [polyGrouplike, polyStruct, polyAverage, aeval_X, map_mul, map_add, map_pow,
    aeval_C, Algebra.TensorProduct.map_tmul, ev₂_tmul, AlgHom.commutes] at h
  norm_num at h

end QuasiHopfPolynomialModels

end

noncomputable section

open scoped TensorProduct
open Algebra.TensorProduct (map includeLeft includeRight)

namespace QuasiBialgebraStruct

variable {k H : Type*} [CommSemiring k] [Semiring H] [Algebra k H]

/-- The first antipode sum on a pure tensor: `a ⊗ b ↦ S(a) α b`. -/
theorem antipodeLeftMap_tmul (S : H →ₐ[k] Hᵐᵒᵖ) (α a b : H) :
    antipodeLeftMap S α (a ⊗ₜ[k] b) = (S a).unop * α * b := by
  simp [antipodeLeftMap]

/-- The second antipode sum on a pure tensor: `a ⊗ b ↦ a β S(b)`. -/
theorem antipodeRightMap_tmul (S : H →ₐ[k] Hᵐᵒᵖ) (β a b : H) :
    antipodeRightMap S β (a ⊗ₜ[k] b) = a * β * (S b).unop := by
  simp [antipodeRightMap]

/-- The antihomomorphism `x ↦ u S(x) u⁻¹`, for an antihomomorphism `S` and a unit `u`. -/
def conjAntihom (S : H →ₐ[k] Hᵐᵒᵖ) (u : Hˣ) : H →ₐ[k] Hᵐᵒᵖ where
  toFun x := MulOpposite.op (u * (S x).unop * ↑u⁻¹)
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul, MulOpposite.unop_mul, ← MulOpposite.op_mul]
    congr 1
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_mul]
  commutes' r := by
    rw [S.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op, ← Algebra.commutes,
      mul_assoc, Units.mul_inv, mul_one]

variable {Q : QuasiBialgebraStruct k H}

/-- If `(S, α, β)` is an antipode and `u` is a unit of `H`, then `(u S(-) u⁻¹, u α, β u⁻¹)` is an
antipode: the elements `α` and `β` stand on the sides where conjugating `S` is absorbed. -/
theorem IsAntipode.conjAntihom {S : H →ₐ[k] Hᵐᵒᵖ} {α β : H} (h : Q.IsAntipode S α β) (u : Hˣ) :
    Q.IsAntipode (conjAntihom S u) (u * α) (β * ↑u⁻¹) := by
  have hL : antipodeLeftMap (QuasiBialgebraStruct.conjAntihom S u) (u * α) =
      LinearMap.mulLeft k (u : H) ∘ₗ antipodeLeftMap S α := by
    refine TensorProduct.ext' fun a b => ?_
    simp [antipodeLeftMap, QuasiBialgebraStruct.conjAntihom, mul_assoc]
  have hR : antipodeRightMap (QuasiBialgebraStruct.conjAntihom S u) (β * ↑u⁻¹) =
      LinearMap.mulRight k (↑u⁻¹ : H) ∘ₗ antipodeRightMap S β := by
    refine TensorProduct.ext' fun a b => ?_
    simp [antipodeRightMap, QuasiBialgebraStruct.conjAntihom, mul_assoc]
  refine ⟨fun a => ?_, fun a => ?_, ?_, ?_⟩
  · rw [hL, LinearMap.comp_apply, h.left, LinearMap.mulLeft_apply, mul_smul_comm]
  · rw [hR, LinearMap.comp_apply, h.right, LinearMap.mulRight_apply, smul_mul_assoc]
  · have key : LinearMap.mul' k H ∘ₗ TensorProduct.map (LinearMap.mulRight k (β * ↑u⁻¹))
        (antipodeLeftMap (QuasiBialgebraStruct.conjAntihom S u) (u * α)) =
        LinearMap.mul' k H ∘ₗ TensorProduct.map (LinearMap.mulRight k β) (antipodeLeftMap S α) := by
      rw [hL]
      refine TensorProduct.ext' fun x y => ?_
      simp [mul_assoc]
    exact (LinearMap.congr_fun key Q.assoc.val).trans h.assoc_left
  · have key : LinearMap.mul' k H ∘ₗ TensorProduct.map (LinearMap.mulRight k (u * α) ∘ₗ
          (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ
            (QuasiBialgebraStruct.conjAntihom S u).toLinearMap)
          (antipodeRightMap (QuasiBialgebraStruct.conjAntihom S u) (β * ↑u⁻¹)) =
        LinearMap.mulLeft k (u : H) ∘ₗ LinearMap.mulRight k (↑u⁻¹ : H) ∘ₗ LinearMap.mul' k H ∘ₗ
          TensorProduct.map (LinearMap.mulRight k α ∘ₗ
            (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap)
            (antipodeRightMap S β) := by
      rw [hR]
      refine TensorProduct.ext' fun x y => ?_
      simp [QuasiBialgebraStruct.conjAntihom, mul_assoc]
    have h2 := LinearMap.congr_fun key Q.assoc⁻¹.val
    simp only [LinearMap.comp_apply] at h2
    rw [h2, h.assoc_right]
    simp

end QuasiBialgebraStruct

namespace QuasiHopfAntipodeModels

open QuasiHopfSanity QuasiHopfSanity.Omega HopfAlgebraQuasiHopfModels

/-- The order of the factors in `S(a) α b`, on `2 × 2` matrices with the transpose for `S`: for
`a = b = E₀₁` and `α = E₀₀` the value is `E₁₀ E₀₀ E₀₁ = E₁₁`, while every other arrangement of
`a`, `α`, `b` and the transpose gives `0`. -/
theorem antipodeLeftMap_transpose :
    QuasiBialgebraStruct.antipodeLeftMap (Matrix.transposeAlgEquiv (Fin 2) ℚ ℚ).toAlgHom
      (Matrix.single 0 0 1) (Matrix.single 0 1 1 ⊗ₜ[ℚ] Matrix.single 0 1 1) =
        Matrix.single 1 1 (1 : ℚ) := by
  simp [QuasiBialgebraStruct.antipodeLeftMap]

/-- The order of the factors in `a β S(b)`, on `2 × 2` matrices with the transpose for `S`: for
`a = b = E₁₀` and `β = E₀₀` the value is `E₁₀ E₀₀ E₀₁ = E₁₁`, while every other arrangement of
`a`, `β`, `b` and the transpose gives `0`. -/
theorem antipodeRightMap_transpose :
    QuasiBialgebraStruct.antipodeRightMap (Matrix.transposeAlgEquiv (Fin 2) ℚ ℚ).toAlgHom
      (Matrix.single 0 0 1) (Matrix.single 1 0 1 ⊗ₜ[ℚ] Matrix.single 1 0 1) =
        Matrix.single 1 1 (1 : ℚ) := by
  simp [QuasiBialgebraStruct.antipodeRightMap]

/-- Non-instance: on `ℚ × ℚ` with `Δ(x) = 1 ⊗ x`, `ε = fst` and `Φ = 1`, the triple
`(x ↦ ε(x) 1, 1, 1)` satisfies `Σ a₍₁₎ β S(a₍₂₎) = ε(a) β` and both identities with `Φ`, but not
`Σ S(a₍₁₎) α a₍₂₎ = ε(a) α`. -/
theorem not_isAntipode_Q2 :
    ¬ Q2.IsAntipode ((Algebra.ofId ℚ (ℚ × ℚ)ᵐᵒᵖ).comp (AlgHom.fst ℚ ℚ ℚ)) 1 1 := fun h => by
  have h' := h.left ((0, 1) : ℚ × ℚ)
  simp [Q2, QuasiBialgebraStruct.antipodeLeftMap, Prod.ext_iff] at h'

/-- Non-instance: on `ℚ × ℚ` with `Δ(x) = x ⊗ 1`, `ε = fst` and `Φ = 1`, the triple
`(x ↦ ε(x) 1, 1, 1)` satisfies `Σ S(a₍₁₎) α a₍₂₎ = ε(a) α` and both identities with `Φ`, but not
`Σ a₍₁₎ β S(a₍₂₎) = ε(a) β`. -/
theorem not_isAntipode_includeLeft :
    ¬ (⟨includeLeft, AlgHom.fst ℚ ℚ ℚ, 1⟩ : QuasiBialgebraStruct ℚ (ℚ × ℚ)).IsAntipode
      ((Algebra.ofId ℚ (ℚ × ℚ)ᵐᵒᵖ).comp (AlgHom.fst ℚ ℚ ℚ)) 1 1 := fun h => by
  have h' := h.right ((0, 1) : ℚ × ℚ)
  simp [QuasiBialgebraStruct.antipodeRightMap, Prod.ext_iff] at h'

/-- The idempotent `e = (1 - g)/2` of `ℚ[ℤ/2]` is not a zero divisor of `2`. -/
theorem two_mul_e_ne_zero : (2 : HC) * e ≠ 0 := fun h => by
  have h' := congrArg (MonoidAlgebra.lift ℚ ℚ C₂ sign) h
  rw [map_mul, sign_e, map_zero, map_ofNat] at h'
  norm_num at h'

/-- Omega has no antipode of the form `(S, 1, 1)`, whatever the antihomomorphism `S`: the
elements `α`, `β` of an antipode cannot be taken to be `1` as for a Hopf algebra. -/
theorem not_isAntipode_omega_one_one (S : HC →ₐ[ℚ] HCᵐᵒᵖ) : ¬ omega.IsAntipode S 1 1 := fun h => by
  have h1 := h.left e
  have h2 := h.assoc_left
  simp only [omega, quasiBialgebra_prepWitness, comul_e, map_add,
    QuasiBialgebraStruct.antipodeLeftMap] at h1
  simp at h1
  simp only [omega, quasiBialgebra_prepWitness, assocOmega, P, map_sub, map_add,
    QuasiBialgebraStruct.antipodeLeftMap] at h2
  simp [Algebra.TensorProduct.one_def] at h2
  rw [counit_e', zero_smul] at h1
  exact two_mul_e_ne_zero (by
    linear_combination 2 * e * h1 + h2 + (2 * (S e).unop - 2) * e_mul_e)

open Polynomial in
/-- Non-instance: `ℚ[X]` with `X` group-like (`Δ(X) = X ⊗ X`, `ε(X) = 1`, `Φ = 1`) is a
quasi-bialgebra, indeed a bialgebra, but not a quasi-Hopf algebra: an antipode would make `X`
invertible. -/
theorem not_isQuasiHopf_polyGrouplike :
    ¬ QuasiHopfPolynomialModels.polyGrouplike.IsQuasiHopf := by
  rintro ⟨-, S, α, β, h, -⟩
  have h1 := h.left X
  have h2 := h.assoc_left
  simp [QuasiHopfPolynomialModels.polyGrouplike, QuasiHopfPolynomialModels.polyStruct,
    QuasiBialgebraStruct.antipodeLeftMap] at h1
  simp [QuasiHopfPolynomialModels.polyGrouplike, QuasiHopfPolynomialModels.polyStruct,
    QuasiBialgebraStruct.antipodeLeftMap, Algebra.TensorProduct.one_def] at h2
  have h3 : (S X).unop * X = 1 := by
    linear_combination β * h1 + (1 - (S X).unop * X) * h2
  have h4 := congrArg (Polynomial.eval 0) h3
  simp at h4

/-- The triple `(S, g⁻¹, 1)`, with `S` the antipode of the group algebra, is an antipode of
`ℚ[ℤ]` with `Φ = g ⊗ 1 ⊗ 1`. -/
theorem isAntipode_Q3 : Q3.IsAntipode (HopfAlgebra.antipodeAlgHomOp ℚ HG)
    (MonoidAlgebra.of ℚ Gm g⁻¹) 1 := by
  have hS : (MulOpposite.opLinearEquiv ℚ).symm.toLinearMap ∘ₗ
      (HopfAlgebra.antipodeAlgHomOp ℚ HG).toLinearMap = HopfAlgebra.antipode ℚ := by
    ext x; simp
  refine ⟨fun a => ?_, fun a => ?_, ?_, ?_⟩
  · have hL : QuasiBialgebraStruct.antipodeLeftMap (HopfAlgebra.antipodeAlgHomOp ℚ HG)
        (MonoidAlgebra.of ℚ Gm g⁻¹) = LinearMap.mulRight ℚ (MonoidAlgebra.of ℚ Gm g⁻¹) ∘ₗ
          LinearMap.mul' ℚ HG ∘ₗ LinearMap.rTensor HG (HopfAlgebra.antipode ℚ) := by
      refine TensorProduct.ext' fun x y => ?_
      simp [QuasiBialgebraStruct.antipodeLeftMap, mul_right_comm]
    dsimp only [Q3, Bialgebra.toQuasiBialgebraStruct]
    rw [hL, LinearMap.comp_apply, LinearMap.comp_apply, Bialgebra.comulAlgHom_apply,
      HopfAlgebra.mul_antipode_rTensor_comul_apply, LinearMap.mulRight_apply,
      ← Algebra.smul_def]
    rfl
  · dsimp only [Q3, Bialgebra.toQuasiBialgebraStruct]
    rw [QuasiBialgebraStruct.antipodeRightMap, hS, LinearMap.mulRight_one]
    exact (HopfAlgebra.mul_antipode_lTensor_comul_apply (R := ℚ) a).trans
      (Algebra.algebraMap_eq_smul_one _)
  · simp [Q3, Φg, QuasiBialgebraStruct.antipodeLeftMap, Algebra.TensorProduct.one_def]
    exact MonoidAlgebra.one_def.symm
  · simp [Q3, Φg, QuasiBialgebraStruct.antipodeRightMap, Algebra.TensorProduct.one_def]
    exact MonoidAlgebra.one_def.symm

/-- Non-instance: `ℚ[ℤ]` with `Φ = g ⊗ 1 ⊗ 1` has the antipode `(S, g⁻¹, 1)` of `isAntipode_Q3`,
with `S` bijective, but it is not a quasi-Hopf algebra, because it is not a quasi-bialgebra. -/
theorem not_isQuasiHopf_Q3 : ¬ Q3.IsQuasiHopf := fun h => not_isQuasiBialgebra_Q3 h.1

end QuasiHopfAntipodeModels

end

noncomputable section

open scoped TensorProduct
open Algebra.TensorProduct (map includeLeft includeRight)

namespace QuasiHopfLink

universe u v

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [Algebra k H]

/-- The reassociation `((H ⊗ H) ⊗ H) ⊗ H ≃ H ⊗ (H ⊗ (H ⊗ H))`. -/
def assoc₄ (k : Type u) (H : Type v) [CommRing k] [Ring H] [Algebra k H] :
    ((H ⊗[k] H) ⊗[k] H) ⊗[k] H ≃ₐ[k] H ⊗[k] (H ⊗[k] (H ⊗[k] H)) :=
  (Algebra.TensorProduct.assoc k k k (H ⊗[k] H) H H).trans
    (Algebra.TensorProduct.assoc k k k H H (H ⊗[k] H))

variable (Δ : H →ₐ[k] H ⊗[k] H)

theorem assoc₄_comulLast (t : (H ⊗[k] H) ⊗[k] H) :
    assoc₄ k H (Hopf.comulLast (H ⊗[k] H) Δ t) =
      map (.id k H) (map (.id k H) Δ) (Algebra.TensorProduct.assoc k k k H H H t) := by
  induction t with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u c =>
    induction u with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul a b =>
      simp only [Hopf.comulLast_tmul, Algebra.TensorProduct.assoc_tmul,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, assoc₄, AlgEquiv.trans_apply,
        AlgEquiv.apply_symm_apply]

theorem assoc₄_map_map_comul (t : (H ⊗[k] H) ⊗[k] H) :
    assoc₄ k H (map (map Δ (.id k H)) (.id k H) t) =
      Algebra.TensorProduct.assoc k k k H H (H ⊗[k] H)
        (map Δ (.id k (H ⊗[k] H)) (Algebra.TensorProduct.assoc k k k H H H t)) := by
  induction t with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u c =>
    induction u with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul a b =>
      simp only [Algebra.TensorProduct.assoc_tmul,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, assoc₄, AlgEquiv.trans_apply]

theorem assoc₄_map_map_includeRight (t : (H ⊗[k] H) ⊗[k] H) :
    assoc₄ k H (map (map (includeRight : H →ₐ[k] H ⊗[k] H) (.id k H)) (.id k H) t) =
      (1 : H) ⊗ₜ[k] Algebra.TensorProduct.assoc k k k H H H t := by
  induction t with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.tmul_add]
  | tmul u c =>
    induction u with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy, TensorProduct.tmul_add]
    | tmul a b =>
      simp [assoc₄]

theorem assoc₄_map_comulLast (t : (H ⊗[k] H) ⊗[k] H) :
    assoc₄ k H (map (Hopf.comulLast H Δ) (.id k H) t) =
      map (.id k H) (Algebra.TensorProduct.assoc k k k H H H).toAlgHom
        (map (.id k H) (map Δ (.id k H)) (Algebra.TensorProduct.assoc k k k H H H t)) := by
  induction t with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u c =>
    induction u with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul a b =>
      simp only [Hopf.comulLast_tmul, Algebra.TensorProduct.assoc_tmul,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, assoc₄, AlgEquiv.trans_apply]
      generalize Δ b = x
      induction x with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hx, hy]
      | tmul b₁ b₂ => simp

theorem assoc₄_tmul_one (t : (H ⊗[k] H) ⊗[k] H) :
    assoc₄ k H (t ⊗ₜ[k] (1 : H)) =
      map (.id k H) (Algebra.TensorProduct.assoc k k k H H H).toAlgHom
        (Algebra.TensorProduct.assoc k k k H (H ⊗[k] H) H
          (Algebra.TensorProduct.assoc k k k H H H t ⊗ₜ[k] (1 : H))) := by
  induction t with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.add_tmul]
  | tmul u c =>
    induction u with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul a b =>
      simp [assoc₄]

variable (ε : H →ₐ[k] k)

/-- The associator of `Hopf.QuasiBialgebra`, in `(H ⊗ H) ⊗ H`, moved to `H ⊗ (H ⊗ H)`. -/
def assocUnit (Φ : ((H ⊗[k] H) ⊗[k] H)ˣ) : (H ⊗[k] (H ⊗[k] H))ˣ :=
  Units.mapEquiv (Algebra.TensorProduct.assoc k k k H H H).toMulEquiv Φ

theorem assocUnit_val (Φ : ((H ⊗[k] H) ⊗[k] H)ˣ) :
    (assocUnit Φ).val = Algebra.TensorProduct.assoc k k k H H H Φ.val := rfl

theorem assocUnit_inv_val (Φ : ((H ⊗[k] H) ⊗[k] H)ˣ) :
    (assocUnit Φ)⁻¹.val = Algebra.TensorProduct.assoc k k k H H H Φ⁻¹.val := rfl

/-- Quasi-coassociativity in the two bracketings. -/
theorem comul_comul_iff (Φ : ((H ⊗[k] H) ⊗[k] H)ˣ) (h : H) :
    map (.id k H) Δ (Δ h) = (assocUnit Φ).val *
        Algebra.TensorProduct.assoc k k k H H H (map Δ (.id k H) (Δ h)) * (assocUnit Φ)⁻¹.val ↔
      Hopf.comulLast H Δ (Δ h) * Φ.val = Φ.val * map Δ (.id k H) (Δ h) := by
  have h1 : Algebra.TensorProduct.assoc k k k H H H (Hopf.comulLast H Δ (Δ h)) =
      map (.id k H) Δ (Δ h) := by simp [Hopf.comulLast]
  rw [Units.eq_mul_inv_iff_mul_eq, assocUnit_val, ← h1, ← map_mul, ← map_mul]
  exact (Algebra.TensorProduct.assoc k k k H H H).injective.eq_iff

/-- The pentagon identity in the two bracketings. -/
theorem pentagon_iff (Φ : ((H ⊗[k] H) ⊗[k] H)ˣ) :
    map (.id k H) (map (.id k H) Δ) (assocUnit Φ).val *
        Algebra.TensorProduct.assoc k k k H H (H ⊗[k] H)
          (map Δ (.id k (H ⊗[k] H)) (assocUnit Φ).val) =
      ((1 : H) ⊗ₜ[k] (assocUnit Φ).val) *
        map (.id k H) (Algebra.TensorProduct.assoc k k k H H H).toAlgHom
          (map (.id k H) (map Δ (.id k H)) (assocUnit Φ).val) *
        map (.id k H) (Algebra.TensorProduct.assoc k k k H H H).toAlgHom
          (Algebra.TensorProduct.assoc k k k H (H ⊗[k] H) H ((assocUnit Φ).val ⊗ₜ[k] (1 : H))) ↔
      Hopf.comulLast (H ⊗[k] H) Δ Φ.val * map (map Δ (.id k H)) (.id k H) Φ.val =
        map (map (includeRight : H →ₐ[k] H ⊗[k] H) (.id k H)) (.id k H) Φ.val *
          map (Hopf.comulLast H Δ) (.id k H) Φ.val * Φ.val ⊗ₜ[k] (1 : H) := by
  rw [assocUnit_val, ← assoc₄_comulLast, ← assoc₄_map_map_comul, ← assoc₄_map_map_includeRight,
    ← assoc₄_map_comulLast, ← assoc₄_tmul_one, ← map_mul, ← map_mul, ← map_mul]
  exact (assoc₄ k H).injective.eq_iff

/-- The normalisation `(id ⊗ ε ⊗ id)(Φ) = 1 ⊗ 1` in the two bracketings. -/
theorem assoc_counit_iff (Φ : ((H ⊗[k] H) ⊗[k] H)ˣ) :
    map (.id k H) ((Algebra.TensorProduct.lid k H).toAlgHom.comp (map ε (.id k H)))
        (assocUnit Φ).val = 1 ↔
      map ((Algebra.TensorProduct.rid k k H).toAlgHom.comp (map (.id k H) ε)) (.id k H)
        Φ.val = 1 := by
  have key : ∀ t : (H ⊗[k] H) ⊗[k] H,
      map (.id k H) ((Algebra.TensorProduct.lid k H).toAlgHom.comp (map ε (.id k H)))
        (Algebra.TensorProduct.assoc k k k H H H t) =
      map ((Algebra.TensorProduct.rid k k H).toAlgHom.comp (map (.id k H) ε)) (.id k H) t := by
    intro t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul u c =>
      induction u with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul a b => simp [TensorProduct.smul_tmul]
  rw [assocUnit_val, key]

/-- The data of `QuasiBialgebraStruct` underlying a `Hopf.QuasiBialgebra`: the same `Δ` and `ε`,
and the associator moved from `(H ⊗ H) ⊗ H` to `H ⊗ (H ⊗ H)`. -/
def toStruct (Q : Hopf.QuasiBialgebra k H) : QuasiBialgebraStruct k H :=
  ⟨Q.comul, Q.counit, assocUnit Q.associator⟩

/-- Link with `Hopf.QuasiBialgebra`, whose fields are the four conditions in the left bracketing:
its data satisfy `QuasiBialgebraStruct.IsQuasiBialgebra`. -/
theorem isQuasiBialgebra_toStruct (Q : Hopf.QuasiBialgebra k H) :
    (toStruct Q).IsQuasiBialgebra :=
  ⟨fun h => (comul_comul_iff Q.comul Q.associator h).2 (Q.comul_associator h),
    (pentagon_iff Q.comul Q.associator).2 Q.pentagon, Q.counit_comul, Q.comul_counit,
    (assoc_counit_iff Q.counit Q.associator).2 Q.counit_associator⟩

/-- Link with `Hopf.QuasiBialgebra`: the passage to the data loses nothing. -/
theorem toStruct_injective : Function.Injective (toStruct (k := k) (H := H)) := by
  rintro ⟨Δ, ε, Φ, _, _, _, _, _⟩ ⟨Δ', ε', Φ', _, _, _, _, _⟩ h
  have h1 : Δ = Δ' := congrArg QuasiBialgebraStruct.comul h
  have h2 : ε = ε' := congrArg QuasiBialgebraStruct.counit h
  have h3 : Φ = Φ' := (Units.mapEquiv
    (Algebra.TensorProduct.assoc k k k H H H).toMulEquiv).injective
      (congrArg QuasiBialgebraStruct.assoc h)
  subst h1 h2 h3
  rfl

/-- Link with `Hopf.QuasiBialgebra`: data that satisfy `QuasiBialgebraStruct.IsQuasiBialgebra` are
those of a `Hopf.QuasiBialgebra`, so that the two notions of quasi-bialgebra agree. -/
theorem exists_toStruct_eq {Q' : QuasiBialgebraStruct k H} (h : Q'.IsQuasiBialgebra) :
    ∃ Q : Hopf.QuasiBialgebra k H, toStruct Q = Q' := by
  obtain ⟨Δ, ε, Φ⟩ := Q'
  have hΦ : assocUnit (Units.mapEquiv (Algebra.TensorProduct.assoc k k k H H H).symm.toMulEquiv Φ)
      = Φ := Units.ext ((Algebra.TensorProduct.assoc k k k H H H).apply_symm_apply _)
  refine ⟨⟨Δ, ε, Units.mapEquiv (Algebra.TensorProduct.assoc k k k H H H).symm.toMulEquiv Φ,
    fun x => (comul_comul_iff Δ _ x).1 ?_, (pentagon_iff Δ _).1 ?_, h.counit_left, h.counit_right,
    (assoc_counit_iff ε _).1 ?_⟩, ?_⟩
  · rw [hΦ]; exact h.comul_comul x
  · rw [hΦ]; exact h.pentagon
  · rw [hΦ]; exact h.assoc_counit
  · simp only [toStruct, hΦ]

/-- Link with `Hopf.QuasiBialgebra.IsHom`: the homomorphisms of the two notions of
quasi-bialgebra are the same maps. -/
theorem isHom_iff {H' : Type*} [Ring H'] [Algebra k H'] (Q : Hopf.QuasiBialgebra k H)
    (Q' : Hopf.QuasiBialgebra k H') (f : H →ₐ[k] H') :
    Q.IsHom Q' f ↔ ∃ F : (toStruct Q).Hom (toStruct Q'), F.toAlgHom = f := by
  have key : ∀ t : (H ⊗[k] H) ⊗[k] H, map f (map f f)
      (Algebra.TensorProduct.assoc k k k H H H t) =
        Algebra.TensorProduct.assoc k k k H' H' H' (map (map f f) f t) := by
    intro t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul u c =>
      induction u with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul a b => simp
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨f, h1, h2, by
      change map f (map f f) (Algebra.TensorProduct.assoc k k k H H H Q.associator.val) =
        Algebra.TensorProduct.assoc k k k H' H' H' Q'.associator.val
      rw [key, h3]⟩, rfl⟩
  · rintro ⟨F, rfl⟩
    refine ⟨F.map_comul, F.map_counit, (Algebra.TensorProduct.assoc k k k H' H' H').injective ?_⟩
    rw [← key]
    exact F.map_assoc

/-- Link with `Hopf.QuasiBialgebra.IsAntipode`, where `S` is a linear map with `S(1) = 1` and
`S(ab) = S(b) S(a)`: the antipodes of the two notions are the same triples. -/
theorem isAntipode_toStruct_iff (Q : Hopf.QuasiBialgebra k H) (S : H →ₐ[k] Hᵐᵒᵖ) (α β : H) :
    (toStruct Q).IsAntipode S α β ↔
      Q.IsAntipode ((MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap) α β := by
  have key₁ : ∀ t : (H ⊗[k] H) ⊗[k] H, LinearMap.mul' k H
      (TensorProduct.map (LinearMap.mulRight k β) (QuasiBialgebraStruct.antipodeLeftMap S α)
        (Algebra.TensorProduct.assoc k k k H H H t)) =
      Hopf.mulInsertThree LinearMap.id β
        ((MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap) α LinearMap.id t := by
    intro t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul u c =>
      induction u with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul a b => simp [QuasiBialgebraStruct.antipodeLeftMap, mul_assoc]
  have key₂ : ∀ t : (H ⊗[k] H) ⊗[k] H, LinearMap.mul' k H
      (TensorProduct.map (LinearMap.mulRight k α ∘ₗ
          (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap)
        (QuasiBialgebraStruct.antipodeRightMap S β)
        (Algebra.TensorProduct.assoc k k k H H H t)) =
      Hopf.mulInsertThree ((MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap) α
        LinearMap.id β ((MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap) t := by
    intro t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul u c =>
      induction u with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul a b => simp [QuasiBialgebraStruct.antipodeRightMap, mul_assoc]
  constructor
  · intro h
    refine ⟨by simp, fun a b => by simp, h.left, h.right, ?_, ?_⟩
    · rw [← key₁]; exact h.assoc_left
    · rw [← key₂]; exact h.assoc_right
  · rintro ⟨-, -, h3, h4, h5, h6⟩
    exact ⟨h3, h4, (key₁ _).trans h5, (key₂ _).trans h6⟩

/-- Link with `Hopf.QuasiBialgebra.IsQuasiHopf`: the two notions of quasi-Hopf algebra agree. -/
theorem isQuasiHopf_toStruct_iff (Q : Hopf.QuasiBialgebra k H) :
    (toStruct Q).IsQuasiHopf ↔ Q.IsQuasiHopf := by
  constructor
  · rintro ⟨-, S, α, β, hS, hbij⟩
    exact ⟨_, α, β, (isAntipode_toStruct_iff Q S α β).1 hS,
      (MulOpposite.opLinearEquiv k).symm.bijective.comp hbij⟩
  · rintro ⟨S, α, β, hS, hbij⟩
    have hS' : (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ
        (AlgHom.ofLinearMap ((MulOpposite.opLinearEquiv k).toLinearMap ∘ₗ S)
          (by simp [hS.1]) (fun a b => by simp [hS.2.1])).toLinearMap = S :=
      LinearMap.ext fun x => rfl
    refine ⟨isQuasiBialgebra_toStruct Q, AlgHom.ofLinearMap
      ((MulOpposite.opLinearEquiv k).toLinearMap ∘ₗ S) (by simp [hS.1])
      (fun a b => by simp [hS.2.1]), α, β, (isAntipode_toStruct_iff Q _ α β).2 ?_, ?_⟩
    · rw [hS']; exact hS
    · exact (MulOpposite.opLinearEquiv k).bijective.comp hbij

end QuasiHopfLink

end
