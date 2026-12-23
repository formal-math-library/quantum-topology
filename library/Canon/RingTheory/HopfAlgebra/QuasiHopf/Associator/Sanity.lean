import Canon.RingTheory.HopfAlgebra.QuasiHopf.Associator
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.Module
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.Algebra.Lie.Classical

noncomputable section

open scoped TensorProduct
open Algebra.TensorProduct (map includeLeft includeRight productMap)
open CategoryTheory MonoidalCategory

universe w v u

namespace AssociatorSanity

/-- The identity quasi-fiber functor on `Vec_fd`, `J = id`, `F(1) = k`. -/
def idFiber : QuasiFiberFunctor ℚ (FGModuleCat.{0} ℚ) where
  toFunctor := 𝟭 _
  unitIso := Iso.refl _
  tensorIso := NatIso.ofComponents (fun _ => Iso.refl _) (by intros; simp)

/-- Multiplication by `2` as an automorphism of `X ∈ Vec_fd`. -/
def scaleIso (X : FGModuleCat.{0} ℚ) : X ≅ X where
  hom := (2 : ℚ) • 𝟙 X
  inv := (2 : ℚ)⁻¹ • 𝟙 X
  hom_inv_id := by
    simp only [Linear.comp_smul, Category.comp_id, smul_smul]; norm_num
  inv_hom_id := by
    simp only [Linear.comp_smul, Category.comp_id, smul_smul]; norm_num

/-- The identity functor on `Vec_fd` with `J_{X,Y} = 2 · id`, `F(1) = k`. -/
def scaledFiber : QuasiFiberFunctor ℚ (FGModuleCat.{0} ℚ) where
  toFunctor := 𝟭 _
  unitIso := Iso.refl _
  tensorIso := NatIso.ofComponents (fun XY => scaleIso (XY.1 ⊗ XY.2))
    (by intros; simp [scaleIso, Linear.smul_comp, Linear.comp_smul])

/-- The twist `2 · id` of `F ⊠ F` for `F = idFiber`. -/
def scaleTwist : idFiber.toFunctor.prod idFiber.toFunctor ⋙ tensor (FGModuleCat.{0} ℚ) ≅
    idFiber.toFunctor.prod idFiber.toFunctor ⋙ tensor (FGModuleCat.{0} ℚ) :=
  NatIso.ofComponents (fun XY => scaleIso (XY.1 ⊗ XY.2))
    (by intros; simp [scaleIso, idFiber, Linear.smul_comp, Linear.comp_smul])

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (F : QuasiFiberFunctor k C)

/-- The identity fiber functor on `Vec_fd` is normalized. -/
theorem isNormalized_idFiber : idFiber.IsNormalized :=
  ⟨fun X => (Iso.hom_inv_id (λ_ X)).symm.trans (by simp [idFiber]),
    fun X => (Iso.hom_inv_id (ρ_ X)).symm.trans (by simp [idFiber])⟩

/-- `(id, 2 · id)` is not normalized: `J_{1,1} = 2 ≠ 1` for `F`'s own `F(1) = k`. -/
theorem not_isNormalized_scaledFiber : ¬ scaledFiber.IsNormalized := by
  intro h
  have h1 : (2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ (FGModuleCat.{0} ℚ)) =
      𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) ▷ 𝟙_ (FGModuleCat.{0} ℚ) ≫ (λ_ _).hom ≫ (λ_ _).inv :=
    h.1 (𝟙_ _)
  rw [id_whiskerRight, Category.id_comp, Iso.hom_inv_id] at h1
  have h2 := congrArg (fun f : (𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ (FGModuleCat.{0} ℚ) ⟶
      𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ (FGModuleCat.{0} ℚ)) => TensorProduct.lid ℚ ℚ
    (((forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).map f).hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)))) h1
  simp only [Functor.map_smul, ModuleCat.hom_smul, LinearMap.smul_apply] at h2
  change TensorProduct.lid ℚ ℚ ((2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) =
    TensorProduct.lid ℚ ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) at h2
  norm_num [TensorProduct.lid_tmul] at h2

/-- `(id, id)` and `(id, 2 · id)` are twist equivalent, by the twist `2 · id`. -/
theorem twistEquivalent_idFiber_scaledFiber : idFiber.TwistEquivalent scaledFiber := by
  refine ⟨scaleTwist, ?_⟩
  unfold scaledFiber QuasiFiberFunctor.twistBy idFiber
  congr 1

/-- Twist equivalence is symmetric: `(F, J ∘ T)` is `(F, J)` twisted back by `T⁻¹`. -/
theorem twistEquivalent_symm {F₁ F₂ : QuasiFiberFunctor k C} (h : F₁.TwistEquivalent F₂) :
    F₂.TwistEquivalent F₁ := by
  obtain ⟨T, rfl⟩ := h
  refine ⟨T.symm, ?_⟩
  cases F₁
  simp [QuasiFiberFunctor.twistBy]

/-- Between normalized quasi-fiber functors the twist is normalized: `T_{1,X} = T_{X,1} = id`. -/
theorem twistBy_normalized {T} (hF : F.IsNormalized) (hT : (F.twistBy T).IsNormalized) (X : C) :
    T.hom.app (𝟙_ C, X) = 𝟙 _ ∧ T.hom.app (X, 𝟙_ C) = 𝟙 _ := by
  have h1 := hT.1 X
  have h2 := hT.2 X
  simp only [QuasiFiberFunctor.twistBy, Iso.trans_hom, NatTrans.comp_app] at h1 h2
  rw [← hF.1 X] at h1
  rw [← hF.2 X] at h2
  exact ⟨(cancel_mono _).mp (h1.trans (Category.id_comp _).symm),
    (cancel_mono _).mp (h2.trans (Category.id_comp _).symm)⟩

/-- Twist equivalence keeps `F(1) ≅ k`: `(id, id)` with `F(1) = k` is not twist equivalent to
`(id, id)` with `F(1) ≅ k` given by `2 · id`. -/
theorem not_twistEquivalent_idFiber_scaleIso :
    ¬ idFiber.TwistEquivalent { idFiber with unitIso := scaleIso _ } := by
  rintro ⟨T, h⟩
  unfold QuasiFiberFunctor.twistBy at h
  injection h with _ h1 _
  have h2 := congrArg (fun f : 𝟙_ (FGModuleCat.{0} ℚ) ≅ 𝟙_ (FGModuleCat.{0} ℚ) =>
    f.hom.hom.hom (1 : ℚ)) h1
  change (2 : ℚ) • (1 : ℚ) = 1 at h2
  norm_num at h2

/-- Diagram (5.20): `(id ⊗ J_{Y,Z}) ∘ J_{X,Y⊗Z} ∘ Φ = F(a) ∘ J_{X⊗Y,Z} ∘ (J_{X,Y} ⊗ id) ∘ α⁻¹`. -/
theorem associator_hom_app_comp (X Y Z : C) :
    F.associator.hom.app (X, Y, Z) ≫ F.toFunctor.obj X ◁ F.tensorIso.hom.app (Y, Z) ≫
      F.tensorIso.hom.app (X, Y ⊗ Z) =
    (α_ _ _ _).inv ≫ F.tensorIso.hom.app (X, Y) ▷ F.toFunctor.obj Z ≫
      F.tensorIso.hom.app (X ⊗ Y, Z) ≫ F.toFunctor.map (α_ X Y Z).hom := by
  simp only [QuasiFiberFunctor.associator, NatIso.ofComponents_hom_app, Iso.trans_hom,
    Iso.symm_hom, whiskerRightIso_hom, Iso.app_hom, Functor.mapIso_hom, Iso.app_inv,
    whiskerLeftIso_hom, Category.assoc]
  dsimp only [Functor.prod_obj]
  rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id_app]
  simp only [Functor.comp_obj, Functor.prod_obj, tensor_obj, whiskerLeft_id, Category.id_comp,
    Iso.inv_hom_id_app, Category.comp_id]

/-- `Φ = 1` exactly when `J` satisfies the monoidal structure axiom (`F` is a fiber functor). -/
theorem associator_hom_app_eq_id_iff :
    (∀ X Y Z : C, F.associator.hom.app (X, Y, Z) = 𝟙 _) ↔
      ∀ X Y Z : C, F.tensorIso.hom.app (X, Y) ▷ F.toFunctor.obj Z ≫
        F.tensorIso.hom.app (X ⊗ Y, Z) ≫ F.toFunctor.map (α_ X Y Z).hom =
      (α_ _ _ _).hom ≫ F.toFunctor.obj X ◁ F.tensorIso.hom.app (Y, Z) ≫
        F.tensorIso.hom.app (X, Y ⊗ Z) := by
  constructor
  · intro h X Y Z
    have e := associator_hom_app_comp F X Y Z
    rw [h, Category.id_comp] at e
    rw [← Iso.inv_comp_eq]
    exact e.symm
  · intro h X Y Z
    have e := associator_hom_app_comp F X Y Z
    rw [h] at e
    simp only [Functor.prod_obj, Iso.inv_hom_id_assoc] at e
    exact (cancel_mono (F.toFunctor.obj X ◁ F.tensorIso.hom.app (Y, Z) ≫
      F.tensorIso.hom.app (X, Y ⊗ Z))).mp (by simpa using e)

/-- The identity fiber functor on `Vec_fd` has trivial associator. -/
theorem associator_idFiber (X Y Z : FGModuleCat.{0} ℚ) :
    idFiber.associator.hom.app (X, Y, Z) = 𝟙 _ :=
  (associator_hom_app_eq_id_iff idFiber).mpr (fun X Y Z => by simp [idFiber]) X Y Z

/-- The comparison `End(G) ⊗ End(H) → End(G ⊠ H)` on `a ⊗ b` is `(a_X ⊗ b_Y)_{X,Y}`. -/
theorem endTensorEnd_tmul_app {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D]
    [MonoidalLinear k D] (G : C₁ ⥤ D) (H : C₂ ⥤ D) (a : End G) (b : End H) (XY : C₁ × C₂) :
    (G.endTensorEnd H (a ⊗ₜ[k] b)).app XY = a.app XY.1 ⊗ₘ b.app XY.2 := by
  rw [Functor.endTensorEnd, Algebra.TensorProduct.lift_tmul, tensorHom_def']
  rfl

/-- The three-fold comparison sends `a ⊗ (b ⊗ c)` to `(a_X ⊗ (b_Y ⊗ c_Z))_{X,Y,Z}`. -/
theorem endTensorComparison₃_tmul_app (a b c : End F.toFunctor) (X Y Z : C) :
    (F.endTensorComparison₃ (a ⊗ₜ[k] (b ⊗ₜ[k] c))).app (X, Y, Z) =
      a.app X ⊗ₘ (b.app Y ⊗ₘ c.app Z) := by
  rw [QuasiFiberFunctor.endTensorComparison₃, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, endTensorEnd_tmul_app, QuasiFiberFunctor.endTensorComparison₂,
    endTensorEnd_tmul_app]

/-- The comparison `End(F)^{⊗3} → End(F^{⊠3})` sends `Φ ∈ End(F)^{⊗3}` to the automorphism
`associator` of `F^{⊠3}` (the one of diagram (5.20)). -/
theorem endTensorComparison₃_endAssoc (h : Function.Bijective F.endTensorComparison₃) :
    F.endTensorComparison₃ (F.endAssoc h).val = F.associator.hom :=
  (AlgEquiv.ofBijective _ h).apply_symm_apply _

/-- For the identity fiber functor on `Vec_fd` (`J = id`), `Δ̂(a)_{X,Y} = a_{X⊗Y}`. -/
theorem endComul_idFiber_app (a : End idFiber.toFunctor) (X Y : FGModuleCat.{0} ℚ) :
    (idFiber.endComul a).app (X, Y) = a.app (X ⊗ Y) := by
  change 𝟙 _ ≫ a.app (X ⊗ Y) ≫ 𝟙 _ = _
  simp

/-- The counit `ε(a)` is the scalar by which `a_1` acts on `F(1) ≅ k`, for every quasi-fiber
functor: `F(1) ≅ k` conjugates `a_1` to `ε(a) · id`. -/
theorem endCounit_smul (a : End F.toFunctor) :
    F.unitIso.inv ≫ a.app (𝟙_ C) ≫ F.unitIso.hom = F.endCounit a • 𝟙 _ := by
  ext1
  refine LinearMap.ext fun x => ?_
  change (F.unitIso.inv ≫ a.app (𝟙_ C) ≫ F.unitIso.hom).hom.hom x =
    (F.unitIso.inv ≫ a.app (𝟙_ C) ≫ F.unitIso.hom).hom.hom (1 : k) • x
  generalize F.unitIso.inv ≫ a.app (𝟙_ C) ≫ F.unitIso.hom = φ
  have h := φ.hom.hom.map_smul x (1 : k)
  simp only [smul_eq_mul, mul_one] at h ⊢
  change φ.hom.hom x = _
  rw [h, mul_comm]

/-- The comparison `End(F) ⊗ End(F) → End(F ⊠ F)` sends `Δ(a)` to `Δ̂(a) = J⁻¹ a_{X⊗Y} J`. -/
theorem endTensorComparison₂_comul (h₂ : Function.Bijective F.endTensorComparison₂)
    (h₃ : Function.Bijective F.endTensorComparison₃) (a : End F.toFunctor) :
    F.endTensorComparison₂ ((F.endQuasiBialgebraStruct h₂ h₃).comul a) = F.endComul a :=
  (AlgEquiv.ofBijective _ h₂).apply_symm_apply _

attribute [local instance] LieRing.ofAssociativeRing

/-- The elementary matrix `E_ij ∈ 𝔤𝔩₃(ℚ)`. -/
abbrev E (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℚ := Matrix.single i j 1

/-- In the Heisenberg Lie algebra (`a ↦ E₀₁`, `b ↦ E₁₂`) `log Φ_BN` is `(1/24) [a, b]`. -/
theorem barNatanLogAssociator_heisenberg :
    FreeLieAlgebra.lift ℚ ![E 0 1, E 1 2] barNatanLogAssociator = (1 / 24 : ℚ) • E 0 2 := by
  have hab : ⁅E 0 1, E 1 2⁆ = E 0 2 := by simp [E, Ring.lie_def]
  have hba : ⁅E 1 2, E 0 1⁆ = -E 0 2 := by simp [E, Ring.lie_def]
  have h1 : ⁅E 0 1, E 0 2⁆ = 0 := by simp [E, Ring.lie_def]
  have h2 : ⁅E 1 2, E 0 2⁆ = 0 := by simp [E, Ring.lie_def]
  simp only [barNatanLogAssociator, map_sub, map_add, map_smul, LieHom.map_lie,
    FreeLieAlgebra.lift_of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hab, hba, h1, h2,
    lie_neg, lie_zero, neg_zero, smul_zero, sub_zero, add_zero]
  module

/-- Swapping `a ↔ b` negates `log Φ_BN` (the inversion relation `Φ(b, a) Φ(a, b) = 1`). -/
theorem barNatanLogAssociator_swap :
    FreeLieAlgebra.lift ℚ ![FreeLieAlgebra.of ℚ (1 : Fin 2), FreeLieAlgebra.of ℚ 0]
      barNatanLogAssociator = -barNatanLogAssociator := by
  simp only [barNatanLogAssociator, map_sub, map_add, map_smul, LieHom.map_lie,
    FreeLieAlgebra.lift_of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [neg_sub]

/-- For a group `G`, the antipode `x ↦ x⁻¹` of `ℚ[G]` as an algebra map to `ℚ[G]ᵐᵒᵖ`. -/
def groupAntipode (G : Type*) [Group G] : MonoidAlgebra ℚ G →ₐ[ℚ] (MonoidAlgebra ℚ G)ᵐᵒᵖ :=
  MonoidAlgebra.lift ℚ (MonoidAlgebra ℚ G)ᵐᵒᵖ G
    { toFun := fun x => MulOpposite.op (MonoidAlgebra.of ℚ G x⁻¹)
      map_one' := by simp only [inv_one, MonoidAlgebra.of_apply, MulOpposite.op_eq_one_iff,
        MonoidAlgebra.one_def]
      map_mul' := fun x y => by
        simp only [mul_inv_rev, MonoidAlgebra.of_apply, ← MulOpposite.op_mul,
          MonoidAlgebra.single_mul_single, mul_one] }

/-- `S(x) = x⁻¹` on the basis of `ℚ[G]`. -/
theorem groupAntipode_single {G : Type*} [Group G] (x : G) :
    MulOpposite.unop (groupAntipode G (MonoidAlgebra.single x 1)) = MonoidAlgebra.single x⁻¹ 1 := by
  simp only [groupAntipode, MonoidAlgebra.of_apply, MonoidAlgebra.lift_single, MonoidHom.coe_mk,
    OneHom.coe_mk, one_smul, MulOpposite.unop_op]

/-- `S ∘ S = id` on `ℚ[G]`. -/
theorem groupAntipode_involutive {G : Type*} [Group G] (a : MonoidAlgebra ℚ G) :
    MulOpposite.unop (groupAntipode G (MulOpposite.unop (groupAntipode G a))) = a := by
  induction a using MonoidAlgebra.induction_on with
  | of x => simp only [MonoidAlgebra.of_apply, groupAntipode_single, inv_inv]
  | add f g hf hg => simp only [map_add, MulOpposite.unop_add, hf, hg]
  | smul r f hf => simp only [map_smul, MulOpposite.unop_smul, hf]

/-- `S : ℚ[G] → ℚ[G]ᵐᵒᵖ` is bijective. -/
theorem groupAntipode_bijective (G : Type*) [Group G] : Function.Bijective (groupAntipode G) :=
  ⟨fun a b h => by
    rw [← groupAntipode_involutive a, h, groupAntipode_involutive],
   fun y => ⟨MulOpposite.unop (groupAntipode G (MulOpposite.unop y)), by
    rw [← MulOpposite.op_unop (groupAntipode G _), groupAntipode_involutive, MulOpposite.op_unop]⟩⟩

/-- For `z ∈ G` central with `z² = 1`, `(x ↦ x⁻¹, z, z)` is an antipode of `ℚ[G]`
(`Φ = 1`): the antipode `(S, 1, 1)` twisted by the central unit `z`. -/
theorem isAntipode_groupAntipode {G : Type*} [Group G] (z : G) (hz : ∀ x, x * z = z * x)
    (hzz : z * z = 1) :
    (Bialgebra.toQuasiBialgebraStruct ℚ (MonoidAlgebra ℚ G)).IsAntipode (groupAntipode G)
      (MonoidAlgebra.of ℚ G z) (MonoidAlgebra.of ℚ G z) where
  left a := by
    induction a using MonoidAlgebra.induction_on with
    | of x =>
      simp only [Bialgebra.toQuasiBialgebraStruct, QuasiBialgebraStruct.antipodeLeftMap]
      simp only [MonoidAlgebra.of_apply, Bialgebra.comulAlgHom_apply,
        MonoidAlgebra.isGroupLikeElem_single_one, IsGroupLikeElem.comul_eq_tmul_self,
        LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
        MulOpposite.coe_opLinearEquiv_symm, AlgHom.coe_toLinearMap, groupAntipode_single,
        LinearMap.mulRight_apply, MonoidAlgebra.single_mul_single, hz, mul_one, LinearMap.id_coe,
        id_eq, LinearMap.mul'_apply, mul_assoc, inv_mul_cancel, Bialgebra.counitAlgHom_apply,
        IsGroupLikeElem.counit_eq_one, one_smul]
    | add f g hf hg => simp only [map_add, hf, hg, add_smul]
    | smul r f hf => simp only [map_smul, hf, smul_eq_mul, mul_smul]
  right a := by
    induction a using MonoidAlgebra.induction_on with
    | of x =>
      simp only [Bialgebra.toQuasiBialgebraStruct, QuasiBialgebraStruct.antipodeRightMap]
      simp only [MonoidAlgebra.of_apply, Bialgebra.comulAlgHom_apply,
        MonoidAlgebra.isGroupLikeElem_single_one, IsGroupLikeElem.comul_eq_tmul_self,
        LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul, LinearMap.mulRight_apply,
        MonoidAlgebra.single_mul_single, hz, mul_one, LinearEquiv.coe_coe,
        MulOpposite.coe_opLinearEquiv_symm, AlgHom.coe_toLinearMap, groupAntipode_single,
        LinearMap.mul'_apply, mul_inv_cancel_right, Bialgebra.counitAlgHom_apply,
        IsGroupLikeElem.counit_eq_one, one_smul]
    | add f g hf hg => simp only [map_add, hf, hg, add_smul]
    | smul r f hf => simp only [map_smul, hf, smul_eq_mul, mul_smul]
  assoc_left := by
    simp only [MonoidAlgebra.of_apply, QuasiBialgebraStruct.antipodeLeftMap,
      Bialgebra.toQuasiBialgebraStruct, Units.val_one, Algebra.TensorProduct.one_def,
      TensorProduct.map_tmul, LinearMap.mulRight_apply, one_mul, LinearMap.coe_comp,
      Function.comp_apply, LinearEquiv.coe_coe, MulOpposite.coe_opLinearEquiv_symm,
      AlgHom.coe_toLinearMap, map_one, MulOpposite.unop_one, LinearMap.id_coe, id_eq,
      LinearMap.mul'_apply, mul_one, MonoidAlgebra.single_mul_single, hzz]
    rfl
  assoc_right := by
    simp only [MonoidAlgebra.of_apply, QuasiBialgebraStruct.antipodeRightMap,
      Bialgebra.toQuasiBialgebraStruct, inv_one, Units.val_one, Algebra.TensorProduct.one_def,
      TensorProduct.map_tmul, LinearMap.coe_comp, LinearEquiv.coe_coe,
      MulOpposite.coe_opLinearEquiv_symm, AlgHom.coe_toLinearMap, Function.comp_apply, map_one,
      MulOpposite.unop_one, LinearMap.mulRight_apply, one_mul, LinearMap.mul'_apply, mul_one,
      MonoidAlgebra.single_mul_single, hzz]
    rfl

/-- For `z ≠ 1`, `z ∉ ℚ · 1` in `ℚ[G]`. -/
theorem of_not_mem_bot {G : Type*} [Group G] (z : G) (h1 : z ≠ 1) :
    MonoidAlgebra.of ℚ G z ∉ (⊥ : Subalgebra ℚ (MonoidAlgebra ℚ G)) := by
  intro h
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp h
  have e := congrArg (fun f : MonoidAlgebra ℚ G => f.coeff z) hc
  simp only [MonoidAlgebra.coe_algebraMap, Algebra.algebraMap_self, RingHom.coe_id,
    Function.comp_apply, id_eq, MonoidAlgebra.coeff_single, ne_eq, h1.symm, not_false_eq_true,
    Finsupp.single_eq_of_ne', MonoidAlgebra.of_apply, Finsupp.single_eq_same, zero_ne_one] at e

/-- `H` itself is a quasi-Hopf subalgebra. -/
theorem isQuasiHopfSubalgebra_top {k H : Type*} [CommRing k] [Ring H] [Algebra k H]
    (Q : QuasiBialgebraStruct k H) (S : H →ₐ[k] Hᵐᵒᵖ) (α β : H) :
    Q.IsQuasiHopfSubalgebra S α β ⊤ := by
  have hv : Function.Surjective (⊤ : Subalgebra k H).val := fun x => ⟨⟨x, Algebra.mem_top⟩, rfl⟩
  have h2 : Function.Surjective (map (⊤ : Subalgebra k H).val (⊤ : Subalgebra k H).val) :=
    Algebra.TensorProduct.map_surjective (f := (⊤ : Subalgebra k H).val)
      (g := (⊤ : Subalgebra k H).val) hv hv
  have h3 : ∀ y, y ∈ (map (⊤ : Subalgebra k H).val
      (map (⊤ : Subalgebra k H).val (⊤ : Subalgebra k H).val)).range := fun y =>
    (AlgHom.mem_range _).mpr (Algebra.TensorProduct.map_surjective (f := (⊤ : Subalgebra k H).val)
      (g := map (⊤ : Subalgebra k H).val (⊤ : Subalgebra k H).val) hv h2 y)
  exact ⟨fun x _ => (AlgHom.mem_range _).mpr (h2 _), fun _ _ => Algebra.mem_top, h3 _, h3 _,
    Algebra.mem_top, Algebra.mem_top⟩

/-- For a bialgebra (`Φ = 1`) the scalars `k · 1` are a quasi-Hopf subalgebra, for every `S` and
scalar `α, β`. -/
theorem isQuasiHopfSubalgebra_bot_bialgebra {k H : Type*} [CommSemiring k] [Semiring H]
    [Bialgebra k H] (S : H →ₐ[k] Hᵐᵒᵖ) {α β : H} (hα : α ∈ (⊥ : Subalgebra k H))
    (hβ : β ∈ (⊥ : Subalgebra k H)) :
    (Bialgebra.toQuasiBialgebraStruct k H).IsQuasiHopfSubalgebra S α β ⊥ := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, hα, hβ⟩
  · obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ c
  · obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx
    rw [AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op]
    exact Subalgebra.algebraMap_mem _ c
  · exact Subalgebra.one_mem _
  · rw [show (Bialgebra.toQuasiBialgebraStruct k H).assoc = 1 from rfl, inv_one]
    exact Subalgebra.one_mem _

/-- Test, ⸢if⸣: for any quasi-bialgebra data with `Φ = 1` (no law assumed), any `S` and scalar
`α, β`, the scalars `k · 1` are a quasi-Hopf subalgebra. -/
theorem isQuasiHopfSubalgebra_bot_of_assoc_eq_one {k H : Type*} [CommSemiring k] [Semiring H]
    [Algebra k H] (Q : QuasiBialgebraStruct k H) (S : H →ₐ[k] Hᵐᵒᵖ) {α β : H}
    (hα : α ∈ (⊥ : Subalgebra k H)) (hβ : β ∈ (⊥ : Subalgebra k H)) (hΦ : Q.assoc = 1) :
    Q.IsQuasiHopfSubalgebra S α β ⊥ := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, hα, hβ⟩
  · obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ c
  · obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx
    rw [AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op]
    exact Subalgebra.algebraMap_mem _ c
  · rw [hΦ]
    exact Subalgebra.one_mem _
  · rw [hΦ, inv_one]
    exact Subalgebra.one_mem _

/-- Test, ⸢only if⸣: for a quasi-bialgebra, if `k · 1` is a quasi-Hopf subalgebra then
`Φ = 1 ⊗ 1 ⊗ 1` (`Φ = c · 1` and `(id ⊗ ε ⊗ id)(Φ) = 1 ⊗ 1` force `c · 1 = 1`). Stated over any
commutative semiring `k`, in particular over a field. -/
theorem assoc_eq_one_of_isQuasiHopfSubalgebra_bot {k H : Type*} [CommSemiring k] [Semiring H]
    [Algebra k H] (Q : QuasiBialgebraStruct k H) (hQ : Q.IsQuasiBialgebra) (S : H →ₐ[k] Hᵐᵒᵖ)
    (α β : H) (h : Q.IsQuasiHopfSubalgebra S α β ⊥) : Q.assoc = 1 := by
  have h2 : (map (⊥ : Subalgebra k H).val (⊥ : Subalgebra k H).val).range = ⊥ := by
    rw [Algebra.TensorProduct.map_range, AlgHom.range_comp, AlgHom.range_comp,
      Subalgebra.range_val, Algebra.map_bot, Algebra.map_bot, bot_sup_eq]
  have h3 : (map (⊥ : Subalgebra k H).val
      (map (⊥ : Subalgebra k H).val (⊥ : Subalgebra k H).val)).range = ⊥ := by
    rw [Algebra.TensorProduct.map_range, AlgHom.range_comp, AlgHom.range_comp,
      Subalgebra.range_val, h2, Algebra.map_bot, Algebra.map_bot, bot_sup_eq]
  have hΦ := h.2.2.1
  rw [h3] at hΦ
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hΦ
  have e := hQ.assoc_counit
  rw [← hc, AlgHom.commutes] at e
  ext1
  rw [Units.val_one, ← hc, ← (includeRight : H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H)).commutes c, e,
    map_one]

/-- The unit `(1, 2)` of `ℚ × ℚ`. -/
def u : (ℚ × ℚ)ˣ := ⟨(1, 2), (1, 1 / 2), by ext <;> norm_num, by ext <;> norm_num⟩

/-- `ℚ × ℚ` with `Δ(x) = 1 ⊗ x`, `ε = fst`, `Φ = (1, 2) ⊗ 1 ⊗ 1`. -/
def Qp : QuasiBialgebraStruct ℚ (ℚ × ℚ) :=
  ⟨includeRight, AlgHom.fst ℚ ℚ ℚ,
    Units.map (includeLeft : ℚ × ℚ →ₐ[ℚ] (ℚ × ℚ) ⊗[ℚ] ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ))).toMonoidHom u⟩

/-- `k · 1` is not a quasi-Hopf subalgebra when `Φ ∉ k · 1 ⊗ 1 ⊗ 1` (the second half of the
condition fails in general). -/
theorem not_isQuasiHopfSubalgebra_bot (S : ℚ × ℚ →ₐ[ℚ] (ℚ × ℚ)ᵐᵒᵖ) (α β : ℚ × ℚ) :
    ¬ Qp.IsQuasiHopfSubalgebra S α β ⊥ := by
  rintro ⟨-, -, h, -⟩
  obtain ⟨y, hy⟩ := (AlgHom.mem_range _).mp h
  have key : ∀ f g : (⊥ : Subalgebra ℚ (ℚ × ℚ)) →ₐ[ℚ] ℚ, f = g := fun f g => AlgHom.ext fun x => by
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp x.2
    obtain rfl : x = algebraMap ℚ _ c := Subtype.ext hc.symm
    rw [f.commutes, g.commutes]
  have key2 : ∀ f g : (⊥ : Subalgebra ℚ (ℚ × ℚ)) ⊗[ℚ] (⊥ : Subalgebra ℚ (ℚ × ℚ)) →ₐ[ℚ] ℚ,
      f = g := fun f g => Algebra.TensorProduct.ext (key _ _) (key _ _)
  have key3 : ∀ f g : (⊥ : Subalgebra ℚ (ℚ × ℚ)) ⊗[ℚ] ((⊥ : Subalgebra ℚ (ℚ × ℚ)) ⊗[ℚ]
      (⊥ : Subalgebra ℚ (ℚ × ℚ))) →ₐ[ℚ] ℚ, f = g :=
    fun f g => Algebra.TensorProduct.ext (key _ _) (key2 _ _)
  have e := congrArg (fun f => f y)
    (key3 ((productMap (AlgHom.fst ℚ ℚ ℚ) (productMap (AlgHom.fst ℚ ℚ ℚ) (AlgHom.fst ℚ ℚ ℚ))).comp
      (map (⊥ : Subalgebra ℚ (ℚ × ℚ)).val (map (⊥ : Subalgebra ℚ (ℚ × ℚ)).val
        (⊥ : Subalgebra ℚ (ℚ × ℚ)).val)))
      ((productMap (AlgHom.snd ℚ ℚ ℚ) (productMap (AlgHom.fst ℚ ℚ ℚ) (AlgHom.fst ℚ ℚ ℚ))).comp
      (map (⊥ : Subalgebra ℚ (ℚ × ℚ)).val (map (⊥ : Subalgebra ℚ (ℚ × ℚ)).val
        (⊥ : Subalgebra ℚ (ℚ × ℚ)).val))))
  simp only [AlgHom.comp_apply, hy] at e
  norm_num [Qp, u, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.productMap_apply_tmul] at e

/-- Closure under the antipode takes in `α, β`: on `ℚ[ℤ/2]` (`Φ = 1`) there is an antipode
`(S, α, β)` with `S` bijective for which `ℚ · 1` is not a quasi-Hopf subalgebra:
`(x ↦ x⁻¹, g, g)`, `g` the generator, `g ∉ ℚ · 1`. -/
theorem exists_isAntipode_not_isQuasiHopfSubalgebra_bot :
    ∃ (S : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₐ[ℚ]
        (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))ᵐᵒᵖ)
      (α β : MonoidAlgebra ℚ (Multiplicative (ZMod 2))),
      (Bialgebra.toQuasiBialgebraStruct ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))).IsAntipode
        S α β ∧ Function.Bijective S ∧
      ¬ (Bialgebra.toQuasiBialgebraStruct ℚ
        (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))).IsQuasiHopfSubalgebra S α β ⊥ :=
  ⟨groupAntipode _, _, _, isAntipode_groupAntipode (Multiplicative.ofAdd (1 : ZMod 2))
    (fun x => mul_comm x _) (by decide), groupAntipode_bijective _,
    fun h => of_not_mem_bot (Multiplicative.ofAdd (1 : ZMod 2)) (by decide) h.2.2.2.2.1⟩

/-- The same on the non-commutative `ℚ[ℤ/2 × S₃]` (`Φ = 1`): the antipode `(x ↦ x⁻¹, z, z)`,
`z = (g, 1)` central of order `2`, `S` bijective, and `z ∉ ℚ · 1`. -/
theorem exists_isAntipode_not_isQuasiHopfSubalgebra_bot_nonabelian :
    ∃ (S : MonoidAlgebra ℚ (Multiplicative (ZMod 2) × Equiv.Perm (Fin 3)) →ₐ[ℚ]
        (MonoidAlgebra ℚ (Multiplicative (ZMod 2) × Equiv.Perm (Fin 3)))ᵐᵒᵖ)
      (α β : MonoidAlgebra ℚ (Multiplicative (ZMod 2) × Equiv.Perm (Fin 3))),
      (Bialgebra.toQuasiBialgebraStruct ℚ
        (MonoidAlgebra ℚ (Multiplicative (ZMod 2) × Equiv.Perm (Fin 3)))).IsAntipode S α β ∧
      Function.Bijective S ∧
      ¬ (Bialgebra.toQuasiBialgebraStruct ℚ
        (MonoidAlgebra ℚ (Multiplicative (ZMod 2) × Equiv.Perm (Fin 3)))).IsQuasiHopfSubalgebra
          S α β ⊥ :=
  ⟨groupAntipode _, _, _, isAntipode_groupAntipode
    ((Multiplicative.ofAdd (1 : ZMod 2), 1) : Multiplicative (ZMod 2) × Equiv.Perm (Fin 3))
    (fun x => Prod.ext (mul_comm _ _) ((mul_one _).trans (one_mul _).symm)) (by decide),
    groupAntipode_bijective _,
    fun h => of_not_mem_bot ((Multiplicative.ofAdd (1 : ZMod 2), 1) :
      Multiplicative (ZMod 2) × Equiv.Perm (Fin 3)) (by decide) h.2.2.2.2.1⟩

/-- A proper quasi-Hopf subalgebra holding a non-scalar `α = β`: on the non-commutative
`ℚ[ℤ/2 × S₃]` (`Φ = 1`), with the antipode `(x ↦ x⁻¹, z, z)`, `z = (g, 1)` central of order `2`,
`S` bijective, the image `K` of `ℚ[ℤ/2]` is a quasi-Hopf subalgebra, `K ≠ ⊤` and `z ∉ ℚ · 1`. -/
theorem exists_isAntipode_isQuasiHopfSubalgebra_ne_top :
    ∃ S : MonoidAlgebra ℚ (Multiplicative (ZMod 2) × Equiv.Perm (Fin 3)) →ₐ[ℚ]
        (MonoidAlgebra ℚ (Multiplicative (ZMod 2) × Equiv.Perm (Fin 3)))ᵐᵒᵖ,
      (∀ x, S (MonoidAlgebra.of ℚ _ x) = MulOpposite.op (MonoidAlgebra.of ℚ _ x⁻¹)) ∧
      Function.Bijective S ∧
      (Bialgebra.toQuasiBialgebraStruct ℚ
        (MonoidAlgebra ℚ (Multiplicative (ZMod 2) × Equiv.Perm (Fin 3)))).IsAntipode S
        (MonoidAlgebra.of ℚ _ (Multiplicative.ofAdd (1 : ZMod 2), (1 : Equiv.Perm (Fin 3))))
        (MonoidAlgebra.of ℚ _ (Multiplicative.ofAdd (1 : ZMod 2), (1 : Equiv.Perm (Fin 3)))) ∧
      (Bialgebra.toQuasiBialgebraStruct ℚ
        (MonoidAlgebra ℚ (Multiplicative (ZMod 2) × Equiv.Perm (Fin 3)))).IsQuasiHopfSubalgebra S
        (MonoidAlgebra.of ℚ _ (Multiplicative.ofAdd (1 : ZMod 2), (1 : Equiv.Perm (Fin 3))))
        (MonoidAlgebra.of ℚ _ (Multiplicative.ofAdd (1 : ZMod 2), (1 : Equiv.Perm (Fin 3))))
        (MonoidAlgebra.mapDomainAlgHom ℚ ℚ
          (MonoidHom.inl (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 3)))).range ∧
      (MonoidAlgebra.mapDomainAlgHom ℚ ℚ
          (MonoidHom.inl (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 3)))).range ≠ ⊤ ∧
      MonoidAlgebra.of ℚ _ (Multiplicative.ofAdd (1 : ZMod 2), (1 : Equiv.Perm (Fin 3))) ∉
        (⊥ : Subalgebra ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2) × Equiv.Perm (Fin 3)))) := by
  refine ⟨groupAntipode _, fun x => ?_, groupAntipode_bijective _,
    isAntipode_groupAntipode _
      (fun x => Prod.ext (mul_comm _ _) ((mul_one _).trans (one_mul _).symm)) (by decide),
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, of_not_mem_bot _ (by decide)⟩
  · apply MulOpposite.unop_injective
    rw [MonoidAlgebra.of_apply, groupAntipode_single, MulOpposite.unop_op, MonoidAlgebra.of_apply]
  · intro x hx
    obtain ⟨y, rfl⟩ := (AlgHom.mem_range _).mp hx
    clear hx
    induction y using MonoidAlgebra.induction_on with
    | of g =>
      refine (AlgHom.mem_range _).mpr
        ⟨⟨_, (AlgHom.mem_range _).mpr ⟨MonoidAlgebra.of ℚ _ g, rfl⟩⟩ ⊗ₜ
          ⟨_, (AlgHom.mem_range _).mpr ⟨MonoidAlgebra.of ℚ _ g, rfl⟩⟩, ?_⟩
      simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainAlgHom_apply,
        MonoidAlgebra.mapDomain_single, MonoidHom.inl_apply, Algebra.TensorProduct.map_tmul,
        Subalgebra.coe_val, Bialgebra.toQuasiBialgebraStruct, Bialgebra.comulAlgHom_apply,
        MonoidAlgebra.isGroupLikeElem_single_one, IsGroupLikeElem.comul_eq_tmul_self]
    | add f g hf hg => simpa only [map_add] using Subalgebra.add_mem _ hf hg
    | smul r f hf => simpa only [map_smul] using Subalgebra.smul_mem _ hf r
  · intro x hx
    obtain ⟨y, rfl⟩ := (AlgHom.mem_range _).mp hx
    clear hx
    induction y using MonoidAlgebra.induction_on with
    | of g =>
      refine (AlgHom.mem_range _).mpr ⟨MonoidAlgebra.of ℚ _ g⁻¹, ?_⟩
      simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainAlgHom_apply,
        MonoidAlgebra.mapDomain_single, MonoidHom.inl_apply, groupAntipode_single, Prod.inv_mk,
        inv_one]
    | add f g hf hg => simpa only [map_add, MulOpposite.unop_add] using Subalgebra.add_mem _ hf hg
    | smul r f hf => simpa only [map_smul, MulOpposite.unop_smul] using Subalgebra.smul_mem _ hf r
  · exact Subalgebra.one_mem _
  · rw [show (Bialgebra.toQuasiBialgebraStruct ℚ
      (MonoidAlgebra ℚ (Multiplicative (ZMod 2) × Equiv.Perm (Fin 3)))).assoc = 1 from rfl, inv_one]
    exact Subalgebra.one_mem _
  · exact (AlgHom.mem_range _).mpr ⟨MonoidAlgebra.of ℚ _ (Multiplicative.ofAdd (1 : ZMod 2)), by
      simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainAlgHom_apply,
        MonoidAlgebra.mapDomain_single, MonoidHom.inl_apply]⟩
  · exact (AlgHom.mem_range _).mpr ⟨MonoidAlgebra.of ℚ _ (Multiplicative.ofAdd (1 : ZMod 2)), by
      simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainAlgHom_apply,
        MonoidAlgebra.mapDomain_single, MonoidHom.inl_apply]⟩
  · intro h
    have hm : MonoidAlgebra.of ℚ (Multiplicative (ZMod 2) × Equiv.Perm (Fin 3))
        (1, Equiv.swap 0 1) ∈ (MonoidAlgebra.mapDomainAlgHom ℚ ℚ
          (MonoidHom.inl (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 3)))).range :=
      h ▸ Algebra.mem_top
    obtain ⟨y, hy⟩ := (AlgHom.mem_range _).mp hm
    have e := congrArg (fun f : MonoidAlgebra ℚ (Multiplicative (ZMod 2) × Equiv.Perm (Fin 3)) =>
      f.coeff (1, Equiv.swap 0 1)) hy
    simp only [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.coeff_mapDomain, Fin.isValue,
      MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at e
    rw [Finsupp.mapDomain_of_notMem_range] at e
    · exact zero_ne_one e
    · rintro ⟨g, hg⟩
      have h2 : (1 : Equiv.Perm (Fin 3)) = Equiv.swap 0 1 := congrArg Prod.snd hg
      exact absurd h2 (by decide)

/-- Near miss for `α ∈ K`: on `ℚ[ℤ/2]` (`Φ = 1`) some `(S, α, 1)`, with `β = 1 ∈ ℚ · 1`, leaves
`ℚ · 1` not a quasi-Hopf subalgebra (`α = g`). -/
theorem exists_not_isQuasiHopfSubalgebra_bot_left :
    ∃ (S : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₐ[ℚ]
        (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))ᵐᵒᵖ)
      (α : MonoidAlgebra ℚ (Multiplicative (ZMod 2))),
      ¬ (Bialgebra.toQuasiBialgebraStruct ℚ
        (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))).IsQuasiHopfSubalgebra S α 1 ⊥ :=
  ⟨groupAntipode _, _,
    fun h => of_not_mem_bot (Multiplicative.ofAdd (1 : ZMod 2)) (by decide) h.2.2.2.2.1⟩

/-- Near miss for `β ∈ K`: on `ℚ[ℤ/2]` (`Φ = 1`) some `(S, 1, β)`, with `α = 1 ∈ ℚ · 1`, leaves
`ℚ · 1` not a quasi-Hopf subalgebra (`β = g`). -/
theorem exists_not_isQuasiHopfSubalgebra_bot_right :
    ∃ (S : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₐ[ℚ]
        (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))ᵐᵒᵖ)
      (β : MonoidAlgebra ℚ (Multiplicative (ZMod 2))),
      ¬ (Bialgebra.toQuasiBialgebraStruct ℚ
        (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))).IsQuasiHopfSubalgebra S 1 β ⊥ :=
  ⟨groupAntipode _, _,
    fun h => of_not_mem_bot (Multiplicative.ofAdd (1 : ZMod 2)) (by decide) h.2.2.2.2.2⟩

/-- `(id, id)` on `Vec_fd` with `F(1) ≅ k` given by `2 · id`. -/
def unitScaledFiber : QuasiFiberFunctor ℚ (FGModuleCat.{0} ℚ) :=
  { idFiber with unitIso := scaleIso _ }

/-- The sign representation of `ℤˣ = {±1}` on `ℚ`: `u` acts by the scalar `u`. -/
def sgnRepAssoc : Action (FGModuleCat.{0} ℚ) ℤˣ where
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

/-- The forgetful functor on representations of `ℤˣ` over `ℚ`, `F(1) = k`, with the
twisted `J_{X,Y} = ρ_X(-1) ⊗ id_{F Y}` (natural in `X` and `Y`, not a tensor structure). -/
def signTwistFiber : QuasiFiberFunctor ℚ (Action (FGModuleCat.{0} ℚ) ℤˣ) where
  toFunctor := Action.forget _ _
  unitIso := Iso.refl _
  tensorIso := NatIso.ofComponents (fun XY => whiskerRightIso (XY.1.ρAut (-1)) XY.2.V) (by
    rintro ⟨X, Y⟩ ⟨X', Y'⟩ ⟨f, g⟩
    change (f.hom ⊗ₘ g.hom) ≫ X'.ρ (-1) ▷ Y'.V = X.ρ (-1) ▷ Y.V ≫ (f.hom ⊗ₘ g.hom)
    rw [MonoidalCategory.tensorHom_comp_whiskerRight,
      MonoidalCategory.whiskerRight_comp_tensorHom, f.comm])

/-- The action of `-1`, `a_X = ρ_X(-1)`, as an element of `End(F)` for the forgetful
functor of `signTwistFiber`. -/
def signTwistAction : End signTwistFiber.toFunctor where
  app X := X.ρ (-1)
  naturality _ _ f := (f.comm (-1)).symm

/-- Test for `IsNormalized`, on `Vec_fd = FGModuleCat ℚ` with the identity functor and
`F(1) = k`: with `J = id` the functor is normalized; with `J = 2 · id` it is not, since
`J_{1,1} = 2 · id ≠ id` while `F(1) ⊗ F(1) ≅ F(1)` through `F(1) = k` is the unitor. A
definition that holds always fails the second half, one that never holds the first.
Catalogue: qt-def-normalized-quasi-fiber-functor. -/
theorem test_isNormalized_idFiber_scaledFiber :
    idFiber.IsNormalized ∧ ¬ scaledFiber.IsNormalized := by
  refine ⟨⟨fun X => (Iso.hom_inv_id (λ_ X)).symm.trans (by simp [idFiber]),
    fun X => (Iso.hom_inv_id (ρ_ X)).symm.trans (by simp [idFiber])⟩, fun h => ?_⟩
  have h1 : (2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ (FGModuleCat.{0} ℚ)) =
      𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) ▷ 𝟙_ (FGModuleCat.{0} ℚ) ≫ (λ_ _).hom ≫ (λ_ _).inv :=
    h.1 (𝟙_ _)
  rw [MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.hom_inv_id] at h1
  have h2 := congrArg (fun f : (𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ (FGModuleCat.{0} ℚ) ⟶
      𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ (FGModuleCat.{0} ℚ)) => TensorProduct.lid ℚ ℚ
    (((forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).map f).hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)))) h1
  simp only [Functor.map_smul, ModuleCat.hom_smul, LinearMap.smul_apply] at h2
  change TensorProduct.lid ℚ ℚ ((2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) =
    TensorProduct.lid ℚ ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) at h2
  norm_num [TensorProduct.lid_tmul] at h2

/-- Test for `twistBy`: twisting `(id, J = id)` on `Vec_fd` by `T = 2 · id` gives `J ∘ T`
(the module's declared convention `J₂ = J₁ ∘ T`; EGNO),
whose component at `(k, k)` is
`id ∘ (2 · id) = 2 · id`. A `twistBy` that ignores `T` gives `id` there, the opposite convention
`J ∘ T⁻¹` gives `(1/2) · id`.
Catalogue: qt-def-twist-equivalence-of-quasi-fiber-functors. -/
theorem test_twistBy_scaleTwist_app :
    (idFiber.twistBy scaleTwist).tensorIso.hom.app
        (𝟙_ (FGModuleCat.{0} ℚ), 𝟙_ (FGModuleCat.{0} ℚ)) = (2 : ℚ) • 𝟙 _ := by
  change (2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ (FGModuleCat.{0} ℚ) : FGModuleCat.{0} ℚ) ≫
    𝟙 (𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ (FGModuleCat.{0} ℚ) : FGModuleCat.{0} ℚ) =
      (2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ (FGModuleCat.{0} ℚ) : FGModuleCat.{0} ℚ)
  rw [Category.comp_id]

/-- Test for `TwistEquivalent`, on `Vec_fd` with the identity functor: `(id, J = id)` and
`(id, J = 2 · id)` are twist equivalent, by the twist `T = 2 · id`; `(id, id)` with `F(1) = k`
and `(id, id)` with `F(1) ≅ k` given by `2 · id` are not, since a twist keeps `F(1) ≅ k`. A
relation that always holds fails the second half, one that asks a normalized twist the first.
Catalogue: qt-def-twist-equivalence-of-quasi-fiber-functors. -/
theorem test_twistEquivalent_scaledFiber_unitScaledFiber :
    idFiber.TwistEquivalent scaledFiber ∧ ¬ idFiber.TwistEquivalent unitScaledFiber := by
  constructor
  · refine ⟨scaleTwist, ?_⟩
    unfold scaledFiber QuasiFiberFunctor.twistBy idFiber
    congr 1
  · rintro ⟨T, h⟩
    unfold unitScaledFiber QuasiFiberFunctor.twistBy at h
    injection h with _ h1 _
    have h2 := congrArg (fun f : 𝟙_ (FGModuleCat.{0} ℚ) ≅ 𝟙_ (FGModuleCat.{0} ℚ) =>
      f.hom.hom.hom (1 : ℚ)) h1
    change (2 : ℚ) • (1 : ℚ) = 1 at h2
    norm_num at h2

/-- Test for `associator`, on representations of `ℤˣ = {±1}` over `ℚ` with the forgetful
functor and `J_{X,Y} = ρ_X(-1) ⊗ id` (`signTwistFiber`). Computed (not proved here) from the module's
formula for `Φ` (its reading of the source):
`Φ = (id ⊗ J_{Y,Z})⁻¹ J_{X,Y⊗Z}⁻¹ J_{X⊗Y,Z} (J_{X,Y} ⊗ id)` up to the associators, and
`J_{X⊗Y,Z} = ρ_X(-1) ⊗ ρ_Y(-1) ⊗ id`, so `Φ_{X,Y,Z} = ρ_X(-1) ⊗ id ⊗ id`; at `X` the sign
representation and `Y = Z = 1` this is `-1`. The identity, which every fiber functor gives,
fails here.
Catalogue: qt-con-associator. -/
theorem test_associator_signTwistFiber :
    signTwistFiber.associator.hom.app (sgnRepAssoc, 𝟙_ _, 𝟙_ _) = (-1 : ℚ) • 𝟙 _ := by
  simp only [QuasiFiberFunctor.associator, NatIso.ofComponents_hom_app, Iso.trans_hom,
    Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.app_hom, Iso.app_inv,
    Functor.mapIso_hom]
  rw [show signTwistFiber.toFunctor.map (α_ sgnRepAssoc (𝟙_ (Action (FGModuleCat.{0} ℚ) ℤˣ))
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

/-- Test for `endTensorLeft`: `G = H` the functor from the discrete category on `Bool` to
`Vec_fd` with both values `k`, and `a ∈ End(G)` the scalar `1` at `false`, `2` at `true`. `a ↦ (a_X ⊗ id_{H Y})` is `2 · id` at `(true, false)` and `id` at `(false, true)`; the map
`a ↦ (id ⊗ a_Y)` gives the reverse, and no map through the scalars gives two values.
Catalogue: qt-con-associator. -/
theorem test_endTensorLeft_discrete :
    ((Functor.endTensorLeft (k := ℚ) (Discrete.functor fun _ : Bool => 𝟙_ (FGModuleCat.{0} ℚ))
        (Discrete.functor fun _ : Bool => 𝟙_ (FGModuleCat.{0} ℚ)))
        (Discrete.natTrans fun b => (if b.as then 2 else 1 : ℚ) • 𝟙 _)).app
      (⟨true⟩, ⟨false⟩) = (2 : ℚ) • 𝟙 _ ∧
    ((Functor.endTensorLeft (k := ℚ) (Discrete.functor fun _ : Bool => 𝟙_ (FGModuleCat.{0} ℚ))
        (Discrete.functor fun _ : Bool => 𝟙_ (FGModuleCat.{0} ℚ)))
        (Discrete.natTrans fun b => (if b.as then 2 else 1 : ℚ) • 𝟙 _)).app
      (⟨false⟩, ⟨true⟩) = 𝟙 _ := by
  constructor
  · change ((2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) ▷ 𝟙_ (FGModuleCat.{0} ℚ) =
      (2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ (FGModuleCat.{0} ℚ) : FGModuleCat.{0} ℚ)
    rw [MonoidalLinear.smul_whiskerRight, MonoidalCategory.id_whiskerRight]
  · change ((1 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) ▷ 𝟙_ (FGModuleCat.{0} ℚ) =
      𝟙 (𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ (FGModuleCat.{0} ℚ) : FGModuleCat.{0} ℚ)
    rw [one_smul, MonoidalCategory.id_whiskerRight]

/-- Test for `endTensorRight`: `G = H` the functor from the discrete category on `Bool` to
`Vec_fd` with both values `k`, and `b ∈ End(H)` the scalar `1` at `false`, `2` at `true`. `b ↦ (id_{G X} ⊗ b_Y)` is `2 · id` at `(false, true)` and `id` at `(true, false)`; the
map `b ↦ (b_X ⊗ id)` gives the reverse, and no map through the scalars gives two values.
Catalogue: qt-con-associator. -/
theorem test_endTensorRight_discrete :
    ((Functor.endTensorRight (k := ℚ) (Discrete.functor fun _ : Bool => 𝟙_ (FGModuleCat.{0} ℚ))
        (Discrete.functor fun _ : Bool => 𝟙_ (FGModuleCat.{0} ℚ)))
        (Discrete.natTrans fun b => (if b.as then 2 else 1 : ℚ) • 𝟙 _)).app
      (⟨false⟩, ⟨true⟩) = (2 : ℚ) • 𝟙 _ ∧
    ((Functor.endTensorRight (k := ℚ) (Discrete.functor fun _ : Bool => 𝟙_ (FGModuleCat.{0} ℚ))
        (Discrete.functor fun _ : Bool => 𝟙_ (FGModuleCat.{0} ℚ)))
        (Discrete.natTrans fun b => (if b.as then 2 else 1 : ℚ) • 𝟙 _)).app
      (⟨true⟩, ⟨false⟩) = 𝟙 _ := by
  constructor
  · change 𝟙_ (FGModuleCat.{0} ℚ) ◁ ((2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) =
      (2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ (FGModuleCat.{0} ℚ) : FGModuleCat.{0} ℚ)
    rw [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id]
  · change 𝟙_ (FGModuleCat.{0} ℚ) ◁ ((1 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) =
      𝟙 (𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ (FGModuleCat.{0} ℚ) : FGModuleCat.{0} ℚ)
    rw [one_smul, MonoidalCategory.whiskerLeft_id]

/-- Test for `endTensorEnd`: `G = H` the functor from the discrete category on `Bool` to
`Vec_fd` with both values `k`, `a = (1, 2)` and `b = (1, 3)` (scalars at `false`, `true`). `a ⊗ b ↦ (a_X ⊗ b_Y)` is `2 · 3 = 6` times `id` at `(true, true)` and `2 · id` at
`(true, false)`; dropping `b` gives `2` at `(true, true)`, dropping `a` gives `3` and `1`.
Catalogue: qt-con-associator. -/
theorem test_endTensorEnd_discrete :
    ((Functor.endTensorEnd (k := ℚ) (Discrete.functor fun _ : Bool => 𝟙_ (FGModuleCat.{0} ℚ))
        (Discrete.functor fun _ : Bool => 𝟙_ (FGModuleCat.{0} ℚ)))
        ((Discrete.natTrans fun b => (if b.as then 2 else 1 : ℚ) • 𝟙 _) ⊗ₜ[ℚ]
          (Discrete.natTrans fun b => (if b.as then 3 else 1 : ℚ) • 𝟙 _))).app
      (⟨true⟩, ⟨true⟩) = (6 : ℚ) • 𝟙 _ ∧
    ((Functor.endTensorEnd (k := ℚ) (Discrete.functor fun _ : Bool => 𝟙_ (FGModuleCat.{0} ℚ))
        (Discrete.functor fun _ : Bool => 𝟙_ (FGModuleCat.{0} ℚ)))
        ((Discrete.natTrans fun b => (if b.as then 2 else 1 : ℚ) • 𝟙 _) ⊗ₜ[ℚ]
          (Discrete.natTrans fun b => (if b.as then 3 else 1 : ℚ) • 𝟙 _))).app
      (⟨true⟩, ⟨false⟩) = (2 : ℚ) • 𝟙 _ := by
  constructor
  · rw [endTensorEnd_tmul_app]
    change ((2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) ⊗ₘ ((3 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) =
      (6 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ (FGModuleCat.{0} ℚ) : FGModuleCat.{0} ℚ)
    rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, MonoidalCategory.id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.comp_id,
      smul_smul]
    norm_num
  · rw [endTensorEnd_tmul_app]
    change ((2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) ⊗ₘ ((1 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) =
      (2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ (FGModuleCat.{0} ℚ) : FGModuleCat.{0} ℚ)
    rw [one_smul, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
      Category.comp_id]

/-- Test for `endComul`, on `signTwistFiber` with `a = ρ(-1)`, `a_X = ρ_X(-1)`. 
`Δ̂(a)_{X,Y} = J_{X,Y}⁻¹ ρ_{X⊗Y}(-1) J_{X,Y} = ρ_X(-1) ⊗ ρ_Y(-1)` (`J` commutes with it): at
(sign, sign) it is `(-1)(-1) = 1`, at (sign, trivial) it is `-1`. The map `a ↦ a_X ⊗ id` gives
`-1` at (sign, sign); `a ↦ ε(a) · id` and `a ↦ id ⊗ a_Y` give `1` at (sign, trivial).
Catalogue: qt-con-associator. -/
theorem test_endComul_signTwistFiber :
    (signTwistFiber.endComul signTwistAction).app (sgnRepAssoc, sgnRepAssoc) = 𝟙 _ ∧
      (signTwistFiber.endComul signTwistAction).app (sgnRepAssoc, 𝟙_ _) = (-1 : ℚ) • 𝟙 _ := by
  constructor
  · change (((((-1 : ℤˣ) : ℤ) : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) ▷ 𝟙_ (FGModuleCat.{0} ℚ)) ≫
      ((((-1 : ℤˣ) : ℤ) : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) ⊗ₘ
        (((-1 : ℤˣ) : ℤ) : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) ≫
      ((((((-1 : ℤˣ)⁻¹ : ℤˣ) : ℤ) : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) ▷ 𝟙_ (FGModuleCat.{0} ℚ)) =
      𝟙 (𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ (FGModuleCat.{0} ℚ) : FGModuleCat.{0} ℚ)
    simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, MonoidalCategory.id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, Linear.comp_smul, Category.comp_id, smul_smul,
      Int.units_inv_eq_self, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    norm_num
  · change (((((-1 : ℤˣ) : ℤ) : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) ▷ 𝟙_ (FGModuleCat.{0} ℚ)) ≫
      ((((-1 : ℤˣ) : ℤ) : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) ⊗ₘ 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) ≫
      ((((((-1 : ℤˣ)⁻¹ : ℤˣ) : ℤ) : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) ▷ 𝟙_ (FGModuleCat.{0} ℚ)) =
      (-1 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ (FGModuleCat.{0} ℚ) : FGModuleCat.{0} ℚ)
    simp only [MonoidalCategory.tensorHom_id, MonoidalLinear.smul_whiskerRight,
      MonoidalCategory.id_whiskerRight, Linear.comp_smul, Category.comp_id, smul_smul,
      Int.units_inv_eq_self, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    norm_num

/-- Test for `endCounit`, on representations of `ℤˣ = {±1}` over `ℚ` with the forgetful functor
(`signTwistFiber`, `F(1) = k`) and `a = ρ(-1) + 2`, `a_X = ρ_X(-1) + 2 · id`. `ε(a) = a_1` on the trivial representation `1`, where `ρ_1(-1) = id`: `ε(a) = 1 + 2 = 3`. The
other algebra map `End(F) → ℚ`, `a ↦ a` on the sign representation, gives `-1 + 2 = 1`; the
zero map gives `0` (not proved here).
Catalogue: qt-con-associator. -/
theorem test_endCounit_signTwistFiber :
    signTwistFiber.endCounit (signTwistAction + 2) = 3 := by
  have h : signTwistFiber.endCounit signTwistAction = 1 := rfl
  rw [map_add, h, map_ofNat]
  norm_num

/-- Test for `endTensorComparison₂`, on `signTwistFiber` with `a = ρ(-1)`: `a ⊗ 1 ↦ (a_X ⊗ id_{F Y})` is `ρ_sign(-1) ⊗ id = -1` at (sign, trivial) and
`ρ_1(-1) ⊗ id = id` at (trivial, sign). The swapped map `a ⊗ b ↦ (b_X ⊗ a_Y)` gives the
reverse; a map through `ε ⊗ ε` gives `id` at both; the zero map gives `0`.
Catalogue: qt-con-associator. -/
theorem test_endTensorComparison₂_signTwistFiber :
    (signTwistFiber.endTensorComparison₂ (signTwistAction ⊗ₜ[ℚ] 1)).app
        (sgnRepAssoc, 𝟙_ _) = (-1 : ℚ) • 𝟙 _ ∧
      (signTwistFiber.endTensorComparison₂ (signTwistAction ⊗ₜ[ℚ] 1)).app
        (𝟙_ _, sgnRepAssoc) = 𝟙 _ := by
  constructor
  · rw [QuasiFiberFunctor.endTensorComparison₂, AssociatorSanity.endTensorEnd_tmul_app]
    change ((((-1 : ℤˣ) : ℤ) : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) ⊗ₘ 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) =
      (-1 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ (FGModuleCat.{0} ℚ) : FGModuleCat.{0} ℚ)
    simp only [MonoidalCategory.tensorHom_id, MonoidalLinear.smul_whiskerRight,
      MonoidalCategory.id_whiskerRight, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one]
  · rw [QuasiFiberFunctor.endTensorComparison₂, AssociatorSanity.endTensorEnd_tmul_app]
    change 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) ⊗ₘ 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) =
      𝟙 (𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ (FGModuleCat.{0} ℚ) : FGModuleCat.{0} ℚ)
    exact MonoidalCategory.id_tensorHom_id _ _

/-- Test for `endTensorComparison₃`, on `signTwistFiber` with `a = ρ(-1)`:
`1 ⊗ (a ⊗ 1) ↦ (id ⊗ (a_Y ⊗ id))` is `-1` at (trivial, sign, trivial) and `id` at
(sign, trivial, sign), where `a` meets the trivial representation. A map that puts `a` in the
first or the third slot (a swap or a rotation of the factors) gives `id` at the first and `-1`
at the second; a map through `ε ⊗ ε ⊗ ε` gives `id` at both; the zero map gives `0`.
Catalogue: qt-con-associator. -/
theorem test_endTensorComparison₃_signTwistFiber :
    (signTwistFiber.endTensorComparison₃ (1 ⊗ₜ[ℚ] (signTwistAction ⊗ₜ[ℚ] 1))).app
        (𝟙_ _, sgnRepAssoc, 𝟙_ _) = (-1 : ℚ) • 𝟙 _ ∧
      (signTwistFiber.endTensorComparison₃ (1 ⊗ₜ[ℚ] (signTwistAction ⊗ₜ[ℚ] 1))).app
        (sgnRepAssoc, 𝟙_ _, sgnRepAssoc) = 𝟙 _ := by
  constructor
  · rw [QuasiFiberFunctor.endTensorComparison₃, AlgHom.comp_apply,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AssociatorSanity.endTensorEnd_tmul_app,
      QuasiFiberFunctor.endTensorComparison₂, AssociatorSanity.endTensorEnd_tmul_app]
    change 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) ⊗ₘ
        (((((-1 : ℤˣ) : ℤ) : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) ⊗ₘ 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) =
      (-1 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ) ⊗ (𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ (FGModuleCat.{0} ℚ) :
        FGModuleCat.{0} ℚ) : FGModuleCat.{0} ℚ)
    simp only [MonoidalCategory.tensorHom_id, MonoidalLinear.smul_whiskerRight,
      MonoidalCategory.id_whiskerRight, MonoidalCategory.id_tensorHom,
      MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Units.val_neg,
      Units.val_one, Int.cast_neg, Int.cast_one]
  · rw [QuasiFiberFunctor.endTensorComparison₃, AlgHom.comp_apply,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AssociatorSanity.endTensorEnd_tmul_app,
      QuasiFiberFunctor.endTensorComparison₂, AssociatorSanity.endTensorEnd_tmul_app]
    change 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) ⊗ₘ
        (𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) ⊗ₘ 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) =
      𝟙 (𝟙_ (FGModuleCat.{0} ℚ) ⊗ (𝟙_ (FGModuleCat.{0} ℚ) ⊗ 𝟙_ (FGModuleCat.{0} ℚ) :
        FGModuleCat.{0} ℚ) : FGModuleCat.{0} ℚ)
    simp only [MonoidalCategory.id_tensorHom_id]

/-- Test for `barNatanLogAssociator`, in `𝔰𝔩₂(ℚ)` with `a ↦ h = E₀₀ - E₁₁`, `b ↦ e = E₀₁`,
`[h, e] = 2e`, `[e, e] = 0`. Every term of `L(h, e)` with `e` twice vanishes and
`L(h, e) = (2/48 - 8/1440 + 32/60480) e`; every term of `L(e, h)` but the first vanishes and
`L(e, h) = -(2/48) e`; so `log Φ_BN ↦ (1/12 - 1/180 + 1/1890) e = (74/945) e`. This reads the
coefficients `1/48`, `1/1440`, `1/60480`; `0` or the degree-2 part alone (`(1/12) e`) fail it.
Catalogue: qt-con-bar-natan-s-explicit-rational-associator-bn-to-degree-7. -/
theorem test_barNatanLogAssociator_sl2 :
    FreeLieAlgebra.lift ℚ ![LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℚ),
        LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℚ)]
      barNatanLogAssociator =
    (74 / 945 : ℚ) • LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℚ) := by
  have hhe : ⁅LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℚ),
      LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℚ)⁆ =
      (2 : ℚ) • LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℚ) := by
    apply Subtype.ext
    rw [LieAlgebra.SpecialLinear.sl_bracket]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.single_apply]
  have heh : ⁅LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℚ),
      LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℚ)⁆ =
      -((2 : ℚ) • LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℚ)) := by
    rw [← lie_skew, hhe]
  simp only [barNatanLogAssociator, map_sub, map_add, map_smul, LieHom.map_lie,
    FreeLieAlgebra.lift_of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hhe, heh,
    lie_smul, lie_neg, lie_self, lie_zero, smul_zero, neg_zero, sub_zero]
  module

end AssociatorSanity
