import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Induction
import Mathlib.CategoryTheory.Center.Preadditive

universe u v w u₁ v₁ u₂ v₂

open scoped TensorProduct

noncomputable section

namespace LieAlgebra

open LieModule.Cohomology LaurentSeries

variable (k : Type u) [Field k] [CharZero k] (g : Type v) [LieRing g] [LieAlgebra k g]

section Cocycle

variable [FiniteDimensional k g]

/-- Frenkel (5.5-5): `γ_c(x tⁿ, y tᵐ) = n δ_{n,-m} κ_c(x, y)` with `κ_c = -½ Tr(ad · ad)`. -/
theorem criticalCocycle_single (n m : ℤ) (x y : g) :
    TrivialLieModule.equiv k _ k ((criticalCocycle k g).1.1
      (HahnSeries.single n (1 : k) ⊗ₜ x) (HahnSeries.single m (1 : k) ⊗ₜ y)) =
      if n + m = 0 then -(2 : k)⁻¹ * n * killingForm k g x y else 0 := by
  have h : (eulerDerivation k (HahnSeries.single n (1 : k)) * HahnSeries.single m 1).coeff 0 =
      if n + m = 0 then (n : k) else 0 := by
    rw [show (0 : ℤ) = -m + m by ring, HahnSeries.coeff_mul_single_add, mul_one]
    change ((-m : ℤ) : k) * (HahnSeries.single n (1 : k)).coeff (-m) = _
    rw [HahnSeries.coeff_single]
    split_ifs with h1 h2 h2
    · rw [h1, mul_one]
    · omega
    · omega
    · rw [mul_zero]
  simp only [criticalCocycle, kacMoodyCocycle, LinearMap.compr₂_apply,
    LinearMap.BilinForm.tensorDistrib_tmul, residuePairing, constantPairing, LinearMap.comp_apply,
    Derivation.coeFn_coe, LinearMap.mul_apply', HahnSeries.coeff.linearMap_apply,
    ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe, HahnSeries.coeff.addMonoidHom_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, h]
  split_ifs
  · simp only [kacMoodyForm, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply, smul_eq_mul,
      neg_mul, neg_inj]; ring
  · simp only [kacMoodyForm, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply, smul_eq_mul,
      mul_zero]

/-- `γ_c` vanishes on `𝔤[[t]] × 𝔤[[t]]`: on `x tⁿ, y tᵐ` with `n, m ≥ 0`. -/
theorem criticalCocycle_powerSeries (n m : ℕ) (x y : g) :
    (criticalCocycle k g).1.1
      (HahnSeries.single (n : ℤ) (1 : k) ⊗ₜ x) (HahnSeries.single (m : ℤ) (1 : k) ⊗ₜ y) = 0 := by
  apply (TrivialLieModule.equiv k (formalLoopAlgebra k g) k).injective
  rw [criticalCocycle_single, map_zero]
  split_ifs with h
  · have hn : ((n : ℤ) : k) = 0 := by rw [show (n : ℤ) = 0 by omega, Int.cast_zero]
    rw [hn, mul_zero, zero_mul]
  · rfl

end Cocycle

omit [CharZero k] in
/-- Evaluation `𝔤((t)) → 𝔤` reads the coefficient of `t⁰`: `(x tⁿ)(0) = x` if `n = 0`, else `0`. -/
theorem FormalLoopAlgebra.evalZero_single (n : ℤ) (x : g) :
    FormalLoopAlgebra.evalZero k g (HahnSeries.single n (1 : k) ⊗ₜ x) = if n = 0 then x else 0 := by
  by_cases h : n = 0
  · subst h
    simp only [FormalLoopAlgebra.evalZero, HahnSeries.single_zero_one, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, LinearMap.rTensor_tmul,
      HahnSeries.coeff.linearMap_apply, ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe,
      HahnSeries.coeff.addMonoidHom_apply, HahnSeries.coeff_one, ↓reduceIte,
      TensorProduct.lid_tmul, one_smul]
  · simp only [FormalLoopAlgebra.evalZero, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearMap.rTensor_tmul, HahnSeries.coeff.linearMap_apply,
      ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe, HahnSeries.coeff.addMonoidHom_apply, ne_eq,
      Ne.symm h, not_false_eq_true, HahnSeries.coeff_single_of_ne, TensorProduct.zero_tmul,
      map_zero, h, ↓reduceIte]

omit [CharZero k] in
/-- `x tⁿ ∈ 𝔤[[t]]` for `n ≥ 0`. -/
theorem FormalLoopAlgebra.single_mem_congruence_zero (n : ℕ) (x : g) :
    HahnSeries.single (n : ℤ) (1 : k) ⊗ₜ x ∈ FormalLoopAlgebra.congruence k g 0 := by
  unfold FormalLoopAlgebra.congruence
  refine ⟨(PowerSeries.X ^ n : PowerSeries k) ⊗ₜ x, ?_⟩
  simp only [CharP.cast_eq_zero, HahnSeries.single_zero_one, LinearMap.mulLeft_one,
    LinearMap.id_comp, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
    IsScalarTower.coe_toAlgHom', coe_algebraMap, HahnSeries.ofPowerSeries_X_pow]

namespace FormalAffineKacMoody

variable (κ : LinearMap.BilinForm k g) (hκ : κ.lieInvariant g) (hκs : κ.IsSymm)
  (M : Type w) [AddCommGroup M] [Module (UniversalEnvelopingAlgebra k g) M]

/-- In `Ind M`, `u ∈ 𝔤[[t]]` acts on `1 ⊗ m` as `u(0) ∈ 𝔤` acts on `m`. -/
theorem induced_loop_smul (u : formalLoopAlgebra k g)
    (hu : u ∈ FormalLoopAlgebra.congruence k g 0) (m : M) :
    (loop k g κ hκ hκs u • Submodule.Quotient.mk (1 ⊗ₜ m) : Induced k g κ hκ hκs M) =
      Submodule.Quotient.mk
        (1 ⊗ₜ (UniversalEnvelopingAlgebra.ι k (FormalLoopAlgebra.evalZero k g u) • m)) := by
  rw [← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    Submodule.Quotient.eq]
  exact Submodule.subset_span (Or.inl ⟨u, hu, m, rfl⟩)

/-- In `Ind M`, scalars `c ∈ k` act on `1 ⊗ m` as they act on `m`. -/
theorem induced_algebraMap_smul (c : k) (m : M) :
    (algebraMap k (Enveloping k g κ hκ hκs) c • Submodule.Quotient.mk (1 ⊗ₜ m) :
      Induced k g κ hκ hκs M) =
      Submodule.Quotient.mk (1 ⊗ₜ (algebraMap k (UniversalEnvelopingAlgebra k g) c • m)) := by
  rw [← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    Submodule.Quotient.eq]
  exact Submodule.subset_span (Or.inr ⟨c, m, rfl⟩)

/-- In `Ind M`, `x tⁿ` with `n ≥ 1` kills `1 ⊗ m` (`𝔤[[t]]` acts through `t = 0`). -/
theorem induced_single_pos_smul (n : ℤ) (hn : 0 < n) (x : g) (m : M) :
    (loop k g κ hκ hκs (HahnSeries.single n (1 : k) ⊗ₜ x) • Submodule.Quotient.mk (1 ⊗ₜ m) :
      Induced k g κ hκ hκs M) = 0 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
  rw [induced_loop_smul k g κ hκ hκs M _ (FormalLoopAlgebra.single_mem_congruence_zero k g n x),
    FormalLoopAlgebra.evalZero_single, if_neg (by omega), map_zero, zero_smul,
    TensorProduct.tmul_zero, Submodule.Quotient.mk_zero]

/-- `Ind` of a zero module is zero. -/
theorem induced_subsingleton [Subsingleton M] : Subsingleton (Induced k g κ hκ hκs M) := by
  have hz : ∀ z : Enveloping k g κ hκ hκs ⊗[ℤ] M, z = 0 := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul e p => rw [Subsingleton.elim p 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [hz a, hz b]

section Trivial

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- `k` as the trivial `𝔤`-module. -/
abbrev trivialModule : Module (UniversalEnvelopingAlgebra k g) k :=
  Module.compHom k (UniversalEnvelopingAlgebra.lift k (0 : g →ₗ⁅k⁆ k)).toRingHom

attribute [local instance] trivialModule

omit [CharZero k] in
/-- `𝔤` acts on the trivial module by zero. -/
lemma trivial_ι_smul (x : g) (c : k) : (UniversalEnvelopingAlgebra.ι k x • c : k) = 0 := by
  change UniversalEnvelopingAlgebra.lift k (0 : g →ₗ⁅k⁆ k) (UniversalEnvelopingAlgebra.ι k x) * c =
    0
  simp only [UniversalEnvelopingAlgebra.ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply',
    LieHom.coe_zero, Pi.zero_apply, zero_mul]

omit [CharZero k] in
/-- Scalars act on the trivial module by multiplication. -/
lemma trivial_algebraMap_smul (c d : k) :
    (algebraMap k (UniversalEnvelopingAlgebra k g) c • d : k) = c * d := by
  change UniversalEnvelopingAlgebra.lift k (0 : g →ₗ⁅k⁆ k) (algebraMap k _ c) * d = _
  simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

/-- `U_κ(ĝ) ⊗ k → V_κ`, `e ⊗ c ↦ [e c]`. -/
def tensorTrivialToVacuum : Enveloping k g κ hκ hκs ⊗[ℤ] k →ₗ[Enveloping k g κ hκ hκs]
    VacuumModule k g κ hκ hκs :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.mk₂' (Enveloping k g κ hκ hκs) ℤ
      (fun (e : Enveloping k g κ hκ hκs) (c : k) ↦
        (Submodule.Quotient.mk (e * algebraMap k _ c) : VacuumModule k g κ hκ hκs))
      (fun _ _ _ ↦ by rw [add_mul, Submodule.Quotient.mk_add])
      (fun _ _ _ ↦ by rw [smul_eq_mul, mul_assoc, ← smul_eq_mul, Submodule.Quotient.mk_smul])
      (fun _ _ _ ↦ by rw [map_add, mul_add, Submodule.Quotient.mk_add])
      (fun _ _ _ ↦ by rw [map_zsmul, mul_smul_comm, Submodule.Quotient.mk_smul]))

/-- `tensorTrivialToVacuum` on pure tensors. -/
lemma tensorTrivialToVacuum_tmul (e : Enveloping k g κ hκ hκs) (c : k) :
    tensorTrivialToVacuum k g κ hκ hκs (e ⊗ₜ c) = Submodule.Quotient.mk (e * algebraMap k _ c) :=
  rfl

/-- `tensorTrivialToVacuum` kills the balancing relations. -/
lemma inductionRelations_le_ker :
    Submodule.span (Enveloping k g κ hκ hκs) (inductionRelations k g κ hκ hκs k) ≤
      LinearMap.ker (tensorTrivialToVacuum k g κ hκ hκs) := by
  rw [Submodule.span_le]
  rintro _ (⟨u, hu, m, rfl⟩ | ⟨c, m, rfl⟩)
  · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, tensorTrivialToVacuum_tmul,
      tensorTrivialToVacuum_tmul, trivial_ι_smul, map_zero, mul_zero,
      Submodule.Quotient.mk_zero, sub_zero, Submodule.Quotient.mk_eq_zero, ← Algebra.commutes,
      ← smul_eq_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ hu))
  · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, tensorTrivialToVacuum_tmul,
      tensorTrivialToVacuum_tmul, trivial_algebraMap_smul, map_mul, one_mul, sub_self]

/-- `Ind(k) → V_κ`, `[e ⊗ c] ↦ [e c]`. -/
def inducedTrivialToVacuum : Induced k g κ hκ hκs k →ₗ[Enveloping k g κ hκ hκs]
    VacuumModule k g κ hκ hκs :=
  Submodule.liftQ _ (tensorTrivialToVacuum k g κ hκ hκs) (inductionRelations_le_ker k g κ hκ hκs)

/-- `V_κ → Ind(k)`, `[e] ↦ [e ⊗ 1]`. -/
def vacuumToInducedTrivial : VacuumModule k g κ hκ hκs →ₗ[Enveloping k g κ hκ hκs]
    Induced k g κ hκ hκs k :=
  Submodule.liftQ _ (LinearMap.toSpanSingleton _ _ (Submodule.Quotient.mk (1 ⊗ₜ (1 : k)))) <| by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
      induced_loop_smul k g κ hκ hκs k u hu 1, trivial_ι_smul, TensorProduct.tmul_zero,
      Submodule.Quotient.mk_zero]

/-- `Ind(k) ≅ V_κ`: inducing the trivial `𝔤`-module gives the vacuum module. -/
theorem induced_trivial_equiv_vacuum :
    Nonempty (Induced k g κ hκ hκs k ≃ₗ[Enveloping k g κ hκ hκs] VacuumModule k g κ hκ hκs) := by
  refine ⟨LinearEquiv.ofLinearMap (inducedTrivialToVacuum k g κ hκ hκs)
    (vacuumToInducedTrivial k g κ hκ hκs) ?_ ?_⟩
  · refine Submodule.linearMap_qext _ (LinearMap.ext_ring ?_)
    simp only [inducedTrivialToVacuum, vacuumToInducedTrivial, LinearMap.coe_comp,
      Function.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
      LinearMap.toSpanSingleton_apply, one_smul, LinearMap.id_comp, tensorTrivialToVacuum_tmul,
      map_one, mul_one]
  · refine Submodule.linearMap_qext _ (TensorProduct.AlgebraTensorModule.ext fun e c ↦ ?_)
    simp only [vacuumToInducedTrivial, inducedTrivialToVacuum, LinearMap.coe_comp,
      Function.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.id_comp,
      tensorTrivialToVacuum_tmul, LinearMap.toSpanSingleton_apply]
    rw [mul_smul, induced_algebraMap_smul k g κ hκ hκs k c 1, trivial_algebraMap_smul, mul_one,
      ← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end Trivial

variable (hV : IsSmooth k g κ hκ hκs (VacuumModule k g κ hκ hκs))

/-- The vacuum module lies in the regular block. -/
theorem isRegular_vacuum :
    IsRegular k g κ hκ hκs hV ⟨ModuleCat.of _ (VacuumModule k g κ hκ hκs), hV⟩ :=
  fun _ _ h ↦ h

/-- A zero smooth module lies in the regular block. -/
theorem isRegular_of_subsingleton (N : SmoothModule.{u, v, max u v} k g κ hκ hκs)
    [Subsingleton N.obj] : IsRegular k g κ hκ hκs hV N := fun _ _ _ ↦
  CategoryTheory.ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <|
    LinearMap.ext fun _ ↦ Subsingleton.elim _ _

/-- `M` is regular iff every `z ∈ Z` acting by zero on `V_κ` acts by zero on `M`, i.e.
`ker(Z → End V_κ)` acts on `M` by zero. -/
theorem isRegular_iff_ker (M : SmoothModule.{u, v, max u v} k g κ hκ hκs) :
    IsRegular k g κ hκ hκs hV M ↔ ∀ z : CompletedCenter k g κ hκ hκs,
      z.app ⟨ModuleCat.of _ (VacuumModule k g κ hκ hκs), hV⟩ = 0 → z.app M = 0 := by
  refine ⟨fun h z hz ↦ ?_, fun h z₁ z₂ e ↦ ?_⟩
  · have := h z (z - z) (by rw [CategoryTheory.CatCenter.app_sub, sub_self, hz])
    rwa [CategoryTheory.CatCenter.app_sub, sub_self] at this
  · have := h (z₁ - z₂) (by rw [CategoryTheory.CatCenter.app_sub]; exact sub_eq_zero.mpr e)
    rwa [CategoryTheory.CatCenter.app_sub, sub_eq_zero] at this

/-- Regularity is invariant under isomorphism of smooth modules. -/
theorem isRegular_of_iso {M N : SmoothModule.{u, v, max u v} k g κ hκ hκs} (e : M ≅ N)
    (hM : IsRegular k g κ hκ hκs hV M) : IsRegular k g κ hκ hκs hV N := fun z₁ z₂ h ↦ by
  rw [← CategoryTheory.cancel_epi e.hom, z₁.naturality e.hom, z₂.naturality e.hom, hM z₁ z₂ h]

end FormalAffineKacMoody

end LieAlgebra

namespace CategoryTheory

open MonoidalCategory MonoidalLeftAction MonObj
open scoped MonoidalLeftAction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] (D : Type u₂) [Category.{v₂} D]
  [MonoidalLeftAction C D] (A : C) [MonObj A]

/-- `Id ⊗ ev^*` sends `X` to the free module `O(Op^{mf,glob}) ⊙ X`. -/
theorem toOpGlob_obj_X (X : D) : ((KLOpGlob.toOpGlob D A).obj X).X = A ⊙ₗ X := rfl

/-- `Id ⊗ ev^*` sends `f` to `O(Op^{mf,glob}) ⊙ f`. -/
theorem toOpGlob_map_hom {X Y : D} (f : X ⟶ Y) :
    ((KLOpGlob.toOpGlob D A).map f).hom = A ⊴ₗ f := rfl

/-- `Id ⊗ pr^*` sends `X` to the free module `O(Op^{mf,reg}) ⊙ X`. -/
theorem toOpLoc_obj_X (X : D) : ((KLOpLoc.toOpLoc D A).obj X).X = A ⊙ₗ X := rfl

/-- Objects of `KL^{Op^glob}` carry a unital `O(Op^{mf,glob})`-action. -/
theorem klOpGlob_one_smul (N : KLOpGlob D A) : η[A] ⊵ₗ N.X ≫ γ[N.X] = (λₗ N.X).hom :=
  ModObj.one_smul N.X

/-- Objects of `KL^{Op^loc}` carry a unital `O(Op^{mf,reg})`-action. -/
theorem klOpLoc_one_smul (N : KLOpLoc D A) : η[A] ⊵ₗ N.X ≫ γ[N.X] = (λₗ N.X).hom :=
  ModObj.one_smul N.X

/-- Objects of `KL^reg` carry a unital `O(Op^reg)`-action. -/
theorem klReg_one_smul (N : KLReg D A) : η[A] ⊵ₗ N.X ≫ γ[N.X] = (λₗ N.X).hom :=
  ModObj.one_smul N.X

/-- Identity base change: every object of `D` is a module over the unit. -/
theorem klOpGlob_unit (X : D) : ∃ N : KLOpGlob D (𝟙_ C), N.X = X := ⟨⟨X⟩, rfl⟩

/-- `A ⊙ λ⁻¹ ≫ A ⊙ (η ⊙ X) ≫` the free action is the identity of `A ⊙ X`. -/
lemma toOpGlob_unit_smul (X : D) :
    A ⊴ₗ (λₗ X).inv ≫ A ⊴ₗ (η[A] ⊵ₗ X) ≫ (αₗ A A X).inv ≫ μ[A] ⊵ₗ X = 𝟙 (A ⊙ₗ X) := by
  have e1 : A ⊴ₗ (η[A] ⊵ₗ X) ≫ (αₗ A A X).inv = (αₗ A (𝟙_ C) X).inv ≫ (A ◁ η[A]) ⊵ₗ X := by
    rw [whiskerLeft_actionHomLeft]
    simp only [Iso.inv_hom_id_assoc]
  rw [reassoc_of% e1, ← comp_actionHomLeft, MonObj.mul_one, rightUnitor_actionHom]
  simp only [Iso.inv_hom_id_assoc, actionHomRight_inv_hom]

/-- A module map out of `A ⊙ X` is determined by its restriction along the unit. -/
lemma toOpGlob_homEquiv_left_inv (X : D) (M : Mod D A) (φ : A ⊙ₗ X ⟶ M.X)
    (hφ : ((αₗ A A X).inv ≫ μ[A] ⊵ₗ X) ≫ φ = A ⊴ₗ φ ≫ γ[M.X]) :
    A ⊴ₗ ((λₗ X).inv ≫ η[A] ⊵ₗ X ≫ φ) ≫ γ[M.X] = φ := by
  rw [actionHomRight_comp, actionHomRight_comp, Category.assoc, Category.assoc, ← hφ]
  simp only [Category.assoc]
  rw [reassoc_of% toOpGlob_unit_smul]

/-- The free-module functor `KLOpGlob.toOpGlob D A` is left adjoint to `Mod.forget A`. -/
def toOpGlobAdjunction : KLOpGlob.toOpGlob D A ⊣ Mod.forget A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X M ↦
        { toFun := fun f ↦ (λₗ X).inv ≫ η[A] ⊵ₗ X ≫ f.hom
          invFun := fun (h : X ⟶ M.X) ↦ Mod.Hom.mk' (M := (KLOpGlob.toOpGlob D A).obj X)
            (A ⊴ₗ h ≫ γ[M.X]) (by
              change ((αₗ A A X).inv ≫ μ[A] ⊵ₗ X) ≫ A ⊴ₗ h ≫ γ[M.X] = _
              rw [Category.assoc, ← action_exchange_assoc]
              simp only [tensor_actionHomRight, ModObj.mul_smul, Category.assoc,
                Iso.inv_hom_id_assoc]
              erw [actionHomRight_comp]
              exact (Category.assoc _ _ _).symm)
          left_inv := fun f ↦ by
            ext
            exact toOpGlob_homEquiv_left_inv D A X M f.hom
              (IsModHom.smul_hom (A := A) (f := f.hom))
          right_inv := fun (h : X ⟶ M.X) ↦ by
            change (λₗ X).inv ≫ η[A] ⊵ₗ X ≫ A ⊴ₗ h ≫ γ[M.X] = h
            rw [← action_exchange_assoc, ModObj.one_smul, ← actionUnitIso_hom_naturality,
              Iso.inv_hom_id_assoc] }
      homEquiv_naturality_right := fun f g ↦ by
        change (λₗ _).inv ≫ η[A] ⊵ₗ _ ≫ f.hom ≫ g.hom =
          ((λₗ _).inv ≫ η[A] ⊵ₗ _ ≫ f.hom) ≫ g.hom
        simp only [Category.assoc]
        exact congrArg (CategoryStruct.comp _) (Category.assoc _ f.hom g.hom).symm
      homEquiv_naturality_left_symm := fun f g ↦ by
        ext
        change A ⊴ₗ (f ≫ g) ≫ _ = A ⊴ₗ f ≫ A ⊴ₗ g ≫ _
        rw [actionHomRight_comp]
        exact Category.assoc _ _ _ }

/-- `Id ⊗ ev^* ⊣ Id ⊗ ev_*`: the free `O(Op^{mf,glob})`-module functor is left adjoint to
forgetting the action on `KL^{Op^glob}`. -/
theorem toOpGlob_adj :
    Nonempty (KLOpGlob.toOpGlob D A ⊣ (Mod.forget A : KLOpGlob D A ⥤ D)) :=
  ⟨toOpGlobAdjunction D A⟩

/-- `Id ⊗ pr^* ⊣ Id ⊗ pr_*`: the free `O(Op^{mf,reg})`-module functor is left adjoint to
forgetting the action on `KL^{Op^loc}`. -/
theorem toOpLoc_adj : Nonempty (KLOpLoc.toOpLoc D A ⊣ (Mod.forget A : KLOpLoc D A ⥤ D)) :=
  ⟨toOpGlobAdjunction D A⟩

/-- On `KL^reg`, the free `O(Op^reg)`-module functor is left adjoint to forgetting the action. -/
theorem klReg_free_adj : Nonempty (KLOpGlob.toOpGlob D A ⊣ (Mod.forget A : KLReg D A ⥤ D)) :=
  ⟨toOpGlobAdjunction D A⟩

/-- Unit case: a module structure over the unit `𝟙_ C` is unique (so `Mod D (𝟙_ C) ≌ D`). -/
theorem klReg_unit_unique (X : D) (h₁ h₂ : ModObj (𝟙_ C) X) : h₁ = h₂ := by
  obtain ⟨s₁, o₁, m₁⟩ := h₁
  obtain ⟨s₂, o₂, m₂⟩ := h₂
  have hη : (MonObj.one : 𝟙_ C ⟶ 𝟙_ C) = 𝟙 _ := rfl
  rw [hη, id_actionHomLeft, Category.id_comp] at o₁ o₂
  subst o₁ o₂
  rfl

/-- Unit case of `KL^reg`: over `𝟙_ C` an object is determined by its carrier in `D`. -/
theorem klReg_unit_ext (N₁ N₂ : KLReg D (𝟙_ C)) (h : N₁.X = N₂.X) : N₁ = N₂ := by
  cases N₁ with | @mk X m₁ =>
  cases N₂ with | @mk Y m₂ =>
  change X = Y at h
  subst h
  rw [klReg_unit_unique D X m₁ m₂]

/-- Unit case of `KL^{Op^glob}`: over `𝟙_ C` an object is determined by its carrier in `D`. -/
theorem klOpGlob_unit_ext (N₁ N₂ : KLOpGlob D (𝟙_ C)) (h : N₁.X = N₂.X) : N₁ = N₂ :=
  klReg_unit_ext D N₁ N₂ h

/-- Unit case of `KL^{Op^loc}`: over `𝟙_ C` an object is determined by its carrier in `D`. -/
theorem klOpLoc_unit_ext (N₁ N₂ : KLOpLoc D (𝟙_ C)) (h : N₁.X = N₂.X) : N₁ = N₂ :=
  klReg_unit_ext D N₁ N₂ h

end CategoryTheory

