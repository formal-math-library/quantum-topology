import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.Center
import Mathlib.LinearAlgebra.Basis.VectorSpace

universe u

open CategoryTheory
open LieAlgebra LieModule.Cohomology
open PowerSeries
open scoped TensorProduct

noncomputable section

attribute [local instance 100]
  LieRing.ofAssociativeRing

namespace CenterSanity

section Oracle

variable (R : Type u) [Ring R]

/-- Scaling by a central element `c` is an `R`-linear endomorphism of every `R`-module. -/
def centralSmul (c : Subring.center R)
    (V : ModuleCat.{u} R) : V ⟶ V :=
  ModuleCat.ofHom
    { toFun := fun v => (c : R) • v
      map_add' := fun v w => smul_add _ v w
      map_smul' := fun s v => by
        rw [RingHom.id_apply, ← mul_smul, ← mul_smul, Subring.mem_center_iff.mp c.2 s] }

def evalOne (α : CatCenter (ModuleCat.{u} R)) :
    Subring.center R :=
  ⟨(α.app (ModuleCat.of R R)).hom 1, by
    refine Subring.mem_center_iff.mpr fun s => ?_
    have lin := (α.app (ModuleCat.of R R)).hom.map_smul s (1 : R)
    have nat := congrArg (fun f => f.hom (1 : R))
      (α.naturality (ModuleCat.ofHom (LinearMap.toSpanSingleton R R s)))
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul, mul_one] at nat lin
    exact lin.symm.trans nat⟩

/-- `Z(R-mod)` and `Z(R)` are multiplicatively identified by evaluation at `1 ∈ R`. -/
def catCenterModuleCatEquiv :
    CatCenter (ModuleCat.{u} R) ≃* Subring.center R where
  toFun := evalOne R
  invFun c :=
    { app := fun V => centralSmul R c V
      naturality := fun V W f => by
        ext v
        simp only [centralSmul, Functor.id_map, Functor.id_obj, ModuleCat.hom_comp,
          ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
          map_smul] }
  left_inv α := by
    apply CatCenter.ext
    intro V
    ext v
    have nat := congrArg (fun f => f.hom (1 : R))
      (α.naturality (ModuleCat.ofHom (LinearMap.toSpanSingleton R V v)))
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply, one_smul] at nat
    exact nat.symm
  right_inv c := Subtype.ext (mul_one (c : R))
  map_mul' α β := by
    refine Subtype.ext ?_
    change (α.app (ModuleCat.of R R)).hom ((β.app (ModuleCat.of R R)).hom 1) =
      (α.app (ModuleCat.of R R)).hom 1 * (β.app (ModuleCat.of R R)).hom 1
    have lin := (α.app (ModuleCat.of R R)).hom.map_smul
      ((β.app (ModuleCat.of R R)).hom 1) (1 : R)
    rw [smul_eq_mul, mul_one, smul_eq_mul] at lin
    exact lin.trans (Subring.mem_center_iff.mp (evalOne R α).2 _)

/-- The centre of the category of `R`-modules is `Z(R)`, the centre of the ring `R`. -/
theorem catCenter_moduleCat_test : Nonempty
    (CatCenter (ModuleCat.{u} R) ≃* Subring.center R) :=
  ⟨catCenterModuleCatEquiv R⟩

/-- For commutative `S`, the centre of `S`-mod is all of `S`. -/
theorem catCenter_moduleCat_comm
    (S : Type u) [CommRing S] :
    Nonempty (CatCenter (ModuleCat.{u} S) ≃* S) := by
  refine ⟨(catCenterModuleCatEquiv S).trans ?_⟩
  exact
    { toFun := Subtype.val
      invFun := fun s => ⟨s, Subring.mem_center_iff.mpr fun t => mul_comm t s⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }

end Oracle

section Completed

end Completed

section Abelian

variable (K : Type u) [Field K]

theorem zero_lieInvariant :
    (0 : LinearMap.BilinForm K K).lieInvariant K :=
  fun _ _ _ => by simp only [neg_zero, LinearMap.zero_apply]

theorem zero_isSymm :
    (0 : LinearMap.BilinForm K K).IsSymm :=
  ⟨fun _ _ => rfl⟩

theorem loop_bracket_eq_zero
    (x y : formalLoopAlgebra K K) : ⁅x, y⁆ = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => exact zero_lie y
  | tmul s c =>
    induction y using TensorProduct.induction_on with
    | zero => exact lie_zero (s ⊗ₜ[K] c : LaurentSeries K ⊗[K] K)
    | tmul t d =>
      rw [ExtendScalars.bracket_tmul, Ring.lie_def,
        mul_comm d c, sub_self, TensorProduct.tmul_zero]
    | add y₁ y₂ h₁ h₂ =>
      have expand : ⁅s ⊗ₜ[K] c, y₁ + y₂⁆ = ⁅s ⊗ₜ[K] c, y₁⁆ + ⁅s ⊗ₜ[K] c, y₂⁆ :=
        lie_add (s ⊗ₜ[K] c : LaurentSeries K ⊗[K] K) y₁ y₂
      rw [expand, h₁, h₂, add_zero]
  | add x₁ x₂ h₁ h₂ =>
    have expand : ⁅x₁ + x₂, y⁆ = ⁅x₁, y⁆ + ⁅x₂, y⁆ := add_lie x₁ x₂ y
    rw [expand, h₁, h₂, add_zero]

/-- There is a linear form on `K((t))`, necessarily discontinuous, whose value at `tⁿ` is `1` for
all `n ≥ 0`. -/
theorem exists_functional : ∃ φ : LaurentSeries K →ₗ[K] K,
    ∀ m : ℕ, φ (HahnSeries.single (m : ℤ) 1) = 1 := by
  -- Evaluation at `t = 1` is defined on polynomials; extend it to all Laurent series.
  let emb : Polynomial K →ₗ[K] LaurentSeries K :=
    (IsScalarTower.toAlgHom K (PowerSeries K) (LaurentSeries K)).toLinearMap ∘ₗ
      (Polynomial.coeToPowerSeries.algHom K).toLinearMap
  have emb_apply (f : Polynomial K) :
      emb f = HahnSeries.ofPowerSeries ℤ K (f : PowerSeries K) := by
    simp [emb, LaurentSeries.coe_algebraMap, Polynomial.coeToPowerSeries.algHom_apply]
  have emb_inj : Function.Injective emb := by
    intro f₁ f₂ heq
    exact Polynomial.coe_injective K (HahnSeries.ofPowerSeries_injective
      ((emb_apply f₁).symm.trans (heq.trans (emb_apply f₂))))
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend
    ((Polynomial.leval (1 : K)) ∘ₗ (LinearEquiv.ofInjective emb emb_inj).symm.toLinearMap)
  refine ⟨φ, fun m => ?_⟩
  have val := LinearMap.congr_fun hφ (LinearEquiv.ofInjective emb emb_inj (Polynomial.X ^ m))
  simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Submodule.subtype_apply,
    LinearEquiv.ofInjective_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    Polynomial.leval, Polynomial.eval_pow, Polynomial.eval_X, one_pow] at val
  rw [emb_apply, Polynomial.coe_pow, Polynomial.coe_X,
    HahnSeries.ofPowerSeries_X_pow] at val
  exact val

end Abelian

section Completed

variable (K : Type u)
  [Field K] [CharZero K]

/-- For `𝔤 = K` and `κ = 0` the Lie algebra `ĝ_0` is abelian, so a linear form `φ` yields
the character `(u, c) ↦ φ(u) + c`. -/
def charLie (φ : LaurentSeries K →ₗ[K] K) : FormalAffineKacMoody K K 0
    (zero_lieInvariant K) (zero_isSymm K) →ₗ⁅K⁆ K where
  toFun p := φ (TensorProduct.rid K (LaurentSeries K) ((ofProd _).symm p).1) +
    TrivialLieModule.equiv K _ K ((ofProd _).symm p).2
  map_add' p q := by
    simp only [of_symm_add, Prod.snd_add, Prod.fst_add, map_add]
    abel
  map_smul' c p := by
    simp only [of_symm_smul, Prod.smul_snd, Prod.smul_fst, map_smul,
      RingHom.id_apply, smul_eq_mul, mul_add]
  map_lie' {p q} := by
    rw [Ring.lie_def, mul_comm]
    rw [sub_self]
    simp only [bracket_ofTwoCocycle, loop_bracket_eq_zero, Equiv.symm_apply_apply,
      trivial_lie_zero, sub_zero, map_zero, zero_add, add_zero]
    simp [LinearMap.BilinForm.tmul, kacMoodyCocycle]

/-- `charLie` extended to an algebra character of `U_0(ĝ)`. -/
def charAlg (φ : LaurentSeries K →ₗ[K] K) :
    FormalAffineKacMoody.Enveloping K K 0
      (zero_lieInvariant K) (zero_isSymm K) →ₐ[K] K :=
  RingQuot.liftAlgHom K
    ⟨UniversalEnvelopingAlgebra.lift K (charLie K φ), by
      rintro a b ⟨rfl, rfl⟩
      simp [FormalAffineKacMoody.one, charLie]⟩

theorem charAlg_loop (φ : LaurentSeries K →ₗ[K] K)
    (x : formalLoopAlgebra K K) :
    charAlg K φ (FormalAffineKacMoody.loop K K 0
      (zero_lieInvariant K) (zero_isSymm K) x) =
        φ (TensorProduct.rid K (LaurentSeries K) x) := by
  simp [charAlg, charLie, FormalAffineKacMoody.loop, NormalizedEnvelopingAlgebra.mk]

/-- When `𝔤 = K` and `κ = 0`, the regular module of `U_0(ĝ)` is not smooth. Hence there are
`U_κ(ĝ)`-modules outside the smooth ones, whose centre is `Z_κ(ĝ)`. -/
theorem enveloping_not_isSmooth : ¬ FormalAffineKacMoody.IsSmooth K K 0
    (zero_lieInvariant K) (zero_isSymm K)
    (FormalAffineKacMoody.Enveloping K K 0
      (zero_lieInvariant K) (zero_isSymm K)) := by
  intro smooth
  obtain ⟨m, hm⟩ := smooth 1
  obtain ⟨φ, hφ⟩ := exists_functional K
  -- Smoothness makes `t^m` kill `1`, but the character of `φ` takes the value `1` there.
  have mem : (HahnSeries.single (m : ℤ) (1 : K) ⊗ₜ[K] (1 : K) : formalLoopAlgebra K K) ∈
      FormalLoopAlgebra.congruence K K m := by
    refine LinearMap.mem_range.mpr ⟨1 ⊗ₜ 1, ?_⟩
    simp
  have contra := congrArg (charAlg K φ) (hm _ mem)
  rw [smul_eq_mul, mul_one, charAlg_loop, map_zero,
    TensorProduct.rid_tmul, one_smul, hφ] at contra
  exact one_ne_zero contra

end Completed

/-- A full subcategory of `D` cut out by a property that every object has shares its
centre with `D`. -/
def catCenterFullSubcategoryEquiv {D : Type*} [Category D]
    (Q : ObjectProperty D) (hQ : ∀ Y, Q Y) :
    CatCenter Q.FullSubcategory ≃* CatCenter D where
  toFun α :=
    { app Y := (α.app ⟨Y, hQ Y⟩).hom
      naturality Y Z f := by
        have nat := congrArg InducedCategory.Hom.hom (α.naturality
          (ObjectProperty.homMk f : (⟨Y, hQ Y⟩ : Q.FullSubcategory) ⟶ ⟨Z, hQ Z⟩))
        exact nat }
  invFun β :=
    { app Y := ObjectProperty.homMk (β.app Y.obj)
      naturality Y Z f := InducedCategory.hom_ext (β.naturality f.hom) }
  left_inv α :=
    CatCenter.ext _ _ fun _ => InducedCategory.hom_ext rfl
  right_inv β :=
    CatCenter.ext _ _ fun _ => rfl
  map_mul' α β :=
    CatCenter.ext _ _ fun _ => rfl

section Trivial

variable (K : Type u) [Field K]

theorem punit_lieInvariant :
    (0 : LinearMap.BilinForm K PUnit.{u + 1}).lieInvariant PUnit :=
  fun _ _ _ => by simp only [neg_zero, LinearMap.zero_apply]

theorem punit_isSymm :
    (0 : LinearMap.BilinForm K PUnit.{u + 1}).IsSymm :=
  ⟨fun _ _ => rfl⟩

theorem punit_loop_eq_zero
    (x : formalLoopAlgebra K PUnit.{u + 1}) : x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | add x₁ x₂ h₁ h₂ => rw [h₁, h₂, add_zero]
  | tmul s e => rw [Subsingleton.elim e 0, TensorProduct.tmul_zero]

variable [CharZero K]

/-- When `𝔤 = 0`, the central coordinate `(u, c) ↦ c` defines a character of `ĝ_0`. -/
def punitCounitLie : FormalAffineKacMoody K PUnit.{u + 1} 0
    (punit_lieInvariant K) (punit_isSymm K) →ₗ⁅K⁆ K where
  toFun p := TrivialLieModule.equiv K _ K ((ofProd _).symm p).2
  map_add' p q := by simp only [of_symm_add, map_add, Prod.snd_add]
  map_smul' c p := by
    simp only [of_symm_smul, Prod.smul_snd, map_smul, RingHom.id_apply, smul_eq_mul]
  map_lie' {p q} := by
    rw [Ring.lie_def, mul_comm]
    rw [sub_self]
    simp only [bracket_ofTwoCocycle, Equiv.symm_apply_apply,
      trivial_lie_zero, add_zero, sub_zero]
    simp [LinearMap.BilinForm.tmul, kacMoodyCocycle]

/-- For `𝔤 = 0`, the algebra map `U_0(ĝ) → K` induced by `punitCounitLie`. -/
def punitCounit :
    FormalAffineKacMoody.Enveloping K PUnit.{u + 1} 0
      (punit_lieInvariant K) (punit_isSymm K) →ₐ[K] K :=
  RingQuot.liftAlgHom K
    ⟨UniversalEnvelopingAlgebra.lift K (punitCounitLie K), by
      rintro a b ⟨rfl, rfl⟩
      simp [FormalAffineKacMoody.one, punitCounitLie]⟩

theorem punitCounit_ofLie (p : FormalAffineKacMoody K PUnit.{u + 1} 0
      (punit_lieInvariant K) (punit_isSymm K)) :
    punitCounit K (FormalAffineKacMoody.ofLie K PUnit 0 _ _ p) =
      punitCounitLie K p := by
  simp [punitCounit, NormalizedEnvelopingAlgebra.mk, FormalAffineKacMoody.ofLie]

theorem punit_ofLie (p : FormalAffineKacMoody K PUnit.{u + 1} 0
      (punit_lieInvariant K) (punit_isSymm K)) :
    FormalAffineKacMoody.ofLie K PUnit 0 _ _ p = algebraMap K _ (punitCounitLie K p) := by
  -- The loop part vanishes, which leaves only a multiple of the central element.
  have scalar : p = punitCounitLie K p •
      (FormalAffineKacMoody.one K PUnit.{u + 1} 0
        (punit_lieInvariant K) (punit_isSymm K) :
          FormalAffineKacMoody K PUnit.{u + 1} 0
            (punit_lieInvariant K) (punit_isSymm K)) := by
    apply (ofProd _).symm.injective
    refine Prod.ext
      (punit_loop_eq_zero K _) ?_
    simp [FormalAffineKacMoody.one, punitCounitLie]
    rw [← LinearEquiv.map_smul, smul_eq_mul,
      mul_one, LinearEquiv.symm_apply_apply]
  conv_lhs => rw [scalar]
  rw [map_smul,
    FormalAffineKacMoody.ofLie_one, Algebra.algebraMap_eq_smul_one]

/-- For `𝔤 = 0` every element of `U_0(ĝ)` is the scalar that `punitCounit` assigns to it,
so `U_0(ĝ)` is `K`. -/
theorem punit_algebraMap_counit
    (a : FormalAffineKacMoody.Enveloping K PUnit.{u + 1} 0
      (punit_lieInvariant K) (punit_isSymm K)) :
    algebraMap K _ (punitCounit K a) = a := by
  have retract : (Algebra.ofId K _).comp (punitCounit K) =
      AlgHom.id K (FormalAffineKacMoody.Enveloping K PUnit.{u + 1} 0
        (punit_lieInvariant K) (punit_isSymm K)) := by
    refine RingQuot.ringQuot_ext' K _ _
      (UniversalEnvelopingAlgebra.hom_ext K (LieHom.ext fun p => ?_))
    change algebraMap K _ (punitCounit K (FormalAffineKacMoody.ofLie K PUnit 0 _ _ p)) =
      FormalAffineKacMoody.ofLie K PUnit 0 _ _ p
    rw [punitCounit_ofLie K p, punit_ofLie K p]
  exact DFunLike.congr_fun retract a

/-- For `𝔤 = 0`, every `U_0(ĝ)`-module is smooth. -/
theorem punit_isSmooth (W : Type*) [AddCommGroup W]
    [Module (FormalAffineKacMoody.Enveloping K PUnit.{u + 1} 0
      (punit_lieInvariant K) (punit_isSymm K)) W] :
    FormalAffineKacMoody.IsSmooth K PUnit 0
      (punit_lieInvariant K) (punit_isSymm K) W := by
  intro v
  refine ⟨0, fun x _ => ?_⟩
  rw [punit_loop_eq_zero K x]
  change NormalizedEnvelopingAlgebra.mk K _
    (UniversalEnvelopingAlgebra.ι K (ofProd _ (0, 0))) • v = 0
  rw [Prod.mk_zero_zero, of_zero, map_zero, map_zero, zero_smul]

/-- For `𝔤 = 0`, the ring `U_0(ĝ)` has centre `K`. -/
def punitCenterEquiv :
    Subring.center (FormalAffineKacMoody.Enveloping K PUnit.{u + 1} 0
      (punit_lieInvariant K) (punit_isSymm K)) ≃* K where
  toFun c := punitCounit K c.1
  invFun s :=
    ⟨algebraMap K _ s, Subring.mem_center_iff.mpr fun a => (Algebra.commutes s a).symm⟩
  left_inv c := Subtype.ext (punit_algebraMap_counit K c)
  right_inv s := (punitCounit K).commutes s
  map_mul' c d := map_mul (punitCounit K) c.1 d.1

/-- For the zero Lie algebra, the completed centre `Z_κ(ĝ)` is `K`. -/
theorem completedCenter_punit_test : Nonempty
    (FormalAffineKacMoody.CompletedCenter K PUnit.{u + 1} 0
      (punit_lieInvariant K) (punit_isSymm K) ≃* K) :=
  ⟨(catCenterFullSubcategoryEquiv _ fun W => punit_isSmooth K W.carrier).trans
    ((catCenterModuleCatEquiv _).trans (punitCenterEquiv K))⟩

end Trivial

section Vacuum

variable (k : Type u)
  [Field k] [CharZero k]
  (g : Type u) [LieRing g] [LieAlgebra k g]

/-- Every `k`-linear derivation `ξ` of `k[[t]]` has the form `ξ(t) d/dt`, i.e. `ξ f = ξ(t) f'`. -/
theorem derivation_powerSeries_apply
    (δ : Derivation k k⟦X⟧ k⟦X⟧) (p : k⟦X⟧) :
    δ p = δ X * PowerSeries.derivative k p := by
  -- a derivation killing `t` kills polynomials, hence everything by `t`-adic approximation
  have vanish (D : Derivation k k⟦X⟧ k⟦X⟧) (hD : D X = 0) : D p = 0 := by
    have coe_eq : Polynomial.aeval (R := k) (X : k⟦X⟧) =
        Polynomial.coeToPowerSeries.algHom k := by
      refine Polynomial.algHom_ext ?_
      rw [Polynomial.aeval_X,
        Polynomial.coeToPowerSeries.algHom_apply,
        Polynomial.coe_X, Algebra.algebraMap_self,
        PowerSeries.map_id, id_eq]
    have poly (q : Polynomial k) : D (q : k⟦X⟧) = 0 := by
      have chain := Derivation.comp_aeval_eq (X : k⟦X⟧) D q
      rw [hD, smul_zero, coe_eq, Polynomial.coeToPowerSeries.algHom_apply,
        Algebra.algebraMap_self, PowerSeries.map_id] at chain
      exact chain
    refine PowerSeries.ext fun n => ?_
    rw [eq_X_pow_mul_shift_add_trunc (n + 1) p, map_add, poly, add_zero,
      Derivation.leibniz, Derivation.leibniz_pow, hD]
    simp only [mul_zero, smul_zero, add_zero,
      smul_eq_mul, coeff_X_pow_mul', map_zero]
    exact if_neg (by omega)
  have diff := vanish (δ - δ X • PowerSeries.derivative k) (by
    simp only [Derivation.coe_sub, Derivation.coe_smul,
      Pi.sub_apply, Pi.smul_apply, derivative_X,
      smul_eq_mul, mul_one, sub_self])
  rw [Derivation.coe_sub, Derivation.coe_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, sub_eq_zero] at diff
  exact diff

variable (B : LinearMap.BilinForm k g)
  (hB : B.lieInvariant g) (sB : B.IsSymm)

open LaurentSeries in
/-- Invariance under `Der O` of the cocycle defining `ĝ_κ`: `c(u, ξ v) = c(v, ξ u)`. -/
theorem kacMoodyCocycle_vectorField
    (δ : Derivation k k⟦X⟧ k⟦X⟧) (x y : formalLoopAlgebra k g) :
    cocycleMap k g B hB sB x ((vectorFieldDerivation k δ).toLinearMap.rTensor g y) =
      cocycleMap k g B hB sB y ((vectorFieldDerivation k δ).toLinearMap.rTensor g x) := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [LinearMap.zero_apply, map_zero]
  | add y₁ y₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul t b =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [LinearMap.zero_apply, map_zero]
    | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | tmul s a =>
      simp only [cocycleMap, kacMoodyCocycle,
        LinearMap.rTensor_tmul, vectorFieldDerivation_apply,
        LinearMap.compr₂_apply, LinearMap.BilinForm.tensorDistrib_tmul,
        residuePairing, constantPairing, LinearMap.comp_apply,
        Derivation.coeFn_coe, LinearMap.mul_apply',
        HahnSeries.coeff.linearMap_apply, sB.eq a b]
      congr 3
      ring

open TrivSqZeroExt in
/-- `Der O` acts on `U_κ(ĝ)` by derivations, i.e. the Leibniz rule holds. -/
theorem envelopingDerivation_mul
    (δ : Derivation k k⟦X⟧ k⟦X⟧)
    (x y : FormalAffineKacMoody.Enveloping k g B hB sB) :
    FormalAffineKacMoody.envelopingDerivation k g B hB sB δ (x * y) =
      x * FormalAffineKacMoody.envelopingDerivation k g B hB sB δ y +
        FormalAffineKacMoody.envelopingDerivation k g B hB sB δ x * y := by
  -- the lift to dual numbers is a section of the projection
  have retr : (fstHom k (FormalAffineKacMoody.Enveloping k g B hB sB)
      (FormalAffineKacMoody.Enveloping k g B hB sB)).comp
        (FormalAffineKacMoody.derivationLift k g B hB sB δ) = AlgHom.id k _ := by
    refine RingQuot.ringQuot_ext' k _ _ (UniversalEnvelopingAlgebra.hom_ext k ?_)
    refine LieHom.ext fun z => ?_
    have hz := FormalAffineKacMoody.derivationLift_ofLie k g B hB sB δ z
    simp only [FormalAffineKacMoody.ofLie, LieHom.comp_apply,
      AlgHom.coe_toLieHom, NormalizedEnvelopingAlgebra.mk] at hz
    simp only [LieHom.coe_comp, Function.comp_apply,
      AlgHom.coe_toLieHom, AlgHom.coe_comp, hz, fstHom_apply,
      fst_add, fst_inl, fst_inr, add_zero, AlgHom.id_apply]
  have fst_eq (c : FormalAffineKacMoody.Enveloping k g B hB sB) :
      (FormalAffineKacMoody.derivationLift k g B hB sB δ c).fst = c := by
    have pt := DFunLike.congr_fun retr c
    exact pt
  simp only [FormalAffineKacMoody.envelopingDerivationAux,
    FormalAffineKacMoody.envelopingDerivation_apply,
    LinearMap.coe_mk, AddHom.coe_mk, map_mul, snd_mul,
    fst_eq, smul_eq_mul, op_smul_eq_mul]

/-- The `Der O`-action on `V_κ(𝔤)` is compatible with that of `ĝ_κ`:
`ξ(a·v) = ξ(a)·v + a·ξ(v)`. -/
theorem vacuumDerivation_smul
    (δ : Derivation k k⟦X⟧ k⟦X⟧)
    (x : FormalAffineKacMoody.Enveloping k g B hB sB)
    (m : FormalAffineKacMoody.VacuumModule k g B hB sB) :
    FormalAffineKacMoody.vacuumDerivation k g B hB sB δ (x • m) =
      FormalAffineKacMoody.envelopingDerivation k g B hB sB δ x • m +
        x • FormalAffineKacMoody.vacuumDerivation k g B hB sB δ m := by
  refine Submodule.Quotient.induction_on _ m fun c => ?_
  have leib := (envelopingDerivation_mul k g B hB sB δ x c).trans (add_comm _ _)
  exact (congrArg Submodule.Quotient.mk leib).trans (Submodule.Quotient.mk_add _)

/-- The vacuum vector `|0⟩` is annihilated by `Der O`. -/
theorem vacuumDerivation_vacuum
    (δ : Derivation k k⟦X⟧ k⟦X⟧) :
    FormalAffineKacMoody.vacuumDerivation k g B hB sB δ
      (FormalAffineKacMoody.vacuum k g B hB sB) = 0 := by
  have kill : FormalAffineKacMoody.envelopingDerivation k g B hB sB δ 1 = 0 := by
    have leib := envelopingDerivation_mul k g B hB sB δ 1 1
    rw [mul_one, one_mul, mul_one] at leib
    exact left_eq_add.mp leib
  rw [FormalAffineKacMoody.vacuum,
    FormalAffineKacMoody.vacuumDerivation_mk,
    kill, Submodule.Quotient.mk_zero]

/-- `U_κ(ĝ)` is commutative as soon as `ĝ_κ` has zero bracket. -/
theorem enveloping_commute
    (triv : ∀ p q : FormalAffineKacMoody k g B hB sB, ⁅p, q⁆ = 0)
    (x y : FormalAffineKacMoody.Enveloping k g B hB sB) : Commute x y := by
  let proj : TensorAlgebra k (FormalAffineKacMoody k g B hB sB) →ₐ[k]
      FormalAffineKacMoody.Enveloping k g B hB sB :=
    (NormalizedEnvelopingAlgebra.mk k _).comp
      (UniversalEnvelopingAlgebra.mkAlgHom k _)
  have onto : Function.Surjective proj := by
    intro d
    obtain ⟨e, rfl⟩ := RingQuot.mkAlgHom_surjective k _ d
    obtain ⟨w, rfl⟩ := RingCon.mkₐ_surjective (α := k) _ e
    exact ⟨w, rfl⟩
  have proj_ι (p : FormalAffineKacMoody k g B hB sB) :
      proj (TensorAlgebra.ι k p) = FormalAffineKacMoody.ofLie k g B hB sB p := rfl
  -- an element commuting with the generators commutes with everything
  have spread (d : FormalAffineKacMoody.Enveloping k g B hB sB)
      (hd : ∀ p : FormalAffineKacMoody k g B hB sB,
        Commute (FormalAffineKacMoody.ofLie k g B hB sB p) d)
      (e : FormalAffineKacMoody.Enveloping k g B hB sB) : Commute e d := by
    obtain ⟨w, rfl⟩ := onto e
    induction w using TensorAlgebra.induction with
    | algebraMap c =>
      rw [AlgHom.commutes]
      exact Algebra.commute_algebraMap_left c _
    | ι p =>
      rw [proj_ι]
      exact hd p
    | mul w₁ w₂ h₁ h₂ =>
      rw [map_mul]
      exact h₁.mul_left h₂
    | add w₁ w₂ h₁ h₂ =>
      rw [map_add]
      exact h₁.add_left h₂
  have gens (p q : FormalAffineKacMoody k g B hB sB) :
      Commute (FormalAffineKacMoody.ofLie k g B hB sB p)
        (FormalAffineKacMoody.ofLie k g B hB sB q) := by
    have br := FormalAffineKacMoody.ofLie_lie k g B hB sB p q
    rw [triv, map_zero] at br
    exact sub_eq_zero.mp br.symm
  exact spread y (fun p => (spread _ (fun q => gens q p) y).symm) x

/-- The vacuum vector `|0⟩ ∈ V_κ(𝔤)` is killed by `𝔤[[t]]`. -/
theorem loop_smul_vacuum (x : formalLoopAlgebra k g)
    (hx : x ∈ FormalLoopAlgebra.congruence k g 0) :
    FormalAffineKacMoody.loop k g B hB sB x •
      FormalAffineKacMoody.vacuum k g B hB sB = 0 := by
  rw [FormalAffineKacMoody.vacuum,
    ← Submodule.Quotient.mk_smul,
    smul_eq_mul, mul_one]
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  exact Submodule.subset_span ⟨x, hx, rfl⟩

variable [FiniteDimensional k g]

theorem critical_lieInvariant : (kacMoodyForm k g).lieInvariant g := by
  intro a b c
  simp only [kacMoodyForm,
    LinearMap.smul_apply, neg_smul, LinearMap.neg_apply,
    LieModule.traceForm_lieInvariant k g g a b c,
    smul_eq_mul, mul_neg, neg_neg]

theorem critical_isSymm : (kacMoodyForm k g).IsSymm := by
  refine ⟨fun a b => ?_⟩
  simp only [kacMoodyForm,
    LinearMap.smul_apply, neg_smul, LinearMap.neg_apply,
    LieModule.traceForm_comm k g g a b, smul_eq_mul]

/-- Since `|0⟩` generates `V_{κc}`, an element `φ` of `z_𝔤(O) = End_{ĝ}(V_{κc})` is determined by
`φ|0⟩`. -/
theorem feiginFrenkel_eval_injective : Function.Injective
    fun χ : FeiginFrenkelAlgebra k g =>
      χ (FormalAffineKacMoody.vacuum k g _
        (critical_lieInvariant k g) (critical_isSymm k g)) := by
  have cyclic (a : FormalAffineKacMoody.Enveloping k g _
        (critical_lieInvariant k g) (critical_isSymm k g)) :
      (Submodule.Quotient.mk a : CriticalVacuumModule k g) =
        a • FormalAffineKacMoody.vacuum k g _
          (critical_lieInvariant k g) (critical_isSymm k g) := by
    rw [FormalAffineKacMoody.vacuum,
      ← Submodule.Quotient.mk_smul,
      smul_eq_mul, mul_one]
  intro χ₁ χ₂ agree
  refine LinearMap.ext fun m => Submodule.Quotient.induction_on _ m fun a => ?_
  rw [cyclic a, map_smul, map_smul]
  exact congrArg (a • ·) agree

/-- The algebra `FormalAffineKacMoody` taken at `κ = κc` is the imported `KacMoodyExtension`
(row 3). -/
theorem formalAffineKacMoody_critical_eq : FormalAffineKacMoody k g (kacMoodyForm k g)
    (critical_lieInvariant k g) (critical_isSymm k g) = KacMoodyExtension k g := rfl

/-- The central element `FormalAffineKacMoody.one` taken at `κ = κc` is the imported
`KacMoodyExtension.one` (row 3). -/
theorem formalAffineKacMoody_one_critical_eq : ((FormalAffineKacMoody.one k g
      (kacMoodyForm k g) (critical_lieInvariant k g) (critical_isSymm k g) :
        FormalAffineKacMoody k g (kacMoodyForm k g) _ _) : KacMoodyExtension k g) =
      (KacMoodyExtension.one k g : KacMoodyExtension k g) := rfl

omit [FiniteDimensional k g] in
/-- Evaluation at `|0⟩` intertwines the `Der O`-actions on `End_{ĝ}(V_κ)` (which is
`feiginFrenkelDerivation` at `κc`) and on `V_κ`: as `Der O` kills `|0⟩`, one has
`(ξ·φ)|0⟩ = ξ(φ|0⟩)`. -/
theorem vacuumEndDerivation_vacuum
    (δ : Derivation k k⟦X⟧ k⟦X⟧)
    (χ : Module.End (FormalAffineKacMoody.Enveloping k g B hB sB)
      (FormalAffineKacMoody.VacuumModule k g B hB sB)) :
    FormalAffineKacMoody.vacuumEndDerivationAux k g B hB sB δ χ
        (FormalAffineKacMoody.vacuum k g B hB sB) =
      FormalAffineKacMoody.vacuumDerivation k g B hB sB δ
        (χ (FormalAffineKacMoody.vacuum k g B hB sB)) := by
  have kill := vacuumDerivation_vacuum k g B hB sB δ
  simp only [FormalAffineKacMoody.vacuumEndDerivationAux_apply, kill,
    map_zero, sub_zero]

/-- `|0⟩` is an element of `z(𝔤)`. -/
theorem vacuum_mem_criticalVacuumCenter : FormalAffineKacMoody.vacuum k g _
    (critical_lieInvariant k g) (critical_isSymm k g) ∈ criticalVacuumCenter k g := by
  show ∀ x ∈ FormalLoopAlgebra.congruence k g 0, _
  intro x hx
  exact loop_smul_vacuum k g _
    (critical_lieInvariant k g) (critical_isSymm k g) x hx

/-- One half of `z_𝔤(O) ≅ z(𝔤)`: for `φ ∈ z_𝔤(O)` the vector `φ|0⟩` belongs to `z(𝔤)`. -/
theorem feiginFrenkel_eval_mem (χ : FeiginFrenkelAlgebra k g) :
    χ (FormalAffineKacMoody.vacuum k g _
      (critical_lieInvariant k g) (critical_isSymm k g)) ∈ criticalVacuumCenter k g := by
  show ∀ x ∈ FormalLoopAlgebra.congruence k g 0, _
  intro x hx
  have kill := loop_smul_vacuum k g _
    (critical_lieInvariant k g) (critical_isSymm k g) x hx
  rw [← χ.map_smul, kill, map_zero]

end Vacuum

section AbelianTest

variable (k : Type u)
  [Field k] [CharZero k]

/-- When `𝔤 = k` the critical form `κc` is zero, and `ĝ_{κc}` has zero bracket. -/
theorem critical_self_bracket_eq_zero
    (p q : FormalAffineKacMoody k k (kacMoodyForm k k)
      (critical_lieInvariant k k) (critical_isSymm k k)) :
    ⁅p, q⁆ = 0 := by
  have triv : LieModule.IsTrivial k k :=
    ⟨fun a b => by rw [Ring.lie_def, mul_comm, sub_self]⟩
  have form_zero (a b : k) : kacMoodyForm k k a b = 0 := by
    simp only [kacMoodyForm, killingForm,
      LieModule.traceForm_eq_zero_of_isTrivial,
      smul_zero, LinearMap.zero_apply]
  have cocycle_zero (x y : formalLoopAlgebra k k) :
      cocycleMap k k (kacMoodyForm k k)
        (critical_lieInvariant k k) (critical_isSymm k k) x y = 0 := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
    | tmul t b =>
      induction x using TensorProduct.induction_on with
      | zero => simp only [LinearMap.zero_apply, map_zero]
      | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
      | tmul s a =>
        simp [cocycleMap, kacMoodyCocycle, LinearMap.BilinForm.tmul, form_zero]
  simp only [bracket_ofTwoCocycle, loop_bracket_eq_zero,
    trivial_lie_zero, sub_zero, add_zero]
  rw [cocycle_zero]
  rfl

/-- Test (first half, which also tests `z(𝔤)`): if `𝔤 = k`, then `z(𝔤)` is all of
`V_{κc}(𝔤)`. -/
theorem criticalVacuumCenter_self :
    criticalVacuumCenter k k = ⊤ := by
  refine eq_top_iff.mpr fun m _ => ?_
  show ∀ x ∈ FormalLoopAlgebra.congruence k k 0, _
  intro x hx
  refine Submodule.Quotient.induction_on _ m fun c => ?_
  -- the class of a loop in `𝔤[[t]]` is zero, and it can be moved past `c`
  have class_zero : (Submodule.Quotient.mk (FormalAffineKacMoody.loop k k _ _ _ x) :
      CriticalVacuumModule k k) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.subset_span ⟨x, hx, rfl⟩)
  rw [← Submodule.Quotient.mk_smul,
    smul_eq_mul,
    (enveloping_commute k k _ _ _ (critical_self_bracket_eq_zero k) _ c).eq,
    ← smul_eq_mul, Submodule.Quotient.mk_smul, class_zero, smul_zero]

/-- Test (second half): the algebra `z_𝔤(O)` is commutative when `𝔤 = k`. -/
theorem feiginFrenkelAlgebra_self_comm
    (χ₁ χ₂ : FeiginFrenkelAlgebra k k) :
    χ₁ * χ₂ = χ₂ * χ₁ := by
  -- every vector is obtained from `|0⟩` by the enveloping algebra
  have gen (m : CriticalVacuumModule k k) :
      ∃ c : FormalAffineKacMoody.Enveloping k k _
          (critical_lieInvariant k k) (critical_isSymm k k),
        m = c • FormalAffineKacMoody.vacuum k k _
          (critical_lieInvariant k k) (critical_isSymm k k) := by
    refine Submodule.Quotient.induction_on _ m fun c => ⟨c, ?_⟩
    rw [FormalAffineKacMoody.vacuum,
      ← Submodule.Quotient.mk_smul,
      smul_eq_mul, mul_one]
  obtain ⟨c, hc⟩ := gen (χ₁ (FormalAffineKacMoody.vacuum k k _
    (critical_lieInvariant k k) (critical_isSymm k k)))
  obtain ⟨d, hd⟩ := gen (χ₂ (FormalAffineKacMoody.vacuum k k _
    (critical_lieInvariant k k) (critical_isSymm k k)))
  -- the two composites multiply `|0⟩` by `d * c` and by `c * d`
  have first := (congrArg χ₁ hd).trans ((χ₁.map_smul d _).trans
    ((congrArg (d • ·) hc).trans (smul_smul d c _)))
  have second := (congrArg χ₂ hc).trans ((χ₂.map_smul c _).trans
    ((congrArg (c • ·) hd).trans (smul_smul c d _)))
  have swap := (enveloping_commute k k _ _ _
    (critical_self_bracket_eq_zero k) d c).eq
  apply feiginFrenkel_eval_injective k k
  exact first.trans ((congrArg (· • _) swap).trans second.symm)

end AbelianTest

section Densities

variable (R : Type u) [CommRing R]

/-- The density `tⁿ (dt)^λ` is an eigenvector of `t∂_t`, with eigenvalue `n + λ`. -/
theorem densityAction_euler
    (w : R) (m : ℕ) :
    densityAction R w ((X : R⟦X⟧) • derivative R) (X ^ m) =
      ((m : R) + w) • X ^ m := by
  simp only [densityAction,
    LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.smul_apply,
    Derivation.coeFn_coe, Derivation.smul_apply,
    derivative_X, derivative_pow,
    smul_eq_mul, mul_one, one_mul]
  cases m with
  | zero => simp
  | succ j =>
    rw [Nat.add_sub_cancel,
      smul_eq_C_mul, smul_eq_C_mul,
      map_add, map_natCast]
    ring

/-- The vector field `∂_t` (that is, `φ = 1`) acts by `d/dt` on `Ω^λ`, whatever `λ` is. -/
theorem densityAction_derivative
    (w : R) (p : R⟦X⟧) :
    densityAction R w (derivative R) p =
      derivative R p := by
  simp [densityAction]

/-- For `λ = 1`, i.e. on one-forms, `ξ` sends `dt` to `d(ξ(t))`. -/
theorem densityAction_one_one
    (δ : Derivation R R⟦X⟧ R⟦X⟧) :
    densityAction R 1 δ 1 =
      derivative R (δ X) := by
  simp [densityAction]

omit [CommRing R] in
/-- For `λ = 0`, i.e. on functions, the action of `ξ ∈ Der O` is just `ξ`. -/
theorem densityAction_zero
    {K : Type u} [Field K] [CharZero K]
    (δ : Derivation K K⟦X⟧ K⟦X⟧) (p : K⟦X⟧) :
    densityAction K 0 δ p = δ p := by
  rw [derivation_powerSeries_apply K δ p]
  simp [densityAction]

end Densities

section Torsor

open AlgebraicGeometry
open TensorProduct

variable {R B Q G : Type*}
  [CommRing R]
  [CommRing B] [Algebra R B]
  [CommRing Q] [Algebra R Q] [Algebra B Q] [IsScalarTower R B Q]
  [CommRing G] [HopfAlgebra R G]

/-- Twisting the trivial comodule `R` gives a module whose sections include the functions on
`Spec B`. -/
theorem algebraMap_tmul_mem_twist
    (T : DerOTorsor R B Q G) (b : B) :
    algebraMap B Q b ⊗ₜ[R] (1 : R) ∈
      T.twist (TensorProduct.mk R G R 1) := by
  simp only [DerOTorsor.twist,
    LinearMap.mem_eqLocus, LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_coe,
    AlgebraTensorModule.rTensor_tmul,
    AlgebraTensorModule.lTensor_tmul, TensorProduct.mk_apply,
    AlgebraTensorModule.assoc_symm_tmul,
    AlgHom.toLinearMap_apply, AlgHom.commutes,
    Algebra.TensorProduct.algebraMap_apply]

/-- On the sections coming from `B`, the action of `Der O` is the one it has on `B`. -/
theorem twistAction_algebraMap
    (T : DerOTorsor R B Q G)
    (δ : Derivation R R⟦X⟧ R⟦X⟧) (b : B) :
    (T.twistAction (TensorProduct.mk R G R 1) δ
        ⟨_, algebraMap_tmul_mem_twist T b⟩ : Q ⊗[R] R) =
      algebraMap B Q (T.derA δ b) ⊗ₜ[R] (1 : R) := by
  have base := T.derP_algebraMap δ b
  simp only [DerOTorsor.twistAction,
    LinearMap.restrict_apply,
    LinearMap.rTensor_tmul]
  exact congrArg (· ⊗ₜ[R] (1 : R)) base

end Torsor

section TrivialTorsor

open AlgebraicGeometry
open TensorProduct

variable {R B G : Type*}
  [CommRing R]
  [CommRing B] [Algebra R B]
  [CommRing G] [HopfAlgebra R G]
  {M : Type*}
  [AddCommGroup M] [Module R M]

/-- Let `P = B ⊗ G` be the trivial torsor, with coaction `1 ⊗ Δ`, and `M` a left
`G`-comodule. Then `b ⊗ m ↦ (b ⊗ m₋₁) ⊗ m₀` identifies the `B`-module `B ⊗ M` with
`M_{LA} = twist γ`. -/
theorem twist_trivial_test
    (T : DerOTorsor R B (B ⊗[R] G) G)
    (trivial_coaction : ∀ (b : B) (g : G),
      T.coaction (b ⊗ₜ[R] g) =
        (TensorProduct.assoc R B G G).symm
          (b ⊗ₜ[R] Coalgebra.comul (R := R) g))
    (γ : M →ₗ[R] G ⊗[R] M)
    (counital : ∀ m,
      TensorProduct.lid R M
        ((Coalgebra.counit (R := R) (A := G)).rTensor M (γ m)) = m)
    (coassoc : ∀ m,
      TensorProduct.assoc R G G M
        ((Coalgebra.comul (R := R) (A := G)).rTensor M (γ m)) =
          γ.lTensor G (γ m)) :
    Nonempty
      (T.twist γ ≃ₗ[B] B ⊗[R] M) := by
  -- `push` is induced by the coaction on `M`, `collapse` by the counit of `G`
  let push : B ⊗[R] M →ₗ[B] (B ⊗[R] G) ⊗[R] M :=
    (AlgebraTensorModule.assoc R R B B G M).symm.toLinearMap ∘ₗ
      AlgebraTensorModule.lTensor B B γ
  let collapse : (B ⊗[R] G) ⊗[R] M →ₗ[B] B ⊗[R] M :=
    AlgebraTensorModule.rTensor R M
      ((AlgebraTensorModule.rid R B B).toLinearMap ∘ₗ
        AlgebraTensorModule.lTensor B B
          (Coalgebra.counit (R := R) (A := G)))
  have push_tmul (b : B) (m : M) :
      push (b ⊗ₜ m) =
        (AlgebraTensorModule.assoc R R B B G M).symm (b ⊗ₜ γ m) := rfl
  have collapse_tmul (b : B) (g : G) (m : M) :
      collapse ((b ⊗ₜ g) ⊗ₜ m) =
        (Coalgebra.counit (R := R) g • b) ⊗ₜ m := rfl
  have collapse_assoc (b : B) (t : G ⊗[R] M) :
      collapse ((AlgebraTensorModule.assoc R R B B G M).symm (b ⊗ₜ t)) =
        b ⊗ₜ TensorProduct.lid R M
          ((Coalgebra.counit (R := R) (A := G)).rTensor M t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, tmul_zero]
    | tmul g m =>
      rw [AlgebraTensorModule.assoc_symm_tmul,
        collapse_tmul,
        LinearMap.rTensor_tmul,
        lid_tmul, smul_tmul]
    | add t₁ t₂ e₁ e₂ => simp only [map_add, tmul_add, e₁, e₂]
  -- `collapse` undoes `push`, by the counit axiom
  have collapse_push (t : B ⊗[R] M) : collapse (push t) = t := by
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul b m => rw [push_tmul, collapse_assoc, counital]
    | add t₁ t₂ e₁ e₂ => rw [map_add, map_add, e₁, e₂]
  -- `push` lands in the twist, by coassociativity
  have push_mem (t : B ⊗[R] M) : push t ∈ T.twist γ := by
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact (T.twist γ).zero_mem
    | add t₁ t₂ e₁ e₂ =>
      rw [map_add]
      exact (T.twist γ).add_mem e₁ e₂
    | tmul b m =>
      let place : (G ⊗[R] G) ⊗[R] M →ₗ[R] ((B ⊗[R] G) ⊗[R] G) ⊗[R] M :=
        LinearMap.rTensor M
          (LinearMap.rTensor G (TensorProduct.mk R B G b))
      have by_torsor (s : G ⊗[R] M) :
          AlgebraTensorModule.rTensor R M T.coaction.toLinearMap
            ((AlgebraTensorModule.assoc R R B B G M).symm (b ⊗ₜ s)) =
          place ((Coalgebra.comul (R := R) (A := G)).rTensor M s) := by
        induction s using TensorProduct.induction_on with
        | zero => simp only [map_zero, tmul_zero]
        | add s₁ s₂ e₁ e₂ => simp only [map_add, tmul_add, e₁, e₂]
        | tmul g n =>
          rw [AlgebraTensorModule.assoc_symm_tmul,
            AlgebraTensorModule.rTensor_tmul,
            AlgHom.toLinearMap_apply,
            trivial_coaction,
            LinearMap.rTensor_tmul]
          induction Coalgebra.comul (R := R) g
            using TensorProduct.induction_on with
          | zero => simp only [map_zero, zero_tmul, tmul_zero]
          | add c d ec ed => simp only [map_add, add_tmul, tmul_add, ec, ed]
          | tmul _ _ => rfl
      have by_comodule (s : G ⊗[R] M) :
          (AlgebraTensorModule.assoc R R B (B ⊗[R] G) G M).symm
            (AlgebraTensorModule.lTensor B (B ⊗[R] G) γ
              ((AlgebraTensorModule.assoc R R B B G M).symm (b ⊗ₜ s))) =
          place ((TensorProduct.assoc R G G M).symm (γ.lTensor G s)) := by
        induction s using TensorProduct.induction_on with
        | zero => simp only [map_zero, tmul_zero]
        | add s₁ s₂ e₁ e₂ => simp only [map_add, tmul_add, e₁, e₂]
        | tmul g n =>
          rw [AlgebraTensorModule.assoc_symm_tmul,
            AlgebraTensorModule.lTensor_tmul,
            LinearMap.lTensor_tmul]
          induction γ n
            using TensorProduct.induction_on with
          | zero => simp only [map_zero, tmul_zero]
          | add c d ec ed => simp only [map_add, tmul_add, ec, ed]
          | tmul _ _ => rfl
      simp only [DerOTorsor.twist,
        LinearMap.mem_eqLocus,
        LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_coe]
      rw [push_tmul, by_torsor, by_comodule,
        ← coassoc, LinearEquiv.symm_apply_apply]
  -- `squash` is the counit on the first of two factors `G`
  let squash : (B ⊗[R] G) ⊗[R] G →ₗ[R] B ⊗[R] G :=
    LinearMap.rTensor G
      ((TensorProduct.rid R B).toLinearMap ∘ₗ
        LinearMap.lTensor B (Coalgebra.counit (R := R) (A := G)))
  let squashM := squash.rTensor M
  have squash_assoc (b : B) (t : G ⊗[R] G) :
      squash ((TensorProduct.assoc R B G G).symm (b ⊗ₜ t)) =
        b ⊗ₜ TensorProduct.lid R G
          ((Coalgebra.counit (R := R) (A := G)).rTensor G t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, tmul_zero]
    | add t₁ t₂ e₁ e₂ => simp only [map_add, tmul_add, e₁, e₂]
    | tmul g g' =>
      rw [TensorProduct.assoc_symm_tmul,
        LinearMap.rTensor_tmul,
        LinearMap.rTensor_tmul,
        lid_tmul, ← smul_tmul]
      rfl
  have squashM_torsor (t : (B ⊗[R] G) ⊗[R] M) :
      squashM (AlgebraTensorModule.rTensor R M
        T.coaction.toLinearMap t) = t := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add t₁ t₂ e₁ e₂ => rw [map_add, map_add, e₁, e₂]
    | tmul q m =>
      rw [AlgebraTensorModule.rTensor_tmul,
        LinearMap.rTensor_tmul]
      congr 1
      induction q using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add q₁ q₂ e₁ e₂ => rw [map_add, map_add, e₁, e₂]
      | tmul b g =>
        rw [AlgHom.toLinearMap_apply,
          trivial_coaction, squash_assoc,
          Coalgebra.rTensor_counit_comul,
          lid_tmul, one_smul]
  have squashM_comodule (t : (B ⊗[R] G) ⊗[R] M) :
      squashM ((AlgebraTensorModule.assoc R R B (B ⊗[R] G) G M).symm
        (AlgebraTensorModule.lTensor B (B ⊗[R] G) γ t)) =
      push (collapse t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add t₁ t₂ e₁ e₂ => simp only [map_add, e₁, e₂]
    | tmul q m =>
      induction q using TensorProduct.induction_on with
      | zero => simp only [map_zero, zero_tmul]
      | add q₁ q₂ e₁ e₂ => simp only [map_add, add_tmul, e₁, e₂]
      | tmul b g =>
        rw [collapse_tmul, push_tmul,
          AlgebraTensorModule.lTensor_tmul]
        induction γ m
          using TensorProduct.induction_on with
        | zero => simp only [map_zero, tmul_zero]
        | add c d ec ed => simp only [map_add, tmul_add, ec, ed]
        | tmul _ _ =>
          rw [AlgebraTensorModule.assoc_symm_tmul,
            AlgebraTensorModule.assoc_symm_tmul]
          rfl
  -- an element of the twist is recovered from its image under `collapse`
  have push_collapse (z : T.twist γ) : push (collapse z) = z := by
    have agree := z.2
    simp only [DerOTorsor.twist,
      LinearMap.mem_eqLocus,
      LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe] at agree
    rw [← squashM_comodule, ← agree, squashM_torsor]
  refine ⟨LinearEquiv.ofLinearMap
    (collapse ∘ₗ (T.twist γ).subtype)
    (push.codRestrict (T.twist γ) push_mem) ?_ ?_⟩
  · exact LinearMap.ext collapse_push
  · exact LinearMap.ext fun z => Subtype.ext (push_collapse z)

end TrivialTorsor

end CenterSanity
