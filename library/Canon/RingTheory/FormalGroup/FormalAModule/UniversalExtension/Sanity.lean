import Canon.RingTheory.FormalGroup.FormalAModule.UniversalExtension
import Canon.RingTheory.FormalGroup.FormalAModule.Frobenius.Sanity
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.LocalRing.Basic

noncomputable section

open MvPowerSeries TensorProduct

namespace FormalAModule.UniversalExtensionSanity

/-- `X_i(a) = a_i`. -/
theorem subst_X' {R τ σ : Type*} [CommRing R] (i : σ) (a : σ → MvPowerSeries τ R) :
    (X i : MvPowerSeries σ R).subst a = a i := by
  rw [← MvPolynomial.coe_X, subst_coe, MvPolynomial.aeval_X]

/-- `G_a^m(a, b) = a + b`. -/
theorem subst₂_additive {B τ : Type*} [CommRing B] {m : ℕ} (a b : Fin m → MvPowerSeries τ B) :
    MvFormalGroup.subst₂ (MvFormalGroup.additive B m).toFun a b = a + b := by
  funext i
  have e : (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × Fin m) B) =
      ((MvPolynomial.X (0, i) + MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × Fin m) B) :
        MvPowerSeries (Fin 2 × Fin m) B) := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_X]
  change (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × Fin m) B).subst _ = _
  rw [e, subst_coe]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_add, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply]

/-- `(r X_i)(a) = r a_i`. -/
theorem subst_smul_X {B τ : Type*} [CommRing B] {m : ℕ} (r : B) (i : Fin m)
    (a : Fin m → MvPowerSeries τ B) : (r • X i : MvPowerSeries (Fin m) B).subst a = r • a i := by
  have e : (r • X i : MvPowerSeries (Fin m) B) =
      ((MvPolynomial.C r * MvPolynomial.X i : MvPolynomial (Fin m) B) :
        MvPowerSeries (Fin m) B) := by
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_C, MvPolynomial.coe_X, smul_eq_C_mul]
  rw [e, subst_coe]
  simp only [map_mul, MvPolynomial.algHom_C, MvPolynomial.aeval_X, smul_eq_C_mul]
  rfl

/-- The additive formal `A`-module `G_a^m`, `ρ(a)(X) = aX`. -/
def additiveModule (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] (m : ℕ) :
    MvFormalAModule A B m where
  law := MvFormalGroup.additive B m
  comm := ⟨by rw [subst₂_additive]; funext i; exact add_comm _ _⟩
  smul a i := algebraMap A B a • X i
  constantCoeff_smul a i := by simp only [algebraMap_smul, constantCoeff_smul, constantCoeff_X,
      smul_zero]
  smul_map_add a := by
    rw [subst₂_additive]
    funext i
    simp only [subst_smul_X, Pi.add_apply]
    exact smul_add _ _ _
  smul_add a b := by
    rw [subst₂_additive]
    funext i
    simp only [map_add, add_smul, algebraMap_smul, Pi.add_apply]
  smul_mul a b := by
    funext i
    rw [subst_smul_X, smul_smul, map_mul]
  smul_one := by funext i; simp only [map_one, one_smul]
  coeff_smul a i j := by
    rw [MvPowerSeries.coeff_smul, coeff_X]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte, mul_one]
    · rw [if_neg (fun h' ↦ h ((Finsupp.single_left_inj one_ne_zero).mp h').symm), if_neg h,
        mul_zero]

/-- `𝔽_3` over itself, `π = 0`, `q = 3`, `σ = id` (`b^3 = b`). -/
def setting3 : LubinTateSetting (ZMod 3) 0 3 (ZMod 3) where
  σ := AlgHom.id _ _
  maximalIdeal_eq := by
    rw [IsLocalRing.maximalIdeal_eq_bot, map_zero, Ideal.span_singleton_eq_bot.mpr rfl]
  sub_pow_mem b := by
    rw [map_zero, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot, AlgHom.id_apply,
      ZMod.pow_card, sub_self]

/-- `σ = id` in `setting3`. -/
theorem setting3_σ (c : ZMod 3) : (setting3.σ : ZMod 3 →+* ZMod 3) c = c := rfl

/-- The shift `e_0 ↦ e_1`, `e_1 ↦ 0` on `𝔽_3^2`. -/
def shift3 : (Fin 2 → ZMod 3) →ₛₗ[(setting3.σ : ZMod 3 →+* ZMod 3)] (Fin 2 → ZMod 3) where
  toFun v := ![0, v 0]
  map_add' x y := by
    ext i
    fin_cases i
    · simp only [Fin.isValue, Pi.add_apply, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta,
          Matrix.cons_val_zero, add_zero]
    · simp only [Fin.isValue, Pi.add_apply, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
  map_smul' c x := by
    ext i
    fin_cases i
    · simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul, Nat.succ_eq_add_one, Nat.reduceAdd,
          Fin.zero_eta, Matrix.cons_val_zero, setting3_σ, mul_zero]
    · simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul, Nat.succ_eq_add_one, Nat.reduceAdd,
          Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, setting3_σ]

/-- The zero map `η = 0` on `𝔽_3^2`. -/
def zero3 : (Fin 2 → ZMod 3) →ₛₗ[(setting3.σ : ZMod 3 →+* ZMod 3)] (Fin 2 → ZMod 3) := 0

/-- Over `𝔽_3` with `π = 0` (`π⁻¹ = 0`), `g(M, η) = X`. -/
theorem lubinTateLog_zmod3 {h : ℕ} (σ : ZMod 3 →ₐ[ZMod 3] ZMod 3)
    (D : Matrix (Fin h) (Fin h) (ZMod 3)) (i : Fin h) :
    lubinTateLog (ZMod 3) (0 : ZMod 3) 3 σ D i = X i := by
  have hzero : ∀ k, lubinTateLogCoeff (ZMod 3) (0 : ZMod 3) σ D (k + 1) = 0 := fun k ↦ by
    show ((1 : ZMod 3) ⊗ₜ[ZMod 3] (algebraMap (ZMod 3) (ZMod 3) 0)⁻¹) • _ = _
    rw [map_zero, inv_zero, TensorProduct.tmul_zero]
    ext a b
    simp only [Matrix.smul_apply, smul_eq_mul, zero_mul, Matrix.zero_apply]
  ext n
  change (∑ l : Fin h, _) = _
  have key : ∀ l, (if n = Finsupp.single l (3 ^ Nat.log 3 (n l)) then
      lubinTateLogCoeff (ZMod 3) (0 : ZMod 3) σ D (Nat.log 3 (n l)) i l else 0) =
      if n = Finsupp.single l 1 then (1 : Matrix (Fin h) (Fin h) _) i l else 0 := by
    intro l
    rcases hk : Nat.log 3 (n l) with _ | k
    · rw [pow_zero]; rfl
    · rw [hzero k, Matrix.zero_apply, ite_self, if_neg]
      rintro rfl
      simp only [Finsupp.single_eq_same, Nat.log_one_right, Nat.right_eq_add, Nat.add_eq_zero_iff,
          one_ne_zero, and_false] at hk
  simp only [key]
  rw [coeff_X, Finset.sum_eq_single i]
  · rw [Matrix.one_apply_eq]
  · intro l _ hl
    rw [Matrix.one_apply_ne (Ne.symm hl), ite_self]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- `G(𝔽_3², shift)` over `𝔽_3` with `π = 0`: `𝔾_a²` with `ρ(a)(X) = aX`. -/
def additiveLT2 :
    GeneralizedLubinTate (ZMod 3) setting3 (Pi.basisFun (ZMod 3) (Fin 2)) shift3 where
  toMvFormalAModule := additiveModule (ZMod 3) (ZMod 3) 2
  log_law i := by
    simp only [lubinTateLog_zmod3, subst_X']
    show MvPowerSeries.map _ (X (0, i) + X (1, i)) = _
    rw [map_add, map_X, map_X]
  log_smul a i := by
    simp only [lubinTateLog_zmod3, subst_X']
    show MvPowerSeries.map _ (algebraMap (ZMod 3) (ZMod 3) a • X i) = _
    rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C, map_X,
      Algebra.TensorProduct.algebraMap_apply]
    rfl

/-- Curves add coordinatewise in `additiveLT2` (`𝔾_a²`). -/
theorem toFun_add (γ δ : additiveLT2.law.Curve) : (γ + δ).toFun = γ.toFun + δ.toFun :=
  subst₂_additive γ.toFun δ.toFun

/-- `b ↦ b ⊗ 1`, `𝔽_3 → 𝔽_3 ⊗ 𝔽_3`, is injective. -/
theorem includeLeft_injective : Function.Injective
    (Algebra.TensorProduct.includeLeftRingHom : ZMod 3 →+* ZMod 3 ⊗[ZMod 3] ZMod 3) := by
  intro a b hab
  change a ⊗ₜ[ZMod 3] (1 : ZMod 3) = b ⊗ₜ[ZMod 3] (1 : ZMod 3) at hab
  have := congrArg (Algebra.TensorProduct.rid (ZMod 3) (ZMod 3) (ZMod 3)) hab
  rwa [Algebra.TensorProduct.rid_tmul, Algebra.TensorProduct.rid_tmul, one_smul, one_smul] at this

/-- `ε p = a` when `a` is the only solution of `p`. -/
theorem epsilon_eq_of_iff {α : Type*} [Nonempty α] {p : α → Prop} (a : α)
    (h : ∀ b, p b ↔ b = a) : Classical.epsilon p = a :=
  (h _).mp (Classical.epsilon_spec ⟨a, (h a).mpr rfl⟩)

/-- The lifting setting with `η = ζ = ` the shift on `𝔽_3²`, `π = 0`. -/
def lifting3 : LubinTateLiftingSetting setting3 shift3 where
  bijective_σ := Function.bijective_id
  isAdicComplete := by
    rw [map_zero, Ideal.span_singleton_eq_bot.mpr rfl]
    infer_instance
  ζ := shift3.toAddMonoidHom
  map_σ_smul b x := shift3.map_smulₛₗ b x
  η_ζ x := by
    ext i
    fin_cases i
    · simp only [shift3, Fin.isValue, LinearMap.toAddMonoidHom_coe, LinearMap.coe_mk, AddHom.coe_mk,
          Fin.zero_eta, Matrix.cons_val_zero, Algebra.algebraMap_self, RingHom.id_apply,
          Pi.smul_apply, smul_eq_mul, zero_mul]
    · simp only [shift3, Fin.isValue, LinearMap.toAddMonoidHom_coe, LinearMap.coe_mk, AddHom.coe_mk,
          Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Algebra.algebraMap_self, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, zero_mul]
  ζ_η x := by
    ext i
    fin_cases i
    · simp only [shift3, Fin.isValue, LinearMap.coe_mk, AddHom.coe_mk, Fin.zero_eta,
          LinearMap.toAddMonoidHom_coe, Matrix.cons_val_zero, Algebra.algebraMap_self,
          RingHom.id_apply, Pi.smul_apply, smul_eq_mul, zero_mul]
    · simp only [shift3, Fin.isValue, LinearMap.coe_mk, AddHom.coe_mk, Fin.mk_one,
          LinearMap.toAddMonoidHom_coe, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Algebra.algebraMap_self, RingHom.id_apply, Pi.smul_apply,
          smul_eq_mul, zero_mul]
  exists_iterate_mem := ⟨2, fun x ↦ ⟨0, by
    ext i
    fin_cases i
    · simp only [shift3, Fin.isValue, LinearMap.toAddMonoidHom_coe, LinearMap.coe_mk, AddHom.coe_mk,
          Fin.zero_eta, Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply,
          Matrix.cons_val_zero, Algebra.algebraMap_self, RingHom.id_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul, mul_zero]
    · simp only [shift3, Fin.isValue, LinearMap.toAddMonoidHom_coe, LinearMap.coe_mk, AddHom.coe_mk,
          Fin.mk_one, Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Algebra.algebraMap_self, RingHom.id_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
          mul_zero]⟩⟩

/-- Instance: over `𝔽_3` with `π = 0`, the shift `η = ζ` on `𝔽_3²` (`ζη = ηζ = 0`, `ζ² = 0`)
is a lifting setting. -/
theorem nonempty_liftingSetting_shift3 : Nonempty (LubinTateLiftingSetting setting3 shift3) :=
  ⟨lifting3⟩

/-- Non-instance: over `𝔽_3` with `π = 0` and `η = 0`, `ζ = id` (with `ζη = ηζ = 0 = π`) is no
lifting setting: `ζ^r M = M ⊄ πM = 0`. -/
theorem ζ_ne_id (Z : LubinTateLiftingSetting setting3 zero3) : Z.ζ ≠ AddMonoidHom.id _ := by
  intro hζ
  obtain ⟨r, hr⟩ := Z.exists_iterate_mem
  obtain ⟨z, hz⟩ := hr fun _ ↦ 1
  rw [hζ, AddMonoidHom.coe_id, Function.iterate_id, id, map_zero, zero_smul] at hz
  exact absurd (congrFun hz 0) (by decide)

/-- `N = {x | x_0 = 0} = ζM`. -/
def kerZero : Submodule (ZMod 3) (Fin 2 → ZMod 3) := LinearMap.ker (LinearMap.proj 0)

/-- Membership in `kerZero`. -/
theorem mem_kerZero (x : Fin 2 → ZMod 3) : x ∈ kerZero ↔ x 0 = 0 := LinearMap.mem_ker

/-- `N = ζM` is an additive kernel for `lifting3`. -/
def kernel3 : AdditiveKernel lifting3 where
  N := kerZero
  free := inferInstance
  free_quotient := inferInstance
  add_pi_eq_range_ζ x := by
    constructor
    · rintro ⟨n, hn, z, hx⟩
      rw [map_zero, zero_smul, add_zero] at hx
      subst hx
      refine ⟨fun _ ↦ x 1, ?_⟩
      ext i
      fin_cases i
      · exact ((mem_kerZero x).mp hn).trans rfl
      · rfl
    · rintro ⟨z, rfl⟩
      exact ⟨_, (mem_kerZero _).mpr rfl, 0, by rw [smul_zero, add_zero]⟩

/-- Instance: `N = ζM = {x_0 = 0}` is an additive kernel for the shift datum. -/
theorem nonempty_additiveKernel : Nonempty (AdditiveKernel lifting3) := ⟨kernel3⟩

/-- Non-instance: `N = M` is no additive kernel for the shift datum (`N + πM = M ≠ ζM`). -/
theorem additiveKernel_ne_top (N : AdditiveKernel lifting3) : N.N ≠ ⊤ := by
  intro hN
  obtain ⟨z, hz⟩ := (N.add_pi_eq_range_ζ ![1, 0]).mp
    ⟨_, hN ▸ Submodule.mem_top, 0, by rw [smul_zero, add_zero]⟩
  have h := congrFun hz 0
  change (1 : ZMod 3) = 0 at h
  exact absurd h (by decide)

/-- The curve `Σ_i y_i t^{3^i}` of `𝔾_a²`. -/
def kernelCurve (y : ℕ → kernel3.N) : additiveLT2.law.Curve :=
  ⟨fun j ↦ PowerSeries.mk fun n ↦
    if 3 ^ Nat.log 3 n = n then (y (Nat.log 3 n) : Fin 2 → ZMod 3) j else 0, fun j ↦ by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
      simp only [Nat.log_zero_right, pow_zero, one_ne_zero, ↓reduceIte]⟩

/-- Computation: on `G(𝔽_3², shift) = 𝔾_a²` (`π = 0`, `g = X`) with `N = {x_0 = 0}`, the image of
the q-typical curve `y` of `N⁺` is `g⁻¹(y(t)) = Σ_i y_i t^{3^i}`. -/
theorem additiveKernelCurve_eq (y : ℕ → kernel3.N) :
    additiveLT2.additiveKernelCurve kernel3 y = kernelCurve y := by
  have hP : ∀ γ : additiveLT2.law.Curve, (∀ j, (lubinTateLog (ZMod 3) (0 : ZMod 3) 3 setting3.σ
      (semilinearMatrix (Pi.basisFun (ZMod 3) (Fin 2)) shift3) j).subst
        (fun k ↦ PowerSeries.map Algebra.TensorProduct.includeLeftRingHom (γ.toFun k)) =
      PowerSeries.mk fun n ↦ if 3 ^ Nat.log 3 n = n then
        (Pi.basisFun (ZMod 3) (Fin 2)).repr (y (Nat.log 3 n)) j ⊗ₜ[ZMod 3] (1 : ZMod 3)
        else 0) ↔ γ = kernelCurve y := by
    intro γ
    simp only [lubinTateLog_zmod3, subst_X', Pi.basisFun_repr]
    constructor
    · intro h
      refine MvFormalGroup.Curve.ext (funext fun j ↦ PowerSeries.ext fun n ↦ ?_)
      apply includeLeft_injective
      have := congrArg (PowerSeries.coeff n) (h j)
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk] at this
      rw [this, kernelCurve, PowerSeries.coeff_mk]
      split_ifs
      · simp only [Algebra.TensorProduct.includeLeftRingHom_apply]
      · simp only [Algebra.TensorProduct.includeLeftRingHom_apply, zero_tmul]
    · rintro rfl j
      ext n
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, kernelCurve, PowerSeries.coeff_mk]
      split_ifs
      · simp only [Algebra.TensorProduct.includeLeftRingHom_apply]
      · simp only [Algebra.TensorProduct.includeLeftRingHom_apply, zero_tmul]
  unfold GeneralizedLubinTate.additiveKernelCurve
  exact epsilon_eq_of_iff _ hP

/-- The `0`-th coordinate of `Σ_i y_i t^{3^i}` vanishes (`y_i ∈ N`). -/
theorem kernelCurve_toFun_zero (y : ℕ → kernel3.N) : (kernelCurve y).toFun 0 = 0 := by
  ext n
  rw [kernelCurve, PowerSeries.coeff_mk, map_zero]
  split_ifs
  · exact (mem_kerZero _).mp (y _).2
  · rfl

/-- Characterisation (the map is an embedding), in the shift example: `y ↦ g⁻¹(y(t))` is
injective on q-typical curves of `N⁺`. -/
theorem additiveKernelCurve_injective :
    Function.Injective (additiveLT2.additiveKernelCurve kernel3) := by
  intro y y' h
  rw [additiveKernelCurve_eq, additiveKernelCurve_eq] at h
  funext i
  refine Subtype.ext (funext fun j ↦ ?_)
  have := congrArg (PowerSeries.coeff (3 ^ i)) (congrFun (congrArg MvFormalGroup.Curve.toFun h) j)
  rwa [kernelCurve, kernelCurve, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    Nat.log_pow (by norm_num : 1 < 3), if_pos rfl, if_pos rfl] at this

/-- In `𝒞(𝔾_a²; 𝔽_3)` curves add coordinatewise. -/
theorem curve_add_toFun
    (γ δ : additiveLT2.toMvFormalAModule.toInfiniteDimFormalAModule.Curve (ZMod 3)) :
    (γ + δ).toFun = γ.toFun + δ.toFun := by
  rw [InfiniteDimFormalAModule.Curve.add_toFun, Algebra.algebraMap_self]
  simp only [MvPowerSeries.map_id, RingHom.id_apply]
  exact subst₂_additive γ.toFun δ.toFun

/-- In `𝒞(𝔾_a²; 𝔽_3)`, `a · γ = aγ` coordinatewise. -/
theorem curve_smul_toFun (a : ZMod 3)
    (γ : additiveLT2.toMvFormalAModule.toInfiniteDimFormalAModule.Curve (ZMod 3)) :
    (a • γ).toFun = a • γ.toFun := by
  rw [InfiniteDimFormalAModule.Curve.smul_toFun]
  funext i
  change (MvPowerSeries.map _ (algebraMap (ZMod 3) (ZMod 3) a • X i)).subst γ.toFun = _
  rw [Algebra.algebraMap_self, MvPowerSeries.map_id, RingHom.id_apply, RingHom.id_apply,
    subst_smul_X]
  rfl

/-- In `𝒞(𝔾_a²; 𝔽_3)` curves subtract coordinatewise. -/
theorem curve_sub_toFun
    (γ δ : additiveLT2.toMvFormalAModule.toInfiniteDimFormalAModule.Curve (ZMod 3)) :
    (γ - δ).toFun = γ.toFun - δ.toFun := by
  rw [sub_eq_add_neg, curve_add_toFun, ← neg_one_smul (ZMod 3) δ, curve_smul_toFun, neg_one_smul,
    sub_eq_add_neg]

/-- The `t`-coefficient of the `0`-th coordinate, an `𝔽_3`-linear form on `𝒞(𝔾_a²; 𝔽_3)`. -/
def coeffOneZero :
    additiveLT2.toMvFormalAModule.toInfiniteDimFormalAModule.Curve (ZMod 3) →ₗ[ZMod 3] ZMod 3 where
  toFun γ := PowerSeries.coeff 1 (γ.toFun 0)
  map_add' γ δ := by simp only [curve_add_toFun, Pi.add_apply, map_add]
  map_smul' a γ := by
    simp only [curve_smul_toFun, Pi.smul_apply, PowerSeries.coeff_smul, smul_eq_mul,
      RingHom.id_apply]

/-- The image of `𝒞_q(N⁺; B)` spans a submodule on which `coeffOneZero` vanishes. -/
theorem span_le_ker_coeffOneZero :
    Submodule.span (ZMod 3) (Set.range fun y ↦
      additiveLT2.curveTransport (additiveLT2.additiveKernelCurve kernel3 y)) ≤
      LinearMap.ker coeffOneZero := by
  rw [Submodule.span_le]
  rintro _ ⟨y, rfl⟩
  change PowerSeries.coeff 1 ((additiveLT2.additiveKernelCurve kernel3 y).toFun 0) = 0
  rw [additiveKernelCurve_eq, kernelCurve_toFun_zero, map_zero]

/-- Non-instance (conditional: the `t`-coefficient of the `0`-th coordinate is an invariant of
`R`): in the shift example, if two q-typical curves of `G` have `0`-th coordinates with different
`t`-coefficients, then their classes in `R` differ. No such pair is exhibited here, so this alone
does not show `R ≠ 0` (that is `nontrivial_additiveKernelQuotient`, at `G(𝔽_3, 0)`). -/
theorem mk_ne_of_coeff_ne (γ δ : additiveLT2.qTypicalSubmodule (by norm_num : 2 ≤ 3))
    (hne : PowerSeries.coeff 1 (γ.1.toFun 0) ≠ PowerSeries.coeff 1 (δ.1.toFun 0)) :
    GeneralizedLubinTate.AdditiveKernelQuotient.mk additiveLT2 kernel3 (by norm_num) γ ≠
      GeneralizedLubinTate.AdditiveKernelQuotient.mk additiveLT2 kernel3 (by norm_num) δ := by
  intro h
  rw [GeneralizedLubinTate.AdditiveKernelQuotient.mk, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq', Submodule.mem_comap, neg_add_eq_sub, Submodule.subtype_apply,
    Submodule.coe_sub] at h
  have h' := LinearMap.mem_ker.mp (span_le_ker_coeffOneZero h)
  rw [map_sub, sub_eq_zero] at h'
  exact hne h'.symm

/-- Characterisation (`R` kills the whole image, V-translates included): in the shift example, two
q-typical curves of `G` with the same `0`-th coordinate whose `1`-st coordinates agree away from
the exponents `3^i` have the same class in `R`. -/
theorem mk_eq_of_sub_supported (γ δ : additiveLT2.qTypicalSubmodule (by norm_num : 2 ≤ 3))
    (h0 : γ.1.toFun 0 = δ.1.toFun 0)
    (h1 : ∀ n, 3 ^ Nat.log 3 n ≠ n →
      PowerSeries.coeff n (γ.1.toFun 1) = PowerSeries.coeff n (δ.1.toFun 1)) :
    GeneralizedLubinTate.AdditiveKernelQuotient.mk additiveLT2 kernel3 (by norm_num) γ =
      GeneralizedLubinTate.AdditiveKernelQuotient.mk additiveLT2 kernel3 (by norm_num) δ := by
  let y : ℕ → kernel3.N := fun i ↦ ⟨![0, PowerSeries.coeff (3 ^ i) (δ.1.toFun 1) -
    PowerSeries.coeff (3 ^ i) (γ.1.toFun 1)], (mem_kerZero _).mpr rfl⟩
  have hz : (δ.1 - γ.1).toFun 0 = (kernelCurve y).toFun 0 := by
    rw [curve_sub_toFun, Pi.sub_apply, kernelCurve_toFun_zero, h0, sub_self]
  have ho : (δ.1 - γ.1).toFun 1 = (kernelCurve y).toFun 1 := by
    rw [curve_sub_toFun, Pi.sub_apply]
    ext n
    rw [map_sub, kernelCurve, PowerSeries.coeff_mk]
    split_ifs with hn
    · simp only [y, hn, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · rw [h1 n hn, sub_self]
  have hd : δ.1 - γ.1 = additiveLT2.curveTransport (kernelCurve y) := by
    refine InfiniteDimFormalAModule.Curve.ext (funext fun j ↦ ?_)
    fin_cases j
    exacts [hz, ho]
  rw [GeneralizedLubinTate.AdditiveKernelQuotient.mk, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq', Submodule.mem_comap, neg_add_eq_sub, Submodule.subtype_apply,
    Submodule.coe_sub, hd]
  exact Submodule.subset_span ⟨y, congrArg additiveLT2.curveTransport (additiveKernelCurve_eq y)⟩

/-- `b^3 ≡ b mod 3ℤ_3` (the kernel of `ℤ_3 → 𝔽_3` is `3ℤ_3`; Fermat in `𝔽_3`). -/
theorem padicInt_sub_pow_mem (b : ℤ_[3]) : b - b ^ 3 ∈ Ideal.span {((3 : ℕ) : ℤ_[3])} := by
  rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub,
    map_pow, ZMod.pow_card, sub_self]

/-- The Lubin–Tate setting `(A, π, q, B, σ) = (ℤ_3, 3, 3, ℤ_3, id)` (30.1.7). -/
def settingZ3 : LubinTateSetting ℤ_[3] ((3 : ℕ) : ℤ_[3]) 3 ℤ_[3] where
  σ := AlgHom.id _ _
  maximalIdeal_eq := by rw [PadicInt.maximalIdeal_eq_span_p, Algebra.algebraMap_self_apply]
  sub_pow_mem b := by
    rw [Algebra.algebraMap_self_apply, AlgHom.id_apply]
    exact padicInt_sub_pow_mem b

/-- `σ = id` in `settingZ3`. -/
theorem settingZ3_σ (c : ℤ_[3]) : (settingZ3.σ : ℤ_[3] →+* ℤ_[3]) c = c := rfl

/-- The height-two map `η(x_0, x_1) = (3 x_1, x_0)` on `ℤ_3²` (`η e_0 = e_1`,
`η e_1 = 3 e_0`), semilinear for `σ = id`. -/
def etaZ3 : (Fin 2 → ℤ_[3]) →ₛₗ[(settingZ3.σ : ℤ_[3] →+* ℤ_[3])] (Fin 2 → ℤ_[3]) where
  toFun x := ![((3 : ℕ) : ℤ_[3]) * x 1, x 0]
  map_add' x y := by
    ext i
    fin_cases i
    · simp only [Nat.cast_ofNat, Fin.isValue, Pi.add_apply, mul_add, Nat.succ_eq_add_one,
          Nat.reduceAdd, Fin.zero_eta, Matrix.cons_val_zero]
    · simp only [Nat.cast_ofNat, Fin.isValue, Pi.add_apply, mul_add, Nat.succ_eq_add_one,
          Nat.reduceAdd, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  map_smul' c x := by
    ext i
    fin_cases i
    · simp only [Nat.cast_ofNat, Fin.isValue, Pi.smul_apply, smul_eq_mul, mul_left_comm,
          Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Matrix.cons_val_zero, settingZ3_σ]
    · simp only [Nat.cast_ofNat, Fin.isValue, Pi.smul_apply, smul_eq_mul, mul_left_comm,
          Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, settingZ3_σ]

/-- `η(x) = (3 x_1, x_0)`. -/
theorem etaZ3_apply (x : Fin 2 → ℤ_[3]) : etaZ3 x = ![((3 : ℕ) : ℤ_[3]) * x 1, x 0] := rfl

/-- `η² = 3`. -/
theorem etaZ3_etaZ3 (x : Fin 2 → ℤ_[3]) :
    etaZ3 (etaZ3 x) = algebraMap ℤ_[3] ℤ_[3] ((3 : ℕ) : ℤ_[3]) • x := by
  ext i
  fin_cases i
  · simp only [Nat.cast_ofNat, etaZ3_apply, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
        Fin.zero_eta, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        Algebra.algebraMap_self, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
  · simp only [Nat.cast_ofNat, etaZ3_apply, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
        Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        Algebra.algebraMap_self, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]

/-- Instance: the lifting setting (30.2.19) over `ℤ_3` with `π = q = 3`, `σ = id`, `M = ℤ_3²`
and `η = ζ = (x_0, x_1) ↦ (3 x_1, x_0)`: `ℤ_3` is `3`-adically complete, `ηζ = ζη = 3`, and
`ζ² M = 3M`. -/
def liftZ3 : LubinTateLiftingSetting settingZ3 etaZ3 where
  bijective_σ := Function.bijective_id
  isAdicComplete := by
    rw [Algebra.algebraMap_self_apply, ← PadicInt.maximalIdeal_eq_span_p]
    infer_instance
  ζ := etaZ3.toAddMonoidHom
  map_σ_smul b x := etaZ3.map_smulₛₗ b x
  η_ζ x := etaZ3_etaZ3 x
  ζ_η x := etaZ3_etaZ3 x
  exists_iterate_mem := ⟨2, fun x ↦ ⟨x, etaZ3_etaZ3 x⟩⟩

/-- `N = {x | x_0 = 0} = ℤ_3 e_1`. -/
def kerZeroZ3 : Submodule ℤ_[3] (Fin 2 → ℤ_[3]) := LinearMap.ker (LinearMap.proj 0)

/-- Membership in `kerZeroZ3`. -/
theorem mem_kerZeroZ3 (x : Fin 2 → ℤ_[3]) : x ∈ kerZeroZ3 ↔ x 0 = 0 := LinearMap.mem_ker

/-- `x ↦ x_0` is onto `ℤ_3`. -/
theorem proj_zero_surjective_Z3 :
    Function.Surjective (LinearMap.proj 0 : (Fin 2 → ℤ_[3]) →ₗ[ℤ_[3]] ℤ_[3]) :=
  fun b ↦ ⟨fun _ ↦ b, rfl⟩

/-- Instance: the additive kernel (30.3.1) `N = ℤ_3 e_1 = {x | x_0 = 0}` of `liftZ3`: `N` and
`M/N ≅ ℤ_3` are free, and `N + 3M = {x | x_0 ∈ 3ℤ_3} = ζM`. -/
def kernelZ3 : AdditiveKernel liftZ3 where
  N := kerZeroZ3
  free := .of_basis (Submodule.basisOfPid (Pi.basisFun ℤ_[3] (Fin 2)) kerZeroZ3).2
  free_quotient := .of_equiv (LinearMap.quotKerEquivOfSurjective _ proj_zero_surjective_Z3).symm
  add_pi_eq_range_ζ x := by
    simp only [Algebra.algebraMap_self_apply]
    constructor
    · rintro ⟨n, hn, z, rfl⟩
      refine ⟨![n 1 + ((3 : ℕ) : ℤ_[3]) * z 1, z 0], ?_⟩
      have h0 := (mem_kerZeroZ3 n).mp hn
      ext i
      fin_cases i
      · simp only [Nat.cast_ofNat, Fin.zero_eta, Fin.isValue, Pi.add_apply, h0, Pi.smul_apply,
            smul_eq_mul, zero_add, liftZ3, LinearMap.toAddMonoidHom_coe, etaZ3_apply,
            Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Matrix.cons_val_zero]
      · simp only [Nat.cast_ofNat, Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, liftZ3, LinearMap.toAddMonoidHom_coe, etaZ3_apply, Nat.succ_eq_add_one,
            Nat.reduceAdd, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero]
    · rintro ⟨z, rfl⟩
      refine ⟨![0, z 0], (mem_kerZeroZ3 _).mpr rfl, ![z 1, 0], ?_⟩
      ext i
      fin_cases i
      · simp only [Nat.cast_ofNat, liftZ3, Fin.zero_eta, Fin.isValue, LinearMap.toAddMonoidHom_coe,
            etaZ3_apply, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero, Matrix.smul_cons,
            smul_eq_mul, mul_zero, Matrix.smul_empty, Pi.add_apply, zero_add]
      · simp only [Nat.cast_ofNat, liftZ3, Fin.mk_one, Fin.isValue, LinearMap.toAddMonoidHom_coe,
            etaZ3_apply, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, Matrix.smul_cons, smul_eq_mul, mul_zero, Matrix.smul_empty,
            Pi.add_apply, add_zero]

section General

variable {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M] [Module B M]
  {π : A} {q : ℕ} [IsLocalRing B] [Module.IsTorsionFree A B]
  {S : LubinTateSetting A π q B} {η : M →ₛₗ[(S.σ : B →+* B)] M}
  {K : Type*} [Field K] [Algebra A K] [IsDomain A] [IsFractionRing A K] {h : ℕ}
  {e : Module.Basis (Fin h) B M} {Z : LubinTateLiftingSetting S η}

omit [IsLocalRing B] in
/-- `b ↦ b ⊗ 1`, `B → B ⊗_A K`, is injective (`B` is `A`-torsion free). -/
theorem includeLeftRingHom_injective :
    Function.Injective (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] K) := by
  have hinj : Function.Injective (TensorProduct.mk A K B 1) := by
    rw [IsLocalizedModule.injective_iff_isRegular (nonZeroDivisors A)]
    intro c
    exact Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero (nonZeroDivisors.ne_zero c.2))
  intro a b hab
  apply hinj
  have := congrArg (TensorProduct.comm A B K) hab
  simpa only [TensorProduct.mk_apply, Algebra.TensorProduct.includeLeftRingHom_apply, comm_tmul]
    using this

/-- For `Γ, Δ` without constant term agreeing below degree `n`, `Γ^m` and `Δ^m` have the
same `t^n`-coefficient when `2 ≤ m`. -/
theorem coeff_pow_eq_of_lt {R : Type*} [CommRing R] {Γ Δ : PowerSeries R} {n m : ℕ}
    (hΓ : Γ.constantCoeff = 0) (hΔ : Δ.constantCoeff = 0)
    (hlt : ∀ i < n, PowerSeries.coeff i Γ = PowerSeries.coeff i Δ) (hm : 2 ≤ m) :
    PowerSeries.coeff n (Γ ^ m) = PowerSeries.coeff n (Δ ^ m) := by
  have hsub : PowerSeries.X ^ n ∣ Γ - Δ := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro i hi
    rw [map_sub, hlt i hi, sub_self]
  have hX : ∀ i j : ℕ, PowerSeries.X ^ (i + j) ∣ Γ ^ i * Δ ^ j := fun i j ↦ by
    rw [pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hΓ) i)
      (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hΔ) j)
  have hsum : PowerSeries.X ∣ ∑ i ∈ Finset.range m, Γ ^ i * Δ ^ (m - 1 - i) := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    refine dvd_trans (dvd_pow_self _ (by omega : m - 1 ≠ 0)) ?_
    have := hX i (m - 1 - i)
    rwa [show i + (m - 1 - i) = m - 1 by omega] at this
  have hdvd : PowerSeries.X ^ (n + 1) ∣ Γ ^ m - Δ ^ m := by
    rw [← geom_sum₂_mul, pow_succ, mul_comm (PowerSeries.X ^ n)]
    exact mul_dvd_mul hsum hsub
  have := PowerSeries.X_pow_dvd_iff.mp hdvd n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at this

/-- A power series `f` in `X_1, …, X_h` with only monomials `X_l^m`, `m ≥ 2`, has
`f(Γ)` and `f(Δ)` with the same `t^n`-coefficient when `Γ, Δ` agree below degree `n`. -/
theorem coeff_subst_eq_of_lt {R : Type*} [CommRing R] (f : MvPowerSeries (Fin h) R)
    (hf : ∀ d, coeff d f ≠ 0 → ∃ l m, 2 ≤ m ∧ d = Finsupp.single l m)
    {Γ Δ : Fin h → PowerSeries R} (hΓ : ∀ l, (Γ l).constantCoeff = 0)
    (hΔ : ∀ l, (Δ l).constantCoeff = 0) {n : ℕ}
    (hlt : ∀ i < n, ∀ l, PowerSeries.coeff i (Γ l) = PowerSeries.coeff i (Δ l)) :
    PowerSeries.coeff n (f.subst Γ) = PowerSeries.coeff n (f.subst Δ) := by
  show coeff (Finsupp.single () n) _ = coeff (Finsupp.single () n) _
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hΓ),
    coeff_subst (hasSubst_of_constantCoeff_zero hΔ)]
  refine finsum_congr fun d ↦ ?_
  by_cases hd : coeff d f = 0
  · rw [hd, zero_smul, zero_smul]
  obtain ⟨l, m, hm, rfl⟩ := hf d hd
  rw [Finsupp.prod_single_index (h := fun s e ↦ Γ s ^ e) (pow_zero (Γ l)),
    Finsupp.prod_single_index (h := fun s e ↦ Δ s ^ e) (pow_zero (Δ l))]
  exact congrArg _ (coeff_pow_eq_of_lt (hΓ l) (hΔ l) (fun i hi ↦ hlt i hi l) hm)

omit [IsLocalRing B] [Module.IsTorsionFree A B] [IsDomain A] [IsFractionRing A K] in
/-- `g(X) - X` has only monomials `X_l^m` with `m ≥ 2` (`g(X) = Σ_k a_k X^{q^k}`,
`a_0 = 1`). -/
theorem coeff_lubinTateLog_sub_X (σ : B →ₐ[A] B) (D : Matrix (Fin h) (Fin h) B) (j : Fin h)
    (d : Fin h →₀ ℕ) (hd : coeff d (lubinTateLog K π q σ D j - X j) ≠ 0) :
    ∃ l m, 2 ≤ m ∧ d = Finsupp.single l m := by
  by_contra hne
  apply hd
  have key : ∀ l, (if d = Finsupp.single l (q ^ Nat.log q (d l)) then
      lubinTateLogCoeff K π σ D (Nat.log q (d l)) j l else 0) =
      if d = Finsupp.single l 1 then (1 : Matrix (Fin h) (Fin h) (B ⊗[A] K)) j l else 0 := by
    intro l
    by_cases hs : d = Finsupp.single l (q ^ Nat.log q (d l))
    · have hpos : 1 ≤ q ^ Nat.log q (d l) := by
        rcases Nat.lt_or_ge q 2 with hq | hq
        · rw [Nat.log_of_left_le_one (by omega), pow_zero]
        · exact Nat.one_le_pow _ _ (by omega)
      have h1 : q ^ Nat.log q (d l) = 1 := by
        by_contra h1
        exact hne ⟨l, _, by omega, hs⟩
      have hl : Nat.log q (d l) = 0 := by
        rw [hs, Finsupp.single_eq_same, h1, Nat.log_one_right]
      rw [if_pos hs, if_pos (hs.trans (by rw [h1])), hl]
      rfl
    · rw [if_neg hs, if_neg]
      rintro rfl
      refine hs ?_
      rw [Finsupp.single_eq_same, Nat.log_one_right, pow_zero]
  rw [map_sub, sub_eq_zero]
  change (∑ l : Fin h, _) = _
  simp only [key]
  rw [coeff_X, Finset.sum_eq_single j]
  · rw [Matrix.one_apply_eq]
  · intro l _ hl
    rw [Matrix.one_apply_ne (Ne.symm hl), ite_self]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- The logarithm determines the curve: `γ ↦ g(γ(t))` is injective on curves of
`G(M, η)` (`g ≡ X` modulo degree `2`, and `B → B ⊗_A K` is injective). -/
theorem log_injective (G : GeneralizedLubinTate K S e η) {γ δ : G.law.Curve}
    (hlog : ∀ j, (lubinTateLog K π q S.σ (semilinearMatrix e η) j).subst
        (fun k ↦ PowerSeries.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] K)
          (γ.toFun k)) =
      (lubinTateLog K π q S.σ (semilinearMatrix e η) j).subst
        (fun k ↦ PowerSeries.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] K)
          (δ.toFun k))) :
    γ = δ := by
  set Γ : Fin h → PowerSeries (B ⊗[A] K) :=
    fun k ↦ PowerSeries.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] K) (γ.toFun k)
  set Δ : Fin h → PowerSeries (B ⊗[A] K) :=
    fun k ↦ PowerSeries.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] K) (δ.toFun k)
  have hΓ : ∀ l, (Γ l).constantCoeff = 0 := fun l ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, γ.constantCoeff_eq_zero l, map_zero]
  have hΔ : ∀ l, (Δ l).constantCoeff = 0 := fun l ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, δ.constantCoeff_eq_zero l, map_zero]
  have hsplit : ∀ (a : Fin h → PowerSeries (B ⊗[A] K)), (∀ l, (a l).constantCoeff = 0) →
      ∀ j, (lubinTateLog K π q S.σ (semilinearMatrix e η) j).subst a =
        a j + (lubinTateLog K π q S.σ (semilinearMatrix e η) j - X j).subst a := fun a ha j ↦ by
    rw [subst_sub (hasSubst_of_constantCoeff_zero ha),
      subst_X (hasSubst_of_constantCoeff_zero ha), add_sub_cancel]
  have hcoeff : ∀ n l, PowerSeries.coeff n (Γ l) = PowerSeries.coeff n (Δ l) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro l
      have hl := congrArg (PowerSeries.coeff n) (hlog l)
      rw [hsplit Γ hΓ, hsplit Δ hΔ, map_add, map_add,
        coeff_subst_eq_of_lt _ (coeff_lubinTateLog_sub_X S.σ _ l) hΓ hΔ ih] at hl
      exact add_right_cancel hl
  refine MvFormalGroup.Curve.ext (funext fun k ↦ PowerSeries.ext fun n ↦ ?_)
  apply includeLeftRingHom_injective (A := A) (K := K)
  have := hcoeff n k
  rwa [PowerSeries.coeff_map, PowerSeries.coeff_map] at this

/-- The logarithm turns `+_G` into `+`: `g(γ +_G δ) = g(γ) + g(δ)` (from
`g(G(X, Y)) = g(X) + g(Y)`). -/
theorem log_add (G : GeneralizedLubinTate K S e η) (γ δ : G.law.Curve) (j : Fin h) :
    (lubinTateLog K π q S.σ (semilinearMatrix e η) j).subst
        (fun k ↦ PowerSeries.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] K)
          ((γ + δ).toFun k)) =
      (lubinTateLog K π q S.σ (semilinearMatrix e η) j).subst
          (fun k ↦ PowerSeries.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] K)
            (γ.toFun k)) +
        (lubinTateLog K π q S.σ (semilinearMatrix e η) j).subst
          (fun k ↦ PowerSeries.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] K)
            (δ.toFun k)) := by
  set c : Fin 2 × Fin h → PowerSeries B := fun p ↦ ![γ.toFun, δ.toFun] p.1 p.2
  have hc : ∀ p, (c p).constantCoeff = 0 := by
    rintro ⟨k, l⟩
    fin_cases k
    exacts [γ.constantCoeff_eq_zero l, δ.constantCoeff_eq_zero l]
  set c' : Fin 2 × Fin h → PowerSeries (B ⊗[A] K) :=
    fun p ↦ PowerSeries.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] K) (c p)
  have hc' : HasSubst c' := hasSubst_of_constantCoeff_zero fun p ↦ by
    change MvPowerSeries.constantCoeff (MvPowerSeries.map _ (c p)) = 0
    rw [MvPowerSeries.constantCoeff_map]
    exact (congrArg _ (hc p)).trans (map_zero _)
  have hF : ∀ k, (G.law.toFun k).constantCoeff = 0 := fun i ↦ by
    have hF := congrArg MvPolynomial.constantCoeff (G.law.truncTotal_two i)
    simp only [constantCoeff_truncTotal_eq_ite, Order.lt_two_iff, zero_le, ↓reduceIte,
      Fin.isValue, map_add, constantCoeff_X, add_zero] at hF
    exact hF
  have hFm : HasSubst fun k ↦
      MvPowerSeries.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] K)
        (G.law.toFun k) :=
    hasSubst_of_constantCoeff_zero fun k ↦ by
      rw [MvPowerSeries.constantCoeff_map, hF k, map_zero]
  have hX : ∀ i : Fin 2, HasSubst fun k ↦ (X (i, k) : MvPowerSeries (Fin 2 × Fin h) (B ⊗[A] K)) :=
    fun i ↦ hasSubst_of_constantCoeff_zero fun k ↦ constantCoeff_X _
  have hsum : ∀ k,
      PowerSeries.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] K)
        ((γ + δ).toFun k) =
      (MvPowerSeries.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] K)
        (G.law.toFun k)).subst c' :=
    fun k ↦ map_subst (hasSubst_of_constantCoeff_zero hc) _
  simp only [hsum]
  rw [← subst_comp_subst_apply hFm hc', G.log_law j, subst_add hc',
    subst_comp_subst_apply (hX 0) hc', subst_comp_subst_apply (hX 1) hc']
  simp only [subst_X hc']
  rfl

/-- Characterisation (uniqueness of `g⁻¹(y(t))`), for every `G = G(M, η)` and additive kernel
`N`: a curve `γ` of `G` with `g(γ(t)) = Σ_i y_i t^{q^i}` over `B ⊗_A K` in the coordinates of
`e` is the image of `y` under `𝒞_q(N⁺; B) → 𝒞_q(G; B)`. -/
theorem additiveKernelCurve_eq_of_log (G : GeneralizedLubinTate K S e η) (N : AdditiveKernel Z)
    (y : ℕ → N.N) (γ : G.law.Curve)
    (hγ : ∀ j, (lubinTateLog K π q S.σ (semilinearMatrix e η) j).subst
        (fun k ↦ PowerSeries.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] K)
          (γ.toFun k)) =
      PowerSeries.mk fun n ↦
        if q ^ Nat.log q n = n then e.repr (y (Nat.log q n)) j ⊗ₜ[A] (1 : K) else 0) :
    G.additiveKernelCurve N y = γ := by
  have hspec := Classical.epsilon_spec (p := fun γ : G.law.Curve ↦ ∀ j,
    (lubinTateLog K π q S.σ (semilinearMatrix e η) j).subst
      (fun k ↦ PowerSeries.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] K)
        (γ.toFun k)) =
      PowerSeries.mk fun n ↦
        if q ^ Nat.log q n = n then e.repr (y (Nat.log q n)) j ⊗ₜ[A] (1 : K) else 0) ⟨γ, hγ⟩
  exact log_injective G fun j ↦ (hspec j).trans (hγ j).symm

/-- The transport of curves turns `+_G` on `MvFormalGroup.Curve` into the group law
of `𝒞(G; B)`. -/
theorem curveTransport_add (G : GeneralizedLubinTate K S e η) (γ δ : G.law.Curve) :
    G.curveTransport (γ + δ) = G.curveTransport γ + G.curveTransport δ := by
  refine InfiniteDimFormalAModule.Curve.ext ?_
  rw [InfiniteDimFormalAModule.Curve.add_toFun, Algebra.algebraMap_self]
  simp only [MvPowerSeries.map_id, RingHom.id_apply]
  rfl

/-- Characterisation (`R` is an `A`-module quotient), for every `G = G(M, η)` and additive kernel
`N`: `AdditiveKernelQuotient.mk` is `A`-linear, `[aγ + δ] = a[γ] + [δ]`, and onto. -/
theorem mk_map_smul_add_surjective (G : GeneralizedLubinTate K S e η) (N : AdditiveKernel Z)
    (hq : 2 ≤ q) :
    (∀ (a : A) (γ δ : G.qTypicalSubmodule hq),
      GeneralizedLubinTate.AdditiveKernelQuotient.mk G N hq (a • γ + δ) =
        a • GeneralizedLubinTate.AdditiveKernelQuotient.mk G N hq γ +
          GeneralizedLubinTate.AdditiveKernelQuotient.mk G N hq δ) ∧
      Function.Surjective (GeneralizedLubinTate.AdditiveKernelQuotient.mk G N hq) :=
  ⟨fun a γ δ ↦ by rw [map_add, map_smul], Submodule.mkQ_surjective _⟩

/-- Characterisation (the kernel of `𝒞_q(G; B) → R`), for every `G = G(M, η)` and additive kernel
`N`: `[γ] = [δ]` iff `δ - γ` lies in the `A`-span of the curves `g⁻¹(y(t))`, `y(t)` a q-typical
curve of `N⁺`. -/
theorem mk_eq_iff (G : GeneralizedLubinTate K S e η) (N : AdditiveKernel Z) (hq : 2 ≤ q)
    (γ δ : G.qTypicalSubmodule hq) :
    GeneralizedLubinTate.AdditiveKernelQuotient.mk G N hq γ =
        GeneralizedLubinTate.AdditiveKernelQuotient.mk G N hq δ ↔
      δ.1 - γ.1 ∈
        Submodule.span A (Set.range fun y ↦ G.curveTransport (G.additiveKernelCurve N y)) := by
  rw [GeneralizedLubinTate.AdditiveKernelQuotient.mk, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq', Submodule.mem_comap, neg_add_eq_sub, Submodule.subtype_apply,
    Submodule.coe_sub]

/-- Characterisation (the ghost criterion for `R`), for every `G = G(M, η)` and additive kernel
`N`: if `g(δ(t)) = g(γ(t)) + Σ_i y_i t^{q^i}` with `y_i ∈ N`, then `γ` and `δ` have the same
class in `R`. The curve `g⁻¹(Σ_i y_i t^{q^i})` over `B` is assumed to exist (`hy`): that is
(30.2.23) in the source's setting, not yet proved in the library. -/
theorem mk_eq_of_log (G : GeneralizedLubinTate K S e η) (N : AdditiveKernel Z) (hq : 2 ≤ q)
    (γ δ : G.qTypicalSubmodule hq) (y : ℕ → N.N)
    (hy : ∃ c : G.law.Curve, ∀ j, (lubinTateLog K π q S.σ (semilinearMatrix e η) j).subst
        (fun k ↦ PowerSeries.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] K)
          (c.toFun k)) =
      PowerSeries.mk fun n ↦
        if q ^ Nat.log q n = n then e.repr (y (Nat.log q n)) j ⊗ₜ[A] (1 : K) else 0)
    (hδ : ∀ j, (lubinTateLog K π q S.σ (semilinearMatrix e η) j).subst
        (fun k ↦ PowerSeries.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] K)
          (δ.1.toFun k)) =
      (lubinTateLog K π q S.σ (semilinearMatrix e η) j).subst
          (fun k ↦ PowerSeries.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] K)
            (γ.1.toFun k)) +
        PowerSeries.mk fun n ↦
          if q ^ Nat.log q n = n then e.repr (y (Nat.log q n)) j ⊗ₜ[A] (1 : K) else 0) :
    GeneralizedLubinTate.AdditiveKernelQuotient.mk G N hq γ =
      GeneralizedLubinTate.AdditiveKernelQuotient.mk G N hq δ := by
  obtain ⟨c, hc⟩ := hy
  let γ' : G.law.Curve := ⟨γ.1.toFun, γ.1.constantCoeff_toFun⟩
  let δ' : G.law.Curve := ⟨δ.1.toFun, δ.1.constantCoeff_toFun⟩
  have hδ' : δ' = γ' + c := log_injective G fun j ↦ by
    rw [log_add, hc j]
    exact hδ j
  have hd : δ.1 - γ.1 = G.curveTransport c := by
    change G.curveTransport δ' - G.curveTransport γ' = _
    rw [hδ', curveTransport_add, add_sub_cancel_left]
  rw [mk_eq_iff, hd]
  exact Submodule.subset_span
    ⟨y, congrArg G.curveTransport (additiveKernelCurve_eq_of_log G N y c hc)⟩

end General

section QTypical

open MvFormalAModule

/-- `C(3^v m, 3^v) ≡ m mod 3` (Lucas). -/
theorem choose_three_pow_mul_modEq (m : ℕ) : ∀ v : ℕ, (3 ^ v * m).choose (3 ^ v) ≡ m [MOD 3]
  | 0 => by simp [Nat.ModEq]
  | v + 1 => by
    rw [show 3 ^ (v + 1) * m = 3 * (3 ^ v * m) by ring, show 3 ^ (v + 1) = 3 * 3 ^ v by ring]
    refine (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3)).trans ?_
    rw [Nat.mul_mod_right, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by norm_num),
      Nat.mul_div_cancel_left _ (by norm_num), Nat.choose_self, one_mul]
    exact choose_three_pow_mul_modEq m v

/-- For `n ≥ 1` not a power of `3`, some `C(n, k)`, `0 < k < n`, is prime to `3`. -/
theorem exists_not_dvd_choose {n : ℕ} (h0 : n ≠ 0) (hn : 3 ^ Nat.log 3 n ≠ n) :
    ∃ k, 0 < k ∧ k < n ∧ ¬ 3 ∣ n.choose k := by
  obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 3 (by norm_num)
  have hm1 : m ≠ 1 := by
    rintro rfl
    rw [mul_one, Nat.log_pow (by norm_num)] at hn
    exact hn rfl
  have hm0 : m ≠ 0 := by rintro rfl; simp at h0
  refine ⟨3 ^ v, by positivity, lt_mul_of_one_lt_right (by positivity) (by omega), fun hd ↦ hm ?_⟩
  exact Nat.modEq_zero_iff_dvd.mp
    ((choose_three_pow_mul_modEq m v).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))

/-- `[tⁿ] g(r t) = rⁿ [Xⁿ] g` for `g` in one variable. -/
theorem coeff_subst_C_mul_X {R : Type*} [CommRing R] (g : MvPowerSeries (Fin 1) R) (r : R)
    (n : ℕ) :
    PowerSeries.coeff n (g.subst fun _ ↦ (PowerSeries.C r * PowerSeries.X : PowerSeries R)) =
      r ^ n * coeff (Finsupp.single 0 n) g := by
  have ha : HasSubst (fun _ : Fin 1 ↦ (PowerSeries.C r * PowerSeries.X : PowerSeries R)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ by
      change PowerSeries.constantCoeff _ = 0
      simp
  have hp : ∀ d : Fin 1 →₀ ℕ,
      (d.prod fun _ e ↦ (PowerSeries.C r * PowerSeries.X : PowerSeries R) ^ e) =
        PowerSeries.C (r ^ d 0) * PowerSeries.X ^ d 0 := fun d ↦ by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_one, mul_pow, map_pow]
  change coeff (Finsupp.single () n) _ = _
  rw [coeff_subst ha]
  simp_rw [hp]
  rw [finsum_eq_single _ (Finsupp.single 0 n)]
  · change _ • PowerSeries.coeff n _ = _
    rw [PowerSeries.coeff_C_mul_X_pow, Finsupp.single_eq_same, if_pos rfl, smul_eq_mul, mul_comm]
  · intro d hd
    change _ • PowerSeries.coeff n _ = 0
    rw [PowerSeries.coeff_C_mul_X_pow, if_neg, smul_zero]
    intro h
    apply hd
    refine Finsupp.ext fun i ↦ ?_
    fin_cases i
    simp [h]

/-- For `f` in one variable with `f ≡ X` modulo degree `2`, `Γ ↦ f(Γ)` is injective on
curves. -/
theorem subst_injective_of_truncTotal {R : Type*} [CommRing R] {f : MvPowerSeries (Fin 1) R}
    (hf : truncTotal 2 f = truncTotal 2 (X 0)) {Γ Δ : Fin 1 → PowerSeries R}
    (hΓ : ∀ l, (Γ l).constantCoeff = 0) (hΔ : ∀ l, (Δ l).constantCoeff = 0)
    (h : f.subst Γ = f.subst Δ) : Γ = Δ := by
  have hsplit : ∀ a : Fin 1 → PowerSeries R, (∀ l, (a l).constantCoeff = 0) →
      f.subst a = a 0 + (f - X 0).subst a := fun a ha ↦ by
    rw [subst_sub (hasSubst_of_constantCoeff_zero ha), subst_X (hasSubst_of_constantCoeff_zero ha),
      add_sub_cancel]
  have hmono : ∀ d, coeff d (f - X 0) ≠ 0 → ∃ l m, 2 ≤ m ∧ d = Finsupp.single l m := by
    intro d hd
    have hd1 : d = Finsupp.single 0 (d 0) := Finsupp.ext fun i ↦ by fin_cases i; simp
    refine ⟨0, d 0, ?_, hd1⟩
    by_contra hlt
    apply hd
    have hdeg : d.degree < 2 := by
      rw [hd1, Finsupp.degree_single]; omega
    rw [map_sub, FrobeniusSanity.truncTotal_eq_iff.mp hf d hdeg, sub_self]
  have hcoeff : ∀ n l, PowerSeries.coeff n (Γ l) = PowerSeries.coeff n (Δ l) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro l
      fin_cases l
      have hl := congrArg (PowerSeries.coeff n) h
      rw [hsplit Γ hΓ, hsplit Δ hΔ, map_add, map_add,
        coeff_subst_eq_of_lt _ hmono hΓ hΔ ih] at hl
      exact add_right_cancel hl
  funext l
  ext n
  exact hcoeff n l

/-- Coefficientwise maps commute with `lawOfLog`. -/
theorem map_lawOfLog {R S : Type*} [CommRing R] [CommRing S] {m : ℕ} (ψ : R →+* S)
    {f : Fin m → MvPowerSeries (Fin m) R} (hf0 : ∀ j, constantCoeff (f j) = 0) (i : Fin m) :
    map ψ (lawOfLog f i) = lawOfLog (fun j ↦ map ψ (f j)) i := by
  have hs : ∀ l : Fin 2, HasSubst (fun k ↦ (X (l, k) : MvPowerSeries (Fin 2 × Fin m) R)) :=
    fun l ↦ hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
  rw [lawOfLog, lawOfLog,
    map_subst (hasSubst_of_constantCoeff_zero (FrobeniusSanity.constantCoeff_lawInput hf0)),
    FrobeniusSanity.map_compInv ψ hf0]
  simp only [map_add, map_subst (hs 0), map_subst (hs 1), map_X]

/-- The law `f⁻¹(f(X) + f(Y))` of a one-dimensional `f` at `X = Γ`, `Y = Δ` is
`f⁻¹(f(Γ) + f(Δ))`. -/
theorem lawOfLog_subst {R : Type*} [CommRing R] {f : Fin 1 → MvPowerSeries (Fin 1) R}
    (hf0 : ∀ j, constantCoeff (f j) = 0) (Γ Δ : PowerSeries R) (hΓ : Γ.constantCoeff = 0)
    (hΔ : Δ.constantCoeff = 0) :
    (lawOfLog f 0).subst (fun p : Fin 2 × Fin 1 ↦ ![Γ, Δ] p.1) =
      (compInv f 0).subst fun j ↦ (f j).subst (fun _ ↦ Γ) + (f j).subst (fun _ ↦ Δ) := by
  have hρ : HasSubst (fun p : Fin 2 × Fin 1 ↦ ![Γ, Δ] p.1) :=
    hasSubst_of_constantCoeff_zero fun p ↦ by
      rcases p with ⟨k, j⟩
      fin_cases k
      exacts [hΓ, hΔ]
  have hs : ∀ l : Fin 2, HasSubst (fun k ↦ (X (l, k) : MvPowerSeries (Fin 2 × Fin 1) R)) :=
    fun l ↦ hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
  rw [lawOfLog, subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero (FrobeniusSanity.constantCoeff_lawInput hf0)) hρ]
  congr 1
  funext j
  rw [subst_add hρ, subst_comp_subst_apply (hs 0) hρ, subst_comp_subst_apply (hs 1) hρ]
  simp only [subst_X hρ]
  rfl

/-- A one-dimensional `f ≡ X` whose law is `X + Y` has `f⁻¹(f(u)) = u`. -/
theorem compInv_subst_of_lawOfLog {R : Type*} [CommRing R] {f : Fin 1 → MvPowerSeries (Fin 1) R}
    (hf0 : ∀ j, constantCoeff (f j) = 0) (hlaw : lawOfLog f 0 = X (0, 0) + X (1, 0))
    (u : PowerSeries R) (hu : u.constantCoeff = 0) :
    (compInv f 0).subst (fun j ↦ (f j).subst (fun _ ↦ u)) = u := by
  have h := lawOfLog_subst hf0 u 0 hu (map_zero _)
  have hρ : HasSubst (fun p : Fin 2 × Fin 1 ↦ ![u, 0] p.1) :=
    hasSubst_of_constantCoeff_zero fun p ↦ by
      rcases p with ⟨k, j⟩
      fin_cases k
      exacts [hu, map_zero _]
  have hz : ∀ j, (f j).subst (fun _ : Fin 1 ↦ (0 : PowerSeries R)) = 0 := fun j ↦ by
    rw [show (fun _ : Fin 1 ↦ (0 : PowerSeries R)) = 0 from rfl,
      subst_zero_of_constantCoeff_zero (hf0 j)]
  simp only [hz, add_zero] at h
  rw [← h, hlaw, subst_add hρ, subst_X hρ, subst_X hρ]
  simp

/-- A one-dimensional `f ≡ X` whose law is `X + Y` is additive on curves. -/
theorem subst_add_of_lawOfLog {R : Type*} [CommRing R] {f : Fin 1 → MvPowerSeries (Fin 1) R}
    (hf : ∀ j, truncTotal 2 (f j) = truncTotal 2 (X j))
    (hlaw : lawOfLog f 0 = X (0, 0) + X (1, 0)) (Γ Δ : PowerSeries R)
    (hΓ : Γ.constantCoeff = 0) (hΔ : Δ.constantCoeff = 0) :
    (f 0).subst (fun _ ↦ Γ) + (f 0).subst (fun _ ↦ Δ) = (f 0).subst (fun _ ↦ Γ + Δ) := by
  have hf0 : ∀ j, constantCoeff (f j) = 0 := fun j ↦
    FrobeniusSanity.constantCoeff_of_truncTotal (by norm_num) (hf j)
  have hc : ∀ (u : PowerSeries R), u.constantCoeff = 0 → ∀ j,
      PowerSeries.constantCoeff ((f j).subst (fun _ ↦ u) : PowerSeries R) = 0 := fun u hu j ↦
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero fun _ ↦ hu) (fun _ ↦ hu) (hf0 j)
  have h1 := lawOfLog_subst hf0 Γ Δ hΓ hΔ
  have hρ : HasSubst (fun p : Fin 2 × Fin 1 ↦ ![Γ, Δ] p.1) :=
    hasSubst_of_constantCoeff_zero fun p ↦ by
      rcases p with ⟨k, j⟩
      fin_cases k
      exacts [hΓ, hΔ]
  rw [hlaw, subst_add hρ, subst_X hρ, subst_X hρ] at h1
  have hΓΔ : (Γ + Δ).constantCoeff = 0 := by rw [map_add, hΓ, hΔ, add_zero]
  have h2 := compInv_subst_of_lawOfLog hf0 hlaw (Γ + Δ) hΓΔ
  have key := subst_injective_of_truncTotal (FrobeniusSanity.truncTotal_compInv hf0 hf 0)
    (fun j ↦ by rw [map_add, hc Γ hΓ j, hc Δ hΔ j, add_zero]) (hc _ hΓΔ) (h1.symm.trans h2.symm)
  exact congrFun key 0

/-- Over `𝔽_3`, a one-dimensional `f ≡ X` whose law is `X + Y` has only monomials
`X^{3^i}` (Lucas: `C(n, k) ≢ 0 mod 3` for some `0 < k < n` when `n` is no power of `3`). -/
theorem coeff_eq_zero_of_lawOfLog {f : Fin 1 → MvPowerSeries (Fin 1) (ZMod 3)}
    (hf : ∀ j, truncTotal 2 (f j) = truncTotal 2 (X j))
    (hlaw : lawOfLog f 0 = X (0, 0) + X (1, 0)) {n : ℕ} (hn : 3 ^ Nat.log 3 n ≠ n) :
    coeff (Finsupp.single 0 n) (f 0) = 0 := by
  have hf0 : ∀ j, constantCoeff (f j) = 0 := fun j ↦
    FrobeniusSanity.constantCoeff_of_truncTotal (by norm_num) (hf j)
  rcases eq_or_ne n 0 with rfl | h0
  · rw [Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply, hf0]
  obtain ⟨k, hk0, hkn, hk⟩ := exists_not_dvd_choose h0 hn
  set C : ZMod 3 →+* Polynomial (ZMod 3) := Polynomial.C
  set f' : Fin 1 → MvPowerSeries (Fin 1) (Polynomial (ZMod 3)) := fun j ↦ map C (f j)
  have hf' : ∀ j, truncTotal 2 (f' j) = truncTotal 2 (X j) := fun j ↦
    FrobeniusSanity.truncTotal_map_of_eq_X C (hf j)
  have hlaw' : lawOfLog f' 0 = X (0, 0) + X (1, 0) := by
    rw [← map_lawOfLog C hf0, hlaw, map_add, map_X, map_X]
  have hadd := subst_add_of_lawOfLog hf' hlaw' (PowerSeries.C 1 * PowerSeries.X)
    (PowerSeries.C Polynomial.X * PowerSeries.X) (by simp) (by simp)
  rw [← add_mul, ← map_add] at hadd
  have hn' := congrArg (PowerSeries.coeff n) hadd
  rw [map_add, coeff_subst_C_mul_X, coeff_subst_C_mul_X, coeff_subst_C_mul_X] at hn'
  simp only [f', coeff_map] at hn'
  have hk' := congrArg (fun p : Polynomial (ZMod 3) ↦ p.coeff k) hn'
  simp only [one_pow, one_mul, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_mul_C,
    Polynomial.coeff_X_pow, C] at hk'
  rw [add_comm (1 : Polynomial (ZMod 3)), Polynomial.coeff_X_add_one_pow, if_neg hk0.ne',
    if_neg hkn.ne, zero_mul, zero_add] at hk'
  have hc : ((n.choose k : ℕ) : ZMod 3) ≠ 0 := fun h ↦ hk ((ZMod.natCast_eq_zero_iff _ _).mp h)
  exact (mul_eq_zero.mp hk'.symm).resolve_left hc

/-- `2 ≤ 3`. -/
theorem two_le_three_nat : 2 ≤ 3 := by norm_num

/-- The zero map `η = 0` on `𝔽_3`. -/
def zero1 : (Fin 1 → ZMod 3) →ₛₗ[(setting3.σ : ZMod 3 →+* ZMod 3)] (Fin 1 → ZMod 3) := 0

/-- `G(𝔽_3, 0)` over `𝔽_3` with `π = 0`: `𝔾_a` with `ρ(a)(X) = aX`. -/
def additiveLT1 :
    GeneralizedLubinTate (ZMod 3) setting3 (Pi.basisFun (ZMod 3) (Fin 1)) zero1 where
  toMvFormalAModule := additiveModule (ZMod 3) (ZMod 3) 1
  log_law i := by
    simp only [lubinTateLog_zmod3, subst_X']
    show MvPowerSeries.map _ (X (0, i) + X (1, i)) = _
    rw [map_add, map_X, map_X]
  log_smul a i := by
    simp only [lubinTateLog_zmod3, subst_X']
    show MvPowerSeries.map _ (algebraMap (ZMod 3) (ZMod 3) a • X i) = _
    rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C, map_X,
      Algebra.TensorProduct.algebraMap_apply]
    rfl

/-- The lifting setting `η = ζ = 0` on `𝔽_3`, `π = 0`. -/
def lifting1 : LubinTateLiftingSetting setting3 zero1 where
  bijective_σ := Function.bijective_id
  isAdicComplete := by
    rw [map_zero, Ideal.span_singleton_eq_bot.mpr rfl]
    infer_instance
  ζ := 0
  map_σ_smul b x := by simp
  η_ζ x := by simp [zero1]
  ζ_η x := by simp
  exists_iterate_mem := ⟨1, fun x ↦ ⟨0, by simp⟩⟩

/-- `N = 0 = ζM` is an additive kernel for `lifting1`. -/
def kernel1 : AdditiveKernel lifting1 where
  N := ⊥
  free := inferInstance
  free_quotient := inferInstance
  add_pi_eq_range_ζ x := by
    constructor
    · rintro ⟨n, hn, z, rfl⟩
      exact ⟨0, by rw [(Submodule.mem_bot _).mp hn]; simp [lifting1]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨0, Submodule.zero_mem _, 0, by simp [lifting1]⟩

/-- In `𝒞(𝔾_a; 𝔽_3)` curves add coordinatewise. -/
theorem curve_add_toFun1
    (γ δ : additiveLT1.toMvFormalAModule.toInfiniteDimFormalAModule.Curve (ZMod 3)) :
    (γ + δ).toFun = γ.toFun + δ.toFun := by
  rw [InfiniteDimFormalAModule.Curve.add_toFun, Algebra.algebraMap_self]
  simp only [MvPowerSeries.map_id, RingHom.id_apply]
  exact subst₂_additive γ.toFun δ.toFun

/-- In `𝒞(𝔾_a; 𝔽_3)`, `a · γ = aγ` coordinatewise. -/
theorem curve_smul_toFun1 (a : ZMod 3)
    (γ : additiveLT1.toMvFormalAModule.toInfiniteDimFormalAModule.Curve (ZMod 3)) :
    (a • γ).toFun = a • γ.toFun := by
  rw [InfiniteDimFormalAModule.Curve.smul_toFun]
  funext i
  change (MvPowerSeries.map _ (algebraMap (ZMod 3) (ZMod 3) a • X i)).subst γ.toFun = _
  rw [Algebra.algebraMap_self, MvPowerSeries.map_id, RingHom.id_apply, RingHom.id_apply,
    subst_smul_X]
  rfl

/-- The `tⁿ`-coefficient, an `𝔽_3`-linear form on `𝒞(𝔾_a; 𝔽_3)`. -/
def coeffForm1 (n : ℕ) :
    additiveLT1.toMvFormalAModule.toInfiniteDimFormalAModule.Curve (ZMod 3) →ₗ[ZMod 3] ZMod 3 where
  toFun γ := PowerSeries.coeff n (γ.toFun 0)
  map_add' γ δ := by simp only [curve_add_toFun1, Pi.add_apply, map_add]
  map_smul' a γ := by
    simp only [curve_smul_toFun1, Pi.smul_apply, PowerSeries.coeff_smul, smul_eq_mul,
      RingHom.id_apply]

/-- `f^{S#}` over `𝔽_3[S; C]` (`π = 0`, `q = 3`, dimension `1`). -/
abbrev logRen : Fin 1 → MvPowerSeries (Fin 1) (MvPolynomial (SCIdx 1) (ZMod 3)) :=
  fun j ↦ map (MvPolynomial.rename Sum.inl).toRingHom
    (logSSharp (ZMod 3) (ZMod 3) 0 two_le_three_nat 1 j)

/-- `f^{S#}` pulled back along `φ : 𝔽_3[S; C] → 𝔽_3`. -/
abbrev logAt (φ : MvPolynomial (SCIdx 1) (ZMod 3) →ₐ[ZMod 3] ZMod 3) :
    Fin 1 → MvPowerSeries (Fin 1) (ZMod 3) :=
  fun j ↦ map (φ : MvPolynomial (SCIdx 1) (ZMod 3) →+* ZMod 3) (logRen j)

/-- `f^{S#}` over `𝔽_3[S; C]` has no constant term. -/
theorem constantCoeff_logRen (j : Fin 1) : constantCoeff (logRen j) = 0 := by
  rw [constantCoeff_map, FrobeniusSanity.constantCoeff_logSSharp, map_zero]

/-- `φ_* f^{S#} ≡ X` modulo degree `2`. -/
theorem truncTotal_logAt (φ : MvPolynomial (SCIdx 1) (ZMod 3) →ₐ[ZMod 3] ZMod 3) (j : Fin 1) :
    truncTotal 2 (logAt φ j) = truncTotal 2 (X j) :=
  FrobeniusSanity.truncTotal_map_of_eq_X _ (FrobeniusSanity.truncTotal_map_of_eq_X _
    (FrobeniusSanity.truncTotal_logSSharp 0 two_le_three_nat 1 j))

/-- A map classifying `(𝔾_a, ρ, γ)` pulls `F^S` back to `X + Y`, so its logarithm
`φ_* f^{S#}` has law `X + Y`. -/
theorem lawOfLog_logAt {φ : MvPolynomial (SCIdx 1) (ZMod 3) →ₐ[ZMod 3] ZMod 3}
    {γ : (additiveModule (ZMod 3) (ZMod 3) 1).law.Curve}
    (hφ : (additiveModule (ZMod 3) (ZMod 3) 1).IsClassifying (ZMod 3) 0 two_le_three_nat φ γ) :
    lawOfLog (logAt φ) 0 = X (0, 0) + X (1, 0) := by
  obtain ⟨w, hw, hwφ⟩ := hφ.1 0
  rw [FrobeniusSanity.lift_eq hw, lawS,
    map_lawOfLog _ (FrobeniusSanity.constantCoeff_logSSharp 0 two_le_three_nat 1),
    map_lawOfLog _ constantCoeff_logRen] at hwφ
  exact hwφ

/-- `φ_* e^3(γ_C) = e^3(γ)` through the logarithm `φ_* f^{S#}`, for `φ` classifying
`(𝔾_a, ρ, γ)`. -/
theorem map_typU {φ : MvPolynomial (SCIdx 1) (ZMod 3) →ₐ[ZMod 3] ZMod 3}
    {γ : (additiveModule (ZMod 3) (ZMod 3) 1).law.Curve}
    (hφ : (additiveModule (ZMod 3) (ZMod 3) 1).IsClassifying (ZMod 3) 0 two_le_three_nat φ γ)
    (i : Fin 1) :
    map (φ : MvPolynomial (SCIdx 1) (ZMod 3) →+* ZMod 3)
        (typificationOfLog logRen 3 (universalCurve (ZMod 3) 1) i) =
      typificationOfLog (logAt φ) 3 γ.toFun i := by
  have hU : ∀ j, PowerSeries.constantCoeff (universalCurve (ZMod 3) 1 j) = 0 := fun j ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (FrobeniusSanity.coeff_universalCurve j).1
  rw [FrobeniusSanity.map_typificationOfLog _ constantCoeff_logRen two_le_three_nat hU]
  congr 1
  funext j
  exact hφ.2.2 j

/-- `S ↦ 0`, `C_n ↦ γ_n` on `𝔽_3[S; C]`. -/
def classifyingMap3 (γ : Fin 1 → PowerSeries (ZMod 3)) :
    MvPolynomial (SCIdx 1) (ZMod 3) →ₐ[ZMod 3] ZMod 3 :=
  MvPolynomial.aeval (Sum.elim (fun _ ↦ 0) fun p ↦ PowerSeries.coeff (p.1 : ℕ) (γ p.2))

/-- `classifyingMap3 γ` classifies `(𝔾_a, ρ, γ)`. -/
theorem isClassifying_classifyingMap3 (γ : (additiveModule (ZMod 3) (ZMod 3) 1).law.Curve) :
    (additiveModule (ZMod 3) (ZMod 3) 1).IsClassifying (ZMod 3) 0 two_le_three_nat
      (classifyingMap3 γ.toFun) γ := by
  have hψ : ∀ v, ((classifyingMap3 γ.toFun : MvPolynomial (SCIdx 1) (ZMod 3) →+* ZMod 3).comp
      (MvPolynomial.rename Sum.inl).toRingHom) (MvPolynomial.X v) = 0 := fun v ↦ by
    simp [classifyingMap3]
  have hmm : ∀ {τ : Type} (u : MvPowerSeries τ (MvPolynomial (SIdx 1) (ZMod 3))),
      map (classifyingMap3 γ.toFun : MvPolynomial (SCIdx 1) (ZMod 3) →+* ZMod 3)
        (map (MvPolynomial.rename Sum.inl).toRingHom u) =
      map ((classifyingMap3 γ.toFun : MvPolynomial (SCIdx 1) (ZMod 3) →+* ZMod 3).comp
        (MvPolynomial.rename Sum.inl).toRingHom) u := by
    intro τ u; ext; simp [coeff_map]
  refine ⟨fun i ↦ ?_, fun a i ↦ ?_,
    fun i ↦ FrobeniusSanity.map_universalCurve _ _ γ.constantCoeff_eq_zero i⟩
  · refine FrobeniusSanity.isPushforward_of_map_eq _ _ ?_
    rw [hmm, lawS, FrobeniusSanity.map_lawOfLog_of_eq_X _
      (FrobeniusSanity.constantCoeff_logSSharp 0 two_le_three_nat 1)
      (FrobeniusSanity.map_logSSharp 0 two_le_three_nat 1 _ hψ)]
    rfl
  · refine FrobeniusSanity.isPushforward_of_map_eq _ _ ?_
    rw [hmm, smulS, FrobeniusSanity.map_smulOfLog_of_eq_X _
      (FrobeniusSanity.constantCoeff_logSSharp 0 two_le_three_nat 1)
      (FrobeniusSanity.map_logSSharp 0 two_le_three_nat 1 _ hψ)]
    simp [additiveModule]

/-- `e^3(γ)` has no constant term. -/
theorem constantCoeff_typificationOfLog (g : Fin 1 → MvPowerSeries (Fin 1) (ZMod 3))
    (γ : Fin 1 → PowerSeries (ZMod 3)) (i : Fin 1) :
    PowerSeries.constantCoeff (typificationOfLog g 3 γ i) = 0 := by
  rw [typificationOfLog_def]
  have ha := FrobeniusSanity.constantCoeff_typificationInput g two_le_three_nat γ
  exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero ha) ha
    (FrobeniusSanity.constantCoeff_compInv g i)

/-- The q-typification of a curve of `𝔾_a` over `𝔽_3` (`π = 0`, `q = 3`) is `e^3(γ)`
through the logarithm `φ_* f^{S#}` of some map `φ` classifying `(𝔾_a, ρ, γ)`. -/
theorem qTypification_one_eq (γ : (additiveModule (ZMod 3) (ZMod 3) 1).law.Curve) :
    ∃ φ, (additiveModule (ZMod 3) (ZMod 3) 1).IsClassifying (ZMod 3) 0 two_le_three_nat φ γ ∧
      ((additiveModule (ZMod 3) (ZMod 3) 1).qTypification (ZMod 3) 0 two_le_three_nat γ).toFun =
        typificationOfLog (logAt φ) 3 γ.toFun := by
  have key : ∀ δ : (additiveModule (ZMod 3) (ZMod 3) 1).law.Curve, (∃ φ,
      (additiveModule (ZMod 3) (ZMod 3) 1).IsClassifying (ZMod 3) 0 two_le_three_nat φ γ ∧ ∀ i,
        IsPushforward φ (typificationOfLog logRen 3 (universalCurve (ZMod 3) 1) i) (δ.toFun i)) →
      ∃ φ, (additiveModule (ZMod 3) (ZMod 3) 1).IsClassifying (ZMod 3) 0 two_le_three_nat φ γ ∧
        δ.toFun = typificationOfLog (logAt φ) 3 γ.toFun := by
    rintro δ ⟨φ, hφ, hδ⟩
    refine ⟨φ, hφ, funext fun i ↦ ?_⟩
    obtain ⟨w, hw, hwφ⟩ := hδ i
    rw [← hwφ, FrobeniusSanity.lift_eq hw, map_typU hφ i]
  have hne : ∃ δ : (additiveModule (ZMod 3) (ZMod 3) 1).law.Curve, ∃ φ,
      (additiveModule (ZMod 3) (ZMod 3) 1).IsClassifying (ZMod 3) 0 two_le_three_nat φ γ ∧ ∀ i,
        IsPushforward φ (typificationOfLog logRen 3 (universalCurve (ZMod 3) 1) i) (δ.toFun i) :=
    ⟨⟨typificationOfLog (logAt (classifyingMap3 γ.toFun)) 3 γ.toFun,
      constantCoeff_typificationOfLog _ _⟩, classifyingMap3 γ.toFun,
      isClassifying_classifyingMap3 γ, fun i ↦ by
        have := FrobeniusSanity.isPushforward_self (classifyingMap3 γ.toFun)
          (typificationOfLog logRen 3 (universalCurve (ZMod 3) 1) i)
        rwa [map_typU (isClassifying_classifyingMap3 γ) i] at this⟩
  unfold MvFormalAModule.qTypification
  exact key _ (Classical.epsilon_spec hne)

/-- Through a logarithm with law `X + Y` over `𝔽_3`, `e^3(t) = t`. -/
theorem typificationOfLog_X_of_law {g : Fin 1 → MvPowerSeries (Fin 1) (ZMod 3)}
    (hf : ∀ j, truncTotal 2 (g j) = truncTotal 2 (X j))
    (hlaw : lawOfLog g 0 = X (0, 0) + X (1, 0)) :
    typificationOfLog g 3 (fun _ ↦ PowerSeries.X) = fun _ ↦ PowerSeries.X := by
  have hg0 : ∀ j, constantCoeff (g j) = 0 := fun j ↦
    FrobeniusSanity.constantCoeff_of_truncTotal (by norm_num) (hf j)
  have hX : (PowerSeries.X : PowerSeries (ZMod 3)) = PowerSeries.C 1 * PowerSeries.X := by simp
  have hy : (fun j ↦ PowerSeries.mk fun n ↦ if 3 ^ Nat.log 3 n = n then
      PowerSeries.coeff n ((g j).subst fun _ ↦ (PowerSeries.X : PowerSeries (ZMod 3))) else 0) =
      fun j ↦ (g j).subst fun _ ↦ (PowerSeries.X : PowerSeries (ZMod 3)) := by
    funext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    ext n
    rw [PowerSeries.coeff_mk]
    split_ifs with hn
    · rfl
    · rw [hX, coeff_subst_C_mul_X, one_pow, one_mul, coeff_eq_zero_of_lawOfLog hf hlaw hn]
  rw [typificationOfLog_def]
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [hy]
  exact compInv_subst_of_lawOfLog hg0 hlaw PowerSeries.X PowerSeries.constantCoeff_X

/-- Through a logarithm with law `X + Y` over `𝔽_3`, `e^3(γ)` has no `t²` term
(`f ≡ X` modulo degree `3`, and `2` is no power of `3`). -/
theorem coeff_two_typificationOfLog {g : Fin 1 → MvPowerSeries (Fin 1) (ZMod 3)}
    (hf : ∀ j, truncTotal 2 (g j) = truncTotal 2 (X j))
    (hlaw : lawOfLog g 0 = X (0, 0) + X (1, 0)) (γ : Fin 1 → PowerSeries (ZMod 3)) :
    PowerSeries.coeff 2 (typificationOfLog g 3 γ 0) = 0 := by
  have hg0 : ∀ j, constantCoeff (g j) = 0 := fun j ↦
    FrobeniusSanity.constantCoeff_of_truncTotal (by norm_num) (hf j)
  have h2 : 3 ^ Nat.log 3 2 ≠ 2 := by rw [Nat.log_of_lt (by norm_num)]; norm_num
  have h3 : ∀ j, truncTotal 3 (g j) = truncTotal 3 (X j) := by
    intro j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    refine FrobeniusSanity.truncTotal_eq_iff.mpr fun d hd ↦ ?_
    have hd1 : d = Finsupp.single 0 (d 0) := Finsupp.ext fun i ↦ by fin_cases i; simp
    rw [hd1, Finsupp.degree_single] at hd
    rcases (show d 0 < 2 ∨ d 0 = 2 by omega) with hlt | hd2
    · refine FrobeniusSanity.truncTotal_eq_iff.mp (hf 0) d ?_
      rw [hd1, Finsupp.degree_single]
      exact hlt
    · rw [hd1, hd2, coeff_eq_zero_of_lawOfLog hf hlaw h2, coeff_X, if_neg]
      intro h
      have := congrArg (· 0) h
      simp at this
  have ha := FrobeniusSanity.constantCoeff_typificationInput g two_le_three_nat γ
  have key := FrobeniusSanity.truncTotal_subst_congr ha ha
    (FrobeniusSanity.truncTotal_compInv hg0 h3 0) (fun _ ↦ rfl)
  rw [subst_X (hasSubst_of_constantCoeff_zero ha)] at key
  have hc := FrobeniusSanity.truncTotal_eq_iff.mp key (Finsupp.single () 2) (by simp)
  rw [typificationOfLog_def]
  change coeff (Finsupp.single () 2) _ = 0
  rw [hc]
  change PowerSeries.coeff 2 (PowerSeries.mk _) = 0
  rw [PowerSeries.coeff_mk, if_neg h2]

/-- The curve `t` of `𝔾_a`. -/
def curveT : additiveLT1.law.Curve := ⟨fun _ ↦ PowerSeries.X, fun _ ↦ PowerSeries.constantCoeff_X⟩

/-- The curve `t²` of `𝔾_a`. -/
def curveT2 : additiveLT1.law.Curve :=
  ⟨fun _ ↦ PowerSeries.X ^ 2, fun _ ↦ by simp⟩

/-- `t` is a q-typical curve of `𝔾_a` over `𝔽_3` (`π = 0`, `q = 3`). -/
theorem curveT_mem_qTypicalCurves :
    curveT ∈ (additiveModule (ZMod 3) (ZMod 3) 1).qTypicalCurves (ZMod 3) 0 two_le_three_nat := by
  obtain ⟨φ, hφ, h⟩ := qTypification_one_eq curveT
  show (additiveModule (ZMod 3) (ZMod 3) 1).qTypification (ZMod 3) 0 two_le_three_nat curveT =
    curveT
  refine MvFormalGroup.Curve.ext ?_
  rw [h]
  exact typificationOfLog_X_of_law (truncTotal_logAt φ) (lawOfLog_logAt hφ)

/-- Every q-typical curve of `𝔾_a` over `𝔽_3` (`π = 0`, `q = 3`) has no `t²` term. -/
theorem coeff_two_eq_zero_of_mem (γ : (additiveModule (ZMod 3) (ZMod 3) 1).law.Curve)
    (hγ : γ ∈ (additiveModule (ZMod 3) (ZMod 3) 1).qTypicalCurves (ZMod 3) 0 two_le_three_nat) :
    PowerSeries.coeff 2 (γ.toFun 0) = 0 := by
  obtain ⟨φ, hφ, h⟩ := qTypification_one_eq γ
  have hγ' :
      (additiveModule (ZMod 3) (ZMod 3) 1).qTypification (ZMod 3) 0 two_le_three_nat γ = γ := hγ
  rw [← hγ', h]
  exact coeff_two_typificationOfLog (truncTotal_logAt φ) (lawOfLog_logAt hφ) γ.toFun

/-- Member (`𝒞_q(G; B)` is not `0`): for `G(𝔽_3, 0) = 𝔾_a` over `𝔽_3` (`π = 0`, `q = 3`), the
curve `t` lies in the `A`-module `𝒞_q(G; B)` of q-typical curves. Whatever map classifies
`(𝔾_a, ρ, t)` pulls the universal logarithm back to an additive one, which over `𝔽_3` has only
terms `X^{3^i}`; so `e^3(t) = t`. -/
theorem curveTransport_X_mem_qTypicalSubmodule :
    additiveLT1.curveTransport curveT ∈ additiveLT1.qTypicalSubmodule two_le_three_nat :=
  Submodule.subset_span ⟨curveT, curveT_mem_qTypicalCurves, rfl⟩

/-- With `N = 0`, the image of `𝒞_q(N⁺; B)` is the zero curve. -/
theorem additiveKernelCurve_kernel1 (y : ℕ → kernel1.N) :
    additiveLT1.additiveKernelCurve kernel1 y = 0 := by
  refine additiveKernelCurve_eq_of_log additiveLT1 kernel1 y 0 fun j ↦ ?_
  rw [lubinTateLog_zmod3, subst_X']
  ext n
  rw [PowerSeries.coeff_mk]
  have hy : ∀ i, ((y i : Fin 1 → ZMod 3)) = 0 := fun i ↦ (Submodule.mem_bot _).mp (y i).2
  have h0 : (0 : additiveLT1.law.Curve).toFun j = 0 := rfl
  simp [hy, h0]

/-- Non-degeneracy (`R ≠ 0`): for `G(𝔽_3, 0) = 𝔾_a` over `𝔽_3` (`π = 0`, `q = 3`) and the
additive kernel `N = 0`, the class of the q-typical curve `t` in `R` is not zero, so `R` is a
nontrivial `A`-module. -/
theorem nontrivial_additiveKernelQuotient :
    Nontrivial (additiveLT1.AdditiveKernelQuotient kernel1 two_le_three_nat) := by
  refine ⟨⟨GeneralizedLubinTate.AdditiveKernelQuotient.mk additiveLT1 kernel1 two_le_three_nat
    ⟨_, curveTransport_X_mem_qTypicalSubmodule⟩, 0, fun h ↦ ?_⟩⟩
  rw [← map_zero
    (GeneralizedLubinTate.AdditiveKernelQuotient.mk additiveLT1 kernel1 two_le_three_nat),
    mk_eq_iff] at h
  have hle : Submodule.span (ZMod 3) (Set.range fun y ↦
      additiveLT1.curveTransport (additiveLT1.additiveKernelCurve kernel1 y)) ≤
      LinearMap.ker (coeffForm1 1) := by
    rw [Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    change PowerSeries.coeff 1 ((additiveLT1.additiveKernelCurve kernel1 y).toFun 0) = 0
    rw [additiveKernelCurve_kernel1]
    rfl
  have h1 := LinearMap.mem_ker.mp (hle h)
  rw [map_sub, sub_eq_zero] at h1
  change PowerSeries.coeff 1 (0 : PowerSeries (ZMod 3)) = PowerSeries.coeff 1 PowerSeries.X at h1
  rw [map_zero, PowerSeries.coeff_one_X] at h1
  exact zero_ne_one h1

/-- Non-member (`𝒞_q(G; B)` is not every curve): for `G(𝔽_3, 0) = 𝔾_a` over `𝔽_3` (`π = 0`,
`q = 3`), the curve `t²` does not lie in `𝒞_q(G; B)`. The `t²`-coefficient is an `A`-linear form
that vanishes on every q-typical curve (its logarithm is `≡ X` modulo degree `3`, and `2` is no
power of `3`), hence on their `A`-span. -/
theorem curveTransport_X_sq_not_mem_qTypicalSubmodule :
    additiveLT1.curveTransport curveT2 ∉ additiveLT1.qTypicalSubmodule two_le_three_nat := by
  intro h
  have hle : additiveLT1.qTypicalSubmodule two_le_three_nat ≤ LinearMap.ker (coeffForm1 2) := by
    unfold GeneralizedLubinTate.qTypicalSubmodule
    rw [Submodule.span_le]
    rintro _ ⟨γ, hγ, rfl⟩
    exact coeff_two_eq_zero_of_mem γ hγ
  have h2 := LinearMap.mem_ker.mp (hle h)
  change PowerSeries.coeff 2 (PowerSeries.X ^ 2 : PowerSeries (ZMod 3)) = 0 at h2
  rw [PowerSeries.coeff_X_pow_self] at h2
  exact one_ne_zero h2

end QTypical

end FormalAModule.UniversalExtensionSanity
