/-
Tests for the spinor connection, the Dirac operator and the curvature of the gauge field.
-/
import Canon.SeibergWitten.Dirac
import Canon.Manifold.FrameCalculus.Sanity
import Canon.SeibergWitten.Spinor.Sanity
import Canon.Lemmas.Manifold.ExpFrame
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Tactic

/-!
# Tests for the Dirac operator of a frame and a vector field

The direction of a vector field is a unit vector field.  The spinor connection has the local
form of the source, is a derivation, is complex linear, is compatible with the Hermitian product
and makes Clifford multiplication parallel.  The Dirac operator depends on the gauge field as in
the source, has Clifford multiplication as its symbol and is written in divergence form.  The
curvature is a two-form which changes by the exterior derivative of the one-form.  The examples
are flat space, where the Dirac operator is the classical one, the product of the hyperbolic
plane with a line, and a field on flat space whose direction is not constant, for the curvature
of the base gauge field.
-/

namespace SeibergWitten

open scoped Manifold ContDiff
open Set Quaternion Manifold

section Direction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The direction of a vector field is a unit vector at every point where the field does not
vanish. -/
theorem direction_dotProduct_self (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (hu : u x ≠ 0) :
    direction he u x ⬝ᵥ direction he u x = 1 := by
  set c : Fin 3 → ℝ := fun i => he.coeff i x (u x) with hc
  have hS : 0 < ∑ j, c j ^ 2 := by
    by_contra h
    have h0 : ∑ j, c j ^ 2 = 0 := le_antisymm (not_lt.mp h) (Finset.sum_nonneg fun j _ => sq_nonneg
      _)
    have hz : ∀ j, c j = 0 := fun j => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (c j)).mp h0 j (Finset.mem_univ
        j)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    apply hu
    rw [he.coeff_sum_eq u (mem_univ x)]
    simp [hc ▸ hz]
  have hr : Real.sqrt (∑ j, c j ^ 2) ^ 2 = ∑ j, c j ^ 2 := Real.sq_sqrt hS.le
  have hr0 : Real.sqrt (∑ j, c j ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hS).ne'
  simp only [direction, dotProduct, Pi.smul_apply, smul_eq_mul]
  have : ∀ j, (Real.sqrt (∑ j, c j ^ 2))⁻¹ * c j * ((Real.sqrt (∑ j, c j ^ 2))⁻¹ * c j) =
      (Real.sqrt (∑ j, c j ^ 2) ^ 2)⁻¹ * c j ^ 2 := fun j => by
    field_simp
  rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.mul_sum, hr, inv_mul_cancel₀ hS.ne']

/-- The direction of the `j`-th frame field is the `j`-th basis vector. -/
theorem direction_frame (he : IsLocalFrameOn I E ∞ e univ) (j : Fin 3) (x : M) :
    direction he (e j) x = Pi.single j 1 := by
  have hc : ∀ i, he.coeff i x (e j x) = if j = i then 1 else 0 :=
    fun i => he.coeff_self (mem_univ x) i j
  funext i
  simp only [direction, hc, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases h : j = i <;> simp [h, eq_comm]

/-- The direction only depends on the field up to positive multiples. -/
theorem direction_smul (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (f : M → ℝ) (x : M) (hf : 0 < f x) :
    direction he (fun y => f y • u y) x = direction he u x := by
  have hS : ∑ j, (f x * he.coeff j x (u x)) ^ 2 = f x ^ 2 * ∑ j, he.coeff j x (u x) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_pow _ _ _
  funext i
  simp only [direction, Pi.smul_apply, smul_eq_mul, map_smul, hS]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hf.le, mul_inv]
  field_simp

/-- The opposite field has the opposite direction. -/
theorem direction_neg (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (x : M) : direction he (fun y => -u y) x = -direction he u x := by
  funext i
  simp [direction]

end Direction

section Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The imaginary quaternion of a vector, as a continuous linear map. -/
noncomputable def imQL : (Fin 3 → ℝ) →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := imQ
      map_add' := fun v w => by ext <;> simp [re_imQ, imI_imQ, imJ_imQ, imK_imQ]
      map_smul' := fun c v => by ext <;> simp [re_imQ, imI_imQ, imJ_imQ, imK_imQ] }

/-- The vector of the imaginary parts of a quaternion, as a continuous linear map. -/
noncomputable def vecL : ℍ[ℝ] →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => ![q.imI, q.imJ, q.imK]
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun c q => by ext i; fin_cases i <;> simp }

/-- The derivative of the imaginary quaternion of the direction is the imaginary quaternion of
the derivative of the direction, also where the direction is not differentiable and both
derivatives are zero. -/
theorem frameDeriv_imQ_direction (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (i : Fin 3) :
    frameDeriv e i (fun y => imQ (direction he u y)) x =
      imQ (frameDeriv e i (direction he u) x) := by
  by_cases hn : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x
  · exact frameDeriv_clm_comp e i imQL hn
  · have hn' : ¬ MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => imQ (direction he u y)) x := by
      intro h
      apply hn
      have h2 := vecL.mdifferentiableAt.comp x h
      have h3 : (⇑vecL ∘ fun y => imQ (direction he u y)) = direction he u := by
        funext y
        ext j
        fin_cases j <;> rfl
      rwa [h3] at h2
    simp only [frameDeriv, mfderiv_zero_of_not_mdifferentiableAt hn,
      mfderiv_zero_of_not_mdifferentiableAt hn']
    ext <;> rfl

/-- The derivatives of the direction of a nowhere vanishing field are orthogonal to the
direction, since it has constant length one. -/
theorem direction_dotProduct_frameDeriv (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (hu : ∀ y, u y ≠ 0) (x : M) (i : Fin 3) :
    direction he u x ⬝ᵥ frameDeriv e i (direction he u) x = 0 := by
  by_cases hn : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x
  · have h1 : (fun y => direction he u y ⬝ᵥ direction he u y) = fun _ => (1 : ℝ) :=
      funext fun y => direction_dotProduct_self he u y (hu y)
    have h2 := frameDeriv_bilin e i
      (dotProductBilin ℝ ℝ : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ).toContinuousBilinearMap hn hn
    simp only [LinearMap.toContinuousBilinearMap_apply, dotProductBilin_apply_apply] at h2
    rw [h1, frameDeriv_const, dotProduct_comm (frameDeriv e i (direction he u) x)] at h2
    linarith
  · simp only [frameDeriv, mfderiv_zero_of_not_mdifferentiableAt hn]
    exact dotProduct_zero _

/-- The real part of the spin connection vanishes: it is an imaginary quaternion. -/
theorem re_spinCoeff (he : IsLocalFrameOn I E ∞ e univ) (i : Fin 3) (x : M) :
    (spinCoeff he i x).re = 0 := rfl

/-- The first imaginary part of the spin connection is the connection form of `e 1, e 2`. -/
theorem imI_spinCoeff (he : IsLocalFrameOn I E ∞ e univ) (i : Fin 3) (x : M) :
    (spinCoeff he i x).imI = frameLeviCivitaCoeff he i 1 2 x := rfl

/-- The second imaginary part of the spin connection is the connection form of `e 2, e 0`. -/
theorem imJ_spinCoeff (he : IsLocalFrameOn I E ∞ e univ) (i : Fin 3) (x : M) :
    (spinCoeff he i x).imJ = frameLeviCivitaCoeff he i 2 0 x := rfl

/-- The third imaginary part of the spin connection is the connection form of `e 0, e 1`. -/
theorem imK_spinCoeff (he : IsLocalFrameOn I E ∞ e univ) (i : Fin 3) (x : M) :
    (spinCoeff he i x).imK = frameLeviCivitaCoeff he i 0 1 x := rfl

/-- The local description of the Clifford connection, (D, 22) of the source, for the frame
model: the derivative of the spinor, one half of the sum over `j < k` of the connection forms
`g (∇_{e i} e j, e k)` times `c(e j) c(e k)`, one half of the imaginary one-form `i a`, and the
term which keeps the complex structure parallel. -/
theorem spinorDeriv_eq_clifford (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (a : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ])
    (i : Fin 3) :
    spinorDeriv he u x a ψ dψ i = dψ i
      + (1 / 2 : ℝ) • (frameLeviCivitaCoeff he i 0 1 x •
            clifford (Pi.single 0 1) (clifford (Pi.single 1 1) ψ)
          + frameLeviCivitaCoeff he i 0 2 x • clifford (Pi.single 0 1) (clifford (Pi.single 2 1) ψ)
          + frameLeviCivitaCoeff he i 1 2 x • clifford (Pi.single 1 1) (clifford (Pi.single 2 1) ψ))
      + (1 / 2 : ℝ) • spinorSMul (direction he u x) (Complex.I * (a i : ℂ)) ψ
      - (1 / 2 : ℝ) •
        (ψ * frameDeriv e i (fun y => imQ (direction he u y)) x * imQ (direction he u x)) := by
  have h02 : frameLeviCivitaCoeff he i 0 2 x = -frameLeviCivitaCoeff he i 2 0 x := by
    linarith [frameLeviCivitaCoeff_add_swap he i 0 2 x]
  rw [h02]
  simp only [spinorDeriv]
  generalize frameDeriv e i (fun y => imQ (direction he u y)) x = D
  generalize direction he u x = n
  ext <;> simp [re_spinCoeff, imI_spinCoeff, imJ_spinCoeff, imK_spinCoeff, clifford, spinorSMul,
    re_imQ, imI_imQ, imJ_imQ, imK_imQ] <;> ring

/-- The gauge field enters through one half of the imaginary one-form:
`∇^{A + i b} ψ = ∇^A ψ + (1/2) (i b) ψ`. -/
theorem spinorDeriv_add_oneForm (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (a b : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ])
    (i : Fin 3) :
    spinorDeriv he u x (a + b) ψ dψ i = spinorDeriv he u x a ψ dψ i
      + (1 / 2 : ℝ) • spinorSMul (direction he u x) (Complex.I * (b i : ℂ)) ψ := by
  simp only [spinorDeriv]
  generalize frameDeriv e i (fun y => imQ (direction he u y)) x = D
  generalize direction he u x = n
  ext <;> simp [spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ] <;> ring

/-- The Leibniz rule for a real function `f` with derivatives `df` along the frame:
`∇ (f ψ) = df ψ + f ∇ ψ`. -/
theorem spinorDeriv_leibniz (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (a : Fin 3 → ℝ) (f : ℝ) (df : Fin 3 → ℝ)
    (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) (i : Fin 3) :
    spinorDeriv he u x a (f • ψ) (fun j => df j • ψ + f • dψ j) i =
      df i • ψ + f • spinorDeriv he u x a ψ dψ i := by
  simp only [spinorDeriv]
  generalize frameDeriv e i (fun y => imQ (direction he u y)) x = D
  generalize direction he u x = n
  ext <;> simp [re_imQ, imI_imQ, imJ_imQ, imK_imQ] <;> ring

/-- Clifford multiplication is parallel, (D, 23) of the source for the frame fields:
`∇_{e i} (c(e j) ψ) = c(e j) ∇_{e i} ψ + c(∇_{e i} e j) ψ`, where
`∇_{e i} e j = ∑ k, g (∇_{e i} e j, e k) e k` is the Levi-Civita derivative. -/
theorem spinorDeriv_clifford (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (a : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ])
    (i j : Fin 3) :
    spinorDeriv he u x a (clifford (Pi.single j 1) ψ)
        (fun l => clifford (Pi.single j 1) (dψ l)) i =
      clifford (Pi.single j 1) (spinorDeriv he u x a ψ dψ i)
        + ∑ k, frameLeviCivitaCoeff he i j k x • clifford (Pi.single k 1) ψ := by
  have h00 : frameLeviCivitaCoeff he i 0 0 x = 0 := by
    linarith [frameLeviCivitaCoeff_add_swap he i 0 0 x]
  have h11 : frameLeviCivitaCoeff he i 1 1 x = 0 := by
    linarith [frameLeviCivitaCoeff_add_swap he i 1 1 x]
  have h22 : frameLeviCivitaCoeff he i 2 2 x = 0 := by
    linarith [frameLeviCivitaCoeff_add_swap he i 2 2 x]
  have h10 : frameLeviCivitaCoeff he i 1 0 x = -frameLeviCivitaCoeff he i 0 1 x := by
    linarith [frameLeviCivitaCoeff_add_swap he i 0 1 x]
  have h02 : frameLeviCivitaCoeff he i 0 2 x = -frameLeviCivitaCoeff he i 2 0 x := by
    linarith [frameLeviCivitaCoeff_add_swap he i 0 2 x]
  have h21 : frameLeviCivitaCoeff he i 2 1 x = -frameLeviCivitaCoeff he i 1 2 x := by
    linarith [frameLeviCivitaCoeff_add_swap he i 1 2 x]
  rw [Fin.sum_univ_three]
  simp only [spinorDeriv]
  generalize frameDeriv e i (fun y => imQ (direction he u y)) x = D
  generalize direction he u x = n
  fin_cases j <;> simp only [h00, h11, h22, h10, h02, h21, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk]
    <;> ext <;> simp [re_spinCoeff, imI_spinCoeff, imJ_spinCoeff, imK_spinCoeff, clifford, re_imQ,
      imI_imQ, imJ_imQ, imK_imQ]
    <;> ring

/-- A vector orthogonal to a unit vector `n` is the vector product of `n` with a vector. -/
theorem eq_crossProduct_of_dotProduct_eq_zero (n d : Fin 3 → ℝ) (h1 : n ⬝ᵥ n = 1)
    (h2 : n ⬝ᵥ d = 0) : d = crossProduct n (crossProduct d n) := by
  simp only [dotProduct, Fin.sum_univ_three] at h1 h2
  ext k
  fin_cases k <;> simp [crossProduct]
  · linear_combination (n 0) * h2 - (d 0) * h1
  · linear_combination (n 1) * h2 - (d 1) * h1
  · linear_combination (n 2) * h2 - (d 2) * h1

/-- The connection is complex linear for the complex structure of the direction of `u`: the
spinor `z ψ` is `y ↦ ψ y * (z.re - z.im n y)`, whose derivative along `e j` is `z (e j ψ)` minus
`z.im ψ (e j n)` by the Leibniz rule, and `∇ (z ψ) = z ∇ ψ`. -/
theorem spinorDeriv_spinorSMul (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (hu : ∀ y, u y ≠ 0) (x : M) (a : Fin 3 → ℝ) (z : ℂ)
    (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) (i : Fin 3) :
    spinorDeriv he u x a (spinorSMul (direction he u x) z ψ)
        (fun j => spinorSMul (direction he u x) z (dψ j)
          - z.im • (ψ * frameDeriv e j (fun y => imQ (direction he u y)) x)) i =
      spinorSMul (direction he u x) z (spinorDeriv he u x a ψ dψ i) := by
  have h1 := direction_dotProduct_self he u x (hu x)
  obtain ⟨w, hw⟩ : ∃ w, frameDeriv e i (direction he u) x = crossProduct (direction he u x) w :=
    ⟨_, eq_crossProduct_of_dotProduct_eq_zero _ _ h1 (direction_dotProduct_frameDeriv he u hu x i)⟩
  simp only [spinorDeriv, frameDeriv_imQ_direction, hw]
  generalize direction he u x = n at h1 ⊢
  have hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simp only [dotProduct, Fin.sum_univ_three] at h1
    rw [← h1]
    ring
  ext
  · simp [spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ, crossProduct]
    linear_combination (-ψ.imI * n 1 * w 2 * z.im + ψ.imI * n 2 * w 1 * z.im + ψ.imJ * n 0 * w 2 *
      z.im - ψ.imJ * n 2 * w 0 * z.im - ψ.imK * n 0 * w 1 * z.im + ψ.imK * n 1 * w 0 * z.im) * hn
  · simp [spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ, crossProduct]
    linear_combination (ψ.re * n 1 * w 2 * z.im - ψ.re * n 2 * w 1 * z.im + ψ.imJ * n 0 * w 1 * z.im
      - ψ.imJ * n 1 * w 0 * z.im + ψ.imK * n 0 * w 2 * z.im - ψ.imK * n 2 * w 0 * z.im) * hn
  · simp [spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ, crossProduct]
    linear_combination (-ψ.re * n 0 * w 2 * z.im + ψ.re * n 2 * w 0 * z.im - ψ.imI * n 0 * w 1 *
      z.im + ψ.imI * n 1 * w 0 * z.im + ψ.imK * n 1 * w 2 * z.im - ψ.imK * n 2 * w 1 * z.im) * hn
  · simp [spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ, crossProduct]
    linear_combination (ψ.re * n 0 * w 1 * z.im - ψ.re * n 1 * w 0 * z.im - ψ.imI * n 0 * w 2 * z.im
      + ψ.imI * n 2 * w 0 * z.im - ψ.imJ * n 1 * w 2 * z.im + ψ.imJ * n 2 * w 1 * z.im) * hn

/-- The real part of a quaternion, as a continuous linear map. -/
noncomputable def reL : ℍ[ℝ] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => q.re
      map_add' := fun p q => by simp
      map_smul' := fun c q => by simp }

/-- The linear map `SeibergWitten.reL` is the real part. -/
theorem reL_apply (q : ℍ[ℝ]) : reL q = q.re := rfl

/-- The conjugation of the quaternions, as a continuous linear map. -/
noncomputable def starQL : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := star
      map_add' := star_add
      map_smul' := fun c q => by ext <;> simp }

/-- The connection is compatible with the Hermitian product of spinors:
`e i ⟨ψ, φ⟩ = ⟨∇_{e i} ψ, φ⟩ + ⟨ψ, ∇_{e i} φ⟩`, where the Hermitian product at `y` is the one of
the complex structure of the direction of `u` at `y`. -/
theorem frameDeriv_spinorInner (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (hu : ∀ y, u y ≠ 0) (x : M)
    (hn : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x) (a : Fin 3 → ℝ)
    (ψ φ : M → ℍ[ℝ]) (hψ : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) ψ x)
    (hφ : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) φ x) (i : Fin 3) :
    frameDeriv e i (fun y => spinorInner (direction he u y) (ψ y) (φ y)) x =
      spinorInner (direction he u x)
          (spinorDeriv he u x a (ψ x) (fun j => frameDeriv e j ψ x) i) (φ x)
        + spinorInner (direction he u x) (ψ x)
          (spinorDeriv he u x a (φ x) (fun j => frameDeriv e j φ x) i) := by
  set L₁ : ℍ[ℝ] →L[ℝ] ℂ := Complex.ofRealCLM.comp reL with hL₁
  set L₂ : ℍ[ℝ] →L[ℝ] ℂ := reL.smulRight Complex.I with hL₂
  have hF : (fun y => spinorInner (direction he u y) (ψ y) (φ y)) =
      fun y => L₁ (ψ y * star (φ y)) + L₂ (ψ y * (imQ (direction he u y) * star (φ y))) := by
    funext y
    apply Complex.ext
    · simp [spinorInner, hL₁, hL₂, reL_apply]
    · simp [spinorInner, spinorSMul, hL₁, hL₂, reL_apply, re_imQ, imI_imQ, imJ_imQ, imK_imQ]
      ring
  have hsφ : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => star (φ y)) x :=
    starQL.mdifferentiableAt.comp x hφ
  have hN : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => imQ (direction he u y)) x :=
    imQL.mdifferentiableAt.comp x hn
  have dstar : frameDeriv e i (fun y => star (φ y)) x = star (frameDeriv e i φ x) :=
    frameDeriv_clm_comp e i starQL hφ
  have hP : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => ψ y * star (φ y)) x := hψ.mul hsφ
  have hNs : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => imQ (direction he u y) * star (φ y)) x :=
    hN.mul hsφ
  have hQ : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ])
      (fun y => ψ y * (imQ (direction he u y) * star (φ y))) x := hψ.mul hNs
  have hP' : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => L₁ (ψ y * star (φ y))) x :=
    L₁.mdifferentiableAt.comp x hP
  have hQ' : MDifferentiableAt I 𝓘(ℝ, ℂ)
      (fun y => L₂ (ψ y * (imQ (direction he u y) * star (φ y)))) x :=
    L₂.mdifferentiableAt.comp x hQ
  rw [hF, frameDeriv_add e i hP' hQ',
    frameDeriv_clm_comp e i L₁ hP, frameDeriv_clm_comp e i L₂ hQ, frameDeriv_mul e i hψ hsφ,
    frameDeriv_mul e i hψ hNs, frameDeriv_mul e i hN hsφ, dstar]
  have h1 := direction_dotProduct_self he u x (hu x)
  obtain ⟨w, hw⟩ : ∃ w, frameDeriv e i (direction he u) x = crossProduct (direction he u x) w :=
    ⟨_, eq_crossProduct_of_dotProduct_eq_zero _ _ h1 (direction_dotProduct_frameDeriv he u hu x i)⟩
  simp only [spinorDeriv, frameDeriv_imQ_direction, hw]
  have hΓ := re_spinCoeff he i x
  generalize spinCoeff he i x = Γ at hΓ ⊢
  generalize direction he u x = n at h1 ⊢
  generalize frameDeriv e i ψ x = dψ
  generalize frameDeriv e i φ x = dφ
  generalize ψ x = ψ
  generalize φ x = φ
  have hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simp only [dotProduct, Fin.sum_univ_three] at h1
    rw [← h1]
    ring
  apply Complex.ext
  · simp [spinorInner, spinorSMul, hL₁, hL₂, reL_apply, re_imQ, imI_imQ, imJ_imQ, imK_imQ,
      crossProduct, hΓ]
    ring
  · simp [spinorInner, spinorSMul, hL₁, hL₂, reL_apply, re_imQ, imI_imQ, imJ_imQ, imK_imQ,
      crossProduct, hΓ]
    linear_combination (-ψ.re * φ.imI * n 1 * w 2 + ψ.re * φ.imI * n 2 * w 1 + ψ.re * φ.imJ * n 0 *
      w 2 - ψ.re * φ.imJ * n 2 * w 0 - ψ.re * φ.imK * n 0 * w 1 + ψ.re * φ.imK * n 1 * w 0 + ψ.imI *
      φ.re * n 1 * w 2 - ψ.imI * φ.re * n 2 * w 1 + ψ.imI * φ.imJ * n 0 * w 1 - ψ.imI * φ.imJ * n 1
      * w 0 + ψ.imI * φ.imK * n 0 * w 2 - ψ.imI * φ.imK * n 2 * w 0 - ψ.imJ * φ.re * n 0 * w 2 +
      ψ.imJ * φ.re * n 2 * w 0 - ψ.imJ * φ.imI * n 0 * w 1 + ψ.imJ * φ.imI * n 1 * w 0 + ψ.imJ *
      φ.imK * n 1 * w 2 - ψ.imJ * φ.imK * n 2 * w 1 + ψ.imK * φ.re * n 0 * w 1 - ψ.imK * φ.re * n 1
      * w 0 - ψ.imK * φ.imI * n 0 * w 2 + ψ.imK * φ.imI * n 2 * w 0 - ψ.imK * φ.imJ * n 1 * w 2 +
      ψ.imK * φ.imJ * n 2 * w 1) * hn

end Connection

section DiracOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- Lemma (D, 3.10) of the source: `D_{A + i b} = D_A + (1/2) c(i b)`, where `c(i b) ψ` is
the complex number `i` times Clifford multiplication by the vector `b`. -/
theorem dirac_add_oneForm (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (x : M) (a b : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) :
    dirac he u x (a + b) ψ dψ = dirac he u x a ψ dψ
      + (1 / 2 : ℝ) • spinorSMul (direction he u x) Complex.I (clifford b ψ) := by
  simp only [dirac, Fin.sum_univ_three, spinorDeriv_add_oneForm]
  generalize spinorDeriv he u x a ψ dψ 0 = s0
  generalize spinorDeriv he u x a ψ dψ 1 = s1
  generalize spinorDeriv he u x a ψ dψ 2 = s2
  generalize direction he u x = n
  ext <;> simp [clifford, spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ] <;> ring

/-- The symbol of the Dirac operator is Clifford multiplication: for a real function `f` with
derivatives `df` along the frame, `D (f ψ) = c(df) ψ + f D ψ`.  With the Clifford relation
`c(ξ) c(ξ) = -|ξ|²` the square of the Dirac operator is a generalised Laplacian. -/
theorem dirac_leibniz (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (x : M) (a : Fin 3 → ℝ) (f : ℝ) (df : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) :
    dirac he u x a (f • ψ) (fun j => df j • ψ + f • dψ j) =
      clifford df ψ + f • dirac he u x a ψ dψ := by
  simp only [dirac, Fin.sum_univ_three, spinorDeriv_leibniz]
  generalize spinorDeriv he u x a ψ dψ 0 = s0
  generalize spinorDeriv he u x a ψ dψ 1 = s1
  generalize spinorDeriv he u x a ψ dψ 2 = s2
  ext <;> simp [clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ] <;> ring

/-- The Dirac operator is complex linear: `D (z ψ) = z D ψ`, with the first-order jet of the
spinor `z ψ` as in `SeibergWitten.spinorDeriv_spinorSMul`. -/
theorem dirac_spinorSMul (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (hu : ∀ y, u y ≠ 0) (x : M) (a : Fin 3 → ℝ) (z : ℂ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) :
    dirac he u x a (spinorSMul (direction he u x) z ψ)
        (fun j => spinorSMul (direction he u x) z (dψ j)
          - z.im • (ψ * frameDeriv e j (fun y => imQ (direction he u y)) x)) =
      spinorSMul (direction he u x) z (dirac he u x a ψ dψ) := by
  simp only [dirac, spinorDeriv_spinorSMul he u hu]
  simp only [clifford, spinorSMul, Finset.sum_mul, mul_assoc]

/-- The Dirac operator in divergence form: the Levi-Civita part of the connection contributes
one half of the divergences of the frame fields, which makes the operator formally self-adjoint
for the volume of the frame, and one quarter of the totally antisymmetric part of the structure
functions. -/
theorem dirac_eq_divergence_form (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (a : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) :
    dirac he u x a ψ dψ =
      ∑ i, clifford (Pi.single i 1) (dψ i
          + (1 / 2 : ℝ) • spinorSMul (direction he u x) (Complex.I * (a i : ℂ)) ψ
          - (1 / 2 : ℝ) • (ψ * frameDeriv e i (fun y => imQ (direction he u y)) x *
              imQ (direction he u x)))
        + (1 / 2 : ℝ) • ∑ i, frameDivergence he i x • clifford (Pi.single i 1) ψ
        - ((structureFunction he 0 1 2 x + structureFunction he 1 2 0 x
            + structureFunction he 2 0 1 x) / 4) • ψ := by
  have hc : ∀ i j k, structureFunction he i j k x = -structureFunction he j i k x :=
    fun i j k => structureFunction_antisymm he i j k x
  have h0 : ∀ i k, structureFunction he i i k x = 0 := fun i k => structureFunction_self he i k x
  simp only [dirac, spinorDeriv, Fin.sum_univ_three, frameDivergence]
  generalize frameDeriv e 0 (fun y => imQ (direction he u y)) x = D0
  generalize frameDeriv e 1 (fun y => imQ (direction he u y)) x = D1
  generalize frameDeriv e 2 (fun y => imQ (direction he u y)) x = D2
  generalize direction he u x = n
  ext <;> simp [clifford, spinorSMul, re_spinCoeff, imI_spinCoeff, imJ_spinCoeff, imK_spinCoeff,
    frameLeviCivitaCoeff, re_imQ, imI_imQ, imJ_imQ, imK_imQ, h0, hc 1 0, hc 2 0, hc 2 1] <;> ring

end DiracOperator

section Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The curvature is antisymmetric in the two frame fields, as a two-form has to be. -/
theorem curvature_antisymm (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (x : M) (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    curvature he u x a da i j = -curvature he u x a da j i := by
  have hc : ∑ k, structureFunction he i j k x * a k =
      -∑ k, structureFunction he j i k x * a k := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [structureFunction_antisymm he i j k x]; ring
  simp only [curvature, hc]
  rw [← cross_anticomm (frameDeriv e i (direction he u) x), dotProduct_neg]
  ring

/-- The curvature of `A + i b` is the curvature of `A` plus `i` times the exterior derivative
of `b`, which on the frame fields is `e i (b j) - e j (b i) - b ([e i, e j])`. -/
theorem curvature_add_oneForm (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (a b : Fin 3 → ℝ) (da db : Fin 3 → Fin 3 → ℝ)
    (i j : Fin 3) :
    curvature he u x (a + b) (da + db) i j = curvature he u x a da i j
      + (db i j - db j i - ∑ k, structureFunction he i j k x * b k) := by
  simp only [curvature, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- Gauge invariance: a closed one-form `b`, such as `2 γ⁻¹ dγ / i` for a gauge transformation
`γ`, does not change the curvature. -/
theorem curvature_add_closed (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (a b : Fin 3 → ℝ) (da db : Fin 3 → Fin 3 → ℝ)
    (hb : ∀ i j, db i j - db j i = ∑ k, structureFunction he i j k x * b k) :
    curvature he u x (a + b) (da + db) = curvature he u x a da := by
  funext i j
  rw [curvature_add_oneForm, hb i j]
  ring

end Curvature

section Examples

/-- The direction of the third coordinate field is constant. -/
theorem direction_stdFrame_two :
    direction isLocalFrameOn_stdFrame (stdFrame 2) = fun _ => Pi.single 2 1 :=
  funext fun x => direction_frame isLocalFrameOn_stdFrame 2 x

/-- A value: the direction of minus the third coordinate field is minus the third basis
vector. -/
theorem direction_neg_stdFrame_two (x : Fin 3 → ℝ) :
    direction isLocalFrameOn_stdFrame (fun y => -stdFrame 2 y) x = -Pi.single 2 1 := by
  rw [direction_neg, direction_frame]

/-- The direction of the third field of the frame `∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)` is
constant. -/
theorem direction_expFrame_two :
    direction isLocalFrameOn_expFrame (expFrame 2) = fun _ => Pi.single 2 1 :=
  funext fun x => direction_frame isLocalFrameOn_expFrame 2 x

/-- The spin connection of the coordinate frame of flat space vanishes. -/
theorem spinCoeff_stdFrame (i : Fin 3) (x : Fin 3 → ℝ) :
    spinCoeff isLocalFrameOn_stdFrame i x = 0 := by
  ext <;> simp [re_spinCoeff, imI_spinCoeff, imJ_spinCoeff, imK_spinCoeff,
    frameLeviCivitaCoeff_stdFrame]

/-- The spin connection of the frame `∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)` along its second
field is minus the third imaginary unit: `(1/2) g (∇_{e 1} e 0, e 1) c(e 0) c(e 1)` with
`g (∇_{e 1} e 0, e 1) = -1`. -/
theorem spinCoeff_expFrame_one (x : Fin 3 → ℝ) :
    spinCoeff isLocalFrameOn_expFrame 1 x = -imQ (Pi.single 2 1) := by
  ext <;> simp [re_spinCoeff, imI_spinCoeff, imJ_spinCoeff, imK_spinCoeff, re_imQ, imI_imQ,
    imJ_imQ, imK_imQ, frameLeviCivitaCoeff, structureFunction_expFrame]
  norm_num

/-- The frame is parallel along its first and third field, where the spin connection vanishes. -/
theorem spinCoeff_expFrame_of_ne_one (i : Fin 3) (hi : i ≠ 1) (x : Fin 3 → ℝ) :
    spinCoeff isLocalFrameOn_expFrame i x = 0 := by
  ext <;> simp [re_spinCoeff, imI_spinCoeff, imJ_spinCoeff, imK_spinCoeff,
    frameLeviCivitaCoeff_expFrame_of_ne_one _ _ _ hi]

/-- On flat space, with the spin-c structure of a coordinate field, the connection of the gauge
field `A₀ + i a` is `d + (1/2) i a`. -/
theorem spinorDeriv_stdFrame (x : Fin 3 → ℝ) (a : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ])
    (i : Fin 3) :
    spinorDeriv isLocalFrameOn_stdFrame (stdFrame 2) x a ψ dψ i =
      dψ i + (1 / 2 : ℝ) • spinorSMul (Pi.single 2 1) (Complex.I * (a i : ℂ)) ψ := by
  rw [spinorDeriv_eq_clifford, direction_stdFrame_two, frameDeriv_const]
  simp [frameLeviCivitaCoeff_stdFrame]

/-- The Dirac operator of flat space for the base gauge field is the classical one,
`i ∂ψ/∂(x 0) + j ∂ψ/∂(x 1) + k ∂ψ/∂(x 2)` on quaternion valued functions. -/
theorem dirac_stdFrame (x : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) :
    dirac isLocalFrameOn_stdFrame (stdFrame 2) x 0 ψ dψ =
      ∑ i, imQ (Pi.single i 1) * dψ i := by
  simp only [dirac, spinorDeriv_stdFrame, clifford]
  simp [spinorSMul]

/-- Constant spinors are harmonic on flat space. -/
theorem dirac_stdFrame_const (x : Fin 3 → ℝ) (ψ : ℍ[ℝ]) :
    dirac isLocalFrameOn_stdFrame (stdFrame 2) x 0 ψ 0 = 0 := by
  simp [dirac_stdFrame]

/-- A spinor which is not harmonic: the Dirac operator of flat space takes the real function
`x 0`, whose derivatives along the frame are `1, 0, 0`, to the first imaginary unit. -/
theorem dirac_stdFrame_coordinate (x : Fin 3 → ℝ) :
    dirac isLocalFrameOn_stdFrame (stdFrame 2) x 0 (x 0 : ℍ[ℝ]) (fun j => if j = 0 then 1 else 0) =
      imQ (Pi.single 0 1) := by
  rw [dirac_stdFrame, Fin.sum_univ_three]
  simp

/-- The Dirac operator of the frame `∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)`, orthonormal for
the product of the hyperbolic plane with a line: the first-order part and one half of the
divergence `-1` of the first field. -/
theorem dirac_expFrame (x : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) :
    dirac isLocalFrameOn_expFrame (expFrame 2) x 0 ψ dψ =
      ∑ i, imQ (Pi.single i 1) * dψ i - (1 / 2 : ℝ) • (imQ (Pi.single 0 1) * ψ) := by
  simp only [dirac, spinorDeriv, Fin.sum_univ_three, direction_expFrame_two, frameDeriv_const,
    spinCoeff_expFrame_one, spinCoeff_expFrame_of_ne_one 0 (by decide),
    spinCoeff_expFrame_of_ne_one 2 (by decide), clifford]
  ext <;> simp [re_imQ, imI_imQ, imJ_imQ, imK_imQ] <;> ring

/-- On flat space with a constant direction the curvature of `A₀ + i a` is the exterior
derivative of `a`. -/
theorem curvature_stdFrame (x : Fin 3 → ℝ) (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ)
    (i j : Fin 3) :
    curvature isLocalFrameOn_stdFrame (stdFrame 2) x a da i j = da i j - da j i := by
  simp [curvature, direction_stdFrame_two, frameDeriv_const, structureFunction_stdFrame]

/-- A value: for the frame `∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)` the one-form `a` dual to the
second field, `exp (-x 0) d(x 1)`, has `(d a) (e 0, e 1) = -1`, which comes from the bracket
`[e 0, e 1] = e 1`. -/
theorem curvature_expFrame (x : Fin 3 → ℝ) :
    curvature isLocalFrameOn_expFrame (expFrame 2) x (Pi.single 1 1) 0 0 1 = -1 := by
  simp [curvature, direction_expFrame_two, frameDeriv_const, structureFunction_expFrame]

/-- A value for the frame `exp (x 1) ∂/∂(x 0), ∂/∂(x 1), ∂/∂(x 2)`, whose bracket
`[e 1, e 0] = e 0` has a component along the first field: the one-form `a` dual to the first
field has `(d a) (e 1, e 0) = -a ([e 1, e 0]) = -1`. -/
theorem curvature_expFrame' (x : Fin 3 → ℝ) :
    curvature isLocalFrameOn_expFrame' (expFrame' 2) x (Pi.single 0 1) 0 1 0 = -1 := by
  have hc : structureFunction isLocalFrameOn_expFrame' 1 0 0 x = 1 := by
    unfold structureFunction
    rw [mlieBracket_expFrame'_one_zero, isLocalFrameOn_expFrame'.coeff_self (mem_univ x)]
    simp
  have hd : direction isLocalFrameOn_expFrame' (expFrame' 2) = fun _ => Pi.single 2 1 :=
    funext fun y => direction_frame isLocalFrameOn_expFrame' 2 y
  simp [curvature, hd, frameDeriv_const, Fin.sum_univ_three, hc]

/-- The vector field `x 0 ∂/∂(x 0) + x 1 ∂/∂(x 1) + ∂/∂(x 2)` on `Fin 3 → ℝ`, which vanishes
nowhere and whose direction near the origin sweeps out a cap of the sphere. -/
noncomputable def tiltField (y : Fin 3 → ℝ) : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y :=
  (![y 0, y 1, 1] : Fin 3 → ℝ)

/-- The field `SeibergWitten.tiltField` vanishes nowhere. -/
theorem tiltField_ne_zero (y : Fin 3 → ℝ) : tiltField y ≠ 0 := by
  intro h
  have h2 : (![y 0, y 1, 1] : Fin 3 → ℝ) 2 = 0 := congrFun h 2
  simp at h2

/-- The direction of `SeibergWitten.tiltField` in the coordinate frame. -/
theorem direction_tiltField (y : Fin 3 → ℝ) :
    direction isLocalFrameOn_stdFrame tiltField y =
      (Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + 1))⁻¹ • ![y 0, y 1, 1] := by
  have hc : ∀ j, isLocalFrameOn_stdFrame.coeff j y (tiltField y) =
      (![y 0, y 1, 1] : Fin 3 → ℝ) j := fun j => coeff_stdFrame j y _
  simp only [direction, hc, Fin.sum_univ_three]
  congr 1
  simp

/-- The derivatives at the origin of the direction of `SeibergWitten.tiltField` along the
coordinate fields: the first two basis vectors and zero. -/
theorem frameDeriv_direction_tiltField (i : Fin 3) :
    frameDeriv stdFrame i (direction isLocalFrameOn_stdFrame tiltField) 0 =
      ![if i = 0 then 1 else 0, if i = 1 then 1 else 0, 0] := by
  have h0 : HasFDerivAt (fun y : Fin 3 → ℝ => y 0)
      (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 := hasFDerivAt_apply 0 0
  have h1 : HasFDerivAt (fun y : Fin 3 → ℝ => y 1)
      (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 := hasFDerivAt_apply 1 0
  have hq : HasFDerivAt (fun y : Fin 3 → ℝ => y 0 ^ 2 + y 1 ^ 2 + 1)
      (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 := by
    have h2 := ((h0.pow 2).add (h1.pow 2)).add_const 1
    have hz : ((2 • (0 : Fin 3 → ℝ) 0 ^ (2 - 1)) • (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ]
      ℝ)
        + (2 • (0 : Fin 3 → ℝ) 1 ^ (2 - 1)) • (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ)) =
          0 := by
      simp
    rw [hz] at h2
    exact h2
  have hs : HasDerivAt (fun t : ℝ => (Real.sqrt t)⁻¹) (-(1 / (2 * √(1 : ℝ))) / √(1 : ℝ) ^ 2)
      ((0 : Fin 3 → ℝ) 0 ^ 2 + (0 : Fin 3 → ℝ) 1 ^ 2 + 1) := by
    have h := HasDerivAt.inv (Real.hasDerivAt_sqrt (one_ne_zero : (1 : ℝ) ≠ 0)) (by simp)
    have h1 : ((0 : Fin 3 → ℝ) 0 ^ 2 + (0 : Fin 3 → ℝ) 1 ^ 2 + 1 : ℝ) = 1 := by simp
    rw [h1]
    exact h
  have hφ : HasFDerivAt (fun y : Fin 3 → ℝ => (Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + 1))⁻¹)
      (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 := by
    have h := hs.comp_hasFDerivAt (0 : Fin 3 → ℝ) hq
    rw [smul_zero] at h
    exact h
  have hv := ((h0.smul_const (Pi.single 0 1 : Fin 3 → ℝ)).add
    (h1.smul_const (Pi.single 1 1 : Fin 3 → ℝ))).add_const (Pi.single 2 1 : Fin 3 → ℝ)
  have hF := hφ.smul hv
  have hfun : direction isLocalFrameOn_stdFrame tiltField = fun y : Fin 3 → ℝ =>
      (Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + 1))⁻¹ •
        (y 0 • (Pi.single 0 1 : Fin 3 → ℝ) + y 1 • (Pi.single 1 1 : Fin 3 → ℝ)
          + (Pi.single 2 1 : Fin 3 → ℝ)) := by
    funext y
    rw [direction_tiltField]
    congr 1
    funext j
    fin_cases j <;> simp
  have hF' : HasFDerivAt (fun y : Fin 3 → ℝ => (Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + 1))⁻¹ •
      (y 0 • (Pi.single 0 1 : Fin 3 → ℝ) + y 1 • (Pi.single 1 1 : Fin 3 → ℝ)
        + (Pi.single 2 1 : Fin 3 → ℝ))) _ 0 := hF
  have key : ∀ w : Fin 3 → ℝ, fderiv ℝ (fun y : Fin 3 → ℝ =>
      (Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + 1))⁻¹ •
        (y 0 • (Pi.single 0 1 : Fin 3 → ℝ) + y 1 • (Pi.single 1 1 : Fin 3 → ℝ)
          + (Pi.single 2 1 : Fin 3 → ℝ))) 0 w = ![w 0, w 1, 0] := by
    intro w
    rw [hF'.fderiv]
    funext j
    fin_cases j <;> simp
  have hfd : frameDeriv stdFrame i (direction isLocalFrameOn_stdFrame tiltField) 0 =
      fderiv ℝ (fun y : Fin 3 → ℝ => (Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + 1))⁻¹ •
        (y 0 • (Pi.single 0 1 : Fin 3 → ℝ) + y 1 • (Pi.single 1 1 : Fin 3 → ℝ)
          + (Pi.single 2 1 : Fin 3 → ℝ))) 0 ((1 : ℝ) • (Pi.single i 1 : Fin 3 → ℝ)) := by
    rw [frameDeriv, mfderiv_eq_fderiv, hfun]
    rfl
  rw [hfd, key]
  funext j
  fin_cases i <;> fin_cases j <;> simp

/-- A value of the curvature of the base gauge field: at the origin, where the direction of
`SeibergWitten.tiltField` is the third basis vector and its derivatives along the first two
coordinate fields are the first two basis vectors, the curvature on `e 0, e 1` is minus the
area form of the unit sphere on these derivatives, that is `-1`. -/
theorem curvature_tiltField :
    curvature isLocalFrameOn_stdFrame tiltField 0 0 0 0 1 = -1 := by
  simp [curvature, structureFunction_stdFrame, frameDeriv_direction_tiltField,
    direction_tiltField, crossProduct]

end Examples

end SeibergWitten
