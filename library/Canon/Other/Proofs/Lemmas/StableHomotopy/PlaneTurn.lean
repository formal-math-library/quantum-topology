import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Exponentials as limits of powers, and rotations of coordinate planes

A sequence with `mₙ (uₙ - 1) → X` has `uₙ ^ mₙ → exp X`; so the rotations of the plane of two
coordinates are the exponentials of the multiples of their generator.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open Filter Topology
open scoped Matrix Matrix.Norms.Operator

/-- Rescaled differences tend to the derivative. -/
theorem tendsto_smul_sub_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {D : E} (h : HasDerivAt f D 0) {α : Type*} {l : Filter α} {c : α → ℝ}
    (hc : Tendsto c l atTop) : Tendsto (fun n => c n • (f (c n)⁻¹ - f 0)) l (𝓝 D) := by
  have h' := (hasDerivAt_iff_tendsto_slope_zero.1 h).comp
    ((tendsto_inv_atTop_nhdsGT_zero.comp hc).mono_right
      (nhdsWithin_mono 0 fun _ hx => ne_of_gt hx))
  simpa [Function.comp_def] using h'

section Power

variable {A : Type*} [NormedRing A]

private theorem norm_pow_sub_pow_le {M : ℝ} (hM : 1 ≤ M) {a b : A} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M)
    (k : ℕ) : ‖a ^ k - b ^ k‖ ≤ k * M ^ k * ‖a - b‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : ‖(a - b) * b ^ k‖ ≤ M ^ (k + 1) * ‖a - b‖ := by
      rcases k.eq_zero_or_pos with rfl | hk
      · simpa using le_mul_of_one_le_left (norm_nonneg (a - b)) hM
      · calc ‖(a - b) * b ^ k‖ ≤ ‖a - b‖ * ‖b ^ k‖ := norm_mul_le _ _
          _ ≤ ‖a - b‖ * M ^ k := mul_le_mul_of_nonneg_left
              ((norm_pow_le' b hk).trans (pow_le_pow_left₀ (norm_nonneg b) hb k)) (norm_nonneg _)
          _ ≤ M ^ (k + 1) * ‖a - b‖ := by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM k.le_succ) (norm_nonneg _)
    calc ‖a ^ (k + 1) - b ^ (k + 1)‖ = ‖a * (a ^ k - b ^ k) + (a - b) * b ^ k‖ := by
          congr 1; rw [pow_succ' a, pow_succ' b]; noncomm_ring
      _ ≤ M * (k * M ^ k * ‖a - b‖) + M ^ (k + 1) * ‖a - b‖ := (norm_add_le _ _).trans
          (add_le_add ((norm_mul_le _ _).trans
            (mul_le_mul ha ih (norm_nonneg _) (by linarith))) h2)
      _ = (k + 1 : ℕ) * M ^ (k + 1) * ‖a - b‖ := by push_cast; ring

variable [NormedAlgebra ℝ A] [CompleteSpace A]

/-- If `m n • (u n - 1)` tends to `X`, then `u n ^ m n` tends to the exponential of `X`. -/
theorem tendsto_pow_exp (h1 : ‖(1 : A)‖ ≤ 1) {u : ℕ → A} {m : ℕ → ℕ} {X : A}
    (hm : Tendsto m atTop atTop) (h : Tendsto (fun n => (m n : ℝ) • (u n - 1)) atTop (𝓝 X)) :
    Tendsto (fun n => u n ^ m n) atTop (𝓝 (NormedSpace.exp X)) := by
  let v : ℕ → A := fun n => NormedSpace.exp ((m n : ℝ)⁻¹ • X)
  have hv : Tendsto (fun n => (m n : ℝ) • (v n - 1)) atTop (𝓝 X) := by
    have := tendsto_smul_sub_of_hasDerivAt (hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ))
      (tendsto_natCast_atTop_atTop.comp hm)
    simpa [Function.comp_def, v] using this
  set C : ℝ := ‖X‖ + 1
  have hC : 0 ≤ C := by positivity
  have key : ∀ᶠ n in atTop, ‖u n ^ m n - NormedSpace.exp X‖ ≤
      Real.exp C * ‖(m n : ℝ) • (u n - 1) - (m n : ℝ) • (v n - 1)‖ := by
    filter_upwards [hm.eventually (eventually_ge_atTop 1),
      h.norm.eventually (eventually_le_nhds (by linarith : ‖X‖ < C)),
      hv.norm.eventually (eventually_le_nhds (by linarith : ‖X‖ < C))] with n hn hu hv'
    have hn' : (0 : ℝ) < m n := by exact_mod_cast hn
    have hb : ∀ w : A, ‖(m n : ℝ) • (w - 1)‖ ≤ C → ‖w‖ ≤ Real.exp (C / m n) := fun w hw => by
      rw [norm_smul, Real.norm_of_nonneg hn'.le, ← le_div_iff₀' hn'] at hw
      calc ‖w‖ ≤ ‖(1 : A)‖ + ‖w - 1‖ := by
            simpa using norm_add_le (1 : A) (w - 1)
        _ ≤ C / m n + 1 := by linarith
        _ ≤ Real.exp (C / m n) := Real.add_one_le_exp _
    have hpow : v n ^ m n = NormedSpace.exp X := by
      let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
      simp only [v]
      rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ hn'.ne', one_smul]
    rw [← hpow, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg hn'.le]
    refine (norm_pow_sub_pow_le (Real.one_le_exp (by positivity)) (hb _ hu) (hb _ hv') (m n)).trans
      (le_of_eq ?_)
    rw [← Real.exp_nat_mul, mul_div_cancel₀ C hn'.ne']
    ring
  have h0 := ((h.sub hv).norm.const_mul (Real.exp C))
  simp only [sub_self, norm_zero, mul_zero] at h0
  exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' key h0)

end Power

variable {l : ℕ}

theorem norm_one_le : ‖(1 : Matrix (Fin l) (Fin l) ℝ)‖ ≤ 1 := by
  rcases isEmpty_or_nonempty (Fin l) with h | h
  · simp [Subsingleton.elim (1 : Matrix (Fin l) (Fin l) ℝ) 0]
  · exact norm_one.le

/-- The coordinate vector of `i`. -/
abbrev basisVector (i : Fin l) : Fin l → ℝ := Pi.single i 1

/-- The generator of the rotations taking the coordinate `i` towards `j`. -/
def planeGenerator (i j : Fin l) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.vecMulVec (basisVector j) (basisVector i) -
    Matrix.vecMulVec (basisVector i) (basisVector j)

theorem planeGenerator_swap (i j : Fin l) : planeGenerator j i = -planeGenerator i j :=
  (neg_sub _ _).symm

/-- Transporting a generator by an orthogonal matrix moving its two coordinates to coordinates,
up to signs. -/
theorem conj_planeGenerator {A : Matrix (Fin l) (Fin l) ℝ} {i j i' j' : Fin l} {a b : ℝ}
    (hi : A *ᵥ basisVector i = a • basisVector i') (hj : A *ᵥ basisVector j = b • basisVector j') :
    A * planeGenerator i j * Aᵀ = (a * b) • planeGenerator i' j' := by
  simp only [planeGenerator, mul_sub, sub_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.vecMul_transpose, hi, hj, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_mul_assoc,
    smul_smul, smul_sub, mul_comm b a]

/-- The rotation by the angle `θ` in the plane of the coordinates `i` and `j`. -/
def planeTurn (i j : Fin l) (θ : ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  1 + (Real.cos θ - 1) • (Matrix.vecMulVec (basisVector i) (basisVector i) +
    Matrix.vecMulVec (basisVector j) (basisVector j)) + Real.sin θ • planeGenerator i j

theorem planeTurn_zero (i j : Fin l) : planeTurn i j 0 = 1 := by simp [planeTurn]

variable {i j : Fin l}

theorem planeTurn_mulVec_left (h : i ≠ j) (θ : ℝ) :
    planeTurn i j θ *ᵥ basisVector i =
      Real.cos θ • basisVector i + Real.sin θ • basisVector j := by
  funext r
  simp only [planeTurn, planeGenerator, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
    Matrix.col_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.vecMulVec_apply, Matrix.one_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : r = i
  · subst hi; simp [h]
  · by_cases hj : r = j
    · subst hj; simp [h, h.symm]
    · simp [hi, hj]

theorem planeTurn_mulVec_right (h : i ≠ j) (θ : ℝ) :
    planeTurn i j θ *ᵥ basisVector j =
      -Real.sin θ • basisVector i + Real.cos θ • basisVector j := by
  funext r
  simp only [planeTurn, planeGenerator, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
    Matrix.col_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.vecMulVec_apply, Matrix.one_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : r = i
  · subst hi; simp [h, h.symm]
  · by_cases hj : r = j
    · subst hj; simp [h.symm]
    · simp [hi, hj]

theorem planeTurn_mulVec_of_ne {k : Fin l} (hi : k ≠ i) (hj : k ≠ j) (θ : ℝ) :
    planeTurn i j θ *ᵥ basisVector k = basisVector k := by
  funext r
  simp [planeTurn, planeGenerator, Matrix.vecMulVec_apply, Matrix.one_apply, hi, hj,
    Pi.single_apply]

theorem planeTurn_mul (h : i ≠ j) (s t : ℝ) :
    planeTurn i j s * planeTurn i j t = planeTurn i j (s + t) := by
  refine Matrix.ext_of_mulVec_single fun k => ?_
  rw [← Matrix.mulVec_mulVec]
  by_cases hi : k = i
  · subst hi
    rw [planeTurn_mulVec_left h, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      planeTurn_mulVec_left h, planeTurn_mulVec_right h, planeTurn_mulVec_left h, Real.cos_add,
      Real.sin_add]
    module
  · by_cases hj : k = j
    · subst hj
      rw [planeTurn_mulVec_right h, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        planeTurn_mulVec_left h, planeTurn_mulVec_right h, planeTurn_mulVec_right h, Real.cos_add,
        Real.sin_add]
      module
    · simp only [planeTurn_mulVec_of_ne hi hj]

theorem transpose_planeTurn (i j : Fin l) (θ : ℝ) :
    (planeTurn i j θ)ᵀ = planeTurn i j (-θ) := by
  simp [planeTurn, planeGenerator, Matrix.transpose_vecMulVec, add_comm, sub_eq_add_neg]

theorem planeTurn_pow (h : i ≠ j) (θ : ℝ) (n : ℕ) :
    planeTurn i j θ ^ n = planeTurn i j (n * θ) := by
  induction n with
  | zero => simp [planeTurn_zero]
  | succ n ih => rw [pow_succ, ih, planeTurn_mul h]; congr 1; push_cast; ring

theorem planeTurn_mem (h : i ≠ j) (θ : ℝ) :
    planeTurn i j θ ∈ Matrix.orthogonalGroup (Fin l) ℝ :=
  (Matrix.mem_orthogonalGroup_iff (Fin l) ℝ).2 (by
    rw [transpose_planeTurn, planeTurn_mul h, add_neg_cancel, planeTurn_zero])

theorem det_planeTurn (h : i ≠ j) (θ : ℝ) : (planeTurn i j θ).det = 1 := by
  have h1 : (planeTurn i j θ).det * (planeTurn i j θ).det = 1 := by
    have := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin l) ℝ).1 (planeTurn_mem h θ))
    simpa [Matrix.det_mul] using this
  have h2 : 0 ≤ (planeTurn i j θ).det := by
    rw [← add_halves θ, ← planeTurn_mul h, Matrix.det_mul]
    exact mul_self_nonneg _
  nlinarith

/-- A rotation of a coordinate plane is the exponential of its generator. -/
theorem exp_smul_planeGenerator (h : i ≠ j) (θ : ℝ) :
    NormedSpace.exp (θ • planeGenerator i j) = planeTurn i j θ := by
  have hd : HasDerivAt (fun t => planeTurn i j (t * θ)) (θ • planeGenerator i j) 0 := by
    have hc := ((hasDerivAt_mul_const θ).cos (x := (0 : ℝ))).sub_const (1 : ℝ)
    have hs := (hasDerivAt_mul_const θ).sin (x := (0 : ℝ))
    have := ((hc.smul_const (Matrix.vecMulVec (basisVector i) (basisVector i) +
      Matrix.vecMulVec (basisVector j) (basisVector j))).const_add 1).add
      (hs.smul_const (planeGenerator i j))
    simp only [zero_mul, Real.sin_zero, neg_zero, Real.cos_zero, zero_smul, one_mul,
      zero_add] at this
    exact this
  have hlim : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) •
      (planeTurn i j (((n + 1 : ℕ) : ℝ)⁻¹ * θ) - 1)) atTop (𝓝 (θ • planeGenerator i j)) := by
    have := tendsto_smul_sub_of_hasDerivAt hd
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simp only [Function.comp_def, zero_mul, planeTurn_zero] at this
    exact this
  refine tendsto_nhds_unique (tendsto_pow_exp norm_one_le (tendsto_add_atTop_nat 1) hlim) ?_
  refine tendsto_const_nhds.congr fun n => ?_
  rw [planeTurn_pow h, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 n.succ_ne_zero), one_mul]

end StableHomotopy

end Canon

end
