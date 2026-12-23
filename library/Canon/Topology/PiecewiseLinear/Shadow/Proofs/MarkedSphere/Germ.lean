/-
Linear germs at a marked point of the plane.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Moves
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Linear germs at a marked point of the plane

A linear map of the plane with positive determinant is, near the origin, the end of an isotopy of
a square which fixes the origin and the outside.  Such a map is a product of transvections and of a
stretching of one coordinate, and these are powers of maps near the identity, which are cut off.

## Main definitions and results

* `Canon.MarkedSphere.IsGermMove`: a linear germ realised by an isotopy.
* `Canon.MarkedSphere.isGermMove_of_det_pos`: positive determinant suffices.
* `Canon.MarkedSphere.exists_carry`: the origin carried along a short path.
-/

noncomputable section

open Set Topology Metric Filter Matrix

namespace Canon.MarkedSphere

/-- In every square the germ of the matrix at the origin is the end of an isotopy fixing the origin
and the outside. -/
def IsGermMove (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ f, IsotopicToId (closedBall (0 : Fin 2 → ℝ) R) ({0} ∪ {x | R ≤ ‖x‖}) f ∧
    ∀ᶠ x in 𝓝 0, f x = M *ᵥ x

namespace IsGermMove

variable {M N : Matrix (Fin 2) (Fin 2) ℝ}

/-- The unit matrix. -/
theorem one : IsGermMove 1 := fun _ _ ↦
  ⟨id, .refl _ _, .of_forall fun x ↦ (Matrix.one_mulVec x).symm⟩

/-- Products. -/
theorem mul (hM : IsGermMove M) (hN : IsGermMove N) : IsGermMove (M * N) := fun R hR ↦ by
  obtain ⟨f, hf, hfM⟩ := hM R hR
  obtain ⟨g, hg, hgN⟩ := hN R hR
  refine ⟨f ∘ g, hf.comp hg, ?_⟩
  have h : Tendsto (fun x ↦ N *ᵥ x) (𝓝 0) (𝓝 0) :=
    (continuous_const.matrix_mulVec continuous_id).tendsto' 0 0 (mulVec_zero N)
  filter_upwards [hgN, h.eventually hfM] with x hx hx'
  rw [Function.comp_apply, hx, hx', mulVec_mulVec]

/-- Powers. -/
theorem pow (hM : IsGermMove M) : ∀ k : ℕ, IsGermMove (M ^ k)
  | 0 => by simpa using one
  | k + 1 => by rw [pow_succ]; exact (pow hM k).mul hM

/-- A matrix near the unit matrix. -/
theorem of_norm_sub_le (hM : ∀ x, ‖M *ᵥ x - x‖ ≤ 1 / 4 * ‖x‖) : IsGermMove M := fun R hR ↦ by
  set S := closedBall (0 : Fin 2 → ℝ) R
  set N : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ := M.mulVecLin - LinearMap.id
  have hN : ∀ x, N x = M *ᵥ x - x := fun x ↦ rfl
  set ψ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ clamp (tent (1 / 4) (R / 4) 0 x) (N x)
  have hid : IsPiecewiseAffineOn (fun x : Fin 2 → ℝ ↦ x) S :=
    isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ _) _
  refine ⟨fun x ↦ x + ψ x, isotopicToId_add (affineOn_clamp
    (affineOn_tent _ _ (Ends.isPiecewiseAffineOn_const 0 _) hid)
    (isPiecewiseAffineOn_continuousAffineMap N.toContinuousLinearMap.toContinuousAffineMap _))
    (fun x y ↦ ?_) (fun x hx ↦ ?_) ?_, ?_⟩
  · refine (norm_clamp_sub_le _ _ _ _).trans (max_le (abs_tent_sub_le (by norm_num) _ 0 x y) ?_)
    rw [← map_sub, hN]
    exact hM _
  · simp only [ψ]
    rw [tent_eq_zero (by rw [sub_zero]; linarith), clamp_zero]
  · rintro _ rfl
    simp only [ψ, map_zero]
    exact clamp_zero_right (tent_nonneg _ _ _ _)
  · filter_upwards [ball_mem_nhds (0 : Fin 2 → ℝ) (half_pos hR)] with x hx
    rw [mem_ball_zero_iff] at hx
    simp only [ψ]
    rw [clamp_eq_self, hN, add_sub_cancel]
    have := le_tent (1 / 4) (R / 4) 0 x
    rw [sub_zero] at this
    linarith [hN x ▸ hM x]

/-- A transvection. -/
theorem transvection {i j : Fin 2} (hij : i ≠ j) (c : ℝ) :
    IsGermMove (Matrix.transvection i j c) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (4 * |c| + 1)
  have hk0 : (0 : ℝ) < k := by linarith [abs_nonneg c]
  have hpow : ∀ l : ℕ,
      Matrix.transvection i j (c / k) ^ l = Matrix.transvection i j (l * (c / k)) := fun l ↦ by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ, ih, transvection_mul_transvection_same _ _ hij]
      push_cast
      ring_nf
  have hroot : IsGermMove (Matrix.transvection i j (c / k)) := of_norm_sub_le fun x ↦ by
    rw [Matrix.transvection, add_mulVec, one_mulVec, add_sub_cancel_left, single_mulVec]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_
    by_cases hl : l = i
    · subst hl
      rw [Function.update_self, norm_mul, Real.norm_eq_abs, abs_div, abs_of_pos hk0]
      exact mul_le_mul (by rw [div_le_iff₀ hk0]; linarith) (norm_le_pi_norm x j) (norm_nonneg _)
        (by norm_num)
    · rw [Function.update_of_ne hl, Pi.zero_apply, norm_zero]
      positivity
  simpa [hpow, mul_div_cancel₀ _ hk0.ne'] using hroot.pow k

/-- A stretching of the second coordinate. -/
theorem stretch {Δ : ℝ} (hΔ : 0 < Δ) : IsGermMove (Matrix.diagonal ![1, Δ]) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (8 * |Real.log Δ| + 1)
  have hk0 : (0 : ℝ) < k := by linarith [abs_nonneg (Real.log Δ)]
  set ρ := Real.exp (Real.log Δ / k)
  have hρ : |ρ - 1| ≤ 1 / 4 := by
    have h : |Real.log Δ / k| ≤ 1 / 8 := by
      rw [abs_div, abs_of_pos hk0, div_le_iff₀ hk0]
      linarith
    linarith [Real.abs_exp_sub_one_le (h.trans (by norm_num))]
  have hroot : IsGermMove (Matrix.diagonal ![1, ρ]) := of_norm_sub_le fun x ↦ by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_
    rw [Pi.sub_apply, mulVec_diagonal, ← sub_one_mul, norm_mul, Real.norm_eq_abs (_ - 1)]
    refine mul_le_mul ?_ (norm_le_pi_norm x l) (norm_nonneg _) (by norm_num)
    fin_cases l
    · simp
    · simpa using hρ
  have h := hroot.pow k
  rw [diagonal_pow] at h
  rwa [show (![1, ρ] ^ k : Fin 2 → ℝ) = ![1, Δ] from funext fun l ↦ by
    fin_cases l
    · simp
    · simp [ρ, ← Real.exp_nat_mul, mul_div_cancel₀ _ hk0.ne', Real.exp_log hΔ]] at h

end IsGermMove

/-- **Positive determinant.**  The germ of a matrix with positive determinant is a move. -/
theorem isGermMove_of_det_pos {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : 0 < M.det) :
    IsGermMove M := by
  have key : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A 1 0 ≠ 0 → 0 < A.det → IsGermMove A := by
    intro A hc hA
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hA' : A = transvection 0 1 ((A 0 0 - 1) / A 1 0) * transvection 1 0 (A 1 0) *
        transvection 0 1 ((A 1 1 / A.det - 1) / A 1 0) * Matrix.diagonal ![1, A.det] := by
      have hd : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := det_fin_two A
      have hD := hA.ne'
      generalize A.det = D at hd hD
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [transvection, mul_apply, Fin.sum_univ_two, single_apply, diagonal_apply] <;>
        field_simp <;> first | ring1 | linear_combination hd
    rw [hA']
    exact (((IsGermMove.transvection h01 _).mul (IsGermMove.transvection h01.symm _)).mul
      (IsGermMove.transvection h01 _)).mul (IsGermMove.stretch hA)
  by_cases hc : M 1 0 = 0
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h1 : M * transvection (1 : Fin 2) 0 1 * transvection 1 0 (-1) = M := by
      rw [mul_assoc, transvection_mul_transvection_same _ _ h10, add_neg_cancel, transvection_zero,
        mul_one]
    rw [← h1]
    refine (key _ ?_ ?_).mul (IsGermMove.transvection h10 _)
    · rw [det_fin_two, hc, mul_zero, sub_zero] at hM
      simp [transvection, mul_apply, Fin.sum_univ_two, single_apply, hc]
      exact (mul_ne_zero_iff.1 hM.ne').2
    · rwa [det_mul, det_transvection_of_ne _ _ h10, mul_one]
  · exact key M hc hM

/-- **The origin carried along a short path.** -/
theorem exists_carry {γ : ℝ → Fin 2 → ℝ} {ρ R : ℝ} (hγ : IsPiecewiseAffineOn γ (Icc 0 1))
    (hγ0 : γ 0 = 0) (hsmall : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ ρ / 2) (hR : 8 * ρ ≤ R) :
    ∃ K, IsFamily (closedBall 0 R) K ∧ (∀ x, K (x, 0) = x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, R ≤ ‖x‖ → K (x, t) = x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖x‖ ≤ 4 * ρ → K (x, t) = x + γ t := by
  set S := closedBall (0 : Fin 2 → ℝ) R
  set ψ : (Fin 2 → ℝ) × ℝ → Fin 2 → ℝ := fun z ↦ clamp (tent (1 / 8) ρ 0 z.1) (γ z.2)
  have hfst : IsPiecewiseAffineOn (fun z : (Fin 2 → ℝ) × ℝ ↦ z.1) (S ×ˢ Icc (0 : ℝ) 1) :=
    isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ).toContinuousAffineMap _
  have hγz : IsPiecewiseAffineOn (fun z : (Fin 2 → ℝ) × ℝ ↦ γ z.2) (S ×ˢ Icc (0 : ℝ) 1) :=
    hγ.comp (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ).toContinuousAffineMap _) fun z hz ↦ hz.2
  have hψ0 : ∀ t, ∀ x, R ≤ ‖x‖ → ψ (x, t) = 0 := fun t x hx ↦ by
    simp only [ψ]
    rw [tent_eq_zero (by rw [sub_zero]; linarith), clamp_zero]
  refine ⟨fun z ↦ z.1 + ψ z, isFamily_add (k := 1 / 8) (by norm_num) (by norm_num)
    (affineOn_clamp (affineOn_tent _ _ (Ends.isPiecewiseAffineOn_const 0 _) hfst) hγz)
    (fun t _ x y ↦ ?_) (fun t _ ↦ hψ0 t), fun x ↦ ?_, fun t _ x hx ↦ ?_, fun t ht x hx ↦ ?_⟩
  · refine (norm_clamp_sub_le _ _ _ _).trans (max_le (abs_tent_sub_le (by norm_num) _ 0 x y) ?_)
    simp only [sub_self, norm_zero]
    positivity
  · simp [ψ, hγ0, clamp_zero_right (tent_nonneg _ _ _ _)]
  · simp only
    rw [hψ0 t x hx, add_zero]
  · simp only [ψ]
    rw [clamp_eq_self]
    have := le_tent (1 / 8) ρ 0 x
    rw [sub_zero] at this
    linarith [hsmall t ht]

end Canon.MarkedSphere
