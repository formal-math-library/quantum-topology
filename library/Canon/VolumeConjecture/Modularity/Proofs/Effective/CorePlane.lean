/-
The core estimate on the plane of the lattice criterion.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.CoreTaylor

/-!
# The core estimate on a plane over the real parts

The estimate of `CoreTaylor` carried by `x = x₀ + B w` to the plane `x + i (v + A (x - x₀))`
through the saddle, over a translated ellipsoid, in the form used by the lattice criterion.

## Main definitions

* `VolumeConjecture.ModularityAux.planeMatrix`: the matrix `(1 + i A) B`.
* `VolumeConjecture.ModularityAux.planeEllipsoid`: the image of the ball.

## Main results

* `VolumeConjecture.ModularityAux.le_re_setIntegral_plane`: the estimate.
-/

noncomputable section

open MeasureTheory Finset Matrix VolumeConjecture.Expansion
open scoped Real

namespace VolumeConjecture.ModularityAux

variable {n : ℕ}

/-- The matrix of the plane `w ↦ B w + i A B w`. -/
def planeMatrix (A B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 + Complex.I • A.map Complex.ofReal) * B.map Complex.ofReal

/-- The image of the ball `|w|² ≤ R` under `w ↦ x₁ + B w`. -/
def planeEllipsoid (x₁ : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (R : ℝ) : Set (Fin n → ℝ) :=
  (fun w => x₁ + B *ᵥ w) '' {w | sqSum w ≤ R}

variable {x₁ : Fin n → ℝ} {B : Matrix (Fin n) (Fin n) ℝ} {R : ℝ}

theorem mem_planeEllipsoid_iff (hB : B.det ≠ 0) {x : Fin n → ℝ} :
    x ∈ planeEllipsoid x₁ B R ↔ sqSum (B⁻¹ *ᵥ (x - x₁)) ≤ R := by
  have hu := Ne.isUnit hB
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [add_sub_cancel_left, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mulVec]
  · intro h
    refine ⟨B⁻¹ *ᵥ (x - x₁), h, ?_⟩
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec, add_sub_cancel]

theorem isCompact_planeEllipsoid : IsCompact (planeEllipsoid x₁ B R) := by
  refine (Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const)
    ((Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := Real.sqrt R)).subset
      fun w hw => ?_)).image
        (continuous_const.add (Continuous.matrix_mulVec continuous_const continuous_id))
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg R)]
  exact fun i => Real.abs_le_sqrt
    ((single_le_sum (fun j _ => sq_nonneg (w j)) (mem_univ i)).trans hw)

theorem measurableSet_planeEllipsoid : MeasurableSet (planeEllipsoid x₁ B R) :=
  isCompact_planeEllipsoid.isClosed.measurableSet

/-- The point of the plane over `x₀ + B w`. -/
theorem complexPoint_add_planeVec (A : Matrix (Fin n) (Fin n) ℝ) (x₀ v w : Fin n → ℝ) :
    complexPoint (x₀ + B *ᵥ w) (v + A *ᵥ (B *ᵥ w)) =
      complexPoint x₀ v + planeVec (planeMatrix A B) w := by
  have h : planeVec (planeMatrix A B) w =
      fun i => ((B *ᵥ w) i : ℂ) + Complex.I * ((A *ᵥ (B *ᵥ w)) i : ℝ) := by
    funext i
    rw [planeVec, planeMatrix, ← Matrix.mulVec_mulVec]
    have e : B.map Complex.ofReal *ᵥ (fun a => (w a : ℂ)) = fun a => ((B *ᵥ w) a : ℂ) := by
      funext a; simp [Matrix.mulVec, dotProduct]
    rw [e, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    simp [Matrix.mulVec, dotProduct]
  rw [h]
  funext i
  simp [complexPoint_apply]
  ring

variable (D : DilogData n)

/-- **The core on the plane.** The saddle is `complexPoint x₀ v`; `ρ` is the real part of the
displacement of the summation variable. -/
theorem le_re_setIntegral_plane (hn : 0 < n) {x₀ v : Fin n → ℝ} (ρ : Fin n → ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) {N₀ : ℝ} (hN₀ : 32 ≤ N₀)
    (C : CoreBudget D.numTerms) (hC : C.Holds (complexPoint x₀ v) (planeMatrix A B) N₀)
    (hcrit : ∀ u, D.lineDeriv (complexPoint x₀ v) u = 0)
    (hform : ∀ w, sqSum w ≤ C.radiusSq →
      (D.potential (complexPoint (x₀ + B *ᵥ w) (v + A *ᵥ (B *ᵥ w)))).re ≤
        (D.potential (complexPoint x₀ v)).re - C.decay / 2 * sqSum w)
    {N : ℕ} (hN : N₀ ≤ N) :
    |B.det| * (1 - C.loss N₀) * Real.sqrt (2 * π / N) ^ n ≤
      (∫ x in planeEllipsoid (fun i => x₀ i - ρ i) B C.radiusSq, Complex.exp
        (D.exponent N (complexPoint (fun i => x i + ρ i) (v + A *ᵥ (x - fun i => x₀ i - ρ i))) -
          D.exponent N (complexPoint x₀ v))).re := by
  have h := le_re_setIntegral_exponent D hn hN₀ C hC hcrit
    (fun w hw => by rw [← complexPoint_add_planeVec]; exact hform w hw) hN
  rw [planeEllipsoid, setIntegral_image_mulVec hB _
    (isClosed_le (by fun_prop) continuous_const).measurableSet, Complex.smul_re, smul_eq_mul,
    mul_assoc]
  refine mul_le_mul_of_nonneg_left (h.trans_eq ?_) (abs_nonneg _)
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  have e : (fun i => ((fun i => x₀ i - ρ i) + B *ᵥ w) i + ρ i) = x₀ + B *ᵥ w := by
    funext i; simp; ring
  simp only [e, add_sub_cancel_left, complexPoint_add_planeVec]

end VolumeConjecture.ModularityAux

end
