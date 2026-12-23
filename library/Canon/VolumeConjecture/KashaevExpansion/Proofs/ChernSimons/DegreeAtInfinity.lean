/-
The Jacobian of an injective map of space that agrees with the identity at infinity up to
homotopy.
-/
import Canon.Other.Proofs.Lemmas.Topology.DegreeObstruction
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The degree at infinity

An injective continuous map of `ℝ³` whose third coordinate has at infinity the sign of the third
coordinate, and whose first two coordinates are at bounded distance from the coordinates on each
slab, is homotopic to the identity at infinity, so its Jacobian is positive where it is not zero.

## Main results

* `VolumeConjecture.Expansion.det_pos_of_injective`
* `VolumeConjecture.Expansion.det_pos_of_slab`
-/

noncomputable section

open Filter Topology Set Metric

namespace VolumeConjecture.Expansion

/-- An injective continuous map that can be joined to the identity at infinity by segments avoiding
its value at a point has positive Jacobian at that point, when it is not zero. -/
theorem det_pos_of_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : E → E} (hk : Continuous k) (hinj : Function.Injective k)
    (h0 : k 0 = 0) {L : E ≃L[ℝ] E} (hL : HasFDerivAt k (L : E →L[ℝ] E) 0)
    (hinf : ∀ᶠ y in cocompact E, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • k y + t • y ≠ 0) :
    0 < (L : E →L[ℝ] E).det := by
  obtain ⟨K, hK, hfar⟩ := Filter.hasBasis_cocompact.eventually_iff.1 hinf
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : E)
  have hc : (0 : ℝ) < ‖(L.symm : E →L[ℝ] E)‖ + 1 := by positivity
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.1
    ((hasFDerivAt_iff_isLittleO_nhds_zero.1 hL).def (inv_pos.2 (mul_pos two_pos hc)))
  let a : E → ℝ := fun y => projIcc (0 : ℝ) 1 zero_le_one (4 * ‖y‖ / r - 1)
  let b : E → ℝ := fun y => projIcc (0 : ℝ) 1 zero_le_one (‖y‖ - max R r)
  have ha : Continuous a := continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))
  have hb : Continuous b := continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))
  let G : E → E := fun y =>
    (1 - b y) • ((1 - a y) • L y + a y • k y) + b y • y
  have hzero : ∀ y, ‖y‖ ≤ max R r → b y = 0 := fun y hy => by
    simp only [b, projIcc_of_le_left _ (sub_nonpos.2 hy)]
  have hone : ∀ y, r / 2 ≤ ‖y‖ → a y = 1 := fun y hy => by
    simp only [a, projIcc_of_right_le _ (show (1 : ℝ) ≤ 4 * ‖y‖ / r - 1 by
      rw [le_sub_iff_add_le, le_div_iff₀ hr]; linarith)]
  refine Canon.det_pos_of_eventually_eq_id (G := G) (by fun_prop) ?_ ?_ fun y hy => ?_
  · filter_upwards [(isCompact_closedBall (0 : E) (max R r + 1)).compl_mem_cocompact] with y hy
    have hy' : max R r + 1 < ‖y‖ := by simpa using hy
    simp [G, b, projIcc_of_right_le zero_le_one (show (1 : ℝ) ≤ ‖y‖ - max R r by linarith)]
  · filter_upwards [Metric.ball_mem_nhds (0 : E) (show 0 < r / 4 by positivity)] with y hy
    have hy' : ‖y‖ < r / 4 := by simpa using hy
    have h1 : a y = 0 := by
      simp only [a, projIcc_of_le_left _ (show 4 * ‖y‖ / r - 1 ≤ 0 by
        rw [sub_nonpos, div_le_one hr]; linarith)]
    simp [G, h1, hzero y (by linarith [le_max_right R r])]
  by_cases hyR : ‖y‖ ≤ max R r
  · simp only [G, hzero y hyR, sub_zero, one_smul, zero_smul, add_zero]
    by_cases hyr : r / 2 ≤ ‖y‖
    · simpa [hone y hyr] using fun h => hy (hinj (h.trans h0.symm))
    intro h
    have h1 := hnear (y := y) (by
      rw [dist_zero_right]
      linarith [not_le.1 hyr])
    rw [zero_add, h0, sub_zero, ContinuousLinearEquiv.coe_coe] at h1
    have h2 : L y = -(a y • (k y - L y)) := by
      rw [eq_neg_iff_add_eq_zero, ← h]
      module
    have h3 : ‖L y‖ ≤ ‖k y - L y‖ := by
      conv_lhs => rw [h2, norm_neg, norm_smul]
      refine mul_le_of_le_one_left (norm_nonneg (k y - L y)) ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (projIcc (0 : ℝ) 1 _ _).2.1]
      exact (projIcc (0 : ℝ) 1 _ _).2.2
    have h4 : ‖y‖ ≤ (‖(L.symm : E →L[ℝ] E)‖ + 1) * ‖L y‖ := by
      calc ‖y‖ = ‖(L.symm : E →L[ℝ] E) (L y)‖ := by simp
        _ ≤ ‖(L.symm : E →L[ℝ] E)‖ * ‖L y‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ _ := by gcongr; linarith
    have h5 := (le_inv_mul_iff₀ (mul_pos two_pos hc)).1 (h3.trans h1)
    have h6 : 0 < ‖y‖ := norm_pos_iff.2 hy
    linarith
  · have hya : a y = 1 := hone y (by linarith [not_le.1 hyR, le_max_right R r])
    simp only [G, hya, sub_self, zero_smul, zero_add, one_smul]
    refine hfar (fun hm => ?_) (b y) (projIcc (0 : ℝ) 1 _ _).2
    linarith [mem_ball_zero_iff.1 (hR hm), le_max_left R r, not_le.1 hyR]

/-- **An injective map of `ℝ³` that keeps the two ends of the third coordinate and moves the first
two boundedly on each slab has positive Jacobian** where it is not zero. -/
theorem det_pos_of_slab {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hc : Continuous h) (hinj : Function.Injective h)
    (hslab : ∀ S : ℝ, ∃ B : ℝ, ∀ y, |y 2| ≤ S → |h y 0 - y 0| ≤ B ∧ |h y 1 - y 1| ≤ B)
    (hup : ∀ b : ℝ, ∃ S : ℝ, ∀ y, S ≤ y 2 → b < h y 2)
    (hdown : ∀ b : ℝ, ∃ S : ℝ, ∀ y, y 2 ≤ -S → h y 2 < b)
    {x : EuclideanSpace ℝ (Fin 3)}
    {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hD : HasFDerivAt h D x) (hne : D.det ≠ 0) : 0 < D.det := by
  obtain ⟨S₁, hS₁⟩ := hup (h x 2)
  obtain ⟨S₂, hS₂⟩ := hdown (h x 2)
  set S := max 0 (max (S₁ - x 2) (S₂ + x 2)) with hS
  obtain ⟨B, hB⟩ := hslab (S + |x 2|)
  let k : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y => h (x + y) - h x
  have hk : HasFDerivAt k (D.toContinuousLinearEquivOfDetNeZero hne : _ →L[ℝ] _) 0 := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    have h1 := hD
    rw [← add_zero x] at h1
    exact (h1.comp 0 ((hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 3))).const_add x)).sub_const _
      |>.congr_fderiv (by ext v i; simp)
  have hpos := det_pos_of_injective (k := k) (by fun_prop)
    (fun y z hyz => by simpa using hinj (sub_left_injective hyz)) (by simp [k]) hk ?_
  · rwa [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] at hpos
  set M := max S (B + |x 0| + |h x 0| + |x 1| + |h x 1|) + 1
  filter_upwards [(isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 * M)).compl_mem_cocompact]
    with y hy t ht h0
  have hi : ∀ i, (1 - t) * k y i + t * y i = 0 := fun i => by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) h0
  have hyn : 3 * M < ‖y‖ := by simpa using hy
  rcases lt_or_ge S (y 2) with h2 | h2
  · have : h x 2 < h (x + y) 2 := hS₁ _ (by
      simp only [PiLp.add_apply]
      linarith [le_max_left (S₁ - x 2) (S₂ + x 2), le_max_right (0 : ℝ)
        (max (S₁ - x 2) (S₂ + x 2))])
    have h3 := hi 2
    simp only [k, PiLp.sub_apply] at h3
    have hy2 : 0 < y 2 := lt_of_le_of_lt (le_max_left _ _) h2
    rcases eq_or_lt_of_le ht.1 with h4 | h4
    · subst h4; linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 this.le)]
  rcases lt_or_ge (y 2) (-S) with h2' | h2'
  · have : h (x + y) 2 < h x 2 := hS₂ _ (by
      simp only [PiLp.add_apply]
      linarith [le_max_right (S₁ - x 2) (S₂ + x 2), le_max_right (0 : ℝ)
        (max (S₁ - x 2) (S₂ + x 2))])
    have h3 := hi 2
    simp only [k, PiLp.sub_apply] at h3
    have hy2 : y 2 < 0 := lt_of_lt_of_le h2' (neg_nonpos.2 (le_max_left _ _))
    rcases eq_or_lt_of_le ht.1 with h4 | h4
    · subst h4; linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 this.le)]
  obtain ⟨hB0, hB1⟩ := hB (x + y) (by
    simp only [PiLp.add_apply]
    exact (abs_add_le _ _).trans (by rw [add_comm]; gcongr; exact abs_le.2 ⟨h2', h2⟩))
  have hcoord : ∀ i, |h (x + y) i - (x + y) i| ≤ B → |y i| ≤ B + |x i| + |h x i| := fun i hi' => by
    have h3 := hi i
    simp only [k, PiLp.sub_apply, PiLp.add_apply] at h3 hi'
    have h4 : y i = -((1 - t) * (h (x + y) i - (x i + y i)) + (1 - t) * (x i - h x i)) := by
      linear_combination h3
    rw [h4, abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2)]
    have h5 := abs_sub (x i) (h x i)
    have h6 : (1 - t) ≤ 1 := by linarith [ht.1]
    calc (1 - t) * |h (x + y) i - (x i + y i)| + (1 - t) * |x i - h x i|
        ≤ 1 * |h (x + y) i - (x i + y i)| + 1 * |x i - h x i| := by gcongr
      _ ≤ _ := by linarith
  have hM : ∀ i, |y i| ≤ M := by
    have a0 := hcoord 0 hB0
    have a1 := hcoord 1 hB1
    intro i
    fin_cases i
    · show |y 0| ≤ M
      linarith [le_max_right S (B + |x 0| + |h x 0| + |x 1| + |h x 1|), abs_nonneg (x 1),
        abs_nonneg (h x 1)]
    · show |y 1| ≤ M
      linarith [le_max_right S (B + |x 0| + |h x 0| + |x 1| + |h x 1|), abs_nonneg (x 0),
        abs_nonneg (h x 0)]
    · show |y 2| ≤ M
      linarith [le_max_left S (B + |x 0| + |h x 0| + |x 1| + |h x 1|),
        show |y 2| ≤ S from abs_le.2 ⟨h2', h2⟩]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have : ‖y‖ ≤ 3 * M := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by linarith), Fin.sum_univ_three]
    simp only [Real.norm_eq_abs]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) (hM 0) 2, pow_le_pow_left₀ (abs_nonneg _) (hM 1) 2,
      pow_le_pow_left₀ (abs_nonneg _) (hM 2) 2]
  linarith

end VolumeConjecture.Expansion

end
