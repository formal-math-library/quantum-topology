import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.SimplexConcavity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The second derivatives of the potential of a double twist knot

The second derivatives of the rate of the products of sines are cotangents of the corners.  At the
points of the simplex with large values, and at small heights above them, their real parts are a
definite quadratic form, although one of the four cotangents may be negative.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.exists_hessian_bound`: the form is at least a positive
  multiple of the sum of the squares.
-/

noncomputable section

open Real Set Finset Hyperbolic

namespace KashaevVolumeConjecture.DoubleTwist

variable {a y ξ : Fin 4 → ℝ}

/-- The real part of the cotangent. -/
theorem re_cot (x y : ℝ) :
    (Complex.cot (x + y * Complex.I)).re = sin (2 * x) / (cosh (2 * y) - cos (2 * x)) := by
  have h : cosh (2 * y) - cos (2 * x) = 2 * ((sin x * cosh y) ^ 2 + (cos x * sinh y) ^ 2) := by
    rw [cosh_two_mul, cos_two_mul]
    linear_combination (-2 * cosh y ^ 2) * sin_sq_add_cos_sq x + (2 * cos x ^ 2 - 1) * cosh_sq y
  rw [Complex.cot, Complex.cos_add_mul_I, Complex.sin_add_mul_I, Complex.div_re,
    Complex.normSq_apply, h, sin_two_mul]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im,
    Complex.add_im, ← add_div]
  rw [mul_assoc 2 (sin x), mul_div_mul_left _ _ two_ne_zero]
  congr 1
  · linear_combination sin x * cos x * cosh_sq y
  · ring

/-- A diagonal form with one negative coefficient on the hyperplane of the vectors of sum zero. -/
theorem sum_mul_sq_pos {c ξ : Fin 4 → ℝ} (h0 : 0 < c 0) (h1 : 0 < c 1) (h2 : 0 < c 2)
    (h : -c 3 * ((c 0)⁻¹ + (c 1)⁻¹ + (c 2)⁻¹) < 1) (hξ : ∑ i, ξ i = 0) (hξ₀ : ξ ≠ 0) :
    0 < ∑ i, c i * ξ i ^ 2 := by
  simp only [Fin.sum_univ_four] at hξ ⊢
  have hS : 0 < c 0 * ξ 0 ^ 2 + c 1 * ξ 1 ^ 2 + c 2 * ξ 2 ^ 2 := by
    by_contra! hS
    have p0 := mul_nonneg h0.le (sq_nonneg (ξ 0))
    have p1 := mul_nonneg h1.le (sq_nonneg (ξ 1))
    have p2 := mul_nonneg h2.le (sq_nonneg (ξ 2))
    have z : ∀ i, 0 < c i → c i * ξ i ^ 2 ≤ 0 → ξ i = 0 := fun i hi h3 => by
      by_contra h4
      exact h3.not_gt (by positivity)
    have z0 := z 0 h0 (by linarith)
    have z1 := z 1 h1 (by linarith)
    have z2 := z 2 h2 (by linarith)
    refine hξ₀ (funext fun i => ?_)
    fin_cases i <;> simp <;> linarith
  set S := c 0 * ξ 0 ^ 2 + c 1 * ξ 1 ^ 2 + c 2 * ξ 2 ^ 2
  have hR : ξ 3 ^ 2 ≤ ((c 0)⁻¹ + (c 1)⁻¹ + (c 2)⁻¹) * S := by
    have h3 := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (Fin 3)) (r := ![ξ 0, ξ 1, ξ 2])
      (f := ![(c 0)⁻¹, (c 1)⁻¹, (c 2)⁻¹]) (g := ![c 0 * ξ 0 ^ 2, c 1 * ξ 1 ^ 2, c 2 * ξ 2 ^ 2])
      (fun i _ => by fin_cases i <;> simp <;> positivity)
      (fun i _ => by fin_cases i <;> simp <;> positivity)
      (fun i _ => le_of_eq (by fin_cases i <;> simp <;> field_simp))
    simp only [Fin.sum_univ_three, Matrix.cons_val] at h3
    rwa [show ξ 3 = -(ξ 0 + ξ 1 + ξ 2) by linarith, neg_sq]
  rcases le_total 0 (c 3) with h3 | h3
  · nlinarith [mul_nonneg h3 (sq_nonneg (ξ 3))]
  · nlinarith [mul_le_mul_of_nonneg_left hR (neg_nonneg.2 h3), mul_lt_mul_of_pos_right h hS]

/-- Superadditivity of the tangent at three angles, with a lower bound of the defect. -/
theorem tan_add_tan_add_tan_lt {α β γ H : ℝ} (h0 : 0 < α) (hβ : α ≤ β) (hγ : α ≤ γ)
    (hθ : α + β + γ < π / 2)
    (hH : H * (cos α * cos (β + γ)) ^ 2 < (4 + H) * (sin α * sin (β + γ)) ^ 2) :
    tan α + tan β + tan γ + H / sin (2 * α) < tan (α + β + γ) := by
  have hc : ∀ x, 0 ≤ x → x < π / 2 → 0 < cos x := fun x h1 h2 =>
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h2⟩
  have hs : ∀ x, 0 < x → x < π / 2 → 0 < sin x := fun x h1 h2 =>
    sin_pos_of_pos_of_lt_pi h1 (by linarith [pi_pos])
  have h1 := hc α h0.le (by linarith)
  have h2 := hc β (by linarith) (by linarith)
  have h3 := hc γ (by linarith) (by linarith)
  have h4 := hc (α + (β + γ)) (by linarith) (by linarith)
  have h5 := hc (β + γ - α) (by linarith) (by linarith)
  have h6 := hs α h0 (by linarith)
  have h7 := hs (β + γ) (by linarith) (by linarith)
  -- the two larger angles moved apart
  have h8 : cos α * cos (β + γ - α) ≤ cos β * cos γ := by
    have e : cos β * cos γ - cos α * cos (β + γ - α) = sin (β - α) * sin (γ - α) := by
      simp only [cos_sub, cos_add, sin_sub, sin_add]
      linear_combination (-cos β * cos γ) * sin_sq_add_cos_sq α
    have h9 : 0 ≤ sin (β - α) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have h10 : 0 ≤ sin (γ - α) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    linarith [mul_nonneg h9 h10]
  have h9 : tan β + tan γ ≤ sin (β + γ) / (cos α * cos (β + γ - α)) := by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, div_add_div _ _ h2.ne' h3.ne', ← sin_add]
    exact div_le_div_of_nonneg_left h7.le (by positivity) h8
  have h10 : tan (α + β + γ) - tan α = sin (β + γ) / (cos α * cos (α + (β + γ))) := by
    rw [add_assoc, tan_eq_sin_div_cos, tan_eq_sin_div_cos, div_sub_div _ _ h4.ne' h1.ne',
      ← sin_sub, add_sub_cancel_left, mul_comm (cos α)]
  have h11 : H / sin (2 * α) < sin (β + γ) / (cos α * cos (α + (β + γ))) -
      sin (β + γ) / (cos α * cos (β + γ - α)) := by
    rw [div_sub_div _ _ (by positivity) (by positivity), sin_two_mul,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    have e : cos (α + (β + γ)) = cos α * cos (β + γ) - sin α * sin (β + γ) := cos_add _ _
    have e' : cos (β + γ - α) = cos α * cos (β + γ) + sin α * sin (β + γ) := by
      rw [cos_sub]
      ring
    have h12 := mul_lt_mul_of_pos_left hH (pow_pos h1 2)
    rw [e, e']
    linarith
  linarith

/-- A lower bound of `tan α * tan ω` from linear inequalities between the angles. -/
theorem mul_cos_mul_cos_lt {α ω : ℝ} (h0 : 0 < α) (h1 : 2 * α ≤ ω) (h2 : α + ω < π / 2)
    (hA : π / 2 - 29 / 200 ≤ 2 * α + ω) (hB : α ≤ 4 / 25 → π / 2 ≤ 3 * α + ω) :
    309 / 1000 * (cos α * cos ω) < sin α * sin ω := by
  have hπ := pi_gt_three
  have hs : 0 < sin α := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsc := sin_sq_add_cos_sq α
  -- it suffices to have the inequality at a smaller angle
  have key : ∀ x, 0 ≤ x → x ≤ ω → 309 / 1000 * (cos α * cos x) < sin α * sin x →
      309 / 1000 * (cos α * cos ω) < sin α * sin ω := fun x hx hxω h => by
    have h3 : cos ω ≤ cos x := cos_le_cos_of_nonneg_of_le_pi hx (by linarith) hxω
    have h4 : sin x ≤ sin ω := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hxω
    nlinarith [mul_le_mul_of_nonneg_left h3 hc.le, mul_le_mul_of_nonneg_left h4 hs.le]
  rcases le_total α (4 / 25) with hα | hα
  · refine key (π / 2 - 3 * α) (by linarith) (by linarith [hB hα]) ?_
    rw [cos_pi_div_two_sub, sin_pi_div_two_sub, sin_three_mul, cos_three_mul]
    have h3 : sin α ≤ 4 / 25 := (sin_le h0.le).trans hα
    have h4 : sin α ^ 2 ≤ (4 / 25) ^ 2 := by gcongr
    have h5 : 0 < sin α * cos α := by positivity
    have h6 : cos α ^ 2 = 1 - sin α ^ 2 := by linarith
    have : 0 < sin α * cos α * (4 * cos α ^ 2 - 3 - 309 / 1000 * (3 - 4 * sin α ^ 2)) :=
      mul_pos h5 (by rw [h6]; linarith)
    linarith
  rcases le_total (sin α) (37 / 100 * cos α) with hp | hp
  · have h3 : α ≤ sin α / cos α := tan_eq_sin_div_cos α ▸ le_tan h0.le (by linarith)
    obtain ⟨p, hp₀⟩ : ∃ p, sin α = p * cos α := ⟨sin α / cos α, by field_simp⟩
    rw [hp₀, mul_div_cancel_right₀ _ hc.ne'] at h3
    replace hp : p ≤ 37 / 100 := by
      rw [hp₀] at hp
      exact le_of_mul_le_mul_right hp hc
    have h4 : 4 / 25 ≤ p := hα.trans h3
    refine key (π / 2 - (2 * α + 29 / 200)) (by linarith) (by linarith) ?_
    rw [cos_pi_div_two_sub, sin_pi_div_two_sub, sin_add, cos_add, sin_two_mul, cos_two_mul']
    have h5 : sin (29 / 200) ≤ 29 / 200 := sin_le (by norm_num)
    have h6 : 1 - (29 / 200) ^ 2 / 2 ≤ cos (29 / 200) := one_sub_sq_div_two_le_cos
    have h7 : 0 ≤ (p - 4 / 25) * (37 / 100 - p) :=
      mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 hp)
    have h8 := mul_nonneg h7 (show 0 ≤ p + 53 / 100 by linarith)
    have h9 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ 382 / 1000 * p - p ^ 3 by linarith)
    have h10 := mul_le_mul_of_nonneg_right h5
      (show 0 ≤ 309 / 1000 + 1691 / 1000 * p ^ 2 by positivity)
    have h11 : 0 < cos α ^ 3 * (cos (29 / 200) * (382 / 1000 * p - p ^ 3) -
        sin (29 / 200) * (309 / 1000 + 1691 / 1000 * p ^ 2)) :=
      mul_pos (by positivity) (by linarith)
    rw [hp₀]
    linarith
  · refine key (2 * α) (by linarith) h1 ?_
    rw [sin_two_mul, cos_two_mul]
    have h3 : (37 / 100 * cos α) ^ 2 ≤ sin α ^ 2 := by gcongr
    have h4 : 0 < cos α * (2 * sin α ^ 2 - 309 / 1000 * (2 * cos α ^ 2 - 1)) :=
      mul_pos hc (by linarith)
    linarith

/-- At a point with a large value no two angles are far apart. -/
theorem pi_mul_sub_le (ha : a ∈ stdSimplex ℝ (Fin 4)) (h : 47 / 40 ≤ ∑ i, lobachevsky (π * a i)) :
    π * (a 3 - a 0) ≤ π / 2 + 29 / 200 := by
  have h1 := h.trans (sum_lobachevsky_le (p := ![1 / 12, 1 / 6, 1 / 6, 7 / 12])
    (fun i => by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_four]; norm_num) ha)
  simp only [Fin.sum_univ_four, Matrix.cons_val] at h1
  have hc : 0 < cos (π / 12) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hs : 2 * sin (π * (1 / 12)) = (2 * cos (π / 12))⁻¹ := by
    have h2 := sin_two_mul (π / 12)
    rw [show 2 * (π / 12) = π / 6 by ring, sin_pi_div_six] at h2
    rw [mul_one_div]
    exact eq_inv_of_mul_eq_one_left (by linarith)
  have hs' : sin (π * (7 / 12)) = cos (π / 12) := by
    rw [← sin_add_pi_div_two]
    ring_nf
  have hl : lobachevsky (π * (1 / 12)) + lobachevsky (π * (7 / 12)) = lobachevsky (π / 6) / 2 := by
    have h2 := lobachevsky_two_mul (π / 12)
    rw [show 2 * (π / 12) = π / 6 by ring, show π / 12 + π / 2 = π * (7 / 12) by ring,
      show π / 12 = π * (1 / 12) by ring] at h2
    linarith
  rw [hs, hs', log_inv, mul_one_div π 6, sin_pi_div_six, mul_one_div_cancel two_ne_zero,
    log_one] at h1
  have hv : 13 / 10 ≤ 2 * log (2 * cos (π / 12)) := by
    have h2 : (2 * cos (π / 12)) ^ 2 = 2 + √3 := by
      have := cos_two_mul (π / 12)
      rw [show 2 * (π / 12) = π / 6 by ring, cos_pi_div_six] at this
      linarith
    have h3 : 1.73 ≤ √3 := le_sqrt_of_sq_le (by norm_num)
    have h4 : log (2 ^ 2 * (3.73 / 4)) ≤ log ((2 * cos (π / 12)) ^ 2) :=
      log_le_log (by norm_num) (by rw [h2]; linarith)
    rw [log_mul (by norm_num) (by norm_num), log_pow, log_pow] at h4
    have h5 := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3.73 / 4 by norm_num)
    norm_num at h4 h5
    linarith [log_two_gt_d9]
  have h2 := lobachevsky_pi_div_six_lt
  by_contra! h3
  have h4 := mul_le_mul_of_nonneg_right hv (show 0 ≤ π * (a 3 - a 0) - π / 2 by linarith)
  linarith

/-- At a point with a large value, a small angle forces the sum of the three smaller angles to be
nearly right. -/
theorem pi_div_two_le_of_le_sub {α θ : ℝ} (h0 : 0 < α) (h1 : α ≤ 4 / 25) (h2 : α ≤ θ)
    (h3 : θ ≤ π / 2) (h : 4 / 25 ≤ lobachevsky α - lobachevsky θ) : π / 2 ≤ 2 * α + θ := by
  have hπ := pi_gt_three
  by_contra! h4
  rcases le_total θ (π / 6) with h5 | h5
  · linarith [monotoneOn_lobachevsky ⟨h0.le, h2.trans h5⟩ ⟨h0.le.trans h2, h5⟩ h2]
  · have h6 := antitoneOn_lobachevsky ⟨h5, h3⟩ ⟨by linarith, by linarith⟩
      (show θ ≤ π / 2 - 2 * α by linarith)
    have h7 := two_mul_lobachevsky_sub_two_mul (2 * α)
    have h8 := (lobachevsky_bounds h0 (by linarith)).2
    have h9 := (lobachevsky_bounds (θ := 2 * α) (by linarith) (by linarith)).1
    have h10 := (lobachevsky_bounds (θ := 2 * (2 * α)) (by linarith) (by linarith)).2
    have h11 := mul_le_mul_of_nonneg_left
      (one_sub_inv_le_log_of_pos (show 0 < 2 * (2 * (2 * α)) by positivity)) h0.le
    have h12 : α * (1 - (2 * (2 * (2 * α)))⁻¹) = α - 1 / 8 := by
      field_simp
      ring
    have h13 : α ^ 3 ≤ (4 / 25) ^ 3 := by gcongr
    have h14 : α ^ 5 ≤ (4 / 25) ^ 5 := by gcongr
    have h15 : α ^ 7 ≤ (4 / 25) ^ 7 := by gcongr
    rw [h12] at h11
    have h16 : ∀ x : ℝ, 0 < x → log (2 * x) = log 2 + log x := fun x hx =>
      log_mul two_ne_zero hx.ne'
    rw [h16 _ (by positivity), h16 _ (by positivity), h16 _ (by positivity)] at h10 h11
    rw [h16 _ (by positivity), h16 _ (by positivity)] at h9
    rw [h16 _ (by positivity)] at h8
    linarith

/-- The hyperbolic cosines at small heights. -/
theorem sum_cosh_sub_one_le (hy : ∑ i, y i ^ 2 ≤ 1 / 50) :
    ∑ i, (cosh (2 * (π * y i)) - 1) ≤ 211 / 500 := by
  have hπ : π ^ 2 ≤ 9.8697 := (pow_le_pow_left₀ pi_pos.le pi_lt_d6.le 2).trans (by norm_num)
  have h : ∀ i, cosh (2 * (π * y i)) - 1 ≤ 267 / 500 * (2 * (π * y i)) ^ 2 := fun i => by
    have h1 : y i ^ 2 ≤ 1 / 50 :=
      (single_le_sum (f := fun i => y i ^ 2) (fun j _ => sq_nonneg (y j)) (mem_univ i)).trans hy
    have h2 : (2 * (π * y i)) ^ 2 ≤ 79 / 100 := by
      calc (2 * (π * y i)) ^ 2 = 4 * (π ^ 2 * y i ^ 2) := by ring
        _ ≤ 4 * (9.8697 * (1 / 50)) := by gcongr
        _ ≤ 79 / 100 := by norm_num
    set u := 2 * (π * y i)
    have h3 : |u| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by linarith [sq u])
    have h4 := (abs_le.1 (exp_bound h3 (n := 6) (by norm_num))).2
    have h5 := (abs_le.1 (exp_bound (abs_neg u ▸ h3) (n := 6) (by norm_num))).2
    have h6 : |u| ^ 6 = (u ^ 2) ^ 3 := by rw [← sq_abs]; ring
    simp only [sum_range_succ, sum_range_zero, abs_neg, h6, Nat.factorial] at h4 h5
    norm_num at h4 h5
    rw [cosh_eq]
    have h7 : (u ^ 2) * (u ^ 2) ≤ 79 / 100 * u ^ 2 := by gcongr
    have h8 : (u ^ 2) ^ 3 ≤ (79 / 100) ^ 2 * u ^ 2 := by
      calc (u ^ 2) ^ 3 = (u ^ 2) ^ 2 * u ^ 2 := by ring
        _ ≤ _ := by gcongr
    linarith [sq_nonneg u]
  calc ∑ i, (cosh (2 * (π * y i)) - 1) ≤ ∑ i, 267 / 500 * (2 * (π * y i)) ^ 2 :=
        sum_le_sum fun i _ => h i
    _ = 267 / 500 * 4 * (π ^ 2 * ∑ i, y i ^ 2) := by
        simp only [mul_sum]
        exact sum_congr rfl fun i _ => by ring
    _ ≤ 267 / 500 * 4 * (9.8697 * (1 / 50)) := by gcongr
    _ ≤ 211 / 500 := by norm_num

/-- A point with a large value is in the interior of the simplex. -/
theorem apply_zero_pos (ha : a ∈ stdSimplex ℝ (Fin 4))
    (h : 47 / 40 ≤ ∑ i, lobachevsky (π * a i)) : 0 < a 0 := by
  refine lt_of_le_of_ne (ha.1 0) fun h0 => ?_
  have h1 := ha.2
  have h2 := ha.1 1
  have h3 := ha.1 2
  have h4 := ha.1 3
  simp only [Fin.sum_univ_four, ← h0, mul_zero, lobachevsky_zero, zero_add] at h h1
  have hπ := pi_pos
  have h5 := lobachevsky_add_le_two_mul_midpoint (mul_nonneg hπ.le h2) (mul_nonneg hπ.le h3)
    (by nlinarith)
  have h6 := two_mul_lobachevsky_sub_two_mul ((π * a 1 + π * a 2) / 2)
  have h7 := lobachevsky_le_pi_div_six (x := π / 2 - (π * a 1 + π * a 2) / 2) (by nlinarith)
    (by nlinarith)
  rw [show 2 * ((π * a 1 + π * a 2) / 2) = π - π * a 3 by linear_combination π * h1,
    lobachevsky_pi_sub] at h6
  linarith [lobachevsky_pi_div_six_lt]

/-- The tangents of the three smaller angles of a quadrilateral with an obtuse angle. -/
theorem sum_tan_lt_tan_sum {α β γ δ : ℝ} (h0 : 0 < α) (hβ : α ≤ β) (hγ : α ≤ γ) (hδ : π / 2 < δ)
    (h1 : α + β + γ + δ = π) (hA : δ - α ≤ π / 2 + 29 / 200)
    (h : 47 / 40 ≤ lobachevsky α + lobachevsky β + lobachevsky γ + lobachevsky δ) :
    tan α + tan β + tan γ + 211 / 500 / sin (2 * α) < tan (α + β + γ) := by
  have hM := mul_cos_mul_cos_lt h0 (ω := β + γ) (by linarith) (by linarith)
      (by linarith) fun h4 => by
    have h5 := lobachevsky_le_pi_div_six (x := β) (by linarith) (by linarith)
    have h6 := lobachevsky_le_pi_div_six (x := γ) (by linarith) (by linarith)
    have h7 := lobachevsky_pi_sub (α + (β + γ))
    rw [show π - (α + (β + γ)) = δ by linarith] at h7
    linarith [pi_div_two_le_of_le_sub h0 h4 (θ := α + (β + γ)) (by linarith) (by linarith)
      (by linarith [lobachevsky_pi_div_six_lt])]
  refine tan_add_tan_add_tan_lt h0 hβ hγ (by linarith) ?_
  have h4 : 0 ≤ cos α * cos (β + γ) :=
    mul_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
      (cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
  have h5 := pow_lt_pow_left₀ hM (by positivity) two_ne_zero
  rw [mul_pow] at h5
  linarith [sq_nonneg (cos α * cos (β + γ))]

/-- The coefficients of the form at an acute angle. -/
theorem inv_coeff_le {α x t : ℝ} (h0 : 0 < α) (hx : α ≤ x) (hx' : α + x ≤ π / 2) :
    0 < sin (2 * x) / (cosh t - cos (2 * x)) ∧ (sin (2 * x) / (cosh t - cos (2 * x)))⁻¹ ≤
      tan x + (cosh t - 1) / sin (2 * α) := by
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hα : 0 < sin (2 * α) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ht := one_le_cosh t
  have h1 : sin (2 * α) ≤ sin (2 * x) := by
    rw [← sub_nonneg, sin_sub_sin]
    refine mul_nonneg (mul_nonneg zero_le_two (sin_nonneg_of_nonneg_of_le_pi ?_ ?_))
      (cos_nonneg_of_mem_Icc ⟨?_, ?_⟩) <;> linarith
  have e : cosh t - cos (2 * x) = 2 * sin x ^ 2 + (cosh t - 1) := by
    rw [cos_two_mul, sin_sq]
    ring
  have h2 : 2 * sin x ^ 2 / sin (2 * x) = tan x := by
    rw [sin_two_mul, tan_eq_sin_div_cos]
    field_simp
  refine ⟨div_pos (hα.trans_le h1) (by rw [e]; nlinarith), ?_⟩
  rw [inv_div, e, add_div, h2]
  gcongr

/-- The coefficient of the form at an obtuse angle. -/
theorem neg_coeff_mul_tan_le {x t : ℝ} (h0 : 0 < x) (hx : x < π / 2) :
    -(sin (2 * (π - x)) / (cosh t - cos (2 * (π - x)))) * tan x ≤ 1 := by
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have ht := one_le_cosh t
  have e : cosh t - cos (2 * (π - x)) = 2 * sin x ^ 2 + (cosh t - 1) := by
    rw [cos_two_mul, cos_pi_sub, sin_sq]
    ring
  rw [e, sin_two_mul, sin_pi_sub, cos_pi_sub, ← neg_div, tan_eq_sin_div_cos, div_mul_div_comm,
    div_le_one (by positivity)]
  nlinarith

/-- **Positivity** at a point with increasing coordinates. -/
theorem form_pos_of_monotone (hm : Monotone a) (ha : a ∈ stdSimplex ℝ (Fin 4))
    (h : 47 / 40 ≤ ∑ i, lobachevsky (π * a i)) (hy : ∑ i, y i ^ 2 ≤ 1 / 50) (hξ : ∑ i, ξ i = 0)
    (hξ₀ : ξ ≠ 0) :
    0 < ∑ i, sin (2 * (π * a i)) / (cosh (2 * (π * y i)) - cos (2 * (π * a i))) * ξ i ^ 2 := by
  have hA := pi_mul_sub_le ha h
  have h0 := mul_pos pi_pos (apply_zero_pos ha h)
  have h01 := mul_le_mul_of_nonneg_left (hm (show 0 ≤ 1 by decide)) pi_pos.le
  have h12 := mul_le_mul_of_nonneg_left (hm (show 1 ≤ 2 by decide)) pi_pos.le
  have h23 := mul_le_mul_of_nonneg_left (hm (show 2 ≤ 3 by decide)) pi_pos.le
  have h1 : π * a 0 + π * a 1 + π * a 2 + π * a 3 = π := by
    have := ha.2
    rw [Fin.sum_univ_four] at this
    linear_combination π * this
  have hH := sum_cosh_sub_one_le hy
  rw [Fin.sum_univ_four] at h hH
  have c0 := inv_coeff_le (t := 2 * (π * y 0)) h0 le_rfl (by linarith)
  have c1 := inv_coeff_le (t := 2 * (π * y 1)) h0 h01 (by linarith)
  have c2 := inv_coeff_le (t := 2 * (π * y 2)) h0 (h01.trans h12) (by linarith)
  refine sum_mul_sq_pos c0.1 c1.1 c2.1 ?_ hξ hξ₀
  have hR := add_pos (add_pos (inv_pos.2 c0.1) (inv_pos.2 c1.1)) (inv_pos.2 c2.1)
  have hR' := add_le_add (add_le_add c0.2 c1.2) c2.2
  rcases le_or_gt (π * a 3) (π / 2) with h3 | h3
  · refine (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (div_nonneg ?_ ?_)) hR.le).trans_lt one_pos
    · exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    · linarith [one_le_cosh (2 * (π * y 3)), cos_le_one (2 * (π * a 3))]
  · have hT := sum_tan_lt_tan_sum h0 h01 (h01.trans h12) h3 h1 (by linarith) h
    have h4 := neg_coeff_mul_tan_le (x := π * a 0 + π * a 1 + π * a 2) (t := 2 * (π * y 3))
      (by linarith) (by linarith)
    rw [show π - (π * a 0 + π * a 1 + π * a 2) = π * a 3 by linarith] at h4
    have h5 : (cosh (2 * (π * y 0)) - 1) / sin (2 * (π * a 0)) +
        (cosh (2 * (π * y 1)) - 1) / sin (2 * (π * a 0)) +
        (cosh (2 * (π * y 2)) - 1) / sin (2 * (π * a 0)) ≤ 211 / 500 / sin (2 * (π * a 0)) := by
      have h6 := sin_pos_of_pos_of_lt_pi (show 0 < 2 * (π * a 0) by linarith) (by linarith)
      rw [← add_div, ← add_div]
      gcongr
      linarith [one_le_cosh (2 * (π * y 3))]
    rcases le_or_gt (-(sin (2 * (π * a 3)) / (cosh (2 * (π * y 3)) - cos (2 * (π * a 3))))) 0
      with h6 | h6
    · exact (mul_nonpos_of_nonpos_of_nonneg h6 hR.le).trans_lt one_pos
    · exact (mul_lt_mul_of_pos_left (by linarith) h6).trans_le h4

/-- **Positivity** of the form at the points with large values. -/
theorem form_pos (ha : a ∈ stdSimplex ℝ (Fin 4)) (h : 47 / 40 ≤ ∑ i, lobachevsky (π * a i))
    (hy : ∑ i, y i ^ 2 ≤ 1 / 50) (hξ : ∑ i, ξ i = 0) (hξ₀ : ξ ≠ 0) :
    0 < ∑ i, sin (2 * (π * a i)) / (cosh (2 * (π * y i)) - cos (2 * (π * a i))) * ξ i ^ 2 := by
  let σ := Tuple.sort a
  have key := form_pos_of_monotone (a := a ∘ σ) (y := y ∘ σ) (ξ := ξ ∘ σ) (Tuple.monotone_sort a)
    ⟨fun i => ha.1 _, (Equiv.sum_comp σ a).trans ha.2⟩
    (h.trans_eq (Equiv.sum_comp σ fun i => lobachevsky (π * a i)).symm)
    ((Equiv.sum_comp σ fun i => y i ^ 2).trans_le hy) ((Equiv.sum_comp σ ξ).trans hξ) fun h0 =>
      hξ₀ (funext fun i => by simpa using congrFun h0 (σ.symm i))
  exact key.trans_eq (Equiv.sum_comp σ fun i =>
    sin (2 * (π * a i)) / (cosh (2 * (π * y i)) - cos (2 * (π * a i))) * ξ i ^ 2)

/-- The points with large values are in the interior of the simplex. -/
theorem apply_mem_Ioo (ha : a ∈ stdSimplex ℝ (Fin 4))
    (h : 47 / 40 ≤ ∑ i, lobachevsky (π * a i)) (i : Fin 4) : 0 < a i ∧ a i < 1 := by
  have h0 : ∀ i, 0 < a i := fun i => by
    have := apply_zero_pos (a := a ∘ Equiv.swap 0 i)
      ⟨fun i => ha.1 _, (Equiv.sum_comp (Equiv.swap 0 i) a).trans ha.2⟩
      (h.trans_eq (Equiv.sum_comp (Equiv.swap 0 i) fun i => lobachevsky (π * a i)).symm)
    simpa using this
  refine ⟨h0 i, ?_⟩
  have h1 := ha.2
  rw [← add_sum_erase univ _ (mem_univ i)] at h1
  have h2 : 0 < ∑ j ∈ univ.erase i, a j := sum_pos (fun j _ => h0 j) ⟨i + 1, by simp⟩
  linarith

/-- **The lower bound of the second derivatives.** -/
theorem exists_hessian_bound : ∃ c > 0, ∀ a y : Fin 4 → ℝ, (∀ i, 0 < a i) → ∑ i, a i = 1 →
    47 / 40 ≤ ∑ i, lobachevsky (π * a i) → ∑ i, y i ^ 2 ≤ 1 / 50 → ∀ ξ : Fin 4 → ℝ, ∑ i, ξ i = 0 →
      c * ∑ i, ξ i ^ 2 ≤ ∑ i, (Complex.cot (π * (a i + y i * Complex.I))).re * ξ i ^ 2 := by
  let K : Set ((Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
    (stdSimplex ℝ (Fin 4) ∩ {a | 47 / 40 ≤ ∑ i, lobachevsky (π * a i)}) ×ˢ
      {y | ∑ i, y i ^ 2 ≤ 1 / 50} ×ˢ {ξ | ∑ i, ξ i = 0 ∧ ∑ i, ξ i ^ 2 = 1}
  have hb : ∀ y : Fin 4 → ℝ, ∑ i, y i ^ 2 ≤ 1 → y ∈ Set.Icc (-1) 1 := fun y hy => by
    have h : ∀ i, |y i| ≤ 1 := fun i => abs_le_one_iff_mul_self_le_one.2 <|
      (sq (y i)).symm.trans_le <|
        (single_le_sum (f := fun i => y i ^ 2) (fun j _ => sq_nonneg (y j)) (mem_univ i)).trans hy
    exact ⟨fun i => (abs_le.1 (h i)).1, fun i => (abs_le.1 (h i)).2⟩
  have hK : IsCompact K := by
    refine ((isCompact_stdSimplex ℝ _).inter_right (isClosed_le continuous_const
      (continuous_finsetSum _ fun i _ => lobachevsky_continuous.comp (by fun_prop)))).prod
      (.prod (isCompact_Icc.of_isClosed_subset (isClosed_le (by fun_prop) continuous_const)
        fun y hy => hb y (le_trans hy (by norm_num)))
      (isCompact_Icc.of_isClosed_subset (.inter (isClosed_eq (by fun_prop) continuous_const)
        (isClosed_eq (by fun_prop) continuous_const)) fun y hy => hb y hy.2.le))
  have hf : ContinuousOn (fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
      ∑ i, sin (2 * (π * q.1 i)) / (cosh (2 * (π * q.2.1 i)) - cos (2 * (π * q.1 i))) *
        q.2.2 i ^ 2) K := by
    refine continuousOn_finsetSum _ fun i _ =>
      .mul (.div (by fun_prop) (by fun_prop) fun q hq => ?_) (by fun_prop)
    obtain ⟨h0, h1⟩ := apply_mem_Ioo hq.1.1 hq.1.2 i
    have h2 := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos h0) (by nlinarith [pi_pos])
    have h3 := one_le_cosh (2 * (π * q.2.1 i))
    rw [cos_two_mul, cos_sq']
    nlinarith
  obtain ⟨c, hc, h⟩ := hK.exists_forall_le' hf (a := 0) fun q hq =>
    form_pos hq.1.1 hq.1.2 hq.2.1 hq.2.2.1 fun h0 => by simpa [h0] using hq.2.2.2
  refine ⟨c, hc, fun a y ha ha₁ haF hy ξ hξ => ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ₀
  · simp
  have hn : 0 < ∑ i, ξ i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hξ₀
    exact sum_pos' (fun i _ => sq_nonneg _) ⟨i, mem_univ i, by simp at hi; positivity⟩
  have h1 := h (a, y, fun i => ξ i / √(∑ i, ξ i ^ 2)) ⟨⟨⟨fun i => (ha i).le, ha₁⟩, haF⟩, hy,
    by rw [← sum_div, hξ, zero_div], by
      simp only [div_pow, sq_sqrt hn.le]
      rw [← sum_div, div_self hn.ne']⟩
  simp only [div_pow, sq_sqrt hn.le, ← mul_div_assoc] at h1
  rw [← sum_div, le_div_iff₀ hn] at h1
  refine h1.trans_eq (sum_congr rfl fun i _ => ?_)
  rw [← re_cot]
  push_cast
  ring_nf

end KashaevVolumeConjecture.DoubleTwist
