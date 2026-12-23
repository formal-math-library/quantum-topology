import Canon.Published2.SolidTorusBraid.Winding
import Canon.Lemmas.Links2.SolidTorusBraid.Curve
import Canon.Lemmas.Knot.SphereCable

/-!
# Tests for closed braids traced by a plane curve
-/

namespace Published2.SolidTorusBraid

open Real
open scoped ContDiff Manifold

/-- A plane curve traces a closed `w`-braid exactly if it is smooth and closed and its `w` strands
are distinct at every time. -/
theorem exists_isWindingKnot_iff {w : ℕ} (hw : 0 < w) (W : ℝ → ℂ) :
    (∃ K, IsWindingKnot w W K) ↔ ContDiff ℝ ∞ W ∧ Function.Periodic W (2 * π) ∧
      ∀ (t : ℝ) (k : ℕ), 0 < k → k < w → W (t + k * (2 * π / w)) ≠ W t :=
  ⟨fun ⟨_, h⟩ => ⟨h.contDiff, h.periodic, fun t _ hk hkw => h.ne t hk hkw⟩,
    fun ⟨h1, h2, h3⟩ => exists_isWindingKnot hw h1 h2 h3⟩

/-- The closed braid is determined by the plane curve and the number of strands. -/
theorem eq_of_isWindingKnot {w : ℕ} {W : ℝ → ℂ}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsWindingKnot w W K) (h' : IsWindingKnot w W K') : K = K' := by
  refine Knot.Link.ext fun i t => ?_
  obtain rfl : i = 0 := Subsingleton.elim i 0
  obtain ⟨r, hr, hs⟩ := h.2 t
  obtain ⟨r', hr', hs'⟩ := h'.2 t
  have hv : (K 0 t : EuclideanSpace ℝ (Fin 4)) = (r / r') •
      (K' 0 t : EuclideanSpace ℝ (Fin 4)) := by
    rw [hs, hs', smul_smul, div_mul_cancel₀ _ hr'.ne']
  have hn := congrArg norm hv
  rw [norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, norm_eq_abs,
    abs_of_pos (div_pos hr hr')] at hn
  rw [← hn, one_smul] at hv
  exact Subtype.ext hv

/-- The torus knot `T(p, q)` is the closed braid on `q` strands traced by the curve that runs `p`
times around the unit circle. -/
theorem isWindingKnot_torusKnot (p : ℤ) {q : ℕ} (hq : 0 < q) (h : Int.gcd p q = 1) :
    IsWindingKnot q (fun t => Complex.exp ((p * t : ℝ) * Complex.I)) (Knot.torusKnot p q h) := by
  refine ⟨hq, fun t => ⟨1 / √2, by positivity, ?_⟩⟩
  rw [Knot.SphereTube.coe_torusKnot_apply, Knot.torusPoint]
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ext i
  fin_cases i <;> simp

/-- A knot that does not run around the axis, or runs around it in the negative direction, is not
a closed braid: the torus knots `T(p, q)` with `q ≤ 0`. -/
theorem not_isWindingKnot_torusKnot (p : ℤ) {q : ℤ} (hq : q ≤ 0) (hpq : Int.gcd p q = 1) (w : ℕ)
    (W : ℝ → ℂ) : ¬ IsWindingKnot w W (Knot.torusKnot p q hpq) := by
  intro h
  have hw : (1 : ℝ) ≤ w := by exact_mod_cast h.1
  have hq' : (q : ℝ) ≤ 0 := by exact_mod_cast hq
  have hd : 0 < (w : ℝ) - q := by linarith
  -- a time before both angles reach a half turn
  obtain ⟨r, hr, -, e1, -⟩ := h.exists_coord (π / 2 / (w - q))
  rw [Knot.SphereTube.coe_torusKnot_apply] at e1
  have e : 1 / √2 * sin (q * (π / 2 / (w - q))) = r * sin (w * (π / 2 / (w - q))) := e1
  have hlt : ∀ x : ℝ, x ≤ w - q → x * (π / 2 / (w - q)) < π := fun x hx => by
    rw [← mul_div_assoc, div_lt_iff₀ hd]
    nlinarith [pi_pos]
  have h1 : 0 < r * sin (w * (π / 2 / (w - q))) :=
    mul_pos hr (sin_pos_of_pos_of_lt_pi (by positivity) (hlt _ (by linarith)))
  have h2 : 0 ≤ sin (-q * (π / 2 / (w - q))) :=
    sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by linarith) (by positivity))
      (hlt _ (by linarith)).le
  rw [neg_mul, sin_neg] at h2
  have h3 : 1 / √2 * sin (q * (π / 2 / (w - q))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  linarith

/-- A knot is a closed braid on at most one number of strands. -/
theorem strands_eq_of_isWindingKnot {w w' : ℕ} {W W' : ℝ → ℂ}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsWindingKnot w W K) (h' : IsWindingKnot w' W' K) : w = w' := by
  wlog hlt : w < w' generalizing w w' W W'
  · rcases not_lt.1 hlt |>.eq_or_lt with he | hl
    · exact he.symm
    · exact (this h' h hl).symm
  exfalso
  have hw : (0 : ℝ) < w := by exact_mod_cast h.1
  have hw' : (0 : ℝ) < w' := by exact_mod_cast h'.1
  have hww : (w : ℝ) < w' := by exact_mod_cast hlt
  -- at the time `π / w'` the angle `π` is reached for the first time for `w'`, but not for `w`
  obtain ⟨r, hr, e0, e1, -⟩ := h.exists_coord (π / w')
  obtain ⟨r', hr', e0', e1', -⟩ := h'.exists_coord (π / w')
  rw [mul_div_cancel₀ _ hw'.ne', sin_pi, mul_zero] at e1'
  have hs : 0 < sin (w * (π / w')) := by
    refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [← mul_div_assoc, div_lt_iff₀ hw', mul_comm]
    exact mul_lt_mul_of_pos_left hww pi_pos
  have : 0 < r * sin (w * (π / w')) := mul_pos hr hs
  linarith

end Published2.SolidTorusBraid
