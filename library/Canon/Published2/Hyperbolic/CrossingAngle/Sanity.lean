import Canon.Published2.Hyperbolic.CrossingAngle
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Tests for the angle of two crossing geodesics

The angle is that of the two half-circles at the point where they cross, and isometries keep it.
-/

namespace Published2.Hyperbolic.CrossingAngleSanity

open Real

variable {x y x' y' : ℝ}

/-- The cross-ratio lies between `0` and `1`. -/
theorem crossRatio_mem (h1 : x < x') (h2 : x' < y) (h3 : y < y') :
    (x' - x) * (y' - y) / ((y - x) * (y' - x')) ∈ Set.Ioo (0 : ℝ) 1 := by
  have h4 : 0 < x' - x := by linarith
  have h5 : 0 < y' - y := by linarith
  have h6 : 0 < y - x' := by linarith
  have h7 : 0 < (y - x) * (y' - x') := mul_pos (by linarith) (by linarith)
  refine ⟨by positivity, (div_lt_one h7).2 ?_⟩
  nlinarith [mul_pos h6 (by linarith : 0 < y' - x)]

/-- The angle lies between `0` and `π`, and its cosine in terms of the cross-ratio. -/
theorem crossingAngle_spec (h1 : x < x') (h2 : x' < y) (h3 : y < y') :
    crossingAngle x y x' y' ∈ Set.Ioo 0 π ∧ cos (crossingAngle x y x' y') =
      1 - 2 * ((x' - x) * (y' - y) / ((y - x) * (y' - x'))) := by
  obtain ⟨h4, h5⟩ := crossRatio_mem h1 h2 h3
  set r := (x' - x) * (y' - y) / ((y - x) * (y' - x')) with hr
  have h6 : √r < 1 := (sqrt_lt' one_pos).2 (by simpa using h5)
  have h7 : 0 < √r := sqrt_pos.2 h4
  rw [crossingAngle, ← hr]
  refine ⟨⟨mul_pos two_pos (arcsin_pos.2 h7), ?_⟩, ?_⟩
  · linarith [arcsin_lt_pi_div_two.2 h6]
  · rw [cos_two_mul, cos_arcsin, sq_sqrt (by rw [sq_sqrt h4.le]; linarith), sq_sqrt h4.le]
    ring

/-- **The angle of two circles.**  The half-lines from the crossing point `p` to the left end points
are perpendicular to the radii, so their angle is that of the radii. -/
theorem angle_eq_crossingAngle (h1 : x < x') (h2 : x' < y) (h3 : y < y') {p : ℂ}
    (hp : dist p ((x + y) / 2 : ℝ) = (y - x) / 2)
    (hp' : dist p ((x' + y') / 2 : ℝ) = (y' - x') / 2) :
    EuclideanGeometry.angle (((x + y) / 2 : ℝ) : ℂ) p (((x' + y') / 2 : ℝ) : ℂ) =
      crossingAngle x y x' y' := by
  obtain ⟨⟨h4, h5⟩, h6⟩ := crossingAngle_spec h1 h2 h3
  refine injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨h4.le, h5.le⟩ ?_
  have h7 := EuclideanGeometry.law_cos (((x + y) / 2 : ℝ) : ℂ) p (((x' + y') / 2 : ℝ) : ℂ)
  have h8 : dist (((x + y) / 2 : ℝ) : ℂ) ((x' + y') / 2 : ℝ) *
      dist (((x + y) / 2 : ℝ) : ℂ) ((x' + y') / 2 : ℝ) = ((x + y) / 2 - (x' + y') / 2) ^ 2 := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, norm_eq_abs, abs_mul_abs_self, sq]
  rw [h8, dist_comm _ p, dist_comm _ p, hp, hp'] at h7
  have h9 : y - x ≠ 0 := by linarith
  have h10 : y' - x' ≠ 0 := by linarith
  rw [h6]
  field_simp
  linarith

/-- **A right angle.**  The geodesics from `-1` to `1` and from `a` to `1 / a`, with `0 < a < 1`,
are perpendicular. -/
theorem crossingAngle_inv {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    crossingAngle (-1) 1 a a⁻¹ = π / 2 := by
  obtain ⟨⟨h2, h3⟩, h4⟩ := crossingAngle_spec (x := -1) (y := 1) (x' := a) (y' := a⁻¹) (by linarith)
    h1 ((one_lt_inv₀ h0).2 h1)
  refine injOn_cos ⟨h2.le, h3.le⟩ ⟨by positivity, by linarith [pi_pos]⟩ ?_
  rw [h4, cos_pi_div_two]
  have h5 : 1 - a ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

/-- **Invariance.**  An isometry `z ↦ (a z + b) / (c z + d)` of the upper half-plane without a pole
between the end points keeps the angle. -/
theorem crossingAngle_moebius {a b c d : ℝ} (h : a * d - b * c = 1) (hx : 0 < c * x + d)
    (hy : 0 < c * y + d) (hx' : 0 < c * x' + d) (hy' : 0 < c * y' + d) :
    crossingAngle ((a * x + b) / (c * x + d)) ((a * y + b) / (c * y + d))
      ((a * x' + b) / (c * x' + d)) ((a * y' + b) / (c * y' + d)) = crossingAngle x y x' y' := by
  have key {u v : ℝ} (hu : 0 < c * u + d) (hv : 0 < c * v + d) :
      (a * u + b) / (c * u + d) - (a * v + b) / (c * v + d) =
        (u - v) / ((c * u + d) * (c * v + d)) := by
    rw [div_sub_div _ _ hu.ne' hv.ne']
    congr 1
    linear_combination (u - v) * h
  rw [crossingAngle, crossingAngle, key hx' hx, key hy' hy, key hy hx, key hy' hx']
  generalize c * x + d = p at hx ⊢
  generalize c * y + d = q at hy ⊢
  generalize c * x' + d = p' at hx' ⊢
  generalize c * y' + d = q' at hy' ⊢
  congr 3
  field_simp

end Published2.Hyperbolic.CrossingAngleSanity
