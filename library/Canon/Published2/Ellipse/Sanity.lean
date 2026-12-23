import Canon.Published2.Ellipse
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Tests for filled ellipses

The degenerate cases, the equation in Cartesian coordinates, and the ellipses with the foci `2` and
`-2` as images of strips under `2 cos`.
-/

namespace Published2.EllipseSanity

open Complex

variable {f g z : ℂ} {a : ℝ}

/-- The order of the foci does not matter. -/
theorem filledEllipse_comm : filledEllipse f g a = filledEllipse g f a := by
  ext z
  simp only [filledEllipse, Set.mem_ofPred_eq, add_comm]

/-- With equal foci the ellipse is a disc, and the semi-axis is its radius. -/
theorem filledEllipse_self : filledEllipse f f a = Metric.closedBall f a := by
  ext z
  simp only [filledEllipse, Set.mem_ofPred_eq, Metric.mem_closedBall]
  constructor <;> intro h <;> linarith

/-- If `2 * a` is the distance of the foci, only the segment between them is left. -/
theorem filledEllipse_eq_segment (h : 2 * a = dist f g) : filledEllipse f g a = segment ℝ f g := by
  ext z
  rw [mem_segment_iff_wbtw, ← dist_add_dist_eq_iff]
  simp only [filledEllipse, Set.mem_ofPred_eq, h]
  rw [dist_comm z f]
  exact ⟨fun h => h.antisymm (dist_triangle _ _ _), fun h => h.le⟩

/-- If `2 * a` is less than the distance of the foci, the set is empty. -/
theorem filledEllipse_eq_empty (h : 2 * a < dist f g) : filledEllipse f g a = ∅ := by
  ext z
  simp only [filledEllipse, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
  rw [dist_comm z f]
  exact h.trans_le (dist_triangle _ _ _)

/-- In Cartesian coordinates `x` and `y`, the filled ellipse with the foci `±c` and the major
semi-axis `a` is given by `x² / a² + y² / b² ≤ 1`, where `b = √(a² - c²)` is the minor semi-axis. -/
theorem mem_filledEllipse_iff {b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ^ 2 = b ^ 2 + c ^ 2) :
    z ∈ filledEllipse c (-c) a ↔ z.re ^ 2 / a ^ 2 + z.im ^ 2 / b ^ 2 ≤ 1 := by
  have hp : dist z c ^ 2 = (z.re - c) ^ 2 + z.im ^ 2 := by
    rw [dist_eq, ← normSq_eq_norm_sq, normSq_apply]
    simp
    ring
  have hq : dist z (-c) ^ 2 = (z.re + c) ^ 2 + z.im ^ 2 := by
    rw [dist_eq, ← normSq_eq_norm_sq, normSq_apply]
    simp
    ring
  have hp0 : 0 ≤ dist z c := dist_nonneg
  have hq0 : 0 ≤ dist z (-c) := dist_nonneg
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_one (by positivity)]
  simp only [filledEllipse, Set.mem_ofPred_eq]
  generalize dist z c = p at *
  generalize dist z (-c) = q at *
  generalize z.re = x at *
  generalize z.im = y at *
  have hpq : (p * q) ^ 2 = (x ^ 2 + y ^ 2 + c ^ 2) ^ 2 - 4 * x ^ 2 * c ^ 2 := by
    rw [mul_pow, hp, hq]
    ring
  have hc : c ^ 2 = a ^ 2 - b ^ 2 := by linarith
  constructor
  · intro hs
    have h1 : p * q ≤ 2 * a ^ 2 - (x ^ 2 + y ^ 2 + c ^ 2) := by nlinarith
    have h2 : (p * q) ^ 2 ≤ (2 * a ^ 2 - (x ^ 2 + y ^ 2 + c ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [hpq, hc] at h2
    nlinarith
  · intro hs
    have h0 : x ^ 2 + y ^ 2 ≤ a ^ 2 := by
      have : b ^ 2 * (x ^ 2 + y ^ 2) ≤ b ^ 2 * a ^ 2 := by nlinarith [sq_nonneg (c * y)]
      exact le_of_mul_le_mul_left this (by positivity)
    have h1 : (p * q) ^ 2 ≤ (2 * a ^ 2 - (x ^ 2 + y ^ 2 + c ^ 2)) ^ 2 := by
      rw [hpq, hc]
      nlinarith
    have h2 : p * q ≤ 2 * a ^ 2 - (x ^ 2 + y ^ 2 + c ^ 2) :=
      le_of_sq_le_sq h1 (by nlinarith [sq_nonneg b])
    exact le_of_sq_le_sq (by nlinarith) (by positivity)

/-- The sum of the distances of `2 cos σ` to `2` and `-2`. -/
theorem dist_two_cos (σ : ℂ) :
    dist (2 * cos σ) 2 + dist (2 * cos σ) (-2) = 4 * Real.cosh σ.im := by
  obtain ⟨w, rfl⟩ : ∃ w, σ = 2 * w := ⟨σ / 2, by ring⟩
  have h1 : 2 * cos (2 * w) - 2 = -4 * sin w ^ 2 := by rw [cos_two_mul, cos_sq']; ring
  have h2 : 2 * cos (2 * w) - -2 = 4 * cos w ^ 2 := by rw [cos_two_mul]; ring
  rw [dist_eq, dist_eq, h1, h2, norm_mul, norm_mul, norm_pow, norm_pow, ← normSq_eq_norm_sq,
    ← normSq_eq_norm_sq, sin_eq w, cos_eq w, normSq_apply, normSq_apply]
  simp [← ofReal_cos, ← ofReal_sin, ← ofReal_cosh, ← ofReal_sinh, Real.cosh_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq w.re]

/-- The image of the strip `|Im σ| ≤ η` under `2 cos` is the filled ellipse with the foci `2` and
`-2` and the major semi-axis `2 cosh η`. -/
theorem image_two_cos_strip {η : ℝ} (hη : 0 ≤ η) :
    (fun σ : ℂ => 2 * cos σ) '' {σ | |σ.im| ≤ η} = filledEllipse 2 (-2) (2 * Real.cosh η) := by
  have key (σ : ℂ) : |σ.im| ≤ η ↔ 2 * cos σ ∈ filledEllipse 2 (-2) (2 * Real.cosh η) := by
    simp only [filledEllipse, Set.mem_ofPred_eq, dist_two_cos]
    rw [← abs_of_nonneg hη, ← Real.cosh_le_cosh, abs_of_nonneg hη]
    constructor <;> intro h <;> linarith
  ext z
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact (key σ).1 hσ
  · intro hz
    obtain ⟨σ, hσ⟩ := cos_surjective (z / 2)
    obtain rfl : 2 * cos σ = z := by rw [hσ]; ring
    exact ⟨σ, (key σ).2 hz, rfl⟩

end Published2.EllipseSanity
