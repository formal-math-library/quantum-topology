/-
Tests for the comparison angle of three points of a metric space.
-/
import Canon.Published3.Geometry.ComparisonAngle
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# Tests for the comparison angle

* The comparison angle is the angle of every Euclidean triangle with the same sides. In a Euclidean
  space it is the angle itself.
* The law of cosines holds, the angle does not change when the two other points are exchanged,
  and it is `π` exactly when the vertex lies between them.
* Examples: three points at the same distance from each other have the comparison angle `π / 3`,
  and on the line the comparison angle at `0` of `1` and `2` is zero.
-/

namespace Published3.ComparisonAngleSanity

open EuclideanGeometry

variable {X : Type*} [MetricSpace X] {p y q : X}
  {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- The comparison angle is the angle of a Euclidean triangle with the same sides. -/
theorem comparisonAngle_eq_angle_of_dist_eq {p' y' q' : P} (h₁ : dist p' y' = dist p y)
    (h₂ : dist q' y' = dist q y) (h₃ : dist p' q' = dist p q) : comparisonAngle p y q = ∠ p' y' q' := by
  have h : inner ℝ (p' -ᵥ y') (q' -ᵥ y') =
      (dist p y ^ 2 + dist q y ^ 2 - dist p q ^ 2) / 2 := by
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub,
      h₁, h₂, h₃]
    ring
  rw [comparisonAngle, EuclideanGeometry.angle, InnerProductGeometry.angle, h,
    ← dist_eq_norm_vsub, ← dist_eq_norm_vsub, h₁, h₂, div_div, mul_assoc]

/-- In a Euclidean space the comparison angle is the angle. -/
theorem comparisonAngle_eq_angle (p y q : P) : comparisonAngle p y q = ∠ p y q :=
  comparisonAngle_eq_angle_of_dist_eq rfl rfl rfl

/-- The quotient in the law of cosines lies between `-1` and `1`, by the triangle inequality. -/
private theorem abs_cosine_le (hp : p ≠ y) (hq : q ≠ y) :
    -1 ≤ (dist p y ^ 2 + dist q y ^ 2 - dist p q ^ 2) / (2 * dist p y * dist q y) ∧
      (dist p y ^ 2 + dist q y ^ 2 - dist p q ^ 2) / (2 * dist p y * dist q y) ≤ 1 := by
  have h1 := dist_pos.2 hp
  have h2 := dist_pos.2 hq
  have h3 : dist p q ≤ dist p y + dist q y := dist_comm q y ▸ dist_triangle p y q
  have h4 : dist p y ≤ dist p q + dist q y := dist_triangle p q y
  have h5 : dist q y ≤ dist p q + dist p y := dist_comm q p ▸ dist_triangle q p y
  have h6 := dist_nonneg (x := p) (y := q)
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> nlinarith

/-- The **law of cosines** for the comparison angle. -/
theorem dist_sq_eq (hp : p ≠ y) (hq : q ≠ y) :
    dist p q ^ 2 = dist p y ^ 2 + dist q y ^ 2 -
      2 * dist p y * dist q y * Real.cos (comparisonAngle p y q) := by
  have h1 := (dist_pos.2 hp).ne'
  have h2 := (dist_pos.2 hq).ne'
  rw [comparisonAngle, Real.cos_arccos (abs_cosine_le hp hq).1 (abs_cosine_le hp hq).2]
  field_simp
  ring

/-- The comparison angle does not change when the two other points are exchanged. -/
theorem comparisonAngle_comm (p y q : X) : comparisonAngle p y q = comparisonAngle q y p := by
  rw [comparisonAngle, comparisonAngle, dist_comm q p, add_comm, mul_right_comm]

/-- The comparison angle is `π` exactly when the vertex lies between the two other points. -/
theorem comparisonAngle_eq_pi_iff (hp : p ≠ y) (hq : q ≠ y) :
    comparisonAngle p y q = Real.pi ↔ dist p y + dist y q = dist p q := by
  have h1 := dist_pos.2 hp
  have h2 := dist_pos.2 hq
  have h3 := dist_nonneg (x := p) (y := q)
  rw [comparisonAngle, Real.arccos_eq_pi, div_le_iff₀ (by positivity), dist_comm y q]
  refine ⟨fun h => le_antisymm ?_ (dist_comm q y ▸ dist_triangle p y q), fun h => ?_⟩
  · nlinarith
  · rw [← h]
    nlinarith

/-- Three points at the same distance from each other have the comparison angle `π / 3`. -/
theorem comparisonAngle_equilateral {r : ℝ} (hr : 0 < r) (h₁ : dist p y = r) (h₂ : dist q y = r)
    (h₃ : dist p q = r) : comparisonAngle p y q = Real.pi / 3 := by
  have h : (r ^ 2 + r ^ 2 - r ^ 2) / (2 * r * r) = Real.cos (Real.pi / 3) := by
    rw [Real.cos_pi_div_three]
    field_simp
    ring
  rw [comparisonAngle, h₁, h₂, h₃, h, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- On the line the comparison angle at `0` of `1` and `2` is zero. -/
theorem comparisonAngle_line : comparisonAngle (1 : ℝ) 0 2 = 0 := by
  rw [comparisonAngle, Real.arccos_eq_zero]
  norm_num [Real.dist_eq]

end Published3.ComparisonAngleSanity
