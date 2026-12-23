import Canon.Published3.Geometry.GromovProduct
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Tests for the Gromov product

* On the real line the product is the distance from the base point to the interval between the two
  points.
* The three products of a triangle are the lengths of the legs of the tripod with the same
  distances.
* Bounds, the case of equality with zero, change of the base point, invariance under isometries.
* Values on the real line and in the Euclidean plane.
* The real line is hyperbolic with the constant zero.
-/

namespace Published3.gromovProduct.Sanity

variable {X : Type*} [PseudoMetricSpace X] (p q x y z : X)

/-- The product of two points does not depend on their order. -/
theorem comm : gromovProduct p x y = gromovProduct p y x := by
  unfold gromovProduct
  rw [dist_comm x y, add_comm]

/-- The product of a point with itself is its distance from the base point, and the product with the
base point is zero. -/
theorem self_and_base : gromovProduct p x x = dist p x ∧ gromovProduct p p x = 0 := by
  unfold gromovProduct
  constructor <;> simp

/-- The product lies between `0` and the distances of the two points from the base point. -/
theorem mem_Icc : gromovProduct p x y ∈ Set.Icc 0 (min (dist p x) (dist p y)) := by
  unfold gromovProduct
  have h1 := dist_triangle_left x y p
  have h2 := dist_triangle p x y
  have h3 := dist_triangle p y x
  rw [dist_comm y x] at h3
  exact ⟨by linarith, le_min (by linarith) (by linarith)⟩

/-- The product is zero exactly when the base point lies between the two points. -/
theorem eq_zero_iff : gromovProduct p x y = 0 ↔ dist x p + dist p y = dist x y := by
  unfold gromovProduct
  rw [dist_comm x p]
  constructor <;> intro h <;> linarith

/-- The product is at most the distance from the base point to every point between `x` and `y`. -/
theorem le_dist_of_between (hz : dist x z + dist z y = dist x y) :
    gromovProduct p x y ≤ dist p z := by
  unfold gromovProduct
  have h1 := dist_triangle p z x
  have h2 := dist_triangle p z y
  rw [dist_comm z x] at h1
  linarith

/-- Moving the base point changes the product by at most the distance. -/
theorem abs_sub_le : |gromovProduct p x y - gromovProduct q x y| ≤ dist p q := by
  unfold gromovProduct
  have h1 := abs_le.1 (abs_dist_sub_le p q x)
  have h2 := abs_le.1 (abs_dist_sub_le p q y)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Tripods.** The products of a triangle at its three corners are the only numbers `a`, `b`, `c`
for which `a + b`, `b + c` and `a + c` are the distances of `x`, `y` and `z`: the legs of the tripod
with three ends at these distances. -/
theorem tripod (a b c : ℝ) :
    (a + b = dist x y ∧ b + c = dist y z ∧ a + c = dist x z) ↔
      a = gromovProduct x y z ∧ b = gromovProduct y x z ∧ c = gromovProduct z x y := by
  unfold gromovProduct
  rw [dist_comm y x, dist_comm z x, dist_comm z y]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Isometries preserve the product. -/
theorem map_isometry {Y : Type*} [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) :
    gromovProduct (f p) (f x) (f y) = gromovProduct p x y := by
  unfold gromovProduct
  rw [hf.dist_eq, hf.dist_eq, hf.dist_eq]

/-- **The real line.** The product of two real numbers is the distance from the base point to the
interval between them. -/
theorem real_eq_infDist (p x y : ℝ) :
    gromovProduct p x y = Metric.infDist p (Set.uIcc x y) := by
  apply le_antisymm
  · rw [Metric.le_infDist Set.nonempty_uIcc]
    intro z hz
    refine le_dist_of_between p x y z ?_
    rw [Set.mem_uIcc] at hz
    rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
  · suffices h : ∃ z ∈ Set.uIcc x y, dist p z = gromovProduct p x y by
      obtain ⟨z, hz, h⟩ := h
      exact h ▸ Metric.infDist_le_dist_of_mem hz
    wlog hxy : x ≤ y generalizing x y
    · rw [Set.uIcc_comm, comm]
      exact this y x (le_of_not_ge hxy)
    unfold gromovProduct
    simp only [Real.dist_eq, Set.uIcc_of_le hxy]
    rw [abs_of_nonpos (sub_nonpos.2 hxy)]
    rcases le_total p x with h1 | h1
    · refine ⟨x, ⟨le_rfl, hxy⟩, ?_⟩
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
    · rcases le_total p y with h2 | h2
      · refine ⟨p, ⟨h1, h2⟩, ?_⟩
        rw [sub_self, abs_zero, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
        ring
      · refine ⟨y, ⟨hxy, le_rfl⟩, ?_⟩
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        ring

/-- On the real line `(3 | 5)_0 = 3` and `(-1 | 2)_0 = 0`. -/
theorem real_values : gromovProduct (0 : ℝ) 3 5 = 3 ∧ gromovProduct (0 : ℝ) (-1) 2 = 0 := by
  unfold gromovProduct
  simp only [Real.dist_eq]
  constructor <;> norm_num

/-- In the Euclidean plane the two unit vectors of the axes have the product `1 - √2 / 2` at the
origin, which is less than the distance `√2 / 2` from the origin to the segment between them. -/
theorem plane_value :
    gromovProduct (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 1 1) = 1 - √2 / 2 := by
  unfold gromovProduct
  rw [dist_zero_left, dist_zero_left, EuclideanSpace.dist_eq]
  simp
  norm_num
  ring

/-- The right-angled triangle with sides `3`, `4` and `5`: the Gromov product at the right angle is
`1`, the radius of the inscribed circle. -/
theorem right_triangle :
    gromovProduct (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[3, 0] !₂[0, 4] = 1 := by
  have h5 : √(3 ^ 2 + 4 ^ 2 : ℝ) = 5 := by
    rw [show (3 ^ 2 + 4 ^ 2 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h4 : √(4 ^ 2 : ℝ) = 4 := Real.sqrt_sq (by norm_num)
  have h3 : √(3 ^ 2 : ℝ) = 3 := Real.sqrt_sq (by norm_num)
  simp only [gromovProduct, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  simp [h5, h4, h3]
  norm_num

/-- The line is hyperbolic in the sense of Gromov, with the constant zero: of the three Gromov
products of three points the two smallest ones are equal. -/
theorem min_le_of_real (p x y z : ℝ) :
    min (gromovProduct p x y) (gromovProduct p y z) ≤ gromovProduct p x z := by
  simp only [gromovProduct, Real.dist_eq, min_le_iff]
  rcases abs_cases (p - x) with h₁ | h₁ <;> rcases abs_cases (p - y) with h₂ | h₂ <;>
    rcases abs_cases (p - z) with h₃ | h₃ <;> rcases abs_cases (x - y) with h₄ | h₄ <;>
    rcases abs_cases (y - z) with h₅ | h₅ <;> rcases abs_cases (x - z) with h₆ | h₆ <;>
    first | (left; linarith) | (right; linarith)

end Published3.gromovProduct.Sanity
