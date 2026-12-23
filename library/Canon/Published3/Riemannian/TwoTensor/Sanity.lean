/-
Tests for the Ricci tensor in components, the composition of two-tensors and the action of the
curvature tensor on them.
-/
import Canon.Lemmas.Links3.Riemannian.WarpedExample
import Canon.Published3.Riemannian.TwoTensor

/-!
# Tests for the operations on covariant two-tensors

* The metric is a unit for the composition, which is associative; if `Ric = λ g` then
  `Ric ∘ Ric = λ² g`.
* The curvature tensor carries the metric to the Ricci tensor, and in a space of constant curvature
  `κ` it carries `S` to `κ (tr(S) g - S)`.
* The metric `dr² + r² dμ² + r⁴ dλ²` at `r = 1`: there `Ric = diag(-2, -2, -4)`, its square is
  `diag(4, 4, 16)` and the curvature tensor carries it to `diag(8, 8, 8)`, so the two terms of the
  evolution equation of the Ricci tensor are told apart.
* Two tensors that do not commute show the order of the composition.
-/

namespace Published3.Riemannian.TwoTensorSanity

open _root_.Riemannian

variable {n : ℕ}
  {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {y : EuclideanSpace ℝ (Fin n)}

/-- The metric itself as a covariant two-tensor, with the components `g_jk`. -/
noncomputable def metricComponents
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) : CovariantTensor n 2 :=
  fun I y => g y (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1)

/-- The metric is a right unit: `S ∘ g = S`. -/
theorem composeTwoTensors_metric (hg : ∀ u v, g y u v = g y v u)
    (hp : ∀ u, u ≠ 0 → 0 < g y u u) (S : CovariantTensor n 2) (j k : Fin n) :
    composeTwoTensors g S (metricComponents g) ![j, k] y = S ![j, k] y := by
  have h : ∀ p, ∑ q, inverseMetric g y p q * (S ![j, p] y * metricComponents g ![q, k] y) =
      S ![j, p] y * if p = k then 1 else 0 := fun p => by
    rw [← sum_inverseMetric_mul hg hp p k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by simp [metricComponents]; ring
  simp [composeTwoTensors, h]

/-- The metric is a left unit: `g ∘ S = S`. -/
theorem metric_composeTwoTensors (hg : ∀ u v, g y u v = g y v u)
    (hp : ∀ u, u ≠ 0 → 0 < g y u u) (S : CovariantTensor n 2) (j k : Fin n) :
    composeTwoTensors g (metricComponents g) S ![j, k] y = S ![j, k] y := by
  have h : ∀ q, ∑ p, inverseMetric g y p q * (metricComponents g ![j, p] y * S ![q, k] y) =
      (if j = q then 1 else 0) * S ![q, k] y := fun q => by
    rw [← sum_mul_inverseMetric hg hp j q, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by simp [metricComponents]; ring
  simp only [composeTwoTensors]
  rw [Finset.sum_comm]
  simp [h]

/-- In matrices the composite is the product `S g⁻¹ T`. -/
theorem composeTwoTensors_eq_mul (S T : CovariantTensor n 2) (j k : Fin n) :
    composeTwoTensors g S T ![j, k] y = ((Matrix.of fun a b => S ![a, b] y) * inverseMetric g y *
      Matrix.of fun a b => T ![a, b] y) j k := by
  simp only [composeTwoTensors, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by simp; ring

/-- The composition is associative. -/
theorem composeTwoTensors_assoc (S T V : CovariantTensor n 2) (j k : Fin n) :
    composeTwoTensors g (composeTwoTensors g S T) V ![j, k] y =
      composeTwoTensors g S (composeTwoTensors g T V) ![j, k] y := by
  rw [composeTwoTensors_eq_mul, composeTwoTensors_eq_mul]
  simp only [composeTwoTensors_eq_mul]
  change ((_ * _ * _) * _ * _ : Matrix _ _ ℝ) j k = (_ * _ * (_ * _ * _) : Matrix _ _ ℝ) j k
  simp only [Matrix.mul_assoc]

/-- If `Ric = c g`, then the square of the Ricci tensor is `c² g`. -/
theorem ricci_square_of_einstein (hg : ∀ u v, g y u v = g y v u)
    (hp : ∀ u, u ≠ 0 → 0 < g y u u) {c : ℝ} (h : ∀ u v, ricci g y u v = c * g y u v) (j k : Fin n) :
    composeTwoTensors g (ricciComponents g) (ricciComponents g) ![j, k] y =
      c ^ 2 * g y (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) := by
  have h1 := metric_composeTwoTensors hg hp (metricComponents g) j k
  simp only [composeTwoTensors, metricComponents, ricciComponents, h, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h1 ⊢
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by ring

/-- The curvature tensor carries the metric to the Ricci tensor. -/
theorem curvatureAction_metric (hg : ∀ u v, g y u v = g y v u)
    (hp : ∀ u, u ≠ 0 → 0 < g y u u) (j k : Fin n) :
    curvatureAction g (metricComponents g) ![j, k] y = ricciComponents g ![j, k] y := by
  have h : ∀ i (X : EuclideanSpace ℝ (Fin n)),
      ∑ l, inverseMetric g y i l * ∑ m, X m * metricComponents g ![m, l] y = X i := fun i X => by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ m, ∑ l, inverseMetric g y i l * (X m * metricComponents g ![m, l] y) =
        X m * if i = m then 1 else 0 := fun m => by
      rw [← sum_inverseMetric_mul hg hp i m, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by
        rw [hg (EuclideanSpace.single l 1)]
        simp [metricComponents]
        ring
    simp [this]
  simp only [curvatureAction, h]
  rfl

/-- In a space of constant curvature `κ` the curvature tensor carries `S` to `κ (tr(S) g - S)`. -/
theorem curvatureAction_constant (hg : ∀ u v, g y u v = g y v u)
    (hp : ∀ u, u ≠ 0 → 0 < g y u u) {κ : ℝ}
    (h : ∀ u v w, curvature g y u v w = κ • (g y v w • u - g y u w • v)) (S : CovariantTensor n 2)
    (j k : Fin n) :
    curvatureAction g S ![j, k] y =
      κ * ((∑ i, ∑ l, inverseMetric g y i l * S ![i, l] y) *
        g y (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) - S ![j, k] y) := by
  have h1 : ∀ i l, ∑ m, curvature g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      (EuclideanSpace.single k 1) m * S ![m, l] y =
      κ * (g y (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) * S ![i, l] y -
        g y (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) * S ![j, l] y) := fun i l => by
    simp [h, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_assoc]
  have h2 : ∑ i, ∑ l, inverseMetric g y i l *
      (g y (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) * S ![j, l] y) =
      S ![j, k] y := by
    rw [Finset.sum_comm]
    have : ∀ l, ∑ i, inverseMetric g y i l *
        (g y (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) * S ![j, l] y) =
        (if l = k then 1 else 0) * S ![j, l] y := fun l => by
      rw [← sum_inverseMetric_mul hg hp l k, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [inverseMetric_comm hg i l]; ring
    simp [this]
  simp only [curvatureAction, Matrix.cons_val_zero, Matrix.cons_val_one, h1]
  rw [mul_sub, ← h2]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

/-- The metric `dr² + r² dμ² + r⁴ dλ²` has at `r = 1` the Ricci tensor `diag(-2, -2, -4)`. -/
theorem ricciComponents_value {y : EuclideanSpace ℝ (Fin 3)} (hy : y 0 = 1) (j k : Fin 3) :
    ricciComponents exampleMetric ![j, k] y = if j = k then ![-2, -2, -4] j else 0 := by
  simp only [ricciComponents, ricci_exampleMetric hy]
  fin_cases j <;> fin_cases k <;> simp

/-- The square of this Ricci tensor is `diag(4, 4, 16)`. -/
theorem ricci_square_value {y : EuclideanSpace ℝ (Fin 3)} (hy : y 0 = 1) :
    composeTwoTensors exampleMetric (ricciComponents exampleMetric)
      (ricciComponents exampleMetric) ![0, 0] y = 4 ∧
      composeTwoTensors exampleMetric (ricciComponents exampleMetric)
        (ricciComponents exampleMetric) ![1, 1] y = 4 ∧
      composeTwoTensors exampleMetric (ricciComponents exampleMetric)
        (ricciComponents exampleMetric) ![2, 2] y = 16 := by
  simp [composeTwoTensors, ricciComponents, inverseMetric_exampleMetric hy, ricci_exampleMetric hy,
    Matrix.one_apply]
  norm_num

/-- At the same point the curvature tensor carries the Ricci tensor to `diag(8, 8, 8)`, which is not
the square of the Ricci tensor. -/
theorem curvatureAction_value {y : EuclideanSpace ℝ (Fin 3)} (hy : y 0 = 1) (j k : Fin 3) :
    curvatureAction exampleMetric (ricciComponents exampleMetric) ![j, k] y =
      if j = k then 8 else 0 := by
  simp only [curvatureAction, ricciComponents, inverseMetric_exampleMetric hy,
    ricci_exampleMetric hy, curvature_exampleMetric hy]
  fin_cases j <;> fin_cases k <;> simp [Fin.sum_univ_three, Matrix.one_apply] <;> norm_num

/-- The order of the composition: for the Euclidean metric `(dx ⊗ dy) ∘ (dy ⊗ dx)` is `dx ⊗ dx`, and
`(dy ⊗ dx) ∘ (dx ⊗ dy)` is `dy ⊗ dy`. -/
theorem composeTwoTensors_order (y : EuclideanSpace ℝ (Fin 2)) :
    composeTwoTensors (fun _ => innerSL ℝ) (fun I _ => if I = ![0, 1] then 1 else 0)
        (fun I _ => if I = ![1, 0] then 1 else 0) ![0, 0] y = 1 ∧
      composeTwoTensors (fun _ => innerSL ℝ) (fun I _ => if I = ![1, 0] then 1 else 0)
        (fun I _ => if I = ![0, 1] then 1 else 0) ![0, 0] y = 0 := by
  simp [composeTwoTensors, inverseMetric_innerSL, Matrix.one_apply]

end Published3.Riemannian.TwoTensorSanity
