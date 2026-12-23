/-
Tests for the traceless Ricci tensor.
-/
import Canon.Lemmas.Links3.Riemannian.RoundSphere
import Canon.Lemmas.Links3.Riemannian.ScalarCurvatureSum
import Canon.Lemmas.Links3.Riemannian.TensorInner
import Canon.Published3.Riemannian.TracelessRicci

/-!
# Tests for the traceless Ricci tensor

* Its trace is zero, and it vanishes exactly where the Ricci tensor is a multiple of the metric.
* The squared norm of the Ricci tensor is `|Ric - (R/n) g|² + R²/n`.
* It vanishes on the unit sphere. For the metric `dr² + r² dμ² + r⁴ dλ²` at `r = 1` it is the
  diagonal tensor with the entries `2/3`, `2/3`, `-4/3`, of squared norm `8/3`.
-/

namespace Published3.Riemannian

open _root_.Riemannian (centralMetric ricci)

section General

variable {n : ℕ}
  {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {y : EuclideanSpace ℝ (Fin n)}

/-- The contraction of one index of the metric with the inverse metric. -/
private theorem sum_inverseMetric_metric (hs : ∀ u v, g y u v = g y v u)
    (hp : ∀ u, u ≠ 0 → 0 < g y u u) (j : Fin n) :
    ∑ k, inverseMetric g y j k *
      g y (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) = 1 := by
  have h := sum_inverseMetric_mul hs hp j j
  rw [if_pos rfl] at h
  exact (Finset.sum_congr rfl fun k _ => by rw [hs]).trans h

/-- The traceless Ricci tensor has trace zero. -/
theorem tracelessRicci_trace (hs : ∀ u v, g y u v = g y v u) (hp : ∀ u, u ≠ 0 → 0 < g y u u) :
    ∑ j, ∑ k, inverseMetric g y j k * tracelessRicci g ![j, k] y = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : ∀ j k, inverseMetric g y j k * tracelessRicci g ![j, k] y =
      inverseMetric g y j k * ricci g y (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) -
        scalarCurvature g y / n * (inverseMetric g y j k *
          g y (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) := fun j k => by
    simp only [tracelessRicci, ricciComponents, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_inverseMetric_metric hs hp]
  rw [← scalarCurvature_eq_sum_inverseMetric hs hp]
  have : (n : ℝ) ≠ 0 := by positivity
  simp
  field_simp
  ring

/-- The traceless Ricci tensor vanishes exactly where the Ricci tensor is a multiple of the metric.
-/
theorem tracelessRicci_eq_zero_iff (hs : ∀ u v, g y u v = g y v u)
    (hp : ∀ u, u ≠ 0 → 0 < g y u u) :
    (∀ I, tracelessRicci g I y = 0) ↔
      ∃ c, ∀ j k, ricci g y (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) =
        c * g y (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) := by
  refine ⟨fun h => ⟨scalarCurvature g y / n, fun j k => sub_eq_zero.1 (h ![j, k])⟩, ?_⟩
  rintro ⟨c, hc⟩ I
  have hn : (n : ℝ) ≠ 0 := by
    have : 0 < n := (I 0).pos
    positivity
  have hR : scalarCurvature g y = n * c := by
    rw [scalarCurvature_eq_sum_inverseMetric hs hp]
    simp only [hc, mul_left_comm _ c, ← Finset.mul_sum, sum_inverseMetric_metric hs hp]
    simp [mul_comm]
  rw [tracelessRicci, ricciComponents, hc, hR, mul_div_cancel_left₀ _ hn, sub_self]

/-- The squared norm of the Ricci tensor is the sum of the squared norm of the traceless Ricci
tensor and of `R²/n`. -/
theorem tensorNormSq_ricciComponents (hs : ∀ u v, g y u v = g y v u)
    (hp : ∀ u, u ≠ 0 → 0 < g y u u) :
    tensorNormSq g (ricciComponents g) y =
      tracelessRicciNormSq g y + scalarCurvature g y ^ 2 / n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [tracelessRicciNormSq, tensorNormSq, tensorInner, tracelessRicci, ricciComponents]
  obtain ⟨b, hb⟩ := CovariantTensor.exists_orthonormal hs hp
  have hsum : ∀ F : (Fin 2 → Fin n) → ℝ, ∑ K, F K = ∑ i, ∑ j, F ![i, j] := fun F => by
    rw [← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
    rfl
  have hform : ∀ (S : CovariantTensor n 2) i j, S.toForm y (fun s => b (![i, j] s)) =
      ∑ p, ∑ q, S ![p, q] y * (b i p * b j q) := fun S i j => by
    rw [CovariantTensor.toForm_apply, hsum]
    simp
  have htr : ∑ i, (tracelessRicci g).toForm y (fun s => b (![i, i] s)) = 0 := by
    rw [← tracelessRicci_trace hs hp]
    simp only [hform, CovariantTensor.inverseMetric_eq_sum hb, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hR : ∀ i j, (ricciComponents g).toForm y (fun s => b (![i, j] s)) =
      (tracelessRicci g).toForm y (fun s => b (![i, j] s)) +
        if i = j then scalarCurvature g y / n else 0 := fun i j => by
    have h := hb i j
    rw [CovariantTensor.form_eq_sum] at h
    rw [← mul_boole, ← h, hform, hform]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [tracelessRicci, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h0 : (n : ℝ) ≠ 0 := by positivity
  rw [tracelessRicciNormSq, tensorNormSq, tensorNormSq, CovariantTensor.tensorInner_eq_sum hb,
    CovariantTensor.tensorInner_eq_sum hb, hsum, hsum]
  have h2 : ∀ i j, (ricciComponents g).toForm y (fun s => b (![i, j] s)) *
      (ricciComponents g).toForm y (fun s => b (![i, j] s)) =
      (tracelessRicci g).toForm y (fun s => b (![i, j] s)) *
        (tracelessRicci g).toForm y (fun s => b (![i, j] s)) +
      if i = j then 2 * (scalarCurvature g y / n) *
        (tracelessRicci g).toForm y (fun s => b (![i, i] s)) + (scalarCurvature g y / n) ^ 2
      else 0 := fun i j => by
    rw [hR]
    split_ifs with hij
    · subst hij
      ring
    · ring
  simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    ← Finset.mul_sum, htr]
  simp
  field_simp

end General

/-- The traceless Ricci tensor of the unit sphere vanishes. -/
theorem tracelessRicci_sphere {n : ℕ} (I : Fin 2 → Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    tracelessRicci (centralMetric 1) I y = 0 := by
  have hn : (n : ℝ) ≠ 0 := by
    have : 0 < n := (I 0).pos
    positivity
  rw [tracelessRicci, ricciComponents, RoundSphere.ricci_eq, RoundSphere.scalarCurvature_eq,
    mul_div_cancel_left₀ _ hn, sub_self]

/-- The components of the traceless Ricci tensor of the metric `dr² + r² dμ² + r⁴ dλ²` at `r = 1`.
-/
theorem tracelessRicci_exampleMetric {y : EuclideanSpace ℝ (Fin 3)} (hy : y 0 = 1) :
    (Matrix.of fun i j => tracelessRicci exampleMetric ![i, j] y) =
      Matrix.diagonal ![2 / 3, 2 / 3, -(4 / 3)] := by
  ext i j
  rw [Matrix.of_apply, tracelessRicci, ricciComponents, ricci_exampleMetric hy,
    scalarCurvature_exampleMetric hy, exampleMetric_apply, hy]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- The squared norm of the traceless Ricci tensor of the metric `dr² + r² dμ² + r⁴ dλ²` is `8/3` at
`r = 1`. -/
theorem tracelessRicciNormSq_exampleMetric {y : EuclideanSpace ℝ (Fin 3)} (hy : y 0 = 1) :
    tracelessRicciNormSq exampleMetric y = 8 / 3 := by
  have h := fun i j => congrFun (congrFun (tracelessRicci_exampleMetric hy) i) j
  simp only [Matrix.of_apply] at h
  have hsum : ∀ F : (Fin 2 → Fin 3) → ℝ, ∑ K, F K = ∑ i, ∑ j, F ![i, j] := fun F => by
    rw [← (finTwoArrowEquiv (Fin 3)).symm.sum_comp, Fintype.sum_prod_type]
    rfl
  simp only [tracelessRicciNormSq, tensorNormSq, tensorInner, inverseMetric_exampleMetric hy, hsum,
    h, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply]
  simp [Fin.sum_univ_three, Matrix.diagonal]
  norm_num

end Published3.Riemannian
