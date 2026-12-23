/-
Tests for the inverse of a metric written in coordinates.
-/
import Canon.Lemmas.Links3.Riemannian.InverseMetric
import Canon.Published3.Riemannian.InverseMetric

/-!
# Tests for the inverse metric

* `∑ⱼ g^ij g_jk` is the identity matrix for a nondegenerate metric, and the matrix `g^ij` is
  symmetric.
* It raises indices: the vector that represents a linear form `φ` by `g` has the coordinates
  `∑ⱼ g^ij φ_j`.
* The Euclidean metric has `g^ij = δ_ij`; the metric `dr² + f(r)² dμ² + h(r)² dλ²` has the inverse
  `diag(1, 1/f², 1/h²)`; the constant metric `2 dx² + 2 dx dy + dy²` of the plane has
  `g¹¹ = 1`, `g¹² = -1` and `g²² = 2`.
* Multiplying the metric by `c` divides its inverse by `c`.
-/

namespace Published3.Riemannian.InverseMetricSanity

open _root_.Riemannian

variable {n : ℕ}
  {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {y : EuclideanSpace ℝ (Fin n)}

/-- `∑ⱼ g^ij g_jk` is `1` for `i = k` and `0` otherwise. -/
theorem sum_mul_eq_one (hg : ∀ u v, g y u v = g y v u) (hp : ∀ u, u ≠ 0 → 0 < g y u u)
    (i k : Fin n) :
    ∑ j, inverseMetric g y i j * g y (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) =
      if i = k then 1 else 0 :=
  sum_inverseMetric_mul hg hp i k

/-- The inverse metric is symmetric. -/
theorem inverseMetric_symm (hg : ∀ u v, g y u v = g y v u) (i j : Fin n) :
    inverseMetric g y i j = inverseMetric g y j i :=
  inverseMetric_comm hg i j

/-- The inverse metric raises indices: the vector `v` with `g(v, w) = φ(w)` for all `w` has the
coordinates `vⁱ = ∑ⱼ g^ij φ_j`. -/
theorem raises_index (hg : ∀ u v, g y u v = g y v u)
    (hp : ∀ u, u ≠ 0 → 0 < g y u u) {φ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : ∀ w, g y v w = φ w) (i : Fin n) :
    v i = ∑ j, inverseMetric g y i j * φ (EuclideanSpace.single j 1) :=
  coord_eq_sum_inverseMetric hg hp hv i

/-- The inverse of the Euclidean metric is the identity matrix. -/
theorem inverseMetric_euclidean (y : EuclideanSpace ℝ (Fin n)) :
    inverseMetric (fun _ => innerSL ℝ) y = 1 :=
  inverseMetric_innerSL y

/-- The inverse of the metric `dr² + f(r)² dμ² + h(r)² dλ²` is `diag(1, 1/f², 1/h²)`. -/
theorem inverseMetric_warped {f h : ℝ → ℝ} {y : EuclideanSpace ℝ (Fin 3)} (hf : f (y 0) ≠ 0)
    (hh : h (y 0) ≠ 0) :
    inverseMetric (warpedMetric f h) y =
      Matrix.diagonal ![1, 1 / f (y 0) ^ 2, 1 / h (y 0) ^ 2] :=
  inverseMetric_warpedMetric hf hh

/-- The constant metric `2 dx² + 2 dx dy + dy²` of the plane has `g¹¹ = 1`, `g¹² = -1` and
`g²² = 2`. -/
theorem inverseMetric_oblique {g : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hg : ∀ y u v, g y u v = 2 * (u 0 * v 0) + u 0 * v 1 + u 1 * v 0 + u 1 * v 1)
    (y : EuclideanSpace ℝ (Fin 2)) : inverseMetric g y = !![1, -1; -1, 2] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hg] <;> norm_num

/-- Multiplying the metric by `c` divides its inverse by `c`. -/
theorem inverseMetric_const_smul {c : ℝ} (hg : ∀ u v, g y u v = g y v u)
    (hp : ∀ u, u ≠ 0 → 0 < g y u u) (hc : c ≠ 0) :
    inverseMetric (fun z => c • g z) y = c⁻¹ • inverseMetric g y := by
  refine Matrix.inv_eq_left_inv ?_
  have h : (Matrix.of fun i j => (c • g y) (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)) = c • Matrix.of fun i j => g y (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) := by
    ext i j
    simp
  rw [h, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_metric_ne_zero hg hp))

end Published3.Riemannian.InverseMetricSanity
