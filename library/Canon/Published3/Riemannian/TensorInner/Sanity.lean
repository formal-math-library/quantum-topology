/-
Tests for the inner product of covariant tensors.
-/
import Canon.Lemmas.Links3.Riemannian.TensorInner
import Canon.Published3.Riemannian.InverseMetric.Sanity
import Canon.Published3.Riemannian.TensorInner
import Canon.Riemannian.Witnesses

/-!
# Tests for the inner product of covariant tensors

* In an orthonormal basis the inner product is the sum of the products of the components; it is
  positive definite.
* The inner product of the one-forms `g(u, ·)` and `g(v, ·)` is `g(u, v)`; the squared norm of the
  metric is the dimension; multiplying the metric by `c` divides the inner product of `m`-tensors by
  `c^m`.
* In the Euclidean plane `|dx + dy|² = 2`; in hyperbolic space `|dμ|² = e^{-2r}`.
-/

namespace Published3.Riemannian

open _root_.Riemannian (warpedMetric)

section General

variable {n m : ℕ}
  {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {y : EuclideanSpace ℝ (Fin n)}

/-- The inner product of two tensors is the sum over all families of indices of the products of
their components in an orthonormal basis `b₁, …, bₙ`. -/
theorem tensorInner_orthonormal {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : ∀ i j, g y (b i) (b j) = if i = j then 1 else 0) (S T : CovariantTensor n m) :
    tensorInner g S T y =
      ∑ K : Fin m → Fin n, S.toForm y (fun s => b (K s)) * T.toForm y fun s => b (K s) :=
  CovariantTensor.tensorInner_eq_sum hb S T

/-- The squared norm is positive definite. -/
theorem tensorNormSq_pos_iff (hs : ∀ u v, g y u v = g y v u) (hp : ∀ u, u ≠ 0 → 0 < g y u u)
    (S : CovariantTensor n m) : 0 < tensorNormSq g S y ↔ ∃ I, S I y ≠ 0 := by
  rw [(CovariantTensor.tensorNormSq_nonneg hs hp S).lt_iff_ne, ne_comm, ne_eq,
    CovariantTensor.tensorNormSq_eq_zero_iff hs hp, not_forall]

/-- The inner product of the one-forms `g(u, ·)` and `g(v, ·)` is `g(u, v)`. -/
theorem tensorInner_oneForm (hs : ∀ u v, g y u v = g y v u) (hp : ∀ u, u ≠ 0 → 0 < g y u u)
    (u v : EuclideanSpace ℝ (Fin n)) :
    tensorInner g (fun (I : Fin 1 → Fin n) z => g z u (EuclideanSpace.single (I 0) 1))
      (fun I z => g z v (EuclideanSpace.single (I 0) 1)) y = g y u v := by
  obtain ⟨b, hb⟩ := CovariantTensor.exists_orthonormal hs hp
  have h : ∀ u w, CovariantTensor.toForm
      (fun (I : Fin 1 → Fin n) z => g z u (EuclideanSpace.single (I 0) 1)) y w = g y u (w 0) :=
    fun u w => by
      rw [CovariantTensor.toForm_apply]
      conv_rhs => rw [← CovariantTensor.sum_smul_single (w 0), map_sum]
      rw [← (Equiv.funUnique (Fin 1) (Fin n)).symm.sum_comp]
      simp [mul_comm]
  have hr : ∀ v k, g y v (b k) = b.repr v k := fun v k => by
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp [hb]
  rw [CovariantTensor.tensorInner_eq_sum hb, ← (Equiv.funUnique (Fin 1) (Fin n)).symm.sum_comp]
  conv_rhs => rw [← b.sum_repr v, map_sum]
  simp [h, hr v, mul_comm]

/-- The squared norm of the metric is the dimension. -/
theorem tensorNormSq_metric (hs : ∀ u v, g y u v = g y v u) (hp : ∀ u, u ≠ 0 → 0 < g y u u) :
    tensorNormSq g (fun (I : Fin 2 → Fin n) z =>
      g z (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1)) y = n := by
  obtain ⟨b, hb⟩ := CovariantTensor.exists_orthonormal hs hp
  have h : ∀ w, CovariantTensor.toForm (fun (I : Fin 2 → Fin n) z =>
      g z (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1)) y w = g y (w 0) (w 1) :=
    fun w => by
      rw [CovariantTensor.toForm_apply, CovariantTensor.form_eq_sum,
        ← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
      simp [mul_comm]
  rw [tensorNormSq, CovariantTensor.tensorInner_eq_sum hb,
    ← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
  simp [h, hb]

/-- Multiplying the metric by `c` divides the inner product of `m`-tensors by `c^m`. -/
theorem tensorInner_const_smul {c : ℝ} (hs : ∀ u v, g y u v = g y v u)
    (hp : ∀ u, u ≠ 0 → 0 < g y u u) (hc : c ≠ 0) (S T : CovariantTensor n m) :
    tensorInner (fun z => c • g z) S T y = (c ^ m)⁻¹ * tensorInner g S T y := by
  simp [tensorInner, InverseMetricSanity.inverseMetric_const_smul hs hp hc, Finset.prod_mul_distrib,
    mul_assoc, Finset.mul_sum]

end General

/-- In the Euclidean plane `|dx + dy|² = 2`. -/
theorem tensorNormSq_flat (y : EuclideanSpace ℝ (Fin 2)) :
    tensorNormSq (fun _ => innerSL ℝ) (fun (_ : Fin 1 → Fin 2) _ => 1) y = 2 := by
  have hb : ∀ i j : Fin 2, innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j 1) =
      if i = j then 1 else 0 := fun i j => by
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]
    simp
  rw [tensorNormSq, CovariantTensor.tensorInner_eq_sum hb]
  simp [CovariantTensor.toForm_single]

/-- In hyperbolic space `dr² + e^{2r} (dμ² + dλ²)` the one-form `dμ` has the squared norm `e^{-2r}`.
-/
theorem tensorNormSq_hyperbolic (y : EuclideanSpace ℝ (Fin 3)) :
    tensorNormSq (warpedMetric Real.exp Real.exp)
      (fun (I : Fin 1 → Fin 3) _ => if I 0 = 1 then 1 else 0) y = (Real.exp (y 0) ^ 2)⁻¹ := by
  have h : inverseMetric (warpedMetric Real.exp Real.exp) y =
      Matrix.diagonal ![1, (Real.exp (y 0) ^ 2)⁻¹, (Real.exp (y 0) ^ 2)⁻¹] := by
    rw [inverseMetric, Matrix.inv_eq_left_inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_mul, Riemannian.warpedMetric_apply]
  simp only [tensorNormSq, tensorInner]
  rw [← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp]
  simp_rw [← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp]
  simp [h]

end Published3.Riemannian
