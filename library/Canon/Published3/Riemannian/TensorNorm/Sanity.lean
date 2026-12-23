/-
Tests for the norm of covariant tensors.
-/
import Canon.Lemmas.Links3.Riemannian.TensorFrame
import Canon.Published3.Riemannian.TensorInner.Sanity
import Canon.Published3.Riemannian.TensorNorm

/-!
# Tests for the norm of covariant tensors

* In an orthonormal basis the norm is the Euclidean norm of the family of all components.
* It is a norm: `|c S| = |c| |S|`, `|S + T| ≤ |S| + |T|`, and `|S| = 0` only for `S = 0`;
  `|⟨S, T⟩| ≤ |S| |T|` and `|S ⊗ T| = |S| |T|`.
* The one-form `g(v, ·)` has the length of the vector `v` as its norm; the metric has the norm `√n`.
* In the Euclidean plane `|dx + dy| = √2`; in hyperbolic space `|dμ| = e^{-r}`.
-/

namespace Published3.Riemannian

variable {n m : ℕ}
  {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {y : EuclideanSpace ℝ (Fin n)}

/-- In an orthonormal basis the norm of a tensor is the Euclidean norm of the family of its
components. -/
theorem tensorNorm_orthonormal {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : ∀ i j, g y (b i) (b j) = if i = j then 1 else 0) (S : CovariantTensor n m) :
    tensorNorm g S y =
      ‖WithLp.toLp 2 fun K : Fin m → Fin n => S.toForm y fun s => b (K s)‖ := by
  rw [tensorNorm, tensorNormSq, tensorInner_orthonormal hb, EuclideanSpace.norm_eq]
  simp [sq]

/-- `|c S| = |c| |S|`. -/
theorem tensorNorm_smul (c : ℝ) (S : CovariantTensor n m) :
    tensorNorm g (c • S) y = |c| * tensorNorm g S y := by
  have h : tensorNormSq g (c • S) y = c ^ 2 * tensorNormSq g S y := by
    simp only [tensorNormSq, tensorInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
  rw [tensorNorm, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, tensorNorm]

/-- `|S + T| ≤ |S| + |T|`. -/
theorem tensorNorm_add_le (hs : ∀ u v, g y u v = g y v u) (hp : ∀ u, u ≠ 0 → 0 < g y u u)
    (S T : CovariantTensor n m) :
    tensorNorm g (S + T) y ≤ tensorNorm g S y + tensorNorm g T y := by
  obtain ⟨b, hb⟩ := CovariantTensor.exists_orthonormal hs hp
  rw [tensorNorm_orthonormal hb, tensorNorm_orthonormal hb, tensorNorm_orthonormal hb]
  refine le_of_eq_of_le ?_ (norm_add_le _ _)
  congr 1
  ext K
  simp [CovariantTensor.toForm_apply, add_mul, Finset.sum_add_distrib]

/-- The norm is zero only for the tensor zero. -/
theorem tensorNorm_eq_zero_iff (hs : ∀ u v, g y u v = g y v u) (hp : ∀ u, u ≠ 0 → 0 < g y u u)
    (S : CovariantTensor n m) : tensorNorm g S y = 0 ↔ ∀ I, S I y = 0 := by
  rw [tensorNorm, Real.sqrt_eq_zero (CovariantTensor.tensorNormSq_nonneg hs hp S),
    CovariantTensor.tensorNormSq_eq_zero_iff hs hp]

/-- The Cauchy–Schwarz inequality `|⟨S, T⟩| ≤ |S| |T|`. -/
theorem abs_tensorInner_le (hs : ∀ u v, g y u v = g y v u) (hp : ∀ u, u ≠ 0 → 0 < g y u u)
    (S T : CovariantTensor n m) :
    |tensorInner g S T y| ≤ tensorNorm g S y * tensorNorm g T y := by
  obtain ⟨b, hb⟩ := CovariantTensor.exists_orthonormal hs hp
  rw [tensorNorm_orthonormal hb, tensorNorm_orthonormal hb, tensorInner_orthonormal hb, mul_comm]
  refine le_of_eq_of_le ?_ (abs_real_inner_le_norm _ _)
  simp [PiLp.inner_apply]

/-- `|S ⊗ T| = |S| |T|`. -/
theorem tensorNorm_tensorProduct (hs : ∀ u v, g y u v = g y v u)
    (hp : ∀ u, u ≠ 0 → 0 < g y u u) {k : ℕ} (S : CovariantTensor n m) (T : CovariantTensor n k) :
    tensorNorm g (tensorProduct S T) y = tensorNorm g S y * tensorNorm g T y := by
  obtain ⟨P, hP⟩ := exists_inverseMetric_eq hs hp
  rw [tensorNorm, tensorNormSq_eq_frameNormSq hP, frameNormSq_tensorProduct,
    ← tensorNormSq_eq_frameNormSq hP, ← tensorNormSq_eq_frameNormSq hP,
    Real.sqrt_mul (CovariantTensor.tensorNormSq_nonneg hs hp S)]
  rfl

/-- The one-form `g(v, ·)` has the length of `v` as its norm. -/
theorem tensorNorm_oneForm (hs : ∀ u v, g y u v = g y v u) (hp : ∀ u, u ≠ 0 → 0 < g y u u)
    (v : EuclideanSpace ℝ (Fin n)) :
    tensorNorm g (fun (I : Fin 1 → Fin n) z => g z v (EuclideanSpace.single (I 0) 1)) y =
      √(g y v v) := by
  rw [tensorNorm, tensorNormSq, tensorInner_oneForm hs hp]

/-- The norm of the metric is `√n`. -/
theorem tensorNorm_metric (hs : ∀ u v, g y u v = g y v u) (hp : ∀ u, u ≠ 0 → 0 < g y u u) :
    tensorNorm g (fun (I : Fin 2 → Fin n) z =>
      g z (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1)) y = √n := by
  rw [tensorNorm, tensorNormSq_metric hs hp]

/-- In the Euclidean plane `|dx + dy| = √2`. -/
theorem tensorNorm_flat (y : EuclideanSpace ℝ (Fin 2)) :
    tensorNorm (fun _ => innerSL ℝ) (fun (_ : Fin 1 → Fin 2) _ => 1) y = √2 := by
  rw [tensorNorm, tensorNormSq_flat]

/-- In hyperbolic space `dr² + e^{2r} (dμ² + dλ²)` the one-form `dμ` has the norm `e^{-r}`. -/
theorem tensorNorm_hyperbolic (y : EuclideanSpace ℝ (Fin 3)) :
    tensorNorm (_root_.Riemannian.warpedMetric Real.exp Real.exp)
      (fun (I : Fin 1 → Fin 3) _ => if I 0 = 1 then 1 else 0) y = Real.exp (-y 0) := by
  rw [tensorNorm, tensorNormSq_hyperbolic, Real.exp_neg, ← inv_pow,
    Real.sqrt_sq (inv_nonneg.2 (Real.exp_nonneg _))]

end Published3.Riemannian
