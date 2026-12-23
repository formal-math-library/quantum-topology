/-
Tests for the quadratic expressions in the derivatives of the curvature.
-/
import Canon.Published3.Riemannian.CovariantTensor.Sanity
import Canon.Published3.Riemannian.CurvatureStarSum
import Canon.Published3.Riemannian.RiemannTensor.Sanity
import Canon.Published3.Riemannian.StarNotation.Sanity
import Canon.Published3.Riemannian.TensorNorm.Sanity

/-!
# Tests for the quadratic expressions in the derivatives of the curvature

* The function `|∇ⁱRm|²` is a sum of order `2 i`, and the sums of one order are closed under linear
  combinations.
* The bound `|C| ≤ c ∑_{i+j=k} |∇ⁱRm| |∇ʲRm|` that is used for the estimates of the derivatives.
* For a flat metric all sums vanish. In constant curvature the curvature tensor is parallel, so the
  sums of order `k > 0` vanish.
-/

namespace Published3.Riemannian

open _root_.Riemannian

variable {n : ℕ}

/-- In constant curvature the curvature tensor is parallel. -/
theorem covariantDerivative_riemannTensor_of_constant
    {g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hg : IsMetricOn g Set.univ) {κ : ℝ}
    (hκ : ∀ y u v, LinearIndependent ℝ ![u, v] → sectionalCurvature g y u v = κ) :
    covariantDerivative g (riemannTensor g) = 0 := by
  funext I y
  obtain ⟨G, hG⟩ : ∃ G : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ, ∀ i j z, G i j z =
      g z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Fin n → Fin n → ℝ, ∀ i k, Γ i k =
      christoffel g y (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single i 1) k :=
    ⟨_, fun _ _ => rfl⟩
  have hR : riemannTensor g = fun J z =>
      κ * (G (J 1) (J 2) z * G (J 0) (J 3) z - G (J 0) (J 2) z * G (J 1) (J 3) z) := by
    funext J z
    have h := riemannTensor_of_constant hg (Set.mem_univ z) (hκ z) (J 0) (J 1) (J 2) (J 3)
    have hJ : ![J 0, J 1, J 2, J 3] = J := by
      funext s
      fin_cases s <;> rfl
    rw [hJ] at h
    simp only [h, hG]
  have hd : ∀ i j, DifferentiableAt ℝ (G i j) y := by
    intro i j
    have h := (hg.contDiffAt (Set.mem_univ y)).differentiableAt (by simp)
    rw [funext (hG i j)]
    exact (h.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)
  have hD : ∀ i j, fderiv ℝ (G i j) y (EuclideanSpace.single (I 0) 1) =
      ∑ k, Γ i k * G k j y + ∑ k, Γ j k * G i k y := by
    intro i j
    have h := covariantDerivative_metric hg.symm (hg.isInvertible (Set.mem_univ y))
      ((hg.contDiffAt (Set.mem_univ y)).differentiableAt (by simp)) ![I 0, i, j]
    rw [covariantDerivative_twoTensor, sub_eq_zero] at h
    simpa [hG, hΓ, funext (hG i j)] using h
  have hm : ∀ i j k l, fderiv ℝ (fun z => κ * (G j k z * G i l z - G i k z * G j l z)) y
      (EuclideanSpace.single (I 0) 1) =
      κ * ((G j k y * (∑ m, Γ i m * G m l y + ∑ m, Γ l m * G i m y) +
          G i l y * (∑ m, Γ j m * G m k y + ∑ m, Γ k m * G j m y)) -
        (G i k y * (∑ m, Γ j m * G m l y + ∑ m, Γ l m * G j m y) +
          G j l y * (∑ m, Γ i m * G m k y + ∑ m, Γ k m * G i m y))) := by
    intro i j k l
    have h := ((((hd j k).hasFDerivAt.mul (hd i l).hasFDerivAt).sub
      ((hd i k).hasFDerivAt.mul (hd j l).hasFDerivAt)).const_mul κ).fderiv
    have h1 := congrArg (· (EuclideanSpace.single (I 0) 1)) h
    simp only [smul_apply, sub_apply, add_apply, smul_eq_mul, hD] at h1
    exact h1
  obtain ⟨i, j, k, l, hI⟩ : ∃ i j k l, Fin.tail I = ![i, j, k, l] :=
    ⟨I 1, I 2, I 3, I 4, by funext s; fin_cases s <;> rfl⟩
  have h0 : ∀ m, Function.update ![i, j, k, l] 0 m = ![m, j, k, l] := fun m => by
    funext s; fin_cases s <;> rfl
  have h1 : ∀ m, Function.update ![i, j, k, l] 1 m = ![i, m, k, l] := fun m => by
    funext s; fin_cases s <;> rfl
  have h2 : ∀ m, Function.update ![i, j, k, l] 2 m = ![i, j, m, l] := fun m => by
    funext s; fin_cases s <;> rfl
  have h3 : ∀ m, Function.update ![i, j, k, l] 3 m = ![i, j, k, m] := fun m => by
    funext s; fin_cases s <;> rfl
  simp only [hR, covariantDerivative, Fin.sum_univ_four, ← hΓ, hI, h0, h1, h2, h3, hm,
    Matrix.cons_val]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_eq_zero fun m _ => by ring

/-- In constant curvature all covariant derivatives of the curvature tensor vanish. -/
theorem iteratedCovariantDerivative_riemannTensor_of_constant
    {g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hg : IsMetricOn g Set.univ) {κ : ℝ}
    (hκ : ∀ y u v, LinearIndependent ℝ ![u, v] → sectionalCurvature g y u v = κ) (i : ℕ) :
    iteratedCovariantDerivative g (riemannTensor g) (i + 1) = 0 := by
  induction i with
  | zero => exact covariantDerivative_riemannTensor_of_constant hg hκ
  | succ i ih =>
    rw [iteratedCovariantDerivative, ih]
    funext I y
    simp [covariantDerivative]

section Star

variable {T : Type*} {g : T → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {k l : ℕ}
  {C D : T → CovariantTensor n l}

/-- Example. A tensor of the form `∇ⁱRm * ∇ʲRm` is a sum of order `i + j`. -/
theorem isCurvatureStarSum_of_isStarProduct {i j : ℕ} (h : IsStarProduct g
      (fun t => iteratedCovariantDerivative (g t) (riemannTensor (g t)) i)
      (fun t => iteratedCovariantDerivative (g t) (riemannTensor (g t)) j) C) :
    IsCurvatureStarSum g (i + j) C := by
  classical
  refine ⟨fun p => if p = (i, j) then C else 0, fun p _ => ?_, ?_⟩
  · by_cases hp : p = (i, j)
    · subst hp
      simpa using h
    · have h0 : (fun p => if p = (i, j) then C else 0) p = 0 := if_neg hp
      rw [h0]
      exact Submodule.zero_mem _
  · simp

/-- Example. The function `|∇ⁱRm|²` is a sum of order `2 i`. -/
theorem isCurvatureStarSum_normSq (g : T → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (i : ℕ) :
    IsCurvatureStarSum g (2 * i) fun t (_ : Fin 0 → Fin n) =>
      tensorNormSq (g t) (iteratedCovariantDerivative (g t) (riemannTensor (g t)) i) := by
  rw [two_mul]
  exact isCurvatureStarSum_of_isStarProduct (isStarProduct_inner _ _)

/-- Property. The sums of order `k` are closed under linear combinations. -/
theorem isCurvatureStarSum_smul_add_smul (c d : ℝ) (hC : IsCurvatureStarSum g k C)
    (hD : IsCurvatureStarSum g k D) : IsCurvatureStarSum g k (c • C + d • D) := by
  obtain ⟨A, hA, rfl⟩ := hC
  obtain ⟨B, hB, rfl⟩ := hD
  refine ⟨fun p => c • A p + d • B p, fun p hp =>
    isStarProduct_smul_add_smul c d (hA p hp) (hB p hp), ?_⟩
  rw [Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum]

/-- Property. In constant curvature each sum of order `k + 1` vanishes: all its terms contain a
derivative of the curvature. -/
theorem isCurvatureStarSum_of_constant (hg : ∀ t, IsMetricOn (g t) Set.univ) {κ : T → ℝ}
    (hκ : ∀ t y u v, LinearIndependent ℝ ![u, v] → sectionalCurvature (g t) y u v = κ t)
    (h : IsCurvatureStarSum g (k + 1) C) : C = 0 := by
  obtain ⟨B, hB, rfl⟩ := h
  refine Finset.sum_eq_zero fun p hp => ?_
  funext t I y
  refine isContractionOf_eq_zero (hB p hp) (fun J => ?_) I
  have h0 : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    have := Finset.mem_antidiagonal.1 hp
    omega
  have key : ∀ i, i ≠ 0 → iteratedCovariantDerivative (g t) (riemannTensor (g t)) i = 0 :=
    fun i hi => by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      exact iteratedCovariantDerivative_riemannTensor_of_constant (hg t) (hκ t) i
  rcases h0 with h0 | h0
  · simp [tensorProduct, key _ h0]
  · simp [tensorProduct, key _ h0]

/-- Property. For a flat metric all sums vanish. -/
theorem isCurvatureStarSum_flat
    {B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (h : IsCurvatureStarSum (fun _ : T => fun _ => B) k C) : C = 0 := by
  obtain ⟨A, hA, rfl⟩ := h
  refine Finset.sum_eq_zero fun p hp => ?_
  funext t I y
  refine isContractionOf_eq_zero (hA p hp) (fun J => ?_) I
  have key : ∀ i, iteratedCovariantDerivative (fun _ => B) (riemannTensor fun _ => B) i = 0 := by
    intro i
    induction i with
    | zero =>
      funext J z
      simp [iteratedCovariantDerivative, riemannTensor, curvature, Constant.christoffel_eq_zero]
    | succ i ih =>
      rw [iteratedCovariantDerivative, ih]
      funext J z
      simp [covariantDerivative]
  simp [tensorProduct, key]

/-- Property. For a sum `C` of order `k` there is a constant `c`, which depends neither on the point
nor on the parameter, with `|C| ≤ c ∑_{i+j=k} |∇ⁱRm| |∇ʲRm|`. -/
theorem isCurvatureStarSum_estimate (h : IsCurvatureStarSum g k C) :
    ∃ c : ℝ, ∀ t y, (∀ u v, g t y u v = g t y v u) → (∀ u, u ≠ 0 → 0 < g t y u u) →
      tensorNorm (g t) (C t) y ≤ c * ∑ p ∈ Finset.antidiagonal k,
        tensorNorm (g t) (iteratedCovariantDerivative (g t) (riemannTensor (g t)) p.1) y *
        tensorNorm (g t) (iteratedCovariantDerivative (g t) (riemannTensor (g t)) p.2) y := by
  obtain ⟨B, hB, rfl⟩ := h
  have key : ∀ p : ℕ × ℕ, ∃ c : ℝ, 0 ≤ c ∧ (p ∈ Finset.antidiagonal k →
      ∀ t y, (∀ u v, g t y u v = g t y v u) → (∀ u, u ≠ 0 → 0 < g t y u u) →
      tensorNorm (g t) (B p t) y ≤ c *
        (tensorNorm (g t) (iteratedCovariantDerivative (g t) (riemannTensor (g t)) p.1) y *
        tensorNorm (g t) (iteratedCovariantDerivative (g t) (riemannTensor (g t)) p.2) y)) := by
    intro p
    by_cases hp : p ∈ Finset.antidiagonal k
    · obtain ⟨c, hc⟩ := isStarProduct_estimate (hB p hp)
      refine ⟨√|c|, Real.sqrt_nonneg _, fun _ t y hs hpos => ?_⟩
      have hA := CovariantTensor.tensorNormSq_nonneg hs hpos
        (iteratedCovariantDerivative (g t) (riemannTensor (g t)) p.1)
      have hA' := CovariantTensor.tensorNormSq_nonneg hs hpos
        (iteratedCovariantDerivative (g t) (riemannTensor (g t)) p.2)
      rw [tensorNorm, tensorNorm, tensorNorm, ← Real.sqrt_mul hA, ← Real.sqrt_mul (abs_nonneg c),
        ← mul_assoc]
      refine Real.sqrt_le_sqrt ((hc t y hs hpos).trans ?_)
      gcongr
      exact le_abs_self c
    · exact ⟨0, le_rfl, fun h => absurd h hp⟩
  choose c hc0 hc using key
  refine ⟨∑ p ∈ Finset.antidiagonal k, c p, fun t y hs hpos => ?_⟩
  have h0 : tensorNorm (g t) (0 : CovariantTensor n l) y = 0 :=
    (tensorNorm_eq_zero_iff hs hpos 0).2 fun _ => rfl
  rw [Finset.sum_apply]
  refine (Finset.le_sum_of_subadditive (fun S : CovariantTensor n l => tensorNorm (g t) S y) h0.le
    (tensorNorm_add_le hs hpos) _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => (hc p hp t y hs hpos).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  exact Finset.single_le_sum (fun q _ => hc0 q) hp

end Star

end Published3.Riemannian
