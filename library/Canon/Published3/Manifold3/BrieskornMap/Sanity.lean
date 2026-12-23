import Canon.Manifold3.Brieskorn
import Canon.Published3.Manifold3.BrieskornMap
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tests for the equations of a Brieskorn link
-/

namespace Published3

open scoped ContDiff InnerProductSpace

variable {ι : Type*} [Fintype ι]

/-- The zeros are the points of the unit sphere on the hypersurface. -/
theorem brieskornMap_eq_zero_iff (p : ι → ℕ) (z : EuclideanSpace ℂ ι) :
    brieskornMap p z = 0 ↔ ‖z‖ = 1 ∧ ∑ i, z i ^ p i = 0 := by
  rw [brieskornMap, Prod.mk_eq_zero, sub_eq_zero,
    pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero]

/-- For three variables the zeros form the link of the library. -/
theorem preimage_brieskornMap_zero (p : Fin 3 → ℕ) :
    brieskornMap p ⁻¹' {0} = Manifold3.brieskornLink p :=
  Set.ext fun z => brieskornMap_eq_zero_iff p z

/-- For the exponents `(2, 3)` the value at the point `(2, 1)` is `(4, 5)`. -/
theorem brieskornMap_two_one : brieskornMap ![2, 3] (WithLp.toLp 2 ![2, 1]) = (4, 5) := by
  rw [brieskornMap, EuclideanSpace.norm_sq_eq]
  norm_num [Fin.sum_univ_two]

/-- The derivative at the point `z` sends the vector `v` to the pair of `2 Re ⟪z, v⟫` and
`∑ᵢ pᵢ zᵢ^(pᵢ - 1) vᵢ`. -/
theorem hasFDerivAt_brieskornMap (p : ι → ℕ) (z : EuclideanSpace ℂ ι) :
    ∃ D : EuclideanSpace ℂ ι →L[ℝ] ℝ × ℂ, HasFDerivAt (brieskornMap p) D z ∧
      ∀ v, D v = (2 * (⟪z, v⟫_ℂ).re, ∑ i, p i * z i ^ (p i - 1) * v i) := by
  set π : ι → EuclideanSpace ℂ ι →L[ℝ] ℂ := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℂ ι →L[ℂ] ℂ).restrictScalars ℝ
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℂ ι => ∑ i, ‖w i‖ ^ 2)
      (∑ i, 2 • (innerSL ℝ (z i)).comp (π i)) z :=
    HasFDerivAt.fun_sum fun i _ => HasFDerivAt.norm_sq (π i).hasFDerivAt
  have h2 : HasFDerivAt (fun w : EuclideanSpace ℂ ι => ∑ i, w i ^ p i)
      (∑ i, (p i • z i ^ (p i - 1)) • π i) z :=
    HasFDerivAt.fun_sum fun i _ => HasFDerivAt.pow (π i).hasFDerivAt (p i)
  refine ⟨_, ((h1.sub_const 1).prodMk h2).congr_of_eventuallyEq (.of_forall fun w => ?_),
    fun v => Prod.ext ?_ ?_⟩
  · rw [brieskornMap, EuclideanSpace.norm_sq_eq]
  · simp only [ContinuousLinearMap.prod_apply, sum_apply,
      smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      PiLp.inner_apply, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [two_nsmul, two_mul]
    rfl
  · simp only [ContinuousLinearMap.prod_apply, sum_apply,
      smul_apply, smul_eq_mul, nsmul_eq_mul]
    rfl

/-- **The regular value.**  For positive exponents the derivative is surjective at every zero. -/
theorem surjective_fderiv_brieskornMap {p : ι → ℕ} (hp : ∀ i, 1 ≤ p i) {z : EuclideanSpace ℂ ι}
    (hz : brieskornMap p z = 0) : Function.Surjective (fderiv ℝ (brieskornMap p) z) := by
  obtain ⟨D, hD, hv⟩ := hasFDerivAt_brieskornMap p z
  obtain ⟨hn, hs⟩ := (brieskornMap_eq_zero_iff p z).1 hz
  have hp0 : ∀ i, (p i : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (hp i))
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra! h
    have : z = 0 := by ext i; exact h i
    rw [this, norm_zero] at hn
    exact zero_ne_one hn
  rw [hD.fderiv]
  -- the vector `(zᵢ / pᵢ)` changes the first component only
  set u : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i => z i / p i
  have hu2 : ∑ i, p i * z i ^ (p i - 1) * u i = 0 := by
    rw [← hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (p i : ℂ) * z i ^ (p i - 1) * (z i / p i) = _
    rw [← Nat.sub_add_cancel (hp i), pow_succ, Nat.add_sub_cancel, Nat.sub_add_cancel (hp i)]
    field_simp [hp0 i]
  have hterm : ∀ i, ⟪z i, u i⟫_ℂ = ((‖z i‖ ^ 2 / p i : ℝ) : ℂ) := fun i => by
    change z i / p i * (starRingEnd ℂ) (z i) = _
    rw [div_mul_eq_mul_div, Complex.mul_conj']
    push_cast
    rfl
  have hu1 : 0 < (⟪z, u⟫_ℂ).re := by
    rw [PiLp.inner_apply, Finset.sum_congr rfl fun i _ => hterm i, ← Complex.ofReal_sum,
      Complex.ofReal_re]
    exact Finset.sum_pos' (fun i _ => by positivity)
      ⟨j, Finset.mem_univ j, div_pos (by positivity) (Nat.cast_pos.2 (hp j))⟩
  -- the conjugate gradient changes the second component
  set g : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i => (starRingEnd ℂ) (p i * z i ^ (p i - 1))
  have hg : ∑ i, p i * z i ^ (p i - 1) * g i ≠ 0 := by
    have h : ∀ i, p i * z i ^ (p i - 1) * g i = ((‖p i * z i ^ (p i - 1)‖ ^ 2 : ℝ) : ℂ) :=
      fun i => by
        change _ * (starRingEnd ℂ) _ = _
        rw [Complex.mul_conj']
        push_cast
        rfl
    rw [Finset.sum_congr rfl fun i _ => h i, ← Complex.ofReal_sum, Complex.ofReal_ne_zero]
    refine (Finset.sum_pos' (fun i _ => by positivity) ⟨j, Finset.mem_univ j, ?_⟩).ne'
    exact pow_pos (norm_pos_iff.2 (mul_ne_zero (hp0 j) (pow_ne_zero _ hj))) 2
  rintro ⟨r, w⟩
  set N := ∑ i, p i * z i ^ (p i - 1) * g i
  set s : ℝ := (r - 2 * (w / N * ⟪z, g⟫_ℂ).re) / (2 * (⟪z, u⟫_ℂ).re) with hsdef
  refine ⟨(w / N) • g + (s : ℂ) • u, (hv _).trans (Prod.ext ?_ ?_)⟩
  · change 2 * (⟪z, (w / N) • g + (s : ℂ) • u⟫_ℂ).re = r
    rw [inner_add_right, inner_smul_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,
      hsdef]
    field_simp
    ring
  · change ∑ i, p i * z i ^ (p i - 1) * (w / N * g i + s * u i) = w
    have h : ∀ i, p i * z i ^ (p i - 1) * (w / N * g i + s * u i) =
        w / N * (p i * z i ^ (p i - 1) * g i) + s * (p i * z i ^ (p i - 1) * u i) := fun i => by
      ring
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hu2, mul_zero, add_zero, div_mul_cancel₀ _ hg]

end Published3
