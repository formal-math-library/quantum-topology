import Canon.Lemmas.Links2.CuntzAlgebra.Nontrivial
import Canon.Published2.CuntzEndomorphism.JonesProjection
import Canon.Published2.CuntzEndomorphism.LeftInverse
import Mathlib.Algebra.Star.StarProjection

/-!
# Tests for the Jones projections of a Cuntz family

They are projections with the relations of a tower of index `n ^ 2`, and the first of them has the
normalised trace `n⁻²`. In the Cuntz algebra with two or more generators none of them is `0` or `1`.
-/

namespace Published2.CuntzJonesTests

open CuntzEndomorphism

variable {ι A : Type*} [Fintype ι] [Ring A] [StarRing A] [Algebra ℂ A] {v : ι → A}
  (hv : IsCuntzFamily v)

theorem jonesProjection_zero : hv.jonesProjection 0 =
    (Fintype.card ι : ℂ)⁻¹ • ((∑ i, v i * v i) * star (∑ i, v i * v i)) :=
  rfl

theorem jonesProjection_succ (k : ℕ) :
    hv.jonesProjection (k + 1) = hv.endomorphism ℂ (hv.jonesProjection k) :=
  Function.iterate_succ_apply' _ _ _

omit [Algebra ℂ A] in
include hv in
theorem star_mul_self_sum : star (∑ i, v i * v i) * ∑ i, v i * v i = (Fintype.card ι : A) := by
  classical
  have h (i j : ι) : star (v i) * star (v i) * (v j * v j) = if i = j then 1 else 0 := by
    rw [mul_assoc, ← mul_assoc (star (v i)) (v j), hv.star_mul_eq_ite]
    split_ifs with h
    · rw [one_mul, h, hv.star_mul_self]
    · simp
  simp [star_sum, Finset.sum_mul, Finset.mul_sum, h]

theorem star_mul_endomorphism_sum :
    star (∑ i, v i * v i) * hv.endomorphism ℂ (∑ i, v i * v i) = 1 := by
  classical
  have h (i : ι) : star (v i) * star (v i) * hv.endomorphism ℂ (∑ i, v i * v i) =
      v i * star (v i) := by
    rw [mul_assoc]
    change star (v i) * (star (v i) * ∑ j, v j * _ * star (v j)) = _
    rw [hv.star_mul_sum_conj, ← mul_assoc, Finset.mul_sum]
    simp [← mul_assoc, hv.star_mul_eq_ite]
  rw [star_sum, Finset.sum_mul]
  simp only [star_mul, h, hv.sum_mul_star]

theorem endomorphism_endomorphism_mul_sum (x : A) :
    hv.endomorphism ℂ (hv.endomorphism ℂ x) * ∑ i, v i * v i = (∑ i, v i * v i) * x := by
  have h (x : A) (i : ι) : hv.endomorphism ℂ x * v i = v i * x := hv.sum_conj_mul_apply x i
  simp only [Finset.mul_sum, Finset.sum_mul, ← mul_assoc, h]
  simp only [mul_assoc, h]

/-- The elements are projections. -/
theorem isStarProjection_jonesProjection [StarModule ℂ A] [Nonempty ι] (k : ℕ) :
    IsStarProjection (hv.jonesProjection k) := by
  induction k with
  | zero =>
    refine ⟨?_, by simp [isSelfAdjoint_iff, jonesProjection_zero]⟩
    have h : (∑ i, v i * v i) * star (∑ i, v i * v i) *
        ((∑ i, v i * v i) * star (∑ i, v i * v i)) =
        (Fintype.card ι : ℂ) • ((∑ i, v i * v i) * star (∑ i, v i * v i)) := by
      rw [mul_assoc, ← mul_assoc (star _), star_mul_self_sum hv, Algebra.smul_def, map_natCast,
        ← mul_assoc, ← mul_assoc, Nat.cast_comm]
    rw [IsIdempotentElem, jonesProjection_zero, smul_mul_smul_comm, h, smul_smul, mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_one]
  | succ k ih =>
    rw [jonesProjection_succ]
    exact ih.map _

/-- The relation `e k * e (k + 1) * e k = n⁻² e k` of a tower of index `n ^ 2`. -/
theorem jonesProjection_mul_succ_mul (k : ℕ) :
    hv.jonesProjection k * hv.jonesProjection (k + 1) * hv.jonesProjection k =
      ((Fintype.card ι : ℂ) ^ 2)⁻¹ • hv.jonesProjection k := by
  induction k with
  | zero =>
    have h1 := star_mul_endomorphism_sum hv
    have h2 := congrArg star h1
    rw [star_mul, star_star, star_one] at h2
    rw [jonesProjection_succ, jonesProjection_zero]
    generalize ∑ i, v i * v i = w at h1 h2
    rw [map_smul, map_mul, map_star, smul_mul_smul_comm, smul_mul_smul_comm, mul_assoc w,
      ← mul_assoc (star w), h1, one_mul, mul_assoc w, ← mul_assoc _ w, h2, one_mul, smul_smul]
    congr 1
    ring
  | succ k ih =>
    simp only [jonesProjection_succ hv (_ + 1), jonesProjection_succ hv k] at ih ⊢
    rw [← map_mul, ← map_mul, ih, map_smul]

/-- The relation `e (k + 1) * e k * e (k + 1) = n⁻² e (k + 1)` of a tower of index `n ^ 2`. -/
theorem jonesProjection_succ_mul_mul (k : ℕ) :
    hv.jonesProjection (k + 1) * hv.jonesProjection k * hv.jonesProjection (k + 1) =
      ((Fintype.card ι : ℂ) ^ 2)⁻¹ • hv.jonesProjection (k + 1) := by
  induction k with
  | zero =>
    have h1 := star_mul_endomorphism_sum hv
    have h2 := congrArg star h1
    rw [star_mul, star_star, star_one] at h2
    rw [jonesProjection_succ, jonesProjection_zero]
    generalize ∑ i, v i * v i = w at h1 h2
    rw [map_smul, map_mul, map_star]
    generalize hv.endomorphism ℂ w = x at h1 h2
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_assoc x, ← mul_assoc (star x), h2, one_mul,
      mul_assoc x, ← mul_assoc _ x, h1, one_mul, smul_smul]
    congr 1
    ring
  | succ k ih =>
    simp only [jonesProjection_succ hv (_ + 1), jonesProjection_succ hv k] at ih ⊢
    rw [← map_mul, ← map_mul, ih, map_smul]

/-- Projections that are no neighbours commute. -/
theorem commute_jonesProjection (k l : ℕ) :
    Commute (hv.jonesProjection k) (hv.jonesProjection (k + l + 2)) := by
  induction k with
  | zero =>
    have h := endomorphism_endomorphism_mul_sum hv
    have h' (x : A) : star (∑ i, v i * v i) * hv.endomorphism ℂ (hv.endomorphism ℂ x) =
        x * star (∑ i, v i * v i) := by
      simpa [map_star] using congrArg star (h (star x))
    rw [Nat.zero_add, jonesProjection_succ, jonesProjection_succ, jonesProjection_zero]
    refine Commute.smul_left ?_ _
    change _ * _ = _ * _
    rw [mul_assoc, h', ← mul_assoc, ← mul_assoc, h]
  | succ k ih =>
    rw [jonesProjection_succ, show k + 1 + l + 2 = k + l + 2 + 1 by ring, jonesProjection_succ]
    exact ih.map _

/-- The normalised trace of the first Jones projection is the scalar `n⁻²`. -/
theorem leftInverse_jonesProjection :
    leftInverse v (hv.jonesProjection 0) = ((Fintype.card ι : ℂ) ^ 2)⁻¹ • 1 := by
  classical
  have h (i : ι) : star (v i) * ∑ j, v j * v j = v i := by
    simp [Finset.mul_sum, ← mul_assoc, hv.star_mul_eq_ite]
  have h' (i : ι) : star (∑ j, v j * v j) * v i = star (v i) := by
    simpa using congrArg star (h i)
  rw [jonesProjection_zero, map_smul]
  simp only [leftInverse, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.mulLeftRight_apply]
  simp only [← mul_assoc, h]
  simp only [mul_assoc, h', hv.sum_mul_star, smul_smul]
  congr 1
  ring

/-- Example. The Jones projections in a Cuntz algebra with two or more generators are neither zero nor
one. -/
theorem jonesProjection_gen_ne {ι : Type} [Fintype ι] [Nontrivial ι] (k : ℕ) :
    (CuntzAlgebra.isCuntzFamily_gen (ι := ι)).jonesProjection k ≠ 0 ∧
      (CuntzAlgebra.isCuntzFamily_gen (ι := ι)).jonesProjection k ≠ 1 := by
  have hv := CuntzAlgebra.isCuntzFamily_gen (ι := ι)
  have hn : ((Fintype.card ι : ℂ) ^ 2)⁻¹ ≠ 0 := by simp
  have h0 (k : ℕ) : hv.jonesProjection k ≠ 0 := by
    induction k with
    | zero =>
      intro h
      have h1 := leftInverse_jonesProjection hv
      rw [h, map_zero] at h1
      exact smul_ne_zero hn one_ne_zero h1.symm
    | succ k ih =>
      intro h
      have h1 := jonesProjection_mul_succ_mul hv k
      rw [h, mul_zero, zero_mul] at h1
      exact smul_ne_zero hn ih h1.symm
  refine ⟨h0 k, fun h => ?_⟩
  have h1 := jonesProjection_succ_mul_mul hv k
  rw [h, mul_one, (isStarProjection_jonesProjection hv (k + 1)).isIdempotentElem.eq] at h1
  have h2 : (1 - ((Fintype.card ι : ℂ) ^ 2)⁻¹) • hv.jonesProjection (k + 1) = 0 := by
    rw [sub_smul, one_smul, ← h1, sub_self]
  refine smul_ne_zero (sub_ne_zero.2 fun h3 => ?_) (h0 (k + 1)) h2
  have h4 : Fintype.card ι ^ 2 = 1 := by exact_mod_cast inv_eq_one.1 h3.symm
  exact Fintype.one_lt_card.ne' ((pow_eq_one_iff.1 h4).resolve_right two_ne_zero)

end Published2.CuntzJonesTests
