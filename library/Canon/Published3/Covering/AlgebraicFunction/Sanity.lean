/-
Tests for the covering of an algebraic function.
-/
import Canon.Published3.Covering.AlgebraicFunction
import Canon.Lemmas.Links3.Covering.PolynomialRoots
import Mathlib.Tactic.ComputeDegree

/-!
# Tests for the covering of an algebraic function

* The root covering has `n` sheets, and it is a covering map for the families below.
* For polynomials of degree `n` the singular set is where some root is multiple, and a zero of the
  family is singular for every `n`.
* The square root: the singular set of `w² = z` is the origin.
* The cubic `t³ - 3 z t + 2 w` is singular along the cuspidal curve `z³ = w²`, over whose complement
  its roots form a covering with three sheets.
* A pole: the function `w = 1 / z` is singular at the origin only.
* A function with two values has no three-valued part.
-/

namespace Published3
namespace AlgebraicFunctionSanity

open AlgebraicFunction Polynomial Set

variable {B : Type*}

/-- Over every point outside the singular set there are `n` points. -/
theorem encard_fibre (p : B → ℂ[X]) (n : ℕ) (b : ↥(singularSet p n)ᶜ) :
    (rootCovering p n ⁻¹' {b}).encard = n := by
  have h : {w : ℂ | (p b).eval w = 0}.encard = n := not_not.1 b.2
  rw [← h]
  have hinj : InjOn (fun x : rootSpace p n => x.1.2) (rootCovering p n ⁻¹' {b}) := fun x hx y hy hxy =>
    Subtype.ext (Prod.ext (congrArg Subtype.val ((hx : _ = b).trans (hy : _ = b).symm)) hxy)
  rw [← hinj.encard_image]
  congr 1
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hb : x.1.1 = b := congrArg Subtype.val (hx : _ = b)
    show (p b).eval x.1.2 = 0
    rw [← hb]
    exact x.2.2
  · exact fun hw => ⟨⟨(b, w), b.2, hw⟩, rfl, rfl⟩

/-- For polynomials of degree `n` a parameter is singular exactly when its polynomial has a multiple
root. -/
theorem mem_singularSet_iff {p : B → ℂ[X]} {n : ℕ} {b : B} (h0 : p b ≠ 0)
    (hn : (p b).natDegree = n) :
    b ∈ singularSet p n ↔ ∃ w, (p b).eval w = 0 ∧ (derivative (p b)).eval w = 0 := by
  constructor
  · intro hb
    by_contra hcon
    rw [not_exists] at hcon
    refine hb ?_
    have h2 : {w : ℂ | (p b).eval w = 0} = ((p b).roots.toFinset : Set ℂ) := by
      ext w
      simp [h0]
    rw [h2, encard_coe_eq_coe_finsetCard, Nat.cast_inj, ← hn,
      ← splits_iff_card_roots.1 (IsAlgClosed.splits (p b)), Multiset.toFinset_card_eq_card_iff_nodup,
      Multiset.nodup_iff_count_le_one]
    intro w
    rw [count_roots]
    by_contra hlt
    exact hcon w ((one_lt_rootMultiplicity_iff_isRoot h0).1 (not_le.1 hlt))
  · rintro ⟨w, hw, hw'⟩ hb
    exact eval_derivative_ne_zero (not_not.2 hb) hn.le hw hw'

/-- A parameter at which the polynomial is zero is singular, although it has solutions enough. -/
theorem mem_singularSet_of_eq_zero {p : B → ℂ[X]} {b : B} (h : p b = 0) (n : ℕ) :
    b ∈ singularSet p n := by
  show {w : ℂ | (p b).eval w = 0}.encard ≠ n
  simp only [h, eval_zero, ofPred_true, encard_univ]
  simp

/-! ### The square root -/

/-- The singular set of the square root `w² = z` is the origin. -/
theorem singularSet_sqrt : singularSet (fun z : ℂ => (X ^ 2 - C z : ℂ[X])) 2 = {0} := by
  ext z
  rw [mem_singularSet_iff (p := fun z : ℂ => (X ^ 2 - C z : ℂ[X])) (b := z)
    (X_pow_sub_C_ne_zero two_pos z) natDegree_X_pow_sub_C]
  simp only [eval_sub, eval_pow, eval_X, eval_C, derivative_sub, derivative_X_pow, derivative_C,
    eval_mul, sub_zero, mem_singleton_iff]
  constructor
  · rintro ⟨w, h, h'⟩
    have : w = 0 := by simpa using h'
    rw [this] at h
    simpa using h
  · rintro rfl
    exact ⟨0, by simp⟩

/-! ### The cubic -/

/-- The cubic polynomial `t³ - 3 z t + 2 w` with the parameter `(z, w)`. -/
noncomputable def cubic (q : ℂ × ℂ) : ℂ[X] := X ^ 3 + (C (-3 * q.1) * X + C (2 * q.2))

theorem natDegree_cubic (q : ℂ × ℂ) : (cubic q).natDegree = 3 := by
  rw [cubic]
  compute_degree!

/-- The cubic is singular along the cuspidal curve. -/
theorem singularSet_cubic : singularSet cubic 3 = {q | q.1 ^ 3 = q.2 ^ 2} := by
  ext ⟨z, w⟩
  have h0 : cubic (z, w) ≠ 0 := fun h => by
    have := natDegree_cubic (z, w)
    rw [h, natDegree_zero] at this
    exact absurd this (by norm_num)
  rw [mem_singularSet_iff h0 (natDegree_cubic _)]
  simp only [cubic, eval_add, eval_mul, eval_pow, eval_X, eval_C, derivative_add, derivative_X_pow,
    derivative_C_mul, derivative_X, derivative_C, mul_one, add_zero, mem_ofPred_eq]
  constructor
  · rintro ⟨t, h, h'⟩
    have h1 : t ^ 2 = z := by
      have : (3 : ℂ) * (t ^ 2 - z) = 0 := by
        rw [← h']
        norm_num
        ring
      simpa [sub_eq_zero] using this
    have h2 : w = t ^ 3 := by
      rw [← h1] at h
      linear_combination h / 2
    rw [h2, ← h1]
    ring
  · intro h
    obtain ⟨t, rfl⟩ : ∃ t : ℂ, t ^ 2 = z := IsAlgClosed.exists_pow_nat_eq z two_pos
    have h3 : (t ^ 3 - w) * (t ^ 3 + w) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h3 with h4 | h4
    · refine ⟨t, ?_, ?_⟩
      · linear_combination -2 * h4
      · norm_num
    · refine ⟨-t, ?_, ?_⟩
      · linear_combination 2 * h4
      · norm_num

/-- Over the complement of the cuspidal curve the roots of the cubic form a covering. -/
theorem isCoveringMap_cubic : IsCoveringMap (rootCovering cubic 3) :=
  isCoveringMap_rootCovering (fun q => (natDegree_cubic q).le) fun i => by
    simp only [cubic, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    refine continuous_const.add (Continuous.add (by fun_prop) ?_)
    split_ifs <;> fun_prop

/-! ### Poles and missing values -/

/-- The function `w = 1 / z`, given by `z w = 1`, is singular at its pole only. -/
theorem singularSet_inv : singularSet (fun z : ℂ => (C z * X - 1 : ℂ[X])) 1 = {0} := by
  ext z
  simp only [singularSet, eval_sub, eval_mul, eval_C, eval_X, eval_one, mem_ofPred_eq,
    mem_singleton_iff, sub_eq_zero, Nat.cast_one]
  constructor
  · intro h
    by_contra hz
    refine h (encard_eq_one.2 ⟨z⁻¹, ?_⟩)
    ext w
    exact ⟨fun hw => (eq_inv_of_mul_eq_one_right hw), fun hw => by
      rw [mem_singleton_iff.1 hw]
      exact mul_inv_cancel₀ hz⟩
  · rintro rfl
    simp

/-- A function with at most two values is singular everywhere as a three-valued one. -/
theorem singularSet_sqrt_three : singularSet (fun z : ℂ => (X ^ 2 - C z : ℂ[X])) 3 = univ := by
  refine eq_univ_of_forall fun z => by_contra fun hz => ?_
  have h : (X ^ 2 - C z : ℂ[X]).natDegree = 2 := natDegree_X_pow_sub_C
  have h3 := (natDegree_eq_and_nodup hz (h.le.trans (by norm_num))).1
  exact absurd (h.symm.trans h3) (by norm_num)

end AlgebraicFunctionSanity
end Published3
