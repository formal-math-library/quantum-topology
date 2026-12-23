import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Periodicity of a twisted family in an algebra where the twisting curve is semisimple

On the torus the curves `y n` of slope `(1, n)` and the meridian `x` satisfy
`x * y n = A⁻¹ y (n + 1) + A y (n - 1)` and the mirror relation. In a quotient where `x` is killed
by a product of distinct factors `X + a + a⁻¹` with `a ^ (2r) = 1`, as by `S_(r-1)` in the
Kauffman bracket theory at `A` with `A ^ (4r) = 1`, the family has period `4r`. So the `4r`-th
power of the Dehn twist along the meridian fixes these operators.

## Main results

* `Canon.TwistPeriodicity.periodic_of_annihilated`: the period is `4r`.
-/

open Polynomial

namespace Canon.TwistPeriodicity

variable {K : Type*} [Field K] {B : Type*} [Ring B] [Algebra K B]

/-- The polynomial in `x` that is one at the root `t` and zero at the others is an eigenvector of
multiplication by `x` from both sides, if the product of all the factors kills `x`. -/
theorem mul_aeval_basis [DecidableEq K] {x : B} {roots : Finset K}
    (hx : aeval x (∏ t ∈ roots, (X - C t)) = 0) {t : K} (ht : t ∈ roots) :
    x * aeval x (Lagrange.basis roots id t) = t • aeval x (Lagrange.basis roots id t) ∧
      aeval x (Lagrange.basis roots id t) * x = t • aeval x (Lagrange.basis roots id t) := by
  have hdvd : (∏ s ∈ roots, (X - C s)) ∣ (X - C t) * Lagrange.basis roots id t := by
    rw [← Finset.mul_prod_erase roots (fun s => X - C s) ht]
    refine mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_dvd _ _ fun s _ => ?_)
    simp only [Lagrange.basisDivisor, id]
    exact dvd_mul_left _ _
  obtain ⟨q, hq⟩ := hdvd
  have h₀ : aeval x ((X - C t) * Lagrange.basis roots id t) = 0 := by
    rw [hq, map_mul, hx, zero_mul]
  have h₁ := h₀
  rw [mul_comm, map_mul, map_sub, aeval_X, aeval_C, mul_sub, sub_eq_zero,
    ← Algebra.commutes, ← Algebra.smul_def] at h₁
  rw [map_mul, map_sub, aeval_X, aeval_C, sub_mul, sub_eq_zero, ← Algebra.smul_def] at h₀
  exact ⟨h₀, h₁⟩

variable (A : Kˣ)

/-- The step `n ↦ n + 1` on the family, computed from the two products with `x`. -/
def up (x : B) : B →ₗ[K] B :=
  (((A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2)⁻¹) •
    ((A : K) • LinearMap.mulRight K x - ((A⁻¹ : Kˣ) : K) • LinearMap.mulLeft K x)

variable {A} {x : B}

/-- On a product of eigenvectors of `x` the step is multiplication by a scalar. -/
theorem up_mul_mul {e f : B} {s t : K} (he : x * e = s • e) (hf : f * x = t • f) (b : B) :
    up A x (e * b * f) = (((A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2)⁻¹ *
      ((A : K) * t - ((A⁻¹ : Kˣ) : K) * s)) • (e * b * f) := by
  simp only [up, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply]
  rw [mul_assoc _ f x, hf, mul_smul_comm, ← mul_assoc x, ← mul_assoc x, he, smul_mul_assoc,
    smul_mul_assoc, smul_smul, smul_smul, ← sub_smul, smul_smul]

/-- The scalar of the step at a pair of roots between which the family does not vanish is a
`4r`-th root of unity. -/
theorem scalar_pow_eq_one {r : ℕ} (hA : A ^ (4 * r) = 1)
    (hc : (A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2 ≠ 0) {a : Kˣ} (ha : a ^ (2 * r) = 1) {s t : K}
    (hs : s = -((a : K) + ((a⁻¹ : Kˣ) : K)))
    (h : ((A : K) * t - ((A⁻¹ : Kˣ) : K) * s) * ((A : K) * s - ((A⁻¹ : Kˣ) : K) * t) =
      ((A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) ^ 2) :
    (((A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2)⁻¹ * ((A : K) * t - ((A⁻¹ : Kˣ) : K) * s)) ^ (4 * r) =
      1 := by
  subst hs
  simp only [Units.val_inv_eq_inv_val] at hc h ⊢
  have hA0 : (A : K) ≠ 0 := A.ne_zero
  have ha0 : (a : K) ≠ 0 := a.ne_zero
  have hAK : (A : K) ^ (4 * r) = 1 := by rw [← Units.val_pow_eq_pow_val, hA, Units.val_one]
  have haK : (a : K) ^ (4 * r) = 1 := by
    rw [show 4 * r = 2 * r * 2 by ring, pow_mul, ← Units.val_pow_eq_pow_val, ha, Units.val_one,
      one_pow]
  have key : (t + ((A : K) ^ 2 * a + ((A : K) ^ 2 * a)⁻¹)) *
      (t + ((a : K) / (A : K) ^ 2 + (A : K) ^ 2 / a)) = 0 := by
    field_simp at h ⊢
    linear_combination -h
  have heven : Even (4 * r) := ⟨2 * r, by ring⟩
  rcases mul_eq_zero.1 key with ht | ht <;> rw [add_eq_zero_iff_eq_neg] at ht <;> subst ht
  · rw [show ((A : K) ^ 2 - (A : K)⁻¹ ^ 2)⁻¹ * ((A : K) * -((A : K) ^ 2 * a + ((A : K) ^ 2 * a)⁻¹) -
        (A : K)⁻¹ * -((a : K) + (a : K)⁻¹)) = -((A : K) * a) by
      rw [inv_mul_eq_iff_eq_mul₀ hc]; field_simp; ring, heven.neg_pow, mul_pow, hAK, haK, one_mul]
  · rw [show ((A : K) ^ 2 - (A : K)⁻¹ ^ 2)⁻¹ * ((A : K) * -((a : K) / (A : K) ^ 2 + (A : K) ^ 2 / a) -
        (A : K)⁻¹ * -((a : K) + (a : K)⁻¹)) = -((A : K) / a) by
      rw [inv_mul_eq_iff_eq_mul₀ hc]; field_simp; ring, heven.neg_pow, div_pow, hAK, haK, div_one]

/-- A family obeying both product relations with `x` has period `4r` when `x` is killed by a
product of distinct factors `X + a + a⁻¹`, `a ^ (2r) = 1`. -/
theorem periodic_of_annihilated [DecidableEq K] {r : ℕ} (hA : A ^ (4 * r) = 1)
    (hA4 : (A : K) ^ 4 ≠ 1) {roots : Finset K}
    (hroots : ∀ t ∈ roots, ∃ a : Kˣ, t = -((a : K) + ((a⁻¹ : Kˣ) : K)) ∧ a ^ (2 * r) = 1)
    (hne : roots.Nonempty) (hx : aeval x (∏ t ∈ roots, (X - C t)) = 0) {y : ℤ → B}
    (hl : ∀ n, x * y n = ((A⁻¹ : Kˣ) : K) • y (n + 1) + (A : K) • y (n - 1))
    (hr : ∀ n, y n * x = (A : K) • y (n + 1) + ((A⁻¹ : Kˣ) : K) • y (n - 1)) :
    Function.Periodic y ((4 * r : ℕ) : ℤ) := by
  have hc : (A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2 ≠ 0 := by
    rw [Units.val_inv_eq_inv_val, sub_ne_zero]
    intro h
    apply hA4
    have := A.ne_zero
    field_simp at h
    linear_combination h
  have hup : ∀ n, up A x (y n) = y (n + 1) := fun n => by
    simp only [up, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, hl, hr]
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, Units.mul_inv,
      Units.inv_mul, inv_smul_eq_iff₀ hc]
    module
  have hdown : ∀ n, (((A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2)⁻¹) •
      ((A : K) • (x * y n) - ((A⁻¹ : Kˣ) : K) • (y n * x)) = y (n - 1) := fun n => by
    rw [hl, hr, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, Units.mul_inv,
      Units.inv_mul, inv_smul_eq_iff₀ hc]
    module
  have hpow : ∀ (m : ℕ) (n : ℤ), (up A x ^ m) (y n) = y (n + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro n
      rw [pow_succ', Module.End.mul_apply, ih, hup]
      congr 1
      push_cast
      ring
  intro n
  have hsum : ∑ t ∈ roots, aeval x (Lagrange.basis roots id t) = 1 := by
    rw [← map_sum, Lagrange.sum_basis (Function.injective_id.injOn) hne, map_one]
  have hdec : y n = ∑ s ∈ roots, ∑ t ∈ roots, aeval x (Lagrange.basis roots id s) * y n *
      aeval x (Lagrange.basis roots id t) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul, mul_one]
  rw [← hpow, hdec, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  set e := aeval x (Lagrange.basis roots id s) with he_def
  set f := aeval x (Lagrange.basis roots id t) with hf_def
  obtain ⟨he, he'⟩ := mul_aeval_basis hx hs
  obtain ⟨hf, hf'⟩ := mul_aeval_basis hx ht
  rw [← he_def] at he he'
  rw [← hf_def] at hf hf'
  set μ := (((A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2)⁻¹ *
    ((A : K) * t - ((A⁻¹ : Kˣ) : K) * s)) with hμ
  have hU : ∀ b, up A x (e * b * f) = μ • (e * b * f) := up_mul_mul he hf'
  have hUm : ∀ m : ℕ, (up A x ^ m) (e * y n * f) = μ ^ m • (e * y n * f) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hU, smul_smul, pow_succ]
  rw [hUm]
  by_cases hz : e * y n * f = 0
  · rw [hz, smul_zero]
  -- the product of the scalars of the two steps is one at this component
  have hUsand : e * up A x (y (n - 1)) * f = μ • (e * y (n - 1) * f) := by
    rw [← hU]
    simp only [up, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc]
    rw [← mul_assoc x e, he, ← he', hf', ← hf]
    simp only [mul_assoc]
  have hVsand : e * y (n - 1) * f = (((A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2)⁻¹ *
      ((A : K) * s - ((A⁻¹ : Kˣ) : K) * t)) • (e * y n * f) := by
    rw [← hdown]
    simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, ← mul_assoc, he']
    simp only [mul_assoc, hf, mul_smul_comm, smul_smul, ← sub_smul]
    rw [mul_sub]
  rw [hup, sub_add_cancel, hVsand, smul_smul] at hUsand
  have hone : μ * (((A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2)⁻¹ *
      ((A : K) * s - ((A⁻¹ : Kˣ) : K) * t)) = 1 := by
    by_contra hne1
    refine hz ?_
    have h' := sub_eq_zero.2 hUsand.symm
    nth_rw 2 [← one_smul K (e * y n * f)] at h'
    rw [← sub_smul, smul_eq_zero] at h'
    exact h'.resolve_left (sub_ne_zero.2 hne1)
  obtain ⟨a, hsa, har⟩ := hroots s hs
  rw [hμ, scalar_pow_eq_one hA hc har hsa ?_, one_smul]
  rw [hμ] at hone
  field_simp at hone
  linear_combination hone

end Canon.TwistPeriodicity
