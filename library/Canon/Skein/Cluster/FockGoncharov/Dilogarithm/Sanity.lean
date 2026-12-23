import Canon.Skein.Cluster.FockGoncharov.Dilogarithm
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic

/-!
# Tests for the quantum dilogarithm

`PowerSeries.quantumDilogarithm R` is a power series in a variable `x` whose coefficients are
power series in a variable `q` over `R`; below `c n` stands for its coefficient of `x ^ n`.

* Values: `c 0 = 1`, `(1 - q²) c 1 = -q`, `(1 - q²)(1 - q⁴) c 2 = q²`, and over `ℤ` the series
  `c 1 = -q - q³ - q⁵ - ⋯` and the first terms `q² + q⁴ + 2 q⁶` of `c 2`.
* The difference relation `Ψ(q² x) = (1 + q x) Ψ(x)`, and the fact that its solutions are exactly
  the multiples `c Ψ` with `c` free of `x`; the series `1` and `1 + q x` are not solutions.
* The product: `Ψ(q^{2N} x) = (1 + q x)(1 + q³ x) ⋯ (1 + q^{2N-1} x) Ψ(x)`, the product of `Ψ` with
  these `N` factors is `1` modulo `q ^ (2 N)`, and `Ψ` is the only series with this property.
* Laurent coefficients: the image of `Ψ` in the power series in `x` over the Laurent series
  `R((q))`, where `q` is invertible, satisfies `Ψ(q² x) = (1 + q x) Ψ(x)` and the second form
  `Ψ(q⁻² x) = (1 + q⁻¹ x)⁻¹ Ψ(x)`, and the solutions of the first relation with coefficients in
  `R((q))` are exactly its multiples by Laurent series in `q`.
-/

namespace PowerSeries.quantumDilogarithm.Sanity

open PowerSeries

variable (R : Type*) [CommRing R]

/-- The product `(1 - q²)(1 - q⁴) ⋯ (1 - q^{2n})` has constant coefficient `1`. -/
theorem constantCoeff_prod (n : ℕ) :
    constantCoeff (∏ k ∈ Finset.range n, (1 - (X : PowerSeries R) ^ (2 * (k + 1)))) = 1 := by
  rw [map_prod]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [map_sub, map_one, map_pow, constantCoeff_X, zero_pow (by omega), sub_zero]

/-- The coefficient of `x ^ n`, multiplied by `(1 - q²)(1 - q⁴) ⋯ (1 - q^{2n})`, is `(-q) ^ n`. -/
theorem prod_mul_coeff (n : ℕ) :
    (∏ k ∈ Finset.range n, (1 - (X : PowerSeries R) ^ (2 * (k + 1)))) *
      coeff n (quantumDilogarithm R) = (-X) ^ n := by
  rw [coeff_quantumDilogarithm, mul_left_comm,
    mul_invOfUnit _ _ (by rw [constantCoeff_prod, Units.val_one]), mul_one]

/-- The constant coefficient in `x` is `1`. -/
theorem coeff_zero : coeff 0 (quantumDilogarithm R) = 1 := by
  have h := prod_mul_coeff R 0
  rwa [Finset.prod_range_zero, one_mul, pow_zero] at h

/-- The coefficient `c 1` of `x` is `-q / (1 - q²)`. -/
theorem one_sub_sq_mul_coeff_one :
    (1 - (X : PowerSeries R) ^ 2) * coeff 1 (quantumDilogarithm R) = -X := by
  have h := prod_mul_coeff R 1
  rwa [Finset.prod_range_one, pow_one] at h

/-- The coefficient `c 2` of `x ^ 2` is `q² / ((1 - q²)(1 - q⁴))`. -/
theorem mul_coeff_two :
    (1 - (X : PowerSeries R) ^ 2) * (1 - X ^ 4) * coeff 2 (quantumDilogarithm R) = X ^ 2 := by
  have h := prod_mul_coeff R 2
  rwa [Finset.prod_range_succ, Finset.prod_range_one, neg_sq] at h

/-- The recursion `(1 - q^{2(n+1)}) c (n + 1) = -q c n` between consecutive coefficients. -/
theorem one_sub_mul_coeff_succ (n : ℕ) :
    (1 - (X : PowerSeries R) ^ (2 * (n + 1))) * coeff (n + 1) (quantumDilogarithm R) =
      -X * coeff n (quantumDilogarithm R) := by
  have hu : IsUnit (∏ k ∈ Finset.range n, (1 - (X : PowerSeries R) ^ (2 * (k + 1)))) :=
    isUnit_iff_constantCoeff.2 (by rw [constantCoeff_prod]; exact isUnit_one)
  refine hu.mul_left_cancel ?_
  rw [← mul_assoc, ← Finset.prod_range_succ, prod_mul_coeff, mul_left_comm, prod_mul_coeff,
    pow_succ']

/-- The difference relation `Ψ(q² x) = (1 + q x) Ψ(x)`. -/
theorem rescale_sq :
    rescale ((X : PowerSeries R) ^ 2) (quantumDilogarithm R) =
      (1 + C (X : PowerSeries R) * X) * quantumDilogarithm R := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_rescale, add_mul, one_mul, map_add, mul_assoc, coeff_C_mul]
  rcases n with _ | n
  · rw [pow_zero, one_mul, coeff_zero_X_mul, mul_zero, add_zero]
  · rw [coeff_succ_X_mul]
    linear_combination (-1 : PowerSeries R) * one_sub_mul_coeff_succ R n

/-- Rescaling the variable `x` leaves a series free of `x` unchanged. -/
theorem rescale_C (a c : PowerSeries R) : rescale a (C c) = C c := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [mul_zero]

/-- Every multiple `c Ψ`, with `c` free of `x`, satisfies the difference relation. -/
theorem rescale_sq_C_mul (c : PowerSeries R) :
    rescale ((X : PowerSeries R) ^ 2) (C c * quantumDilogarithm R) =
      (1 + C (X : PowerSeries R) * X) * (C c * quantumDilogarithm R) := by
  rw [map_mul, rescale_C, rescale_sq, mul_left_comm]

/-- A series `f` with `f(q² x) = (1 + q x) f(x)` is its constant term in `x` times `Ψ`. -/
theorem eq_C_mul_of_rescale_sq (f : PowerSeries (PowerSeries R))
    (hf : rescale ((X : PowerSeries R) ^ 2) f = (1 + C (X : PowerSeries R) * X) * f) :
    f = C (constantCoeff f) * quantumDilogarithm R := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_C_mul]
  induction n with
  | zero => rw [coeff_zero, mul_one, coeff_zero_eq_constantCoeff_apply]
  | succ n ih =>
    have h := congrArg (coeff (n + 1)) hf
    rw [coeff_rescale, add_mul, one_mul, map_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul] at h
    have hu : IsUnit (1 - (X : PowerSeries R) ^ (2 * (n + 1))) :=
      isUnit_iff_constantCoeff.2 (by
        rw [map_sub, map_one, map_pow, constantCoeff_X, zero_pow (by omega), sub_zero]
        exact isUnit_one)
    refine hu.mul_left_cancel ?_
    linear_combination (-1 : PowerSeries R) * h - X * ih -
      constantCoeff f * one_sub_mul_coeff_succ R n

/-- The difference relation determines `Ψ` up to a factor free of `x`: the series `f` with
`f(q² x) = (1 + q x) f(x)` are exactly the multiples `c Ψ`. -/
theorem rescale_sq_iff (f : PowerSeries (PowerSeries R)) :
    rescale ((X : PowerSeries R) ^ 2) f = (1 + C (X : PowerSeries R) * X) * f ↔
      ∃ c : PowerSeries R, f = C c * quantumDilogarithm R :=
  ⟨fun hf => ⟨_, eq_C_mul_of_rescale_sq R f hf⟩, fun ⟨c, hc⟩ => hc ▸ rescale_sq_C_mul R c⟩

/-- The finite products:
`Ψ(q^{2N} x) = (1 + q x)(1 + q³ x) ⋯ (1 + q^{2N-1} x) Ψ(x)`. -/
theorem rescale_pow (N : ℕ) :
    rescale ((X : PowerSeries R) ^ (2 * N)) (quantumDilogarithm R) =
      (∏ a ∈ Finset.range N, (1 + C ((X : PowerSeries R) ^ (2 * a + 1)) * X)) *
        quantumDilogarithm R := by
  induction N with
  | zero => rw [mul_zero, pow_zero, rescale_one, RingHom.id_apply, Finset.prod_range_zero, one_mul]
  | succ N ih =>
    rw [show (X : PowerSeries R) ^ (2 * (N + 1)) = X ^ 2 * X ^ (2 * N) by ring, rescale_mul,
      RingHom.comp_apply, rescale_sq, map_mul, ih, map_add, map_one, map_mul, rescale_C,
      rescale_X, Finset.prod_range_succ, ← mul_assoc (C X), ← map_mul, ← pow_succ']
    ring

/-- The coefficient of `x ^ n` is divisible by `q ^ n`. -/
theorem X_pow_dvd_coeff (n : ℕ) : (X : PowerSeries R) ^ n ∣ coeff n (quantumDilogarithm R) := by
  rw [coeff_quantumDilogarithm, neg_pow, mul_right_comm]
  exact Dvd.intro_left _ rfl

/-- At `q = 0` the series is `1`: the coefficients of the positive powers of `x` have no constant
term in `q`. -/
theorem constantCoeff_coeff_succ (n : ℕ) :
    constantCoeff (coeff (n + 1) (quantumDilogarithm R)) = 0 := by
  obtain ⟨c, hc⟩ := X_pow_dvd_coeff R (n + 1)
  rw [hc, map_mul, map_pow, constantCoeff_X, zero_pow n.succ_ne_zero, zero_mul]

/-- The product of `Ψ` with the first `N` factors `1 + q x`, `1 + q³ x`, …, `1 + q^{2N-1} x` is `1`
modulo `q ^ (2 N)`: the partial products of `∏ (1 + q^{2a-1} x)` tend to the inverse of `Ψ`. -/
theorem X_pow_dvd_coeff_prod_mul_sub_one (N n : ℕ) :
    (X : PowerSeries R) ^ (2 * N) ∣
      coeff n ((∏ a ∈ Finset.range N, (1 + C ((X : PowerSeries R) ^ (2 * a + 1)) * X)) *
        quantumDilogarithm R - 1) := by
  rw [← rescale_pow, map_sub, coeff_rescale]
  rcases n with _ | n
  · rw [pow_zero, one_mul, coeff_zero, coeff_zero_one, sub_self]
    exact dvd_zero _
  · rw [coeff_one, if_neg n.succ_ne_zero, sub_zero, pow_succ', mul_assoc]
    exact Dvd.intro _ rfl

/-- The product formula determines `Ψ`: it is the only series whose product with the first `N`
factors `1 + q^{2a-1} x` is `1` modulo `q ^ (2 N)` for every `N`. -/
theorem eq_of_forall_X_pow_dvd (Φ : PowerSeries (PowerSeries R))
    (h : ∀ N n : ℕ, (X : PowerSeries R) ^ (2 * N) ∣
      coeff n ((∏ a ∈ Finset.range N, (1 + C ((X : PowerSeries R) ^ (2 * a + 1)) * X)) * Φ - 1)) :
    Φ = quantumDilogarithm R := by
  rw [← sub_eq_zero]
  refine PowerSeries.ext fun n => PowerSeries.ext fun m => ?_
  rw [map_zero, map_zero]
  set P := ∏ a ∈ Finset.range (m + 1), (1 + C ((X : PowerSeries R) ^ (2 * a + 1)) * X) with hP
  have hc : constantCoeff P = 1 := by
    rw [hP, map_prod]
    refine Finset.prod_eq_one fun a _ => ?_
    rw [map_add, map_one, map_mul, constantCoeff_X, mul_zero, add_zero]
  have hu : IsUnit P := isUnit_iff_constantCoeff.2 (by rw [hc]; exact isUnit_one)
  obtain ⟨Q, hQ⟩ := hu.exists_left_inv
  have hd : ∀ j, (X : PowerSeries R) ^ (2 * (m + 1)) ∣
      coeff j (P * (Φ - quantumDilogarithm R)) := fun j => by
    have e : P * (Φ - quantumDilogarithm R) = (P * Φ - 1) - (P * quantumDilogarithm R - 1) := by
      ring
    rw [e, map_sub]
    exact dvd_sub (h (m + 1) j) (X_pow_dvd_coeff_prod_mul_sub_one R (m + 1) j)
  have e : Φ - quantumDilogarithm R = Q * (P * (Φ - quantumDilogarithm R)) := by
    rw [← mul_assoc, hQ, one_mul]
  have hn : (X : PowerSeries R) ^ (2 * (m + 1)) ∣ coeff n (Φ - quantumDilogarithm R) := by
    rw [e, coeff_mul]
    exact Finset.dvd_sum fun p _ => Dvd.dvd.mul_left (hd p.2) _
  exact X_pow_dvd_iff.1 hn m (by omega)

/-- Over the integers the coefficient of `x` is `-q - q³ - q⁵ - ⋯`. -/
theorem coeff_one_int :
    coeff 1 (quantumDilogarithm ℤ) = mk fun m => if Odd m then -1 else 0 := by
  have hu : IsUnit (1 - (X : PowerSeries ℤ) ^ 2) := isUnit_iff_constantCoeff.2 (by
    rw [map_sub, map_one, map_pow, constantCoeff_X, zero_pow two_ne_zero, sub_zero]
    exact isUnit_one)
  refine hu.mul_left_cancel ?_
  rw [one_sub_sq_mul_coeff_one]
  refine PowerSeries.ext fun m => ?_
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_mk, map_neg, coeff_X]
  rcases m with _ | _ | m
  · simp
  · simp
  · have hodd : Odd (m + 1 + 1) ↔ Odd m := by
      rw [add_assoc, Nat.odd_add, iff_true_right (by decide : Even (1 + 1))]
    rw [if_neg (show ¬ m + 1 + 1 = 1 by omega), neg_zero, if_pos (show 2 ≤ m + 1 + 1 by omega),
      coeff_mk, show m + 1 + 1 - 2 = m by omega, if_congr hodd rfl rfl, sub_self]

/-- Over the integers the constant coefficient in `x` is `1`. -/
theorem coeff_zero_int : coeff 0 (quantumDilogarithm ℤ) = 1 :=
  coeff_zero ℤ

/-- Over the integers the coefficient of `q x` is `-1`. -/
theorem coeff_one_coeff_one_int : coeff 1 (coeff 1 (quantumDilogarithm ℤ)) = -1 := by
  rw [coeff_one_int, coeff_mk, if_pos (by decide)]

/-- Over the integers the coefficient of `q² x` is `0`. -/
theorem coeff_two_coeff_one_int : coeff 2 (coeff 1 (quantumDilogarithm ℤ)) = 0 := by
  rw [coeff_one_int, coeff_mk, if_neg (by decide)]

/-- Over the integers the coefficient of `q³ x` is `-1`. -/
theorem coeff_three_coeff_one_int : coeff 3 (coeff 1 (quantumDilogarithm ℤ)) = -1 := by
  rw [coeff_one_int, coeff_mk, if_pos (by decide)]

/-- Over the integers the coefficient of `x ^ 2` starts `q² + q⁴ + 2 q⁶`: the coefficient of
`q^{2 + 2j}` counts the ways of writing `j` as a sum of ones and twos. -/
theorem coeff_coeff_two_int :
    coeff 2 (coeff 2 (quantumDilogarithm ℤ)) = 1 ∧ coeff 4 (coeff 2 (quantumDilogarithm ℤ)) = 1 ∧
      coeff 6 (coeff 2 (quantumDilogarithm ℤ)) = 2 := by
  have h := mul_coeff_two ℤ
  have e : coeff 2 (quantumDilogarithm ℤ) = X ^ 2 + X ^ 2 * coeff 2 (quantumDilogarithm ℤ) +
      X ^ 4 * coeff 2 (quantumDilogarithm ℤ) - X ^ 6 * coeff 2 (quantumDilogarithm ℤ) := by
    linear_combination h
  have key : ∀ m, coeff m (coeff 2 (quantumDilogarithm ℤ)) = (if m = 2 then 1 else 0) +
      (if 2 ≤ m then coeff (m - 2) (coeff 2 (quantumDilogarithm ℤ)) else 0) +
      (if 4 ≤ m then coeff (m - 4) (coeff 2 (quantumDilogarithm ℤ)) else 0) -
      (if 6 ≤ m then coeff (m - 6) (coeff 2 (quantumDilogarithm ℤ)) else 0) := fun m => by
    conv_lhs => rw [e]
    rw [map_sub, map_add, map_add, coeff_X_pow, coeff_X_pow_mul', coeff_X_pow_mul',
      coeff_X_pow_mul']
  have h0 := key 0
  have h2 := key 2
  have h4 := key 4
  have h6 := key 6
  norm_num [-coeff_quantumDilogarithm] at h0 h2 h4 h6
  rw [h0] at h2
  rw [h2, h0] at h4
  rw [h4, h2, h0] at h6
  exact ⟨by simpa using h2, by simpa using h4, by simpa using h6⟩

/-- The series `1` does not satisfy the difference relation. -/
theorem rescale_sq_one_ne :
    rescale ((X : PowerSeries ℤ) ^ 2) 1 ≠ (1 + C (X : PowerSeries ℤ) * X) * 1 := by
  intro h
  have h1 := congrArg (fun f => coeff 1 (coeff 1 f)) h
  simp only [map_one, mul_one, map_add, coeff_one, coeff_succ_mul_X, coeff_zero_C] at h1
  simp at h1

/-- The series `Ψ(-x)`, the inverse of `∏ (1 - q^{2a-1} x)`, does not satisfy the difference
relation: the sign of `q x` matters. -/
theorem rescale_sq_rescale_neg_one_ne :
    rescale ((X : PowerSeries ℤ) ^ 2) (rescale (-1) (quantumDilogarithm ℤ)) ≠
      (1 + C (X : PowerSeries ℤ) * X) * rescale (-1) (quantumDilogarithm ℤ) := by
  intro h
  have h1 := eq_C_mul_of_rescale_sq ℤ _ h
  have h2 := congrArg (fun f => coeff 1 (coeff 1 f)) h1
  simp only [coeff_rescale, coeff_C_mul, ← coeff_zero_eq_constantCoeff_apply, coeff_zero,
    pow_zero, mul_one, one_mul, pow_one, neg_mul, map_neg, coeff_one_coeff_one_int] at h2
  exact absurd h2 (by decide)

/-- The quantum dilogarithm over the integers is not the constant series `1`. -/
theorem quantumDilogarithm_int_ne_one : quantumDilogarithm ℤ ≠ 1 := fun h =>
  rescale_sq_one_ne (h ▸ rescale_sq ℤ)

/-! ### Coefficients in the Laurent series in `q` -/

/-- The difference relation over the Laurent series in `q`, where `q` is invertible:
`Ψ(q² x) = (1 + q x) Ψ(x)` for the image of `Ψ` in the power series in `x` over `R((q))`. -/
theorem rescale_sq_laurent :
    rescale (HahnSeries.single (2 : ℤ) (1 : R))
        (map (HahnSeries.ofPowerSeries ℤ R) (quantumDilogarithm R)) =
      (1 + C (HahnSeries.single (1 : ℤ) (1 : R)) * X) *
        map (HahnSeries.ofPowerSeries ℤ R) (quantumDilogarithm R) := by
  have h := congrArg (map (HahnSeries.ofPowerSeries ℤ R)) (rescale_sq R)
  have h2 : HahnSeries.single (1 : ℤ) (1 : R) ^ 2 = HahnSeries.single (2 : ℤ) (1 : R) := by
    rw [pow_two, HahnSeries.single_mul_single]
    norm_num
  rw [← rescale_map, RingHom.map_pow, HahnSeries.ofPowerSeries_X, h2, RingHom.map_mul,
    RingHom.map_add, RingHom.map_one, RingHom.map_mul, map_C, map_X,
    HahnSeries.ofPowerSeries_X] at h
  exact h

/-- The difference relation read backwards over the Laurent series in `q`:
`(1 + q⁻¹ x) Ψ(q⁻² x) = Ψ(x)`. -/
theorem one_add_mul_rescale_laurent :
    (1 + C (HahnSeries.single (-1 : ℤ) (1 : R)) * X) *
        rescale (HahnSeries.single (-2 : ℤ) (1 : R))
          (map (HahnSeries.ofPowerSeries ℤ R) (quantumDilogarithm R)) =
      map (HahnSeries.ofPowerSeries ℤ R) (quantumDilogarithm R) := by
  have h := congrArg (rescale (HahnSeries.single (-2 : ℤ) (1 : R))) (rescale_sq_laurent R)
  have h0 : HahnSeries.single (2 : ℤ) (1 : R) * HahnSeries.single (-2 : ℤ) (1 : R) = 1 := by
    rw [HahnSeries.single_mul_single]
    norm_num
  have hC : rescale (HahnSeries.single (-2 : ℤ) (1 : R)) (C (HahnSeries.single (1 : ℤ) (1 : R))) =
      C (HahnSeries.single (1 : ℤ) (1 : R)) := by
    ext n
    rw [coeff_rescale, coeff_C]
    split_ifs with hn
    · rw [hn, pow_zero, one_mul]
    · rw [mul_zero]
  have h1 : HahnSeries.single (1 : ℤ) (1 : R) * HahnSeries.single (-2 : ℤ) (1 : R) =
      HahnSeries.single (-1 : ℤ) (1 : R) := by
    rw [HahnSeries.single_mul_single]
    norm_num
  rw [rescale_rescale, h0, rescale_one, RingHom.id_apply, RingHom.map_mul, RingHom.map_add,
    RingHom.map_one, RingHom.map_mul, rescale_X, hC, ← mul_assoc, ← RingHom.map_mul, h1] at h
  exact h.symm

/-- **The second form of the difference relation**, over the Laurent series in `q`:
`Ψ(q⁻² x) = (1 + q⁻¹ x)⁻¹ Ψ(x)`. -/
theorem rescale_inv_sq_laurent :
    rescale (HahnSeries.single (-2 : ℤ) (1 : R))
        (map (HahnSeries.ofPowerSeries ℤ R) (quantumDilogarithm R)) =
      invOfUnit (1 + C (HahnSeries.single (-1 : ℤ) (1 : R)) * X) 1 *
        map (HahnSeries.ofPowerSeries ℤ R) (quantumDilogarithm R) := by
  have hu : constantCoeff (1 + C (HahnSeries.single (-1 : ℤ) (1 : R)) * X) =
      ((1 : (HahnSeries ℤ R)ˣ) : HahnSeries ℤ R) := by
    simp
  conv_rhs => rw [← one_add_mul_rescale_laurent R, ← mul_assoc, invOfUnit_mul _ 1 hu, one_mul]

/-- **Uniqueness over the Laurent series in `q`.** A power series `f` in `x` with coefficients
in `R((q))` satisfies `f(q² x) = (1 + q x) f(x)` exactly when `f = c Ψ` for a constant `c`, a
Laurent series in `q` free of `x`. -/
theorem rescale_sq_laurent_iff (f : PowerSeries (HahnSeries ℤ R)) :
    rescale (HahnSeries.single (2 : ℤ) (1 : R)) f =
        (1 + C (HahnSeries.single (1 : ℤ) (1 : R)) * X) * f ↔
      ∃ c : HahnSeries ℤ R,
        f = C c * map (HahnSeries.ofPowerSeries ℤ R) (quantumDilogarithm R) := by
  have hrel : ∀ g : PowerSeries (HahnSeries ℤ R),
      rescale (HahnSeries.single (2 : ℤ) (1 : R)) g =
        (1 + C (HahnSeries.single (1 : ℤ) (1 : R)) * X) * g → ∀ n : ℕ,
      (1 - HahnSeries.single (2 : ℤ) (1 : R) ^ (n + 1)) * coeff (n + 1) g =
        -(HahnSeries.single (1 : ℤ) (1 : R) * coeff n g) := fun g hg n => by
    have h := congrArg (coeff (n + 1)) hg
    rw [coeff_rescale, add_mul, one_mul, map_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul] at h
    linear_combination (-1 : HahnSeries ℤ R) * h
  constructor
  · intro hf
    refine ⟨constantCoeff f, PowerSeries.ext fun n => ?_⟩
    rw [coeff_C_mul]
    induction n with
    | zero =>
      rw [coeff_map, coeff_zero, map_one, mul_one, coeff_zero_eq_constantCoeff_apply]
    | succ n ih =>
      have hu : IsUnit (1 - HahnSeries.single (2 : ℤ) (1 : R) ^ (n + 1)) := by
        have h1 : IsUnit (1 - ((X : PowerSeries R) ^ 2) ^ (n + 1)) :=
          isUnit_iff_constantCoeff.2 (by
            rw [map_sub, map_one, map_pow, map_pow, constantCoeff_X, zero_pow (by norm_num),
              zero_pow (by omega), sub_zero]
            exact isUnit_one)
        have h2 := h1.map (HahnSeries.ofPowerSeries ℤ R)
        have h3 : HahnSeries.single ((1 : ℤ) + 1) ((1 : R) * 1) =
            HahnSeries.single (2 : ℤ) (1 : R) := by norm_num
        rw [map_sub, map_one, map_pow, map_pow, HahnSeries.ofPowerSeries_X, pow_two,
          HahnSeries.single_mul_single, h3] at h2
        exact h2
      refine hu.mul_left_cancel ?_
      linear_combination hrel f hf n - constantCoeff f * hrel _ (rescale_sq_laurent R) n -
        HahnSeries.single (1 : ℤ) (1 : R) * ih
  · rintro ⟨c, rfl⟩
    have hC : rescale (HahnSeries.single (2 : ℤ) (1 : R)) (C c) = C c := by
      ext n
      rw [coeff_rescale, coeff_C]
      split_ifs with hn
      · rw [hn, pow_zero, one_mul]
      · rw [mul_zero]
    rw [RingHom.map_mul, hC, rescale_sq_laurent, mul_left_comm]

end PowerSeries.quantumDilogarithm.Sanity
