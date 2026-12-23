import Canon.QuantumGroup.CartanQEv
import Mathlib.Tactic.NormNum

/-!
# Tests for the elements `Q^ev(n)`

The floors of the formula; the values `Q^ev(0) = 1` and `Q^ev(m e_j)` for `m = 1, 2, 3`, which
show the exponent `-2 ⌊m / 2⌋` of `K_j` and the power `-⌊(m - 1) / 2⌋` of `q_j`; the product over
the coordinates; the second basis `(q; q)_n Q^ev(n)`, which has no denominators; the source's own
case over `ℚ` in rank two, for equal and for unequal root lengths; a non-example; and the value
`0` outside the source's range `d j ≥ 1`.
-/

namespace HabiroLe

namespace CartanQEvSanity

open AddMonoidAlgebra

variable (k : Type) [Field k] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The floors of the formula for `n j = 0, 1, 2, 3`: `⌊n j / 2⌋ = 0, 0, 1, 1` and
`⌊(n j - 1) / 2⌋ = -1, 0, 0, 1`; in particular `⌊-1/2⌋ = -1`. -/
theorem floor_values :
    ⌊(0 : ℚ) / 2⌋ = 0 ∧ ⌊((0 : ℚ) - 1) / 2⌋ = -1 ∧ ⌊(1 : ℚ) / 2⌋ = 0 ∧ ⌊((1 : ℚ) - 1) / 2⌋ = 0 ∧
      ⌊(2 : ℚ) / 2⌋ = 1 ∧ ⌊((2 : ℚ) - 1) / 2⌋ = 0 ∧ ⌊(3 : ℚ) / 2⌋ = 1 ∧ ⌊((3 : ℚ) - 1) / 2⌋ = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [Int.floor_eq_iff]

/-- `v ^ m ≠ 1` in the field of rational functions, for `m ≠ 0`. -/
theorem X_pow_ne_one {m : ℕ} (hm : m ≠ 0) : (RatFunc.X : RatFunc k) ^ m ≠ 1 := by
  intro h
  have h2 : algebraMap (Polynomial k) (RatFunc k) (Polynomial.X ^ m) =
      algebraMap (Polynomial k) (RatFunc k) 1 := by
    rw [map_pow, RatFunc.algebraMap_X, h, map_one]
  have h3 := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective k h2)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h3
  exact hm h3

/-- `Q^ev` of a multiple of one unit vector is the factor of that index. -/
theorem cartanQEv_single (d : ι → ℕ) (j : ι) (m : ℕ) :
    cartanQEv k d (Pi.single j m) =
      single (Pi.single j (-(2 * ⌊(m : ℚ) / 2⌋))) (1 : RatFunc k) *
        (∏ i ∈ Finset.range m,
          (1 - single (Pi.single j 2)
            ((RatFunc.X ^ (2 * d j)) ^ (-⌊((m : ℚ) - 1) / 2⌋) * (RatFunc.X ^ (2 * d j)) ^ i))) *
        single 0
          (∏ i ∈ Finset.range m, (1 - RatFunc.X ^ (2 * d j) * (RatFunc.X ^ (2 * d j)) ^ i))⁻¹ := by
  unfold cartanQEv
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij, one_def]
  · simp

/-- Value. `Q^ev(0) = 1`. -/
theorem cartanQEv_zero (d : ι → ℕ) : cartanQEv k d 0 = 1 := by
  simp [cartanQEv, one_def]

/-- Value. `Q^ev(e_j) = (1 - K_j ^ 2) / (1 - q_j)`. -/
theorem cartanQEv_single_one (d : ι → ℕ) (j : ι) :
    cartanQEv k d (Pi.single j 1) =
      (1 - single (Pi.single j 2) 1) * single 0 (1 - (RatFunc.X : RatFunc k) ^ (2 * d j))⁻¹ := by
  rw [cartanQEv_single, show ⌊((1 : ℕ) : ℚ) / 2⌋ = 0 by norm_num [Int.floor_eq_iff],
    show ⌊(((1 : ℕ) : ℚ) - 1) / 2⌋ = 0 by norm_num]
  simp [← one_def]

/-- Value. `Q^ev(2 e_j) = K_j ^ (-2) (1 - K_j ^ 2) (1 - q_j K_j ^ 2) / ((1 - q_j) (1 - q_j ^ 2))`:
the exponent of `K_j` is `-2 ⌊2/2⌋ = -2` and the power of `q_j` in the numerator is
`-⌊1/2⌋ = 0`. -/
theorem cartanQEv_single_two (d : ι → ℕ) (j : ι) :
    cartanQEv k d (Pi.single j 2) =
      single (Pi.single j (-2)) 1 *
          ((1 - single (Pi.single j 2) 1) *
            (1 - single (Pi.single j 2) ((RatFunc.X : RatFunc k) ^ (2 * d j)))) *
        single 0 ((1 - (RatFunc.X : RatFunc k) ^ (2 * d j)) *
          (1 - RatFunc.X ^ (2 * d j) * RatFunc.X ^ (2 * d j)))⁻¹ := by
  rw [cartanQEv_single, show ⌊((2 : ℕ) : ℚ) / 2⌋ = 1 by norm_num [Int.floor_eq_iff],
    show ⌊(((2 : ℕ) : ℚ) - 1) / 2⌋ = 0 by norm_num [Int.floor_eq_iff]]
  simp [Finset.prod_range_succ]

/-- Value. `Q^ev(3 e_j) = K_j ^ (-2) (1 - q_j⁻¹ K_j ^ 2) (1 - K_j ^ 2) (1 - q_j K_j ^ 2) /
(q_j; q_j)_3`: the exponent of `K_j` is `-2 ⌊3/2⌋ = -2` and the power of `q_j` in the numerator
is `-⌊2/2⌋ = -1`. -/
theorem cartanQEv_single_three (d : ι → ℕ) (j : ι) :
    cartanQEv k d (Pi.single j 3) =
      single (Pi.single j (-2)) 1 *
          ((1 - single (Pi.single j 2) ((RatFunc.X : RatFunc k) ^ (2 * d j))⁻¹) *
            (1 - single (Pi.single j 2) ((RatFunc.X ^ (2 * d j))⁻¹ * RatFunc.X ^ (2 * d j))) *
            (1 - single (Pi.single j 2)
              ((RatFunc.X ^ (2 * d j))⁻¹ * (RatFunc.X ^ (2 * d j)) ^ 2))) *
        single 0 ((1 - (RatFunc.X : RatFunc k) ^ (2 * d j)) *
          (1 - RatFunc.X ^ (2 * d j) * RatFunc.X ^ (2 * d j)) *
          (1 - RatFunc.X ^ (2 * d j) * (RatFunc.X ^ (2 * d j)) ^ 2))⁻¹ := by
  rw [cartanQEv_single, show ⌊((3 : ℕ) : ℚ) / 2⌋ = 1 by norm_num [Int.floor_eq_iff],
    show ⌊(((3 : ℕ) : ℚ) - 1) / 2⌋ = 1 by norm_num [Int.floor_eq_iff]]
  simp [Finset.prod_range_succ]

/-- Property. `Q^ev(n)` is the product over `j` of the elements `Q^ev(n_j e_j)`, each a Laurent
polynomial in the single generator `K_j`. -/
theorem cartanQEv_eq_prod_single (d n : ι → ℕ) :
    cartanQEv k d n = ∏ j, cartanQEv k d (Pi.single j (n j)) :=
  Finset.prod_congr rfl fun j _ => (cartanQEv_single k d j (n j)).symm

/-- Property (the second basis). For `d j ≥ 1`, multiplying `Q^ev(n)` by
`(q; q)_n = ∏ j, (q_j; q_j)_(n j)` clears the denominators: what is left is the product of the
numerators `K_j ^ (-2 ⌊n j / 2⌋) (q_j ^ (-⌊(n j - 1) / 2⌋) K_j ^ 2; q_j)_(n j)`. -/
theorem qPochhammer_mul_cartanQEv (d n : ι → ℕ) (hd : ∀ j, d j ≠ 0) :
    single 0 (∏ j, ∏ i ∈ Finset.range (n j),
        (1 - (RatFunc.X : RatFunc k) ^ (2 * d j) * (RatFunc.X ^ (2 * d j)) ^ i)) *
        cartanQEv k d n =
      ∏ j, (single (Pi.single j (-(2 * ⌊(n j : ℚ) / 2⌋))) (1 : RatFunc k) *
        ∏ i ∈ Finset.range (n j),
          (1 - single (Pi.single j 2)
            ((RatFunc.X ^ (2 * d j)) ^ (-⌊((n j : ℚ) - 1) / 2⌋) * (RatFunc.X ^ (2 * d j)) ^ i))) := by
  have hc : ∀ j, (∏ i ∈ Finset.range (n j),
      (1 - (RatFunc.X : RatFunc k) ^ (2 * d j) * (RatFunc.X ^ (2 * d j)) ^ i)) ≠ 0 := by
    intro j
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    rw [← pow_succ', ← pow_mul, sub_ne_zero]
    exact (X_pow_ne_one k (by simp [hd j])).symm
  rw [show single (0 : ι → ℤ) (∏ j, ∏ i ∈ Finset.range (n j),
      (1 - (RatFunc.X : RatFunc k) ^ (2 * d j) * (RatFunc.X ^ (2 * d j)) ^ i)) =
      ∏ j, single (0 : ι → ℤ) (∏ i ∈ Finset.range (n j),
        (1 - (RatFunc.X : RatFunc k) ^ (2 * d j) * (RatFunc.X ^ (2 * d j)) ^ i)) from
    map_prod (singleZeroRingHom : RatFunc k →+* AddMonoidAlgebra (RatFunc k) (ι → ℤ)) _ _]
  unfold cartanQEv
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_comm, mul_assoc, single_mul_single, add_zero, inv_mul_cancel₀ (hc j), ← one_def,
    mul_one]

/-- The source's own case, in rank two with both `d j = 1` (type `A₂`) over `ℚ`:
`Q^ev(1, 1) = (1 - K₁ ^ 2) (1 - K₂ ^ 2) / (1 - v ^ 2) ^ 2`. -/
theorem cartanQEv_rat_a2 :
    cartanQEv ℚ (fun _ : Fin 2 => 1) (fun _ => 1) =
      (1 - single (Pi.single 0 2) 1) * single 0 (1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹ *
        ((1 - single (Pi.single 1 2) 1) * single 0 (1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹) := by
  rw [cartanQEv_eq_prod_single, Fin.prod_univ_two, cartanQEv_single_one, cartanQEv_single_one]

/-- The source's own case, in rank two with `d = (2, 1)` (type `B₂`) over `ℚ`: the first factor
of `Q^ev(1, 1)` has the denominator `1 - q ^ 2 = 1 - v ^ 4`, the second `1 - q = 1 - v ^ 2`. -/
theorem cartanQEv_rat_b2 :
    cartanQEv ℚ (![2, 1] : Fin 2 → ℕ) (fun _ => 1) =
      (1 - single (Pi.single 0 2) 1) * single 0 (1 - (RatFunc.X : RatFunc ℚ) ^ 4)⁻¹ *
        ((1 - single (Pi.single 1 2) 1) * single 0 (1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹) := by
  rw [cartanQEv_eq_prod_single, Fin.prod_univ_two, cartanQEv_single_one, cartanQEv_single_one]
  rfl

/-- Non-example. For `d j ≥ 1` the element `Q^ev(e_j)` is not `1 = Q^ev(0)`: its coefficient of
`K_j ^ 2` is `-1 / (1 - q_j)`, which is not zero. -/
theorem cartanQEv_single_one_ne_one (d : ι → ℕ) (j : ι) (hd : d j ≠ 0) :
    cartanQEv k d (Pi.single j 1) ≠ 1 := by
  intro h
  have hne : (0 : ι → ℤ) ≠ Pi.single j 2 := fun h0 => by
    have := congrFun h0 j
    simp at this
  have h2 := congrArg (fun x => x.coeff (Pi.single j (2 : ℤ))) h
  simp only [cartanQEv_single_one, sub_mul, one_mul, single_mul_single, add_zero, coeff_sub,
    coeff_single, Finsupp.sub_apply, Finsupp.single_apply, one_def, if_neg hne, if_true,
    zero_sub, neg_eq_zero, inv_eq_zero, sub_eq_zero] at h2
  exact X_pow_ne_one k (by simp [hd]) h2.symm

/-- Junk value. For `d j = 0` the denominator `1 - q_j` of `Q^ev(e_j)` vanishes and the element
is `0`. -/
theorem cartanQEv_single_one_of_eq_zero (d : ι → ℕ) (j : ι) (hd : d j = 0) :
    cartanQEv k d (Pi.single j 1) = 0 := by
  rw [cartanQEv_single_one, hd]
  simp

end CartanQEvSanity

end HabiroLe
