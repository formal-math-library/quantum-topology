import Canon.QuantumGroup.CartanQ
import Mathlib.Tactic.NormNum

/-!
# Tests for the elements `Q(n, δ)`

The closed form `Q(n, δ) = Q^ev(n) K^δ`; the values `Q(n, 0) = Q^ev(n)`, `Q(0, δ) = K^δ` and
`Q(e_j, e_j) = (K_j - K_j ^ 3) / (1 - q_j)`; the factorisation `Q(n, δ) = Q(n, 0) Q(0, δ)`; the
source's own case over `ℚ` in rank two; that `δ` is read off from `Q(0, δ)`; a non-example; and
the value `0` outside the source's range `d j ≥ 1`.
-/

namespace HabiroLe

namespace CartanQSanity

open AddMonoidAlgebra

variable (k : Type) [Field k] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The product of the powers `K_j ^ δ j` is the monomial with exponent vector `δ`. -/
theorem prod_single_pow (δ : ι → Fin 2) :
    ∏ j, single (Pi.single j 1) (1 : RatFunc k) ^ (δ j : ℕ) =
      single (fun j => ((δ j : ℕ) : ℤ)) (1 : RatFunc k) := by
  have h1 : ∀ j, single (Pi.single j 1) (1 : RatFunc k) ^ (δ j : ℕ) =
      single ((δ j : ℕ) • (Pi.single j 1 : ι → ℤ)) (1 : RatFunc k) := fun j => by
    rw [single_pow, one_pow]
  have h2 : ∀ s : Finset ι, ∏ j ∈ s, single ((δ j : ℕ) • (Pi.single j 1 : ι → ℤ)) (1 : RatFunc k) =
      single (∑ j ∈ s, (δ j : ℕ) • (Pi.single j 1 : ι → ℤ)) (1 : RatFunc k) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simp [one_def]
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, single_mul_single,
        one_mul]
  rw [Finset.prod_congr rfl fun j _ => h1 j, h2]
  congr 1
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- Value. `Q(n, δ) = Q^ev(n) K^δ`, where `K^δ` is the monomial with exponent vector `δ`. -/
theorem cartanQ_eq_mul_single (d n : ι → ℕ) (δ : ι → Fin 2) :
    cartanQ k d n δ = cartanQEv k d n * single (fun j => ((δ j : ℕ) : ℤ)) (1 : RatFunc k) := by
  rw [cartanQ, prod_single_pow]

/-- Value. `Q(n, 0) = Q^ev(n)`. -/
theorem cartanQ_zero_right (d n : ι → ℕ) : cartanQ k d n 0 = cartanQEv k d n := by
  simp [cartanQ]

/-- Value. `Q(0, δ) = K^δ`: since `Q^ev(0) = 1`, only the monomial is left. -/
theorem cartanQ_zero_left (d : ι → ℕ) (δ : ι → Fin 2) :
    cartanQ k d 0 δ = single (fun j => ((δ j : ℕ) : ℤ)) (1 : RatFunc k) := by
  rw [cartanQ_eq_mul_single]
  simp [cartanQEv, one_def]

/-- Property. `Q(n, δ) = Q(n, 0) Q(0, δ)`. -/
theorem cartanQ_eq_mul (d n : ι → ℕ) (δ : ι → Fin 2) :
    cartanQ k d n δ = cartanQ k d n 0 * cartanQ k d 0 δ := by
  rw [cartanQ_zero_right, cartanQ_zero_left, cartanQ_eq_mul_single]

/-- `Q^ev(e_j) = (1 - K_j ^ 2) / (1 - q_j)`. -/
theorem cartanQEv_unit (d : ι → ℕ) (j : ι) :
    cartanQEv k d (Pi.single j 1) =
      (1 - single (Pi.single j 2) 1) * single 0 (1 - (RatFunc.X : RatFunc k) ^ (2 * d j))⁻¹ := by
  unfold cartanQEv
  rw [Finset.prod_eq_single j]
  · rw [Pi.single_eq_same, show ⌊((1 : ℕ) : ℚ) / 2⌋ = 0 by norm_num [Int.floor_eq_iff],
      show ⌊(((1 : ℕ) : ℚ) - 1) / 2⌋ = 0 by norm_num]
    simp [← one_def]
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij, one_def]
  · simp

omit [Fintype ι] in
/-- The exponent vector of the tuple `δ = e_j` is the `j`-th unit vector. -/
theorem cast_single (j : ι) :
    (fun i => (((Pi.single j 1 : ι → Fin 2) i : ℕ) : ℤ)) = Pi.single j 1 := by
  funext i
  by_cases h : i = j
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

/-- Value. `Q(e_j, e_j) = (K_j - K_j ^ 3) / (1 - q_j)`. -/
theorem cartanQ_unit_unit (d : ι → ℕ) (j : ι) :
    cartanQ k d (Pi.single j 1) (Pi.single j 1) =
      (single (Pi.single j 1) 1 - single (Pi.single j 3) 1) *
        single 0 (1 - (RatFunc.X : RatFunc k) ^ (2 * d j))⁻¹ := by
  rw [cartanQ_eq_mul_single, cartanQEv_unit, cast_single, mul_right_comm, sub_mul, one_mul,
    single_mul_single, one_mul, ← Pi.single_add]
  norm_num

/-- The source's own case over `ℚ`, in rank two with `d = (2, 1)` (type `B₂`):
`Q((1, 0), (1, 1)) = (1 - K₁ ^ 2) / (1 - v ^ 4) * K₁ K₂`. -/
theorem cartanQ_rat_b2 :
    cartanQ ℚ (![2, 1] : Fin 2 → ℕ) (Pi.single 0 1) (fun _ => 1) =
      (1 - single (Pi.single 0 2) 1) * single 0 (1 - (RatFunc.X : RatFunc ℚ) ^ 4)⁻¹ *
        single (fun _ => 1) 1 := by
  rw [cartanQ_eq_mul_single, cartanQEv_unit]
  rfl

/-- Property. The tuple `δ` is determined by `Q(0, δ)`: distinct `δ` give distinct monomials. -/
theorem cartanQ_zero_left_injective (d : ι → ℕ) :
    Function.Injective (cartanQ k d 0) := by
  intro δ δ' h
  rw [cartanQ_zero_left, cartanQ_zero_left] at h
  have h2 := congrArg (fun x => x.coeff (fun j => ((δ j : ℕ) : ℤ))) h
  simp only [coeff_single, Finsupp.single_apply, if_true] at h2
  have h3 : (fun j => ((δ' j : ℕ) : ℤ)) = fun j => ((δ j : ℕ) : ℤ) := by
    by_contra hne
    rw [if_neg hne] at h2
    exact one_ne_zero h2
  funext j
  exact Fin.ext (by exact_mod_cast (congrFun h3 j).symm)

/-- Non-example. `Q(0, e_j) = K_j` is not `1 = Q(0, 0)`. -/
theorem cartanQ_zero_unit_ne_one (d : ι → ℕ) (j : ι) :
    cartanQ k d 0 (Pi.single j 1) ≠ 1 := by
  intro h
  have h0 : cartanQ k d 0 (0 : ι → Fin 2) = 1 := by
    rw [cartanQ_zero_left]
    rfl
  have h1 := congrFun (cartanQ_zero_left_injective k d (h.trans h0.symm)) j
  simp at h1

/-- Junk value. For `d j = 0` the denominator `1 - q_j` of `Q^ev(e_j)` vanishes, and
`Q(e_j, δ) = 0` for every `δ`. -/
theorem cartanQ_unit_of_eq_zero (d : ι → ℕ) (j : ι) (hd : d j = 0) (δ : ι → Fin 2) :
    cartanQ k d (Pi.single j 1) δ = 0 := by
  rw [cartanQ_eq_mul_single, cartanQEv_unit, hd]
  simp

end CartanQSanity

end HabiroLe
