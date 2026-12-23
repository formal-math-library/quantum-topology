import Canon.Other.Proofs.Lemmas.DiagramAlgebra.ChebyshevQuantumInteger
import Mathlib.Algebra.Field.GeomSum
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The sum of the squares of the quantum integers

For `q` with `q²` a primitive root of unity of order `r ≥ 2`, as for `q` itself of odd order `r`,
one has `(q - q⁻¹)² ∑_{k<r} [k]² = -2r`; this is the value of the Kirby colour on the flat
unknot. For odd `r` the odd `k` give half of it.
-/

namespace Canon

open Finset

variable {K : Type*} [Field K]

theorem sum_pow_primitiveRoot_eq_zero {ζ : Kˣ} {r : ℕ} (h : IsPrimitiveRoot (ζ : K) r)
    (hr : 1 < r) :
    ∑ k ∈ range r, (ζ : K) ^ k = 0 := by
  rw [geom_sum_eq (h.ne_one hr), h.pow_eq_one, sub_self, zero_div]

/-- `(q - q⁻¹)² ∑_{i<r-1} [i+1]² = -2r` when `q²` is a primitive root of order `r ≥ 2`. -/
theorem sq_mul_sum_qInt_sq_of_sq {q : Kˣ} {r : ℕ} (h : IsPrimitiveRoot ((q : K) ^ 2) r)
    (hr : 1 < r) :
    ((q : K) - (q⁻¹ : Kˣ)) ^ 2 * ∑ i ∈ range (r - 1), qInt q ((i : ℤ) + 1) ^ 2 =
      -2 * (r : K) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hstep : ∀ i : ℕ, ((q : K) - (q⁻¹ : Kˣ)) ^ 2 * qInt q ((i : ℤ) + 1) ^ 2 =
      ((q : K) ^ 2) ^ (i + 1) + (((q⁻¹ : Kˣ) : K) ^ 2) ^ (i + 1) - 2 := by
    intro i
    have hq : qInt q ((i : ℤ) + 1) = qNat q (i + 1) := by
      rw [qInt, if_pos (by omega)]; congr 1
    have hinv : ((q : K) ^ (i + 1)) * (((q⁻¹ : Kˣ) : K) ^ (i + 1)) = 1 := by
      rw [← mul_pow]; simp
    rw [hq, ← mul_pow, sub_mul_qNat, ← pow_mul, ← pow_mul, mul_comm 2, pow_mul, pow_mul]
    linear_combination (-2 : K) * hinv
  have h2 : IsPrimitiveRoot ((q : K) ^ 2) (m + 1) := h
  have h2' : IsPrimitiveRoot ((((q⁻¹ : Kˣ) : K)) ^ 2) (m + 1) := by
    simpa [inv_pow] using h.inv
  have key : ∀ x : Kˣ, IsPrimitiveRoot (x : K) (m + 1) →
      ∑ i ∈ range m, (x : K) ^ (i + 1) = -1 := by
    intro x hx
    have := sum_pow_primitiveRoot_eq_zero hx hr
    rw [Finset.sum_range_succ'] at this
    simp only [pow_zero] at this
    linear_combination this
  rw [Nat.add_sub_cancel, Finset.mul_sum]
  simp only [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, card_range,
    nsmul_eq_mul]
  rw [← Units.val_pow_eq_pow_val q 2, ← Units.val_pow_eq_pow_val q⁻¹ 2]
  rw [key _ (by simpa using h2), key _ (by simpa using h2')]
  push_cast
  ring

/-- `(q - q⁻¹)² ∑_{i<r-1} [i+1]² = -2r` for a primitive root `q` of odd order `r ≥ 3`. -/
theorem sq_mul_sum_qInt_sq {q : Kˣ} {r : ℕ} (h : IsPrimitiveRoot (q : K) r) (hodd : Odd r)
    (hr : 1 < r) :
    ((q : K) - (q⁻¹ : Kˣ)) ^ 2 * ∑ i ∈ range (r - 1), qInt q ((i : ℤ) + 1) ^ 2 =
      -2 * (r : K) :=
  sq_mul_sum_qInt_sq_of_sq (h.pow_of_coprime 2 (Nat.coprime_two_left.mpr hodd)) hr

/-- `(q - q⁻¹)² ∑_{i ≤ n} [2i+1]² = -r` when `q²` is a primitive root of order `r = 2n + 3`. -/
theorem sq_mul_sum_odd_qInt_sq {q : Kˣ} {n : ℕ}
    (h : IsPrimitiveRoot ((q : K) ^ 2) (2 * n + 3)) [NeZero (2 : K)] :
    ((q : K) - (q⁻¹ : Kˣ)) ^ 2 * ∑ i ∈ range (n + 1), qInt q ((2 * i + 1 : ℕ) : ℤ) ^ 2 =
      -((2 * n + 3 : ℕ) : K) := by
  have key := sq_mul_sum_qInt_sq_of_sq h (by omega)
  let f : ℕ → K := fun i => ((q : K) - (q⁻¹ : Kˣ)) ^ 2 * qInt q ((i : ℤ) + 1) ^ 2
  have hf : ∀ i, f i = ((q : K) ^ (i + 1) - ((q : K)⁻¹) ^ (i + 1)) ^ 2 := fun i => by
    show ((q : K) - (q⁻¹ : Kˣ)) ^ 2 * qInt q ((i : ℤ) + 1) ^ 2 = _
    rw [show qInt q ((i : ℤ) + 1) = qNat q (i + 1) by rw [qInt, if_pos (by omega)]; congr 1,
      ← mul_pow, sub_mul_qNat]
    simp
  have hrefl : ∀ i j : ℕ, i + 1 + (j + 1) = 2 * n + 3 → f i = f j := fun i j hij => by
    have h1 : ((q : K) ^ (i + 1) * (q : K) ^ (j + 1)) ^ 2 = 1 := by
      rw [← pow_add, hij, ← pow_mul, mul_comm, pow_mul, h.pow_eq_one]
    rw [hf, hf, inv_pow, inv_pow]
    rcases sq_eq_one_iff.1 h1 with e | e
    · rw [eq_inv_of_mul_eq_one_right e, inv_inv]
      ring
    · rw [show (q : K) ^ (j + 1) = -((q : K) ^ (i + 1))⁻¹ by
        field_simp
        linear_combination e]
      rw [inv_neg, inv_inv]
      ring
  have hsum : ∀ N : ℕ, ∑ i ∈ range (2 * N), f i = ∑ i ∈ range N, (f (2 * i) + f (2 * i + 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        sum_range_succ, add_assoc]
  have hhalf : ∑ i ∈ range (n + 1), f (2 * i + 1) = ∑ i ∈ range (n + 1), f (2 * i) := by
    rw [← sum_range_reflect (fun i => f (2 * i)) (n + 1)]
    exact sum_congr rfl fun i hi => hrefl _ _ (by have := mem_range.mp hi; omega)
  rw [mul_sum, show (2 * n + 3 - 1) = 2 * (n + 1) by omega, hsum, sum_add_distrib, hhalf] at key
  rw [mul_sum]
  refine mul_left_cancel₀ (two_ne_zero (α := K)) ?_
  rw [two_mul]
  refine Eq.trans ?_ (key.trans (neg_mul _ _) |>.trans (mul_neg _ _).symm)
  simp [f]

end Canon
