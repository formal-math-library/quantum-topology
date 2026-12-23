import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The symmetry of the colour sum of the twist knots

For a unit `z` with `z ^ (2 * N) = -1` up to a double zero, a sum over the inner colours of a twist
knot is invariant under `k ↦ N - 1 - k`.  The sum and a companion of it satisfy a two-term
recurrence of determinant one which is its own reflection, so their Wronskian with the reflected
pair is constant and odd.

## Main definitions

* `KashaevVolumeConjecture.TwistKnots.colourSum`: the sum.

## Main results

* `KashaevVolumeConjecture.TwistKnots.colourSum_reflect`: the symmetry.
-/

open Finset

namespace KashaevVolumeConjecture.TwistKnots

variable {R : Type*} [CommRing R] (z : Rˣ) (N : ℕ) (d : ℕ → R)

/-- The factor `z ^ (2 * m - N) + z ^ (N - 2 * m)`, invariant under `m ↦ N - m`. -/
def turned (m : ℕ) : R :=
  ((z ^ (2 * m - N : ℤ) : Rˣ) : R) + ((z ^ (N - 2 * m : ℤ) : Rˣ) : R)

/-- The factor `z ^ (2 * j) - z ^ (- 2 * j)`. -/
def brace (j : ℕ) : R := ((z ^ (2 * j : ℤ) : Rˣ) : R) - ((z ^ (-(2 * j) : ℤ) : Rˣ) : R)

/-- The terms of the sum over the inner colours, with the inverses `d` of the factors `brace`. -/
def colourTerm (k j : ℕ) : R := (∏ m ∈ range k, turned z N (m + 1)) *
  ((-1) ^ j * ∏ i ∈ range j, (turned z N (k + i + 1) * d (i + 1)) ^ 2)

/-- The sum over the inner colours. -/
def colourSum (k : ℕ) : R := ∑ j ∈ range (N - k), colourTerm z N d k j

/-- The companion of the sum over the inner colours. -/
def colourMoment (k : ℕ) : R :=
  ∑ j ∈ range (N - k), colourTerm z N d k j * ((z ^ (2 * (k + 2 * j + 1) - N : ℤ) : Rˣ) : R)

variable {z N d} {k j : ℕ}

/-- Consecutive terms of a sum. -/
theorem colourTerm_succ_mul (hd : brace z (j + 1) * d (j + 1) = 1) :
    colourTerm z N d k (j + 1) * brace z (j + 1) ^ 2 =
      -(colourTerm z N d k j * turned z N (k + j + 1) ^ 2) := by
  rw [colourTerm, colourTerm, prod_range_succ, pow_succ]
  linear_combination (-((∏ m ∈ range k, turned z N (m + 1)) * ((-1) ^ j *
    ∏ i ∈ range j, (turned z N (k + i + 1) * d (i + 1)) ^ 2)) * turned z N (k + j + 1) ^ 2) *
      (brace z (j + 1) * d (j + 1) + 1) * hd

/-- The same terms of consecutive sums. -/
theorem turned_mul_colourTerm : turned z N (k + 1) * colourTerm z N d (k + 1) j =
    colourTerm z N d k j * turned z N (k + j + 1) ^ 2 := by
  have h := prod_range_succ (fun i => turned z N (k + i + 1)) j
  rw [prod_range_succ'] at h
  simp only [add_zero, ← add_assoc] at h
  have h1 : ∏ i ∈ range j, turned z N (k + 1 + i + 1) = ∏ i ∈ range j, turned z N (k + i + 1 + 1) :=
    prod_congr rfl fun i _ => by rw [add_right_comm k 1 i]
  rw [colourTerm, colourTerm, prod_pow, prod_pow, prod_mul_distrib, prod_mul_distrib, h1,
    prod_range_succ _ k]
  linear_combination ((∏ m ∈ range k, turned z N (m + 1)) * (-1) ^ j *
    (∏ i ∈ range j, d (i + 1)) ^ 2) * ((∏ i ∈ range j, turned z N (k + i + 1 + 1)) *
      turned z N (k + 1) + (∏ i ∈ range j, turned z N (k + i + 1)) * turned z N (k + j + 1)) * h

/-- The factor is invariant under `m ↦ N - m`. -/
theorem turned_reflect {m : ℕ} (hm : m ≤ N) : turned z N (N - m) = turned z N m := by
  rw [turned, turned, Nat.cast_sub hm, add_comm]
  congr 3 <;> ring_nf

/-- Consecutive sums with the same factors. -/
theorem sum_colourTerm_succ (hN : turned z N 0 ^ 2 = 0) (hk : k < N) (f : ℕ → R) :
    turned z N (k + 1) * ∑ j ∈ range (N - (k + 1)), colourTerm z N d (k + 1) j * f j =
      ∑ j ∈ range (N - k), colourTerm z N d k j * (turned z N (k + j + 1) ^ 2 * f j) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have h := turned_reflect (z := z) (Nat.zero_le (k + n + 1))
  rw [Nat.sub_zero] at h
  rw [show k + n + 1 - k = n + 1 by omega, sum_range_succ, show k + n + 1 - (k + 1) = n by omega,
    h, hN, zero_mul, mul_zero, add_zero, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, turned_mul_colourTerm, mul_assoc]

/-- A telescoping sum. -/
theorem sum_colourTerm_mul (hN : turned z N 0 ^ 2 = 0)
    (hd : ∀ j, 0 < j → j < N → brace z j * d j = 1) (hk : k < N) (g : ℕ → R) :
    ∑ j ∈ range (N - k), colourTerm z N d k j *
      (turned z N (k + j + 1) ^ 2 * g (j + 1) + brace z j ^ 2 * g j) = 0 := by
  have h : ∀ n, k + n < N → ∑ j ∈ range (n + 1), colourTerm z N d k j *
      (turned z N (k + j + 1) ^ 2 * g (j + 1) + brace z j ^ 2 * g j) =
        colourTerm z N d k n * turned z N (k + n + 1) ^ 2 * g (n + 1) := fun n hn => by
    induction n with
    | zero => simp [brace, mul_assoc]
    | succ n ih =>
      rw [sum_range_succ, ih (by omega)]
      linear_combination g (n + 1) *
        colourTerm_succ_mul (z := z) (N := N) (k := k) (hd (n + 1) (by omega) (by omega))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have h1 := turned_reflect (z := z) (Nat.zero_le (k + n + 1))
  rw [Nat.sub_zero] at h1
  rw [show k + n + 1 - k = n + 1 by omega, h n (by omega), h1, hN, mul_zero, zero_mul]

/-- The factors of the terms in two variables. -/
theorem turned_add (k j : ℕ) : turned z N (k + j + 1) =
    ((z ^ (2 * (k + 1) - N : ℤ) : Rˣ) : R) * ((z ^ (2 * j : ℤ) : Rˣ) : R) +
      (((z ^ (2 * (k + 1) - N : ℤ))⁻¹ : Rˣ) : R) * (((z ^ (2 * j : ℤ))⁻¹ : Rˣ) : R) := by
  rw [turned, ← Units.val_mul, ← Units.val_mul, ← zpow_neg, ← zpow_neg, ← zpow_add, ← zpow_add]
  push_cast
  ring_nf

/-- The factor as a difference of inverse units. -/
theorem brace_eq (j : ℕ) : brace z j =
    ((z ^ (2 * j : ℤ) : Rˣ) : R) - (((z ^ (2 * j : ℤ))⁻¹ : Rˣ) : R) := by
  rw [brace, zpow_neg]

/-- The factors of the companion in two variables. -/
theorem moment_factor (k j : ℕ) : ((z ^ (2 * (k + 2 * j + 1) - N : ℤ) : Rˣ) : R) =
    ((z ^ (2 * (k + 1) - N : ℤ) : Rˣ) : R) * ((z ^ (2 * j : ℤ) : Rˣ) : R) ^ 2 := by
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add]
  push_cast
  ring_nf

/-- **The recurrence of the sum.** -/
theorem turned_mul_colourSum (hN : turned z N 0 ^ 2 = 0)
    (hd : ∀ j, 0 < j → j < N → brace z j * d j = 1) (hk : k < N)
    (hb : IsUnit (turned z N (k + 1))) :
    turned z N (k + 1) * colourSum z N d (k + 1) = 2 * colourSum z N d k +
      (((z ^ (2 * (k + 1) - N : ℤ) : Rˣ) : R) - (((z ^ (2 * (k + 1) - N : ℤ))⁻¹ : Rˣ) : R)) *
        colourMoment z N d k := by
  have h1 := sum_colourTerm_succ (d := d) hN hk 1
  have h2 := sum_colourTerm_mul hN hd hk 1
  have h3 := turned_add (z := z) (N := N) k 0
  have hA := (z ^ (2 * (k + 1) - N : ℤ)).mul_inv
  have hx : ∀ j : ℕ, ((z ^ (2 * j : ℤ) : Rˣ) : R) * (((z ^ (2 * j : ℤ))⁻¹ : Rˣ) : R) = 1 :=
    fun j => (z ^ (2 * j : ℤ)).mul_inv
  simp only [Pi.one_apply, mul_one, turned_add, brace_eq] at h1 h2
  simp only [add_zero, Nat.cast_zero, mul_zero, zpow_zero, inv_one, Units.val_one, mul_one] at h3
  rw [colourSum, colourSum, colourMoment]
  simp only [moment_factor]
  generalize ((z ^ (2 * (k + 1) - N : ℤ) : Rˣ) : R) = A at *
  generalize (((z ^ (2 * (k + 1) - N : ℤ))⁻¹ : Rˣ) : R) = A' at *
  set x : ℕ → R := fun j => ((z ^ (2 * j : ℤ) : Rˣ) : R)
  set x' : ℕ → R := fun j => (((z ^ (2 * j : ℤ))⁻¹ : Rˣ) : R)
  set t : ℕ → R := colourTerm z N d k
  have e1 : ∑ j ∈ range (N - k), t j * (A * x j + A' * x' j) ^ 2 = 2 * ∑ j ∈ range (N - k), t j +
      A * ∑ j ∈ range (N - k), t j * (A * x j ^ 2) +
        A' * ∑ j ∈ range (N - k), t j * (A' * x' j ^ 2) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by linear_combination 2 * t j * (A * A' * hx j + hA)
  have e2 : ∑ j ∈ range (N - k), t j * ((A * x j + A' * x' j) ^ 2 + (x j - x' j) ^ 2) =
      (A + A') * (∑ j ∈ range (N - k), t j * (A * x j ^ 2) +
        ∑ j ∈ range (N - k), t j * (A' * x' j ^ 2)) := by
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun j _ => by
      linear_combination t j * (2 * x j * x' j - x j ^ 2 - x' j ^ 2) * hA
  have e3 : ∑ j ∈ range (N - k), t j * (A * x j ^ 2) +
      ∑ j ∈ range (N - k), t j * (A' * x' j ^ 2) = 0 :=
    hb.mul_right_eq_zero.1 (h3 ▸ e2.symm.trans h2)
  linear_combination h1 + e1 + A' * e3

/-- **The recurrence of the companion.** -/
theorem turned_mul_colourMoment (hN : turned z N 0 ^ 2 = 0)
    (hd : ∀ j, 0 < j → j < N → brace z j * d j = 1) (hk : k < N)
    (hb : IsUnit (turned z N (k + 1))) :
    turned z N (k + 2) * colourMoment z N d (k + 1) = 2 * colourMoment z N d k -
      (((z ^ (2 * (k + 1) - N : ℤ) : Rˣ) : R) - (((z ^ (2 * (k + 1) - N : ℤ))⁻¹ : Rˣ) : R)) *
        colourSum z N d k := by
  have h1 := sum_colourTerm_succ (d := d) hN hk
    fun j => ((z ^ (2 * ((k + 1 : ℕ) + 2 * j + 1) - N : ℤ) : Rˣ) : R)
  have h2 := sum_colourTerm_mul hN hd hk fun j => ((z ^ (2 * (k + 2 * j) - N : ℤ) : Rˣ) : R)
  have h3 := turned_add (z := z) (N := N) k 0
  have h4 := turned_add (z := z) (N := N) k 1
  have hA := (z ^ (2 * (k + 1) - N : ℤ)).mul_inv
  have hx : ∀ j : ℕ, ((z ^ (2 * j : ℤ) : Rˣ) : R) * (((z ^ (2 * j : ℤ))⁻¹ : Rˣ) : R) = 1 :=
    fun j => (z ^ (2 * j : ℤ)).mul_inv
  have h5 : ∀ j : ℕ, ((z ^ (2 * ((k + 1 : ℕ) + 2 * j + 1) - N : ℤ) : Rˣ) : R) =
      ((z ^ (2 * (1 : ℕ) : ℤ) : Rˣ) : R) * (((z ^ (2 * (k + 1) - N : ℤ) : Rˣ) : R) *
        ((z ^ (2 * j : ℤ) : Rˣ) : R) ^ 2) := fun j => by
    rw [← moment_factor, ← Units.val_mul, ← zpow_add]
    push_cast
    ring_nf
  have h6 : ∀ j : ℕ, ((z ^ (2 * (k + 2 * j) - N : ℤ) : Rˣ) : R) =
      (((z ^ (2 * (1 : ℕ) : ℤ))⁻¹ : Rˣ) : R) * (((z ^ (2 * (k + 1) - N : ℤ) : Rˣ) : R) *
        ((z ^ (2 * j : ℤ) : Rˣ) : R) ^ 2) := fun j => by
    rw [← moment_factor, ← Units.val_mul, ← zpow_neg, ← zpow_add]
    push_cast
    ring_nf
  have h7 : ∀ j : ℕ, ((z ^ (2 * (k + 2 * (j + 1 : ℕ)) - N : ℤ) : Rˣ) : R) =
      ((z ^ (2 * (1 : ℕ) : ℤ) : Rˣ) : R) * (((z ^ (2 * (k + 1) - N : ℤ) : Rˣ) : R) *
        ((z ^ (2 * j : ℤ) : Rˣ) : R) ^ 2) := fun j => by
    rw [← h5]
    push_cast
    ring_nf
  simp only [h7] at h2
  simp only [turned_add, brace_eq, h5, h6] at h1 h2
  simp only [add_zero, Nat.cast_zero, mul_zero, zpow_zero, inv_one, Units.val_one, mul_one] at h3
  rw [colourMoment, colourMoment, colourSum, h4]
  simp only [h5, moment_factor]
  have hw := hx 1
  generalize ((z ^ (2 * (k + 1) - N : ℤ) : Rˣ) : R) = A at *
  generalize (((z ^ (2 * (k + 1) - N : ℤ))⁻¹ : Rˣ) : R) = A' at *
  set x : ℕ → R := fun j => ((z ^ (2 * j : ℤ) : Rˣ) : R)
  set x' : ℕ → R := fun j => (((z ^ (2 * j : ℤ))⁻¹ : Rˣ) : R)
  set t : ℕ → R := colourTerm z N d k
  have e1 : ∑ j ∈ range (N - k), t j * ((A * x j + A' * x' j) ^ 2 * (x 1 * (A * x j ^ 2))) =
      x 1 * (2 * ∑ j ∈ range (N - k), t j * (A * x j ^ 2) +
        A * ∑ j ∈ range (N - k), t j * (A * x j ^ 2) ^ 2 + A' * ∑ j ∈ range (N - k), t j) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun j _ => by
      linear_combination t j * x 1 * ((A' * (x j * x' j + 1) + 2 * A * x j ^ 2) * hx j +
        (A' * (x j * x' j) ^ 2 + 2 * A * x j ^ 2 * (x j * x' j)) * hA)
  have e2 : ∑ j ∈ range (N - k), t j * ((A * x j + A' * x' j) ^ 2 * (x 1 * (A * x j ^ 2)) +
      (x j - x' j) ^ 2 * (x' 1 * (A * x j ^ 2))) =
        (A * x 1 + A' * x' 1) * ∑ j ∈ range (N - k), t j * (A * x j ^ 2) ^ 2 +
          2 * (x 1 - x' 1) * ∑ j ∈ range (N - k), t j * (A * x j ^ 2) +
            (A' * x 1 + A * x' 1) * ∑ j ∈ range (N - k), t j := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by
      linear_combination t j * x 1 * ((A' * (x j * x' j + 1) + 2 * A * x j ^ 2) * hx j +
        (A' * (x j * x' j) ^ 2 + 2 * A * x j ^ 2 * (x j * x' j)) * hA) + t j * x' 1 *
          ((A * (x j * x' j + 1) - 2 * A * x j ^ 2) * hx j - A * x j ^ 4 * hA)
  have e3 := h1.trans e1
  have e4 := e2.symm.trans h2
  refine hb.mul_left_cancel ?_
  rw [h3] at e3 ⊢
  linear_combination (A * x 1 + A' * x' 1) * e3 + A * x 1 * e4 +
    (2 * (A + A') * ∑ j ∈ range (N - k), t j * (A * x j ^ 2) +
      (A' ^ 2 - A ^ 2) * ∑ j ∈ range (N - k), t j) * hw

/-- **The symmetry of the sum over the inner colours.** -/
theorem colourSum_reflect (h2 : IsUnit (2 : R)) (hN : turned z N 0 ^ 2 = 0)
    (hd : ∀ j, 0 < j → j < N → brace z j * d j = 1)
    (hb : ∀ m, 0 < m → m < N → IsUnit (turned z N m)) (hC : ∀ k < N, IsUnit (colourSum z N d k))
    (hC' : IsUnit (colourSum z N d 0 + colourSum z N d (N - 1))) (hk : k < N) :
    colourSum z N d (N - 1 - k) = colourSum z N d k := by
  set C : ℕ → R := colourSum z N d
  set M : ℕ → R := fun k => turned z N (k + 1) * colourMoment z N d k with hM
  set b : ℕ → R := fun k => turned z N (k + 1) with hbdef
  set e : ℕ → R := fun k => ((z ^ (2 * (k + 1) - N : ℤ) : Rˣ) : R) -
    (((z ^ (2 * (k + 1) - N : ℤ))⁻¹ : Rˣ) : R) with he
  have hS : ∀ k, b k ^ 2 - e k ^ 2 = 4 := fun k => by
    have h := turned_add (z := z) (N := N) k 0
    simp only [add_zero, Nat.cast_zero, mul_zero, zpow_zero, inv_one, Units.val_one, mul_one] at h
    simp only [hbdef, he, h]
    linear_combination 4 * (z ^ (2 * (k + 1) - N : ℤ)).mul_inv
  have hbu : ∀ k, k + 1 < N → IsUnit (b k) := fun k hk => hb (k + 1) (by omega) hk
  -- the steps of the two sums
  have F1 : ∀ k, k + 1 < N → b k ^ 2 * C (k + 1) = 2 * b k * C k + e k * M k := fun k hk => by
    linear_combination b k * turned_mul_colourSum hN hd (by omega) (hbu k hk)
  have F2 : ∀ k, k + 1 < N → b k * M (k + 1) = 2 * M k - b k * e k * C k := fun k hk => by
    linear_combination b k * turned_mul_colourMoment hN hd (by omega) (hbu k hk)
  -- the reflected steps
  have hr : ∀ k, k + 1 < N →
      b (N - 1 - (k + 1)) = b k ∧ e (N - 1 - (k + 1)) = -e k := fun k hk => by
    have h1 : (2 * (((N - 1 - (k + 1) : ℕ) : ℤ) + 1) - N : ℤ) = -(2 * (k + 1) - N) := by omega
    refine ⟨?_, ?_⟩
    · simp only [hbdef]
      rw [show N - 1 - (k + 1) + 1 = N - (k + 1) by omega, turned_reflect (by omega)]
    · simp only [he]
      rw [h1, zpow_neg, inv_inv, neg_sub]
  have G1 : ∀ k, k + 1 < N → b k ^ 2 * C (N - 1 - k) =
      2 * b k * C (N - 1 - (k + 1)) - e k * M (N - 1 - (k + 1)) := fun k hk => by
    have h := F1 (N - 1 - (k + 1)) (by omega)
    rw [(hr k hk).1, (hr k hk).2, show N - 1 - (k + 1) + 1 = N - 1 - k by omega] at h
    linear_combination h
  have G2 : ∀ k, k + 1 < N → b k * M (N - 1 - k) =
      2 * M (N - 1 - (k + 1)) + b k * e k * C (N - 1 - (k + 1)) := fun k hk => by
    have h := F2 (N - 1 - (k + 1)) (by omega)
    rw [(hr k hk).1, (hr k hk).2, show N - 1 - (k + 1) + 1 = N - 1 - k by omega] at h
    linear_combination h
  -- the Wronskian is constant and odd
  have hW : ∀ k < N, C k * M (N - 1 - k) - C (N - 1 - k) * M k =
      C 0 * M (N - 1) - C (N - 1) * M 0 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [← ih (by omega)]
      refine ((hbu k hk).pow 2).mul_left_cancel ?_
      linear_combination M (N - 1 - (k + 1)) * F1 k hk - b k * C (N - 1 - (k + 1)) * F2 k hk -
        b k * C k * G2 k hk + M k * G1 k hk
  have hW0 : C 0 * M (N - 1) - C (N - 1) * M 0 = 0 := by
    have h := hW (N - 1) (by omega)
    rw [Nat.sub_self] at h
    exact h2.mul_right_eq_zero.1 (by linear_combination -h)
  -- so the two sums are proportional
  have hstep : ∀ k, k + 1 < N →
      C (k + 1) * C (N - 1 - k) = C k * C (N - 1 - (k + 1)) := fun k hk => by
    refine ((hbu k hk).pow 4).mul_left_cancel ?_
    linear_combination b k ^ 2 * C (N - 1 - k) * F1 k hk + C k * (2 * b k * G1 k hk +
      e k * b k * G2 k hk) - b k ^ 2 * e k * ((hW k (by omega)).trans hW0) -
        b k ^ 2 * C k * C (N - 1 - (k + 1)) * hS k
  have hratio : ∀ k < N, C (N - 1 - k) * C 0 = C k * C (N - 1) := fun k => by
    induction k with
    | zero => exact fun _ => mul_comm _ _
    | succ k ih =>
      intro hk
      refine (hC k (by omega)).mul_left_cancel ?_
      linear_combination C (k + 1) * ih (by omega) - C 0 * hstep k hk
  have h0 : C (N - 1) = C 0 := by
    have h := hratio (N - 1) (by omega)
    rw [Nat.sub_self] at h
    exact sub_eq_zero.1 (hC'.mul_left_eq_zero.1 (by linear_combination -h))
  refine (hC 0 (by omega)).mul_right_cancel ?_
  rw [hratio k hk, h0]

end KashaevVolumeConjecture.TwistKnots
