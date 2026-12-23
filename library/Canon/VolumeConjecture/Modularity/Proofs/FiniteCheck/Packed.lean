/-
Sequences of residues packed into single natural numbers.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-!
# Packed sequences

A sequence of small numbers `f i` is kept as the single number `∑ f i B ^ i`, `B = 2 ^ digitSize`.
The digits of a product of two packed sequences are their convolution, and the kernel multiplies
and shifts such numbers in one step; so checks by `decide +kernel` of identities of convolutions
are linear in the length.  The loops are `Nat.rec` with accumulators and their bodies call the
functions of `Nat` that the kernel computes with binary numbers: other forms cost several times
more.

## Main definitions

* `VolumeConjecture.ModularityAux.pack`, `VolumeConjecture.ModularityAux.digit`.

## Main results

* `VolumeConjecture.ModularityAux.digit_pack_mul_pack`: the digits of a product.
-/

open Finset

namespace VolumeConjecture.ModularityAux

/-- The number of bits of a digit: room for `1024` products of two residues below `2 ^ 15`. -/
def digitSize : ℕ := 40

/-- The digit at the place `i`. -/
def digit (i G : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight G (Nat.mul digitSize i)) 1099511627775

/-- The digits `f i`, `i < n`, shifted in below those of `T`. -/
def packBelow (f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ :=
  Nat.rec (fun T => T) (fun i r T => r (Nat.add (Nat.shiftLeft T digitSize) (f i))) n

/-- The number with digits `f i`, `i < n`. -/
def pack (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  packBelow f n 0

theorem digit_eq (i G : ℕ) : digit i G = G / 2 ^ (digitSize * i) % 2 ^ digitSize := by
  show G >>> (digitSize * i) &&& 2 ^ 40 - 1 = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, digitSize]

theorem pack_eq_sum (f : ℕ → ℕ) (n : ℕ) :
    pack f n = ∑ i ∈ range n, f i * (2 ^ digitSize) ^ i := by
  have h : ∀ n T, packBelow f n T =
      T * (2 ^ digitSize) ^ n + ∑ i ∈ range n, f i * (2 ^ digitSize) ^ i := fun n => by
    induction n with
    | zero => exact fun T => by simp [packBelow]
    | succ n ih =>
      intro T
      show packBelow f n (T <<< digitSize + f n) = _
      rw [ih, sum_range_succ, Nat.shiftLeft_eq, pow_succ]
      ring
  rw [pack, h, zero_mul, zero_add]

theorem sum_mul_pow_lt {B : ℕ} {c : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, c i < B) :
    ∑ i ∈ range n, c i * B ^ i < B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h1 := ih fun i hi => h i (hi.trans n.lt_succ_self)
    have h2 : (c n + 1) * B ^ n ≤ B * B ^ n := Nat.mul_le_mul_right _ (h n n.lt_succ_self)
    rw [add_mul, one_mul, ← pow_succ'] at h2
    omega

/-- The digits of a number are its digits. -/
theorem digit_sum {c : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, c i < 2 ^ digitSize) (t : ℕ) :
    digit t (∑ i ∈ range n, c i * (2 ^ digitSize) ^ i) = if t < n then c t else 0 := by
  have hB : 0 < (2 ^ digitSize : ℕ) := Nat.two_pow_pos _
  rw [digit_eq, pow_mul]
  generalize 2 ^ digitSize = B at *
  split_ifs with ht
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [sum_range_add, sum_range_succ,
      sum_congr rfl fun i _ => show c (t + 1 + i) * B ^ (t + 1 + i) =
        B ^ t * (B * (c (t + 1 + i) * B ^ i)) by ring,
      ← mul_sum, ← mul_sum, mul_comm (c t),
      show ∑ i ∈ range t, c i * B ^ i + B ^ t * c t +
          B ^ t * (B * ∑ i ∈ range k, c (t + 1 + i) * B ^ i) =
        ∑ i ∈ range t, c i * B ^ i + B ^ t * (c t + B * ∑ i ∈ range k, c (t + 1 + i) * B ^ i) by
        ring,
      Nat.add_mul_div_left _ _ (Nat.pow_pos hB),
      Nat.div_eq_of_lt (sum_mul_pow_lt fun i hi => h i (by omega)), zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h t (by omega))]
  · rw [Nat.div_eq_of_lt ((sum_mul_pow_lt h).trans_le
      (Nat.pow_le_pow_right hB (not_lt.1 ht))), Nat.zero_mod]

theorem digit_pack {f : ℕ → ℕ} {n i : ℕ} (h : ∀ j < n, f j < 2 ^ digitSize) (hi : i < n) :
    digit i (pack f n) = f i := by
  rw [pack_eq_sum, digit_sum h, if_pos hi]

/-- **The digits of a product are the convolution.** -/
theorem digit_pack_mul_pack {f g : ℕ → ℕ} {a b M : ℕ} (hf : ∀ i < a, f i < M)
    (hg : ∀ j < b, g j < M) (hM : a * (M * M) ≤ 2 ^ digitSize) (t : ℕ) :
    digit t (pack f a * pack g b) =
      ∑ i ∈ range a, if i ≤ t ∧ t - i < b then f i * g (t - i) else 0 := by
  set c : ℕ → ℕ := fun t => ∑ i ∈ range a, if i ≤ t ∧ t - i < b then f i * g (t - i) else 0
  have hc : ∀ t, c t < 2 ^ digitSize := by
    intro t
    rcases a.eq_zero_or_pos with rfl | ha
    · simp [c]
    refine (sum_lt_sum_of_nonempty (nonempty_range_iff.2 ha.ne') (g := fun _ => M * M) ?_).trans_le
      (by simpa using hM)
    intro i hi
    have hMp : 0 < M := (Nat.zero_le _).trans_lt (hf i (mem_range.1 hi))
    split_ifs with h
    · exact Nat.mul_lt_mul_of_lt_of_lt (hf i (mem_range.1 hi)) (hg _ h.2)
    · exact Nat.mul_pos hMp hMp
  have e : pack f a * pack g b = ∑ t ∈ range (a + b), c t * (2 ^ digitSize) ^ t := by
    rw [pack_eq_sum, pack_eq_sum, sum_mul, sum_congr rfl fun t _ => sum_mul _ _ _, sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [mul_sum, range_eq_Ico (a + b)]
    rw [← sum_Ico_consecutive _ (Nat.zero_le i) (show i ≤ a + b by omega),
      ← sum_Ico_consecutive _ (show i ≤ i + b by omega) (show i + b ≤ a + b by omega),
      sum_eq_zero (s := Ico 0 i), sum_eq_zero (s := Ico (i + b) (a + b)), zero_add, add_zero,
      sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    · refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [if_pos ⟨Nat.le_add_right i j, by omega⟩, Nat.add_sub_cancel_left, pow_add]
      ring
    · intro t ht
      rw [mem_Ico] at ht
      rw [if_neg (by omega), zero_mul]
    · intro t ht
      rw [mem_Ico] at ht
      rw [if_neg (by omega), zero_mul]
  rw [e, digit_sum (fun t _ => hc t) t]
  split_ifs with ht
  · rfl
  · refine (sum_eq_zero fun i hi => ?_).symm
    rw [mem_range] at hi
    rw [if_neg (by omega)]

end VolumeConjecture.ModularityAux
