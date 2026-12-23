/-
Tests for the standard 3-cocycles of a finite cyclic group.
-/
import Canon.Published3.GroupCohomology.CyclicThreeCocycle
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Int.Order.Units

/-!
# Tests for the standard 3-cocycles of a finite cyclic group

The formula with a remainder, for a power of a fixed root of unity, and the two cases of the
values.  The cocycles are normalized, multiply as the roots of unity do, and have different
cohomology classes for different roots of unity.  For the group with two elements and the root of
unity `-1` the only value other than `1` is the one at the triple of the nontrivial element; for
the group with three elements the value at a triple depends on which entry comes first.
-/

namespace Published3.CyclicThreeCocycleSanity

open groupCohomology Multiplicative

/-- The formula of the source: for a power `ε ^ s` of a fixed `n`-th root of unity the exponent of
`ε` at `i`, `j`, `k` is `s i (j + k - r) / n`, where `r` is the remainder of `j + k`. -/
theorem value_eq_pow : ∀ (M : Type) [CommGroup M] (n : ℕ) [NeZero n] (ε : M) (s : ℕ)
    (h : (ε ^ s) ^ n = 1) (i j k : ℕ), i < n → j < n → k < n →
    (cyclicThreeCocycle n (ε ^ s) h).1 (ofAdd (i : ZMod n)) (ofAdd (j : ZMod n))
      (ofAdd (k : ZMod n)) = ε ^ (s * i * (j + k - (j + k) % n) / n) := by
  intro M _ n _ ε s h i j k hi hj hk
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have e1 : s * i * (j + k - (j + k) % n) / n = s * (i * ((j + k) / n)) := by
    have e2 : j + k - (j + k) % n = n * ((j + k) / n) := by
      have := Nat.div_add_mod (j + k) n
      omega
    rw [e2, mul_left_comm, Nat.mul_div_cancel_left _ hn, mul_assoc]
  rw [e1, pow_mul]
  simp only [cyclicThreeCocycle, carryCocycle₃, toAdd_ofAdd, ZMod.val_cast_of_lt hi,
    ZMod.val_cast_of_lt hj, ZMod.val_cast_of_lt hk]

/-- The value is a power of the root of unity when the last two entries produce a carry. -/
theorem value_of_le : ∀ (M : Type) [CommGroup M] (n : ℕ) [NeZero n] (ζ : M) (h : ζ ^ n = 1)
    (i j k : ℕ), i < n → j < n → k < n → n ≤ j + k →
    (cyclicThreeCocycle n ζ h).1 (ofAdd (i : ZMod n)) (ofAdd (j : ZMod n))
      (ofAdd (k : ZMod n)) = ζ ^ i := by
  intro M _ n _ ζ h i j k hi hj hk hjk
  have e : (j + k) / n = 1 := by
    rw [Nat.div_eq_iff (by omega)]
    omega
  simp only [cyclicThreeCocycle, carryCocycle₃, toAdd_ofAdd, ZMod.val_cast_of_lt hi,
    ZMod.val_cast_of_lt hj, ZMod.val_cast_of_lt hk, e, mul_one]

/-- The value is `1` when the last two entries produce no carry. -/
theorem value_of_lt : ∀ (M : Type) [CommGroup M] (n : ℕ) [NeZero n] (ζ : M) (h : ζ ^ n = 1)
    (i j k : ℕ), i < n → j < n → k < n → j + k < n →
    (cyclicThreeCocycle n ζ h).1 (ofAdd (i : ZMod n)) (ofAdd (j : ZMod n))
      (ofAdd (k : ZMod n)) = 1 := by
  intro M _ n _ ζ h i j k hi hj hk hjk
  simp only [cyclicThreeCocycle, carryCocycle₃, toAdd_ofAdd, ZMod.val_cast_of_lt hi,
    ZMod.val_cast_of_lt hj, ZMod.val_cast_of_lt hk, Nat.div_eq_of_lt hjk, mul_zero, pow_zero]

/-- The standard 3-cocycles are normalized. -/
theorem isNormalized : ∀ (M : Type) [CommGroup M] (n : ℕ) [NeZero n] (ζ : M) (h : ζ ^ n = 1),
    IsNormalizedMulCocycle₃ (cyclicThreeCocycle n ζ h).1 := by
  intro M _ n _ ζ h
  exact isNormalizedMulCocycle₃_carryCocycle₃ h

/-- The standard 3-cocycle of a product of two roots of unity is the product of theirs. -/
theorem cyclicThreeCocycle_mul : ∀ (M : Type) [CommGroup M] (n : ℕ) [NeZero n] (ζ ξ : M)
    (h : ζ ^ n = 1) (h' : ξ ^ n = 1) (h'' : (ζ * ξ) ^ n = 1),
    cyclicThreeCocycle n (ζ * ξ) h'' = cyclicThreeCocycle n ζ h * cyclicThreeCocycle n ξ h' := by
  intro M _ n _ ζ ξ h h' h''
  ext a b c
  exact mul_pow ζ ξ _

/-- Different roots of unity have 3-cocycles of different cohomology classes: if the two
3-cocycles differ by the coboundary of a function `f`, then the roots of unity are equal. -/
theorem eq_of_cohomologous : ∀ (M : Type) [CommGroup M] (n : ℕ) [NeZero n] (ζ ξ : M)
    (h : ζ ^ n = 1) (h' : ξ ^ n = 1)
    (f : Multiplicative (ZMod n) → Multiplicative (ZMod n) → M),
    (∀ a b c, (cyclicThreeCocycle n ζ h).1 a b c * (f (a * b) c * f a b) =
      (cyclicThreeCocycle n ξ h').1 a b c * (f b c * f a (b * c))) → ζ = ξ := by
  intro M _ n _ ζ ξ h h' f hf
  set g : Multiplicative (ZMod n) := ofAdd (1 : ZMod n) with hg
  have hgn : g ^ n = 1 := by
    rw [hg, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero]
  have e (j : ℕ) : (cyclicThreeCocycle n ζ h).1 g (g ^ j) g *
      (f (g ^ (j + 1)) g * f g (g ^ j)) =
      (cyclicThreeCocycle n ξ h').1 g (g ^ j) g * (f (g ^ j) g * f g (g ^ (j + 1))) := by
    have := hf g (g ^ j) g
    rwa [← pow_succ', ← pow_succ] at this
  have e' := Finset.prod_congr (rfl : Finset.range n = Finset.range n) fun j _ => e j
  have hshift (F : Multiplicative (ZMod n) → M) :
      ∏ j ∈ Finset.range n, F (g ^ (j + 1)) = ∏ j ∈ Finset.range n, F (g ^ j) := by
    have h1 := Finset.prod_range_succ (fun j => F (g ^ j)) n
    have h2 := Finset.prod_range_succ' (fun j => F (g ^ j)) n
    rw [h1, hgn, pow_zero] at h2
    exact (mul_right_cancel h2).symm
  simp only [Finset.prod_mul_distrib] at e'
  rw [hshift fun x => f x g, hshift fun x => f g x] at e'
  have e'' := mul_right_cancel e'
  have hζ := prod_carryCocycle₃_pow h
  have hξ := prod_carryCocycle₃_pow h'
  exact hζ.symm.trans (e''.trans hξ)

/-- For the group with two elements and the root of unity `-1` the value is `-1` at the triple of
the nontrivial element and `1` elsewhere. -/
theorem value_two : ∀ (h : (-1 : ℤˣ) ^ 2 = 1) (a b c : Multiplicative (ZMod 2)),
    (cyclicThreeCocycle 2 (-1 : ℤˣ) h).1 a b c =
      if a = ofAdd 1 ∧ b = ofAdd 1 ∧ c = ofAdd 1 then -1 else 1 := by
  intro h
  simp only [cyclicThreeCocycle, carryCocycle₃]
  decide

/-- For the group with three elements the first entry counts in another way than the last: the
values at `(1, 2, 2)` and at `(2, 2, 1)` are `ζ` and `ζ ^ 2`. -/
theorem value_three : ∀ (M : Type) [CommGroup M] (ζ : M) (h : ζ ^ 3 = 1),
    (cyclicThreeCocycle 3 ζ h).1 (ofAdd 1) (ofAdd 2) (ofAdd 2) = ζ ∧
      (cyclicThreeCocycle 3 ζ h).1 (ofAdd 2) (ofAdd 2) (ofAdd 1) = ζ ^ 2 := by
  intro M _ ζ h
  constructor
  · exact (value_of_le M 3 ζ h 1 2 2 (by omega) (by omega) (by omega) (by omega)).trans (pow_one ζ)
  · exact value_of_le M 3 ζ h 2 2 1 (by omega) (by omega) (by omega) (by omega)

end Published3.CyclicThreeCocycleSanity
