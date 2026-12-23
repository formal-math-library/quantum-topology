import Canon.Published3.JonesFunction.Trefoil
import Canon.ColoredJones.KnotFunction
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.ColoredJones.TrefoilSum
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.QHolonomic.RecurrenceCriteria
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the coloured Jones function of the trefoil and its recurrence polynomial

* The function: it is the coloured Jones function of the right-handed trefoil in the 3-sphere; for
  every colour `n ≥ 0` it has the formula of the source; its values at the colours `0`, `1`, `2` and
  `3`; it is odd, and at `t = 1` it is the dimension; it is not the function of the left-handed
  trefoil.
* The polynomial: the recurrence that it encodes holds at every colour, it is a recurrence
  polynomial of the function in the sense of `QHolonomic.IsRecurrencePolynomial`, and at `t = -1` it
  is `(M⁴ - 1) (L - 1) (L M⁶ + 1)`.
-/

namespace Published3.JonesFunction

open Finset Polynomial QHolonomic

open scoped LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- The value of the colour `n` in the form of the source, cleared of its denominator: `(1 - t⁻⁴)
J(n) = t^{2 - 2n} ∑_{k < n} t^{-4kn} (1 - t^{-4n}) (1 - t^{4 - 4n}) ⋯ (1 - t^{4k - 4n})`. -/
theorem one_sub_mul_trefoil (t : Rˣ) (n : ℕ) :
    (1 - ((t⁻¹ : Rˣ) : R) ^ 4) * trefoil t n = ((t ^ (2 - 2 * (n : ℤ)) : Rˣ) : R) *
      ∑ k ∈ range n, ((t ^ (-(4 * (k : ℤ) * n)) : Rˣ) : R) *
        ∏ i ∈ range (k + 1), (1 - ((t ^ (4 * (i : ℤ) - 4 * n) : Rˣ) : R)) := by
  have h := QuantumGroup.sub_inv_mul_qInt (t ^ 2) (n : ℤ)
  have e2 (m : ℤ) : (((t ^ 2) ^ m : Rˣ) : R) = ((t ^ (2 * m) : Rˣ) : R) := by
    rw [← zpow_natCast, ← zpow_mul]
    norm_cast
  have e (a b c : ℤ) (hc : a + b = c) :
      ((t ^ a : Rˣ) : R) * ((t ^ b : Rˣ) : R) = ((t ^ c : Rˣ) : R) := by
    rw [← hc, zpow_add, Units.val_mul]
  rw [e2, e2] at h
  have h1 : (1 - ((t⁻¹ : Rˣ) : R) ^ 4) * (((t ^ (4 - 4 * |(n : ℤ)|) : Rˣ) : R) *
      QuantumGroup.qInt (t ^ 2) n) =
      ((t ^ (2 - 2 * (n : ℤ)) : Rˣ) : R) * (1 - ((t ^ (-(4 * (n : ℤ))) : Rˣ) : R)) := by
    have e3 : (1 - ((t⁻¹ : Rˣ) : R) ^ 4) =
        ((t ^ (-2 : ℤ) : Rˣ) : R) * (((t ^ 2 : Rˣ) : R) - (((t ^ 2)⁻¹ : Rˣ) : R)) := by
      have h2 : ((t ^ 2 : Rˣ) : R) = ((t ^ (2 : ℤ) : Rˣ) : R) := by norm_cast
      have h3 : (((t ^ 2)⁻¹ : Rˣ) : R) = ((t ^ (-2 : ℤ) : Rˣ) : R) := by
        rw [zpow_neg]
        norm_cast
      have h4 : ((t⁻¹ : Rˣ) : R) ^ 4 = ((t ^ (-4 : ℤ) : Rˣ) : R) := by
        rw [zpow_neg, ← Units.val_pow_eq_pow_val, inv_pow]
        norm_cast
      rw [h2, h3, h4, mul_sub, e _ _ 0 (by norm_num), e _ _ (-4) (by norm_num), zpow_zero,
        Units.val_one]
    rw [Nat.abs_cast, e3]
    calc _ = ((t ^ (-2 : ℤ) : Rˣ) : R) * ((t ^ (4 - 4 * (n : ℤ)) : Rˣ) : R) *
          ((((t ^ 2 : Rˣ) : R) - (((t ^ 2)⁻¹ : Rˣ) : R)) * QuantumGroup.qInt (t ^ 2) n) := by ring
      _ = _ := by
        rw [h, e _ _ (2 - 4 * (n : ℤ)) (by ring), mul_sub, mul_sub,
          e _ _ (2 - 2 * (n : ℤ)) (by ring), mul_one,
          e _ _ (2 - 6 * (n : ℤ)) (by ring), e _ _ (2 - 6 * (n : ℤ)) (by ring)]
  rw [trefoil, ← mul_assoc, h1, mul_assoc, Int.natAbs_natCast, mul_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [prod_range_succ', Nat.abs_cast]
  push_cast
  simp only [zero_sub]
  ring

/-- The function is odd and vanishes at the colour `0`. -/
theorem trefoil_neg (t : Rˣ) (n : ℤ) : trefoil t (-n) = -trefoil t n ∧ trefoil t 0 = 0 := by
  refine ⟨?_, by simp [trefoil]⟩
  rw [trefoil, trefoil, QuantumGroup.qInt_neg, abs_neg, Int.natAbs_neg]
  ring

/-- The colour `1`, the trivial representation, has the value `1`. -/
theorem trefoil_one (t : Rˣ) : trefoil t 1 = 1 := by
  simp [trefoil, QuantumGroup.qInt_one]

/-- The colour `2` has the value `[2] (t⁻⁴ + t⁻¹² - t⁻¹⁶)`: the Jones polynomial of the right-handed
trefoil times the value `[2] = t² + t⁻²` of the unknot. -/
theorem trefoil_two (t : Rˣ) :
    trefoil t 2 = ((t : R) ^ 2 + ((t⁻¹ : Rˣ) : R) ^ 2) *
      (((t⁻¹ : Rˣ) : R) ^ 4 + ((t⁻¹ : Rˣ) : R) ^ 12 - ((t⁻¹ : Rˣ) : R) ^ 16) := by
  have e (m : ℕ) : ((t ^ (-(m : ℤ)) : Rˣ) : R) = ((t⁻¹ : Rˣ) : R) ^ m := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
  have h4 := e 4
  have h8 := e 8
  push_cast at h4 h8
  rw [trefoil, QuantumGroup.qInt_two, show (2 : ℤ).natAbs = 2 from rfl, sum_range_succ,
    sum_range_one, prod_range_one, prod_range_zero, abs_two]
  norm_num
  ring

/-- The values are those of the sequence `QHolonomic.trefoilSeq` that the library's proofs on the AJ
conjecture use. -/
theorem trefoil_eq_trefoilSeq (t : Rˣ) : trefoil t = trefoilSeq t := by
  funext n
  have e (a b c : ℤ) (hc : a + b = c) :
      ((t ^ a : Rˣ) : R) * ((t ^ b : Rˣ) : R) = ((t ^ c : Rˣ) : R) := by
    rw [← hc, zpow_add, Units.val_mul]
  have e4 (m : ℕ) : ((t⁻¹ : Rˣ) : R) ^ m = ((t ^ (-(m : ℤ)) : Rˣ) : R) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
  have e2 : ((t ^ 2 : Rˣ) : R) = ((t ^ (2 : ℤ) : Rˣ) : R) := by norm_cast
  have hq : ((t ^ (4 - 4 * (n.natAbs : ℤ)) : Rˣ) : R) * ∑ j ∈ range n.natAbs,
      (((t ^ 2) ^ ((n.natAbs : ℤ) - 1 - 2 * (j : ℤ)) : Rˣ) : R) =
      ((t ^ 2 : Rˣ) : R) * ((t⁻¹ : Rˣ) : R) ^ (2 * n.natAbs) *
        ∑ j ∈ range n.natAbs, (((t⁻¹ : Rˣ) : R) ^ 4) ^ j := by
    rw [e2, e4, e _ _ (2 - 2 * (n.natAbs : ℤ)) (by push_cast; ring), mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← pow_mul, e4, e _ _ (2 - 2 * (n.natAbs : ℤ) - 4 * j) (by push_cast; ring), ← zpow_natCast,
      ← zpow_mul, e _ _ (2 - 2 * (n.natAbs : ℤ) - 4 * j) (by push_cast; ring)]
  have hs : trefoilSum (((t⁻¹ : Rˣ) : R) ^ 4) n.natAbs = ∑ k ∈ range n.natAbs,
      ((t ^ (-(4 * (k : ℤ) * (n.natAbs : ℤ))) : Rˣ) : R) * ∏ i ∈ range k,
        (1 - ((t ^ (4 * ((i : ℤ) + 1) - 4 * (n.natAbs : ℤ)) : Rˣ) : R)) := by
    refine sum_congr rfl fun k hk => ?_
    rw [trefoilTerm, ← pow_mul, e4]
    congr 1
    · congr 2
      push_cast
      ring
    · refine prod_congr rfl fun i hi => ?_
      rw [← pow_mul, e4]
      congr 3
      rw [mem_range] at hk hi
      omega
  rw [trefoilSeq, trefoil, trefoilCore, hs, QuantumGroup.qInt, ← Int.natCast_natAbs,
    mul_left_comm ((t ^ (4 - 4 * (n.natAbs : ℤ)) : Rˣ) : R), hq]
  ring

open LaurentPolynomial in
/-- Example. With the variable `t` of the ring of Laurent polynomials the function is the coloured
Jones function of the right-handed trefoil in the 3-sphere: the function that a braid word with this
closure has. -/
theorem isJonesFunction_trefoil (t : R[T;T⁻¹]ˣ) (ht : (t : R[T;T⁻¹]) = T 1) :
    ColoredJones.IsJonesFunction Knot.rightTrefoil.toSphere (trefoil t) := by
  obtain ⟨w, L, hw, hL, hiso⟩ := Braid.ClosedBraid.isClosure_rightTrefoil
  refine ⟨L, 2, w, hiso.symm.toSphere, hL, ?_⟩
  rw [trefoil_eq_trefoilSeq, ← ColoredJones.wordFunction_rightTrefoil t ht]
  funext n
  have h2 : Braid.BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)]) =
      Braid.BraidGroup.σ 0 ^ 3 := by
    have h3 : (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)] :
      FreeGroup (Fin (2 - 1))) = FreeGroup.of 0 ^ 3 := rfl
    rw [h3, map_pow, Braid.BraidGroup.mk_of]
  rw [ColoredJones.wordFunction, ColoredJones.wordFunction,
    ColoredJones.unnormalized_congr n.natAbs 2 (h2.trans hw.symm)]

/-- At `t = 1` the value of the colour `n` is the dimension `n`. -/
theorem trefoil_at_one (n : ℤ) : trefoil (1 : Rˣ) n = n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [trefoil]
  rw [trefoil, one_pow, QuantumGroup.qInt_one_unit, sum_eq_single_of_mem 0
    (mem_range.2 (Int.natAbs_pos.2 hn)) fun k _ hk => by
      rw [prod_eq_zero (mem_range.2 (Nat.pos_of_ne_zero hk)) (by simp), mul_zero]]
  simp

/-- The value of the colour `3`, a multiple of `[3] = t⁴ + 1 + t⁻⁴`. -/
theorem trefoil_three (t : Rˣ) :
    trefoil t 3 = ((t : R) ^ 4 + 1 + ((t⁻¹ : Rˣ) : R) ^ 4) *
      (((t⁻¹ : Rˣ) : R) ^ 8 + ((t⁻¹ : Rˣ) : R) ^ 20 - ((t⁻¹ : Rˣ) : R) ^ 28 +
        ((t⁻¹ : Rˣ) : R) ^ 32 - ((t⁻¹ : Rˣ) : R) ^ 36 - ((t⁻¹ : Rˣ) : R) ^ 40 +
        ((t⁻¹ : Rˣ) : R) ^ 44) := by
  have e (m : ℕ) : ((t ^ (-(m : ℤ)) : Rˣ) : R) = ((t⁻¹ : Rˣ) : R) ^ m := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
  have h4 := e 4
  push_cast at h4
  have h3 : QuantumGroup.qInt (t ^ 2) 3 = (t : R) ^ 4 + 1 + ((t⁻¹ : Rˣ) : R) ^ 4 := by
    have h := QuantumGroup.qInt_natCast (t ^ 2) 3
    have e0 : (((t ^ 2) ^ (3 - 1 - 2 * 2 : ℤ) : Rˣ) : R) = ((t⁻¹ : Rˣ) : R) ^ 4 := by
      rw [← h4, ← zpow_natCast, ← zpow_mul]
      norm_num
    have e1 : (((t ^ 2) ^ (3 - 1 - 2 * 0 : ℤ) : Rˣ) : R) = (t : R) ^ 4 := by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ← zpow_natCast]
      norm_num
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_ofNat, Nat.cast_zero,
      Nat.cast_one, mul_one, e0, e1] at h
    norm_num at h
    exact h
  rw [trefoil, h3, show (3 : ℤ).natAbs = 3 from rfl]
  simp [sum_range_succ, prod_range_succ]
  ring

/-- Numbers: in `ℤ/11`, at `t = 2`, the colours `2` and `3` have the values `5` and `6`. -/
theorem trefoil_zmod_eleven :
    trefoil (Units.mk (2 : ZMod 11) 6 (by decide) (by decide)) 2 = 5 ∧
      trefoil (Units.mk (2 : ZMod 11) 6 (by decide) (by decide)) 3 = 6 := by
  decide

/-- Non-example. It is not the function of the left-handed trefoil, which has `t⁻¹` in the place of
`t`. -/
theorem trefoil_inv_ne :
    trefoil (Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ ≠ trefoil (Units.mk0 (2 : ℚ) two_ne_zero) := by
  intro h
  have h2 := congrFun h 2
  rw [trefoil_two, trefoil_two, inv_inv] at h2
  simp at h2
  norm_num at h2

/-- The polynomial is the one that the library's proofs on the AJ conjecture use, so that it is a
recurrence polynomial of the coloured Jones function of the right-handed trefoil: it generates the
extension of the recurrence ideal, its coefficients have no common factor, and its degree in `L` is
the least possible. -/
theorem isRecurrencePolynomial_trefoilRecurrence {K : Type*} [CommRing K] [IsDomain K]
    (t : K[T;T⁻¹]ˣ) (ht : (t : K[T;T⁻¹]) = LaurentPolynomial.T 1) :
    IsRecurrencePolynomial t (trefoil t) (trefoilRecurrence t) := by
  rw [trefoil_eq_trefoilSeq]
  exact isRecurrencePolynomial_trefoilSeq t ht

/-- The recurrence that the polynomial encodes, at every colour and for every unit `t`: the
coefficients of `L²`, `L` and `1` at `M = t^{2n}` stand at `J(n + 2)`, `J(n + 1)` and `J(n)`. -/
theorem trefoilRecurrence_trefoil (t : Rˣ) (n : ℤ) :
    ((t : R) ^ 4 * ((t ^ (2 * n) : Rˣ) : R) ^ 10 - ((t ^ (2 * n) : Rˣ) : R) ^ 6) *
        trefoil t (n + 2) -
      ((t : R) ^ 2 * ((t ^ (2 * n) : Rˣ) : R) ^ 10 + ((t⁻¹ : Rˣ) : R) ^ 18 -
        ((t⁻¹ : Rˣ) : R) ^ 10 * ((t ^ (2 * n) : Rˣ) : R) ^ 6 -
        ((t⁻¹ : Rˣ) : R) ^ 14 * ((t ^ (2 * n) : Rˣ) : R) ^ 4) * trefoil t (n + 1) +
      (((t⁻¹ : Rˣ) : R) ^ 16 - ((t⁻¹ : Rˣ) : R) ^ 4 * ((t ^ (2 * n) : Rˣ) : R) ^ 4) *
        trefoil t n = 0 := by
  have e (m : ℕ) : ((t⁻¹ : Rˣ) : R) ^ m = ((t ^ (-(m : ℤ)) : Rˣ) : R) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
  have h := trefoilSeq_recurrence t n
  rw [trefoil_eq_trefoilSeq, e, e, e, e, e]
  exact_mod_cast h

/-- Value. At `t = -1` the polynomial is `(M⁴ - 1) (L - 1) (L M⁶ + 1)`: up to the factor in `M`, the
`A`-polynomial of the knot times the factor `L - 1` of the abelian representations. -/
theorem trefoilRecurrence_neg_one :
    trefoilRecurrence (-1 : ℤˣ) = C (X ^ 4 - 1) * (X - 1) * (C (X ^ 6) * X + 1) := by
  simp only [trefoilRecurrence, map_sub, map_mul, map_pow, map_add]
  norm_num
  ring

end Published3.JonesFunction
