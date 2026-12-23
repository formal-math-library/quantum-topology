import Canon.Published3.JonesFunction.FigureEight
import Canon.ColoredJones.KnotFunction
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.ColoredJones.FigureEightSum
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Tactic.FieldSimp

/-!
# Tests for the cyclotomic factors and the coloured Jones function of the figure-eight knot

* The factor `σ_k`: it is a product, with its first values and a number; it vanishes at the colours
  `1, …, k` and not at the colour `k + 1`; at a colour `n` it is a product of brackets; at `x = 1`
  it is, up to sign, the square of a factorial; it does not change under `x ↦ x⁻¹` and `q ↦ q⁻¹`.
* The function of the figure-eight knot: it is the coloured Jones function of the knot in the
  3-sphere; its values at the colours `0`, `1`, `2` and `3`; it is odd, it does not change under
  `t ↦ t⁻¹`, as the knot is its own mirror image, and at `t = 1` it is the dimension; it is not the
  function of the unknot.
-/

namespace Published3.JonesFunction

open Finset QuantumGroup

open scoped LaurentPolynomial

section Factor

variable {R : Type*} [CommRing R]

/-- The factor is the product of `x + x⁻¹ - q^i - q^{-i}` for `i = 1, …, k`. -/
theorem cyclotomicFactor_eq_prod (q x : Rˣ) (k : ℕ) :
    cyclotomicFactor q x k = ∏ i ∈ range k,
      ((x : R) + ((x⁻¹ : Rˣ) : R) - ((q ^ (i + 1) : Rˣ) : R) - ((q⁻¹ ^ (i + 1) : Rˣ) : R)) := by
  rw [cyclotomicFactor, ColoredJones.sigma, Polynomial.eval_prod]
  refine prod_congr rfl fun i _ => ?_
  simp only [ColoredJones.qSum, Int.natAbs_natCast, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Units.val_pow_eq_pow_val]
  ring

/-- The empty product. -/
theorem cyclotomicFactor_zero (q x : Rˣ) : cyclotomicFactor q x 0 = 1 := by
  simp [cyclotomicFactor_eq_prod]

/-- The first factor is `x + x⁻¹ - q - q⁻¹`. -/
theorem cyclotomicFactor_one (q x : Rˣ) :
    cyclotomicFactor q x 1 = (x : R) + ((x⁻¹ : Rˣ) : R) - (q : R) - ((q⁻¹ : Rˣ) : R) := by
  simp [cyclotomicFactor_eq_prod]

/-- The next factor has one more term, with the exponent `k + 1`. -/
theorem cyclotomicFactor_succ (q x : Rˣ) (k : ℕ) :
    cyclotomicFactor q x (k + 1) = cyclotomicFactor q x k *
      ((x : R) + ((x⁻¹ : Rˣ) : R) - ((q ^ (k + 1) : Rˣ) : R) - ((q⁻¹ ^ (k + 1) : Rˣ) : R)) := by
  rw [cyclotomicFactor_eq_prod, cyclotomicFactor_eq_prod, prod_range_succ]

/-- The factor does not change under `x ↦ x⁻¹` and under `q ↦ q⁻¹`. -/
theorem cyclotomicFactor_inv (q x : Rˣ) (k : ℕ) :
    cyclotomicFactor q x⁻¹ k = cyclotomicFactor q x k ∧
      cyclotomicFactor q⁻¹ x k = cyclotomicFactor q x k := by
  simp only [cyclotomicFactor_eq_prod, inv_inv]
  exact ⟨prod_congr rfl fun i _ => by ring, prod_congr rfl fun i _ => by ring⟩

/-- At the colour `n`, that is at `x = q^n`, the factor is zero from the index `k = |n|` on, so that
the cyclotomic expansion is a finite sum. -/
theorem cyclotomicFactor_zpow_eq_zero (q : Rˣ) {n : ℤ} (hn : n ≠ 0) {k : ℕ} (hk : n.natAbs ≤ k) :
    cyclotomicFactor q (q ^ n) k = 0 := by
  have h0 : 0 < n.natAbs := Int.natAbs_pos.2 hn
  have key : ∀ m : ℕ, 0 < m → m ≤ k → cyclotomicFactor q (q ^ (m : ℤ)) k = 0 := by
    intro m hm hmk
    rw [cyclotomicFactor_eq_prod]
    refine prod_eq_zero (mem_range.2 (show m - 1 < k by omega)) ?_
    rw [show m - 1 + 1 = m by omega, zpow_natCast, inv_pow]
    ring
  rcases Int.natAbs_eq n with h | h
  · rw [h]
    exact key _ h0 hk
  · rw [h, zpow_neg, (cyclotomicFactor_inv _ _ _).1]
    exact key _ h0 hk

/-- With `q = v²` and `{m} = v^m - v^{-m}` the `i`-th term at the colour `n` is `{n + i} {n - i}`,
so that `{n}` times the factor is `{n - k} ⋯ {n} ⋯ {n + k}`. -/
theorem cyclotomicFactor_eq_prod_brackets (v : Rˣ) (n : ℤ) (k : ℕ) :
    cyclotomicFactor (v ^ 2) (v ^ (2 * n)) k = ∏ i ∈ range k,
      ((((v ^ (n + ((i : ℤ) + 1)) : Rˣ) : R) - ((v ^ (-(n + ((i : ℤ) + 1))) : Rˣ) : R)) *
        (((v ^ (n - ((i : ℤ) + 1)) : Rˣ) : R) - ((v ^ (-(n - ((i : ℤ) + 1))) : Rˣ) : R))) := by
  rw [cyclotomicFactor_eq_prod]
  refine prod_congr rfl fun i _ => ?_
  have e1 : ((v ^ 2) ^ (i + 1) : Rˣ) = v ^ (2 * ((i : ℤ) + 1)) := by
    rw [← pow_mul, ← zpow_natCast]
    norm_cast
  have e2 : ((v ^ 2)⁻¹ ^ (i + 1) : Rˣ) = v ^ (-(2 * ((i : ℤ) + 1))) := by
    rw [inv_pow, e1, zpow_neg]
  have h (a b c : ℤ) (hc : a + b = c) :
      ((v ^ a : Rˣ) : R) * ((v ^ b : Rˣ) : R) = ((v ^ c : Rˣ) : R) := by
    rw [← hc, zpow_add, Units.val_mul]
  rw [e1, e2, ← zpow_neg, mul_sub, sub_mul, sub_mul, h _ _ (2 * n) (by ring),
    h _ _ (-(2 * ((i : ℤ) + 1))) (by ring), h _ _ (2 * ((i : ℤ) + 1)) (by ring),
    h _ _ (-(2 * n)) (by ring)]
  ring

/-- At `x = 1` and `q = v²` the factor is `(-1)^k ({1} {2} ⋯ {k})²` with `{m} = v^m - v^{-m}`. -/
theorem cyclotomicFactor_at_one (v : Rˣ) (k : ℕ) :
    cyclotomicFactor (v ^ 2) 1 k = (-1) ^ k *
      (∏ i ∈ range k, (((v ^ (i + 1) : Rˣ) : R) - ((v⁻¹ ^ (i + 1) : Rˣ) : R))) ^ 2 := by
  induction k with
  | zero => simp [cyclotomicFactor_zero]
  | succ k ih =>
    have h1 : (v : R) ^ (k + 1) * ((v⁻¹ : Rˣ) : R) ^ (k + 1) = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    rw [cyclotomicFactor_succ, ih, prod_range_succ]
    push_cast [inv_one, ← inv_pow]
    linear_combination (-(2 * (-1) ^ k * (∏ i ∈ range k, ((v : R) ^ (i + 1) -
      ((v⁻¹ : Rˣ) : R) ^ (i + 1))) ^ 2)) * h1

/-- A number: over `ℚ`, for `q = 2`, `x = 3` and `k = 2` the factor is `(5/6) (-11/12) = -55/72`. -/
theorem cyclotomicFactor_two_three :
    cyclotomicFactor (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 3 three_ne_zero) 2 = -55 / 72 := by
  rw [cyclotomicFactor_succ, cyclotomicFactor_one]
  simp
  norm_num

end Factor

section FigureEight

variable {R : Type*} [CommRing R]

/-- The factors in the value of the colour `n` are those of the colour `|n|`. -/
theorem cyclotomicFactor_natAbs (t : Rˣ) (n : ℤ) (k : ℕ) :
    cyclotomicFactor (t ^ 4) (t ^ (4 * n)) k =
      cyclotomicFactor (t ^ 4) (t ^ (4 * (n.natAbs : ℤ))) k := by
  rcases Int.natAbs_eq n with h | h
  · rw [← h]
  · rw [← (cyclotomicFactor_inv (t ^ 4) (t ^ (4 * (n.natAbs : ℤ))) k).1, ← zpow_neg, ← mul_neg, ← h]

open LaurentPolynomial in
/-- Example. With the variable `t` of the ring of Laurent polynomials the function is the coloured
Jones function of the figure-eight knot in the 3-sphere: the function that a braid word with this
closure has. -/
theorem isJonesFunction_figureEight (t : R[T;T⁻¹]ˣ) (ht : (t : R[T;T⁻¹]) = T 1) :
    ColoredJones.IsJonesFunction Knot.figureEight.toSphere (figureEight t) := by
  have h1 : ColoredJones.wordFunction R 3 [(0, true), (1, false), (0, true), (1, false)] =
      figureEight t := by
    rw [ColoredJones.wordFunction_figureEight t ht]
    funext n
    rw [QHolonomic.figureEightSeq, figureEight, QuantumGroup.qInt, mul_assoc]
    congr 2
    · refine sum_congr rfl fun j _ => ?_
      rw [← zpow_natCast, ← zpow_mul]
      norm_cast
    · refine sum_congr rfl fun k _ => ?_
      rw [cyclotomicFactor_natAbs, cyclotomicFactor_eq_prod]
      refine prod_congr rfl fun i _ => ?_
      have e1 : ((t ^ 4) ^ (i + 1) : R[T;T⁻¹]ˣ) = t ^ (4 * ((i : ℤ) + 1)) := by
        rw [← pow_mul, ← zpow_natCast]
        norm_cast
      rw [inv_pow, e1, ← zpow_neg, ← zpow_neg]
  obtain ⟨w, L, hw, hL, hiso⟩ := Braid.ClosedBraid.isClosure_figureEight
  refine ⟨L, 3, w, hiso.symm.toSphere, hL, ?_⟩
  rw [← h1]
  funext n
  rw [ColoredJones.wordFunction, ColoredJones.wordFunction,
    ColoredJones.unnormalized_congr n.natAbs 3 (Braid.ClosedBraid.mk_figureEightWord.trans hw.symm)]

/-- The function is odd and vanishes at the colour `0`. -/
theorem figureEight_neg (t : Rˣ) (n : ℤ) :
    figureEight t (-n) = -figureEight t n ∧ figureEight t 0 = 0 := by
  refine ⟨?_, by simp [figureEight]⟩
  rw [figureEight, figureEight, qInt_neg, neg_mul, Int.natAbs_neg]
  congr 2
  refine sum_congr rfl fun k _ => ?_
  rw [mul_neg, zpow_neg, (cyclotomicFactor_inv _ _ _).1]

/-- The colour `1`, the trivial representation, has the value `1`. -/
theorem figureEight_one (t : Rˣ) : figureEight t 1 = 1 := by
  simp [figureEight, cyclotomicFactor_zero, qInt_one]

/-- The colour `2` has the value `[2] (t⁸ - t⁴ + 1 - t⁻⁴ + t⁻⁸)`: the Jones polynomial of the
figure-eight knot times the value `[2] = t² + t⁻²` of the unknot. -/
theorem figureEight_two (t : Rˣ) :
    figureEight t 2 = ((t : R) ^ 2 + ((t⁻¹ : Rˣ) : R) ^ 2) *
      ((t : R) ^ 8 - (t : R) ^ 4 + 1 - ((t⁻¹ : Rˣ) : R) ^ 4 + ((t⁻¹ : Rˣ) : R) ^ 8) := by
  have h8 : (t ^ (4 * 2 : ℤ) : Rˣ) = t ^ 8 := by norm_cast
  rw [figureEight, qInt_two, show (2 : ℤ).natAbs = 2 from rfl, sum_range_succ, sum_range_one,
    cyclotomicFactor_zero, cyclotomicFactor_one, h8, ← inv_pow, ← inv_pow, ← inv_pow]
  push_cast
  ring

/-- The figure-eight knot is its own mirror image: the function does not change under
`t ↦ t⁻¹`. -/
theorem figureEight_inv (t : Rˣ) (n : ℤ) : figureEight t⁻¹ n = figureEight t n := by
  rw [figureEight, figureEight, inv_pow, qInt_inv]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [inv_pow, inv_zpow, (cyclotomicFactor_inv _ _ _).1, (cyclotomicFactor_inv _ _ _).2]

/-- At `t = 1` the value of the colour `n` is the dimension `n`. -/
theorem figureEight_at_one (n : ℤ) : figureEight (1 : Rˣ) n = n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [figureEight]
  have h (k : ℕ) : cyclotomicFactor (1 : Rˣ) 1 k = if k = 0 then 1 else 0 := by
    rcases k with - | k
    · simp [cyclotomicFactor_zero]
    · simpa using cyclotomicFactor_zpow_eq_zero (1 : Rˣ) one_ne_zero (k := k + 1) (by simp)
  simp [figureEight, h, qInt_one_unit, hn]

/-- A number: at `t = 2` the colour `2` has the value `t¹⁰ + t⁻¹⁰ = 1048577/1024`. -/
theorem figureEight_two_at_two :
    figureEight (Units.mk0 (2 : ℚ) two_ne_zero) 2 = 1048577 / 1024 := by
  rw [figureEight_two]
  simp
  norm_num

/-- Non-example. At `t = 2` the function differs from that of the unknot: at the colour `2` its
value is not `[2]`. -/
theorem figureEight_two_ne_unknot :
    figureEight (Units.mk0 (2 : ℚ) two_ne_zero) 2 ≠
      QuantumGroup.qInt (Units.mk0 (2 : ℚ) two_ne_zero ^ 2) 2 := by
  rw [figureEight_two, qInt_two]
  simp
  norm_num

end FigureEight

end Published3.JonesFunction
