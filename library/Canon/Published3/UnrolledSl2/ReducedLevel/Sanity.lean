/-
Tests for the integer `r'` of the unrolled quantum group of `sl(2)`.
-/
import Canon.Published3.UnrolledSl2.ReducedLevel
import Canon.CGP.KirbyColor
import Canon.QuantumGroup.UnrolledSimple
import Canon.Lemmas.QuantumGroup.UnrolledSimplicity
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for `Published3.UnrolledSl2.reducedLevel`

* The values at small levels; in the range of the source `r'` is odd.
* `r'` is the order of `q ^ 4` for `q = exp (π i / r)`.
* The element `H` acts on the module `σ ^ k` by `2 k r'`, and the square root of `r'` stands in the
  constants `Δ₊` and `Δ₋`.
-/

namespace Published3.UnrolledSl2.ReducedLevelSanity

open QuantumGroup QuantumGroup.UnrolledSl2

/-- Values. -/
theorem reducedLevel_values :
    reducedLevel 2 = 1 ∧ reducedLevel 3 = 3 ∧ reducedLevel 5 = 5 ∧ reducedLevel 6 = 3 ∧
      reducedLevel 10 = 5 := by
  decide

/-- Property. If `r` is odd or twice an odd number, then `r'` is odd. -/
theorem odd_reducedLevel (r : ℕ) (hr : ¬ 4 ∣ r) : Odd (reducedLevel r) := by
  unfold reducedLevel
  split_ifs with h
  · rw [Nat.odd_iff]
    obtain ⟨k, rfl⟩ := h
    omega
  · exact Nat.not_even_iff_odd.1 h

/-- Property. For `r ≥ 1` the power `q ^ 4` of `q = exp (π i / r)` has the order `r'`. -/
theorem orderOf_rootQ_pow_four (r : ℕ) (hr : r ≠ 0) : orderOf (rootQ r ^ 4) = reducedLevel r := by
  have h : IsPrimitiveRoot (rootQ r) (2 * r) := by
    rw [← IsPrimitiveRoot.coe_units_iff, val_rootQ_eq_exp]
    have h := Complex.isPrimitiveRoot_exp (2 * r) (by omega)
    rwa [show 2 * Real.pi * Complex.I / ((2 * r : ℕ) : ℂ) = Real.pi * Complex.I / r by
      push_cast; rw [mul_assoc, mul_div_mul_left _ _ two_ne_zero]] at h
  rw [orderOf_pow' _ four_ne_zero, ← h.eq_orderOf, reducedLevel]
  split_ifs with hr2
  · obtain ⟨k, rfl⟩ := hr2
    rw [show 2 * (k + k) = k * 4 by ring, Nat.gcd_mul_left_left]
    omega
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.1 hr2
    rw [show 2 * (2 * k + 1) = 2 * (2 * k + 1) from rfl, show 4 = 2 * 2 from rfl,
      Nat.gcd_mul_left, show Nat.gcd (2 * k + 1) 2 = 1 by simp]
    omega

/-- Property. On the module `σ ^ k` the generator `H` acts by the scalar `2 k r'`. -/
theorem sigmaModule_H (r : ℕ) [NeZero r] (k : ℤ) (v : (sigmaModule r k).obj.V) :
    (sigmaModule r k).obj.ρ H v = (2 * k * reducedLevel r : ℂ) • v := by
  funext j
  refine (highestWeightRep_H_apply _ v j).trans ?_
  have hj : (j : ℕ) = 0 := by omega
  show _ = (2 * k * reducedLevel r : ℂ) * v j
  rw [hj, reducedLevel]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [show (m + m) / 2 = m by omega]
    push_cast
    ring
  · push_cast
    ring

/-- Property. The constant `Δ₋` is `r ^ 2 / √r'` times a number of modulus one. -/
theorem norm_deltaMinus (r : ℕ) (hr : ¬ 4 ∣ r) :
    ‖CGP.deltaMinus r‖ = (r : ℝ) ^ 2 / Real.sqrt (reducedLevel r) := by
  have h1 : ∀ x : ℝ, ‖Complex.exp (x * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have h2 : (if Even r then (r : ℝ) / 2 else r) = reducedLevel r := by
    unfold reducedLevel
    split_ifs with h
    · obtain ⟨k, rfl⟩ := h
      rw [show (k + k) / 2 = k by omega]
      push_cast
      ring
    · rfl
  have h3 : ‖CGP.qPow r (3 / 2)‖ = 1 := by
    rw [CGP.qPow, show (Real.pi * Complex.I * (3 / 2) / r : ℂ) =
      ((Real.pi * (3 / 2) / r : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact h1 _
  have h4 : ‖Complex.exp (Complex.I * (((r % 4 : ℕ) : ℂ) + 1) * Real.pi / 4)‖ = 1 := by
    rw [show (Complex.I * (((r % 4 : ℕ) : ℂ) + 1) * Real.pi / 4 : ℂ) =
      (((((r % 4 : ℕ) : ℝ) + 1) * Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact h1 _
  rw [CGP.deltaMinus, if_neg hr, h2, norm_mul, norm_mul, h3, h4, norm_div, norm_pow,
    Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  ring

end Published3.UnrolledSl2.ReducedLevelSanity
