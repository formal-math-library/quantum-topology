/-
Turaev–Viro invariants at odd levels compared by their SO(3) state sums.
-/
import Canon.Bridge.Proofs.TuraevViro.InvariantOddStateSum

/-!
# Comparing Turaev–Viro invariants by the SO(3) state sums

At an odd level the invariant of a triangulated manifold is a power of two times the SO(3) state
sum at a square root of `exp (2πi/r)`, for either of the two roots.  If these sums are non-negative
reals for two manifolds, the first at most the second, and the exponents of two are in the same
order, then the invariants are non-negative reals in this order as well.

## Main results

* `TuraevViro.GluedTetrahedra.invariantSO3_eq_of_sq_eq`: the two roots give one state sum.
* `TuraevViro.GluedTetrahedra.norm_le_of_invariantSO3_eq`: the comparison.
-/

noncomputable section

open Real (pi)
open QuantumGroup

namespace TuraevViro.GluedTetrahedra

variable {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']

/-- The SO(3) state sum at an odd level is the same for all square roots of `exp (2πi/r)`. -/
theorem invariantSO3_eq_of_sq_eq (T : GluedTetrahedra M) {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r)
    {A B : ℂˣ} (hA : A ^ 2 = turaevViroRoot r) (hB : B ^ 2 = turaevViroRoot r) :
    T.invariantSO3 r A = T.invariantSO3 r B := by
  have h := T.invariantOdd_eq_two_zpow_mul hr h3 hA
  rw [T.invariantOdd_eq_two_zpow_mul hr h3 hB] at h
  exact (mul_left_cancel₀ (zpow_ne_zero _ two_ne_zero) h).symm

/-- Complex numbers that are reals `0 ≤ x ≤ x'`. -/
private theorem norm_le_of_eq_ofReal {z z' : ℂ} {x x' : ℝ} (hz : z = x) (hz' : z' = x')
    (h0 : 0 ≤ x) (h : x ≤ x') :
    (z.im = 0 ∧ 0 ≤ z.re) ∧ (z'.im = 0 ∧ 0 ≤ z'.re) ∧ ‖z‖ ≤ ‖z'‖ := by
  subst hz hz'
  simpa [h0, h0.trans h] using abs_le_abs_of_nonneg h0 h

/-- **Comparison of invariants.**  Let the SO(3) state sums of two manifolds at `exp (πi/r)` be
reals `0 ≤ x ≤ x'`, and let the second exponent of two be at least the first.  Then the state sums at
both square roots of `exp (2πi/r)` and the invariants are non-negative reals in this order. -/
theorem norm_le_of_invariantSO3_eq (T : GluedTetrahedra M) (T' : GluedTetrahedra M') {r : ℕ}
    (hr : Odd r) (h3 : 3 ≤ r) {x x' : ℝ}
    (hx : T.invariantSO3 r (Units.mk0 (Complex.exp (pi * Complex.I / r)) (Complex.exp_ne_zero _)) = x)
    (hx' : T'.invariantSO3 r (Units.mk0 (Complex.exp (pi * Complex.I / r))
      (Complex.exp_ne_zero _)) = x') (h0 : 0 ≤ x) (h : x ≤ x')
    (hb : (Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)) :
          ℤ) - T.numClosedComponents ≤
      (Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M')) :
          ℤ) - T'.numClosedComponents) :
    (∀ A : ℂˣ, (A : ℂ) ^ 2 = Complex.exp (2 * pi * Complex.I / r) →
      ((T.invariantSO3 r A).im = 0 ∧ 0 ≤ (T.invariantSO3 r A).re) ∧
        ((T'.invariantSO3 r A).im = 0 ∧ 0 ≤ (T'.invariantSO3 r A).re) ∧
          ‖T.invariantSO3 r A‖ ≤ ‖T'.invariantSO3 r A‖) ∧
    ((T.invariantOdd r).im = 0 ∧ 0 ≤ (T.invariantOdd r).re) ∧
      ((T'.invariantOdd r).im = 0 ∧ 0 ≤ (T'.invariantOdd r).re) ∧
        ‖T.invariantOdd r‖ ≤ ‖T'.invariantOdd r‖ := by
  have sq_eq (A : ℂˣ) (hA : (A : ℂ) ^ 2 = Complex.exp (2 * pi * Complex.I / r)) :
      A ^ 2 = turaevViroRoot r := Units.ext (by rw [Units.val_pow_eq_pow_val, hA]; rfl)
  have h₀ := sq_eq (Units.mk0 (Complex.exp (pi * Complex.I / r)) (Complex.exp_ne_zero _)) (by
    rw [Units.val_mk0, ← Complex.exp_nat_mul]
    exact congrArg _ (by push_cast; ring))
  refine ⟨fun A hA => norm_le_of_eq_ofReal ((T.invariantSO3_eq_of_sq_eq hr h3 (sq_eq A hA) h₀).trans
    hx) ((T'.invariantSO3_eq_of_sq_eq hr h3 (sq_eq A hA) h₀).trans hx') h0 h,
    norm_le_of_eq_ofReal ((T.invariantOdd_eq_two_zpow_mul hr h3 h₀).trans ?_)
      ((T'.invariantOdd_eq_two_zpow_mul hr h3 h₀).trans ?_) (mul_nonneg (by positivity) h0)
      (mul_le_mul (zpow_le_zpow_right₀ one_le_two hb) h h0 (by positivity))⟩
  · rw [hx]
    push_cast
    rfl
  · rw [hx']
    push_cast
    rfl

end TuraevViro.GluedTetrahedra

end
