/-
Tests of the sum over the states with one circle.
-/
import Canon.Diagram.TuraevGenus.Bracket
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.ResolveStateSum
import Canon.Lemmas.Homfly.Examples
import Canon.Published3.LinkPoly.OneCircleSum

/-!
# Tests of the sum over the states with one circle

* The sum is the value of the Kauffman bracket where the factor of a disjoint circle vanishes.
* The rule at a crossing, and the value `0` for a diagram with a disjoint circle.
* The norm is the square of the determinant for the unknot, the Hopf link, the trefoils, the
  figure-eight knot and an unlink.
-/

namespace Published3.OneCircleSumSanity

open Diagram LaurentPolynomial LinkPoly LinkPoly.HomflyExample

/-- For a unit `A` of the complex numbers with `A ^ (-2) = i` the Kauffman bracket with value `1` on
a circle is `A ^ n` times the sum over the states with one circle. -/
theorem eval_unitCircleBracket (D : PD) (h : 0 < D.numCrossings ∨ 0 < D.loops) (A : ℂˣ)
    (hA : ((A⁻¹ ^ 2 : ℂˣ) : ℂ) = Complex.I) :
    eval₂ (Int.castRingHom ℂ) A (unitCircleBracket D) =
      (A : ℂ) ^ D.numCrossings * GaussianInt.toComplex (oneCircleSum D) := by
  have hI : GaussianInt.toComplex ⟨0, 1⟩ = Complex.I := by
    simp [GaussianInt.toComplex_def₂, Complex.ext_iff]
  have hA' : ((A ^ 2 : ℂˣ) : ℂ) = -Complex.I := by
    have : (A ^ 2 : ℂˣ) = (A⁻¹ ^ 2 : ℂˣ)⁻¹ := by rw [inv_pow, inv_inv]
    rw [this, Units.val_inv_eq_inv_val, hA, Complex.inv_I]
  have hd : eval₂ (Int.castRingHom ℂ) A (-T 2 - T (-2)) = 0 := by
    rw [map_sub, map_neg, eval₂_T, eval₂_T, zpow_neg, ← inv_zpow]
    have h2 : ((A ^ (2 : ℤ) : ℂˣ) : ℂ) = -Complex.I := hA'
    have h3 : ((A⁻¹ ^ (2 : ℤ) : ℂˣ) : ℂ) = Complex.I := hA
    rw [h2, h3, neg_neg, sub_self]
  rw [unitCircleBracket, map_sum, oneCircleSum, map_sum, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hc : 1 ≤ D.numCircles s := by
    rcases h with h | h
    · exact D.one_le_numCircles_of_crossing s ⟨0, h⟩
    · show 1 ≤ Diagram.numCycles _ / 2 + D.loops
      omega
  rw [map_mul, map_pow, hd]
  by_cases h1 : D.numCircles s = 1
  · rw [if_pos h1, h1, Nat.sub_self, pow_zero, mul_one, eval₂_T, map_pow, hI]
    have hn : (Finset.univ.filter fun c => s c = false).card +
        (Finset.univ.filter fun c => s c = true).card = D.numCrossings := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun c => s c = false
      simpa using this
    set a := (Finset.univ.filter fun c => s c = false).card
    set b := (Finset.univ.filter fun c => s c = true).card
    rw [← hn, ← hA, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    rw [← pow_mul, inv_pow, zpow_sub, zpow_natCast, zpow_natCast, pow_add, two_mul, pow_add]
    group
  · rw [if_neg h1, zero_pow (by omega), mul_zero]

/-- The sum over all states in which the states with more than one circle have weight `0`. -/
theorem oneCircleSum_eq (D : PD) : oneCircleSum D =
    ∑ s : D.State, 1 ^ (Finset.univ.filter fun c => s c = false).card *
      (⟨0, 1⟩ : GaussianInt) ^ (Finset.univ.filter fun c => s c = true).card *
        if D.numCircles s = 1 then 1 else 0 := by
  simp only [oneCircleSum, Finset.sum_filter, one_pow, one_mul, mul_ite, mul_one, mul_zero]

/-- At a crossing the sum is that of the `A`-smoothing plus `i` times that of the `B`-smoothing. -/
theorem oneCircleSum_resolve (D : PD) (c : D.Crossing) :
    oneCircleSum D =
      oneCircleSum (D.resolve c false) + ⟨0, 1⟩ * oneCircleSum (D.resolve c true) := by
  have h := PD.sum_state_resolve (1 : GaussianInt) ⟨0, 1⟩ (fun n => if n = 1 then 1 else 0) D c
  rw [one_mul] at h
  simpa only [oneCircleSum_eq] using h

/-- Diagrams that differ by a relabelling have the same sum. -/
theorem oneCircleSum_of_iso {D D' : PD} (h : D.Iso D') : oneCircleSum D = oneCircleSum D' := by
  simp only [oneCircleSum_eq]
  exact h.sum_state_eq fun a b n =>
    (1 : GaussianInt) ^ a * (⟨0, 1⟩ : GaussianInt) ^ b * if n = 1 then 1 else 0

/-- A diagram with a disjoint circle has the value `0`. -/
theorem oneCircleSum_addLoop (D : PD) (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    oneCircleSum D.addLoop = 0 := by
  rw [oneCircleSum, Finset.filter_eq_empty_iff.2, Finset.sum_empty]
  intro (s : D.State) _ h1
  have hc : 1 ≤ D.numCircles s := by
    rcases h with h | h
    · exact D.one_le_numCircles_of_crossing s ⟨0, h⟩
    · show 1 ≤ Diagram.numCycles _ / 2 + D.loops
      omega
  have h2 : D.addLoop.numCircles s = D.numCircles s + 1 := rfl
  have h3 : D.addLoop.numCircles s = 1 := h1
  omega

/-- The values for the unknot, drawn without and with a crossing, the Hopf link, the two trefoils,
the figure-eight knot and two circles of which one lies on the other.  Their absolute values are the
determinants `1`, `1`, `2`, `3`, `3`, `5` and `0`. -/
theorem oneCircleSum_values :
    oneCircleSum (loops 1) = 1 ∧ oneCircleSum kinkPos = ⟨0, 1⟩ ∧ oneCircleSum hopf = ⟨0, 2⟩ ∧
      oneCircleSum trefoilLeft = -3 ∧ oneCircleSum trefoilRight = ⟨0, 3⟩ ∧
      oneCircleSum figureEight = -5 ∧ oneCircleSum stacked = 0 := by
  decide +kernel

end Published3.OneCircleSumSanity
