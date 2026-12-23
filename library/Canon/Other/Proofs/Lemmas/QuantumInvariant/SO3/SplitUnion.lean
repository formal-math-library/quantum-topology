import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.Diagram
import Canon.Other.Proofs.Lemmas.Knot.TwistedUnknotDiagram
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SO3.Moves
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SurgeryValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.WRTEmptyDiagram

/-!
# The value `⟨·⟩'_r` of a split union

A split union gets the product of the values of its parts divided by `η'_r`, and the unknot framed
`0`, which presents the product of the circle and the sphere, has the value one.

## Main results

* `Canon.SpatialFramedLink.IsSplitUnion.isSO3RTValue`
* `Canon.SpatialFramedLink.IsSplitUnion.isSO3RTValue_flatUnknot`
-/

noncomputable section

open Finset

namespace Canon

variable {r : ℕ} {a : ℂˣ}

/-- The constant `η'_r` is not zero. -/
theorem LinkDiagram.so3Eta_ne_zero_of_odd (hr : 3 ≤ r) (hodd : Odd r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) : so3Eta r a ≠ 0 :=
  left_ne_zero_of_mul (left_ne_zero_of_mul_eq_one (so3Eta_sq_mul_curls hr hodd ha))

/-- The flat unknot has the value one. -/
theorem LinkDiagram.so3RTValue_circles_one (hr : 3 ≤ r) (hodd : Odd r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) : (circles 1).so3RTValue r a = 1 := by
  have hp : ((circles 1).positiveIndex : ℤ) - (circles 1).negativeIndex = 0 := by
    have h : (circles 1).doubledLinkingMatrix = 0 := by decide +kernel
    have hr : IntegralForm.realForm (circles 1).doubledLinkingMatrix = 0 := by
      rw [h]
      ext v
      simp [IntegralForm.realForm, Matrix.toQuadraticForm']
    rw [positiveIndex, negativeIndex, hr, ← sigPos_neg, neg_zero, sub_self]
  have hd : (Complex.I * ((Real.sqrt (r : ℝ) : ℝ) : ℂ)) ^ 2 = -(r : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt r.cast_nonneg]
    simp
  have hc : Fintype.card (circles 1).Component = 1 := by decide +kernel
  rw [so3RTValue, hp, show (circles 1).numComponents = 1 by decide +kernel,
    evenKirbyBracket_circles, hc, pow_one]
  simp only [neg_zero, zpow_zero, mul_one, so3Eta]
  rw [div_pow, hd, div_mul_eq_mul_div, sq_mul_sum_even_unknotColourValue_sq ha hodd (by omega),
    div_self (neg_ne_zero.2 (Nat.cast_ne_zero.2 (by omega)))]

namespace SpatialFramedLink.IsSplitUnion

variable {A B L : SpatialFramedLink} {x y : ℂ}

/-- A split union has the product of the values of its parts divided by `η'_r`. -/
theorem isSO3RTValue (h : A.IsSplitUnion B L) (hr : 3 ≤ r) (hodd : Odd r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) (hA : A.IsSO3RTValue r a x)
    (hB : B.IsSO3RTValue r a y) :
    L.IsSO3RTValue r a (x * y / LinkDiagram.so3Eta r a) := by
  obtain ⟨D, hD, rfl⟩ := hA
  obtain ⟨D', hD', rfl⟩ := hB
  refine ⟨_, h.representsFramed_disjointUnion hD hD', ?_⟩
  rw [← (LinkDiagram.Split.disjointUnion D D').so3RTValue_mul_eta hr hodd ha,
    mul_div_cancel_right₀ _ (LinkDiagram.so3Eta_ne_zero_of_odd hr hodd ha)]

/-- A split unknot framed `0` divides the value by `η'_r`. -/
theorem isSO3RTValue_flatUnknot (h : A.IsSplitUnion CircleFraming.flatUnknot L) (hr : 3 ≤ r)
    (hodd : Odd r) (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) (hA : A.IsSO3RTValue r a x) :
    L.IsSO3RTValue r a (x / LinkDiagram.so3Eta r a) := by
  have := h.isSO3RTValue hr hodd ha hA
    ⟨_, BottomTangleExamples.circles_one_representsFramed,
      (LinkDiagram.so3RTValue_circles_one hr hodd ha).symm⟩
  rwa [mul_one] at this

end SpatialFramedLink.IsSplitUnion

end Canon

end
