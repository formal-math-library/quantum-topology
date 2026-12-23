/-
The places of the ribbons off the band of the crossings.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.MiddleCurves

/-!
# The places off the band of the crossings

Off the band `|h - log 2 / 2| < 1 / 10` of the crossings the turn is constant: the first circle is
not turned and the second is turned into the plane.

## Main results

* `BordismPresentation.ModularFunctor.firstPlace_of_band`, `secondPlace_of_band`.
-/

open Set

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- Below and above the band of the crossings the first circle is not turned. -/
theorem firstPlace_of_band {h : ℝ}
    (hh : h ≤ crossingHeight - 1 / 10 ∨ crossingHeight + 1 / 10 ≤ h) (σ : ℝ) :
    firstPlace σ h = (0, slabSlope (-(Real.exp h / 2)) (σ * firstDepth h)) := by
  have e : crossingTurn h (-(Real.exp h / 2)) = 0 :=
    hh.elim (fun h' => (crossingTurn_of_le h').1) fun h' => (crossingTurn_of_ge h').1
  simp [firstPlace, e, frontSlope]

/-- Below and above the band of the crossings the second circle is turned into the plane. -/
theorem secondPlace_of_band {h : ℝ}
    (hh : h ≤ crossingHeight - 1 / 10 ∨ crossingHeight + 1 / 10 ≤ h) (σ : ℝ) :
    secondPlace σ h = (0, slabSlope (-(1 / Real.exp h)) (σ * secondDepth h)) := by
  have e : crossingTurn h (-(1 / Real.exp h)) = 1 := by
    rw [one_div (Real.exp h)]
    exact hh.elim (fun h' => (crossingTurn_of_le h').2) fun h' => (crossingTurn_of_ge h').2
  simp [secondPlace, e, frontSlope, -one_div]

end BordismPresentation.ModularFunctor

end
