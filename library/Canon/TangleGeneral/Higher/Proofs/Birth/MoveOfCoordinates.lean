import Canon.TangleGeneral.Generation.Proofs.TurnCells.AmbientMove

/-!
# Isotopies given in the coordinates of the positions

A smooth family of maps of the coordinates with a smooth inverse, over parameters and stages and
the identity at the stage zero, is an isotopy of the positions.  Pulling back along it at the stage
one takes the points moved by the family to the points before.

## Main definitions

* `TangleGeneral.Generation.AmbientMove.ofCoordinates`: the isotopy.

## Main results

* `TangleGeneral.Generation.AmbientMove.pullback_ofCoordinates`: its pullback.
-/

open HigherBord
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Generation.AmbientMove

variable {d l : ℕ}

/-- A family of changes of the coordinates with inverse `U`, pulling back by `U`. -/
def ofCoordinates (Θ U : (Fin d → ℝ) × ((Fin (l + 1) → ℝ) × ℝ) → Fin d → ℝ)
    (hΘ : ContDiff ℝ ∞ Θ) (hU : ContDiff ℝ ∞ U)
    (hUΘ : ∀ y w, U (Θ (y, w), w) = y) (hΘU : ∀ y w, Θ (U (y, w), w) = y)
    (h₀ : ∀ y w, U (y, (w, 0)) = y) : AmbientMove 0 d l where
  toFun s t v := (positionCoords 0 d).symm (0, U ((positionCoords 0 d v).2, (s.1, t)))
  invFun s t v := (positionCoords 0 d).symm (0, Θ ((positionCoords 0 d v).2, (s.1, t)))
  smooth := ⟨fun p ↦ (positionCoords 0 d).symm (0, U ((positionCoords 0 d p.2.2).2, (p.1, p.2.1))),
    (positionCoords 0 d).symm.contDiff.comp (contDiff_const.prodMk (hU.comp
      (((positionCoords 0 d).contDiff.comp (contDiff_snd.comp contDiff_snd)).snd.prodMk
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))))), fun _ _ _ ↦ rfl⟩
  smooth_inv := ⟨fun p ↦
      (positionCoords 0 d).symm (0, Θ ((positionCoords 0 d p.2.2).2, (p.1, p.2.1))),
    (positionCoords 0 d).symm.contDiff.comp (contDiff_const.prodMk (hΘ.comp
      (((positionCoords 0 d).contDiff.comp (contDiff_snd.comp contDiff_snd)).snd.prodMk
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))))), fun _ _ _ ↦ rfl⟩
  left_inv s t v := (positionCoords 0 d).injective
    (Prod.ext (Subsingleton.elim _ _) (by simp [hΘU]))
  right_inv s t v :=
    (positionCoords 0 d).injective (Prod.ext (Subsingleton.elim _ _) (by simp [hUΘ]))
  map_zero s v := (positionCoords 0 d).injective (Prod.ext (Subsingleton.elim _ _) (by simp [h₀]))

/-- **The pullback at the stage one** is by `U`. -/
theorem pullback_ofCoordinates (Θ U : (Fin d → ℝ) × ((Fin (l + 1) → ℝ) × ℝ) → Fin d → ℝ)
    (hΘ : ContDiff ℝ ∞ Θ) (hU : ContDiff ℝ ∞ U)
    (hUΘ : ∀ y w, U (Θ (y, w), w) = y) (hΘU : ∀ y w, Θ (U (y, w), w) = y)
    (h₀ : ∀ y w, U (y, (w, 0)) = y) (x : Total 0 d l) :
    (ofCoordinates Θ U hΘ hU hUΘ hΘU h₀).pullback x = (x.1, U (x.2.1, (x.2.2.1, 1)), x.2.2) :=
  Prod.ext (Subsingleton.elim _ _) (by simp [pullback, ofCoordinates])

end TangleGeneral.Generation.AmbientMove
