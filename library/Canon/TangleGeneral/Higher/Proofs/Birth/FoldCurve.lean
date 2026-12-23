import Canon.CobordismGeneral.Generation.Proofs.Star.Axis
import Canon.CobordismGeneral.Generation.Proofs.Star.Curve
import Canon.TangleGeneral.Higher.Proofs.Birth.FoldTangent

/-!
# The grid of the two last directions

The fold of a family of tangles is read in the last horizontal direction and that of the last
time; the moving intervals of these two directions form a grid, in which the values along the
fold are curves.

## Main definitions

* `TangleGeneral.Higher.lastTwoDir k n`: the two last directions.
* `TangleGeneral.Higher.lastTwoIntervals I`: their moving intervals.
-/

open HigherBord
open CobordismLow (MovingGrid)

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {K : Fin (k + (n + 1)) → ℕ}

/-- The last horizontal direction and that of the last time. -/
def lastTwoDir (k n : ℕ) : Fin 2 → Fin (k + (n + 1)) :=
  ![axisDir k n, Fin.last (k + n)]

/-- The moving intervals of the two last directions. -/
def lastTwoIntervals (I : ∀ i, IntSimplex (K i) l) :
    MovingGrid (ExtSimplex l) fun r ↦ K (lastTwoDir k n r) where
  lo _ j := ⟨(I _).a j, (I _).continuous_a j⟩
  hi _ j := ⟨(I _).b j, (I _).continuous_b j⟩
  lo_lt_hi _ j s := (I _).lt j s
  monotone_lo _ s _ _ h := (I _).a_mono _ _ h s
  monotone_hi _ s _ _ h := (I _).b_mono _ _ h s

end TangleGeneral.Higher
