/-
The ribbons of the picture of the S-move in the coordinates of the slab.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Chart
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Figure

/-!
# The picture in the slab

The six curves of the picture read by `slabCoord`, before the shear, with their framings.

## Main definitions

* `BordismPresentation.ModularFunctor.slabLeg`, `slabColeg`: the curves.
* `BordismPresentation.ModularFunctor.slabLegFraming`, `slabColegFraming`: their framings.
-/


noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The ribbon from the coupon of the first ball through the hole `k` in the slab. -/
def slabLeg (k : ℕ) (t : ℝ) : ℝ × ℝ × ℝ :=
  slabCoord (hopfLeg k t)

/-- The ribbon through the hole `k` to the coupon of the second ball in the slab. -/
def slabColeg (k : ℕ) (t : ℝ) : ℝ × ℝ × ℝ :=
  slabCoord (hopfColeg k t)

/-- The framing of `slabLeg`. -/
def slabLegFraming (k : ℕ) (t : ℝ) : ℝ × ℝ × ℝ :=
  fderiv ℝ (slabCoord ∘ hopfChart holeMotion) (legPath k t) (1, 0, 0)

/-- The framing of `slabColeg`. -/
def slabColegFraming (k : ℕ) (t : ℝ) : ℝ × ℝ × ℝ :=
  fderiv ℝ (slabCoord ∘ hopfCochart turnedMotion) (colegPath k t) (1, 0, 0)

end BordismPresentation.ModularFunctor

end
