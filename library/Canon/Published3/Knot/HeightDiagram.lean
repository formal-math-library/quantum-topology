/-
Link diagrams with a height function whose critical points are no crossings.
-/
import Canon.Published3.Knot.MorseDrawing

/-!
# Link diagrams with a height function

A link in `ℝ³` is drawn in the plane with the coordinates `x` and `y`, and `y` is the height in the
drawing.  State sums over a diagram, such as the contractions of tensors of a Hopf algebra, read off
whether a strand goes up or down next to a crossing.  For that the crossings have to be different
from the maxima and minima.

## Main definitions

* `Published3.LinkProjection.IsHeightDiagram L`: the drawing of the link `L` is a diagram with a
  height function.
-/

open scoped Manifold

namespace Published3.LinkProjection

variable {n : ℕ}
  (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)

/-- The projection of the link `L` to the plane is a **diagram with a height function**: it is
regular, the height in the drawing has only non-degenerate critical points on each component, and
no crossing is a critical point of the height on one of its branches.

See more: ccc-4-manifold-invariants p.64
Convention: the link is projected to its first two coordinates; the second one is the height, as usual a Morse function on the drawing, with non-degenerate critical points; these and the crossings may lie at equal heights; a framing given by the drawing, asked for besides, is no condition on it. -/
def IsHeightDiagram : Prop :=
  IsRegular L ∧ (∀ i t, deriv (drawnHeight L i) t = 0 → deriv (deriv (drawnHeight L i)) t ≠ 0) ∧
    ∀ i t, shadow L i t ∈ multiplePoints L → deriv (drawnHeight L i) t ≠ 0

end Published3.LinkProjection
