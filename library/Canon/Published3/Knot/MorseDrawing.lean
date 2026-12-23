/-
Morse drawings of links: regular projections in general position with respect to the height in the
plane.
-/
import Canon.Published3.Knot.RegularProjection
import Mathlib.Topology.Order.LocalExtr

/-!
# Morse drawings

A link in `ℝ³` is drawn in the plane with the coordinates `x` and `y`, and `y` is the height in the
drawing.  In a Morse drawing the maxima, the minima and the crossings all lie at different heights,
so that horizontal lines cut the drawing into slices with one of them each.

## Main definitions

* `Published3.LinkProjection.drawnMaxima L`, `Published3.LinkProjection.drawnMinima L`: the maxima
  and the minima of the height in the drawing of the link `L`.
* `Published3.LinkProjection.IsMorseDrawing L`: the drawing of `L` is a Morse drawing.
-/

open scoped Manifold

namespace Published3.LinkProjection

variable {n : ℕ}
  (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)

/-- The height in the drawing of the link `L`, along its `i`-th component: the second coordinate of
the shadow. -/
def drawnHeight (i : Fin n) (t : ℝ) : ℝ := shadow L i t 1

/-- The maxima of the height in the drawing of the link `L`, as points of the plane. -/
def drawnMaxima : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ i t, shadow L i t = p ∧ IsLocalMax (drawnHeight L i) t}

/-- The minima of the height in the drawing of the link `L`, as points of the plane. -/
def drawnMinima : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ i t, shadow L i t = p ∧ IsLocalMin (drawnHeight L i) t}

/-- The projection of the link `L` to the plane is a **Morse drawing**: it is regular, the critical
points of the height in the drawing are non-degenerate, and the maxima, the minima and the crossings
lie at pairwise different heights. So there is at most one cup, one cap or one crossing at each
height.

See more: webster-knot-invariants-higher-rep p.83
See more: bar-natan-dancso-w-knotted-ii p.58
Convention: the link is projected to its first two coordinates, and the second one is the height in the drawing; the source draws trivalent graphs, and links are those without vertices. -/
def IsMorseDrawing : Prop :=
  IsRegular L ∧ (∀ i t, deriv (drawnHeight L i) t = 0 → deriv (deriv (drawnHeight L i)) t ≠ 0) ∧
    Function.Injective (Sum.elim (fun p : drawnMaxima L => p.1 1)
      (Sum.elim (fun p : drawnMinima L => p.1 1) fun p : multiplePoints L => p.1 1))

end Published3.LinkProjection
