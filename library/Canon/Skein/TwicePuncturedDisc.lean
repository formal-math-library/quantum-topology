/-
The twice-punctured disc, as a subset of the plane.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The twice-punctured disc

The disc with two holes is the surface on which the product-to-sum formula for
Chebyshev-threaded curves of Bonahon–Wong and Lê is stated.  Here it is the subset of the plane
`EuclideanSpace ℝ (Fin 2)` that Lê describes: the closed disc of radius `4` about the origin,
without the open discs of radius `1` about the points `(-2, 0)` and `(2, 0)`.  It is a compact
surface with three boundary circles.  Its interior is an open subset of the plane, hence a
smooth surface for Mathlib's manifold structure on open subsets; framed links in the thickened
surface lie over this interior.

## Main definitions

* `Skein.twicePuncturedDisc`: the twice-punctured disc.
-/

namespace Skein

/-- The twice-punctured disc `D`: the closed disc of radius `4` about the origin of the plane,
with the open discs of radius `1` about the points `(-2, 0)` and `(2, 0)` removed.  The three
boundary circles belong to it.

See more: le-roots-of-unity p.10 -/
def twicePuncturedDisc : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ‖p‖ ≤ 4 ∧ 1 ≤ dist p !₂[-2, 0] ∧ 1 ≤ dist p !₂[2, 0]}

end Skein
