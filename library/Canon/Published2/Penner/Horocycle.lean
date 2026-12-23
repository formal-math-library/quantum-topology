/-
Horocycles of the hyperbolic plane and vectors of the real plane.
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Horocycles and vectors

In the hyperboloid model of the hyperbolic plane the horocycles correspond to the vectors of the
light cone: the horocycle of a light-like vector `x` consists of the points `ξ` with `⟨ξ, x⟩ = 1`.  The
light-like vectors are the squares `v · v` of the nonzero vectors `v` of a plane with an area form, `v`
and `-v` having the same square.  This file writes the correspondence for the upper half-plane: the
horocycle of `v = (a, b)` is centred at `a / b`.  The horocycles of two vectors `v` and `w` are at the
signed distance `2 log |det (v, w)|`.

## Main definitions

* `Published2.Penner.conePairing v z`: the pairing of the point `z` with the light-like vector of `v`.
* `Published2.Penner.horocycle v`, `Published2.Penner.horoball v`: the horocycle of `v` and the region
  inside it.
* `Published2.Penner.horocycleCentre v`: the centre of the horocycle.
-/

namespace Published2.Penner

open UpperHalfPlane
open scoped OnePoint

/-- The *pairing* `⟨ξ, x⟩` of a point `ξ` of the hyperbolic plane with a light-like vector `x`, in the
coordinates in which the point is the point `z` of the upper half-plane and the light-like vector is
the square of the vector `v = (a, b)` of the real plane: it is `|a - b z|² / Im z`.

See more: fock-goncharov-moduli-local-systems p.167 ; penner-cell-decomposition-compactification p.7
Convention: the form has the sign of Fock and Goncharov, positive on the hyperboloid, opposite to Penner's; light-like vectors are given by the plane vectors whose squares they are, as on page 166 of Fock and Goncharov, normalised so that `(1, 0)` gives the horocycle of height `1`; the zero vector pairs to `0`. -/
noncomputable def conePairing (v : Fin 2 → ℝ) (z : ℍ) : ℝ :=
  Complex.normSq (v 0 - v 1 * z) / z.im

/-- The *horocycle* of the vector `v` of the real plane: the points of the hyperbolic plane whose
pairing with the light-like vector of `v` is `1`.  For `v = (a, b)` with `b ≠ 0` it is a circle that
touches the real line at `a / b`, and for `v = (a, 0)` the horizontal line of height `a²`.

See more: fock-goncharov-moduli-local-systems p.167 ; penner-cell-decomposition-compactification p.7 ; entries p.9192
Convention: in the upper half-plane instead of the hyperboloid; the vector is determined by the horocycle up to its sign; the zero vector, which is no light-like vector, has the empty set. -/
def horocycle (v : Fin 2 → ℝ) : Set ℍ :=
  {z | conePairing v z = 1}

/-- The *horoball* of the vector `v` of the real plane: the region inside the horocycle of `v`, which
is a disc that touches the real line, or the half-plane above a horizontal line.

See more: purcell-hyperbolic-knot-theory p.48
Convention: open, without the horocycle that bounds it; the zero vector has the whole plane. -/
def horoball (v : Fin 2 → ℝ) : Set ℍ :=
  {z | conePairing v z < 1}

/-- The *centre* of the horocycle of the vector `v = (a, b)` of the real plane: the point `a / b` of the
boundary `ℝ ∪ {∞}` of the upper half-plane, which is `∞` for `b = 0`.

See more: purcell-hyperbolic-knot-theory p.48 ; penner-cell-decomposition-compactification p.7
Convention: in the boundary of the upper half-plane; the zero vector has the centre `∞`. -/
noncomputable def horocycleCentre (v : Fin 2 → ℝ) : OnePoint ℝ :=
  if v 1 = 0 then ∞ else (v 0 / v 1 : ℝ)

end Published2.Penner
