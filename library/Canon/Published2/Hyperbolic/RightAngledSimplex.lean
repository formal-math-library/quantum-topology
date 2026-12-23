/-
Simplices of hyperbolic 3-space with three right dihedral angles.
-/
import Canon.Hyperbolic.PoincareExtension
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.AffineSpace.Midpoint

/-!
# Right-angled simplices and the volume of an ideal tetrahedron

Milnor computes the volume of an ideal tetrahedron by cutting it into six simplices with three
right dihedral angles each.

## Main definitions

* `Published2.Hyperbolic.rightAngledSimplex α γ`: the simplex with a vertex at infinity, three right
  dihedral angles and the dihedral angles `α`, `π / 2 - α` and `γ`.
* `Published2.Hyperbolic.idealSimplexPiece u v`: one of the six simplices into which an ideal
  tetrahedron is cut.
-/

namespace Published2.Hyperbolic

open _root_.Hyperbolic

/-- The simplex `S_{α, π/2 - α, γ}` of hyperbolic 3-space, for `0 < α ≤ γ < π / 2`. It has a vertex
at infinity, and a second one if `α = γ`. Three of its dihedral angles are right; two of the edges
that end in the first vertex have the dihedral angles `α` and `π / 2 - α`, and the edge opposite the
one with the angle `α` has the angle `γ`. In the upper half-space the simplex lies above the unit
hemisphere and over the triangle `0 ≤ x ≤ cos γ`, `0 ≤ y ≤ x tan α`, which has the angles `α`,
`π / 2 - α` and `π / 2`.

See more: thurston-gt3m-notes p.175
Convention: the simplex, which is determined up to isometry, is taken in the position that the source gives it; for other `α` and `γ` the set has no meaning. -/
def rightAngledSimplex (α γ : ℝ) : Set UpperHalfSpace :=
  {p | (0 ≤ p.z.re ∧ p.z.re ≤ Real.cos γ) ∧ (0 ≤ p.z.im ∧ p.z.im ≤ p.z.re * Real.tan α) ∧
    1 ≤ Complex.normSq p.z + p.t ^ 2}

/-- One of the six simplices into which an ideal tetrahedron is cut by perpendiculars. The
tetrahedron has one vertex at infinity and the others at points `u`, `v`, `w` of the unit circle, so
that its base lies in the unit hemisphere. The perpendicular from infinity meets the base at the
point above `0`; the cuts are made along the lines that join this point to the three vertices, along
the perpendiculars from it to the three sides of the base, and straight up from all these lines. The
simplex given here has the vertex `u` and half of the side from `u` to `v`: it lies over the
triangle with the corners `0`, `u` and the midpoint of `u` and `v`.

See more: thurston-gt3m-notes p.176
See more: purcell-hyperbolic-knot-theory p.189
Convention: when `0` lies outside the triangle `u`, `v`, `w`, the six simplices overlap and do not lie in the tetrahedron. -/
def idealSimplexPiece (u v : Circle) : Set UpperHalfSpace :=
  {p | p.z ∈ convexHull ℝ {0, (u : ℂ), midpoint ℝ (u : ℂ) v} ∧ 1 ≤ Complex.normSq p.z + p.t ^ 2}

end Published2.Hyperbolic
