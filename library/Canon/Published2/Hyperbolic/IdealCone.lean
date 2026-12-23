/-
Infinite cones over ideal polygons in hyperbolic 3-space.
-/
import Canon.Published2.Hyperbolic.Hull
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Infinite cones over ideal polygons

An ideal polygon in a plane of hyperbolic 3-space and a further point at infinity span a polyhedron,
the infinite cone over the polygon. Its shape is given by the dihedral angles at the sides of the
polygon, whose sum is `π`, and its volume is the sum of the values of the Lobachevsky function at
these angles. For a triangle it is an ideal tetrahedron.

## Main definitions

* `Published2.Hyperbolic.idealCone α`: the infinite cone over an ideal polygon with the angles `α`.
-/

open Hyperbolic
open scoped OnePoint

noncomputable section

namespace Published2.Hyperbolic

/-- The polyhedron `Σ_{α₁, …, α_n}` of hyperbolic 3-space, the **infinite cone over a planar
`n`-gon** with all its vertices at infinity: the dihedral angles between the base plane and the
triangular faces over the sides of the polygon are `α₁, …, α_n` in this order.

See more: thurston-gt3m-notes p.178
Convention: the polyhedron, determined up to isometry, has its apex at `∞` and its base in the unit hemisphere: the first vertex is `1`, the side with the angle `αₖ` spans an arc `2αₖ` of the unit circle, counterclockwise. Angles are positive with sum `π`; for others, where none exists, the same hull is taken. -/
def idealCone {n : ℕ} (α : Fin n → ℝ) : Set UpperHalfSpace :=
  hull (insert (Sum.inr ∞) (Set.range fun k =>
    Sum.inr ((Circle.exp (2 * ∑ j with j < k, α j) : ℂ) : OnePoint ℂ)))

end Published2.Hyperbolic
