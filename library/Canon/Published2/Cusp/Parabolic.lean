import Canon.Hyperbolic.UpperHalfSpace

/-!
# Parabolic isometries of hyperbolic 3-space

The parabolic isometries of the upper half-space that fix the point `∞` are the horizontal
translations. They preserve every horosphere about `∞` and act on it by translations of its
Euclidean metric. The parabolic isometries that fix another point at infinity are conjugate to
these.

## Main definitions

* `Published2.Parabolic.IsHorizontalTranslation γ`: the isometry `γ` is a horizontal translation.
* `Published2.Parabolic.cuspTranslation g w`: the translation by `w` in the coordinate `g`.
* `Published2.Parabolic.horosphericalDist p q`: the distance of two points along a horosphere.
-/

noncomputable section

open Hyperbolic Matrix
open scoped MatrixGroups

namespace Published2.Parabolic

/-- The isometry `γ` of hyperbolic 3-space is a **horizontal translation** of the upper half-space:
for some complex number `w` it sends each point `(z, t)` to `(z + w, t)`. Apart from the identity
these are the parabolic isometries that fix the point `∞`.

See more: purcell-hyperbolic-knot-theory p.50 ; purcell-hyperbolic-knot-theory p.101
Convention: the identity counts as the translation by zero, though it is not parabolic. -/
def IsHorizontalTranslation (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) : Prop :=
  ∃ w : ℂ, ∀ p, (γ p).z = p.z + w ∧ (γ p).t = p.t

/-- The **parabolic isometry** of hyperbolic 3-space that is the translation by the complex number
`w` in the coordinate `g`: the conjugate by the Möbius transformation `g` of the horizontal
translation `(z, t) ↦ (z + w, t)`. It fixes the point `g ∞` at infinity, and the horoballs about
this point are mapped to themselves.

See more: purcell-hyperbolic-knot-theory p.50 ; purcell-hyperbolic-knot-theory p.101
Convention: the coordinate carries `∞` to the fixed point; for `w = 0` the isometry is the identity, which is not parabolic. -/
def cuspTranslation (g : SL(2, ℂ)) (w : ℂ) : UpperHalfSpace ≃ᵢ UpperHalfSpace :=
  moebius (g * ⟨!![1, w; 0, 1], by simp [det_fin_two]⟩ * g⁻¹)

/-- The **horospherical distance** of two points of hyperbolic 3-space at the distance `d`: the
number `2 sinh (d / 2)`. It is the distance of the two points in the Euclidean metric that
hyperbolic space induces on any horosphere through both of them; on the horosphere at the height
`c` about `∞` this is the Euclidean distance divided by `c`.

See more: purcell-hyperbolic-knot-theory p.51
Convention: no horosphere is named, as the induced distance is the same on all those through the two points. -/
def horosphericalDist (p q : UpperHalfSpace) : ℝ :=
  2 * Real.sinh (dist p q / 2)

end Published2.Parabolic

end
