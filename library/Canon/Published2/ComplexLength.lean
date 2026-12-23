/-
The complex length of an isometry of hyperbolic 3-space along an oriented geodesic, and the complex
lengths of two commuting isometries.
-/
import Canon.Hyperbolic.ComplexLength
import Canon.Hyperbolic.CuspCompactification

/-!
# Complex lengths along an oriented geodesic

An isometry of hyperbolic 3-space that preserves a geodesic with its direction translates along it
by some signed distance `d` and rotates about it by some angle `θ`. Its complex length is `d + i θ`.
Two commuting isometries that are not parabolic, such as the holonomies of the meridian and the
longitude of a cusp torus of a hyperbolic 3-manifold that is not complete there, share such a
geodesic.

## Main definitions

* `Published2.ComplexLength.IsComplexLength h a b u`: the isometry `h` has complex length `u` along
  the oriented geodesic from `a` to `b`, two points of the sphere at infinity.
* `Published2.ComplexLength.AreComplexLengths h₁ h₂ u v`: the isometries `h₁` and `h₂` have the
  complex lengths `u` and `v` along a common oriented geodesic.
-/

open Hyperbolic
open scoped MatrixGroups OnePoint

namespace Published2.ComplexLength

/-- The complex number `u` is a **complex length** of the isometry `h` of hyperbolic 3-space along
the oriented geodesic from the point `a` of the sphere at infinity `ℂ ∪ {∞}` to the point `b`: the
isometry translates along this geodesic by the signed distance `re u`, positive towards `b`, and
rotates about it by the angle `im u`, with the sign of the right-hand rule. In a coordinate `g` that
moves the geodesic to the vertical one from `0` to `∞`, it is
`(z, t) ↦ (exp u * z, exp (re u) * t)`.

See more: purcell-hyperbolic-knot-theory p.122
Convention: a relation between the isometry and the complex number, as the isometry determines the angle only up to multiples of `2 π`; the oriented geodesic is given by its two end points, which are different. -/
def IsComplexLength (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) (a b : OnePoint ℂ) (u : ℂ) : Prop :=
  ∃ g : SL(2, ℂ), moebiusAtInfinity g (0 : ℂ) = a ∧ moebiusAtInfinity g ∞ = b ∧
    ∀ p, h (g • p) = g • UpperHalfSpace.axial u p

/-- The complex numbers `u` and `v` are **complex lengths** of the isometries `h₁` and `h₂` of
hyperbolic 3-space, such as the holonomies of two generators of the fundamental group of a cusp
torus: the isometries preserve a common oriented geodesic, along which they have the complex lengths
`u` and `v`.

See more: purcell-hyperbolic-knot-theory p.121 ; purcell-hyperbolic-knot-theory p.122
Convention: the direction of the common geodesic is free, so that with `(u, v)` also `(-u, -v)` are complex lengths. -/
def AreComplexLengths (h₁ h₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (u v : ℂ) : Prop :=
  ∃ a b, IsComplexLength h₁ a b u ∧ IsComplexLength h₂ a b v

end Published2.ComplexLength
