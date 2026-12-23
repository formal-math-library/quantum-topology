/-
The solid torus as the double covering of the ball branched along the trivial tangle of two
strings.
-/
import Canon.Knot.BallTangle.Trivial
import Canon.Manifold3.BranchedCover
import Mathlib.Analysis.Complex.Circle

/-!
# The trivial tangle and the solid torus

The solid torus `D² × S¹` has the involution `(u, w) ↦ (ū, w̄)`, which fixes two arcs.  Its quotient
is the 3-ball, with the two arcs going to a trivial tangle.  On the boundary torus it is the
hyperelliptic involution, and the quotient is the pillowcase, a 2-sphere with four special points.

## Main definitions

* `Published3.solidTorusInvolution`: the involution of the solid torus.
* `Published3.IsPillowcaseMap p`: the map `p` is the quotient map of the torus by the hyperelliptic
  involution.
* `Published3.IsSolidTorusCover T p P`: the map `P` of the solid torus to the ball is the double
  covering branched along the tangle `T`, and is the pillowcase map `p` on the boundary.

The solid torus is the product of the closed unit disc of `ℂ` and the unit circle.
-/

open Metric Topology

noncomputable section

namespace Published3

/-- The **involution of the solid torus** `D² × S¹` by complex conjugation in both factors,
`(u, w) ↦ (ū, w̄)`; on the unit circle `w̄ = w⁻¹`.  It is a half turn about its fixed points, which
form the two arcs of the points `(u, ±1)` with `u` real.

See more: standard notion (Barbensi, Buck, Harrington, Lackenby, Double branched covers of knotoids,
arXiv:1811.09121, Section 3, Figure 3.4; Montesinos, on double coverings branched along links) -/
def solidTorusInvolution : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle where
  toFun x := (⟨starRingEnd ℂ x.1, by simpa using mem_closedBall_zero_iff.1 x.1.2⟩, x.2⁻¹)
  invFun x := (⟨starRingEnd ℂ x.1, by simpa using mem_closedBall_zero_iff.1 x.1.2⟩, x.2⁻¹)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The map `p` of the torus `S¹ × S¹` to the space `S` is the **pillowcase map**: it is the
quotient map of the torus by the hyperelliptic involution `(z, w) ↦ (z̄, w̄)`, which is the
inversion of the group `S¹ × S¹`.  So `S` is the pillowcase: a 2-sphere, with the images of the four
fixed points `(±1, ±1)` as corners, over which the torus is a double branched covering.

See more: bmw-thurston-s-theorem p.4
Convention: the involution is the linear one, `-1` on the torus `ℝ² / ℤ²`; the sphere is any space `S` with such a map. -/
def IsPillowcaseMap {S : Type*} [TopologicalSpace S] (p : Circle × Circle → S) : Prop :=
  IsQuotientMap p ∧ ∀ x y, p x = p y ↔ y = x ∨ y = x⁻¹

/-- The map `P` exhibits the solid torus `D² × S¹` as the **double covering of the 3-ball branched
along the tangle** `T`, and restricts to the pillowcase map `p` on the boundary torus.  It is a
continuous map that sends the open solid torus to the open ball and is there a double covering
branched along `T`.  The trivial tangle of two strings has such a covering.

See more: standard notion (Montesinos, on double coverings branched along links; Baker, Buck, Lecuona, Some
knots in S^1 x S^2 with lens space surgeries, arXiv:1302.7011, §1.6.2)
Convention: the ball is the closed unit ball of `ℝ³`; the usual tangle is the trivial one of two strings, here `T` is any tangle; the map of the open solid torus determines `P` by continuity. -/
structure IsSolidTorusCover (T : Knot.BallTangle 0 1)
    (p : Circle × Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (P : C(closedBall (0 : ℂ) 1 × Circle, closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) : Prop where
  /-- The map `p` is the pillowcase map. -/
  isPillowcaseMap : IsPillowcaseMap p
  /-- On the boundary torus `P` is `p`. -/
  apply_boundary : ∀ z w : Circle,
    (P (⟨z, sphere_subset_closedBall z.2⟩, w) : EuclideanSpace ℝ (Fin 3)) = p (z, w)
  /-- Interior points go to interior points. -/
  norm_lt_one : ∀ x, ‖(x.1 : ℂ)‖ < 1 → ‖(P x : EuclideanSpace ℝ (Fin 3))‖ < 1
  /-- Over the open ball `P` is a double covering branched along the tangle. -/
  isDoubleBranchedCover : Manifold3.IsDoubleBranchedCover
    ({y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      ‖(y : EuclideanSpace ℝ (Fin 3))‖ < 1}.restrictPreimage P)
    {y | (y : EuclideanSpace ℝ (Fin 3)) ∈ T.carrier}

end Published3

end
