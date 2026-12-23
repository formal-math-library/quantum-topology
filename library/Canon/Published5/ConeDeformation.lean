/-
Deformations of a complete hyperbolic structure to a cone structure.
-/
import Canon.Hyperbolic.DeformationSpace
import Canon.Hyperbolic.GeneralizedDehnSurgery

/-!
# Deformations to cone structures

Let `S` be a complete hyperbolic structure on a 3-manifold `X` with a torus end, such as the
complement of a hyperbolic knot. The complete structure can be deformed to incomplete hyperbolic
structures on `X` in which the meridian of the end acts on hyperbolic space as a rotation about a
geodesic. The completion of such a structure is a hyperbolic cone manifold: it puts the knot back
as a geodesic whose cone angle is the angle of the rotation, singular unless this angle is `2π`.

## Main definitions

* `Published5.coneCoefficient a`: the generalized Dehn surgery coefficient of a cone structure in
  which the meridian rotates by `2πa`.
* `Published5.IsDeformationToCone m l a φ`: the path `φ` of hyperbolic structures deforms
  the complete structure to a cone structure in which the meridian `m` rotates by `2πa`.
-/

open Complex
open scoped OnePoint

noncomputable section

namespace Published5

open Hyperbolic

/-- The generalized Dehn surgery coefficient of a hyperbolic cone structure in which the meridian
rotates by the angle `2πa` about its axis: the pair `(1 / a, 0)` for `a ≠ 0`, and `∞` for `a = 0`,
when the end is a complete cusp.

The coefficient of an end is the pair `(x, y)` with `x L m + y L l = 2πi` for the complex lengths
`L m` of the meridian and `L l` of the longitude. Here `L m = 2πai`, a rotation with no translation
along the axis, so `(1 / a, 0)` is this pair for every `L l`. -/
def coneCoefficient (a : ℝ) : OnePoint (ℝ × ℝ) :=
  if a = 0 then ∞ else ((1 / a, 0) : ℝ × ℝ)

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- The path `φ` of hyperbolic structures on `X` starts at the complete structure `S` and ends at
a cone structure in which the meridian rotates by the angle `2πa`, at the end of `X` with meridian
`m` and longitude `l`:

* for every `t` the meridian and the longitude have complex lengths `u t` and `v t` in the
  structure `φ t`, which vary continuously from `u 0 = v 0 = 0` at the complete structure; so the
  angle of rotation of the meridian is followed along the path and counts all full turns;
* in the last structure `P` the meridian has the complex length `u 1 = 2πai`, a rotation with no
  translation;
* the end of `P` has the generalized Dehn surgery coefficient `(1 / a, 0)`, so that the completion
  of `P` has a geodesic of cone angle `2π|a|` there, singular unless `|a| = 1`; or `a = 0`, and
  the end is a complete cusp.

See more: purcell-hyperbolic-knot-theory p.125 ; purcell-hyperbolic-knot-theory p.122 ; thurston-gt3m-notes p.68
Convention: one end at a time, as for the coefficient; only the last structure has to be a cone structure; `a` is any real number, and reversing the axis replaces `a` by `-a`. -/
def IsDeformationToCone (m l : S.Γ) (a : ℝ) {P : DevelopingPair S.homeomorph}
    (φ : Path S.developingPair P) : Prop :=
  (∃ u v : C(unitInterval, ℂ), u 0 = 0 ∧ v 0 = 0 ∧ u 1 = 2 * Real.pi * a * I ∧
    ∀ t, ∃ (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (L : ℝ × ℝ →ₗ[ℝ] ℂ),
      (φ t).IsComplexLength m l g L ∧ L (1, 0) = u t ∧ L (0, 1) = v t) ∧
    P.HasDehnSurgeryCoefficient m l (coneCoefficient a) ∧ (a = 0 → P.IsCuspEnd m l)

end Published5
