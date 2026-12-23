/-
The classical trace function of a hyperbolic structure given by shear parameters.
-/
import Canon.Teichmuller.HolonomyLift
import Canon.Teichmuller.Shear
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Topology.Covering.Quotient

/-!
# The classical trace function

Positive numbers on the edges of an ideal triangulation of a punctured surface `S` are the shear
parameters of a hyperbolic structure, which is developed on the universal covering space of `S`
(`Teichmuller.IsShearCoordinates`); the developing map is carried to itself by a homomorphism
from the fundamental group of `S` to `PSL(2, ℝ)`, the holonomy representation.  The holonomy of
a closed curve is an isometry of the hyperbolic plane, a matrix up to sign, and has no trace.
Bonahon and Wong lift it to `SL(2, ℝ)` along an immersed closed curve by following the tangent of
the developed curve (`Teichmuller.IsHolonomyLift`).  The trace of the lifted matrix is a real
number attached to the immersed closed curve: the value of the classical trace function.

Here the universal covering space is any simply connected space `X` with an action of a group
`G` whose quotient map is the projection `π : X → S`, and a closed curve is a map of the real
line of period `1`.

## Main definitions

* `Teichmuller.IsClassicalTraceValue T π x r dev γ v`: the number `v` is the value on the closed
  curve `γ` of the classical trace function of the structure with shear parameters `x`, holonomy
  representation `r` and developing map `dev`.
-/

open UpperHalfPlane
open scoped MatrixGroups

namespace Teichmuller

variable {S X F E G : Type*} [TopologicalSpace S] [TopologicalSpace X] [Group G] [MulAction G X]

/-- The real number `v` is the value on the closed curve `γ` of the *classical trace function*
of the hyperbolic structure with shear parameters `x` along the ideal triangulation `T` of the
surface `S`, relative to its holonomy representation `r` and its developing map `dev`.

Here `π : X → S` is the universal covering of `S` and `G` is the fundamental group of `S`,
acting on `X` by covering transformations: `X` is simply connected and `π` is the quotient map
of a free and properly discontinuous action of `G` on `X`.  The map `dev : X → ℍ` is a
developing map with the shear parameters `x` (`Teichmuller.IsShearCoordinates`), and the
homomorphism `r : G →* PSL(2, ℝ)` carries it to itself: `dev (g • c) = r g • dev c` for every
`g` in `G` and every point `c` of `X`, where the class `r g` acts on the hyperbolic plane
through either of its two matrices in `SL(2, ℝ)`.

The closed curve `γ` is lifted to `X` and developed to a regular curve of the hyperbolic plane.
The isometries that carry the point and the direction of the developed curve at time `0` to its
point and direction at time `t` form a path from the identity to the holonomy of the curve, and
the lift of this path to `SL(2, ℝ)` that starts at `1` ends at a matrix `M`
(`Teichmuller.IsHolonomyLift`).  The value `v` is the trace of `M`.

The matrix `M` is a matrix of the class `r g`, where `g` is the covering transformation that
carries the start of the lifted curve to its end, and another lift of the curve changes `M` by
a conjugation: a closed curve has at most one value.  The value has a sign, which the class
`r g` does not give; it is `-2` on a small circle.  A closed curve whose lifts have no regular
development, such as a constant curve, has no value.

See more: bonahon-wong-quantum-traces p.5; bonahon-wong-quantum-traces p.5
Convention: the function is given by its values, `v` being the value on the closed curve `γ`, a map of the real line of period `1`; the universal covering and the fundamental group are a simply connected space `X` and a group `G` acting on it with quotient map `π`; a curve that is not immersed has no value. -/
def IsClassicalTraceValue (T : Surface.IdealTriangulation S F E) (π : X → S) (x : E → ℝ)
    (r : G →* PSL(2, ℝ)) (dev : X → ℍ) (γ : ℝ → S) (v : ℝ) : Prop :=
  SimplyConnectedSpace X ∧ IsQuotientCoveringMap π G ∧ IsShearCoordinates T π dev x ∧
    (∀ g : G, ∃ A : SL(2, ℝ), (A : PSL(2, ℝ)) = r g ∧ ∀ c : X, dev (g • c) = A • dev c) ∧
    ∃ M : SL(2, ℝ), IsHolonomyLift π dev γ M ∧ v = Matrix.trace (M : Matrix (Fin 2) (Fin 2) ℝ)

end Teichmuller
