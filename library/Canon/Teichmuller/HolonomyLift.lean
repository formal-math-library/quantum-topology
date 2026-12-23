/-
The canonical lift to `SL(2, ℝ)` of the holonomy of a hyperbolic surface along an immersed
closed curve.
-/
import Canon.Teichmuller.Uniformization
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The lift of the holonomy along an immersed curve

A hyperbolic structure on a surface `S` is seen through a developing map: a covering space `X`
of `S`, with projection `π : X → S`, and a map `dev : X → ℍ` to the upper half-plane that is
injective near every point and changes by Möbius transformations under the covering
transformations (`Teichmuller.IsDevelopment`).  For a complete structure one can take `X = ℍ`,
the developing map being the identity and `π` the uniformising projection.

A closed curve of `S` that is immersed lifts to a path of `X`, and the developing map turns
this path into a regular curve `c` of `ℍ`.  The group `PSL(2, ℝ)` acts simply transitively on
the unit tangent vectors of `ℍ`, so for every time `t` there is exactly one Möbius
transformation carrying the point `c 0` to `c t` and the direction of `c` at time `0` to its
direction at time `t`.  These transformations form a path starting at the identity and ending
at the holonomy of the closed curve, and this path has a unique continuous lift to `SL(2, ℝ)`
starting at `1`.  The end of the lifted path is a matrix, not only a matrix up to sign.  It
depends on the lift of the curve only up to conjugation, so its trace is attached to the curve.

## Main definitions

* `Teichmuller.IsTangentLift c M`: the matrix `M` ends the lifted path of the curve `c` of `ℍ`,
  followed from time `0` to time `1`.
* `Teichmuller.IsHolonomyLift π dev γ M`: the closed curve `γ` of `S`, of period `1`, has a lift
  to `X` with regular development, along which `M` is obtained in this way.
-/

open UpperHalfPlane
open scoped MatrixGroups

namespace Teichmuller

/-- The matrix `M` is obtained by following the direction of the curve `c` of the upper
half-plane from time `0` to time `1`: there is a continuous path `g` in `SL(2, ℝ)` with
`g 0 = 1` and `g 1 = M` such that, for every `t` between `0` and `1`, the Möbius transformation
of `g t` sends `c 0` to `c t` and sends the velocity of `c` at time `0` to a positive multiple
of its velocity at time `t`.  The image of the velocity at time `0` is the velocity at time `0`
of the moved curve `s ↦ g t • c s`. -/
def IsTangentLift (c : ℝ → ℍ) (M : SL(2, ℝ)) : Prop :=
  ∃ g : ℝ → SL(2, ℝ), Continuous g ∧ g 0 = 1 ∧ g 1 = M ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, g t • c 0 = c t ∧
      ∃ μ : ℝ, 0 < μ ∧
        deriv (fun s => ((g t • c s : ℍ) : ℂ)) 0 = μ * deriv (fun s => (c s : ℂ)) t

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- The matrix `M` of `SL(2, ℝ)` is the canonical lift of the holonomy along the immersed closed
curve `γ` of the surface `S`, for the hyperbolic structure with developing map `dev : X → ℍ` on
the covering space `X` of `S` with projection `π` (`Teichmuller.IsDevelopment`).  The curve `γ`
is parametrised by the real line with period `1`.  It is required to have a continuous lift `κ`
to `X` whose development `c = dev ∘ κ` is a regular curve of the upper half-plane: continuously
differentiable with nowhere vanishing velocity.  For every time `t` between `0` and `1` a Möbius
transformation carries the point `c 0` to `c t` and the velocity of `c` at time `0` to a
positive multiple of its velocity at time `t`; these transformations form a path from the
identity to the holonomy of the curve, and `M` is the end of the continuous lift of this path to
`SL(2, ℝ)` that starts at `1`.

Another lift of `γ`, or another origin of the parameter, changes `M` by a conjugation, and the
reversed curve gives the inverse matrix up to conjugation: the trace of `M` depends on `γ` alone.
For a small circle the matrix is `-1`, of trace `-2`.

Convention: a closed curve is a map of the real line of period `1`, immersed when its development is continuously differentiable with nowhere vanishing velocity; the hyperbolic structure is given by a developing map on a covering space, for a complete structure the identity of the upper half-plane.

See more: bonahon-wong-quantum-traces p.5 -/
def IsHolonomyLift (π : X → S) (dev : X → ℍ) (γ : ℝ → S) (M : SL(2, ℝ)) : Prop :=
  IsDevelopment π dev ∧ Function.Periodic γ 1 ∧
    ∃ κ : ℝ → X, Continuous κ ∧ (∀ t, π (κ t) = γ t) ∧
      ContDiff ℝ 1 (fun t => (dev (κ t) : ℂ)) ∧
      (∀ t, deriv (fun s => (dev (κ s) : ℂ)) t ≠ 0) ∧
      IsTangentLift (fun t => dev (κ t)) M

end Teichmuller
