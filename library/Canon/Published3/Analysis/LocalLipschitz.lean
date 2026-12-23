/-
The local Lipschitz constant of a map between metric spaces.
-/
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The local slope of a function on a metric space

## Main definition

* `Published3.localLipschitz f x`: the local Lipschitz constant of `f` at the point `x`.
-/

namespace Published3

open Filter Topology
open scoped ENNReal

/-- The **local Lipschitz constant** of a map `f` between metric spaces at a point `x`, also called
the local slope of `f` at `x`: the upper limit of the quotients `d (f y) (f x) / d y x` for `y ≠ x`
that tend to `x`.

For a differentiable function on a Riemannian manifold it is the norm of the gradient.

See more: standard textbooks
Convention: two-sided, so an increase and a decrease of a real function count alike; `0` at isolated points; distances may be infinite, or `0` between different points `x` and `y`: then the quotient is infinite, or `0` if `f x` and `f y` have distance `0` too. -/
noncomputable def localLipschitz {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (f : X → Y) (x : X) : ℝ≥0∞ :=
  limsup (fun y => edist (f y) (f x) / edist y x) (𝓝[≠] x)

end Published3
