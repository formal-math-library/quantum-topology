/-
Clarke's generalised directional derivative, and directions of descent.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Clarke's generalised directional derivative

A function `f` that has no derivative may still decrease at a definite rate near a point in the
direction of a vector `v`. Clarke's derivative is the upper limit of the difference quotients of `f`
for steps in directions near `v` from points near the given one, and `v` is a direction of descent
if it is negative.

## Main definitions

* `Published3.clarkeDerivative f x v`: the generalised directional derivative `f° (x; v)`.
* `Published3.IsDescentDirection f z V`: the tangent vector `V` is a direction of descent of `f` at
  `z`.
-/

open Filter
open scoped Manifold Topology

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Clarke's generalised directional derivative** `f° (x; v)`: the upper limit of the difference
quotients `(f (y + t w) - f y) / t` as `y` tends to `x`, `t` tends to zero from above and `w` tends
to `v`.

Original citation: Clarke, Optimization and Nonsmooth Analysis.
See more: Bento, Ferreira and Oliveira, Local convergence of the proximal point method, arXiv:0812.2201,
Remark 3.2
Convention: the value is an extended real number; the usual definition has `w = v`, which is the same for functions that satisfy a Lipschitz condition near `x`. -/
noncomputable def clarkeDerivative (f : E → ℝ) (x v : E) : EReal :=
  limsup (fun q : (E × ℝ) × E => (((f (q.1.1 + q.1.2 • q.2) - f q.1.1) / q.1.2 : ℝ) : EReal))
    ((𝓝 x ×ˢ 𝓝[>] 0) ×ˢ 𝓝 v)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- The tangent vector `V` at the point `z` of the manifold `M` is a **direction of descent** of the
function `f`: the generalised directional derivative of `f` at `z` in the direction `V` is negative.
So `f` decreases along all small steps from points near `z` in directions near `V`, at a rate that
is bounded below.

Original citation: Clarke, Optimization and Nonsmooth Analysis.
See more: Bento, Ferreira and Oliveira, Local convergence of the proximal point method, arXiv:0812.2201,
Remark 3.2
Convention: the derivative is that of `f` in the preferred chart at `z`, in whose coordinates the tangent space is `E`. -/
def IsDescentDirection (f : M → ℝ) (z : M) (V : TangentSpace 𝓘(ℝ, E) z) : Prop :=
  clarkeDerivative (f ∘ (chartAt E z).symm) (chartAt E z z) V < 0

end Published3
