import Canon.Hyperbolic.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The Poisson kernel of hyperbolic 3-space

A point of hyperbolic 3-space sees the sphere at infinity with a probability measure on it, the
harmonic measure at that point. The Poisson kernel is the density of this measure, against the
Lebesgue measure of the boundary plane of the upper half-space or against the harmonic measure at a
fixed base point.

## Main definitions

* `Published2.Hyperbolic.poissonKernel p w`: the Poisson kernel at the point `p` of the upper
  half-space and the point `w` of its boundary plane.
* `Published2.Hyperbolic.normalizedPoissonKernel o p ξ`: the Poisson kernel at `p` and the ideal
  point `ξ`, normalised to be one for `p = o`.
-/

open scoped OnePoint

noncomputable section

namespace Published2.Hyperbolic

/-- The **Poisson kernel** of hyperbolic 3-space in the upper half-space model: for a point
`p = (z, t)` and a point `w` of the boundary plane it is `(t / (|z - w|² + t²))²`. As a function of
`p` it is harmonic. As a function of `w` it is, up to the factor `1 / π`, the density against the
Lebesgue measure of the harmonic measure at `p`.

See more: standard textbooks
Convention: the factor `1 / π` that gives the total mass one is left out. -/
def poissonKernel (p : _root_.Hyperbolic.UpperHalfSpace) (w : ℂ) : ℝ :=
  (p.t / (Complex.normSq (p.z - w) + p.t ^ 2)) ^ 2

/-- The **normalised Poisson kernel** of hyperbolic 3-space with the base point `o`: the density at
the ideal point `ξ` of the harmonic measure at `p` against the harmonic measure at `o`. For a point
`ξ` of the boundary plane it is the quotient of the Poisson kernels at `p` and `o`, and for `ξ = ∞`
the square of the quotient of the heights. It is `exp (-2 b p)` for the Busemann function `b` of `ξ`
with `b o = 0`.

See more: standard textbooks -/
def normalizedPoissonKernel (o p : _root_.Hyperbolic.UpperHalfSpace) : OnePoint ℂ → ℝ
  | ∞ => (p.t / o.t) ^ 2
  | (w : ℂ) => poissonKernel p w / poissonKernel o w

end Published2.Hyperbolic
