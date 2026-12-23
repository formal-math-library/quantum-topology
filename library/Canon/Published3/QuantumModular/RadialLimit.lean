import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology

/-!
# Radial limits at rational numbers

The Eichler integral of a theta series is defined on the upper half-plane only. Its limits along
the vertical lines at the rational numbers exist when the mean value of the coefficients is zero,
and they are quantum invariants of knots and of homology spheres.

## Main definition

* `Published3.radialLimit f x`: the limit of `f (x + it)` as `t > 0` tends to `0`.
-/

noncomputable section

namespace Published3

open Complex Filter
open scoped Topology UpperHalfPlane

/-- The **radial limit** of a function `f` on the upper half-plane at a rational number `x`: the
limit of `f (x + it)` as the real number `t > 0` tends to `0`.

Convention: `f` is any function, where the sources take the Eichler integral of a theta series; when there is no limit, the value has no meaning.

See more: hikami-kirillov-torus-knot-minimal p.3, hikami-quantum-invariant-brieskorn p.8 -/
def radialLimit (f : ℍ → ℂ) (x : ℚ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun t => f (UpperHalfPlane.ofComplex (x + t * I))

end Published3
