/-
The boundary term of the Weitzenböck formula for forms on hyperbolic 3-space with values in `sl(2,
ℂ)`.
-/
import Mathlib.Algebra.Ring.Commute
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The boundary term of the Weitzenböck formula

The flat bundle over hyperbolic 3-space with fibre `sl(2, ℂ)` has a metric connection, from which
the flat connection differs by the adjoint action of the infinitesimal translations.  So the
exterior derivative of a one-form with values in the bundle, and its adjoint, have a differential
and an algebraic part.  When the squared norms of the two parts are separated, the mixed terms are a
divergence.

## Main definitions

* `Published2.WeitzenboeckFlux.infinitesimalTranslation`: the infinitesimal translations at the
  point `(0, 1)`.
* `Published2.WeitzenboeckFlux.flux`: the vector field whose divergence the mixed terms are.
-/

noncomputable section

namespace Published2.WeitzenboeckFlux

open Matrix

/-- The infinitesimal translation of hyperbolic 3-space that moves the point `(0, 1)` of the upper
half-space with the velocity `v`: the traceless Hermitian matrix whose one-parameter group in `SL(2,
ℂ)` consists of the translations along the geodesic with this velocity.

See more: standard textbooks
Convention: the tangent space is `ℂ × ℝ`, in the coordinates `(z, t)`. -/
def infinitesimalTranslation (v : ℂ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(v.2 / 2 : ℂ), v.1 / 2; (starRingEnd ℂ) v.1 / 2, -(v.2 / 2)]

/-- The flux, in the direction `v`, of a one-form `ω` on hyperbolic 3-space with values in `sl(2,
ℂ)`: the boundary term of the Weitzenböck formula of Matsushima and Murakami.  With the outer unit
normal vector `v` of a domain, its integral over the boundary is what the squared norms of the
exterior derivative and of its adjoint exceed those of their differential and algebraic parts by.

See more: standard textbooks
Convention: all is taken at the point `(0, 1)`, to which other points are moved by isometries; the inner product of two matrices is the real part of `tr (A Bᴴ)`, and an orthonormal basis of the tangent space is used; the values may be any complex matrices. -/
def flux (ω : ℂ × ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) (v : ℂ × ℝ) : ℝ :=
  let e : Fin 3 → ℂ × ℝ := ![(1, 0), (Complex.I, 0), (0, 1)]
  ∑ i, (ω (e i) * ⁅infinitesimalTranslation v, ω (e i)⁆ᴴ).trace.re -
    2 * ∑ i, (ω v * ⁅infinitesimalTranslation (e i), ω (e i)⁆ᴴ).trace.re

end Published2.WeitzenboeckFlux

end
