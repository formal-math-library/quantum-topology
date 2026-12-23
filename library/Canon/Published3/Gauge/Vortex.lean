/-
Vortices on the plane.
-/
import Canon.Published3.Gauge.LineBundle
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Vortices on the plane

A vortex on a Riemann surface is a section of a Hermitian line bundle with a unitary connection that
is holomorphic for the connection and whose norm determines the curvature.  Over the plane the
bundle is trivial and the connection is `d - i A` for a real one-form `A`.  The vortices that are
symmetric under the rotations about the origin are the solutions of a system of two ordinary
differential equations.

## Main definitions

* `Published3.Gauge.IsVortexOn ρ A φ U`: the section `φ` and the connection `d - i A` form a vortex
  on the subset `U` of the plane with the metric `ρ |dz|²`.
* `Published3.Gauge.IsRadialVortex ρ N f a`: the functions `f` and `a` of the radius are those of a
  radially symmetric vortex of degree `N`.
-/

open scoped ContDiff Topology
open Filter

noncomputable section

namespace Published3.Gauge

/-- The section `φ` of the trivial Hermitian line bundle over the plane and the unitary connection
`d - i A` form a **vortex** on the open set `U`, for the metric `ρ |dz|²` of the plane: they are
smooth on `U`, the section is holomorphic for the connection, `(D₁ + i D₂) φ = 0`, and the curvature
is `∂₁ A₂ - ∂₂ A₁ = (ρ / 2) (1 - |φ|²)`.

Original citation: Jaffe, Taubes, Vortices and Monopoles.
See more: standard notion (vortex equations, Manton, Rink, Vortices on hyperbolic surfaces, arXiv:0912.2058,
Section 2; Dunajski, Gavrea, Elizabethan vortices, arXiv:2301.06191)
Convention: a standard treatment has `ρ = 1` and the whole plane as `U`; `ρ` is meant to be positive and `U` open. `A z v` is the value of the one-form at `z` on the vector `v`, and the axes of the plane are `1` and `i`. -/
structure IsVortexOn (ρ : ℂ → ℝ) (A : ℂ → ℂ →L[ℝ] ℝ) (φ : ℂ → ℂ) (U : Set ℂ) : Prop where
  contDiffOn_form : ContDiffOn ℝ ∞ A U
  contDiffOn_section : ContDiffOn ℝ ∞ φ U
  holomorphic : ∀ z ∈ U,
    sectionDerivative A 1 φ z + Complex.I * sectionDerivative A Complex.I φ z = 0
  curvature : ∀ z ∈ U,
    fderiv ℝ A z 1 Complex.I - fderiv ℝ A z Complex.I 1 = ρ z / 2 * (1 - ‖φ z‖ ^ 2)

/-- The functions `f` and `a` of the radius `r > 0` are those of a **radially symmetric vortex** of
degree `N` on the plane with the metric `ρ(r) |dz|²`, that is, of the vortex with the section
`f(r) exp (i N θ)` and the connection `d - i a(r) dθ` in polar coordinates.  They satisfy the
equations `f' = (N - a) f / r` and `a' = (ρ / 2) r (1 - f²)`; the connection is regular at the
origin, `a → 0`, and the norm `f` of the section tends to `1` at infinity.

Original citation: Jaffe, Taubes, Vortices and Monopoles.
See more: standard notion (radially symmetric vortices, Penin, Weller, A theory of giant vortices,
arXiv:2105.12137, Section 2.1)
Convention: a standard treatment has `ρ = 1` and writes the one-form as `N a(r) dθ`. The values of `f`, `a` and `ρ` for `r ≤ 0` play no role. -/
structure IsRadialVortex (ρ : ℝ → ℝ) (N : ℕ) (f a : ℝ → ℝ) : Prop where
  hasDerivAt_section : ∀ r, 0 < r → HasDerivAt f ((N - a r) * f r / r) r
  hasDerivAt_form : ∀ r, 0 < r → HasDerivAt a (ρ r / 2 * r * (1 - f r ^ 2)) r
  tendsto_zero : Tendsto a (𝓝[>] 0) (𝓝 0)
  tendsto_one : Tendsto f atTop (𝓝 1)

end Published3.Gauge

end
