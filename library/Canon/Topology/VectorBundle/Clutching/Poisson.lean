import Canon.Topology.VectorBundle.Clutching
import Mathlib.Analysis.Complex.Poisson

open Complex Real

/-- The **Poisson kernel** of the unit disc in Hatcher's normalisation:
`P(r, φ) = (1/2π) (1 - r²) / (1 - 2r cos φ + r²)`, the kernel with
`Σ_{n ∈ ℤ} aₙ r^{|n|} e^{inθ} = ∫₀^{2π} P(r, θ - t) f(e^{it}) dt` for `0 ≤ r < 1`, where `aₙ` are the
Fourier coefficients of `f`. It is `(2π)⁻¹` times Mathlib's `poissonKernel` of the unit disc with
pole `r` at the boundary point `e^{iφ}`. Mathlib normalises its kernel against the circle average
and Hatcher against `dφ`. The definition is total in `r`, but it is Hatcher's `P` only for
`0 ≤ r < 1`, the usual range. Other values are junk values (see the module docstring).
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Lebl, Guide to Cultivating Complex Analysis, §7.2.1.
Catalogue: ht-def-poisson-kernel. -/
noncomputable def unitDiscPoissonKernel (r φ : ℝ) : ℝ :=
  (2 * π)⁻¹ * poissonKernel 0 r (exp (φ * I))

/-- Hatcher's Poisson kernel `P(r, φ)` is `(2π)⁻¹` times Mathlib's `poissonKernel` of the unit disc
with pole `r` at `e^{iφ}`. This is the change between Hatcher's `dφ` normalisation and Mathlib's
circle-average normalisation.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Lebl, Guide to Cultivating Complex Analysis, §7.2.1.
Catalogue: ht-def-poisson-kernel. -/
@[simp]
theorem unitDiscPoissonKernel_eq_poissonKernel (r φ : ℝ) :
    unitDiscPoissonKernel r φ = (2 * π)⁻¹ * poissonKernel 0 r (exp (φ * I)) :=
  rfl
