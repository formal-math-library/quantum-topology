/-
The covariant derivative, the covariant Laplacian and the gradient energy of a section of a trivial
Hermitian line bundle.
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Sections of a Hermitian line bundle with connection

A section of the trivial Hermitian line bundle over a normed space `E` is a function with complex
values.  A unitary connection on the bundle is `d - i a` for a real one-form `a`.  Over the
Euclidean space of coordinates `x k` the derivatives of a section along the axes give its covariant
Laplacian and the density of its gradient energy.

## Main definitions

* `Published3.Gauge.sectionDerivative a v u`: the covariant derivative `∂ᵥ u - i a(v) u`.
* `Published3.Gauge.sectionLaplacian a u`: the covariant Laplacian `∑ ∇_k ∇_k u`.
* `Published3.Gauge.gradientEnergyDensity a u`: the function `|∇ u|² = ∑ |∇_k u|²`.
-/

noncomputable section

namespace Published3.Gauge

/-- The **covariant derivative** `∇_v u = ∂ᵥ u - i a(v) u` along the vector `v` of a function `u`
with complex values, a section of the trivial Hermitian line bundle, for the `U(1)` connection
`d - i a` given by the real one-form `a`.

Original citation: Jaffe, Taubes, Vortices and Monopoles.
See more: standard notion (unitary connection on a line bundle, Dunajski, Gavrea, Elizabethan vortices,
arXiv:2301.06191, Section 2, after (2.1); Salamon, Spin Geometry and Seiberg-Witten Invariants)
Convention: meant at points where `u` is differentiable; the connection form `-i a` is imaginary. -/
def sectionDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : E → E →L[ℝ] ℝ)
    (v : E) (u : E → ℂ) (x : E) : ℂ :=
  fderiv ℝ u x v - Complex.I * a x v * u x

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (a : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ)
  (u : (ι → ℝ) → ℂ) (x : ι → ℝ)

/-- The **covariant Laplacian**, or Bochner Laplacian, `∑ ∇_k ∇_k u` of a section `u` over Euclidean
space, the sum over the coordinate axes.

Original citation: Jaffe, Taubes, Vortices and Monopoles.
See more: standard notion (covariant Laplacian, Nicolaescu, Lectures on the Geometry of Manifolds, Section
10.1; Morgan, Tian, Ricci Flow and the Poincaré Conjecture, arXiv:math/0607607; Nicolaescu, Notes on
Seiberg-Witten Theory)
Convention: the sign is that of the second derivatives; coordinates indexed by any finite set. -/
def sectionLaplacian : ℂ :=
  ∑ k, sectionDerivative a (Pi.single k 1) (sectionDerivative a (Pi.single k 1) u) x

/-- The squared norm `|∇ u|² = ∑ |∇_k u|²` at a point of Euclidean space of the covariant derivative
of a section `u`: the density of its **gradient energy**.

Original citation: Jaffe, Taubes, Vortices and Monopoles.
See more: standard notion (action of the abelian Higgs model, Cao, Xu, Chen, Vortices for the magnetic
Ginzburg-Landau theory in curved space, arXiv:2502.01151, Section 2, (2.1); Aramayona, Souto,
Homomorphisms between mapping class groups, arXiv:1011.1855)
Convention: without a factor `1/2`. -/
def gradientEnergyDensity : ℝ :=
  ∑ k, ‖sectionDerivative a (Pi.single k 1) u x‖ ^ 2

end Published3.Gauge
