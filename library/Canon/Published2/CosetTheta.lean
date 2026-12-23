/-
The theta series of a translate of a lattice.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The theta series of a coset of a lattice

## Main definitions

* `Published2.CosetTheta.thetaSeries Q L x τ`: the theta series of the coset `x + L`.
-/

open scoped Real

namespace Published2.CosetTheta

/-- The **theta series of the coset** `x + L` of the lattice `L` in a real vector space with the
positive definite quadratic form `Q`: the sum of `q ^ Q(v)` over the vectors `v` of `x + L`, with
`q = e^{πiτ}` and `τ` in the upper half plane.  For `x = 0` it is the theta series of `L`.

Original citation: Conway, Sloane, Sphere Packings, Lattices and Groups.
See more: standard notion (Kane and Kim, Theta series of ternary quadratic lattice cosets, arXiv:2211.03987,
Section 1)
Convention: `Q(v) = v·v` is the norm of the vector `v`, without a factor one half; where the series does not converge absolutely, which does not happen for a lattice and `τ` in the upper half plane, its value is `0`. -/
noncomputable def thetaSeries {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)
    (L : Submodule ℤ V) (x : V) (τ : ℂ) : ℂ :=
  ∑' l : L, Complex.exp (π * Complex.I * τ * Q (x + l))

end Published2.CosetTheta
