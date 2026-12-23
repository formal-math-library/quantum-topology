/-
The alternating sum over the Weyl group in the S-matrix of a quantum group.
-/
import Canon.QuantumInvariant.WeightForm
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Determinant

/-!
# The numerator of the S-matrix of a quantum group

Let `C` be the Cartan datum of a simple Lie algebra `𝔤` with Weyl group `W`, and let `q` be a root
of unity.  The simple objects of the modular category of the quantum group `U_q(𝔤)` are labelled
by dominant weights, and the entry of the `S`-matrix at two of them, `λ` and `μ`, is the quotient
`S_{λμ} = N(λ + ρ, μ + ρ) / N(ρ, ρ)` of two values of the alternating sum
`N(x, y) = ∑ w ∈ W, sgn(w) q ^ (2 (x, w y))`, as in the formula of Kac and Peterson for affine Lie
algebras.

* `Published.QuantumGroup.sMatrixNumerator`: the alternating sum `N(x, y)`.
-/

namespace Published.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The numerator `N(x, y) = ∑ w, sgn(w) q ^ (2 (x, w y))` of the `S`-matrix of a quantum group:
the alternating sum over the Weyl group of the values at `w y` of the character
`z ↦ q ^ (2 (x, z))` of the weight lattice.  The entry of the `S`-matrix at two dominant weights
`λ` and `μ` is `N(λ + ρ, μ + ρ) / N(ρ, ρ)`.

The form is the invariant form in which the short roots have square length `2`.  Its values on
weights are fractions with the determinant `D` of the Cartan matrix as denominator, so the formula
needs a `D`-th root `s` of `q`, and `q ^ (2 (x, z))` is `s` to the integer power `2 D (x, z)`.

See more: rowell-quantum-groups-unitary p.6
Convention: `q = s ^ D`, `D` the determinant of the Cartan matrix, a root that the source leaves open; `s` is any unit of a commutative ring; weights in fundamental weights; the form is the source's for a simple datum with a symmetrizer `1`, else that of the symmetrizers; default for an infinite Weyl group. -/
noncomputable def sMatrixNumerator {K : Type*} [CommRing K] (s : Kˣ) (x y : I → ℤ) : K :=
  ∑ᶠ w : C.weylGroup, ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) *
    ((s ^ (2 * C.scaledWeightForm x ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) y)) : Kˣ) : K)

end Published.QuantumGroup
