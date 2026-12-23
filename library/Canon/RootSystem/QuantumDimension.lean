/-
The quantum dimension of a simple highest weight module of a quantum group.
-/
import Canon.QuantumInvariant.WeightForm
import Canon.RootSystem.Alcove
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The quantum dimension of a simple module of highest weight

Let `C` be the Cartan datum of a simple Lie algebra `𝔤`, with the invariant form in which the
short roots have square length `2`, and let `λ` be a dominant weight of the weight lattice.  The
quantum dimension of the simple module `L(λ)` of highest weight `λ` of the quantum group
`U_q(𝔤)` over the field `ℚ(v)` is the rational function
`∏_{α > 0} (v^{(λ + ρ, α)} - v^{-(λ + ρ, α)}) / (v^{(ρ, α)} - v^{-(ρ, α)})`,
the product over the positive roots, where `ρ` is half the sum of the positive roots.

As in `Canon.RootSystem.Basic`, a weight is the integer vector of its coordinates in the
fundamental weights and a root is the integer vector of its coefficients on the simple roots;
the scalar product of a root `α` with a weight `x` is then `∑ i, α i * d i * x i`, an integer.

## Main definition

* `QuantumGroup.CartanDatum.quantumDimension`: the quantum dimension of `L(λ)`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

open Classical in
/-- The quantum dimension `dim_q L(λ)` of the simple module of highest weight `λ` of the quantum
group `U_q(𝔤)` over `ℚ(v)`, for the simple Lie algebra `𝔤` with Cartan datum `C` and a dominant
weight `λ` of the weight lattice: the rational function
`∏_{α > 0} (v^{(λ + ρ, α)} - v^{-(λ + ρ, α)}) / (v^{(ρ, α)} - v^{-(ρ, α)})` of the variable `v`.
The product runs over the positive roots, `ρ` is half the sum of the positive roots, and `(·, ·)`
is the invariant scalar product in which the short roots have square length `2`.

See more: garoufalidis-le-q-holonomic p.32
See more: garoufalidis-le-q-holonomic p.31
Convention: a weight is the vector of its integer coordinates in the fundamental weights, a root that of its coefficients on the simple roots, so `(x, α) = ∑ i, α i * d i * x i`; the value is `0` unless the datum is simple with its short roots of square length `2` and the weight is dominant. -/
noncomputable def quantumDimension (l : I → ℤ) : RatFunc ℚ :=
  if C.IsSimple ∧ C.IsDominant l then
    ∏ᶠ α ∈ C.positiveRoots,
      (RatFunc.X ^ C.form α (l + C.rho) - RatFunc.X ^ (-C.form α (l + C.rho))) /
        (RatFunc.X ^ C.form α C.rho - RatFunc.X ^ (-C.form α C.rho))
  else 0

end CartanDatum

end QuantumGroup
