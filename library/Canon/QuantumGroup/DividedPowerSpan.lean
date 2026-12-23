/-
Lusztig's integral form of the algebra `f`, as a span of products of divided powers.
-/
import Canon.QuantumGroup.LusztigAlgebra
import Canon.QuantumGroup.DividedPower
import Canon.QuantumGroup.IntegralForm

/-!
# Lusztig's integral form as a span

For a Cartan datum `C` on `I`, possibly infinite, the negative half `U⁻` of the quantum group is
Lusztig's algebra `f` over `ℚ(q)`, with generators `θ_i`.  Its integral form `_A f` is the module
over `ℤ[q, q⁻¹]` spanned by all finite products of the divided powers
`θ_i^(a) = θ_i^a / [a]_i!`, the quantum factorial being taken at `q_i = q^(d_i)`,
`d_i = (i · i) / 2`.

## Main definition

* `QuantumGroup.LusztigAlgebraB.dividedPowerSpan C`: the integral form `_A f`, a submodule of `f`
  over `ℤ[q, q⁻¹]`.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

/-- Lusztig's integral form `_A f` of the negative half `U⁻ = f` of the quantum group of a Cartan
datum `C` on `I`: the `ℤ[q, q⁻¹]`-submodule of `f` spanned by all finite products
`θ_{i₁}^(a₁) ⋯ θ_{i_k}^(a_k)`, `k ≥ 0`, `i_r ∈ I`, `a_r ≥ 0`, of the quantum divided powers
`θ_i^(a) = θ_i^a / [a]_i!` of the generators, where `[a]_i!` is the quantum factorial at
`q_i = q^(d_i)`.  A word is given by the list of its pairs `(i_r, a_r)`.

See more: khovanov-lauda-i p.3
See more: khovanov-lauda-i p.37
Convention: `U⁻` is Lusztig's algebra `f` of the datum, the quotient of the free algebra on the `θ_i` by the radical of Lusztig's form, in which the quantum Serre relations hold; `q_i = q ^ d i` with `d i = (i · i) / 2`; `ℤ[q, q⁻¹]` is the subring `laurentSubalgebra ℤ ℚ` of `ℚ(q)`. -/
noncomputable def dividedPowerSpan {I : Type*} (C : CartanDatum I) :
    Submodule (laurentSubalgebra ℤ ℚ) (LusztigAlgebraB C) :=
  Submodule.span (laurentSubalgebra ℤ ℚ)
    {x | ∃ w : List (I × ℕ), x = (w.map fun p =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d p.1)
        (theta C p.1) p.2).prod}

end LusztigAlgebraB

end QuantumGroup
