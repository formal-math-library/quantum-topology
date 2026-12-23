/-
The right side of the Pieri rule of the genus two Macdonald polynomials.
-/
import Canon.DAHA.GenusTwo.Macdonald

/-!
# The Pieri sum of a family indexed by triples

## Main definitions

* `Published3.genusTwoPieriSum u w Ψ j₁ j₂ j₃`: the sum of the values of `Ψ` at the four neighbours
  `(j₁ ± 1, j₂ ± 1, j₃)` with the Pieri coefficients, for a family `Ψ` in any vector space.
-/

namespace Published3

open GenusTwoDAHA

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The **right side of the genus two Pieri rule**, which is the action of the operator of the loop
`B₁₂` of a surface of genus two on a family `Ψ` of vectors indexed by triples of integers.  At the
triple `(j₁, j₂, j₃)` it is the sum over `a, b ∈ {1, -1}` of the Pieri coefficient
`C_{a,b}(j₁, j₂, j₃)` times `Ψ (j₁ + a) (j₂ + b) j₃`, where `q^{1/4} = u` and `t^{1/4} = w`.

See more: cooke-samuelson-genus-two-skein p.22
See more: arthamonov-shakirov-genus-two-generalization p.2
Convention: `Ψ` is any family of vectors of any space; the operators of the loops `B₁₃` and `B₂₃` are this one for the family with its indices permuted; the coefficient is that of the first source. -/
noncomputable def genusTwoPieriSum (u w : Kˣ) (Ψ : ℤ → ℤ → ℤ → V) (j₁ j₂ j₃ : ℤ) : V :=
  ∑ a ∈ ({1, -1} : Finset ℤ), ∑ b ∈ ({1, -1} : Finset ℤ),
    pieriCoefficient u w a b j₁ j₂ j₃ • Ψ (j₁ + a) (j₂ + b) j₃

end Published3
