/-
The potential function of the Kashaev invariant of a knot, and that of the knot `6_1`.
-/
import Canon.Analysis.SpecialFunctions.Dilogarithm

/-!
# The potential function of the Kashaev invariant

The Kashaev invariant of a knot with few crossings is a sum over integers `r₁, …, rₘ`.  Its terms
are quotients of products of the numbers `(q)_ℓ = (1 - q) ⋯ (1 - q ^ ℓ)` and their complex
conjugates, where `q = exp (-2πi/k)` and every `ℓ` is an integral linear form in `r₁, …, rₘ`.  For
large `k` such a term grows like `exp (k V (r₁ / k, …, rₘ / k))`.  The function `V` is the
*potential function*: a sum of dilogarithms, one for each factor.

## Main definitions

* `Published.Kashaev.potential ℓ`: the potential function of a sum with the linear forms `ℓ`.
* `Published.Kashaev.sixOnePotential`: the potential function of the knot `6_1`.
-/

open Complex
open scoped Real

noncomputable section

namespace Published.Kashaev

variable {m : ℕ}

/-- The function `𝔏(z) = Li₂(exp(-2πiz)) / 2πi` on the strip `0 < Re z < 1`: the antiderivative of
`log (1 - exp (-2πiz))` with the value `-πi / 12` at `0`. -/
def circleDilog (z : ℂ) : ℂ :=
  dilog (exp (-(2 * π * I * z))) / (2 * π * I)

/-- The value `κ₁ z₁ + ⋯ + κₘ zₘ` of an integral linear form. -/
def linearForm (κ : Fin m → ℤ) (z : Fin m → ℂ) : ℂ :=
  ∑ u, κ u * z u

/-- The exponent `𝔏(λ) + πi / 12` of a factor `(q)_ℓ`, where `λ` is the value of `ℓ / k`. -/
def factorExponent (κ : Fin m → ℤ) (z : Fin m → ℂ) : ℂ :=
  circleDilog (linearForm κ z) + π * I / 12

/-- The exponent `-(𝔏(1 - λ) + πi / 12)` of a factor that is the complex conjugate of `(q)_ℓ`, where
`λ` is the value of `ℓ / k`. -/
def conjFactorExponent (κ : Fin m → ℤ) (z : Fin m → ℂ) : ℂ :=
  -(circleDilog (1 - linearForm κ z) + π * I / 12)

/-- The *potential function* of a sum of quotients of products of factors `(q)_ℓ` and their complex
conjugates.  The four lists contain the linear forms `ℓ` of the factors: of those in the numerator,
of the conjugates in the numerator, of those in the denominator, and of the conjugates in the
denominator.

See more: bettin-drappeau-modularity-value-distribution p.30
Convention: the arguments are complex numbers at which every linear form has real part between 0 and 1; elsewhere the same formula is read with the values of the dilogarithm on its cut. -/
def potential (ℓ : Fin 4 → List (Fin m → ℤ)) (z : Fin m → ℂ) : ℂ :=
  ((ℓ 0).map fun κ => factorExponent κ z).sum + ((ℓ 1).map fun κ => conjFactorExponent κ z).sum -
    ((ℓ 2).map fun κ => factorExponent κ z).sum - ((ℓ 3).map fun κ => conjFactorExponent κ z).sum

/-- The linear forms in the Kashaev invariant of the knot `6_1`. -/
def sixOneForms : Fin 4 → List (Fin 3 → ℤ) :=
  ![[], [![1, 1, 0], ![1, 1, 1]], [![1, 0, 0], ![1, 1, 0], ![1, 1, 1]],
    [![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]]

/-- The *potential function of the knot `6_1`*.

See more: bettin-drappeau-modularity-value-distribution p.30
See more: bettin-drappeau-modularity-value-distribution p.22
See more: garoufalidis-yoon-1-loop-equals p.7
Convention: in terms of the function `V(x₁, x₂, x₃)` of the last source the value at `z` is `V(x) / 2πi - πi / 6`, with `xⱼ = exp (2πi (z₁ + ⋯ + zⱼ))`. -/
def sixOnePotential (z : Fin 3 → ℂ) : ℂ :=
  potential sixOneForms z

end Published.Kashaev
