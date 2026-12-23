import Canon.Analysis.SpecialFunctions.Dilogarithm.Core

/-!
# The potential function of a q-hypergeometric sum

The Kashaev invariant of a knot is a sum at the root of unity `q = exp (2πi / N)` whose terms are
powers of `q` times quotients of products `(q)_m = (1 - q) (1 - q²) ⋯ (1 - q ^ m)`. The term at
`n = N t` grows like `exp (N V(t))` as `N` goes to infinity. The critical points of the potential
function `V` govern the asymptotic expansion of the sum.

## Main definitions

* `Published3.sumPotential ε ℓ Q`: the potential function `V`.
-/

namespace Published3

open Real in
/-- The **potential function** of a `q`-hypergeometric sum. At `q = exp (2πi / N)` and `n = N t` the
terms of the sum are the products of `exp (2πi N Q(t))`, a power of `q`, and of the powers with the
exponents `ε j` of the products `(q)_m = (1 - q) ⋯ (1 - q ^ m)`, where `m` is `N` times `ℓ j t`. The
potential function is the sum of `2πi Q(t)` and of the numbers `ε j (Li₂(1) - Li₂(exp (2πi ℓ j t)))
/ (2πi)`, where `Li₂` is the dilogarithm and `Li₂(1) = π² / 6`.

See more: bettin-drappeau-modularity-value-distribution p.30
Convention: the source takes the conjugate of `q` and no factor `Q`, and its `ℓ j` are affine forms; here `Q` and the `ℓ j` are any functions, in the applications a quadratic polynomial and affine forms, and `Li₂` is the principal branch. -/
noncomputable def sumPotential {ι κ : Type*} [Fintype κ] (ε : κ → ℤ) (ℓ : κ → (ι → ℂ) → ℂ)
    (Q : (ι → ℂ) → ℂ) (t : ι → ℂ) : ℂ :=
  2 * π * Complex.I * Q t + ∑ j, ε j *
    (π ^ 2 / 6 - Complex.dilog (Complex.exp (2 * π * Complex.I * ℓ j t))) / (2 * π * Complex.I)

end Published3
