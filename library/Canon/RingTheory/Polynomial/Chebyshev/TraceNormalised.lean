import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Chebyshev polynomials of the first kind with `T₀ = 2`

Skein theory and the theory of `SL₂`-characters use the Chebyshev polynomials of the first kind
in the normalisation `T₀ = 2`, `T₁ = X`, `T_n = X T_{n-1} - T_{n-2}`, for which
`T_k (X + X⁻¹) = X ^ k + X ^ (-k)`. Mathlib calls this family `Polynomial.Chebyshev.C`
(the Vieta–Lucas polynomials); this file names its integral form.

## Main definition

* `Polynomial.Chebyshev.traceT k`: the polynomial `T_k` in `ℤ[X]`, for every integer `k`.
-/

namespace Polynomial.Chebyshev

/-- The Chebyshev polynomial of the first kind of index `k : ℤ`, with integer coefficients, in
the normalisation `T₀ = 2` and `T₁ = X`. It is Mathlib's `Polynomial.Chebyshev.C` over `ℤ`,
which obeys the recurrence `C (n + 2) = X * C (n + 1) - C n` at every integer `n`, so that
negative indices are reached by running the recurrence backwards.

See more: bonahon-wong-representations-I p.7
See more: frohman-kb-structure p.6
See more: bonahon-wong-representations-I p.2 -/
noncomputable def traceT (k : ℤ) : ℤ[X] :=
  C ℤ k

end Polynomial.Chebyshev
