/-
The polynomials `(q^(k+1); q)_(k+1) / (1 - q)` of the expansion of the unified
Witten–Reshetikhin–Turaev invariant.
-/
import Canon.Algebra.BigOperators.QPochhammerSymbol
import Mathlib.Algebra.Polynomial.Div

/-!
# The integrality factors of the unified Witten–Reshetikhin–Turaev invariant

Habiro expands the unified invariant of an integral homology sphere into coloured Jones
polynomials of an algebraically split link whose components are coloured by `P'_(k₁), …, P'_(kₘ)`.
The terms with `k = max kᵢ` are divisible by the product of the `k + 1` factors
`1 - q^(k+1), …, 1 - q^(2k+1)`, divided by `1 - q`.

## Main definition

* `Published2.UnifiedWRT.integralityFactor k`: the polynomial `(q^(k+1); q)_(k+1) / (1 - q)`.
-/

open Polynomial

namespace Published2.UnifiedWRT

/-- The polynomial **`(q^(k+1); q)_(k+1) / (1 - q)`** in `ℤ[q]`: the quotient of
`(1 - q^(k+1)) (1 - q^(k+2)) ⋯ (1 - q^(2k+1))` by `1 - q`.  In Habiro's expansion of the unified
Witten–Reshetikhin–Turaev invariant of an integral homology sphere it divides the terms with
largest colour `P'_k`.

See more: habiro-unified-wrt p.29
See more: habiro-unified-wrt p.54
Convention: the factors are `1 - q^i`, where the source has `q^i - 1`, which changes the sign by `(-1)^k`; the quotient by `1 - q` is minus the quotient by the monic polynomial `q - 1`, and the division leaves no remainder. -/
noncomputable def integralityFactor (k : ℕ) : ℤ[X] :=
  -(Ring.qPochhammer (X ^ (k + 1)) X (k + 1) /ₘ (X - C 1))

end Published2.UnifiedWRT
