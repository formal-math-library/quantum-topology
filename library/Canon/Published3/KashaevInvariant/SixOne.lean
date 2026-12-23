import Canon.Algebra.BigOperators.QPochhammer
import Canon.Analysis.SpecialFunctions.Dilogarithm.Core
import Mathlib.Analysis.Complex.Basic

/-!
# Kashaev's invariant of the knot `6₁`

Kashaev computed his link invariant for the knot `6₁` as a finite sum over three indices.  Its
absolute value grows exponentially with the level, at the rate of the hyperbolic volume of the
complement of the knot.

## Main definition

* `Published3.KashaevInvariant.sixOne N`: the value of the invariant of level `N`.
-/

namespace Published3.KashaevInvariant

open Finset ComplexConjugate

/-- **Kashaev's invariant of the knot `6₁`**, of level `N`: the sum of the numbers
`|(ω)_m|² / ((ω)_k (ω)_l^*) · ω^((m - k - l)(m - k + 1))` over the indices `k`, `l`, `m` from `0` to
`N - 1` with `k + l ≤ m`.  Here `ω = exp (2πi / N)`, `(ω)_k = (1 - ω)(1 - ω²) ⋯ (1 - ω^k)`, and the
star is complex conjugation.

See more: kashaev-hyperbolic-volume-conjecture p.3 -/
noncomputable def sixOne (N : ℕ) : ℂ :=
  let ω := Complex.expPrimitiveRoot N
  ∑ m ∈ range N, ∑ k ∈ range (m + 1), ∑ l ∈ range (m - k + 1),
    ‖qPochhammerSelf ω m‖ ^ 2 / (qPochhammerSelf ω k * conj (qPochhammerSelf ω l)) *
      ω ^ ((m - k - l) * (m - k + 1))

end Published3.KashaevInvariant
