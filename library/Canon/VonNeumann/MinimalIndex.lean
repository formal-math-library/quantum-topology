/-
The minimal index of an inclusion of factors.
-/
import Canon.Subfactor.PimsnerPopa

/-!
# The minimal index

For factors `N ⊆ M`, not assumed to have traces, the index of a normal conditional expectation of
`M` onto `N` depends on the expectation; the minimal index is its least value.

## Main definitions

* `VonNeumannAlgebra.minimalIndex`: the minimal index.
-/

open scoped ENNReal

noncomputable section

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The minimal index `[M : N]` of factors `N ⊆ M`: the infimum of Kosaki's index over the normal
conditional expectations of `M` onto `N`, with value `∞` when there is none or none has finite
index.

See more: bdh-conformal-nets-v p.6
See more: standard notion (Longo, Minimal index and braided subfactors; Kosaki, Extension of Jones index to arbitrary factors)
Convention: outside the source's domain, when `N` is not contained in `M`, one of them is not a factor or the space is zero, the value is `∞`. -/
def minimalIndex (N M : VonNeumannAlgebra H) : ℝ≥0∞ :=
  ⨅ (E : (H →L[ℂ] H) → (H →L[ℂ] H))
    (_ : Subfactor.IsExpectation N M E ∧ Subfactor.IsNormalOn M E), Subfactor.kosakiIndex N M E

end VonNeumannAlgebra
