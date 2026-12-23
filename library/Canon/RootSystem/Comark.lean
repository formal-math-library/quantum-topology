/-
The comarks of a Cartan datum and the dual Coxeter number as one more than their sum.
-/
import Canon.RootSystem.Highest
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Notation.Pi.Basic

/-!
# Comarks and the dual Coxeter number

Let `C` be a Cartan datum on a finite index type, with highest root `θ`.  Weights are given by
their coordinates `x i = ⟨x, α_i^∨⟩` in the fundamental weights, so the `i`-th fundamental weight
`ϖ_i` is the `i`-th coordinate vector, and `⟨ϖ_i, α_j^∨⟩` is `1` for `j = i` and `0` otherwise.
Hence the coefficient of the simple coroot `α_i^∨` in a coroot `β^∨` is `⟨ϖ_i, β^∨⟩`.

## Main definitions

* `CartanDatum.comark C i`: the comark `a_i^∨`, the coefficient of `α_i^∨` in the coroot `θ^∨`
  of the highest root.
* `CartanDatum.dualCoxeterNumberOfComarks C`: the dual Coxeter number `1 + ∑ i, a_i^∨`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The `i`-th comark `a_i^∨` of a Cartan datum: the coefficient of the simple coroot `α_i^∨`
in the expansion `θ^∨ = ∑ i, a_i^∨ α_i^∨` of the coroot of the highest root `θ`.  It is the
pairing `⟨ϖ_i, θ^∨⟩` of `θ^∨` with the `i`-th fundamental weight `ϖ_i`, which has the pairing
`1` with `α_i^∨` and `0` with the other simple coroots.  This pairing is never negative, and the
comark is a natural number. -/
noncomputable def comark (i : I) : ℕ :=
  (C.corootPairing C.highestRoot (Pi.single i 1)).toNat

/-- The dual Coxeter number `c = 1 + ∑ i, a_i^∨` of an indecomposable Cartan datum of finite
type, that of a simple complex Lie algebra or of a compact, simply connected, simple Lie group:
one more than the sum of the comarks `a_i^∨`, the coefficients of the simple coroots in the
coroot `θ^∨ = ∑ i, a_i^∨ α_i^∨` of the highest root `θ`.

See more: teleman-five-lectures-tft p.11
See more: teleman-five-lectures-tft p.11
Convention: the group enters through the Cartan datum of its complexified Lie algebra, an indecomposable datum of finite type, on which alone the number depends; the comark `a_i^∨` is read off as the pairing of `θ^∨` with the `i`-th fundamental weight, which is never negative and is recorded as a natural number; for a datum without a highest root (decomposable, or not of finite type) the comarks are `0` and the value is `1`. -/
noncomputable def dualCoxeterNumberOfComarks : ℕ :=
  1 + ∑ i, C.comark i

end CartanDatum

end QuantumGroup
