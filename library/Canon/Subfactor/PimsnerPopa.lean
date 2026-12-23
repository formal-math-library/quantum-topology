import Canon.Subfactor.ConditionalExpectation
import Canon.Subfactor.Factor
import Canon.Subfactor.Index
import Mathlib.Data.ENNReal.Basic

/-!
# Pimsner–Popa bases and the index of a conditional expectation

For factors `N ⊆ M` of type `II₁` of finite Jones index, a finite family `b` in `M` is a
Pimsner–Popa basis of `M` over `N` when `x = ∑ i, b i * E (star (b i) * x)` on `M`, where `E` is
the conditional expectation of `M` onto `N` that preserves the trace `τ` of `M`.  The same
expansion for an arbitrary map `E` on an arbitrary von Neumann algebra defines a quasi-basis.
The index of a conditional expectation `E` between factors is the scalar
`∑ i, b i * star (b i)` of a finite quasi-basis, and `⊤` when no basis of this kind exists: this
is Kosaki's index, computed from a finite basis, and for the trace-preserving expectation of a
subfactor of type `II₁` it is the Jones index.  The index is defined for factors on a nonzero
Hilbert space only: otherwise the sum of a basis need not be a scalar, or it is the scalar `0`,
and the value is `⊤` by default.

## Main definitions

* `Subfactor.IsPimsnerPopaBasis N M τ E b`
* `Subfactor.kosakiIndex N M E`
-/

open scoped ENNReal NNReal

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The finite family `b` of elements of `M` is a quasi-basis of `M` for the map `E`:
every `x` in `M` is recovered as `∑ i, b i * E (star (b i) * x)`. -/
def IsQuasiBasis (M : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H))
    {ι : Type*} [Fintype ι] (b : ι → H →L[ℂ] H) : Prop :=
  (∀ i, b i ∈ M) ∧ ∀ x ∈ M, ∑ i, b i * E (star (b i) * x) = x

/-- The finite family `b` of elements of `M` is a Pimsner–Popa basis of `M` over `N`, for
factors `N ⊆ M` of type `II₁` of finite Jones index, where `τ` is the trace of `M` and `E` the
conditional expectation of `M` onto `N` that preserves it: every `x` in `M` is recovered as
`∑ i, b i * E (star (b i) * x)`.

See more: jones-planar-algebras-i p.82
Convention: the basis is an indexed finite family, given by the expansion (4.1.4) in place of (4.1.1), so that no Jones projection is needed; `τ` and `E` name the trace of `M` and the conditional expectation of `M` onto `N` that preserves it, which the definition requires them to be. -/
def IsPimsnerPopaBasis (N M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ)
    (E : (H →L[ℂ] H) → (H →L[ℂ] H)) {ι : Type*} [Fintype ι] (b : ι → H →L[ℂ] H) : Prop :=
  N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ VonNeumannAlgebra.jonesIndex N M ≠ ⊤ ∧
    IsConditionalExpectation N M τ E ∧ IsQuasiBasis M E b

/-- The nonnegative real `r` such that some finite quasi-basis `b` of `M` for the map `E` has
`∑ i, b i * star (b i) = r • 1`, written as an infimum over all such `r`, with values in `[0, ∞]`;
it is `⊤` when there is no such quasi-basis. -/
noncomputable def quasiBasisIndex (M : VonNeumannAlgebra H)
    (E : (H →L[ℂ] H) → (H →L[ℂ] H)) : ℝ≥0∞ :=
  ⨅ (r : ℝ≥0) (_ : ∃ (n : ℕ) (b : Fin n → H →L[ℂ] H), IsQuasiBasis M E b ∧
    ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H)), (r : ℝ≥0∞)

/-- Kosaki's index of the conditional expectation `E` of the factor `M` onto the subfactor `N`,
computed from a finite basis: the real number `r` such that some finite quasi-basis `b` of `M`
for `E` has `∑ i, b i * star (b i) = r • 1`, and `⊤` when there is no such basis. All such `r`
agree, and the value is written as their infimum; it lies in `[1, ∞]`. For factors of type `II₁`
and the expectation that preserves the trace it is the Jones index. A factor acts on a nonzero
Hilbert space. Outside this domain, when the space is zero, when `N` or `M` is not a factor, or
when `E` does not restrict to an expectation of `M` onto `N`, the value is `⊤` by default.

See more: standard textbooks
Convention: Kosaki's index of an expectation `E` between factors on a nonzero space, from finite bases: the common scalar `≥ 1` of their sums `∑ b b*`, `⊤` if there is none; for II₁ factors and the trace-preserving `E` it is Jones's index; default `⊤` on the zero space, off factors, or if `E` is no expectation -/
noncomputable def kosakiIndex (N M : VonNeumannAlgebra H)
    (E : (H →L[ℂ] H) → (H →L[ℂ] H)) : ℝ≥0∞ :=
  ⨅ (_ : Nontrivial H ∧ N.IsFactorB ∧ M.IsFactorB ∧ IsExpectation N M E), quasiBasisIndex M E

end Subfactor
