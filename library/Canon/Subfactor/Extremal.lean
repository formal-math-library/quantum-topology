import Canon.Subfactor.Factor
import Canon.Subfactor.Index
import Canon.Subfactor.ConditionalExpectation
import Canon.Subfactor.PimsnerPopa

/-!
# Irreducible and extremal subfactors

An inclusion `N ≤ M` of von Neumann algebras is irreducible when only the scalars of `M` commute
with `N`.

An inclusion `N ≤ M` of factors of type II₁ of finite index is extremal when the normalised
trace of the commutant of `N` and the trace of `M` agree on the relative commutant `N' ∩ M`. For
a finite Pimsner–Popa basis `b` of `M` over `N`, the first of these traces is computed inside
`M`: it sends `x` in `N' ∩ M` to the scalar `∑ i, b i * x * star (b i)` divided by the index
`∑ i, b i * star (b i)` (`Subfactor.TracesAgree`).

## Main definitions

* `Subfactor.IsIrreducible N M`: the inclusion `N ≤ M` is irreducible.
* `Subfactor.TracesAgree N M`: the two traces agree on `N' ∩ M`, for any pair of von Neumann
  algebras.
* `Subfactor.IsExtremal N M`: `N ≤ M` is an extremal inclusion of factors of type II₁ of finite
  index.
-/

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The inclusion `N ≤ M` is irreducible: every operator of `M` that commutes with `N` is a
scalar multiple of the identity, that is, the relative commutant `N' ∩ M` is trivial.

See more: jones-morrison-snyder-index-5 p.6
Convention: irreducibility of M as an N-M bimodule is stated in the equivalent standard form that the relative commutant of N in M consists of the scalars only; the bimodule endomorphisms of M are the multiplications by the elements of this relative commutant. -/
def IsIrreducible (N M : VonNeumannAlgebra H) : Prop :=
  N ≤ M ∧ ∀ x ∈ M, x ∈ N.commutant → ∃ c : ℂ, x = c • (1 : H →L[ℂ] H)

/-- The trace of `M` and the normalised trace of the commutant of `N` agree on `N' ∩ M`, in the
form computed inside `M`: for every trace `τ` of `M`, every conditional expectation `E` of `M`
onto `N` that preserves `τ` and every finite basis `b` of `M` for `E`, that is, every finite
family in `M` with `x = ∑ i, b i * E (star (b i) * x)` on `M`,
`∑ i, b i * x * star (b i) = τ x • ∑ i, b i * star (b i)` for every `x` in `M` that commutes
with `N`. It holds when there is no such basis. -/
def TracesAgree (N M : VonNeumannAlgebra H) : Prop :=
  ∀ (τ : (H →L[ℂ] H) → ℂ) (E : (H →L[ℂ] H) → (H →L[ℂ] H)) (n : ℕ)
    (b : Fin n → H →L[ℂ] H), M.IsTrace τ → IsConditionalExpectation N M τ E →
    IsQuasiBasis M E b →
    ∀ x ∈ M, x ∈ N.commutant → ∑ i, b i * x * star (b i) = τ x • ∑ i, b i * star (b i)

/-- The inclusion `N ≤ M` of factors of type II₁ of finite Jones index is extremal: the
normalised trace of the commutant of `N` and the trace of `M` agree on `N' ∩ M`. In terms of the
trace `τ` of `M`, the conditional expectation `E` of `M` onto `N` that preserves `τ` and a finite
Pimsner–Popa basis `b` of `M` for `E`, this says that
`∑ i, b i * x * star (b i) = τ x • ∑ i, b i * star (b i)` for every `x` in `M` that commutes
with `N`.

See more: jones-planar-algebras-i p.82
Convention: the trace of the commutant of N on the standard space of M is evaluated on the relative commutant by formula (4.1.5) of the source; the identity is asked for every finite basis, and one basis suffices. -/
def IsExtremal (N M : VonNeumannAlgebra H) : Prop :=
  N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ VonNeumannAlgebra.jonesIndex N M ≠ ⊤ ∧
    TracesAgree N M

end Subfactor
