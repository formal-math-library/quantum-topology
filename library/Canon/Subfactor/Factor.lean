import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Factors, traces and factors of type II₁

Notions for concrete von Neumann algebras `M : VonNeumannAlgebra H` (Mathlib's double-commutant
structure on a complex Hilbert space `H`):

* `VonNeumannAlgebra.IsFactorB M`: the centre of `M` is the scalars;
* `VonNeumannAlgebra.IsTrace M τ`: `τ` is a normal faithful tracial state on `M`;
* `VonNeumannAlgebra.IsIIOneFactor M`: `M` is an infinite-dimensional factor with a trace.

An inclusion of von Neumann algebras on the same Hilbert space is Mathlib's `N ≤ M`; a subfactor
is such an inclusion of factors.
-/

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A von Neumann algebra `M` on `H` is a *factor* when its centre is trivial: every operator of
`M` that also lies in the commutant of `M` is a scalar multiple of the identity.

See more: muger-subfactors-categories-i p.51; banica-principles-operator-algebras p.225 -/
def IsFactorB (M : VonNeumannAlgebra H) : Prop :=
  ∀ z ∈ M, z ∈ M.commutant → ∃ c : ℂ, z = c • (1 : H →L[ℂ] H)

/-- `τ` is a *trace* (normal faithful tracial state) on the von Neumann algebra `M`: on `M` it is
a countable sum of vector functionals `x ↦ ∑ ⟪ξ n, x (ξ n)⟫` with `∑ ‖ξ n‖ ^ 2 < ∞` (so it is
linear, positive and normal there), it takes the value `1` at the identity, it satisfies
`τ (x * y) = τ (y * x)` on `M`, and `τ (star x * x) = 0` forces `x = 0` for `x` in `M`.

Convention: normality is spelled out as a countable sum of vector functionals; `τ` is a function on all bounded operators of which only the values on `M` are constrained.

See more: muger-subfactors-categories-i p.51 -/
def IsTrace (M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ) : Prop :=
  (∃ ξ : ℕ → H, Summable (fun n => ‖ξ n‖ ^ 2) ∧
      ∀ x ∈ M, τ x = ∑' n, inner ℂ (ξ n) (x (ξ n))) ∧
    τ 1 = 1 ∧ (∀ x ∈ M, ∀ y ∈ M, τ (x * y) = τ (y * x)) ∧
    ∀ x ∈ M, τ (star x * x) = 0 → x = 0

/-- A *factor of type II₁*: a factor that is infinite-dimensional as a complex vector space and
admits a trace in the sense of `IsTrace`.

See more: banica-principles-operator-algebras p.228; muger-subfactors-categories-i p.51; jones-planar-algebras-i p.1 -/
def IsIIOneFactor (M : VonNeumannAlgebra H) : Prop :=
  M.IsFactorB ∧ ¬ FiniteDimensional ℂ M.toStarSubalgebra ∧ ∃ τ, M.IsTrace τ

end VonNeumannAlgebra
