/-
Normalised integrals, Frobenius–Schur indicators and invariant forms of representations of
Hopf algebras.
-/
import Canon.Hopf.Integral
import Canon.Hopf.Representation
import Canon.Lemmas.Hopf.Maschke
import Canon.RingTheory.HopfAlgebra.SweedlerPower
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Trace

/-!
# Frobenius–Schur indicators of semisimple Hopf algebras

A bialgebra `H` over a field that is semisimple as a ring has exactly one two-sided integral
`Λ` with `ε Λ = 1`; for the group algebra of a finite group it is the average of the group
elements. The `m`-th Frobenius–Schur indicator of a representation with character `χ` is
`χ (Λ₍₁₎ ⋯ Λ₍ₘ₎)`.

* `Hopf.normalizedIntegral k H`: the integral `Λ`; its laws and uniqueness are proved in
  `Canon.RingTheory.HopfAlgebra.FrobeniusSchur.Basic`.
* `Hopf.frobeniusSchurIndicator m ρ`: the indicator.
* `Hopf.IsInvariantForm ρ β`: the bilinear form `β` is invariant under the representation `ρ`.
-/

open Coalgebra
open scoped TensorProduct

namespace Hopf

section NormalizedIntegral

variable (k H : Type*) [Field k] [Ring H] [Bialgebra k H] [IsSemisimpleRing H]

/-- A bialgebra over a field that is semisimple as a ring has a two-sided integral of
counit `1`. -/
theorem exists_normalizedIntegral :
    ∃ Λ : H, IsLeftIntegral k Λ ∧ IsRightIntegral k Λ ∧ counit (R := k) Λ = 1 :=
  exists_integral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H)

/-- The *normalised integral* of a bialgebra over a field that is semisimple as a ring: the
element `Λ` with `h * Λ = ε h • Λ = Λ * h` for every `h` and `ε Λ = 1`. It is the only left or
right integral of counit `1`; for a group algebra it is the average of the group elements.

See more: linchenko-montgomery-frobenius-schur-theorem-hopf p.2 -/
noncomputable def normalizedIntegral : H :=
  (exists_normalizedIntegral k H).choose

end NormalizedIntegral

section Indicator

variable {k H V : Type*} [Field k] [Ring H] [Bialgebra k H] [IsSemisimpleRing H]
  [AddCommGroup V] [Module k V]

/-- The `m`-th *Frobenius–Schur indicator* `ν_m(V) = χ (Λ₍₁₎ Λ₍₂₎ ⋯ Λ₍ₘ₎)` of a representation
`ρ` on `V` of a semisimple Hopf algebra: `Λ` is the normalised integral and `χ h` is the trace
of `ρ h`. For `m = 2` it is the Schur indicator.

See more: linchenko-montgomery-frobenius-schur-theorem-hopf p.2
Convention: any bialgebra over a field that is semisimple as a ring; `ν_0(V)` is the dimension of `V` in `k`; a trace on a space of infinite dimension is `0`. -/
noncomputable def frobeniusSchurIndicator (m : ℕ) (ρ : H →ₐ[k] Module.End k V) : k :=
  LinearMap.trace k V (ρ (sweedlerPower k H m (normalizedIntegral k H)))

end Indicator

section InvariantForm

variable {R A V : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [AddCommMonoid V] [Module R V]

/-- A bilinear form `β` on a representation `ρ` of a bialgebra is *invariant* when
`∑ β (ρ h₍₁₎ v) (ρ h₍₂₎ w) = ε h * β v w` for all `h`, `v` and `w`: the linear form
`v ⊗ w ↦ β v w` takes the action of `h` on `V ⊗ V` to multiplication by `ε h`.

See more: linchenko-montgomery-frobenius-schur-theorem-hopf p.2
Convention: read in the pair `(v, w)` throughout; the displayed formula of the source mixes two names for the second vector. -/
def IsInvariantForm (ρ : A →ₐ[R] Module.End R V) (β : V →ₗ[R] V →ₗ[R] R) : Prop :=
  ∀ (h : A) (v w : V),
    TensorProduct.lift β (tensorRep ρ ρ h (v ⊗ₜ[R] w)) = counit (R := R) h * β v w

end InvariantForm

end Hopf
