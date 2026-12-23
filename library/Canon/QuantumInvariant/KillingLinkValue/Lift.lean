/-
Isomorphisms of the quantum group with the formal series over the enveloping algebra.
-/
import Canon.Hadic.FormalSeries
import Canon.QuantumGroup.Uh
import Mathlib.Algebra.Lie.Basis.Basic
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Analysis.Complex.Basic

/-!
# Lifts of the Chevalley generators

An isomorphism of the quantum group `U_h(g)` of a Lie algebra with Chevalley generators onto
`U(g)⟦h⟧`, through which a representation of `g` becomes a module of the quantum group.

## Main definition

* `QuantumInvariant.IsKillingLinkValue.IsLift b ψ`: the isomorphism `ψ` is the identity on the
  generators modulo `h`.
-/

open PowerSeries QuantumGroup

namespace QuantumInvariant.IsKillingLinkValue

/-- The isomorphism `ψ` of `U_h(g)` onto `U(g)⟦h⟧` carries the generators `E_j`, `F_j`, `H_j` to
the Chevalley generators `e_j`, `f_j`, `h_j` modulo `h`. -/
def IsLift {g : Type} [LieRing g] [LieAlgebra ℂ g] {I : Type} [Fintype I]
    {𝔥 : LieSubalgebra ℂ g} {C : CartanDatum I} {t : ℂ⟦X⟧}
    (b : LieAlgebra.Basis I 𝔥)
    (ψ : UhB ℂ C t ≃ₐ[ℂ⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g)) : Prop :=
  (∀ j, constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ (UhB.E ℂ C t j))) =
      UniversalEnvelopingAlgebra.ι ℂ (b.e j)) ∧
    (∀ j, constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ (UhB.F ℂ C t j))) =
      UniversalEnvelopingAlgebra.ι ℂ (b.f j)) ∧
    ∀ j, constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ (UhB.H ℂ C t j))) =
      UniversalEnvelopingAlgebra.ι ℂ (b.h j)

end QuantumInvariant.IsKillingLinkValue
