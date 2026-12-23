/-
The Hennings invariant of the small quantum group of sl₂ and the SO(3) invariant: proofs.
-/
import Canon.Bridge.Proofs.HenningsSmall.StepIdentity
import Canon.Bridge.Proofs.HenningsSmall.Theorems
import Canon.QuantumGroup.SmallSlTwoInvariant.Statements
import Canon.QuantumGroup.SmallSlTwoInvariant.Proofs.CardMulWRT

/-!
# The Hennings invariant of `u_ζ(sl₂)`: proofs

Both theorems follow from one identity: on a closed braid with linking matrix `B` on `n`
components a left integral `λ` has `ℓ ^ (-n) det B` times the value of `x ↦ λ(x (r^(-ℓ) - 1))`.

## Main results

* `QuantumGroup.SmallSlTwo.hennings_eq_card_mul_wrt_proved`
* `QuantumGroup.SmallSlTwo.hennings_eq_zero_of_infinite_homology_proved`
-/

noncomputable section

open scoped Manifold ContDiff

namespace QuantumGroup

namespace SmallSlTwo

/-- **The Hennings invariant of quantum `sl₂` vanishes when the first Betti number is positive.**

Route: the source cites Ohtsuki and Kerler for this case of Theorem 1. Here it is a corollary of
the identity `QuantumGroup.SmallSlTwo.isDetMultiple_step`: with infinite homology the linking
matrix of a presentation is singular (`Hennings.IsPresentation.det_eq_zero_of_infinite`), so the
evaluation of the integral is zero
(`QuantumGroup.SmallSlTwo.HasDetMultiple.isBottomTangleInvariant_iff_zero`). The uniqueness of
the ribbon element is `QuantumGroup.SmallSlTwo.ribbonElement_unique`. -/
theorem hennings_eq_zero_of_infinite_homology_proved (ℓ : ℕ) [Fact (Odd ℓ)] (hℓ : 1 < ℓ)
    (ζ : ℂˣ) [Fact (IsPrimitiveRoot (ζ : ℂ) ℓ)] :
    Module.Finite ℂ (SmallSlTwo ζ ℓ) ∧ Hopf.IsFactorizable ℂ (rMatrix ζ ℓ) ∧
      (∀ v : SmallSlTwo ζ ℓ,
        Hopf.IsRibbonElement ℂ (rMatrix ζ ℓ) v ↔ v = ribbonElement ζ ℓ) ∧
      (∃ lam : SmallSlTwo ζ ℓ →ₗ[ℂ] ℂ, Hopf.IsLeftIntegralOn ℂ lam ∧ lam ≠ 0) ∧
      ∀ lam : SmallSlTwo ζ ℓ →ₗ[ℂ] ℂ, Hopf.IsLeftIntegralOn ℂ lam → lam ≠ 0 →
        ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
          [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
          [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
          (o : Manifold.Orientation (𝓡∂ 3) M),
          Infinite ((AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of M)) →
            ∀ z : ℂ, Hennings.IsBottomTangleInvariant ℂ (rMatrix ζ ℓ) (ribbonElement ζ ℓ) lam M
              o z ↔ z = 0 :=
  (hasDetMultiple ℓ hℓ ζ).hennings_eq_zero_of_infinite_homology hℓ

end SmallSlTwo

end QuantumGroup

end
