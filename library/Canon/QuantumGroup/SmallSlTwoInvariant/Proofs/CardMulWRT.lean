import Canon.Bridge.Proofs.HenningsSmall.StepIdentity
import Canon.Bridge.Proofs.HenningsSmall.Theorems
import Canon.QuantumGroup.SmallSlTwoInvariant.Statements

/-!
# The proof of `QuantumGroup.SmallSlTwo.hennings_eq_card_mul_wrt_proved`

## Main results

* `QuantumGroup.SmallSlTwo.hennings_eq_card_mul_wrt_proved`
-/

noncomputable section

open scoped Manifold ContDiff

namespace QuantumGroup

namespace SmallSlTwo

/-- The identity on closed braids holds for every odd `ℓ > 1`. -/
theorem hasDetMultiple (ℓ : ℕ) [Fact (Odd ℓ)] (hℓ : 1 < ℓ) (ζ : ℂˣ)
    [Fact (IsPrimitiveRoot (ζ : ℂ) ℓ)] : HasDetMultiple ℓ ζ := fun _ hint =>
  have : NeZero ℓ := ⟨by omega⟩
  isDetMultiple_step ℓ ζ (by obtain ⟨a, rfl⟩ := (Fact.out : Odd ℓ); omega) hint

/-- **The Hennings invariant of `u_ζ(sl₂)` is `|H₁|` times the SO(3) invariant on rational
homology spheres.**

Route: not the proof of Chen, Kuppum and Srinivasan (Theorem 1.1 from Proposition 3.1, connected
sums with lens spaces, and Ohtsuki's vanishing), but one identity for all linking matrices.
Their key lemma, that a component with zero linking gives an element in the polynomials in the
Casimir element, is replaced by `HenningsSmall.Closed.exists_central_value`: a component that is
linked with no other one sees the image of a central element of the algebra `U_q/(E^ℓ, F^ℓ)` times
a power of `r`; Habiro's integrality theorem is not used, the element is found by cutting a braid
in which the diagonal parts are moved to the components. Kerler's basis of the centre is replaced
by Harish-Chandra coefficients (`HenningsSmall.exists_isHarishChandra`), and Habiro's centre of
the completed integral form by `HenningsSmall.topForm_truncToSmall_mul_aeval`: the integral
vanishes at the image of the centre of `U_q/(E^ℓ, F^ℓ)` times polynomials in the Casimir element.
Together they give the values of the integral and of the quantum trace at central elements times
powers of `r` (`QuantumGroup.SmallSlTwo.exists_integral_values`). That integrals and quantum traces
factor through the coinvariants, which is cited from Larson and Sweedler and from Habiro, is
`QuantumGroup.SmallSlTwo.isAdInvariant_of_isLeftIntegralOn` and
`QuantumGroup.SmallSlTwo.isAdInvariant_omegaTrace`. The reduction to algebraically split links by
Ohtsuki's diagonalisation with lens spaces, the non-vanishing of the invariants of lens spaces and
the multiplicativity under connected sums are replaced by slides and twists of braids inside the
determinant identity `HenningsSmall.DetSystem.det_identity`, giving
`QuantumGroup.SmallSlTwo.isDetMultiple_step`; the form `x ↦ λ(x (r^(-ℓ) - 1))` is turned into
`tr_q^ω` by the adjoint invariance of the universal invariant
(`Hennings.IsDetMultiple.isPresentedDetMultiple_of_central`). Invariance of both values is
`Hennings.isBottomTangleInvariant_iff_of_closed`, presentations by bottom tangles are
`Hennings.exists_isPresentation`, and `|det B| = |H₁|` is
`Hennings.IsPresentation.card_homology`. -/
theorem hennings_eq_card_mul_wrt_proved (ℓ : ℕ) [Fact (Odd ℓ)] (hℓ : 1 < ℓ) (ζ : ℂˣ)
    [Fact (IsPrimitiveRoot (ζ : ℂ) ℓ)] :
    Module.Finite ℂ (SmallSlTwo ζ ℓ) ∧ Module.finrank ℂ (SmallSlTwo ζ ℓ) = ℓ ^ 3 ∧
      Hopf.IsRibbonElement ℂ (rMatrix ζ ℓ) (ribbonElement ζ ℓ) ∧
      Hopf.IsFactorizable ℂ (rMatrix ζ ℓ) ∧
      (∃ lam : SmallSlTwo ζ ℓ →ₗ[ℂ] ℂ, Hopf.IsLeftIntegralOn ℂ lam ∧ lam ≠ 0) ∧
      ∀ lam : SmallSlTwo ζ ℓ →ₗ[ℂ] ℂ, Hopf.IsLeftIntegralOn ℂ lam → lam ≠ 0 →
        ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
          [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
          [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
          (o : Manifold.Orientation (𝓡∂ 3) M),
          Finite ((AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of M)) →
          ∃ ψ τ : ℂ,
            (∀ z : ℂ, Hennings.IsBottomTangleInvariant ℂ (rMatrix ζ ℓ) (ribbonElement ζ ℓ) lam M
              o z ↔ z = ψ) ∧
            (∀ z : ℂ, IsWRTValue ζ ℓ M o z ↔ z = τ) ∧
            ψ = Nat.card ((AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of M)) * τ :=
  (hasDetMultiple ℓ hℓ ζ).hennings_eq_card_mul_wrt hℓ

end SmallSlTwo

end QuantumGroup

end
