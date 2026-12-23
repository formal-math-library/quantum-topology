import Canon.Other.Proofs.Lemmas.QuantumInvariant.Hennings.ManifoldInvariance
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.Surgery.Presentation
import Canon.Other.Proofs.QuantumInvariant.Hennings.BasePointEvaluation
import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold

/-!
# The Hennings invariant of closed oriented three-manifolds: proof
-/

noncomputable section

open scoped TensorProduct

namespace Canon

/-- The normalised Hennings evaluation is one number for all presentations of a closed connected
oriented three-manifold.

Route: that of Hennings and of Kauffman and Radford, through Kirby's theorem. A band slide is
moved to a crossing of a closed braid, where the integral law turns the block cable into the word
(`SpatialFramedLink.IsBandSlide.adInvariantEvaluation_eq`); a blow-up multiplies the evaluation
by the value of a kinked circle, which the normalisation removes
(`SpatialFramedLink.IsKirbyEquivalent.henningsEvaluation_eq_of_slide`). The right integral enters
through `IsRightIntegral.isHenningsIntegral_reverse`. -/
theorem hennings_invariant_proved {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v)
    (lam : H →ₗ[k] k) (hlam : IsRightIntegral lam) (_hne : lam ≠ 0)
    (hv₀ : lam v * lam ((hv.isUnit.unit⁻¹ : Hˣ) : H) ≠ 0) :
    let Z : SpatialFramedLink → k → k := fun L t =>
      lam v ^ (-(L.sigmaPos : ℤ)) * lam ((hv.isUnit.unit⁻¹ : Hˣ) : H) ^ (-(L.sigmaNeg : ℤ)) * t
    ∀ M : ClosedOrientedManifold 3, ConnectedSpace M.carrier →
      (∃ L : SpatialFramedLink, M.IsPresentedBy L) ∧
      (∀ L : SpatialFramedLink, M.IsPresentedBy L →
        ∃ t, IsHenningsAlgorithmValue hv lam L t) ∧
      ∀ (L L' : SpatialFramedLink) (t t' : k), M.IsPresentedBy L → M.IsPresentedBy L' →
        IsHenningsAlgorithmValue hv lam L t → IsHenningsAlgorithmValue hv lam L' t' →
          Z L t = Z L' t' := by
  exact hlam.henningsAlgorithm_invariant hv hv₀

end Canon

end
