import Canon.Other.Proofs.Lemmas.Skein.Spin.SpinExistence
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.RealValues
import Canon.Other.Proofs.Manifold.ProductOrientation
import Canon.Other.Proofs.TQFT.Circle

/-!
# The spin input of the closed surface theorem from a sign at `S × S¹`

A flip sign of framed links of `S × S¹` that trivial circles keep, which exists, gives at every
vector of the surface a flip sign of the thickening with a spin structure, hence twisted trace
identifications at `A = 1` for every spin structure.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable (S : ClosedOrientedManifold 2) [ConnectedSpace S.carrier]

/-- At every vector of a connected closed oriented surface, a flip sign of the thickening that
trivial circles keep and a spin structure with minus its values on flat simple curves. -/
theorem closedSurface_spinInput (v₀ : NonzeroTangent (𝓡 2) S.carrier) :
    ∃ (ε : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (S.carrier × openUnitInterval) → ℤˣ)
      (σ₀ : SpinStructure v₀),
      Skein.IsFlipSign (Skein.thickeningOrientation S.orientation) ε ∧
      (∀ L L', Skein.IsTrivialCircleExtension (Skein.thickeningOrientation S.orientation) L L' →
        ε L' = ε L) ∧
      ∀ (γ : SimpleClosedCurve (𝓡 2) S.carrier)
        (g : FundamentalGroup (NonzeroTangent (𝓡 2) S.carrier) v₀),
        LoopRepresents γ.velocityLift g → ε γ.flatLift = -σ₀.sign g := by
  have : LocallyPathConnectedSpace S.carrier := locallyPathConnectedSpace_of_modelWithCorners (𝓡 2)
  have : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have : PathConnectedSpace Circle := Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  obtain ⟨η, hη, hcirc⟩ :=
    Skein.exists_isFlipSign (S.orientation.prod TQFT.circleOrientation) (by simp)
  obtain ⟨ε, hε, hc, σ₀, hσ⟩ :=
    Skein.exists_flipSign_spinStructure (by simp) S.orientation v₀ hη hcirc
  exact ⟨ε, σ₀, hε, hc, hσ⟩

end Canon

end
