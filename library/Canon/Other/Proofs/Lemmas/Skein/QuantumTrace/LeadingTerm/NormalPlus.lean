import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.UnitLead
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Basic
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.Homogeneous

/-!
# The leading term of a normal diagram with positive signs

The trace of a diagram in normal position with all signs positive has as unit lead its numbers of
crossings with the edges, whatever the heights of its crossings with the cuts.

## Main results

* `Canon.SurfaceGluing.IsNormal.hasUnitLead`
-/

noncomputable section

open scoped TensorProduct Manifold

namespace Canon.SurfaceGluing

open Skein BasedQuantumTorus MulOpposite IdealTriangulation

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  {R : Type*} [CommRing R] {ω : Rˣ}
  {g : ∀ k, StatedSkeinAlgebra (G.piece k).puncturedOrientation ω⁻¹ →ₐ[R]
    ((Tp k).gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ}

/-- The state sum of a normal diagram with all signs positive has the crossing numbers as unit
lead, if the triangle maps send every stated tangle to a multiple of the monomial of its sums of
signs, and this diagram with positive signs to unit multiples. -/
theorem IsNormal.hasUnitLead (hpiece : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π)
    (hhom : ∀ k (γ : StatedTangle (G.piece k).punctured), ∃ c : R,
      unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ γ)) =
        c • monomial ω (Tp k).gluing.skewAdjacency
          (signSum ((Tp k).endEdge γ.toTangle) γ.state))
    {α : StatedTangle S.punctured} (hα : α.IsPlus) {β : ∀ k, Tangle (G.piece k).punctured}
    (hn : G.IsNormal Tp α.toTangle β)
    (hunit : ∀ k, ∃ c : R, IsUnit c ∧
      unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨β k, fun _ => 1⟩)) =
        c • monomial ω (Tp k).gluing.skewAdjacency (signSum ((Tp k).endEdge (β k)) fun _ => 1))
    {x : T.gluing.ChekhovFockAlgebra ω}
    (hx : gluingMapPi ω T.gluing.skewAdjacency ω (fun k => (Tp k).gluing.skewAdjacency) π x =
      ∑ s ∈ G.compatibleStates α β, PiTensorProduct.tprod R fun k =>
        unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨β k, s k⟩))) :
    HasUnitLead x fun i => (T.crossingCount α.toTangle i : ℤ) :=
  IdealTriangulation.isUnit_repr_and_le_of_stateSum T ω G Tp π hG.2.1 hα β
    (fun k γ => unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ γ))) hx
    (fun k => (Tp k).endEdge (β k)) _
    (fun k e => congrArg Nat.cast
      (hn.crossingCount_eq_card (fun k e => (Tp k).isBoundary_of_isIdealTriangle (hpiece k) e)
        hG k e))
    (fun k s => hhom k ⟨β k, s⟩) hunit

end Canon.SurfaceGluing
