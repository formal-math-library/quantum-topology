import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.Proper
import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.EndHeights
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Reheight
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.NormalPlus
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.PlusPiece

/-!
# The leading term of the trace of a normal diagram

With homogeneous triangle maps that have the corner values, the state sum of a normal diagram with
all signs positive has as unit lead its numbers of crossings with the edges: exchanging the heights
of two ends only changes classes by powers of the parameter.

## Main results

* `Canon.IdealTriangulation.exists_isUnit_value_plus`
* `Canon.SurfaceGluing.IsNormal.hasUnitLead_of_hasCornerValues`
-/

noncomputable section

open scoped TensorProduct Manifold

namespace Canon

open Skein BasedQuantumTorus MulOpposite

namespace IdealTriangulation

variable {R : Type*} [CommRing R] {ω : Rˣ}

/-- A map of an ideal triangle with the corner values sends an embedded diagram with no loop and
no returning arc, with all signs positive, to a unit times the monomial of its numbers of ends. -/
theorem exists_isUnit_value_plus {P : MarkedSurface} (hP : P.IsIdealTriangle)
    (T : IdealTriangulation P)
    (g : StatedSkeinAlgebra P.puncturedOrientation ω⁻¹ →ₐ[R] (T.gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ)
    (hg : T.HasCornerValues ω fun α =>
      unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ α)))
    (γ : Tangle P.punctured) (hγ : γ.IsEmbeddedDiagram) (hloop : γ.numLoops = 0)
    (hne : ∀ i, T.endEdge γ (i, false) ≠ T.endEdge γ (i, true)) :
    ∃ c : R, IsUnit c ∧
      unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ ⟨γ, fun _ => 1⟩)) =
        c • monomial ω T.gluing.skewAdjacency (signSum (T.endEdge γ) fun _ => 1) := by
  obtain ⟨z, hz⟩ := exists_value_const_eq_zpow_smul_monomial hP T ω g hg γ hγ hloop hne
    fun u hu p q hpq hlt hgap hu' => by
      have := P.secondCountableTopology_carrier
      have : LocallyCompactSpace P.punctured := P.punctured.isOpen.locallyCompactSpace
      obtain ⟨z, hz⟩ := StatedTangle.exists_zpow_mk_withEndHeights_swap_of_eq (R := R)
        (o := P.puncturedOrientation) (A := ω⁻¹)
        (⟨γ, fun _ => 1⟩ : StatedTangle _) hγ hu hpq hlt hgap hu' rfl
      exact ⟨-z, by rw [zpow_neg, ← inv_zpow]; exact hz⟩
  exact ⟨_, Units.isUnit _, hz⟩

end IdealTriangulation

namespace SurfaceGluing

open IdealTriangulation

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  {R : Type*} [CommRing R] {ω : Rˣ}
  {g : ∀ k, StatedSkeinAlgebra (G.piece k).puncturedOrientation ω⁻¹ →ₐ[R]
    ((Tp k).gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ}

/-- The state sum of a normal diagram with all signs positive has the crossing numbers as unit
lead, if the triangle maps have the corner values and are homogeneous. -/
theorem IsNormal.hasUnitLead_of_hasCornerValues (hpiece : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π)
    (hcorner : ∀ k, (Tp k).HasCornerValues ω fun α =>
      unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ α)))
    (hhom : ∀ k (γ : StatedTangle (G.piece k).punctured), ∃ c : R,
      unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ γ)) =
        c • monomial ω (Tp k).gluing.skewAdjacency
          (signSum ((Tp k).endEdge γ.toTangle) γ.state))
    {α : StatedTangle S.punctured} (hα : α.IsPlus) {β : ∀ k, Tangle (G.piece k).punctured}
    (hn : G.IsNormal Tp α.toTangle β) {x : T.gluing.ChekhovFockAlgebra ω}
    (hx : gluingMapPi ω T.gluing.skewAdjacency ω (fun k => (Tp k).gluing.skewAdjacency) π x =
      ∑ s ∈ G.compatibleStates α β, PiTensorProduct.tprod R fun k =>
        unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨β k, s k⟩))) :
    HasUnitLead x fun i => (T.crossingCount α.toTangle i : ℤ) := by
  have hβd : ∀ j, (β j).IsEmbeddedDiagram :=
    SurfaceGluing.IsPreimage.isEmbeddedDiagram hn.isPreimage hn.isEmbeddedDiagram
  exact hn.hasUnitLead (g := g) hpiece hG hhom hα (fun j => exists_isUnit_value_plus (hpiece j)
    (Tp j) (g j) (hcorner j) (β j) (hβd j) (hn.numLoops_eq j) (hn.endEdge_ne j)) hx

end SurfaceGluing

end Canon

end
