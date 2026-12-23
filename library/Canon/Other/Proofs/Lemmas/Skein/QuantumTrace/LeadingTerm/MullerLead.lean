import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.EndHeights
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinning.EdgeChart
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.CornerParallelTurns
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.SignedLead
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.TurnForced
import Canon.Other.Proofs.Skein.Stated.Reduced

/-!
# The leading term of a diagram of Müller's basis

In normal position a diagram of Müller's basis has as unit lead of its trace the numbers of its
crossings with the edges, the arcs with negative signs, which are parallel to corner arcs, counted
negatively.

## Main results

* `Canon.SurfaceGluing.IsNormal.hasUnitLead_of_isMullerDiagram`
-/

noncomputable section

open Set Function
open scoped TensorProduct Manifold

namespace Canon

open Skein

variable {S : MarkedSurface}

/-- The arcs with the sign `-` at their first end. -/
def Skein.StatedTangle.negArcs (α : StatedTangle S.punctured) (i : Fin α.numArcs) : Bool :=
  decide (α.state (i, false) = -1)

namespace Skein.StatedTangle.IsMullerDiagram

variable {α : StatedTangle S.punctured}

/-- In a diagram of Müller's basis both ends of an arc have one sign. -/
lemma state_eq (hα : α.IsMullerDiagram) (p : α.End) :
    α.state p = if α.negArcs p.1 then -1 else 1 := by
  obtain ⟨i, b⟩ := p
  have h : α.state (i, b) = α.state (i, false) := by
    by_cases hi : ∃ q, α.toTangle.IsParallelToCorner i q
    · obtain ⟨q, hq⟩ := hi
      obtain ⟨ε, hε⟩ := hα.2.2.2 q
      rw [hε i hq, hε i hq]
    · rw [hα.2.2.1 i (not_exists.1 hi), hα.2.2.1 i (not_exists.1 hi)]
  rw [h]
  rcases Int.units_eq_one_or (α.state (i, false)) with e | e <;> simp [negArcs, e]

/-- A negative arc of a diagram of Müller's basis is parallel to a corner arc. -/
lemma exists_isParallelToCorner (hα : α.IsMullerDiagram) {i : Fin α.numArcs}
    (hi : α.negArcs i = true) : ∃ p, α.toTangle.IsParallelToCorner i p := by
  by_contra h
  simp [negArcs, hα.2.2.1 i (not_exists.1 h) false] at hi

end Skein.StatedTangle.IsMullerDiagram

namespace SurfaceGluing

open BasedQuantumTorus MulOpposite IdealTriangulation

variable {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  {R : Type*} [CommRing R] {ω : Rˣ}
  {g : ∀ k, StatedSkeinAlgebra (G.piece k).puncturedOrientation ω⁻¹ →ₐ[R]
    ((Tp k).gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ}

/-- A diagram of Müller's basis in normal position has as unit lead of its trace the numbers of
crossings, those of its negative arcs counted negatively. -/
theorem IsNormal.hasUnitLead_of_isMullerDiagram (hpiece : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π)
    (hS : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x)
    (hcorner : ∀ k, (Tp k).HasCornerValues ω fun α =>
      unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ α)))
    (hhom : ∀ k (γ : StatedTangle (G.piece k).punctured), ∃ c : R,
      unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ γ)) =
        c • monomial ω (Tp k).gluing.skewAdjacency
          (signSum ((Tp k).endEdge γ.toTangle) γ.state))
    (hplus : ∀ k (γ : Tangle (G.piece k).punctured), γ.IsEmbeddedDiagram → γ.numLoops = 0 →
      (∀ i, (Tp k).endEdge γ (i, false) ≠ (Tp k).endEdge γ (i, true)) → ∃ c : R, IsUnit c ∧
        unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨γ, fun _ => 1⟩)) =
          c • monomial ω (Tp k).gluing.skewAdjacency (signSum ((Tp k).endEdge γ) fun _ => 1))
    {φ : StatedSkeinAlgebra S.puncturedOrientation ω⁻¹ →ₗ[R] T.gluing.ChekhovFockAlgebra ω}
    (hsum : ∀ (γ : StatedTangle S.punctured) (β : ∀ k, Tangle (G.piece k).punctured),
      G.IsPreimage γ.toTangle β →
        gluingMapPi ω T.gluing.skewAdjacency ω (fun k => (Tp k).gluing.skewAdjacency) π
            (φ (StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ γ)) =
          ∑ s ∈ G.compatibleStates γ β, PiTensorProduct.tprod R fun k =>
            unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨β k, s k⟩)))
    {α : StatedTangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured}
    (hn : G.IsNormal Tp α.toTangle β) (hα : α.IsMullerDiagram) :
    HasUnitLead (φ (StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ α))
      (T.signedCrossingCount α.toTangle α.negArcs) := by
  have := S.secondCountableTopology_carrier
  have : LocallyCompactSpace S.punctured := S.punctured.isOpen.locallyCompactSpace
  set hT := hn.isEmbeddedDiagram
  refine hn.hasUnitLead_signed hpiece hG hcorner hhom hplus hsum α.negArcs hα.state_eq
    (fun u hu p q hpq hlt hgap hh hraised hu' => ?_) fun β₁ hn₁ b hb k p hp => ?_
  · have hsp : α.state p = -1 := by rw [hα.state_eq p, hraised]; rfl
    rcases Int.units_eq_one_or (α.state q) with hq | hq
    · have hs := (Tangle.sameBoundaryEdge_iff_endComponent_eq p q).2 hpq
      have hne : (α.endPoint p).proj.1 ≠ (α.endPoint q).proj.1 := fun e =>
        hh.ne (congrArg (fun z : S.punctured × ℝ => z.2) (hT.injOn_fst
          ⟨_, α.endPoint_mem_support p, rfl⟩ ⟨_, α.endPoint_mem_support q, rfl⟩ e))
      have hprec := (boundaryPrecedes_or hs hne).resolve_right fun h => (hα.2.1 q p h).asymm hh
      exact StatedTangle.exists_mk_withEndHeights_swap_of_boundaryPrecedes α hT hu hpq hlt hgap hu'
        (hS _ (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1
          (α.isTangleBand.end_boundary p.1 p.2))) hprec hsp hq
    · exact α.exists_mk_withEndHeights_swap_of_eq hT hu hpq hlt hgap hu' (hsp.trans hq.symm)
  · obtain ⟨i, hi, t, ht, e⟩ := hp
    have hproj : ∀ s, ((hT.raisedTangle α.negArcs).arc i s).proj.1 = (α.arc i s).proj.1 := fun s =>
      (congrArg Prod.fst (hT.proj_arc_raisedTangle α.negArcs i s) :)
    obtain ⟨x, ε, ε', γ, j, hcor, r, H, hH, h₀, h₁, hb'⟩ := hα.exists_isParallelToCorner hi
    refine hn₁.isForcedMinus_of_turn (α := ⟨hT.raisedTangle α.negArcs, α.state⟩) (i := i) hpiece
      (fun c => (hα.state_eq (i, c)).trans (by rw [hi]; rfl))
      (hn₁.exists_turns_of_isParallelToCorner (i := i) (p := x) hpiece hG
        ⟨ε, ε', γ, j, hcor, r, H, hH,
          fun s hs => (h₀ s hs).trans (hproj s).symm, h₁, hb'⟩) b hb k p ⟨t, ht, ?_⟩
    exact (hproj t).trans e

end SurfaceGluing

end Canon
