import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.ChainHomotopy
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.SimpleNormal
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.StatedDetermines
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.Independence
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.MullerColouring

/-!
# Müller's basis is independent

Every diagram of Müller's basis is isotopic to one in normal position; the trace of that has as
unit lead the exponent of its stated colouring, which determines the diagram up to isotopy.

## Main results

* `Canon.SurfaceGluing.exists_isIsotopic_isNormal_isMullerDiagram`
* `Canon.SurfaceGluing.linearIndepOn_map_signedMullerBasis_of_trace`
-/

noncomputable section

open Set Function Filter
open scoped TensorProduct Manifold Topology

namespace Canon

open Skein

variable {S : MarkedSurface}

namespace SurfaceGluing

open BasedQuantumTorus MulOpposite IdealTriangulation SideCoordinates

variable {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- A diagram of Müller's basis is isotopic to one in normal position. -/
theorem exists_isIsotopic_isNormal_isMullerDiagram (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π) {α : StatedTangle S.punctured} (hα : α.IsMullerDiagram) :
    ∃ (α' : StatedTangle S.punctured) (β : ∀ k, Tangle (G.piece k).punctured),
      α.IsIsotopic α' ∧ G.IsNormal Tp α'.toTangle β ∧ α'.IsMullerDiagram := by
  obtain ⟨hs, hpo, hplus, hsign⟩ := hα
  obtain ⟨Φ, hΦ, hΦ0, hΦb, -, H, hH, β, hβ⟩ := exists_family_isNormal htri hG hs
  have hv := (hs.1.map (Φ 1)).isVertical
  let α' : StatedTangle S.punctured := ⟨H.tangle hv, (α.map (Φ 1)).state⟩
  -- the moved diagram has the moved shadows
  have harc : ∀ i t, (α'.arc i t).proj.1 = ((α.toTangle.map (Φ 1)).arc i t).proj.1 :=
    fun _ _ => rfl
  have hloop : ∀ i t, (α'.loop i t).proj.1 = ((α.toTangle.map (Φ 1)).loop i t).proj.1 :=
    fun _ _ => rfl
  have hfix : ∀ q : α.End, (α'.endPoint q).proj.1 = (α.endPoint q).proj.1 := fun q => by
    refine (harc q.1 (endTime q.2)).trans ?_
    exact (hΦb _ ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1
      (α.isTangleBand.end_boundary q.1 q.2))).self_of_nhds 1
  have hheight : ∀ q : α.End, (α'.endPoint q).height = (α.endPoint q).height := fun q =>
    ((congrArg (fun z : FramedPoint S.punctured => z.proj.2)
      (H.pointAt_tangle hv ((Tangle.map α.toTangle (Φ 1)).endParam q))).trans
        (congrArg Prod.snd (proj_vertPoint _ _ _))).trans (hH q)
  have hhom : ∀ i, α.toTangle.AreHomotopicArcs i α'.toTangle i := fun i =>
    (Tangle.areHomotopicArcs_map (α := α.toTangle) hΦ hΦ0 i).trans
      (Tangle.areHomotopicArcs_of_mapsTo (hs.1.map (Φ 1)) hβ.isEmbeddedDiagram
        fun t ht => ⟨t, ht, harc i t⟩)
  have hpar : ∀ {i p}, α'.toTangle.IsParallelToCorner i p → α.toTangle.IsParallelToCorner i p :=
    fun {i p} h => h.of_areHomotopicArcs (hhom i)
  refine ⟨α', β, .trans _ _ _ (StatedTangle.isIsotopic_map_family hΦ hΦ0 α)
    (Tangle.Heights.isIsotopic (α.map (Φ 1)) H hv), hβ, ⟨hβ.isEmbeddedDiagram, fun i hi => ?_,
    fun i hi => ?_⟩, fun q q' h => ?_, fun i hi b => ?_, fun p => ?_⟩
  · obtain ⟨f, hf, he⟩ := hi
    exact hs.2.1 i (Tangle.IsTrivialLoop.of_map (ψ := Φ 1) (T := α.toTangle)
      ⟨f, hf, he.trans (congrArg range (funext fun t => hloop i t))⟩)
  · obtain ⟨K, hK, h0, h1, he, hav⟩ := hi
    refine hs.2.2 i (Tangle.IsTrivialArc.of_map (ψ := Φ 1) (T := α.toTangle)
      ⟨K, hK, fun t ht => (h0 t ht).trans (harc i t), h1,
        fun s hs' => ⟨(he s hs').1.trans (harc i 0), (he s hs').2.trans (harc i 1)⟩,
        fun q hq => ⟨fun j u e => (hav q hq).1 j u (e.trans (hloop j u).symm),
          fun j hj u hu e => (hav q hq).2 j hj u hu (e.trans (harc j u).symm)⟩⟩)
  · have h' : S.BoundaryPrecedes ((α.endPoint q).proj.1 : S.carrier)
        ((α.endPoint q').proj.1 : S.carrier) :=
      Eq.mp (congrArg₂ (fun x y : S.punctured => S.BoundaryPrecedes (x : S.carrier) (y : S.carrier))
        (hfix q) (hfix q')) h
    exact (hheight q).trans_lt ((hpo q q' h').trans_eq (hheight q').symm)
  · exact hplus i (fun p hp => hi p (hp.of_areHomotopicArcs (hhom i).symm)) b
  · obtain ⟨ε, hε⟩ := hsign p
    exact ⟨ε, fun i hi b => hε i (hpar hi) b⟩

variable {R : Type*} [CommRing R] {ω : Rˣ}
  {g : ∀ k, StatedSkeinAlgebra (G.piece k).puncturedOrientation ω⁻¹ →ₐ[R]
    ((Tp k).gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ}

/-- A linear map of the reduced algebra to the torus that is given by a state sum sends Müller's
basis to independent elements. -/
theorem linearIndepOn_map_signedMullerBasis_of_trace (hpiece : ∀ k, (G.piece k).IsIdealTriangle)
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
    (ψ : ReducedStatedSkeinAlgebra S ω⁻¹ →ₗ[R] T.gluing.ChekhovFockAlgebra ω)
    (hsum : ∀ (γ : StatedTangle S.punctured) (β : ∀ k, Tangle (G.piece k).punctured),
      G.IsPreimage γ.toTangle β →
        gluingMapPi ω T.gluing.skewAdjacency ω (fun k => (Tp k).gluing.skewAdjacency) π
            (ψ (ReducedStatedSkeinAlgebra.mk S ω⁻¹ γ)) =
          ∑ s ∈ G.compatibleStates γ β, PiTensorProduct.tprod R fun k =>
            unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨β k, s k⟩))) :
    LinearIndepOn R ψ (ReducedStatedSkeinAlgebra.signedMullerBasis S ω⁻¹) := by
  classical
  have hmove : ∀ α : StatedTangle S.punctured, α.IsMullerDiagram →
      ∃ (α' : StatedTangle S.punctured) (β : ∀ k, Tangle (G.piece k).punctured),
        α.IsIsotopic α' ∧ G.IsNormal Tp α'.toTangle β ∧ α'.IsMullerDiagram :=
    fun α hα => exists_isIsotopic_isNormal_isMullerDiagram hpiece hG hα
  choose N β hiso hn hN using hmove
  have hmk : ∀ α hα, ReducedStatedSkeinAlgebra.mk S ω⁻¹ α =
      ReducedStatedSkeinAlgebra.mk S ω⁻¹ (N α hα) := fun α hα =>
    congrArg (ReducedStatedSkeinAlgebra.quotientMap S ω⁻¹)
      (StatedSkeinAlgebra.mk_eq_of_isIsotopic (hiso α hα))
  refine ReducedStatedSkeinAlgebra.linearIndepOn_map_signedMullerBasis ψ
    (fun α => if h : α.IsMullerDiagram then
      T.signedCrossingCount (N α h).toTangle (N α h).negArcs else 0) (fun α hα => ?_)
    fun α α' hα hα' he => ?_
  · rw [dif_pos hα, hmk α hα]
    exact (hn α hα).hasUnitLead_of_isMullerDiagram hpiece hG hS hcorner hhom hplus
      (φ := ψ.comp (ReducedStatedSkeinAlgebra.quotientMap S ω⁻¹).toLinearMap) hsum (hN α hα)
  · rw [dif_pos hα, dif_pos hα'] at he
    obtain ⟨c, hc⟩ := (hn α hα).exists_isNormalWithColour hpiece hG
    obtain ⟨c', hc'⟩ := (hn α' hα').exists_isNormalWithColour hpiece hG
    obtain ⟨rfl, hneg⟩ := (hn α hα).negArcs_eq_of_signedCrossingCount_eq hpiece hG
      (fun hn hn' hc hc' P P' =>
        SideCoordinates.areHomotopicArcs_of_isChain hpiece hG hn hn' hc hc' P P')
      (hn α' hα') hc hc' (hN α hα) (hN α' hα') he
    rw [hmk α hα, hmk α' hα']
    refine congrArg (ReducedStatedSkeinAlgebra.quotientMap S ω⁻¹)
      (StatedSkeinAlgebra.mk_eq_of_isIsotopic ?_)
    exact (hn α hα).isIsotopic_stated_of_crossingCount_eq hpiece hG hS (hn α' hα') (hN α hα).2.1
      (hN α' hα').2.1 (funext fun e => hc.crossingCount_eq hc' e) fun i i' hi b b' => by
        rw [(hN α hα).state_eq (i, b), (hN α' hα').state_eq (i', b'), hneg i i' hi]

end SurfaceGluing

end Canon

end
