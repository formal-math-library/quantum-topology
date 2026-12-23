import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CurveAvoidance
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Smoothing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingPostcomp
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeMeridianLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeUnique
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.NumberedUnion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Pullback
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Avoid
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.IsotopyColours
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnConnected
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ClosedDrawing

/-!
# Existence of presentations

Every connected triple is read from space by surgery on a framed link: the manifold is surgery on
the sphere and the new cores are moved off the graph. A link and a graph off it are isotopic to
a drawing, so every connected triple has a presentation.

## Main results

* `Canon.ColouredTriple.exists_isReadBy_of_isSurgeryGluing`
* `Canon.ColouredTriple.exists_surgery_isReadBy`
* `Canon.SurgeryRibbonDiagram.exists_depicts`
* `Canon.SurgeryRibbonDiagram.exists_presents_of_isReadBy`
* `Canon.SurgeryRibbonDiagram.exists_presents`
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

/-- A surgery gluing onto the manifold of a triple, moved until the new cores and the point at
infinity miss the graph, reads the triple from space. -/
theorem ColouredTriple.exists_isReadBy_of_isSurgeryGluing (X : ColouredTriple r)
    {L : SpatialFramedLink} {τ : Fin L.numComponents → ℝ × ℂ → E3}
    {ψ₁ : SphereThree → X.manifold.carrier}
    {σ₁ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier}
    (g₁ : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ₁ σ₁) :
    ∃ (ψ : SphereThree → X.manifold.carrier)
      (σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier) (G : SpaceRibbonGraph r)
      (g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ ∧ X.IsReadBy L ψ G g := by
  -- the cores and the point at infinity are covered by curves
  let k : Fin L.numComponents ⊕ Unit → ℝ → X.manifold.carrier :=
    Sum.elim (fun i t => σ₁ i (t, 0)) fun _ _ => ψ₁ SphereThree.northPole
  have hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j) := by
    rintro (i | -)
    · exact fun t => ((g₁.solid_localDiffeomorph i (t, 0)).contMDiffAt).comp t
        ((contDiff_id.prodMk contDiff_const).contMDiff t)
    · exact contMDiff_const
  have hclosed : IsClosed (⋃ j, range (k j)) := by
    refine isClosed_iUnion_of_finite fun j => IsCompact.isClosed ?_
    rcases j with i | _
    · exact Periodic.compact_of_continuous (fun t => g₁.solid_periodic i t 0) one_ne_zero
        (hk (.inl i)).continuous
    · simp only [k, Sum.elim_inr, range_const]
      exact isCompact_singleton
  obtain ⟨h, hh, hd⟩ := X.graph.exists_isIsotopicToIdIn_disjoint_image hk hclosed subset_rfl
    isOpen_univ (subset_univ _)
  obtain ⟨D, rfl⟩ := hh.exists_diffeomorph
  have g₂ := g₁.postcomp_diffeomorph D.symm
    hh.isCompactlyIsotopicToId.isOrientationPreserving.symm_diffeomorph
  have hoff : ∀ j t, D.symm (k j t) ∉ X.graph.image := fun j t hm =>
    disjoint_left.1 hd ⟨_, hm, D.apply_symm_apply _⟩ (mem_iUnion.2 ⟨j, t, rfl⟩)
  obtain ⟨G, g, hR⟩ := ColouredTriple.exists_isReadBy_of_notMem (X := X) (L := L) g₂
    (fun i t => hoff (.inl i) t) (hoff (.inr ()) 0)
  exact ⟨_, _, G, g, g₂, hR⟩

/-- Every connected triple is read from space by a surgery on a framed link. -/
theorem ColouredTriple.exists_surgery_isReadBy (X : ColouredTriple r)
    (hc : ConnectedSpace X.manifold.carrier) :
    ∃ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → E3)
      (ψ : SphereThree → X.manifold.carrier)
      (σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier) (G : SpaceRibbonGraph r)
      (g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ ∧ X.IsReadBy L ψ G g := by
  obtain ⟨N, hN, hMN⟩ := exists_isSurgeryEquivalent_orientedSphereThree X.manifold
  obtain ⟨φ, hφ⟩ := hMN.exists_diffeomorph
  obtain ⟨K, T, ψ, σ, g₀, -⟩ :=
    hN.exists_isSurgeryGluing_avoiding (m := 0) (c := Fin.elim0) fun j => j.elim0
  have g₁ := g₀.postcomp_diffeomorph φ.symm hφ.symm_diffeomorph
  let L : SpatialFramedLink := ⟨K, Link.normalField T 1, g₀.tubes.isFraming_normalField⟩
  have hτ : L.toLink.HasTubeFramings T L.framingNumber := by
    have hf : K.HasTubeFramings T fun i =>
        linkingNumber (g₀.tubes.areDisjointLoops_longitude i i).symm :=
      ⟨g₀.tubes, fun i => ⟨(g₀.tubes.areDisjointLoops_longitude i i).symm, rfl⟩⟩
    exact (funext hf.framingNumber_eq).symm ▸ hf
  obtain ⟨ψ₂, σ₂, G, g, g₂, hR⟩ := X.exists_isReadBy_of_isSurgeryGluing (L := L) g₁
  exact ⟨L, T, ψ₂, σ₂, G, g, hτ, g₂, hR⟩

namespace SurgeryRibbonDiagram

/-- A framed link and a closed graph off it are depicted by some diagram. -/
theorem exists_depicts (L : SpatialFramedLink) (G : SpaceRibbonGraph r)
    (hdis : Disjoint L.toLink.image G.1.image) :
    ∃ (D : SurgeryRibbonDiagram r) (num : Fin L.numComponents ≃ Fin D.numSurgery),
      D.Depicts L num G.1 := by
  set G₀ := L.numberedUnion (id : Fin L.numComponents → Fin L.numComponents) G hdis
  obtain ⟨G', d, hiso, hd, -⟩ := Skein.RibbonTangle.exists_isIsotopic_isDrawing G₀
  obtain ⟨f, hf⟩ := hiso.exists_strand_equiv
  have hconn : ∀ j : Fin L.numComponents, IsConnected {p | ∃ u,
      ((Sum.inl j : Fin L.numComponents ⊕ UnrolledWeightModule r), p, u) ∈ d.drawnStrands} := by
    intro j
    refine Skein.RibbonLevel.isConnected_coloured_of_isDrawing hd _ ?_
    set e₀ : G₀.1.Strand := .inl (Fin.castAdd _ j)
    have hcol : ∀ e, G₀.1.strandColour e = Sum.inl j ↔ e = e₀ := by
      refine fun e => ⟨fun he => ?_, fun he => he ▸ Fin.append_left _ _ j⟩
      rcases e with k | k
      · revert he
        refine Fin.addCases (fun i he => ?_) (fun i he => ?_) k
        · exact congrArg (fun i => Sum.inl (Fin.castAdd _ i))
            (Sum.inl_injective ((Fin.append_left _ _ i).symm.trans he))
        · exact absurd ((Fin.append_right _ _ i).symm.trans he) (by rintro ⟨⟩)
      · obtain ⟨x, rfl⟩ :=
          (finSumFinEquiv : Fin 0 ⊕ Fin G.1.numEdges ≃ Fin (0 + G.1.numEdges)).surjective k
        replace he : Sum.elim (fun i : Fin 0 => i.elim0) (fun i => Sum.inr (G.1.edgeColour i))
            (finSumFinEquiv.symm (finSumFinEquiv x)) =
              (Sum.inl j : Fin L.numComponents ⊕ UnrolledWeightModule r) := he
        rw [Equiv.symm_apply_apply] at he
        rcases x with i | i
        exacts [i.elim0, absurd he Sum.inr_ne_inl]
    have hset : {p | ∃ e, G'.1.strandColour e = Sum.inl j ∧
        p ∈ G'.1.curve e '' G'.1.domain e} = G'.1.curve (f e₀) '' G'.1.domain (f e₀) := by
      ext p
      refine ⟨?_, fun hp => ⟨f e₀, (hf _).trans ((hcol _).2 rfl), hp⟩⟩
      rintro ⟨e, he, hp⟩
      obtain ⟨e, rfl⟩ := f.surjective e
      rwa [(hcol e).1 ((hf e).symm.trans he)] at hp
    rw [hset]
    refine IsConnected.image ?_ _ (Skein.RibbonTangle.contDiffOn_curve G'.1 _).continuousOn
    rcases f e₀ with e | e
    exacts [isConnected_univ, isConnected_Icc zero_le_one]
  let D : SurgeryRibbonDiagram r := ⟨L.numComponents, d, hconn⟩
  exact ⟨D, Equiv.refl _, G.2, G₀, G', L.isUnionGraph_numberedUnion D (Equiv.refl _) G hdis,
    hiso, hd⟩

/-- A diagram of a link and a graph by which a triple is read presents it. -/
theorem presents_of_isReadBy {X : ColouredTriple r} {L : SpatialFramedLink}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → X.manifold.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier} {G : SpaceRibbonGraph r}
    {g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {D : SurgeryRibbonDiagram r} {num : Fin L.numComponents ≃ Fin D.numSurgery}
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ) (hR : X.IsReadBy L ψ G g)
    (hD : D.Depicts L num G.1) : D.Presents X (g ∘ num.symm) L :=
  ⟨num, G.1, τ, ψ, σ, hD, hτ, hg, hR.carried, fun i γ γ' hγ h => by
    rw [comp_apply, num.symm_apply_apply]; exact hR.degree i γ γ' hγ h⟩

/-- A link and a graph by which a triple is read have a diagram presenting it. -/
theorem exists_presents_of_isReadBy {X : ColouredTriple r} {L : SpatialFramedLink}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → X.manifold.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier} {G : SpaceRibbonGraph r}
    {g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ) (hR : X.IsReadBy L ψ G g) :
    ∃ (D : SurgeryRibbonDiagram r) (num : Fin L.numComponents ≃ Fin D.numSurgery),
      D.Presents X (g ∘ num.symm) L :=
  let ⟨D, num, hD⟩ := exists_depicts L G hR.disjoint
  ⟨D, num, presents_of_isReadBy hτ hg hR hD⟩

/-- Every connected triple has a presentation. -/
theorem exists_presents (X : ColouredTriple r) (hc : ConnectedSpace X.manifold.carrier) :
    ∃ (D : SurgeryRibbonDiagram r) (g : Fin D.numSurgery → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (L : SpatialFramedLink), D.Presents X g L := by
  obtain ⟨L, τ, ψ, σ, G, g, hτ, hg, hR⟩ := X.exists_surgery_isReadBy hc
  obtain ⟨D, num, h⟩ := exists_presents_of_isReadBy hτ hg hR
  exact ⟨D, _, L, h⟩

end SurgeryRibbonDiagram

end Canon

end
