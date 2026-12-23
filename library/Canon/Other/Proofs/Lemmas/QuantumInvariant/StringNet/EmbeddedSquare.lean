import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.QuantumInvariant.StringNet.Graph

/-!
# Embeddings of the unit square

Continuous injections of the square into a Hausdorff space are embeddings; so are, in every space,
those that extend to an injection of an open set into the interior of the surface, by invariance
of domain, and an embedding after a continuous injection of the square into itself.
-/

open Set Filter Topology

noncomputable section

namespace Canon.StringNet

universe s

variable {S : Type s} [TopologicalSpace S] {o : SurfaceOrientation S} {U : Set S} {h : ℂ → S}

theorem isCompact_unitSquare : IsCompact unitSquare :=
  isCompact_Icc.reProdIm isCompact_Icc

/-- In a Hausdorff space a continuous injection of the square is an embedding. -/
theorem isEmbedding_domRestrict [T2Space S] (hc : ContinuousOn h unitSquare)
    (hi : InjOn h unitSquare) : IsEmbedding (unitSquare.domRestrict h) :=
  have : CompactSpace unitSquare := isCompact_iff_compactSpace.1 isCompact_unitSquare
  ((continuousOn_iff_continuous_domRestrict.1 hc).isClosedEmbedding
    (injOn_iff_injective.1 hi)).isEmbedding

/-- An injection of the square into an open set of the plane, followed by a continuous injection of
that set into the interior of a surface, is an embedding. -/
theorem isEmbedding_comp_of_interior {V : Set ℂ} {c : ℂ → S} (hV : IsOpen V) (hc : ContinuousOn c V)
    (hi : InjOn c V) (hint : MapsTo c V (manifoldInterior 2 S)) {g : ℂ → ℂ}
    (hgc : ContinuousOn g unitSquare) (hgi : InjOn g unitSquare) (hg : MapsTo g unitSquare V) :
    IsEmbedding (unitSquare.domRestrict (c ∘ g)) := by
  have hopen : ∀ W ⊆ V, IsOpen W → IsOpen (c '' W) := by
    intro W hWV hW
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨e, he⟩ := hint (hWV hx)
    set d := e.trans Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph
    have hd : c x ∈ d.source := by simpa [d] using he
    set O := W ∩ c ⁻¹' d.source
    have hO : IsOpen O := (hc.mono hWV).isOpen_inter_preimage hW d.open_source
    have himg : IsOpen ((d ∘ c) '' O) := isOpen_image_of_continuousOn_injOn hO
      (d.continuousOn.comp (hc.mono fun z hz => hWV hz.1) fun z hz => hz.2)
      fun a ha b hb e => hi (hWV ha.1) (hWV hb.1) (d.injOn ha.2 hb.2 e)
    refine ⟨c '' O, image_mono inter_subset_left, ?_, mem_image_of_mem c ⟨hx, hd⟩⟩
    have : c '' O = d.symm '' ((d ∘ c) '' O) := by
      rw [← image_comp]
      exact image_congr fun z hz => (d.left_inv hz.2).symm
    rw [this]
    exact d.isOpen_image_symm_of_subset_target himg
      (by rintro _ ⟨z, hz, rfl⟩; exact d.map_source hz.2)
  have hemb : IsOpenEmbedding (V.domRestrict c) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap (continuousOn_iff_continuous_domRestrict.1 hc)
      (injOn_iff_injective.1 hi) fun W hW => by
        rw [domRestrict_eq, image_comp]
        exact hopen _ (Subtype.coe_image_subset _ _) (hV.isOpenMap_subtype_val W hW)
  exact hemb.isEmbedding.comp ((isEmbedding_domRestrict hgc hgi).codRestrict V fun z => hg z.2)

/-- An injection of the square into the source of a chart, followed by the chart, is an
embedding. -/
theorem isEmbedding_comp_chart (P : OpenPartialHomeomorph ℂ S) {g : ℂ → ℂ}
    (hgc : ContinuousOn g unitSquare) (hgi : InjOn g unitSquare)
    (hg : MapsTo g unitSquare P.source) : IsEmbedding (unitSquare.domRestrict (P ∘ g)) :=
  P.isOpenEmbedding_restrict.isEmbedding.comp
    ((isEmbedding_domRestrict hgc hgi).codRestrict P.source fun z => hg z.2)

/-- An embedded square after a continuous injection of the square into itself is an embedding. -/
theorem IsEmbeddedSquare.isEmbedding_comp (hh : IsEmbeddedSquare o U h) {φ : ℂ → ℂ}
    (hc : ContinuousOn φ unitSquare) (hi : InjOn φ unitSquare)
    (hm : MapsTo φ unitSquare unitSquare) : IsEmbedding (unitSquare.domRestrict (h ∘ φ)) :=
  hh.isEmbedding.comp ((isEmbedding_domRestrict hc hi).codRestrict unitSquare fun z => hm z.2)

end Canon.StringNet

end
