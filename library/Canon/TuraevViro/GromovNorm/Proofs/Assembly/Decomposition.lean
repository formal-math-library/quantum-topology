/-
The decomposition used by the growth bound, from torus decompositions and hyperbolisation.
-/
import Canon.Bridge.Proofs.TorusTheorem.ToralPiece
import Canon.Lemmas.Manifold3.BoundaryComponent
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Manifold3.GromovNorm.Proofs.Additivity.Tori
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Assembly
import Canon.Manifold3.TorusDecomposition.Proofs.ProductLeftOut
import Canon.TuraevViro.GromovNorm.Proofs.Assembly.Irreducible

/-!
# The decomposition of irreducible manifolds bounded by tori

A torus decomposition cuts an irreducible manifold bounded by tori into pieces that are Seifert
fibred or atoroidal. An atoroidal piece is the solid torus, a toral piece to which hyperbolisation
applies, or the closed manifold itself, so the decomposition is of the kind that the growth bound
uses.

## Main results

* `TuraevViro.Assembly.decompositionExists_of_inputs`: the decomposition from its inputs.
-/

noncomputable section

open Set Topology TopManifold
open scoped Manifold ContDiff
open NormalSurfaces.TorusUniqueness (IsToralPiece cutSet)

namespace TuraevViro.Assembly

variable {M : Type} [TopologicalSpace M]

/-- The components of the boundary of a manifold bounded by tori are tori. -/
theorem IsToralManifold.nonempty_homeomorph_component (h : IsToralManifold M) {x : M}
    (hx : x ∈ TopManifold.boundary 3 M) :
    Nonempty (↥(connectedComponentIn (TopManifold.boundary 3 M) x) ≃ₜ Circle × Circle) := by
  obtain ⟨k, ⟨φ⟩⟩ := h.tori
  have := h.t2Space
  let τ : Circle × Circle → M := fun q => (φ.symm ((φ ⟨x, hx⟩).1, q) : M)
  have hτ : IsEmbedding τ :=
    IsEmbedding.subtypeVal.comp (φ.symm.isEmbedding.comp (isEmbedding_prodMkRight _))
  obtain ⟨y, -, hy⟩ := Manifold3.exists_eq_component_of_torus hτ.continuous hτ.injective
    (range_subset_iff.2 fun q => (φ.symm _).2)
  have hxy : x ∈ connectedComponentIn (TopManifold.boundary 3 M) y :=
    hy.subset ⟨(φ ⟨x, hx⟩).2, congrArg Subtype.val (φ.symm_apply_apply ⟨x, hx⟩)⟩
  exact ⟨((Homeomorph.setCongr (connectedComponentIn_eq hxy).symm).trans
    (Homeomorph.setCongr hy.symm)).trans hτ.toHomeomorph.symm⟩

/-- **The decomposition of irreducible manifolds bounded by tori**, from the existence of torus
decompositions, the atoroidal toral pieces and the atoroidal closed manifolds. -/
theorem decompositionExists_of_inputs
    (hjsj : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N]
      [ConnectedSpace N], Manifold.IsOrientableB (𝓡∂ 3) N → Manifold3.IsIrreducible N →
      (∀ x ∈ (𝓡∂ 3).boundary N,
        Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary N) x) ≃ₜ Circle × Circle)) →
      ∃ 𝒯 : Set (Set N), Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯)
    (hpiece : ∀ (P : Type) [TopologicalSpace P], IsToralPiece P →
      Manifold3.IsOrientableManifold P → Manifold3.IsAtoroidal P →
      Nonempty (Manifold3.SeifertFibration P) ∨
        ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 P)ᶜ, S.volume ≠ ⊤)
    (hclosed : ∀ (N : Type) [TopologicalSpace N], IsToralManifold N → ConnectedSpace N →
      TopManifold.boundary 3 N = ∅ → Manifold3.IsIrreducible N → Manifold3.IsAtoroidal N →
      Nonempty (Manifold3.SeifertFibration N) ∨
        ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 N)ᶜ, S.volume ≠ ⊤) :
    DecompositionExists := by
  intro M _ h _ hirr
  have := h.compactSpace
  have := h.t2Space
  have := h.manifold.1
  obtain ⟨cs, hcs⟩ := Manifold3.exists_smoothStructure_halfSpace h.manifold
  let := cs
  have : IsManifold (𝓡∂ 3) ∞ M := hcs
  have : IsManifold (𝓡∂ 3) 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨μ⟩ := h.oriented
  have hM := isOrientableB_of_rOrientation μ
  have hbd : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle) := by
    rw [← TopManifold.boundary_eq_modelBoundary]
    exact fun x hx => h.nonempty_homeomorph_component hx
  obtain ⟨𝒯, hT⟩ := hjsj M hM hirr hbd
  obtain ⟨k, hk, htor⟩ := Manifold3.Additivity.exists_tori_data hT
  obtain ⟨hfin, hd, hinc, N, hN, hkind⟩ := id hT
  refine ⟨⋃₀ 𝒯, N, k, hk, htor, hN, fun x hx => (hkind x hx).elim Or.inl fun ha => ?_⟩
  rcases 𝒯.eq_empty_or_nonempty with rfl | hne
  · -- nothing is cut: the piece is the manifold
    have hall : connectedComponentIn N x = univ := by
      obtain ⟨c, -, -, -, rfl⟩ := hN
      rw [show (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ = univ by
          rw [compl_univ_iff, image_eq_empty, eq_empty_iff_forall_notMem]
          rintro ⟨⟨z, hz⟩, t⟩
          simp at hz,
        connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    let e : ↥(connectedComponentIn N x) ≃ₜ M :=
      (Homeomorph.setCongr hall).trans (Homeomorph.Set.univ M)
    have hP := h.of_homeomorph e.symm
    have : ConnectedSpace ↥(connectedComponentIn N x) :=
      isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hx)
    rcases (TopManifold.boundary 3 ↥(connectedComponentIn N x)).eq_empty_or_nonempty with hb | hb
    · refine hclosed _ hP inferInstance hb ?_ ha
      exact Manifold3.IsIrreducible.of_isOpenEmbedding_of_isClosed_range hirr e.isOpenEmbedding
        (by simp [e.surjective.range_eq])
    have hor := Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM
    have hirr' : Canon.IsIrreducible M := hirr.toOther (.ofOther hor.1)
    have hbd' := hbd
    rw [← Canon.manifoldBoundary_eq_boundary] at hbd'
    rcases NormalSurfaces.TorusUniqueness.isPi1Injective_manifoldBoundary_or_solidTorus hirr'
        hbd' with hinj | ⟨⟨f⟩⟩
    · have hne' : (Canon.manifoldBoundary 3 M).Nonempty := by
        obtain ⟨y, hy⟩ := hb
        exact ⟨e y, h.manifold.boundary_eq_other ▸
          (mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding y).2 hy⟩
      exact hpiece _ (TorusTheorem.isToralPiece_of_homeomorph
        (⟨inferInstance, inferInstance, hor, hirr', hne', hbd', hinj⟩ : IsToralPiece M) e.symm)
        ((Manifold3.IsOrientableManifold.of_isOrientable hM).of_homeomorph e.symm) ha
    · exact Or.inl ⟨Manifold3.nonempty_seifertFibration_solidTorus.some.map
        ((Homeomorph.prodComm _ _).trans (f.symm.trans e.symm))⟩
  · obtain ⟨c, hc, h0, -, rfl⟩ := hN
    have hinc' := fun S (hS : S ∈ 𝒯) =>
      NormalSurfaces.TorusFamily.isIncompressibleTorus_of_mem hT hS
    have hint : range c ⊆ (𝓡∂ 3).interior M := range_subset_iff.2 fun p => by
      rw [← ModelWithCorners.compl_boundary, ← Canon.manifoldBoundary_eq_boundary]
      exact fun hp => hp (NormalSurfaces.TorusUniqueness.collar_mem_interior hfin hd hinc' hc p)
    exact hpiece _ (NormalSurfaces.TorusUniqueness.piece_of_collar hM hirr hbd hT hne hc h0
        hint hx).1
      (NormalSurfaces.TorusUniqueness.manifold3IsOrientable_piece_tori hM hfin hd hinc' hc hx) ha

end TuraevViro.Assembly

end
