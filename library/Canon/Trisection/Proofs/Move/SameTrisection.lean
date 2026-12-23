/-
Two diagrams of one trisection.
-/
import Canon.Surface.Basic.Witnesses.Genus
import Canon.Trisection.Proofs.Loose.Code
import Canon.Trisection.Proofs.Move.DiagramTrisection
import Canon.Trisection.Proofs.Move.LocalSurfaceMap
import Canon.Trisection.Proofs.Move.SystemDiagram

/-!
# Two diagrams of one trisection

A diffeomorphism of manifolds of two diagrams which carries the pieces to the pieces restricts
to one of the surfaces, which preserves their orientations.  So the diagrams are
joined by the moves which keep the genus.

## Main results

* `HandleCalculus.exists_surfaceDiffeomorph`.
* `HandleCalculus.eqvGen_of_pieces`.
-/

open Set Function Metric Filter Topology Module Canon Relation
open Trisection
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {T T' : Trisection.Diagram} {X X' : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × E2 → X.carrier} {piece : Fin 3 → Set X.carrier}
  {Φ' : T'.surface.carrier × E2 → X'.carrier}
  {piece' : Fin 3 → Set X'.carrier} {ψ : X.carrier ≃ₘ⟮𝓡 4, 𝓡 4⟯ X'.carrier}

section Tubes

variable (h : IsDiagramTube T X Φ piece) (h' : IsDiagramTube T' X' Φ' piece')
  (hψ : ∀ c, ψ '' piece c = piece' c)
include h h' hψ

/-- The diffeomorphism carries the surface into the surface. -/
theorem exists_eq_apply_zero (x : T.surface.carrier) : ∃ y, ψ (Φ (x, 0)) = Φ' (y, 0) := by
  have hm : ψ (Φ (x, 0)) ∈ piece' 0 ∩ piece' 1 ∩ piece' 2 := by
    obtain ⟨⟨h0, h1⟩, h2⟩ := h.inter_eq.ge ⟨(x, 0), ⟨mem_univ _, rfl⟩, rfl⟩
    exact ⟨⟨hψ 0 ▸ mem_image_of_mem ψ h0, hψ 1 ▸ mem_image_of_mem ψ h1⟩,
      hψ 2 ▸ mem_image_of_mem ψ h2⟩
  obtain ⟨⟨y, w⟩, ⟨-, rfl : w = 0⟩, hy⟩ := h'.inter_eq.le hm
  exact ⟨y, hy.symm⟩

/-- A diffeomorphism carrying the pieces to the pieces gives one of the surfaces. -/
theorem exists_surfaceDiffeomorph (hor : X.orientation.Preserves X'.orientation ψ) :
    ∃ α : T.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier,
      T.surface.orientation.Preserves T'.surface.orientation α ∧
        ∀ x, ψ (Φ (x, 0)) = Φ' (α x, 0) := by
  have hψ' : ∀ c, ψ.symm '' piece' c = piece c := fun c => by
    rw [← hψ c, image_image]
    simp
  choose a ha using exists_eq_apply_zero h h' hψ
  choose b hb using exists_eq_apply_zero (ψ := ψ.symm) h' h hψ'
  have hab : ∀ y, a (b y) = y := fun y => by
    refine (congrArg Prod.fst (h'.isOpenEmbedding.injective (a₁ := (a (b y), 0)) (a₂ := (y, 0)) ?_))
    rw [← ha, ← hb, ψ.apply_symm_apply]
  have hba : ∀ x, b (a x) = x := fun x => by
    refine (congrArg Prod.fst (h.isOpenEmbedding.injective (a₁ := (b (a x), 0)) (a₂ := (x, 0)) ?_))
    rw [← hb, ← ha, ψ.symm_apply_apply]
  let α : T.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier :=
    ⟨⟨a, b, hba, hab⟩,
      fun x => contMDiffAt_surfaceMap h.isSectorTube h'.isSectorTube (ψ.isLocalDiffeomorph _)
        (Eventually.of_forall ha),
      fun y => contMDiffAt_surfaceMap h'.isSectorTube h.isSectorTube (ψ.symm.isLocalDiffeomorph _)
        (Eventually.of_forall hb)⟩
  exact ⟨α, fun x => preservesAt_surfaceMap h.isSectorTube h'.isSectorTube
    (ψ.isLocalDiffeomorph _) (Eventually.of_forall ha) h.preserves h'.preserves (hor _)
    (Eventually.of_forall fun p c hp => hψ c ▸ mem_image_of_mem ψ hp), ha⟩

end Tubes

/-- **Two diagrams of one trisection** are joined by diffeomorphisms, isotopies and slides. -/
theorem eqvGen_of_pieces (h : IsDiagramTube T X Φ piece) (h' : IsDiagramTube T' X' Φ' piece')
    (hor : X.orientation.Preserves X'.orientation ψ) (hψ : ∀ c, ψ '' piece c = piece' c) :
    EqvGen IsSameGenusMove T T' := by
  obtain ⟨α, hαo, hα⟩ := exists_surfaceDiffeomorph h h' hψ hor
  have := h.compactSpace_surface
  have hT := h.isTrisection
  have hgen : T'.genus = T.genus := by
    obtain ⟨e⟩ := h.exists_surface_homeomorph
    obtain ⟨e'⟩ := h'.exists_surface_homeomorph
    obtain ⟨u⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard T.genus
    obtain ⟨u'⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard T'.genus
    exact Surface.eq_of_homeomorph_standard
      ((e'.trans u').symm.trans (α.symm.toHomeomorph.trans (e.trans u)))
  -- the curves of the second diagram on the first surface
  have hy : ∀ c, ∃ y : CutVertex T.genus T.surface.carrier, ∀ i,
      y.curve (Fin.cast hgen i) = (Standard.colourCurve T' c i).mapDiffeomorph α.symm := by
    intro c
    obtain ⟨x, hx⟩ := exists_cutVertex_colour T' c
    have hcast : ∀ {m : ℕ} (hm : m = T.genus) (v : CutVertex m T.surface.carrier),
        ∃ u : CutVertex T.genus T.surface.carrier, ∀ i, u.curve (Fin.cast hm i) = v.curve i := by
      rintro m rfl v
      exact ⟨v, fun i => rfl⟩
    obtain ⟨u, hu⟩ := hcast hgen (x.map α.symm)
    exact ⟨u, fun i => (hu i).trans (by rw [← hx]; rfl)⟩
  choose y hy using hy
  have hsurj : ∀ j : Fin T.genus, ∃ i, Fin.cast hgen i = j := (finCongr hgen).surjective
  have hrange : ∀ c i, ((y c).curve (Fin.cast hgen i)).range =
      α.symm '' range (T'.curve c i) := fun c i => by
    rw [hy, SimpleClosedCurve.range_mapDiffeomorph, Standard.colourCurve,
      SimpleClosedCurve.range_ofCircle]
  have hdisc : ∀ c j, HasFaceDisc piece Φ c ((y c).curve j) := by
    intro c j
    obtain ⟨i, rfl⟩ := hsurj j
    obtain ⟨F, hF, hFr, hFb, hFa⟩ := h'.disc c i
    have hmem : ∀ d (p : X'.carrier), ψ.symm p ∈ piece d ↔ p ∈ piece' d := fun d p => by
      rw [← hψ d]
      exact ⟨fun hp => ⟨_, hp, ψ.apply_symm_apply p⟩,
        fun ⟨q, hq, e⟩ => by rw [← e, ψ.symm_apply_apply]; exact hq⟩
    refine BoundsFaceDisc.hasFaceDisc (a := fun u => α.symm (T'.curve c i u))
      ⟨ψ.symm ∘ F, ψ.symm.toHomeomorph.isEmbedding.comp hF,
        range_subset_iff.2 fun z => ⟨(hmem _ _).2 (hFr (mem_range_self z)).1,
          (hmem _ _).2 (hFr (mem_range_self z)).2⟩,
        fun z => (hmem _ _).trans (hFb z), fun z u e => ?_⟩ fun t => ?_
    · show ψ.symm (F z) = _
      rw [hFa z u e]
      refine ψ.injective ?_
      show ψ _ = ψ _
      rw [ψ.apply_symm_apply, hα, α.apply_symm_apply]
    · rw [hy]
      rfl
  have htr : ∀ c c', c ≠ c' → ∀ i j, ((y c).curve i).IsTransverse ((y c').curve j) := by
    intro c c' hne i j
    obtain ⟨i, rfl⟩ := hsurj i
    obtain ⟨j, rfl⟩ := hsurj j
    rw [hy, hy]
    exact SimpleClosedCurve.IsTransverse.mapDiffeomorph
      ((isLooseSystem_diagramCurve T').transverse ⟨c, i⟩ ⟨c', j⟩ hne) α.symm
  have hno : ∀ i j l, Disjoint (((y 0).curve i).range ∩ ((y 1).curve j).range)
      ((y 2).curve l).range := by
    intro i j l
    obtain ⟨i, rfl⟩ := hsurj i
    obtain ⟨j, rfl⟩ := hsurj j
    obtain ⟨l, rfl⟩ := hsurj l
    have hαi : Injective (⇑α.symm) := α.symm.injective
    rw [hrange, hrange, hrange, ← image_inter hαi]
    exact disjoint_image_of_injective α.symm.injective (T'.noTriple i j l)
  obtain ⟨γ, hγ, hr⟩ := exists_areDiagramCurves h hT y hdisc htr hno
  set T₁ : Trisection.Diagram := .ofCurves T.surface hγ
  have hdiff : Trisection.IsDiffeomorphic T' T₁ := by
    refine ⟨α.symm, hαo.of_inverse α.apply_symm_apply (α.contMDiff.mdifferentiable (by simp))
      (α.symm.contMDiff.mdifferentiable (by simp)), fun c => ?_⟩
    show α.symm '' (⋃ i, range (T'.curve c i)) = ⋃ j, range (γ c j)
    simp only [hr, image_iUnion, ← hrange]
    exact (finCongr hgen).iSup_comp (g := fun j => ((y c).curve j).range)
  have hid : IsCompactlyIsotopicToId (𝓡 2) (id : T.surface.carrier → T.surface.carrier) :=
    (IsIsotopicToIdIn.id (U := univ)).isCompactlyIsotopicToId
  choose x hx using exists_cutVertex_colour T
  have hxd : ∀ c i, HasFaceDisc piece Φ c ((x c).curve i) := fun c i => by
    rw [hx]
    exact BoundsFaceDisc.hasFaceDisc (a := T.curve c i) (h.disc c i) fun t => rfl
  refine (eqvGen_of_hasFaceDisc h hT hxd hdisc (D := T) (D' := T₁)
    ⟨T.curve, T.areDiagramCurves, rfl, fun c => ⟨id, hid, ?_⟩⟩
    ⟨γ, hγ, rfl, fun c => ⟨id, hid, ?_⟩⟩).trans _ _ _ (.symm _ _ (.rel _ _ (.inl hdiff)))
  · simp only [image_id, hx, Standard.colourCurve, SimpleClosedCurve.range_ofCircle]
  · simp only [image_id, hr]

end HandleCalculus

end
