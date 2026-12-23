/-
The pieces of the manifold of a trisection diagram.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.HandleCalculus.Trisection.Basic
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Trisection.Manifold

/-!
# The pieces of the manifold of a diagram

In a manifold of a diagram the three pieces have disjoint interiors, the model goes
boundary to faces, and the surface is compact and connected.

## Main results

* `HandleCalculus.IsDiagramTube`: the data of `Trisection.IsDiagramOf`.
* `HandleCalculus.IsDiagramTube.mem_frontier_model_iff`.
* `HandleCalculus.IsDiagramTube.compactSpace_surface`,
  `HandleCalculus.IsDiagramTube.connectedSpace_surface`.
-/

open Set Metric Topology Filter Module
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus


section Domain

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

omit [T2Space M] in
/-- An injective continuous map of an open set of four-space into a four-manifold is open. -/
theorem isOpen_image_of_injOn {U : Set (EuclideanSpace ℝ (Fin 4))} (hU : IsOpen U) {f :
    (EuclideanSpace ℝ (Fin 4)) → M} (hf : ContinuousOn f U)
    (hi : InjOn f U) : IsOpen (f '' U) := by
  have h := Brouwer.isOpenMap_of_continuous_of_injective (N := U) (M := M) (E :=
    (EuclideanSpace ℝ (Fin 4))) (F := (EuclideanSpace ℝ (Fin 4)))
    rfl continuous_id Function.injective_id
    (fun p => ⟨(OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))).subtypeRestr (s := ⟨U, hU⟩)
      ⟨p⟩,
      by simp [OpenPartialHomeomorph.subtypeRestr_source]⟩)
    (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 4)) q, mem_chart_source _ q⟩)
    (hf.domRestrict) (injOn_iff_injective.1 hi)
  simpa [Set.range_domRestrict] using h.isOpen_range

/-- A map injective on a compact set of four-space carries its interior to that of the image, and
no other point of the set there. -/
theorem mem_interior_image_iff {K : Set (EuclideanSpace ℝ (Fin 4))} (hK : IsCompact K) {f :
    (EuclideanSpace ℝ (Fin 4)) → M}
    (hf : ContinuousOn f K) (hi : InjOn f K) {q : (EuclideanSpace ℝ (Fin 4))} (hq : q ∈ K) :
    f q ∈ interior (f '' K) ↔ q ∈ interior K := by
  refine ⟨fun h => ?_, fun h => interior_maximal (image_mono interior_subset)
    (isOpen_image_of_injOn isOpen_interior (hf.mono interior_subset) (hi.mono interior_subset))
    (mem_image_of_mem f h)⟩
  let χ := chartAt (EuclideanSpace ℝ (Fin 4)) (f q)
  let V := χ '' (χ.source ∩ interior (f '' K))
  have hV : IsOpen V := χ.isOpen_image_source_inter isOpen_interior
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let e : K ≃ₜ f '' K :=
    Continuous.homeoOfEquivCompactToT2 (f := hi.bijOn_image.equiv f) (hf.domRestrict.subtype_mk _)
  have hmem : ∀ v ∈ V, χ.symm v ∈ f '' K := by
    rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
    rw [χ.left_inv hx]; exact interior_subset hx'
  let g : V → (EuclideanSpace ℝ (Fin 4)) := fun v => e.symm ⟨χ.symm v, hmem v v.2⟩
  have hVt : V ⊆ χ.target := by rintro _ ⟨x, ⟨hx, -⟩, rfl⟩; exact χ.map_source hx
  have hgc : Continuous g := continuous_subtype_val.comp <| e.symm.continuous.comp <|
    Continuous.subtype_mk ((χ.continuousOn_symm.mono hVt).domRestrict) _
  have hgi : Function.Injective g := fun v w he => Subtype.ext <|
    χ.symm.injOn (hVt v.2) (hVt w.2) (congrArg Subtype.val (e.symm.injective (Subtype.ext he)))
  have ho := Brouwer.isOpenMap_of_continuous_of_injective (N := V) (M :=
    (EuclideanSpace ℝ (Fin 4))) (E := (EuclideanSpace ℝ (Fin 4))) (F := (EuclideanSpace ℝ (Fin 4)))
    rfl continuous_id Function.injective_id
    (fun p => ⟨(OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))).subtypeRestr (s := ⟨V, hV⟩)
      ⟨p⟩,
      by simp [OpenPartialHomeomorph.subtypeRestr_source]⟩)
    (fun p => ⟨OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4)), mem_univ p⟩) hgc hgi
  refine interior_maximal ?_ ho.isOpen_range ⟨⟨χ (f q), f q, ⟨mem_chart_source _ _, h⟩, rfl⟩, ?_⟩
  · rintro _ ⟨v, rfl⟩; exact Subtype.mem _
  · show ((e.symm ⟨χ.symm (χ (f q)), _⟩ : K) : (EuclideanSpace ℝ (Fin 4))) = q
    have : (⟨χ.symm (χ (f q)), hmem _ ⟨f q, ⟨mem_chart_source _ _, h⟩, rfl⟩⟩ : f '' K) =
        e ⟨q, hq⟩ := Subtype.ext (χ.left_inv (mem_chart_source _ _))
    rw [this, e.symm_apply_apply]

omit [T2Space M] in
/-- A set of a four-manifold that embeds in three-space has no interior. -/
theorem interior_eq_empty_of_injective {A : Set M} {j : A → ℂ × ℝ} (hc : Continuous j)
    (hi : Function.Injective j) : interior A = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  let W : TopologicalSpace.Opens M := ⟨interior A, isOpen_interior⟩
  have ho := Brouwer.isOpenMap_of_continuous_of_injective (N := W) (M := (ℂ × ℝ) × ℝ) (E :=
    (EuclideanSpace ℝ (Fin 4)))
    (F := (ℂ × ℝ) × ℝ) (by simp) continuous_id Function.injective_id
    (fun p => ⟨(chartAt (EuclideanSpace ℝ (Fin 4)) (p : M)).subtypeRestr (s := W) ⟨p⟩,
      by simp [OpenPartialHomeomorph.subtypeRestr_source, mem_chart_source]⟩)
    (fun q => ⟨OpenPartialHomeomorph.refl _, mem_univ q⟩)
    (g := fun w : W => (j ⟨w, (interior_subset (s := A)) w.2⟩, (0 : ℝ)))
    ((hc.comp (continuous_subtype_val.subtype_mk _)).prodMk continuous_const)
    fun a b he => Subtype.ext (congrArg (fun z : A => (z : M)) (hi (congrArg Prod.fst he)))
  have hsnd := (isOpenMap_snd.comp ho).isOpen_range
  have h0 : range (Prod.snd ∘ fun w : W => (j ⟨w, (interior_subset (s := A)) w.2⟩, (0 : ℝ))) = {0}
    :=
    (congrArg range (funext fun _ => rfl : (Prod.snd ∘ fun w : W =>
      (j ⟨w, (interior_subset (s := A)) w.2⟩, (0 : ℝ))) = fun _ => (0 : ℝ))).trans
      (@range_const _ _ ⟨⟨x, hx⟩⟩ _)
  exact not_isOpen_singleton (0 : ℝ) (h0 ▸ hsnd)

end Domain

/-- The tube `Φ` and the three pieces show that the diagram `T` is one of `X`: the body of
`Trisection.IsDiagramOf`. -/
structure IsDiagramTube (T : Trisection.Diagram) (X : Manifold.OrientedManifold.{0} (𝓡 4))
    (Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier)
    (piece : Fin 3 → Set X.carrier) : Prop where
  /-- The tube is open. -/
  isOpenEmbedding : IsOpenEmbedding Φ
  /-- The tube is smooth. -/
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ Φ
  /-- The tube preserves orientation. -/
  preserves :
    (T.surface.orientation.prod (Manifold.Orientation.euclidean 2)).Preserves X.orientation Φ
  /-- The pieces cover. -/
  iUnion_eq : (⋃ c, piece c) = univ
  /-- In the tube the pieces are the sectors. -/
  preimage_eq : ∀ c, Φ ⁻¹' piece c = univ ×ˢ Trisection.sector c
  /-- The common part of the pieces is the surface. -/
  inter_eq : piece 0 ∩ piece 1 ∩ piece 2 = Φ '' (univ ×ˢ {0})
  /-- Each piece is the model with a corner along the surface. -/
  pieceMap : ∀ c, ∃ (f : EuclideanSpace ℝ (Fin 4) → X.carrier)
      (e : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)),
    ContinuousOn f (Trisection.model (T.k c)) ∧ InjOn f (Trisection.model (T.k c)) ∧
    f '' Trisection.model (T.k c) = piece c ∧
    IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f
      (Trisection.model (T.k c) \ e '' (univ ×ˢ {0})) ∧
    IsLocalDiffeomorphOn ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ e (univ ×ˢ Trisection.halfDisc) ∧
    InjOn e (univ ×ˢ Trisection.halfDisc) ∧
    (∀ x w, w ∈ Trisection.halfDisc → e (x, w) ∈ Trisection.model (T.k c) ∧
      (e (x, w) ∈ frontier (Trisection.model (T.k c)) ↔ w 1 = 0)) ∧
    ∀ x r θ, 0 ≤ r → r < 1 → 0 ≤ θ → θ ≤ π →
      f (e (x, Trisection.polar r θ)) =
        Φ (x, Trisection.polar r (2 * π * (c : ℝ) / 3 + 2 * θ / 3))
  /-- Each face is a handlebody bounded by the surface. -/
  face : ∀ c, ∃ h : ↥(piece (c + 2) ∩ piece c) ≃ₜ Manifold3.handlebody T.genus,
    ∀ x : ↥(piece (c + 2) ∩ piece c), (x : X.carrier) ∈ piece (c + 1) ↔
      (h x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody T.genus)
  /-- The curves of each colour bound discs in the face of the colour. -/
  disc : ∀ c i, ∃ F : closedBall (0 : ℂ) 1 → X.carrier, IsEmbedding F ∧
    range F ⊆ piece (c + 2) ∩ piece c ∧
    (∀ z : closedBall (0 : ℂ) 1, F z ∈ piece (c + 1) ↔ ‖(z : ℂ)‖ = 1) ∧
    ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = Φ (T.curve c i u, 0)

/-- A diagram of a manifold has a tube and pieces. -/
theorem exists_isDiagramTube {T : Trisection.Diagram}
    {X : Manifold.OrientedManifold.{0} (𝓡 4)} (h : Trisection.IsDiagramOf T X) :
    ∃ Φ piece, IsDiagramTube T X Φ piece := by
  obtain ⟨Φ, piece, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨Φ, piece, h1, h2, h3, h4, h5, h6, fun c => (h7 c).1, fun c => (h7 c).2.1,
    fun c i => (h7 c).2.2 i⟩

namespace IsDiagramTube

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier} {piece : Fin 3 → Set X.carrier}

/-- The pieces are compact. -/
theorem isCompact_piece (h : IsDiagramTube T X Φ piece) (c : Fin 3) : IsCompact (piece c) := by
  obtain ⟨f, e, hf, -, he, -⟩ := h.pieceMap c
  exact he ▸ (Model.isCompact_model _).image_of_continuousOn hf

/-- The pieces are closed. -/
theorem isClosed_piece (h : IsDiagramTube T X Φ piece) (c : Fin 3) : IsClosed (piece c) :=
  (h.isCompact_piece c).isClosed

/-- A manifold of a diagram is compact. -/
theorem compactSpace (h : IsDiagramTube T X Φ piece) : CompactSpace X.carrier :=
  isCompact_univ_iff.1 (h.iUnion_eq ▸ isCompact_iUnion h.isCompact_piece)

private theorem fin_three_eq : ∀ c d : Fin 3, d = c ∨ d = c + 1 ∨ d = c + 2 := by decide

private theorem fin_three_ne : ∀ c : Fin 3, c ≠ c + 1 ∧ c ≠ c + 2 := by decide

private theorem fin_three_pair : ∀ c d : Fin 3, c ≠ d → d = c + 2 ∨ c = d + 2 := by decide

/-- Two different pieces share no open set. -/
theorem interior_inter_eq_empty (h : IsDiagramTube T X Φ piece) {c d : Fin 3} (hcd : c ≠ d) :
    interior (piece c ∩ piece d) = ∅ := by
  obtain ⟨b, hb⟩ : ∃ b : Fin 3, piece c ∩ piece d = piece (b + 2) ∩ piece b := by
    rcases fin_three_pair c d hcd with rfl | rfl
    · exact ⟨c, inter_comm _ _⟩
    · exact ⟨d, rfl⟩
  obtain ⟨e, -⟩ := h.face b
  rw [hb]
  exact interior_eq_empty_of_injective (continuous_subtype_val.comp e.continuous)
    (Subtype.val_injective.comp e.injective)

/-- Each piece lies in the closure of its interior. -/
theorem subset_closure_interior (h : IsDiagramTube T X Φ piece) (c : Fin 3) :
    piece c ⊆ closure (interior (piece c)) := by
  obtain ⟨f, e, hf, hi, he, -⟩ := h.pieceMap c
  have hsub : closure (interior (Trisection.model (T.k c))) ⊆ Trisection.model (T.k c) :=
    closure_minimal interior_subset (Model.isClosed_model _)
  rw [← he]
  refine (image_mono ?_).trans (((hf.mono hsub).image_closure).trans (closure_mono ?_))
  · exact Model.subset_closure_interior _
  · rintro _ ⟨q, hq, rfl⟩
    exact (mem_interior_image_iff (Model.isCompact_model _) hf hi (interior_subset hq)).2 hq

/-- The interior of a piece meets no other piece. -/
theorem disjoint_interior (h : IsDiagramTube T X Φ piece) {c d : Fin 3} (hcd : c ≠ d) :
    Disjoint (interior (piece c)) (piece d) := by
  refine disjoint_left.2 fun x hx hxd => ?_
  obtain ⟨y, hyc, hyd⟩ := mem_closure_iff.1 (h.subset_closure_interior d hxd) _ isOpen_interior hx
  have : y ∈ interior (piece c ∩ piece d) := by rw [interior_inter]; exact ⟨hyc, hyd⟩
  rw [h.interior_inter_eq_empty hcd] at this
  exact this

/-- A point of the model is on its boundary exactly when it goes to one of the other pieces. -/
theorem mem_frontier_model_iff (h : IsDiagramTube T X Φ piece) (c : Fin 3)
    {f : EuclideanSpace ℝ (Fin 4) → X.carrier}
    (hf : ContinuousOn f (Trisection.model (T.k c)))
    (hi : InjOn f (Trisection.model (T.k c))) (he : f '' Trisection.model (T.k c) = piece c)
    {q : EuclideanSpace ℝ (Fin 4)} (hq : q ∈ Trisection.model (T.k c)) :
    q ∈ frontier (Trisection.model (T.k c)) ↔ f q ∈ piece (c + 1) ∪ piece (c + 2) := by
  have hint := mem_interior_image_iff (Model.isCompact_model _) hf hi hq
  rw [he] at hint
  rw [(Model.isClosed_model _).frontier_eq, Set.mem_sdiff, and_iff_right hq, ← hint]
  constructor
  · intro hn
    refine by_contra fun hout => hn (interior_maximal (fun y hy => ?_)
      ((h.isClosed_piece _).union (h.isClosed_piece _)).isOpen_compl hout)
    obtain ⟨d, hd⟩ := mem_iUnion.1 (h.iUnion_eq.ge (mem_univ y))
    rcases fin_three_eq c d with rfl | rfl | rfl
    exacts [hd, absurd (Or.inl hd) hy, absurd (Or.inr hd) hy]
  · rintro (hd | hd) hin
    · exact disjoint_left.1 (h.disjoint_interior (fin_three_ne c).1) hin hd
    · exact disjoint_left.1 (h.disjoint_interior (fin_three_ne c).2) hin hd

/-- The surface is the frontier of a handlebody. -/
theorem exists_surface_homeomorph (h : IsDiagramTube T X Φ piece) :
    Nonempty (T.surface.carrier ≃ₜ frontier (Manifold3.handlebody T.genus)) := by
  obtain ⟨η, hη⟩ := h.face 0
  have hmem : ∀ x, Φ (x, 0) ∈ piece 0 ∩ piece 1 ∩ piece 2 := fun x =>
    h.inter_eq ▸ mem_image_of_mem Φ ⟨mem_univ x, rfl⟩
  let j : T.surface.carrier → frontier (Manifold3.handlebody T.genus) := fun x =>
    ⟨η ⟨Φ (x, 0), (hmem x).2, (hmem x).1.1⟩, (hη _).1 (hmem x).1.2⟩
  let i : T.surface.carrier → ↥(piece (0 + 2) ∩ piece 0) := fun x =>
    ⟨Φ (x, 0), (hmem x).2, (hmem x).1.1⟩
  have hi : IsEmbedding i := (IsEmbedding.subtypeVal.of_comp_iff (f := i)).1
    (h.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft (0 : EuclideanSpace ℝ (Fin 2))))
  have hηi : IsEmbedding (Subtype.val ∘ η ∘ i) :=
    IsEmbedding.subtypeVal.comp (η.isEmbedding.comp hi)
  have hji : IsEmbedding j := (IsEmbedding.subtypeVal.of_comp_iff (f := j)).1 hηi
  refine ⟨hji.toHomeomorphOfSurjective fun y => ?_⟩
  obtain ⟨p, hp⟩ := η.surjective ⟨y, (Manifold3.isClosed_handlebody _).frontier_subset y.2⟩
  have h1 : (p : X.carrier) ∈ piece 1 := (hη p).2 (by rw [hp]; exact y.2)
  obtain ⟨⟨x, w⟩, ⟨-, rfl : w = 0⟩, hx⟩ := h.inter_eq.subset ⟨⟨p.2.2, h1⟩, p.2.1⟩
  refine ⟨x, Subtype.ext ?_⟩
  show ((η ⟨Φ (x, 0), _⟩ : Manifold3.handlebody T.genus) : ℂ × ℝ) = y
  rw [show (⟨Φ (x, 0), (hmem x).2, (hmem x).1.1⟩ : ↥(piece (0 + 2) ∩ piece 0)) = p from
    Subtype.ext hx, hp]

/-- The surface is compact. -/
theorem compactSpace_surface (h : IsDiagramTube T X Φ piece) : CompactSpace T.surface.carrier := by
  obtain ⟨e⟩ := h.exists_surface_homeomorph
  have : CompactSpace (frontier (Manifold3.handlebody T.genus)) :=
    isCompact_iff_compactSpace.1 ((Manifold3.isCompact_handlebody _).of_isClosed_subset
      isClosed_frontier (Manifold3.isClosed_handlebody _).frontier_subset)
  exact e.symm.compactSpace

/-- The surface is connected. -/
theorem connectedSpace_surface (h : IsDiagramTube T X Φ piece) :
    ConnectedSpace T.surface.carrier := by
  obtain ⟨e⟩ := h.exists_surface_homeomorph
  have : ConnectedSpace (frontier (Manifold3.handlebody T.genus)) :=
    isConnected_iff_connectedSpace.1 (Manifold3.isConnected_frontier_handlebody _)
  exact e.symm.surjective.connectedSpace e.symm.continuous

end IsDiagramTube

end HandleCalculus

end
