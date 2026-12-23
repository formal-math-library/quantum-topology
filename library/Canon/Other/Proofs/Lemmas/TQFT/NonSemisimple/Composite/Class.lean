import Canon.Other.Proofs.Lemmas.Manifold.Relative.GluingExistence
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.GluingClass

/-!
# The class of two cobordisms glued along a surface

Two decorated cobordisms are laid as closed halves into a space and meet exactly in their common
surface. Their classes agree there, so they are the restrictions of a class of the complement of
the two graphs relative to all base points; along the collar of the second cobordism a
neighbourhood of the first half is pushed into it. Relative to fewer base points this class still
restricts to the classes of the two outer surfaces.

## Main results

* `Canon.DecoratedCobordism.exists_class_of_halves`, from
  `Canon.DecoratedCobordism.exists_class_of_halves_extended`;
* `Canon.DecoratedCobordism.map_inFace_of_halves`, `map_outFace_of_halves`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.DecoratedCobordism

open Canon.Manifold

variable {r : ℕ} [r.AtLeastTwo] {S T U : DecoratedSurface r} (M₁ : DecoratedCobordism S T)
  (M₂ : DecoratedCobordism T U) {X : Type} [TopologicalSpace X]

lemma isEmbedding_inPunctured : IsEmbedding M₂.inPunctured :=
  .of_comp M₂.inPunctured.continuous continuous_subtype_val
    ((M₂.bordism.continuous_inFace.isClosedEmbedding
      M₂.bordism.injective_inFace).isEmbedding.comp IsEmbedding.subtypeVal)

/-- The class of a first half and a class of a second one, relative to further finitely many
points and with the given restriction to the middle surface, are the restrictions of one class
of the complement of the two graphs. -/
theorem exists_class_of_halves_extended [T2Space X] {K s : Set X} {j₁ : M₁.Carrier → X}
    {j₂ : M₂.Carrier → X} (hj₁ : Continuous j₁) (hi₁ : Injective j₁) (hj₂ : Continuous j₂)
    (hi₂ : Injective j₂) (hu : range j₁ ∪ range j₂ = univ)
    (hn : range j₁ ∩ range j₂ = j₁ '' M₁.bordism.outBoundary)
    (hface : ∀ y, j₁ (M₁.bordism.outFace y) = j₂ (M₂.bordism.inFace y))
    (hK : K = j₁ '' M₁.graph.image ∪ j₂ '' M₂.graph.image)
    {s₂ : Set M₂.Carrier} (hs₂ : s₂.Finite) (hsub : M₂.basePoints ⊆ s₂)
    (hs : s = j₁ '' M₁.basePoints ∪ j₂ '' s₂)
    {c₂ : RelativeCohomologyOne M₂.Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' s₂)}
    (hc₂T : RelativeCohomologyOne.map M₂.inPunctured
      (fun _ h ↦ hsub (M₂.mapsTo_inPunctured h)) c₂ = T.omega) :
    ∃ (f₁ : C(M₁.Complement, ↥Kᶜ))
      (h₁ : MapsTo f₁ (Subtype.val ⁻¹' M₁.basePoints) (Subtype.val ⁻¹' s))
      (f₂ : C(M₂.Complement, ↥Kᶜ))
      (h₂ : MapsTo f₂ (Subtype.val ⁻¹' s₂) (Subtype.val ⁻¹' s)),
      (∀ p, (f₁ p : X) = j₁ p.1) ∧ (∀ q, (f₂ q : X) = j₂ q.1) ∧
        ∃ c : RelativeCohomologyOne ↥Kᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' s),
          RelativeCohomologyOne.map f₁ h₁ c = M₁.omega ∧
            RelativeCohomologyOne.map f₂ h₂ c = c₂ := by
  subst hK hs
  set K : Set X := j₁ '' M₁.graph.image ∪ j₂ '' M₂.graph.image with hKdef
  have hmem₁ : ∀ p, j₁ p ∈ K ↔ p ∈ M₁.graph.image := fun p ↦
    apply_left_mem_iff hi₁ hi₂ hn hface
  have hmem₂ : ∀ q, j₂ q ∈ K ↔ q ∈ M₂.graph.image := fun q ↦
    apply_right_mem_iff hi₁ hi₂ hn hface
  have hKc : IsClosed K :=
    ((M₁.graph.isCompact_image.image hj₁).union (M₂.graph.isCompact_image.image hj₂)).isClosed
  have hc₁ := hj₁.isClosedEmbedding hi₁
  have hc₂ := hj₂.isClosedEmbedding hi₂
  let f₁ : C(M₁.Complement, ↥Kᶜ) := ⟨fun p ↦ ⟨j₁ p.1, fun h ↦ p.2 ((hmem₁ p.1).1 h)⟩,
    (hj₁.comp continuous_subtype_val).subtype_mk _⟩
  let f₂ : C(M₂.Complement, ↥Kᶜ) := ⟨fun q ↦ ⟨j₂ q.1, fun h ↦ q.2 ((hmem₂ q.1).1 h)⟩,
    (hj₂.comp continuous_subtype_val).subtype_mk _⟩
  have h₁ : MapsTo f₁ (Subtype.val ⁻¹' M₁.basePoints)
      (Subtype.val ⁻¹' (j₁ '' M₁.basePoints ∪ j₂ '' s₂)) :=
    fun p hp ↦ Or.inl ⟨p.1, hp, rfl⟩
  have h₂ : MapsTo f₂ (Subtype.val ⁻¹' s₂)
      (Subtype.val ⁻¹' (j₁ '' M₁.basePoints ∪ j₂ '' s₂)) :=
    fun q hq ↦ Or.inr ⟨q.1, hq, rfl⟩
  refine ⟨f₁, h₁, f₂, h₂, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  have hf₁c : IsClosedEmbedding f₁ := by
    convert (hc₁.restrictPreimage Kᶜ).comp (Homeomorph.setCongr
      (show M₁.graph.imageᶜ = j₁ ⁻¹' Kᶜ from
        Set.ext fun p ↦ not_congr (hmem₁ p).symm)).isClosedEmbedding
    rfl
  have hf₂c : IsClosedEmbedding f₂ := by
    convert (hc₂.restrictPreimage Kᶜ).comp (Homeomorph.setCongr
      (show M₂.graph.imageᶜ = j₂ ⁻¹' Kᶜ from
        Set.ext fun q ↦ not_congr (hmem₂ q).symm)).isClosedEmbedding
    rfl
  have hr₁ : ∀ z : ↥Kᶜ, (z : X) ∈ range j₁ → z ∈ range f₁ := fun z ⟨p, hp⟩ ↦
    ⟨⟨p, fun h ↦ z.2 (hp ▸ (hmem₁ p).2 h)⟩, Subtype.ext hp⟩
  have hr₂ : ∀ z : ↥Kᶜ, (z : X) ∈ range j₂ → z ∈ range f₂ := fun z ⟨q, hq⟩ ↦
    ⟨⟨q, fun h ↦ z.2 (hq ▸ (hmem₂ q).2 h)⟩, Subtype.ext hq⟩
  -- the neighbourhood of the first half and the push
  let k₂ : T.surface.Collar → X := j₂ ∘ M₂.bordism.inCollar
  have hk₂ : IsEmbedding k₂ :=
    hc₂.isEmbedding.comp M₂.bordism.isOpenEmbedding_inCollar.isEmbedding
  let B : Set T.surface.Collar := {u | ∀ t : I, k₂ (sinkCollar t u) ∉ K}
  have hB : IsOpen B := by
    have hB' : B = (Prod.snd '' ((fun q : I × T.surface.Collar ↦
        k₂ (sinkCollar q.1 q.2)) ⁻¹' K))ᶜ := Set.ext fun u ↦
      ⟨by rintro h ⟨⟨t, u'⟩, hq, rfl⟩; exact h t hq, fun h t ht ↦ h ⟨(t, u), ht, rfl⟩⟩
    rw [hB']
    exact (isClosedMap_snd_of_compactSpace _
      (hKc.preimage (hk₂.continuous.comp continuous_sinkCollar))).isOpen_compl
  let N : Set ↥Kᶜ := Subtype.val ⁻¹' (j₂ '' (M₂.bordism.inCollar '' B)ᶜ)ᶜ
  have hN : IsOpen N := ((hc₂.isClosedMap _
    (M₂.bordism.isOpenEmbedding_inCollar.isOpenMap _ hB).isClosed_compl).isOpen_compl).preimage
      continuous_subtype_val
  have hN₂ : ∀ z ∈ N, (z : X) ∈ range j₂ → ∃ u ∈ B, k₂ u = z := by
    rintro z hz ⟨q, hq⟩
    by_contra h'
    exact hz ⟨q, fun ⟨u, hu', e⟩ ↦ h' ⟨u, hu', (congrArg j₂ e).trans hq⟩, hq⟩
  have haN : range f₁ ⊆ N := by
    rintro z ⟨p, rfl⟩ ⟨q, hq, e⟩
    obtain ⟨y, hp, rfl⟩ := eq_faces_of_eq hi₁ hi₂ hn hface e.symm
    refine hq ⟨(y, 0), fun t ↦ ?_, rfl⟩
    rw [sinkCollar_boundary]
    exact fun h ↦ (f₁ p).2 ((congrArg (· ∈ K) e).mp h)
  let F : I → X → X := fun t x ↦ extend k₂ (fun u ↦ k₂ (sinkCollar t u)) id x
  have hF : ∀ t u, F t (k₂ u) = k₂ (sinkCollar t u) := fun t u ↦ hk₂.injective.extend_apply _ _ u
  have hF₁ : ∀ t x, x ∈ range j₁ → F t x = x := fun t x hx ↦ by
    by_cases h : ∃ u, k₂ u = x
    · obtain ⟨u, rfl⟩ := h
      obtain ⟨p, hp⟩ := hx
      obtain ⟨y, -, hy⟩ := eq_faces_of_eq hi₁ hi₂ hn hface hp
      obtain rfl : u = (y, 0) := M₂.bordism.isOpenEmbedding_inCollar.injective hy
      rw [hF, sinkCollar_boundary]
    · exact extend_apply' _ _ _ h
  have hcase : ∀ v : N, (v.1.1 : X) ∈ range j₁ ∨ ∃ u ∈ B, k₂ u = v.1.1 := fun v ↦
    (hu.ge (mem_univ v.1.1)).imp id (hN₂ _ v.2)
  have hFK : ∀ (t : I) (v : N), F t v.1.1 ∈ Kᶜ := fun t v ↦ by
    rcases hcase v with h | ⟨u, hu', e⟩
    · rw [hF₁ t _ h]; exact v.1.2
    · rw [← e, hF]; exact hu' t
  have hFc : Continuous fun v : I × N ↦ F v.1 v.2.1.1 := by
    have hval : Continuous fun v : I × N ↦ v.2.1.1 :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    rw [← continuousOn_univ, show (univ : Set (I × N)) =
      (fun v ↦ v.2.1.1) ⁻¹' range j₁ ∪ (fun v ↦ v.2.1.1) ⁻¹' range j₂ by
        rw [← preimage_union, hu, preimage_univ]]
    refine ContinuousOn.union_of_isClosed (hval.continuousOn.congr fun v hv ↦ hF₁ _ _ hv) ?_
      (hc₁.isClosed_range.preimage hval) (hc₂.isClosed_range.preimage hval)
    rw [continuousOn_iff_continuous_domRestrict]
    have hmem : ∀ v : ↥((fun v : I × N ↦ v.2.1.1) ⁻¹' range j₂), v.1.2.1.1 ∈ range k₂ := fun v ↦
      let ⟨u, _, e⟩ := hN₂ _ v.1.2.2 v.2
      ⟨u, e⟩
    refine (hk₂.continuous.comp (continuous_sinkCollar.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk (hk₂.toHomeomorph.symm.continuous.comp
        ((hval.comp continuous_subtype_val).subtype_mk hmem))))).congr fun v ↦ ?_
    show k₂ (sinkCollar v.1.1 (hk₂.toHomeomorph.symm ⟨v.1.2.1.1, hmem v⟩)) = F v.1.1 v.1.2.1.1
    rw [← hF]
    exact congrArg (F v.1.1)
      (congrArg Subtype.val (hk₂.toHomeomorph.apply_symm_apply ⟨v.1.2.1.1, hmem v⟩))
  have hsfin : (Subtype.val ⁻¹' (j₁ '' M₁.basePoints ∪ j₂ '' s₂) : Set ↥Kᶜ).Finite :=
    ((((finite_range _).image _).union ((finite_range _).image _)).image _ |>.union
      (hs₂.image _)).preimage Subtype.val_injective.injOn
  have := hsfin.to_subtype
  refine RelativeCohomologyOne.exists_of_closed_halves f₁ f₂ hf₁c hf₂c
    (eq_univ_of_forall fun z ↦ (hu.ge (mem_univ z.1)).imp (hr₁ z) (hr₂ z))
    M₁.outPunctured M₂.inPunctured (fun y ↦ Subtype.ext (hface y.1)) M₂.isEmbedding_inPunctured
    ?_ M₁.mapsTo_outPunctured (fun _ h ↦ hsub (M₂.mapsTo_inPunctured h)) ?_ h₁ h₂
    (totallyDisconnectedSpace_subtype_iff.1 inferInstance) hN haN
    ⟨fun v ↦ ⟨F v.1 v.2.1.1, hFK v.1 v.2⟩, hFc.subtype_mk _⟩ ?_ ?_ ?_ ?_ M₁.omega c₂
    (M₁.map_outPunctured_omega.trans hc₂T.symm)
  · rintro z ⟨⟨p, rfl⟩, q, hq⟩
    obtain ⟨y, hp, -⟩ := eq_faces_of_eq hi₁ hi₂ hn hface (congrArg Subtype.val hq).symm
    refine ⟨⟨y, fun hy ↦ p.2 (hp ▸ (M₁.outFace_mem_image_iff y).2 hy)⟩, ?_⟩
    exact Subtype.ext (congrArg j₁ hp.symm)
  · rintro y (⟨x, -, e⟩ | ⟨y', hy', e⟩)
    · exact absurd e (M₁.bordism.inFace_ne_outFace x y.1)
    · show y.1 ∈ range T.basePoint
      exact M₁.bordism.injective_outFace e ▸ hy'
  · intro v
    apply Subtype.ext
    show F 0 v.1.1 = v.1.1
    rcases hcase v with h | ⟨u, -, e⟩
    · exact hF₁ _ _ h
    · rw [← e, hF, sinkCollar_zero]
  · intro v
    refine hr₁ _ ?_
    show F 1 v.1.1 ∈ range j₁
    rcases hcase v with h | ⟨u, -, e⟩
    · rwa [hF₁ _ _ h]
    · refine ⟨M₁.bordism.outFace u.1, ?_⟩
      rw [← e, hF, sinkCollar_one]
      exact hface u.1
  · rintro v ⟨p, hp⟩ t
    exact Subtype.ext (hF₁ t _ ⟨p.1, congrArg Subtype.val hp⟩)
  · rintro v ⟨q, hq⟩ t
    refine hr₂ _ ?_
    show F t v.1.1 ∈ range j₂
    obtain ⟨u, -, e⟩ := hN₂ _ v.2 ⟨q.1, congrArg Subtype.val hq⟩
    rw [← e, hF]
    exact ⟨_, rfl⟩

/-- The classes of two cobordisms laid as halves into a space are the restrictions of one class
of the complement of the two graphs, relative to all base points. -/
theorem exists_class_of_halves [T2Space X] {K s : Set X} {j₁ : M₁.Carrier → X}
    {j₂ : M₂.Carrier → X} (hj₁ : Continuous j₁) (hi₁ : Injective j₁) (hj₂ : Continuous j₂)
    (hi₂ : Injective j₂) (hu : range j₁ ∪ range j₂ = univ)
    (hn : range j₁ ∩ range j₂ = j₁ '' M₁.bordism.outBoundary)
    (hface : ∀ y, j₁ (M₁.bordism.outFace y) = j₂ (M₂.bordism.inFace y))
    (hK : K = j₁ '' M₁.graph.image ∪ j₂ '' M₂.graph.image)
    (hs : s = j₁ '' M₁.basePoints ∪ j₂ '' M₂.basePoints) :
    ∃ (f₁ : C(M₁.Complement, ↥Kᶜ))
      (h₁ : MapsTo f₁ (Subtype.val ⁻¹' M₁.basePoints) (Subtype.val ⁻¹' s))
      (f₂ : C(M₂.Complement, ↥Kᶜ))
      (h₂ : MapsTo f₂ (Subtype.val ⁻¹' M₂.basePoints) (Subtype.val ⁻¹' s)),
      (∀ p, (f₁ p : X) = j₁ p.1) ∧ (∀ q, (f₂ q : X) = j₂ q.1) ∧
        ∃ c : RelativeCohomologyOne ↥Kᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' s),
          RelativeCohomologyOne.map f₁ h₁ c = M₁.omega ∧
            RelativeCohomologyOne.map f₂ h₂ c = M₂.omega := by
  exact exists_class_of_halves_extended M₁ M₂ hj₁ hi₁ hj₂ hi₂ hu hn hface hK
    (((finite_range _).image _).union ((finite_range _).image _)) subset_rfl hs
    M₂.map_inPunctured_omega

variable {M₁ M₂} {A : Set X} {s s' : Set ↥A} {j₁ : M₁.Carrier → X} {j₂ : M₂.Carrier → X}
  {c : RelativeCohomologyOne ↥A (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) s}

/-- Relative to fewer base points a class of two halves still restricts to the class of the
incoming surface. -/
theorem map_inFace_of_halves {f₁ : C(M₁.Complement, ↥A)}
    {h₁ : MapsTo f₁ (Subtype.val ⁻¹' M₁.basePoints) s} (hf₁ : ∀ p, (f₁ p : X) = j₁ p.1)
    (hc : RelativeCohomologyOne.map f₁ h₁ c = M₁.omega) (hs' : MapsTo (ContinuousMap.id ↥A) s' s)
    (f : C(S.Punctured, ↥A)) (h : MapsTo f S.baseSet s')
    (hf : ∀ x, (f x : X) = j₁ (M₁.bordism.inFace x.1)) :
    RelativeCohomologyOne.map f h (RelativeCohomologyOne.map (ContinuousMap.id ↥A) hs' c) =
      S.omega := by
  obtain rfl : f = f₁.comp M₁.inPunctured :=
    ContinuousMap.ext fun x ↦ Subtype.ext ((hf x).trans (hf₁ (M₁.inPunctured x)).symm)
  rw [← M₁.map_inPunctured_omega, ← hc, RelativeCohomologyOne.map_map,
    RelativeCohomologyOne.map_map]
  rfl

/-- Relative to fewer base points a class of two halves still restricts to the class of the
outgoing surface. -/
theorem map_outFace_of_halves {f₂ : C(M₂.Complement, ↥A)}
    {h₂ : MapsTo f₂ (Subtype.val ⁻¹' M₂.basePoints) s} (hf₂ : ∀ q, (f₂ q : X) = j₂ q.1)
    (hc : RelativeCohomologyOne.map f₂ h₂ c = M₂.omega) (hs' : MapsTo (ContinuousMap.id ↥A) s' s)
    (f : C(U.Punctured, ↥A)) (h : MapsTo f U.baseSet s')
    (hf : ∀ z, (f z : X) = j₂ (M₂.bordism.outFace z.1)) :
    RelativeCohomologyOne.map f h (RelativeCohomologyOne.map (ContinuousMap.id ↥A) hs' c) =
      U.omega := by
  obtain rfl : f = f₂.comp M₂.outPunctured :=
    ContinuousMap.ext fun z ↦ Subtype.ext ((hf z).trans (hf₂ (M₂.outPunctured z)).symm)
  rw [← M₂.map_outPunctured_omega, ← hc, RelativeCohomologyOne.map_map,
    RelativeCohomologyOne.map_map]
  rfl

end Canon.DecoratedCobordism

end
