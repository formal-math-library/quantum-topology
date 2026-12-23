import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.CrossingImage
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.CrossingLinks
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.Embedding
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy

/-!
# A crossing of two components as a plumbing

At a crossing of two components of a link there is an orientation preserving embedding of the
thickened punctured torus that carries the crossing of longitude and meridian to the two
components and leaves the other components outside. Every link that differs from the given one by
a model at the crossing is, by a family keeping the numbering, the image of the corresponding
diagram in the torus beside those other components.
-/

noncomputable section

open Bundle Function Module Real Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Plumbing

open Torus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- An embedded thickened punctured torus at a crossing of two components of a link. -/
structure CrossingEmbedding (o : ManifoldOrientation I M) (φ : EuclideanSpace ℝ (Fin 3) → M)
    (K : Set (TangentBundle I M)) (L : FramedLink I M) where
  /-- The embedding. -/
  toFun : punctured × openUnitInterval → M
  contMDiff : ContMDiff torusModel I ∞ toFun
  injective : Injective toFun
  isOrientationPreserving :
    IsOrientationPreserving (thickeningOrientation puncturedOrientation) o toFun
  /-- The map near the core from which the embedding is squeezed. -/
  coreMap : punctured × openUnitInterval → M
  /-- The component on top at the crossing. -/
  overIndex : Fin L.numComponents
  /-- The component below at the crossing. -/
  underIndex : Fin L.numComponents
  index_ne : overIndex ≠ underIndex
  /-- The centre of the chart lies on the component below. -/
  centre_mem_under : φ 0 ∈ range (L.curve underIndex)
  /-- The other components. -/
  spectators : FramedLink I M
  /-- The numbers of the other components in the link. -/
  rest : Fin spectators.numComponents → Fin L.numComponents
  rest_injective : Injective rest
  range_rest : range rest = {overIndex, underIndex}ᶜ
  band_rest : ∀ k, spectators.band k = L.band (rest k)
  disjoint_closure : Disjoint spectators.image (closure (range toFun))
  range_over :
    range (fun t => tangentMap torusModel I coreMap (crossingLink.band (0 : Fin 2) t)) =
      range (L.band overIndex)
  range_under :
    range (fun t => tangentMap torusModel I coreMap (crossingLink.band (1 : Fin 2) t)) =
      range (L.band underIndex)
  /-- Every link of the core moves from its image under the core map to its image under the
  embedding beside the other components. -/
  exists_family : ∀ P : FramedLink torusModel (punctured × openUnitInterval),
    P.image ⊆ core (cos (1 / 4)) (1 / 8) →
      ∃ Ψ : Fin P.numComponents → ℝ × ℝ → TangentBundle I M,
        FramedLink.IsSmoothFamily
          (Fin.append Ψ fun k (p : ℝ × ℝ) => spectators.band k p.2) ∧
        (∀ k t, Ψ k (0, t) = tangentMap torusModel I coreMap (P.band k t)) ∧
        ∀ k t, Ψ k (1, t) = tangentMap torusModel I toFun (P.band k t)
  support_eq : ∀ {S : Set (EuclideanSpace ℝ (Fin 3))}
    {P : FramedLink torusModel (punctured × openUnitInterval)} {Q : FramedLink I M},
    IsStandardModel S → AgreesWith puncturedChart outsideWindow S P → AgreesWith φ K S Q →
      Q.support = tangentMap torusModel I coreMap '' P.support ∪ spectators.support

namespace CrossingData

variable {o : ManifoldOrientation I M} {hE : finrank ℝ E = 3} {L : FramedLink I M}
  {F : EuclideanSpace ℝ (Fin 3) → M} (D : CrossingData hE o L F)

/-- In the window of the torus the plumbing map is the chart of the crossing, with its framing. -/
lemma tangentMap_map_puncturedChart (hF : ContMDiff (𝓡 3) I ∞ F)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ modelBox) :
    tangentMap torusModel I D.map (tangentMap (𝓡 3) torusModel puncturedChart ⟨p, vertical⟩) =
      tangentMap (𝓡 3) I F ⟨p, vertical⟩ := by
  have hk : ∀ k, |p k * modelScale| ≤ 1 / 4 := fun k => by
    rw [abs_mul, show |modelScale| = 1 / 4 by norm_num [modelScale]]
    linarith [hp k]
  have hmem : angleMap 1 (originWindow.angles (p 0) (p 1)) ∈ punctured := by
    simpa [Window.planeMap, Window.mem_box_squash hp] using planeMap_mem_punctured p
  have hz := Window.height_mem (z := p 2) ((hp 2).trans (by norm_num))
  have he : tangentMap (𝓡 3) torusModel puncturedChart ⟨p, vertical⟩ =
      puncturedPoint (1 / 8) (originWindow.angles (p 0) (p 1)) (Window.height (p 2)) := by
    apply injective_tangentMap_puncturedInclusion
    rw [tangentMap_puncturedPoint _ _ hmem, ← tangentMap_comp_at _
      (contMDiff_puncturedInclusion.mdifferentiableAt (by simp))
      (contMDiff_puncturedChart.mdifferentiableAt (by simp)),
      puncturedInclusion_comp_puncturedChart, originWindow.tangentMap_chart_vertical hp]
  rw [he, originWindow_angles, D.tangentMap_map_box hF (hk 0) (hk 1) hz]
  congr 2
  ext i
  fin_cases i <;> simp [planeBox, vertical, Window.height, modelScale] <;> ring

/-- The plumbing map carries a local piece in the window to the local piece of the chart. -/
lemma image_localPiece (hF : ContMDiff (𝓡 3) I ∞ F) (S : Set (EuclideanSpace ℝ (Fin 3))) :
    tangentMap torusModel I D.map '' localPiece puncturedChart S = localPiece F S := by
  rw [localPiece, localPiece, image_image]
  exact image_congr fun p hp => D.tangentMap_map_puncturedChart hF hp.2

/-- A point of the chart is not on a component away from the crossing. -/
lemma not_mem_range_curve (hmeet : MeetsInCrossing L F) {i : Fin L.numComponents}
    (ho : i ≠ D.over.index) (hu : i ≠ D.under.index) (p : EuclideanSpace ℝ (Fin 3)) :
    F p ∉ range (L.curve i) := by
  rintro ⟨t, ht⟩
  have hcomp : ∀ (j : Fin L.numComponents) (q : TangentBundle I M), q ∈ range (L.band j) →
      q.proj = F p → i = j := by
    rintro j _ ⟨s, rfl⟩ he
    exact (L.isFramedLinkBand.injective i j t s (ht.trans he.symm)).1
  rcases mem_crossingModel_iff.1
    (hmeet _ (mem_iUnion.2 ⟨i, mem_range_self t⟩) p ht) with h | h
  · exact ho (hcomp _ _ (D.over.range_band ▸ mem_range_self (D.over.param (p 0)))
      (by rw [D.over.band_param, ← h]; rfl))
  · exact hu (hcomp _ _ (D.under.range_band ▸ mem_range_self (D.under.param (p 1)))
      (by rw [D.under.band_param, ← h]; rfl))

/-- The core goes off the components away from the crossing. -/
lemma map_not_mem_range_curve (hmeet : MeetsInCrossing L F) {i : Fin L.numComponents}
    (ho : i ≠ D.over.index) (hu : i ≠ D.under.index) {x : punctured × openUnitInterval}
    (hx : x ∈ core (cos (1 / 4)) (1 / 8)) : D.map x ∉ range (L.curve i) := by
  rintro ⟨t, ht⟩
  have hband : ∀ (j : Fin L.numComponents) (q : TangentBundle I M), q ∈ range (L.band j) →
      q.proj = D.map x → i = j := by
    rintro j _ ⟨s, rfl⟩ he
    exact (L.isFramedLinkBand.injective i j t s (ht.trans he.symm)).1
  rcases core_cases hx with ⟨p, hp, p1, p2, -⟩ | ⟨θ, hθ, hp⟩ | ⟨θ, hθ, hp⟩
  · exact D.not_mem_range_curve hmeet ho hu _ ⟨t, ht.trans (D.map_box hp p1 p2)⟩
  · exact ho (hband _ _ (D.over.range_band ▸ mem_range_self (D.overParam θ))
      (D.map_over (Ioo_subset_Icc_self hθ) hp).symm)
  · exact hu (hband _ _ (D.under.range_band ▸ mem_range_self (D.underParam θ))
      (D.map_under (Ioo_subset_Icc_self hθ) hp).symm)

end CrossingData

variable [I.Boundaryless] [T2Space M]

/-- **Crossings of two components are plumbings.** When the two points over the centre of the
chart of a crossing lie on different components, the crossing has an embedded thickened punctured
torus. -/
theorem nonempty_crossingEmbedding {o : ManifoldOrientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} {K : Set (TangentBundle I M)} {L : FramedLink I M}
    (hφ : IsPositiveEmbedding o φ) (hL : AgreesWith φ K crossingModel L)
    (hne : ∀ i, φ (overLine 0) ∈ range (L.curve i) → φ 0 ∉ range (L.curve i)) :
    Nonempty (CrossingEmbedding o φ K L) := by
  classical
  obtain ⟨D⟩ := nonempty_crossingData hφ hL hne
  set F := φ ∘ trimMap
  have hF : IsPositiveEmbedding o F := isPositiveEmbedding_trimmed hφ
  have hmeet : CrossingData.MeetsInCrossing L F := fun q hq p hp =>
    (eq_of_proj_trimmed hφ hL hq hp).1
  -- the components away from the crossing
  set T : Finset (Fin L.numComponents) := {D.over.index, D.under.index}ᶜ
  set e : Fin T.card → Fin L.numComponents := fun k => T.equivFin.symm k
  have he : Injective e := Subtype.val_injective.comp T.equivFin.symm.injective
  have her : range e = ({D.over.index, D.under.index}ᶜ : Set _) := by
    rw [show e = Subtype.val ∘ T.equivFin.symm from rfl, range_comp, Equiv.range_eq_univ,
      image_univ, Subtype.range_coe]
    ext i
    simp [T, and_comm]
  have hne' : ∀ k, e k ≠ D.over.index ∧ e k ≠ D.under.index := fun k => by
    have h := her.subset (mem_range_self k)
    simpa [not_or] using h
  let C : FramedLink I M := ⟨_, fun k => L.band (e k), ⟨fun _ => L.isFramedLinkBand.smooth _,
    fun _ => L.isFramedLinkBand.periodic _, fun _ _ s t h =>
      ⟨he (L.isFramedLinkBand.injective _ _ s t h).1, (L.isFramedLinkBand.injective _ _ s t h).2⟩,
    fun _ t => L.isFramedLinkBand.independent _ t⟩⟩
  -- an open set round the image of the core, away from the other components
  have hsm := D.contMDiffOn_map hF.2.1
  have hopen : IsOpen (puncturedInclusion ⁻¹' D.domain) :=
    D.isOpen_domain.preimage contMDiff_puncturedInclusion.continuous
  have hK : IsCompact (D.map '' core (cos (1 / 4)) (1 / 8)) :=
    (isCompact_core (by linarith [cos_pos_of_mem_Ioo (show (1 / 4 : ℝ) ∈ Ioo (-(π / 2)) (π / 2)
      from ⟨by linarith [two_le_pi], by linarith [two_le_pi]⟩)])
                 (by norm_num)).image_of_continuousOn
      (hsm.continuousOn.mono D.core_subset_domain)
  have hKC : Disjoint (D.map '' core (cos (1 / 4)) (1 / 8)) C.image := by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ hC
    obtain ⟨k, t, ht⟩ := FramedLink.mem_image.1 hC
    exact D.map_not_mem_range_curve hmeet (hne' k).1 (hne' k).2 hx ⟨t, ht⟩
  obtain ⟨U, V, hU, hV, hKU, hCV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact hK C.isCompact_image hKC
  obtain ⟨Φ, hΦ, hΦinj, hΦo, hrange, hfam⟩ := exists_embedding_of_core
    (by linarith [neg_one_le_cos (1 / 4), cos_pos_of_mem_Ioo (show (1 / 4 : ℝ) ∈
      Ioo (-(π / 2)) (π / 2) from ⟨by linarith [two_le_pi], by linarith [two_le_pi]⟩)])
    (by norm_num) hopen D.core_subset_domain hsm (D.injOn_map hF.1.injective hmeet)
    (fun x hx => D.preservesOrientationAt_map hF hx) hU (mapsTo_iff_image_subset.2 hKU)
  have hCU : Disjoint C.image (closure U) :=
    ((hUV.closure_left hV).symm.mono_left hCV)
  have hCrange : Disjoint C.image (closure (range Φ)) := hCU.mono_right (closure_mono hrange)
  have hover : range (fun t => tangentMap torusModel I D.map
      (crossingLink.band (0 : Fin 2) t)) = range (L.band D.over.index) :=
    (D.range_tangentMap_over hF.2.1).trans D.over.range_band
  have hunder : range (fun t => tangentMap torusModel I D.map
      (crossingLink.band (1 : Fin 2) t)) = range (L.band D.under.index) :=
    (D.range_tangentMap_under hF.2.1).trans D.under.range_band
  have hcentre : φ 0 ∈ range (L.curve D.under.index) := by
    obtain ⟨t, ht⟩ : D.under.band (D.under.param 0) ∈ range (L.band D.under.index) :=
      D.under.range_band ▸ mem_range_self _
    refine ⟨t, (congrArg TotalSpace.proj (ht.trans (D.under.band_param 0))).trans ?_⟩
    show φ (trimMap (underLine 0)) = φ 0
    rw [trimMap_eq_self (fun i => by fin_cases i <;> norm_num [underLine]),
      show underLine 0 = 0 by simp [underLine]]
  refine ⟨⟨Φ, hΦ, hΦinj, hΦo, D.map, D.over.index, D.under.index, D.index_ne, hcentre, C, e,
      he, her,
    fun _ => rfl, hCrange, hover, hunder, fun P hP => ?_, fun {S P Q} hS hP hQ => ?_⟩⟩
  · obtain ⟨Ψ, hΨ, hΨN, h0, h1⟩ := hfam P hP
    refine ⟨Ψ, hΨ.append (FramedLink.isSmoothFamily_const C) fun s => disjoint_left.2
      fun x hx hxC => ?_, h0, h1⟩
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    exact hCU.notMem_of_mem_left hxC (subset_closure (hΨN i (s, t)))
  -- outside the chart the link is the image of the axes beside the other components
  set A := tangentMap torusModel I D.map '' outsideWindow ∪ C.support
  have hLsupp : L.support = A ∪ localPiece F crossingModel := by
    have h1 : L.support = tangentMap torusModel I D.map '' crossingLink.support ∪ C.support := by
      simp only [FramedLink.support, image_iUnion, ← range_comp]
      ext q
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨i, hq⟩
        by_cases ho : i = D.over.index
        · exact .inl ⟨(0 : Fin 2), hover.symm ▸ ho ▸ hq⟩
        by_cases hu : i = D.under.index
        · exact .inl ⟨(1 : Fin 2), hunder.symm ▸ hu ▸ hq⟩
        obtain ⟨k, rfl⟩ := her.symm.subset (show i ∈ _ by simp [ho, hu])
        exact .inr ⟨k, hq⟩
      · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
        · fin_cases k
          · exact ⟨_, hover.subset hk⟩
          · exact ⟨_, hunder.subset hk⟩
        · exact ⟨e k, hk⟩
    rw [h1, agreesWith_crossingLink.2, image_union, D.image_localPiece hF.2.1]
    exact union_right_comm _ _ _
  have hL' := hL.trimmed hφ isStandardModel_crossingModel
  have hAout : ∀ q ∈ A, q.proj ∉ F '' modelBox := by
    rintro q (⟨r, hr, rfl⟩ | hq) ⟨p, hp, hpq⟩
    · have hr' : r.proj ∈ core (cos (1 / 4)) (1 / 8) := by
        refine image_subset_core agreesWith_crossingLink ⟨r, ?_, rfl⟩
        rw [agreesWith_crossingLink.2]
        exact .inl hr
      have hp' : D.map (puncturedChart p) = F p :=
        congrArg TotalSpace.proj (D.tangentMap_map_puncturedChart hF.2.1 hp)
      exact agreesWith_crossingLink.1.notMem_of_mem_left ⟨r, hr, rfl⟩ ⟨p, hp,
        D.injOn_map hF.1.injective hmeet (puncturedChart_mem_core hp) hr' (hp'.trans hpq)⟩
    · obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hq
      exact D.not_mem_range_curve hmeet (hne' k).1 (hne' k).2 p ⟨t, hpq.symm⟩
  have hsplit : ∀ q, q ∈ K ∪ outerPiece I φ ↔ q ∈ A := fun q => by
    have hout : q ∈ K ∪ outerPiece I φ → q.proj ∉ F '' modelBox := fun hq =>
      hL'.1.notMem_of_mem_left ⟨q, hq, rfl⟩
    have hin : q ∈ localPiece (I := I) F crossingModel → q.proj ∈ F '' modelBox := by
      rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp.2, rfl⟩
    have h := Set.ext_iff.1 (hL'.2.symm.trans hLsupp) q
    simp only [mem_union] at h hout ⊢
    constructor
    · exact fun hq => (h.1 (.inl hq)).resolve_right fun h' => hout hq (hin h')
    · exact fun hq => (h.2 (.inl hq)).resolve_right fun h' => hAout q hq (hin h')
  rw [(hQ.trimmed hφ hS).2, Set.ext hsplit, hP.2, image_union, D.image_localPiece hF.2.1]
  exact union_right_comm _ _ _

namespace CrossingEmbedding

variable {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}
  {K : Set (TangentBundle I M)} {L : FramedLink I M} (D : CrossingEmbedding o φ K L)

omit [I.Boundaryless] [T2Space M] in
lemma disjoint_image (P : FramedLink torusModel (punctured × openUnitInterval)) :
    Disjoint (P.map D.contMDiff D.injective D.isOrientationPreserving.injective_mfderiv).image
      D.spectators.image :=
  P.disjoint_image_map _ _ _ (D.disjoint_closure.mono_right subset_closure)

omit [I.Boundaryless] in
/-- The image of a diagram in the torus beside the other components is isotopic to the link with
the same model at the crossing. -/
theorem isIsotopic_union {S : Set (EuclideanSpace ℝ (Fin 3))}
    {P P' : FramedLink torusModel (punctured × openUnitInterval)} {Q : FramedLink I M}
    (hS : IsStandardModel S) (hP : AgreesWith puncturedChart outsideWindow S P)
    (hQ : AgreesWith φ K S Q) (hPP' : P'.IsIsotopic P) :
    ((P'.map D.contMDiff D.injective D.isOrientationPreserving.injective_mfderiv).union D.spectators
      (D.disjoint_image P')).IsIsotopic Q := by
  obtain ⟨Ψ, hΨ, h0, h1⟩ := D.exists_family P (image_subset_core hP)
  refine .trans _ _ _ (hPP'.map_union _ _ _ _ (D.disjoint_closure.mono_right subset_closure)) ?_
  refine .trans _ _ _ (FramedLink.isIsotopic_of_band_eq (L' := hΨ.member 1) (Equiv.refl _)
    fun k => ?_) (.trans _ _ _ (.symm _ _ hΨ.isIsotopic) (FramedLink.isIsotopic_of_support_eq ?_))
  · funext t
    show Fin.append Ψ (fun k (p : ℝ × ℝ) => D.spectators.band k p.2) k (1, t) = Fin.append
      (fun k t => tangentMap torusModel I D.toFun (P.band k t)) D.spectators.band k t
    induction k using Fin.addCases with
    | left k =>
      refine (congrFun (Fin.append_left Ψ _ k) (1, t)).trans ((h1 k t).trans ?_)
      exact (congrFun (Fin.append_left (fun k t => tangentMap torusModel I D.toFun (P.band k t))
        D.spectators.band k) t).symm
    | right k =>
      refine (congrFun (Fin.append_right Ψ _ k) (1, t)).trans ?_
      exact (congrFun (Fin.append_right (fun k t => tangentMap torusModel I D.toFun (P.band k t))
        D.spectators.band k) t).symm
  · rw [D.support_eq hS hP hQ]
    show (⋃ k, range fun t =>
      Fin.append Ψ (fun k (p : ℝ × ℝ) => D.spectators.band k p.2) k (0, t)) = _
    simp only [FramedLink.support, image_iUnion, ← range_comp]
    ext q
    simp only [mem_iUnion, mem_union, mem_range, comp_apply]
    constructor
    · rintro ⟨k, t, rfl⟩
      induction k using Fin.addCases with
      | left k => exact .inl ⟨k, t, by simp [h0]⟩
      | right k => exact .inr ⟨k, t, by simp⟩
    · rintro (⟨k, t, rfl⟩ | ⟨k, t, rfl⟩)
      · exact ⟨Fin.castAdd _ k, t, by simp [h0]⟩
      · exact ⟨Fin.natAdd _ k, t, by simp⟩

end CrossingEmbedding

end Canon.Skein.Plumbing

end
