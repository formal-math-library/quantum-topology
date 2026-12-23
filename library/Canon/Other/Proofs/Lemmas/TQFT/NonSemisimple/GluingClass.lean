import Canon.Other.Proofs.Lemmas.Manifold.HalfLine
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Relative.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Compact
import Canon.Other.Proofs.TQFT.NonSemisimple.CobordismCategory

/-!
# The class of a glued cobordism is unique

When two decorated cobordisms are glued along their common surface, a class of the complement of
the glued graph relative to the base points of all three surfaces is determined by its restrictions
to the two halves: each point of the seam is joined inside it to a base point, and near the seam the
complement is pushed into it along the collars.

## Main results

* `Canon.DecoratedSurface.exists_joinedIn_basePoint`;
* `Canon.DecoratedCobordism.eq_of_restrict_halves`, from
  `Canon.DecoratedCobordism.eq_of_restrict_halves_off`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon

namespace DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] (S : DecoratedSurface r)

/-- A point off the marked points is joined off them to a base point. -/
theorem exists_joinedIn_basePoint {y : S.surface.carrier} (hy : y ∉ S.points) :
    ∃ i, JoinedIn S.pointsᶜ y (S.basePoint i) := by
  have : LocallyPathConnectedSpace S.surface.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.surface.carrier
  obtain ⟨i, hi⟩ := S.bijective_component.2 (ConnectedComponents.mk y)
  have hb : S.basePoint i ∈ connectedComponent y := by
    rw [← ConnectedComponents.coe_eq_coe.1 hi]
    exact mem_connectedComponent
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    exact_mod_cast Nat.one_lt_two
  have hC : IsConnected (connectedComponent y \ S.points) :=
    ⟨⟨y, mem_connectedComponent, hy⟩, isPreconnected_diff_finite hrank
      isOpen_connectedComponent isPreconnected_connectedComponent (finite_range _)⟩
  have hP := (isOpen_connectedComponent.sdiff
    (finite_range _).isClosed).isConnected_iff_isPathConnected.1 hC
  exact ⟨i, (hP.joinedIn y ⟨mem_connectedComponent, hy⟩ _
    ⟨hb, fun ⟨k, hk⟩ ↦ S.point_ne_basePoint k i hk⟩).mono fun _ h ↦ h.2⟩

end DecoratedSurface

namespace DecoratedCobordism

open Canon.Manifold

variable {r : ℕ} [r.AtLeastTwo] {S T U : DecoratedSurface r}

/-- A point of a collar moved towards the boundary. -/
def sinkCollar {X : Type} (t : I) (u : X × EuclideanHalfSpace 1) :
    X × EuclideanHalfSpace 1 :=
  (u.1, halfLineMk ((1 - (t : ℝ)) * halfLineCoord u.2))

@[simp] lemma sinkCollar_zero {X : Type} (u : X × EuclideanHalfSpace 1) :
    sinkCollar (0 : I) u = u := by
  simp [sinkCollar]

@[simp] lemma sinkCollar_one {X : Type} (u : X × EuclideanHalfSpace 1) :
    sinkCollar (1 : I) u = (u.1, 0) := by
  simp [sinkCollar, halfLineMk_of_nonpos le_rfl]

lemma sinkCollar_boundary {X : Type} (t : I) (x : X) :
    sinkCollar t (x, (0 : EuclideanHalfSpace 1)) = (x, 0) := by
  simp [sinkCollar, halfLineMk_of_nonpos le_rfl]

lemma halfLineCoord_sinkCollar_le {X : Type} (t : I) (u : X × EuclideanHalfSpace 1) :
    halfLineCoord (sinkCollar t u).2 ≤ halfLineCoord u.2 := by
  have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
  have h2 : 1 - (t : ℝ) ≤ 1 := by linarith [t.2.1]
  show halfLineCoord (halfLineMk _) ≤ _
  rw [halfLineCoord_mk, max_eq_left (mul_nonneg h1 (halfLineCoord_nonneg _))]
  exact mul_le_of_le_one_left (halfLineCoord_nonneg _) h2

lemma continuous_sinkCollar {X : Type} [TopologicalSpace X] :
    Continuous fun q : I × (X × EuclideanHalfSpace 1) ↦ sinkCollar q.1 q.2 :=
  continuous_snd.fst.prodMk (continuous_halfLineMk.comp
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_halfLineCoord.comp continuous_snd.snd)))

section Halves

variable (M₁ : DecoratedCobordism S T) (M₂ : DecoratedCobordism T U)

/-- A point of the outgoing surface is in the graph just when it is marked. -/
lemma outFace_mem_image_iff (y : T.surface.carrier) :
    M₁.bordism.outFace y ∈ M₁.graph.image ↔ y ∈ T.points :=
  ⟨fun h ↦ by_contra fun hy ↦ M₁.outFace_notMem_image hy h,
    fun hy ↦ (M₁.image_inter_boundary.ge (Or.inr ⟨y, hy, rfl⟩)).1⟩

/-- A point of the incoming surface is in the graph just when it is marked. -/
lemma inFace_mem_image_iff (y : T.surface.carrier) :
    M₂.bordism.inFace y ∈ M₂.graph.image ↔ y ∈ T.points :=
  ⟨fun h ↦ by_contra fun hy ↦ M₂.inFace_notMem_image hy h,
    fun hy ↦ (M₂.image_inter_boundary.ge (Or.inl ⟨y, hy, rfl⟩)).1⟩

variable {M₁ M₂} {X : Type} {j₁ : M₁.Carrier → X} {j₂ : M₂.Carrier → X} (hi₁ : Injective j₁)
  (hi₂ : Injective j₂) (hn : range j₁ ∩ range j₂ = j₁ '' M₁.bordism.outBoundary)
  (hface : ∀ y, j₁ (M₁.bordism.outFace y) = j₂ (M₂.bordism.inFace y))

include hi₁ hi₂ hn hface

/-- The two halves of a glued space meet only in the common surface. -/
lemma eq_faces_of_eq {p : M₁.Carrier} {q : M₂.Carrier} (h : j₁ p = j₂ q) :
    ∃ y, p = M₁.bordism.outFace y ∧ q = M₂.bordism.inFace y := by
  obtain ⟨-, ⟨y, rfl⟩, e⟩ := hn.le ⟨mem_range_self p, q, h.symm⟩
  exact ⟨y, (hi₁ e).symm, hi₂ ((hface y).symm.trans (e.trans h)).symm⟩

/-- The first half meets the glued graph in its own graph. -/
lemma apply_left_mem_iff {p : M₁.Carrier} :
    j₁ p ∈ j₁ '' M₁.graph.image ∪ j₂ '' M₂.graph.image ↔ p ∈ M₁.graph.image := by
  refine ⟨?_, fun h ↦ Or.inl ⟨p, h, rfl⟩⟩
  rintro (⟨p', hp', e⟩ | ⟨q, hq, e⟩)
  · exact hi₁ e ▸ hp'
  · obtain ⟨y, rfl, rfl⟩ := eq_faces_of_eq hi₁ hi₂ hn hface e.symm
    exact (M₁.outFace_mem_image_iff y).2 ((M₂.inFace_mem_image_iff y).1 hq)

/-- The second half meets the glued graph in its own graph. -/
lemma apply_right_mem_iff {q : M₂.Carrier} :
    j₂ q ∈ j₁ '' M₁.graph.image ∪ j₂ '' M₂.graph.image ↔ q ∈ M₂.graph.image := by
  refine ⟨?_, fun h ↦ Or.inr ⟨q, h, rfl⟩⟩
  rintro (⟨p, hp, e⟩ | ⟨q', hq', e⟩)
  · obtain ⟨y, rfl, rfl⟩ := eq_faces_of_eq hi₁ hi₂ hn hface e
    exact (M₂.inFace_mem_image_iff y).2 ((M₁.outFace_mem_image_iff y).1 hp)
  · exact hi₂ e ▸ hq'

end Halves

/-- When two cobordisms are glued along their common surface, a class of the complement of closed
sets of the halves that meet the surface in the marked points, relative to all base points, is
determined by its restrictions to the two halves. -/
theorem eq_of_restrict_halves_off {M₁ : DecoratedCobordism S T} {M₂ : DecoratedCobordism T U}
    {M : DecoratedCobordism S U} {j₁ : M₁.Carrier → M.Carrier} {j₂ : M₂.Carrier → M.Carrier}
    (hj₁ : Continuous j₁) (hi₁ : Injective j₁) (hj₂ : Continuous j₂) (hi₂ : Injective j₂)
    (hu : range j₁ ∪ range j₂ = univ) (hn : range j₁ ∩ range j₂ = j₁ '' M₁.bordism.outBoundary)
    (hface : ∀ y, j₁ (M₁.bordism.outFace y) = j₂ (M₂.bordism.inFace y))
    (hin : ∀ x, j₁ (M₁.bordism.inFace x) = M.bordism.inFace x)
    (hout : ∀ z, j₂ (M₂.bordism.outFace z) = M.bordism.outFace z)
    {G : Set M.Carrier} {G₁ : Set M₁.Carrier} {G₂ : Set M₂.Carrier} (hGc : IsClosed G)
    (hG : G = j₁ '' G₁ ∪ j₂ '' G₂) (hG₁ : ∀ y, M₁.bordism.outFace y ∈ G₁ ↔ y ∈ T.points)
    (hG₂ : ∀ y, M₂.bordism.inFace y ∈ G₂ ↔ y ∈ T.points)
    {A : Type} [AddCommGroup A]
    (c c' : RelativeCohomologyOne ↥Gᶜ A
      (Subtype.val ⁻¹' (M.basePoints ∪ j₁ '' (M₁.bordism.outFace '' range T.basePoint))))
    (f₁ : C(↥G₁ᶜ, ↥Gᶜ)) (hf₁ : ∀ p, (f₁ p : M.Carrier) = j₁ p.1)
    (h₁ : MapsTo f₁ (Subtype.val ⁻¹' M₁.basePoints) (Subtype.val ⁻¹'
      (M.basePoints ∪ j₁ '' (M₁.bordism.outFace '' range T.basePoint))))
    (f₂ : C(↥G₂ᶜ, ↥Gᶜ)) (hf₂ : ∀ p, (f₂ p : M.Carrier) = j₂ p.1)
    (h₂ : MapsTo f₂ (Subtype.val ⁻¹' M₂.basePoints) (Subtype.val ⁻¹'
      (M.basePoints ∪ j₁ '' (M₁.bordism.outFace '' range T.basePoint))))
    (e₁ : RelativeCohomologyOne.map f₁ h₁ c = RelativeCohomologyOne.map f₁ h₁ c')
    (e₂ : RelativeCohomologyOne.map f₂ h₂ c = RelativeCohomologyOne.map f₂ h₂ c') : c = c' := by
  classical
  have hseam : ∀ p q, j₁ p = j₂ q →
      ∃ y, p = M₁.bordism.outFace y ∧ q = M₂.bordism.inFace y :=
    fun p q ↦ eq_faces_of_eq hi₁ hi₂ hn hface
  have hmem₁ : ∀ p, j₁ p ∈ G ↔ p ∈ G₁ := fun p ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ hG ▸ Or.inl ⟨p, h, rfl⟩⟩
    rcases hG.subset h with ⟨p', hp', e⟩ | ⟨q, hq, e⟩
    · exact hi₁ e ▸ hp'
    · obtain ⟨y, rfl, rfl⟩ := hseam _ _ e.symm
      exact (hG₁ y).2 ((hG₂ y).1 hq)
  have hmem₂ : ∀ q, j₂ q ∈ G ↔ q ∈ G₂ := fun q ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ hG ▸ Or.inr ⟨q, h, rfl⟩⟩
    rcases hG.subset h with ⟨p, hp, e⟩ | ⟨q', hq', e⟩
    · obtain ⟨y, rfl, rfl⟩ := hseam _ _ e
      exact (hG₂ y).2 ((hG₁ y).1 hp)
    · exact hi₂ e ▸ hq'
  have hc₁ := hj₁.isClosedEmbedding hi₁
  have hc₂ := hj₂.isClosedEmbedding hi₂
  have hf₁c : IsClosedEmbedding f₁ := by
    convert (hc₁.restrictPreimage Gᶜ).comp (Homeomorph.setCongr
      (show G₁ᶜ = j₁ ⁻¹' Gᶜ from
        Set.ext fun p ↦ not_congr (hmem₁ p).symm)).isClosedEmbedding
    exact funext fun p ↦ Subtype.ext (hf₁ p)
  have hf₂c : IsClosedEmbedding f₂ := by
    convert (hc₂.restrictPreimage Gᶜ).comp (Homeomorph.setCongr
      (show G₂ᶜ = j₂ ⁻¹' Gᶜ from
        Set.ext fun q ↦ not_congr (hmem₂ q).symm)).isClosedEmbedding
    exact funext fun q ↦ Subtype.ext (hf₂ q)
  have hr₁ : ∀ z : ↥Gᶜ, (z : M.Carrier) ∈ range j₁ → z ∈ range f₁ := fun z ⟨p, hp⟩ ↦
    ⟨⟨p, fun h ↦ z.2 (hp ▸ (hmem₁ p).2 h)⟩, Subtype.ext ((hf₁ _).trans hp)⟩
  have hr₂ : ∀ z : ↥Gᶜ, (z : M.Carrier) ∈ range j₂ → z ∈ range f₂ := fun z ⟨q, hq⟩ ↦
    ⟨⟨q, fun h ↦ z.2 (hq ▸ (hmem₂ q).2 h)⟩, Subtype.ext ((hf₂ _).trans hq)⟩
  refine RelativeCohomologyOne.eq_of_closed_halves f₁ f₂ hf₁c hf₂c ?_ h₁ h₂ ?_ ?_ ?_ ?_ c c' e₁ e₂
  · exact eq_univ_of_forall fun z ↦ (hu.ge (mem_univ z.1)).imp (hr₁ z) (hr₂ z)
  · intro p hp
    have hp' : j₁ p.1 ∈ M.basePoints ∪ j₁ '' (M₁.bordism.outFace '' range T.basePoint) :=
      hf₁ p ▸ hp
    rcases hp' with (⟨x, hx, e⟩ | ⟨z, -, e⟩) | ⟨_, hy, e⟩
    · exact Or.inl ⟨x, hx, hi₁ ((hin x).trans e)⟩
    · obtain ⟨y, -, hy⟩ := hseam _ _ ((hout z).trans e).symm
      exact absurd hy.symm (M₂.bordism.inFace_ne_outFace y z)
    · exact Or.inr (hi₁ e ▸ hy)
  · intro q hq
    have hq' : j₂ q.1 ∈ M.basePoints ∪ j₁ '' (M₁.bordism.outFace '' range T.basePoint) :=
      hf₂ q ▸ hq
    rcases hq' with (⟨x, -, e⟩ | ⟨z, hz, e⟩) | ⟨_, ⟨y, hy, rfl⟩, e⟩
    · obtain ⟨y, hy, -⟩ := hseam _ _ ((hin x).trans e)
      exact absurd hy (M₁.bordism.inFace_ne_outFace x y)
    · exact Or.inr ⟨z, hz, hi₂ ((hout z).trans e)⟩
    · exact Or.inl ⟨y, hy, hi₂ ((hface y).symm.trans e)⟩
  · intro p q h
    obtain ⟨y, hp, hq⟩ := hseam p.1 q.1
      ((hf₁ p).symm.trans ((congrArg Subtype.val h).trans (hf₂ q)))
    obtain ⟨i, hi⟩ := T.exists_joinedIn_basePoint
      (y := y) fun hy ↦ p.2 (hp ▸ (hG₁ y).2 hy)
    let b : T.Punctured := ⟨T.basePoint i, hi.target_mem⟩
    let o₁ : C(T.Punctured, ↥G₁ᶜ) := ⟨fun x ↦ ⟨M₁.bordism.outFace x, (hG₁ _).not.2 x.2⟩,
      (M₁.bordism.continuous_outFace.comp continuous_subtype_val).subtype_mk _⟩
    let o₂ : C(T.Punctured, ↥G₂ᶜ) := ⟨fun x ↦ ⟨M₂.bordism.inFace x, (hG₂ _).not.2 x.2⟩,
      (M₂.bordism.continuous_inFace.comp continuous_subtype_val).subtype_mk _⟩
    refine ⟨o₁ b, o₂ b,
      { toFun := fun t ↦ o₁ ⟨hi.somePath t, hi.somePath_mem t⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext ((congrArg M₁.bordism.outFace hi.somePath.source).trans hp.symm)
        target' := Subtype.ext (congrArg M₁.bordism.outFace hi.somePath.target) },
      { toFun := fun t ↦ o₂ ⟨hi.somePath t, hi.somePath_mem t⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext ((congrArg M₂.bordism.inFace hi.somePath.source).trans hq.symm)
        target' := Subtype.ext (congrArg M₂.bordism.inFace hi.somePath.target) },
      Or.inr ⟨_, ⟨i, rfl⟩, rfl⟩, Or.inl ⟨_, ⟨i, rfl⟩, rfl⟩,
      fun t ↦ Subtype.ext ((hf₁ _).trans (Eq.trans (hface _) (hf₂ (o₂ _)).symm))⟩
  · rintro z ⟨⟨p, hp⟩, q, hq⟩
    obtain ⟨y, hpy, hqy⟩ := hseam p.1 q.1
      ((hf₁ p).symm.trans ((congrArg Subtype.val (hp.trans hq.symm)).trans (hf₂ q)))
    have : Nonempty T.surface.Collar := ⟨(y, 0)⟩
    let k₁ : T.surface.Collar → M.Carrier := j₁ ∘ M₁.bordism.outCollar
    let k₂ : T.surface.Collar → M.Carrier := j₂ ∘ M₂.bordism.inCollar
    have hk₁ : IsEmbedding k₁ :=
      hc₁.isEmbedding.comp M₁.bordism.isOpenEmbedding_outCollar.isEmbedding
    have hk₂ : IsEmbedding k₂ :=
      hc₂.isEmbedding.comp M₂.bordism.isOpenEmbedding_inCollar.isEmbedding
    have hO : IsOpen (k₁ ⁻¹' Gᶜ ∩ k₂ ⁻¹' Gᶜ) :=
      (hk₁.continuous.isOpen_preimage _ hGc.isOpen_compl).inter
        (hk₂.continuous.isOpen_preimage _ hGc.isOpen_compl)
    have hzy : (z : M.Carrier) = k₁ (y, 0) := by
      rw [← hp, hf₁, hpy]; rfl
    have hyO : (y, (0 : EuclideanHalfSpace 1)) ∈
        k₁ ⁻¹' Gᶜ ∩ k₂ ⁻¹' Gᶜ :=
      ⟨show k₁ (y, 0) ∈ Gᶜ from hzy ▸ z.2,
        show k₂ (y, 0) ∈ Gᶜ from (show (z : M.Carrier) = k₂ (y, 0) from
          hzy.trans (hface y)) ▸ z.2⟩
    obtain ⟨V, W, hV, hW, hyV, h0W, hVW⟩ := isOpen_prod_iff.1 hO y 0 hyO
    obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ s : ℝ, |s| < ε → halfLineMk s ∈ W := by
      have h : halfLineMk ⁻¹' W ∈ 𝓝 (0 : ℝ) := continuous_halfLineMk.continuousAt.preimage_mem_nhds
        (by rw [halfLineMk_of_nonpos le_rfl]; exact hW.mem_nhds h0W)
      obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 h
      exact ⟨ε, hε, fun s hs ↦ h (by simpa using hs)⟩
    let B : Set T.surface.Collar := V ×ˢ {s | halfLineCoord s < ε}
    have hBo : IsOpen B := hV.prod (isOpen_lt continuous_halfLineCoord continuous_const)
    have hBW : ∀ u ∈ B, k₁ u ∉ G ∧ k₂ u ∉ G := fun u hu' ↦ by
      refine hVW ⟨hu'.1, ?_⟩
      rw [← halfLineMk_coord u.2]
      exact hball _ (by rw [abs_of_nonneg (halfLineCoord_nonneg _)]; exact hu'.2)
    have hBs : ∀ t, ∀ u ∈ B, sinkCollar t u ∈ B := fun t u hu' ↦
      ⟨hu'.1, (halfLineCoord_sinkCollar_le t u).trans_lt hu'.2⟩
    let U₀ : Set M.Carrier :=
      (j₁ '' (M₁.bordism.outCollar '' B)ᶜ ∪ j₂ '' (M₂.bordism.inCollar '' B)ᶜ)ᶜ
    have hU₀ : IsOpen U₀ :=
      ((hc₁.isClosedMap _
          (M₁.bordism.isOpenEmbedding_outCollar.isOpenMap _ hBo).isClosed_compl).union
        (hc₂.isClosedMap _
          (M₂.bordism.isOpenEmbedding_inCollar.isOpenMap _ hBo).isClosed_compl)).isOpen_compl
    have hyB : (y, (0 : EuclideanHalfSpace 1)) ∈ B := ⟨hyV, by simpa using hε⟩
    have hzU : (z : M.Carrier) ∈ U₀ := by
      rw [hzy]
      rintro (⟨p', hp', e⟩ | ⟨q', hq', e⟩)
      · exact hp' ⟨_, hyB, (hi₁ e).symm⟩
      · obtain ⟨y', hy₁, hy₂⟩ := hseam _ _ e.symm
        obtain rfl : y = y' := M₁.bordism.injective_outFace hy₁
        exact hq' ⟨_, hyB, hy₂.symm⟩
    have hU₁ : ∀ w ∈ U₀, w ∈ range j₁ → w ∈ k₁ '' B := by
      rintro w hw ⟨p', rfl⟩
      by_contra h'
      exact hw (Or.inl ⟨p', fun ⟨u, hu', e⟩ ↦ h' ⟨u, hu', congrArg j₁ e⟩, rfl⟩)
    have hU₂ : ∀ w ∈ U₀, w ∈ range j₂ → w ∈ k₂ '' B := by
      rintro w hw ⟨q', rfl⟩
      by_contra h'
      exact hw (Or.inr ⟨q', fun ⟨u, hu', e⟩ ↦ h' ⟨u, hu', congrArg j₂ e⟩, rfl⟩)
    let F : I → M.Carrier → M.Carrier := fun t w ↦
      if w ∈ range j₁ then k₁ (sinkCollar t (invFun k₁ w)) else k₂ (sinkCollar t (invFun k₂ w))
    have hF₁ : ∀ t u, F t (k₁ u) = k₁ (sinkCollar t u) := fun t u ↦ by
      simp only [F]
      rw [if_pos ⟨_, rfl⟩, leftInverse_invFun hk₁.injective u]
    have hF₂ : ∀ t u, F t (k₂ u) = k₂ (sinkCollar t u) := fun t u ↦ by
      by_cases h : k₂ u ∈ range j₁
      · obtain ⟨p', hp'⟩ := h
        obtain ⟨y', -, hy'⟩ := hseam _ _ hp'
        obtain rfl : u = (y', 0) := M₂.bordism.isOpenEmbedding_inCollar.injective hy'
        have e : k₂ (y', 0) = k₁ (y', 0) := (hface y').symm
        rw [e, hF₁, sinkCollar_boundary]
        exact e.symm
      · simp only [F]
        rw [if_neg h, leftInverse_invFun hk₂.injective u]
    let N : Set ↥Gᶜ := Subtype.val ⁻¹' U₀
    have hcase : ∀ v : N, (∃ u ∈ B, k₁ u = v.1.1) ∨ ∃ u ∈ B, k₂ u = v.1.1 := fun v ↦
      (hu.ge (mem_univ v.1.1)).imp (hU₁ _ v.2) (hU₂ _ v.2)
    have hmem : ∀ (t : I) (v : N), F t v.1.1 ∈ Gᶜ := fun t v ↦ by
      rcases hcase v with ⟨u, hu', e⟩ | ⟨u, hu', e⟩
      · rw [← e, hF₁]; exact (hBW _ (hBs t u hu')).1
      · rw [← e, hF₂]; exact (hBW _ (hBs t u hu')).2
    have hinv : ∀ {k : T.surface.Collar → M.Carrier}, IsEmbedding k →
        ContinuousOn (invFun k) (range k) := fun {k} hk ↦ by
      rw [continuousOn_iff_continuous_domRestrict]
      refine hk.toHomeomorph.symm.continuous.congr fun w ↦ ?_
      obtain ⟨u, rfl⟩ := hk.toHomeomorph.surjective w
      rw [Homeomorph.symm_apply_apply]
      exact (leftInverse_invFun hk.injective u).symm
    have hFc : Continuous fun v : I × N ↦ F v.1 v.2.1.1 := by
      have hval : Continuous fun v : I × N ↦ v.2.1.1 :=
        continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
      rw [← continuousOn_univ, show (univ : Set (I × N)) =
        (fun v ↦ v.2.1.1) ⁻¹' range j₁ ∪ (fun v ↦ v.2.1.1) ⁻¹' range j₂ by
          rw [← preimage_union, hu, preimage_univ]]
      refine ContinuousOn.union_of_isClosed ?_ ?_ (hc₁.isClosed_range.preimage hval)
        (hc₂.isClosed_range.preimage hval)
      · refine (hk₁.continuous.comp continuous_sinkCollar).comp_continuousOn
          (continuousOn_fst.prodMk ((hinv hk₁).comp hval.continuousOn fun v hv ↦
            image_subset_range _ _ (hU₁ _ v.2.2 hv))) |>.congr fun v hv ↦ ?_
        exact if_pos hv
      · refine (hk₂.continuous.comp continuous_sinkCollar).comp_continuousOn
          (continuousOn_fst.prodMk ((hinv hk₂).comp hval.continuousOn fun v hv ↦
            image_subset_range _ _ (hU₂ _ v.2.2 hv))) |>.congr fun v hv ↦ ?_
        obtain ⟨u, -, e⟩ := hU₂ _ v.2.2 hv
        show F v.1 v.2.1.1 = k₂ (sinkCollar v.1 (invFun k₂ v.2.1.1))
        rw [← e, hF₂, leftInverse_invFun hk₂.injective u]
    refine ⟨N, (hU₀.preimage continuous_subtype_val).mem_nhds hzU,
      ⟨fun v ↦ ⟨F v.1 v.2.1.1, hmem v.1 v.2⟩, hFc.subtype_mk _⟩, fun v ↦ ?_, fun v ↦ ?_,
      fun v ↦ ?_⟩
    · apply Subtype.ext
      show F 0 v.1.1 = v.1.1
      rcases hcase v with ⟨u, -, e⟩ | ⟨u, -, e⟩ <;> rw [← e]
      · rw [hF₁, sinkCollar_zero]
      · rw [hF₂, sinkCollar_zero]
    · refine hr₁ _ ?_
      show F 1 v.1.1 ∈ range j₁
      rcases hcase v with ⟨u, -, e⟩ | ⟨u, -, e⟩ <;> rw [← e]
      · exact ⟨_, (hF₁ _ _).symm⟩
      · refine ⟨M₁.bordism.outFace u.1, ?_⟩
        rw [hF₂, sinkCollar_one]
        exact hface u.1
    · rcases hcase v with ⟨u, -, e⟩ | ⟨u, -, e⟩
      · left; intro t; refine hr₁ _ ?_
        show F t v.1.1 ∈ range j₁
        rw [← e, hF₁]
        exact ⟨_, rfl⟩
      · right; intro t; refine hr₂ _ ?_
        show F t v.1.1 ∈ range j₂
        rw [← e, hF₂]
        exact ⟨_, rfl⟩

/-- When two cobordisms are glued along their common surface, a class of the complement of the
glued graph relative to all base points is determined by its restrictions to the two halves. -/
theorem eq_of_restrict_halves {M₁ : DecoratedCobordism S T} {M₂ : DecoratedCobordism T U}
    {M : DecoratedCobordism S U} {j₁ : M₁.Carrier → M.Carrier} {j₂ : M₂.Carrier → M.Carrier}
    (hj₁ : Continuous j₁) (hi₁ : Injective j₁) (hj₂ : Continuous j₂) (hi₂ : Injective j₂)
    (hu : range j₁ ∪ range j₂ = univ) (hn : range j₁ ∩ range j₂ = j₁ '' M₁.bordism.outBoundary)
    (hface : ∀ y, j₁ (M₁.bordism.outFace y) = j₂ (M₂.bordism.inFace y))
    (hin : ∀ x, j₁ (M₁.bordism.inFace x) = M.bordism.inFace x)
    (hout : ∀ z, j₂ (M₂.bordism.outFace z) = M.bordism.outFace z)
    (hG : M.graph.image = j₁ '' M₁.graph.image ∪ j₂ '' M₂.graph.image)
    {A : Type} [AddCommGroup A]
    (c c' : RelativeCohomologyOne M.Complement A
      (Subtype.val ⁻¹' (M.basePoints ∪ j₁ '' (M₁.bordism.outFace '' range T.basePoint))))
    (f₁ : C(M₁.Complement, M.Complement)) (hf₁ : ∀ p, (f₁ p : M.Carrier) = j₁ p.1)
    (h₁ : MapsTo f₁ (Subtype.val ⁻¹' M₁.basePoints) (Subtype.val ⁻¹'
      (M.basePoints ∪ j₁ '' (M₁.bordism.outFace '' range T.basePoint))))
    (f₂ : C(M₂.Complement, M.Complement)) (hf₂ : ∀ p, (f₂ p : M.Carrier) = j₂ p.1)
    (h₂ : MapsTo f₂ (Subtype.val ⁻¹' M₂.basePoints) (Subtype.val ⁻¹'
      (M.basePoints ∪ j₁ '' (M₁.bordism.outFace '' range T.basePoint))))
    (e₁ : RelativeCohomologyOne.map f₁ h₁ c = RelativeCohomologyOne.map f₁ h₁ c')
    (e₂ : RelativeCohomologyOne.map f₂ h₂ c = RelativeCohomologyOne.map f₂ h₂ c') : c = c' :=
  eq_of_restrict_halves_off hj₁ hi₁ hj₂ hi₂ hu hn hface hin hout
    M.graph.isCompact_image.isClosed hG M₁.outFace_mem_image_iff M₂.inFace_mem_image_iff
    c c' f₁ hf₁ h₁ f₂ hf₂ h₂ e₁ e₂

end DecoratedCobordism

end Canon

end
