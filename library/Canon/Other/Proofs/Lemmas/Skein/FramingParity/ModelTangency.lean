import Canon.Other.Proofs.Lemmas.Skein.FramingParity.LiftedLink
import Canon.Other.Proofs.Lemmas.Skein.Grading
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.LocalModels
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Framed lines of the local models

Inside a positively embedded cube with vertical framing the framed lines of a link are images of
pairs of a model point and a direction in the horizontal plane, which form a simply connected
space. Two links that agree outside the cube have the same framed lines there.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein.FrameParity

/-- The horizontal unit vector at an angle. -/
def direction (θ : ℝ) : E3 := modelPoint (Real.cos θ) (Real.sin θ) 0

lemma direction_add_pi (θ : ℝ) : direction (θ + π) = -direction θ :=
  ((eq_modelPoint_iff (p := -direction θ)).2
    ⟨by simp [direction], by simp [direction], by simp [direction]⟩).symm

lemma eq_smul_direction_add {d : E3} {θ c : ℝ} (h0 : d 0 = c * Real.cos θ)
    (h1 : d 1 = c * Real.sin θ) : d = c • direction θ + d 2 • vertical := by
  ext i
  fin_cases i <;> simp [direction, vertical, h0, h1]

lemma linearIndependent_vertical_direction (θ : ℝ) :
    LinearIndependent ℝ ![vertical, direction θ] :=
  linearIndependent_of_inner_eq_zero (by simp [vertical])
    (fun h => by
      have h0 := congrArg (· 0) h
      have h1 := congrArg (· 1) h
      simp [direction] at h0 h1
      simpa [h0, h1] using Real.cos_sq_add_sin_sq θ)
    (by simp [vertical, direction, EuclideanSpace.inner_single_left])

variable {o : ManifoldOrientation (𝓡 3) E3} {φ : E3 → E3}

lemma contDiff_of_isPositiveEmbedding (hφ : IsPositiveEmbedding o φ) : ContDiff ℝ ∞ φ :=
  hφ.2.1.contDiff

lemma injective_fderiv (hφ : IsPositiveEmbedding o φ) (p : E3) :
    Function.Injective (fderiv ℝ φ p) := by
  have h := (hφ.bijective_mfderiv p).injective
  rwa [mfderiv_eq_fderiv] at h

lemma linearIndependent_chart (hφ : IsPositiveEmbedding o φ) (p : E3) (θ : ℝ) :
    LinearIndependent ℝ ![fderiv ℝ φ p vertical, fderiv ℝ φ p (direction θ)] := by
  have h := (linearIndependent_vertical_direction θ).map' (fderiv ℝ φ p).toLinearMap
    (LinearMap.ker_eq_bot.2 (injective_fderiv hφ p))
  rw [show ![fderiv ℝ φ p vertical, fderiv ℝ φ p (direction θ)] =
    (fderiv ℝ φ p).toLinearMap ∘ ![vertical, direction θ] from funext fun i => by
      fin_cases i <;> rfl]
  exact h

/-- The framed line of a model point and a horizontal direction in a chart. -/
def chartLine (hφ : IsPositiveEmbedding o φ) : C(E3 × ℝ, framedLines) :=
  ⟨fun x => framedLine (φ x.1) (linearIndependent_chart hφ x.1 x.2), by
    have hD : Continuous fun x : E3 × ℝ => fderiv ℝ φ x.1 :=
      ((contDiff_of_isPositiveEmbedding hφ).continuous_fderiv (by simp)).comp continuous_fst
    have hd : Continuous fun x : E3 × ℝ => direction x.2 :=
      continuous_modelPoint (by fun_prop) (by fun_prop) continuous_const
    have hv : Continuous fun x : E3 × ℝ => fderiv ℝ φ x.1 vertical :=
      hD.clm_apply continuous_const
    refine Continuous.subtype_mk (((contDiff_of_isPositiveEmbedding hφ).continuous.comp
      continuous_fst).prodMk (hv.prodMk ?_)) _
    exact continuous_frameArray_comp hv (hD.clm_apply hd)
      fun x => linearIndependent_chart hφ x.1 x.2⟩

/-- A half turn of the direction. -/
def halfTurn : C(E3 × ℝ, E3 × ℝ) := ⟨fun x => (x.1, x.2 + π), by fun_prop⟩

lemma chartLine_halfTurn (hφ : IsPositiveEmbedding o φ) (x : E3 × ℝ) :
    chartLine hφ (halfTurn x) = chartLine hφ x := by
  have h : frameArray (fderiv ℝ φ x.1 vertical) (fderiv ℝ φ x.1 (direction (x.2 + π))) =
      frameArray (fderiv ℝ φ x.1 vertical) (fderiv ℝ φ x.1 (direction x.2)) := by
    rw [direction_add_pi, map_neg]
    simpa using frameArray_add_smul (fderiv ℝ φ x.1 vertical) (fderiv ℝ φ x.1 (direction x.2))
      (c := -1) (by norm_num) 0
  exact Subtype.ext (congrArg (fun G => (φ x.1, fderiv ℝ φ x.1 vertical, G)) h)

/-- The monodromy of a half turn does not depend on where it is made. -/
lemma gain_halfTurn (hφ : IsPositiveEmbedding o φ) (x : E3 × ℝ) :
    gain (chartLine hφ) x (halfTurn x) = gain (chartLine hφ) 0 (halfTurn 0) := by
  have h : (chartLine hφ).comp halfTurn = chartLine hφ :=
    ContinuousMap.ext (chartLine_halfTurn hφ)
  have e : ∀ p q, gain (chartLine hφ) (halfTurn p) (halfTurn q) = gain (chartLine hφ) p q :=
    fun p q => by
      conv_rhs => rw [← h]
      simp only [gain, transport_comp]
  rw [← gain_mul _ x 0 (halfTurn x), ← gain_mul _ 0 (halfTurn 0) (halfTurn x), e,
    mul_comm (gain (chartLine hφ) 0 (halfTurn 0)), ← mul_assoc, gain_mul]
  simp [gain]

/-- The monodromy of a half turn squares to `-1`. -/
theorem gain_halfTurn_sq (hφ : IsPositiveEmbedding o φ) :
    gain (chartLine hφ) 0 (halfTurn 0) ^ 2 = -1 := by
  have hq := isQuotientCoveringMap_frameMap
  obtain ⟨s₀, hs₀⟩ := hq.surjective (retract (chartLine hφ 0))
  obtain ⟨S, ⟨-, hS⟩, -⟩ := hq.isCoveringMap.existsUnique_continuousMap_lifts
    (retractMap.comp (chartLine hφ)) 0 s₀ hs₀
  have hS' : ∀ x, frameMap (S x) = retract (chartLine hφ x) := congrFun hS
  have hback := (chartLine_halfTurn hφ 0).symm
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (hq.apply_eq_iff_mem_orbit.1
    ((hS' (halfTurn 0)).trans ((congrArg retract hback.symm).trans (hS' 0).symm)))
  have hcD : Continuous fun x : E3 × ℝ => fderiv ℝ φ x.1 :=
    ((contDiff_of_isPositiveEmbedding hφ).continuous_fderiv (by simp)).comp continuous_fst
  let v : C(E3 × ℝ, E3) := ⟨fun x => fderiv ℝ φ x.1 vertical, hcD.clm_apply continuous_const⟩
  let T : C(E3 × ℝ, E3) := ⟨fun x => fderiv ℝ φ x.1 (direction x.2),
    hcD.clm_apply (continuous_modelPoint (by fun_prop) (by fun_prop) continuous_const)⟩
  have hF : ∀ y, (S y).frame = frameArray (v y) (T y) := fun y => by
    have h := congrArg Subtype.val (hS' y)
    rw [show chartLine hφ y = framedLine _ (linearIndependent_chart hφ y.1 y.2) from rfl,
      retract_framedLine] at h
    exact h
  have hsq := sq_eq_of_lift S v T (fun y => linearIndependent_chart hφ y.1 y.2) hF (y₀ := 0)
    (y₁ := halfTurn 0) (σ := -1) (by norm_num) rfl
    (by simp only [T, halfTurn, ContinuousMap.coe_mk, direction_add_pi, map_neg, neg_smul,
      one_smul])
    hg.symm
  rw [gain_eq_inv_of_lift _ S hS' hback hg.symm]
  simp only [Subgroup.coe_inv, Units.val_inv_eq_inv_val, inv_pow, hsq]
  norm_num

/-- A curve with values in a model, seen in the chart, has velocity in the span of a given
horizontal direction and the vertical. -/
def HasTangency (α : ℝ → E3) (ϑ : ℝ → ℝ) : Prop :=
  ∀ (u : ℝ → E3) (t₀ s : ℝ) (d : E3), HasDerivAt u d t₀ → (∀ᶠ t in 𝓝 t₀, u t ∈ range α) →
    u t₀ = α s → ∃ c e : ℝ, d = c • direction (ϑ s) + e • vertical

lemma frameArray_of_combination {q : E3} {θ c e : ℝ} {T : E3}
    (hT : T = fderiv ℝ φ q (c • direction θ + e • vertical))
    (hind : LinearIndependent ℝ ![fderiv ℝ φ q vertical, T]) :
    frameArray (fderiv ℝ φ q vertical) T =
      frameArray (fderiv ℝ φ q vertical) (fderiv ℝ φ q (direction θ)) := by
  have hc : c ≠ 0 := fun h => by
    subst h
    have := (LinearIndependent.pair_iff.1 hind e (-1) (by simp [hT])).2
    norm_num at this
  rw [hT, map_add, map_smul, map_smul, frameArray_add_smul _ _ hc]

variable {K : Set (TangentBundle (𝓡 3) E3)} {S : Set E3} {L L' : FramedLink (𝓡 3) E3}

/-- The framed lines of a link that lie over the image of the cube. -/
def overBox (φ : E3 → E3) : Set framedLines := {p | p.1.1 ∈ φ '' modelBox}

lemma mem_image_liftLink {p : framedLines} :
    p ∈ (liftLink L).image ↔ ∃ i t, framedLine (L.curve i t) (independent_framing L i t) = p := by
  rw [FramedLink.mem_image]
  exact ⟨fun ⟨i, t, h⟩ => ⟨i, t, (curve_liftLink L i t).symm.trans h⟩,
    fun ⟨i, t, h⟩ => ⟨i, t, (curve_liftLink L i t).trans h⟩⟩

/-- Over each point of a link lies one framed line of its lift. -/
lemma eq_of_fst_eq {p q : framedLines} (hp : p ∈ (liftLink L).image)
    (hq : q ∈ (liftLink L).image) (h : p.1.1 = q.1.1) : p = q := by
  obtain ⟨i, s, rfl⟩ := mem_image_liftLink.1 hp
  obtain ⟨j, t, rfl⟩ := mem_image_liftLink.1 hq
  obtain ⟨rfl, k, rfl⟩ := L.isFramedLinkBand.injective i j s t h
  have hk := ((liftLink L).periodic_curve i).int_mul k s
  rw [mul_one, curve_liftLink, curve_liftLink] at hk
  exact hk.symm

lemma exists_of_mem_image {x : E3} (hx : x ∈ L.image) :
    ∃ p ∈ (liftLink L).image, p.1.1 = x := by
  obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
  exact ⟨framedLine _ (independent_framing L i t), mem_image_liftLink.2 ⟨i, t, rfl⟩, rfl⟩

lemma framing_of_agreesWith (hφ : IsPositiveEmbedding o φ) (h : AgreesWith φ K S L)
    {i : Fin L.numComponents} {t : ℝ} {q : E3} (hq : q ∈ modelBox) (e : φ q = L.curve i t) :
    framing L i t = fderiv ℝ φ q vertical := by
  have hb : L.band i t ∈ L.support := mem_iUnion.2 ⟨i, t, rfl⟩
  rw [h.2] at hb
  rcases hb with hb | ⟨q', hq', hband⟩
  · exact absurd ⟨q, hq, e⟩ (h.1.notMem_of_mem_left (mem_image_of_mem _ hb))
  · have hq'' : q' = q := hφ.1.injective ((congrArg Bundle.TotalSpace.proj hband).trans e.symm)
    subst hq''
    have := congrArg (fun p : TangentBundle (𝓡 3) E3 => (p.2 : E3)) hband
    refine this.symm.trans ?_
    simp [tangentMap, mfderiv_eq_fderiv]
    rfl

lemma mem_piece_of_mem (hφ : IsPositiveEmbedding o φ) (h : AgreesWith φ K S L) {q : E3}
    (hq : q ∈ modelBox) (hL : φ q ∈ L.image) : q ∈ S := by
  rw [image_of_agreesWith h] at hL
  rcases hL with hL | ⟨q', hq', e⟩
  · exact absurd ⟨q, hq, rfl⟩ (h.1.notMem_of_mem_left hL)
  · exact hφ.1.injective e ▸ hq'.1

lemma tangent_of_eventually_chart (hφ : IsPositiveEmbedding o φ) {i : Fin L.numComponents}
    {t₀ : ℝ} {q : E3} (e : φ q = L.curve i t₀) :
    ∃ (u : ℝ → E3) (d : E3), u t₀ = q ∧ HasDerivAt u d t₀ ∧
      (∀ᶠ t in 𝓝 t₀, φ (u t) = L.curve i t) ∧ tangent L i t₀ = fderiv ℝ φ q d := by
  have hc : MDifferentiableAt 𝓘(ℝ) (𝓡 3) (L.curve i) t₀ :=
    (L.contMDiff_curve i t₀).mdifferentiableAt (by simp)
  let u : ℝ → E3 := fun t => Function.invFun φ (L.curve i t)
  have hev : ∀ᶠ t in 𝓝 t₀, φ (u t) = L.curve i t :=
    (hc.continuousAt.eventually_mem (hφ.1.isOpen_range.mem_nhds ⟨q, e⟩)).mono
      fun t ht => Function.invFun_eq ht
  have hu0 : u t₀ = q := hφ.1.injective (hev.self_of_nhds.trans e.symm)
  have hu : ContinuousAt u t₀ :=
    hφ.1.isInducing.continuousAt_iff.2 (hc.continuousAt.congr (hev.mono fun t ht => ht.symm))
  have hd := (hφ.differentiableAt_comp_left_inverse hc hu hev).hasDerivAt
  refine ⟨u, deriv u t₀, hu0, hd, hev, ?_⟩
  have h1 := ((contDiff_of_isPositiveEmbedding hφ).differentiable (by simp)
    (u t₀)).hasFDerivAt.comp_hasDerivAt t₀ hd
  rw [hu0] at h1
  exact (h1.congr_of_eventuallyEq (hev.mono fun t ht => ht.symm)).deriv

variable {α β : C(ℝ, E3)} {ϑ η : C(ℝ, ℝ)}

/-- Over a point where the model is one curve the framed line of a link is that of the curve. -/
lemma framedLine_of_subset (hφ : IsPositiveEmbedding o φ) (h : AgreesWith φ K S L) {T : Set E3}
    (hT : IsClosed T) (hS : S ∩ modelBox ⊆ range α ∪ T) {s : ℝ} (hbox : α s ∈ modelBox)
    (hsT : α s ∉ T) (hα : HasTangency α ϑ) {i : Fin L.numComponents} {t₀ : ℝ}
    (e : φ (α s) = L.curve i t₀) :
    framedLine (L.curve i t₀) (independent_framing L i t₀) = chartLine hφ (α s, ϑ s) := by
  obtain ⟨u, d, hu0, hu, hev, hd'⟩ := tangent_of_eventually_chart hφ e
  have hmem : ∀ᶠ t in 𝓝 t₀, u t ∈ range α := by
    have h1 : ∀ᶠ t in 𝓝 t₀, u t ∈ modelBox ∩ Tᶜ := by
      refine hu.continuousAt.eventually_mem ((isOpen_modelBox.inter hT.isOpen_compl).mem_nhds ?_)
      rw [hu0]
      exact ⟨hbox, hsT⟩
    filter_upwards [h1, hev] with t ht htL
    exact (hS ⟨mem_piece_of_mem hφ h ht.1 (htL ▸ FramedLink.mem_image.2 ⟨i, t, rfl⟩), ht.1⟩
      ).resolve_right ht.2
  obtain ⟨c, c', hd⟩ := hα u t₀ s d hu hmem hu0
  have hv := framing_of_agreesWith hφ h hbox e
  refine Subtype.ext (Prod.ext e.symm (Prod.ext hv ?_))
  show frameArray (framing L i t₀) (tangent L i t₀) = frameArray _ _
  rw [hv]
  refine frameArray_of_combination (hd'.trans (by rw [hd])) ?_
  rw [← hv]
  exact independent_framing L i t₀

lemma framedLine_of_mem_left (hφ : IsPositiveEmbedding o φ) (h : AgreesWith φ K S L)
    (hS : S ∩ modelBox = α '' Ioo 0 1 ∪ β '' Ioo 0 1) (hαβ : Disjoint (α '' Icc 0 1) (β '' Icc 0 1))
    (hα : HasTangency α ϑ) {i : Fin L.numComponents} {t₀ s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (e : φ (α s) = L.curve i t₀) :
    framedLine (L.curve i t₀) (independent_framing L i t₀) = chartLine hφ (α s, ϑ s) :=
  framedLine_of_subset hφ h (isCompact_Icc.image β.continuous).isClosed
    (hS ▸ union_subset_union (image_subset_range _ _) (image_mono Ioo_subset_Icc_self))
    (hS.symm ▸ .inl (mem_image_of_mem α hs) : α s ∈ S ∩ modelBox).2
    (hαβ.notMem_of_mem_left (mem_image_of_mem α (Ioo_subset_Icc_self hs))) hα e

/-- The lifted arcs of a link that agrees with a model of two arcs. -/
def liftArc (α : C(ℝ, E3)) (ϑ : C(ℝ, ℝ)) : C(ℝ, E3 × ℝ) := ⟨fun s => (α s, ϑ s), by fun_prop⟩

/-- A link agreeing with a model of two arcs lifts to a link of two arcs over the cube. -/
theorem isTwoArcLink_liftLink (hφ : IsPositiveEmbedding o φ) (h : AgreesWith φ K S L)
    (hS : S ∩ modelBox = α '' Ioo 0 1 ∪ β '' Ioo 0 1) (hα : InjOn α (Icc 0 1))
    (hβ : InjOn β (Icc 0 1)) (hαβ : ∀ u v, α u ≠ β v)
    (hends : ∀ p ∈ ({α 0, α 1, β 0, β 1} : Set E3), p ∉ modelBox) (htα : HasTangency α ϑ)
    (htβ : HasTangency β η) :
    IsTwoArcLink (chartLine hφ) (overBox φ) ((liftLink L).image ∩ (overBox φ)ᶜ) (liftLink L)
      (liftArc α ϑ 0) (liftArc α ϑ 1) (liftArc β η 0) (liftArc β η 1) (liftArc α ϑ)
      (liftArc β η) := by
  have hdisj : Disjoint (α '' Icc 0 1) (β '' Icc 0 1) :=
    Set.disjoint_left.2 fun _ ⟨u, _, hu⟩ ⟨v, _, hv⟩ => hαβ u v (hu.trans hv.symm)
  have hS' : S ∩ modelBox = β '' Ioo 0 1 ∪ α '' Ioo 0 1 := hS.trans (union_comm _ _)
  have hopen : IsOpen (overBox φ) :=
    (hφ.1.isOpenMap _ isOpen_modelBox).preimage
      (continuous_fst.comp (continuous_subtype_val (p := (· ∈ framedLines))))
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun u hu v hv e => hα hu hv (hφ.1.injective
    (congrArg (fun p : framedLines => p.1.1) e)), fun u hu v hv e => hβ hu hv (hφ.1.injective
    (congrArg (fun p : framedLines => p.1.1) e)), ?_, fun u hu => ⟨α u, ?_, rfl⟩,
    fun u hu => ⟨β u, ?_, rfl⟩, ?_, disjoint_compl_left.mono_left inter_subset_right,
    (isClosed_image _).inter hopen.isClosed_compl⟩
  · refine subset_antisymm (fun p hp => ?_) (union_subset inter_subset_left ?_)
    · by_cases hbox : p ∈ overBox φ
      · obtain ⟨q, hq, hqe⟩ := hbox
        obtain ⟨i, t, rfl⟩ := mem_image_liftLink.1 hp
        have hqe : φ q = L.curve i t := hqe
        have hmem : q ∈ S ∩ modelBox :=
          ⟨mem_piece_of_mem hφ h hq (hqe ▸ FramedLink.mem_image.2 ⟨i, t, rfl⟩), hq⟩
        rw [hS] at hmem
        rcases hmem with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
        · exact .inr (.inl ⟨s, hs, (framedLine_of_mem_left hφ h hS hdisj htα hs hqe).symm⟩)
        · exact .inr (.inr ⟨s, hs, (framedLine_of_mem_left hφ h hS' hdisj.symm htβ hs hqe).symm⟩)
      · exact .inl ⟨hp, hbox⟩
    · rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · have hm : φ (α s) ∈ L.image := by
          rw [image_of_agreesWith h, hS]
          exact .inr (mem_image_of_mem φ (.inl (mem_image_of_mem α hs)))
        obtain ⟨i, t, e⟩ := FramedLink.mem_image.1 hm
        exact mem_image_liftLink.2
          ⟨i, t, framedLine_of_mem_left hφ h hS hdisj htα hs e.symm⟩
      · have hm : φ (β s) ∈ L.image := by
          rw [image_of_agreesWith h, hS]
          exact .inr (mem_image_of_mem φ (.inr (mem_image_of_mem β hs)))
        obtain ⟨i, t, e⟩ := FramedLink.mem_image.1 hm
        exact mem_image_liftLink.2
          ⟨i, t, framedLine_of_mem_left hφ h hS' hdisj.symm htβ hs e.symm⟩
  · exact Set.disjoint_left.2 fun _ ⟨u, _, hu⟩ ⟨v, _, hv⟩ =>
      hαβ u v (hφ.1.injective (congrArg (fun p : framedLines => p.1.1) (hu.trans hv.symm)))
  · exact (hS.symm ▸ .inl (mem_image_of_mem α hu) : α u ∈ S ∩ modelBox).2
  · exact (hS.symm ▸ .inr (mem_image_of_mem β hu) : β u ∈ S ∩ modelBox).2
  · rintro _ ⟨x, hx, rfl⟩ ⟨q, hq, e⟩
    have e' : q = x.1 := hφ.1.injective e
    refine hends x.1 ?_ (e' ▸ hq)
    simp only [liftArc, ContinuousMap.coe_mk, mem_insert_iff, mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> simp

/-! ### Agreement outside the cube -/

/-- Where two links have the same points their velocities are parallel. -/
theorem exists_tangent_eq_smul {i : Fin L.numComponents} {j : Fin L'.numComponents} {t₀ u₀ : ℝ}
    (hx : L'.curve j u₀ = L.curve i t₀) (hnear : ∀ᶠ t in 𝓝 t₀, L.curve i t ∈ L'.image) :
    ∃ c : ℝ, c ≠ 0 ∧ tangent L i t₀ = c • tangent L' j u₀ := by
  have hother : ∀ᶠ t in 𝓝 t₀, L.curve i t ∈ range (L'.curve j) := by
    have hclosed : IsClosed (⋃ k ∈ {k | k ≠ j}, range (L'.curve k)) :=
      (Set.toFinite _).isClosed_biUnion fun k _ => L'.isClosed_range_curve k
    have hnot : L.curve i t₀ ∉ ⋃ k ∈ {k | k ≠ j}, range (L'.curve k) := fun hm => by
      obtain ⟨k, hk, hm⟩ := mem_iUnion₂.1 hm
      exact (L'.disjoint_range_curve hk).notMem_of_mem_left hm (hx ▸ mem_range_self u₀)
    filter_upwards [hnear, (L.contMDiff_curve i).continuous.continuousAt.eventually_mem
      (hclosed.isOpen_compl.mem_nhds hnot)] with t h1 h2
    obtain ⟨k, w, hw⟩ := FramedLink.mem_image.1 h1
    by_contra hne
    exact h2 (mem_iUnion₂.2 ⟨k, fun hk => hne (by subst hk; exact ⟨w, hw⟩), w, hw⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hother
  let cut : C(ℝ, ℝ) := ⟨fun s => t₀ + min (ε / 2) (max (-(ε / 2)) s), by fun_prop⟩
  have hcut : ∀ s, dist (cut s) t₀ < ε := fun s => by
    have h1 := min_le_left (ε / 2) (max (-(ε / 2)) s)
    have h2 : -(ε / 2) ≤ min (ε / 2) (max (-(ε / 2)) s) := le_min (by linarith) (le_max_left _ _)
    simp only [cut, ContinuousMap.coe_mk, Real.dist_eq, add_sub_cancel_left, abs_lt]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨θ, hθ0, hθ⟩ := (isCircuit_curveMap L' j).exists_lift ((curveMap L i).comp cut)
    (by rintro _ ⟨s, rfl⟩; exact hball (hcut s)) (a := u₀) (by
      simp [cut, curveMap, hx, min_eq_right (half_pos hε).le,
        max_eq_right (neg_nonpos.2 (half_pos hε).le)])
  obtain ⟨ψ, hψ, hψ'⟩ := exists_contMDiffAt_leftInverse (L'.contMDiff_curve j)
    (L'.curveVelocity_ne_zero j u₀)
  let w : ℝ → ℝ := fun t => θ (t - t₀)
  have hw0 : w t₀ = u₀ := by simp [w, hθ0]
  have hwc : ContinuousAt w t₀ := (θ.continuous.comp (by fun_prop)).continuousAt
  have hwe : ∀ᶠ t in 𝓝 t₀, L'.curve j (w t) = L.curve i t := by
    filter_upwards [Metric.ball_mem_nhds t₀ (half_pos hε)] with t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    refine (hθ (t - t₀)).trans ?_
    simp [curveMap, cut, min_eq_right ht.2.le, max_eq_right (show -(ε / 2) ≤ t - t₀ by linarith)]
  have hψd : DifferentiableAt ℝ (fun t => ψ (L.curve i t)) t₀ := by
    have h := (hx ▸ hψ).mdifferentiableAt (I := 𝓡 3) (by simp)
    exact mdifferentiableAt_iff_differentiableAt.1
      (h.comp t₀ ((L.contMDiff_curve i t₀).mdifferentiableAt (by simp)))
  have hwd : DifferentiableAt ℝ w t₀ := hψd.congr_of_eventuallyEq (by
    filter_upwards [hwe, hwc.eventually (hw0 ▸ hψ')] with t h1 h2
    rw [← h1, h2])
  have hd : tangent L i t₀ = deriv w t₀ • tangent L' j u₀ := by
    have h1 := (((contDiff_curve L' j).differentiable (by simp) (w t₀)).hasDerivAt).scomp t₀
      hwd.hasDerivAt
    rw [hw0] at h1
    exact (h1.congr_of_eventuallyEq (hwe.mono fun t ht => ht.symm)).deriv
  refine ⟨_, fun h0 => ?_, hd⟩
  have h := (independent_framing L i t₀).ne_zero 1
  rw [h0, zero_smul] at hd
  exact h (by simpa using hd)

/-- Outside the cube, away from the ends, the framed lines of a link are those of every link that
agrees with it there. -/
theorem mem_liftLink_of_agreesWith {S' T : Set E3} (h : AgreesWith φ K S L)
    (h' : AgreesWith φ K S' L') (hT : IsClosed (φ '' T)) (hST : S ∩ modelBox ⊆ T) {p : framedLines}
    (hp : p ∈ (liftLink L).image) (hK : p.1.1 ∈ Bundle.TotalSpace.proj '' K)
    (hpT : p.1.1 ∉ φ '' T) : p ∈ (liftLink L').image := by
  obtain ⟨i, t₀, rfl⟩ := mem_image_liftLink.1 hp
  obtain ⟨⟨x, v⟩, hb, rfl : x = L.curve i t₀⟩ := hK
  obtain ⟨j, u₀, hj⟩ := mem_iUnion.1 (show (⟨L.curve i t₀, v⟩ : TangentBundle (𝓡 3) E3) ∈
    L'.support from h'.2.symm ▸ .inl hb)
  obtain ⟨i', t', hi⟩ := mem_iUnion.1 (show (⟨L.curve i t₀, v⟩ : TangentBundle (𝓡 3) E3) ∈
    L.support from h.2.symm ▸ .inl hb)
  have hi₁ : (L.band i' t').proj = (L.band i t₀).proj :=
    (congrArg (fun q : TangentBundle (𝓡 3) E3 => q.proj) hi).trans rfl
  obtain ⟨rfl, k, hk⟩ := L.isFramedLinkBand.injective i' i t' t₀ hi₁
  have hv : L.band i' t₀ = L'.band j u₀ := by
    rw [hj, ← hi, hk]
    simpa using (L.isFramedLinkBand.periodic i').int_mul k t'
  have hnear : ∀ᶠ t in 𝓝 t₀, L.curve i' t ∈ L'.image := by
    filter_upwards [(L.contMDiff_curve i').continuous.continuousAt.eventually_mem
      (hT.isOpen_compl.mem_nhds hpT)] with t ht
    have hm : L.curve i' t ∈ L.image := FramedLink.mem_image.2 ⟨i', t, rfl⟩
    rw [image_of_agreesWith h] at hm
    rw [image_of_agreesWith h']
    exact .inl (hm.resolve_right fun hm' => ht (image_mono hST hm'))
  have hj₁ : L'.curve j u₀ = L.curve i' t₀ :=
    (congrArg (fun q : TangentBundle (𝓡 3) E3 => q.proj) hj).trans rfl
  obtain ⟨c, hc, hT'⟩ := exists_tangent_eq_smul hj₁ hnear
  refine mem_image_liftLink.2 ⟨j, u₀, Subtype.ext (Prod.ext hj₁ (Prod.ext ?_ ?_))⟩
  · exact (congrArg (fun q : TangentBundle (𝓡 3) E3 => (q.2 : E3)) hv).symm
  · show frameArray _ _ = frameArray (framing L i' t₀) (tangent L i' t₀)
    rw [show framing L i' t₀ = framing L' j u₀ from
      congrArg (fun q : TangentBundle (𝓡 3) E3 => (q.2 : E3)) hv, hT']
    have := frameArray_add_smul (framing L' j u₀) (tangent L' j u₀) hc 0
    simpa using this.symm

end Canon.Skein.FrameParity

end
