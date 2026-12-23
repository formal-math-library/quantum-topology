/-
Tests for plane charts, crossing charts and meridians.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Links3.Topology.PlaneCoordinates
import Canon.Published3.FourManifold.Meridian
import Canon.Published3.Topology.FlatChart
import Canon.Published3.Topology.PlaneChart
import Canon.TopManifold.FramedSurface
import Canon.TopManifold.Submanifold
import Canon.Topology.BranchedCover.Simple

/-!
# Plane charts and meridians: tests

The coordinate planes of `ℂ × ℂ`, the agreement with flat charts, with transverse intersections in
one point and with the meridians of a curve in a 3-manifold, the winding number of a meridian, and
sets without a plane chart.
-/

namespace Published3.PlaneChartSanity

open Topology

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]

/-! ### Plane charts -/

/-- Example. The identity is a plane chart of the plane `z = 0` in `ℂ × E`. -/
theorem isPlaneChart_plane : IsPlaneChart {p : ℂ × E | p.1 = 0} id :=
  ⟨.id, fun _ => Iff.rfl⟩

/-- Non-example. The whole space has no plane chart of codimension two. -/
theorem not_isPlaneChart_univ [Nonempty E] (e : ℂ × E → X) : ¬ IsPlaneChart Set.univ e := fun h =>
  one_ne_zero ((h.mem_iff (1, Classical.arbitrary E)).1 (Set.mem_univ _))

/-- Non-example. The inclusion of `ℂ × ℝ` in `ℂ × ℝ × ℝ` is no plane chart of the plane `z = 0`, as
its image is not open. -/
theorem not_isPlaneChart_inclusion :
    ¬ IsPlaneChart {p : ℂ × ℝ × ℝ | p.1 = 0} fun p : ℂ × ℝ => (p.1, p.2, (0 : ℝ)) := fun h => by
  have ho := (h.isOpenEmbedding.isOpen_range.preimage
    (by fun_prop : Continuous fun t : ℝ => ((0 : ℂ), (0 : ℝ), t)))
  have hs : (fun t : ℝ => ((0 : ℂ), (0 : ℝ), t)) ⁻¹'
      Set.range (fun p : ℂ × ℝ => (p.1, p.2, (0 : ℝ))) = {0} := by
    ext t
    simp [eq_comm]
  exact not_isOpen_singleton (0 : ℝ) (hs ▸ ho)

/-- Link. A plane chart of `K` with the model `ℂ × ℂ` is the inverse, in complex coordinates, of a
flat chart of `K` onto the whole of `ℝ⁴`, with `K` as a 2-dimensional submanifold. -/
theorem isPlaneChart_iff_flatChart {K : Set X} {e : ℂ × ℂ → X} :
    IsPlaneChart K e ↔ ∃ Φ : FlatChart 4 2 K, Φ.target = Set.univ ∧
      ∀ p, e p ∈ Φ.source ∧ Φ.toOpenPartialHomeomorph (e p) = planeCoordinates p := by
  have hplane (p : ℂ × ℂ) : p.1 = 0 ↔ planeCoordinates p ∈ TopManifold.coordPlane 4 2 := by
    simp [TopManifold.coordPlane, Fin.forall_fin_succ, planeCoordinates, Complex.ext_iff]
  constructor
  · intro he
    obtain ⟨Φ, hs, ht, hΦ⟩ := exists_chart_of_isOpenEmbedding he.isOpenEmbedding
    refine ⟨⟨Φ, chart_image_eq_of_mem_iff ?_⟩, ht, fun p => ⟨hs.superset ⟨p, rfl⟩, hΦ p⟩⟩
    rw [hs]
    rintro _ ⟨p, rfl⟩
    rw [he.mem_iff, hΦ, hplane]
  · rintro ⟨Φ, ht, h⟩
    have he : Φ.toOpenPartialHomeomorph.symm ∘ planeCoordinates = e := funext fun p => by
      rw [Function.comp_apply, ← (h p).2, Φ.left_inv (h p).1]
    refine ⟨he ▸ (Φ.symm.isOpenEmbedding ht).comp planeCoordinates.isOpenEmbedding, fun p => ?_⟩
    rw [mem_iff_of_chart_image_eq Φ.isFlatChart (h p).1, (h p).2, hplane]

/-- Link. A subset `K` of a space has a submanifold chart of type (α), with model `ℝ² ⊆ ℝ⁴`, at its
point `x` exactly when it has a plane chart with centre `x`. -/
theorem hasFlatChartAt_iff {K : Set X} {x : X} (hx : x ∈ K) :
    TopManifold.HasFlatChartAt 4 2 K x ↔ ∃ e : ℂ × ℂ → X, IsPlaneChart K e ∧ e (0, 0) = x := by
  constructor
  · rintro ⟨Φ, hxs, hΦ⟩
    obtain ⟨e, he, he0, h⟩ := exists_isOpenEmbedding_of_chart Φ hxs
    refine ⟨e, ⟨he, fun p => ?_⟩, he0⟩
    obtain ⟨hp, c, hc, hcp⟩ := h p
    have hx2 := (mem_iff_of_chart_image_eq hΦ hxs).1 hx
    rw [mem_iff_of_chart_image_eq hΦ hp, hcp]
    simp only [TopManifold.coordPlane, Set.mem_ofPred_eq, Fin.forall_fin_succ] at hx2 ⊢
    simp at hx2 ⊢
    simp [planeCoordinates, hx2, hc, Complex.ext_iff]
  · rintro ⟨e, he, rfl⟩
    obtain ⟨Φ, -, h⟩ := isPlaneChart_iff_flatChart.1 he
    exact ⟨Φ.toOpenPartialHomeomorph, (h _).1, Φ.isFlatChart⟩

/-! ### Crossing charts -/

/-- Example. The identity is a crossing chart of the two coordinate planes of `ℂ × ℂ`. -/
theorem isCrossingChart_planes :
    IsCrossingChart {p : ℂ × ℂ | p.1 = 0} {p : ℂ × ℂ | p.2 = 0} id :=
  ⟨isPlaneChart_plane, fun _ => Iff.rfl⟩

/-- Non-example. A plane does not cross itself. -/
theorem not_isCrossingChart_self {K : Set X} (e : ℂ × ℂ → X) : ¬ IsCrossingChart K K e := fun h =>
  one_ne_zero ((h.mem_right_iff (0, 1)).1 ((h.mem_iff _).2 rfl))

/-- Property. A crossing chart of `K` and `L` is a plane chart of `K` and, with its coordinates
exchanged, one of `L`. -/
theorem isCrossingChart_iff {K L : Set X} {e : ℂ × ℂ → X} :
    IsCrossingChart K L e ↔ IsPlaneChart K e ∧ IsPlaneChart L (e ∘ Prod.swap) :=
  ⟨fun h => ⟨h.toIsPlaneChart, h.isOpenEmbedding.comp (Homeomorph.prodComm ℂ ℂ).isOpenEmbedding,
    fun p => h.mem_right_iff p.swap⟩, fun h => ⟨h.1, fun p => h.2.mem_iff p.swap⟩⟩

/-- Property. In a crossing chart the two sets meet in its centre alone. -/
theorem inter_inter_range {K L : Set X} {e : ℂ × ℂ → X} (h : IsCrossingChart K L e) :
    K ∩ L ∩ Set.range e = {e (0, 0)} := by
  ext y
  constructor
  · rintro ⟨⟨hK, hL⟩, p, rfl⟩
    rw [h.mem_iff] at hK
    rw [h.mem_right_iff] at hL
    rw [show p = (0, 0) from Prod.ext hK hL]
    rfl
  · rintro rfl
    exact ⟨⟨(h.mem_iff _).2 rfl, (h.mem_right_iff _).2 rfl⟩, _, rfl⟩

/-- Link. Two subsets of a space meet transversely in exactly one point, in the sense of
`TopManifold.MeetOnceTransversely`, exactly when they have a crossing chart whose centre is their
only common point. -/
theorem meetOnceTransversely_iff {K L : Set X} : TopManifold.MeetOnceTransversely K L ↔
    ∃ e : ℂ × ℂ → X, IsCrossingChart K L e ∧ K ∩ L = {e (0, 0)} := by
  constructor
  · rintro ⟨x, hx, Φ, hxs, hK, hL⟩
    obtain ⟨e, he, he0, h⟩ := exists_isOpenEmbedding_of_chart Φ hxs
    have hxKL : x ∈ K ∩ L := hx ▸ rfl
    have hxK := (mem_iff_of_chart_image_eq hK hxs).1 hxKL.1
    have hxL := (mem_iff_of_chart_image_eq hL hxs).1 hxKL.2
    refine ⟨e, ⟨⟨he, fun p => ?_⟩, fun p => ?_⟩, he0 ▸ hx⟩
    · obtain ⟨hp, c, hc, hcp⟩ := h p
      rw [mem_iff_of_chart_image_eq hK hp, hcp]
      simp at hxK
      simp [planeCoordinates, hxK, hc, Complex.ext_iff]
    · obtain ⟨hp, c, hc, hcp⟩ := h p
      rw [mem_iff_of_chart_image_eq hL hp, hcp]
      simp at hxL
      simp [planeCoordinates, hxL, hc, Complex.ext_iff]
  · rintro ⟨e, he, h⟩
    obtain ⟨Φ, hs, ht, hΦ⟩ := exists_chart_of_isOpenEmbedding he.isOpenEmbedding
    refine ⟨_, h, Φ, hs ▸ ⟨_, rfl⟩, chart_image_eq_of_mem_iff ?_, chart_image_eq_of_mem_iff ?_⟩ <;>
      rw [hs] <;> rintro _ ⟨p, rfl⟩ <;> rw [hΦ]
    · rw [he.mem_iff]
      simp [planeCoordinates, Complex.ext_iff]
    · rw [he.mem_right_iff]
      simp [planeCoordinates, Complex.ext_iff]

/-- Non-example. Where two surfaces cross, their union has no plane chart. -/
theorem notMem_range_of_isCrossingChart {K L : Set X} {f : ℂ × ℂ → X} (hf : IsCrossingChart K L f)
    {e : ℂ × ℂ → X} (he : IsPlaneChart (K ∪ L) e) : f (0, 0) ∉ Set.range e := by
  rintro ⟨⟨z, w₀⟩, hw₀⟩
  have hKL : ∀ p, f p ∈ K ∪ L ↔ p.1 = 0 ∨ p.2 = 0 := fun p => by
    rw [Set.mem_union, hf.mem_iff, hf.mem_right_iff]
  obtain rfl : z = 0 := (he.mem_iff (z, w₀)).1 (hw₀ ▸ (hKL _).2 (Or.inl rfl))
  obtain ⟨r, hr, hrf⟩ : ∃ r > 0, ∀ w, dist w w₀ < r → e (0, w) ∈ Set.range f := by
    have : Set.range f ∈ 𝓝 (e (0, w₀)) := hw₀ ▸ hf.isOpenEmbedding.isOpen_range.mem_nhds ⟨_, rfl⟩
    have hc : Continuous fun w : ℂ => e (0, w) := he.isOpenEmbedding.continuous.comp (by fun_prop)
    obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds this)
    exact ⟨r, hr, fun w hw => h hw⟩
  let F : ℝ × Circle → X := fun q => e (0, w₀ + q.1 * q.2)
  have hF : Continuous F := he.isOpenEmbedding.continuous.comp (by fun_prop)
  have hpre : IsPreconnected (F '' (Set.Ioo 0 r ×ˢ Set.univ)) :=
    (isPreconnected_Ioo.prod isPreconnected_univ).image F hF.continuousOn
  have hF' : ∀ q ∈ Set.Ioo 0 r ×ˢ Set.univ, ∃ p : ℂ × ℂ, f p = F q ∧ (p.1 = 0 ∨ p.2 = 0) ∧
      (p.1 ≠ 0 ∨ p.2 ≠ 0) := by
    rintro ⟨t, u⟩ ⟨⟨ht0, htr⟩, -⟩
    obtain ⟨p, hp⟩ := hrf (w₀ + t * u) (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one]
      simpa [abs_of_pos ht0] using htr)
    refine ⟨p, hp, (hKL p).1 (hp ▸ (he.mem_iff _).2 rfl), ?_⟩
    by_contra! h
    rw [show p = (0, 0) from Prod.ext h.1 h.2, ← hw₀] at hp
    have := (Prod.ext_iff.1 (he.isOpenEmbedding.injective hp)).2
    simp [ht0.ne'] at this
  have hmem : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), p ≠ 0 → f p ∈ K ∪ L →
      f p ∈ F '' (Set.Ioo 0 r ×ˢ Set.univ) := by
    have hV : e '' {p | dist p.2 w₀ < r} ∈ 𝓝 (f 0) :=
      (he.isOpenEmbedding.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).mem_nhds
        ⟨(0, w₀), by simpa using hr, hw₀⟩
    filter_upwards [hf.isOpenEmbedding.continuous.continuousAt.preimage_mem_nhds hV]
    rintro p ⟨⟨z, w⟩, hw, hp⟩ hp0 hpKL
    obtain rfl : z = 0 := (he.mem_iff (z, w)).1 (hp ▸ hpKL)
    have hne : w - w₀ ≠ 0 := fun h => hp0 <| hf.isOpenEmbedding.injective <| by
      rw [← hp, sub_eq_zero.1 h, hw₀]
      rfl
    refine ⟨(‖w - w₀‖, Circle.exp (w - w₀).arg), ⟨⟨norm_pos_iff.2 hne, ?_⟩, trivial⟩, ?_⟩
    · simpa [dist_eq_norm] using hw
    · rw [← hp]
      change e (0, w₀ + (‖w - w₀‖ : ℝ) * (Circle.exp (w - w₀).arg : ℂ)) = _
      rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
  obtain ⟨t, hL, hK⟩ : ∃ t : ℂ, f (t, 0) ∈ F '' (Set.Ioo 0 r ×ˢ Set.univ) ∧
      f (0, t) ∈ F '' (Set.Ioo 0 r ×ˢ Set.univ) := by
    have h1 : Filter.Tendsto (fun t : ℂ => (t, (0 : ℂ))) (𝓝[≠] 0) (𝓝 0) :=
      ((Continuous.prodMk_left (0 : ℂ)).tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun t : ℂ => ((0 : ℂ), t)) (𝓝[≠] 0) (𝓝 0) :=
      ((Continuous.prodMk_right (0 : ℂ)).tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht1, ht2, ht⟩ := ((h1.eventually hmem).and
      ((h2.eventually hmem).and self_mem_nhdsWithin)).exists
    exact ⟨t, ht1 (by simpa using ht) ((hKL _).2 (Or.inr rfl)),
      ht2 (by simpa using ht) ((hKL _).2 (Or.inl rfl))⟩
  have hcover : F '' (Set.Ioo 0 r ×ˢ Set.univ) ⊆ f '' {p | p.1 ≠ 0} ∪ f '' {p | p.2 ≠ 0} := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, -, h⟩ := hF' q hq
    exact h.imp (fun h => ⟨p, h, hp⟩) fun h => ⟨p, h, hp⟩
  have hdisj : F '' (Set.Ioo 0 r ×ˢ Set.univ) ∩ (f '' {p | p.1 ≠ 0} ∩ f '' {p | p.2 ≠ 0}) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨q, hq, rfl⟩, ⟨p₁, hp₁, h₁⟩, ⟨p₂, hp₂, h₂⟩⟩
    obtain ⟨p, hp, h, -⟩ := hF' q hq
    rw [← hf.isOpenEmbedding.injective (hp.trans h₁.symm)] at hp₁
    rw [← hf.isOpenEmbedding.injective (hp.trans h₂.symm)] at hp₂
    exact h.elim hp₁ hp₂
  rcases isPreconnected_iff_subset_of_disjoint.1 hpre _ _
    (hf.isOpenEmbedding.isOpenMap _ (isOpen_ne.preimage continuous_fst))
    (hf.isOpenEmbedding.isOpenMap _ (isOpen_ne.preimage continuous_snd)) hcover hdisj with h | h
  · obtain ⟨p, hp, hpf⟩ := h hK
    exact hp (by rw [hf.isOpenEmbedding.injective hpf])
  · obtain ⟨p, hp, hpf⟩ := h hL
    exact hp (by rw [hf.isOpenEmbedding.injective hpf])

/-! ### Meridians -/

/-- Value. The meridians of the plane `z = 0` in `ℂ × E` wind once around it, counterclockwise. -/
theorem fundamentalGroupEquiv_map_planeArgument {w : E} {x : ↥{p : ℂ × E | p.1 = 0}ᶜ}
    {g : FundamentalGroup ↥{p : ℂ × E | p.1 = 0}ᶜ x}
    (hg : g ∈ meridianClasses id w {p : ℂ × E | p.1 = 0}ᶜ x) :
    Circle.fundamentalGroupEquiv _ (FundamentalGroup.map (planeArgument E) x g) =
      Multiplicative.ofAdd 1 := by
  obtain ⟨c, hc, hgc⟩ := hg
  have h := hgc.map (planeArgument E)
  have hid : (planeArgument E).comp c = ContinuousMap.id Circle :=
    ContinuousMap.ext fun u => planeArgument_eq (congrArg Prod.fst (hc u))
  rw [hid, Circle.representsLoop_iff, Circle.degree_id] at h
  exact h

/-- Property. In the complement of `K` the meridians that a plane chart gives are the elements that
its meridian circle represents. -/
theorem mem_meridianClasses_compl_iff {K : Set X} {e : ℂ × E → X} (he : IsPlaneChart K e) {w : E}
    {x : ↥Kᶜ} {g : FundamentalGroup ↥Kᶜ x} :
    g ∈ meridianClasses e w Kᶜ x ↔ FundamentalGroup.RepresentsLoop g (he.meridian w) := by
  refine ⟨fun ⟨c, hc, hgc⟩ => ?_, fun h => ⟨_, fun _ => rfl, h⟩⟩
  have : c = he.meridian w := by
    ext u
    exact hc u
  exact this ▸ hgc

/-- Link. The meridian circle, run through in unit time, is the meridian loop of radius `1` of the
thickened surface `(w, z) ↦ e (z, w)`. -/
theorem meridian_exp_eq_meridianLoop {K : Set X} {e : ℂ × E → X} (he : IsPlaneChart K e) (w : E)
    (t : ℝ) :
    (he.meridian w (Circle.exp (2 * Real.pi * t)) : X) = meridianLoop (e ∘ Prod.swap) w 1 t := by
  rw [meridianLoop, Complex.ofReal_one, one_mul, mul_right_comm _ Complex.I]
  change e ((Circle.exp _ : Circle), w) = _
  rw [Circle.coe_exp]
  push_cast
  rfl

/-- Property. A surface with a path-connected complement has meridians at every point of it. -/
theorem nonempty_meridianClasses {K : Set X} [PathConnectedSpace ↥Kᶜ] {e : ℂ × E → X}
    (he : IsPlaneChart K e) (w : E) (x : ↥Kᶜ) : (meridianClasses e w Kᶜ x).Nonempty :=
  (FundamentalGroup.exists_representsLoop x (he.meridian w)).imp fun _ h =>
    (mem_meridianClasses_compl_iff he).2 h

omit [TopologicalSpace E] in
/-- Property. The meridians that a chart gives over one point form one conjugacy class. -/
theorem mem_meridianClasses_iff_isConj {e : ℂ × E → X} {w : E} {S : Set X} {x : S}
    {g g' : FundamentalGroup S x} (hg : g ∈ meridianClasses e w S x) :
    g' ∈ meridianClasses e w S x ↔ IsConj g g' := by
  obtain ⟨c, hc, hgc⟩ := hg
  refine ⟨fun ⟨c', hc', hgc'⟩ => ?_, fun h => ⟨c, hc, hgc.iff_isConj.2 h⟩⟩
  have : c' = c := by
    ext u
    rw [hc, hc']
  exact hgc.iff_isConj.1 (this ▸ hgc')

/-- Link. In a 3-manifold the meridians of a curve `K` in the sense of `IsMeridianAt` are those
that its plane charts give. -/
theorem isMeridianAt_iff {K : Set X} {x : ↥Kᶜ} {g : FundamentalGroup ↥Kᶜ x} :
    IsMeridianAt K g ↔ ∃ e : ℂ × ℝ → X, IsPlaneChart K e ∧ g ∈ meridianClasses e 0 Kᶜ x := by
  constructor
  · rintro ⟨Φ, y, m, γ, ht, hK, hm, rfl⟩
    have he : IsPlaneChart K Φ.symm := ⟨Φ.symm.isOpenEmbedding ht, fun p => by
      have hp : p ∈ Φ.target := ht ▸ Set.mem_univ p
      rw [hK _ (Φ.map_target hp), Φ.right_inv hp]⟩
    refine ⟨Φ.symm, he, he.meridian 0, fun _ => rfl, ?_⟩
    rw [FundamentalGroup.representsLoop_mulEquivOfPath_iff]
    refine FundamentalGroup.representsLoop_fromPath m _ fun t => Subtype.ext ?_
    rw [hm]
    simp [IsPlaneChart.meridian, Circle.coe_exp]
  · rintro ⟨e, he, c, hc, q, hq⟩
    refine ⟨(he.isOpenEmbedding.toOpenPartialHomeomorph e).symm, c 1,
      FundamentalGroup.circleLoop c, q.symm, rfl, fun z hz => ?_, fun s => ?_, ?_⟩
    · obtain ⟨p, rfl⟩ : z ∈ Set.range e := by simpa using hz
      rw [he.mem_iff, he.isOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    · rw [OpenPartialHomeomorph.symm_symm]
      simp [FundamentalGroup.circleLoop, hc, Circle.coe_exp]
    · rw [← hq, FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]

end Published3.PlaneChartSanity
