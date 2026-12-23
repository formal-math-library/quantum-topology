/-
The map of the ball over the right ball in a fusion.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Regular
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.RightCube

/-!
# The right ball of a fusion

The ball, squashed and raised over the place `1 / 4`, goes by fibred coordinates onto the cylinder
over the ellipse, is bent onto the part above the seam and magnified in the core.  Its disc about
`1 / 4` goes to the seam by the reflection of a gluing, and nothing moves over the core near the
top.

## Main definitions

* `BordismPresentation.ModularFunctor.FusionShape.Lens`: fibred coordinates.
* `BordismPresentation.ModularFunctor.FusionShape.Lens.rightMap`: the map.

## Main results

* `BordismPresentation.ModularFunctor.FusionShape.Lens.image_rightMap`, `rightMap_disc`,
  `sqRadius_rightMap_eq_one_iff`, `rightMap_of_band`.
-/

open scoped ContDiff Topology
open Set Filter Function RibbonGraphB DGGPR DGGPR.Spanning

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- A continuous injection of a compact set of space into space keeps its interior. -/
theorem mem_interior_image_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) {f : E → E} (hf : ContinuousOn f K)
    (hi : InjOn f K) {x : E} (hx : x ∈ K) : f x ∈ interior (f '' K) ↔ x ∈ interior K := by
  constructor
  · intro h
    have hg : ContinuousOn (invFunOn f K) (f '' K) := by
      refine continuousOn_iff_isClosed.2 fun t ht => ?_
      refine ⟨f '' (t ∩ K), ((hK.inter_left ht).image_of_continuousOn
        (hf.mono inter_subset_right)).isClosed, Set.ext fun y => ⟨?_, ?_⟩⟩
      · rintro ⟨hy, hyK⟩
        exact ⟨⟨_, ⟨hy, invFunOn_mem hyK⟩, invFunOn_eq hyK⟩, hyK⟩
      · rintro ⟨⟨z, ⟨hzt, hzK⟩, rfl⟩, hyK⟩
        exact ⟨show invFunOn f K (f z) ∈ t by rwa [hi.leftInvOn_invFunOn hzK], hyK⟩
    have hgi : InjOn (invFunOn f K) (f '' K) := fun a ha b hb e => by
      rw [← invFunOn_eq ha, e, invFunOn_eq hb]
    have ho : IsOpen (invFunOn f K '' interior (f '' K)) :=
      Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl isOpen_interior (hg.mono interior_subset)
        (hgi.mono interior_subset)
    refine interior_maximal ?_ ho ⟨f x, h, hi.leftInvOn_invFunOn hx⟩
    rintro _ ⟨y, hy, rfl⟩
    exact invFunOn_mem (show y ∈ f '' K from interior_subset hy)
  · intro h
    exact interior_maximal (image_mono interior_subset)
      (Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl
      isOpen_interior (hf.mono interior_subset) (hi.mono interior_subset)) (mem_image_of_mem f h)

/-- The interior of the ball. -/
theorem mem_interior_spaceBall_iff {v : ℝ × ℝ × ℝ} :
    v ∈ interior (spaceBall 1) ↔ sqRadius v < 1 := by
  have hc : Continuous sqRadius := by unfold sqRadius; fun_prop
  refine ⟨fun h => ?_, fun h => interior_maximal (fun w (hw : sqRadius w < 1) => ?_)
    (isOpen_lt hc continuous_const) h⟩
  · refine lt_of_le_of_ne
      (le_of_le_of_eq (show v ∈ spaceBall 1 from interior_subset h) (one_pow 2)) fun e => ?_
    have hmem : {s : ℝ | s • v ∈ spaceBall 1} ∈ 𝓝 (1 : ℝ) := by
      have hcont : Continuous fun s : ℝ => s • v := continuous_id.smul continuous_const
      exact hcont.continuousAt.preimage_mem_nhds
        (by rw [one_smul]; exact mem_interior_iff_mem_nhds.1 h)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
    have h1 : sqRadius ((1 + ε / 2) • v) ≤ 1 := le_of_le_of_eq
      (hball (show (1 + ε / 2 : ℝ) ∈ Metric.ball 1 ε by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
        linarith)) (one_pow 2)
    rw [show ∀ c : ℝ, sqRadius (c • v) = c ^ 2 * sqRadius v from fun c => by
      simp [sqRadius]; ring, e] at h1
    nlinarith
  · show sqRadius w ≤ 1 ^ 2
    rw [one_pow]
    exact hw.le

theorem isCompact_spaceBall : IsCompact (spaceBall 1) := by
  refine (isCompact_Icc (a := ((-1, -1, -1) : ℝ × ℝ × ℝ)) (b := (1, 1, 1))).of_isClosed_subset
    (isClosed_le (by unfold sqRadius; fun_prop) continuous_const) fun v hv => ?_
  have h : sqRadius v ≤ 1 := le_of_le_of_eq hv (one_pow 2)
  unfold sqRadius at h
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2]

/-- The raising keeps the heights up to `3 / 4` and the height one. -/
theorem raiseCube_height_eq_one_iff {δ : ℝ} (hδ : 0 < δ) (p : ℝ × ℝ × ℝ) :
    (raiseCube δ p).2.2 = 1 ↔ p.2.2 = 1 :=
  ⟨fun h => (strictMono_raisedHeight hδ (raiseWeight_mem _)).injective
    (h.trans (raisedHeight_one hδ _).symm), fun h => by
    show raisedHeight δ _ p.2.2 = 1
    rw [h, raisedHeight_one hδ]⟩

/-- The raising takes the ball onto itself. -/
theorem image_coneMap_raiseCube {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    coneMap (raiseCube δ) '' spaceBall 1 = spaceBall 1 := by
  have hi := image_raiseCube hδ hδ'
  ext v
  rw [mem_image_coneMap_iff fun p hp => (hi ▸ mem_image_of_mem _ hp : _ ∈ cubeSlice).1]
  rw [hi]
  constructor
  · rintro (⟨-, h⟩ | ⟨hv, -, h⟩)
    · exact h
    · exact spaceCube_height_le_one_iff.1 h
  · intro h
    by_cases hv : v.2.1 < 0
    · exact Or.inr ⟨hv, spaceCube_height_pos hv, spaceCube_height_le_one_iff.2 h⟩
    · exact Or.inl ⟨hv, h⟩

/-- It keeps the sphere. -/
theorem sqRadius_coneMap_raiseCube {δ : ℝ} (hδ : 0 < δ) (v : ℝ × ℝ × ℝ) :
    sqRadius (coneMap (raiseCube δ) v) = 1 ↔ sqRadius v = 1 := by
  by_cases hv : v.2.1 < 0
  · have h0 : 0 ≤ (spaceCube v).2.2 := (spaceCube_height_pos hv).le
    have h1 : 0 ≤ (raiseCube δ (spaceCube v)).2.2 := by
      obtain ⟨a, b⟩ := raiseWeight_mem (squashMap (1 / 4) (spaceCube v))
      have hs : 0 ≤ raiseHeight (topShift δ (spaceCube v).2.2) := by
        rw [← raiseHeight_of_le (show (0 : ℝ) ≤ 3 / 4 by norm_num)]
        exact strictMono_raiseHeight.monotone (h0.trans (le_shiftUp _).1)
      exact add_nonneg (mul_nonneg (sub_nonneg.2 b) h0) (mul_nonneg a hs)
    rw [coneMap_of_front hv, sqRadius_cubeSpace, pow_eq_one_iff_of_nonneg h1 two_ne_zero,
      raiseCube_height_eq_one_iff hδ]
    exact Real.sqrt_eq_one
  · rw [coneMap_of_not_front hv]

namespace FusionShape

variable (σ : FusionShape)

/-- Fibred coordinates of the ball over the plane of the row. -/
structure Lens where
  /-- The half width of the band along the turn. -/
  eps : ℝ
  /-- The map. -/
  toFun : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The depth of the band across the plane. -/
  depth : ℝ
  eps_mem : eps ∈ Ioc (0 : ℝ) (1 / 55)
  depth_pos : 0 < depth
  continuousOn : ContinuousOn toFun (spaceBall 1)
  injOn : InjOn toFun (spaceBall 1)
  image : toFun '' spaceBall 1 = σ.seamCylinder
  side : ∀ v ∈ spaceBall 1,
    (0 ≤ v.2.2 → (toFun v).1 ≤ 1 / 2) ∧ (v.2.2 ≤ 0 → 1 / 2 ≤ (toFun v).1)
  eq_band : ∀ u Z ξ, Z ∈ Icc (37 / 64 : ℝ) 1 → |u| ≤ σ.bandHalf eps Z → |ξ| ≤ depth →
    toFun (cubeSpace (1 / 2 + ξ, (σ.band (u, Z)).1, (σ.band (u, Z)).2)) =
      (1 / 2 + ξ, 3 / 4 + σ.wE * u, Z)
  eq_bottom : ∀ u ∈ Icc (-1 : ℝ) 1, ∀ ξ, |ξ| ≤ halfHeight u →
    toFun (cubeSpace (1 / 2 + ξ, 1 / 4 - σ.right * u, 1)) = (1 / 2 + ξ, 3 / 4 + σ.wE * u, 37 / 64)

theorem nonempty_lens : Nonempty σ.Lens := by
  obtain ⟨Pm⟩ := σ.exists_planeMap
  obtain ⟨G, hc, hi, him, hs, ⟨d, hd, hb⟩, hbot⟩ := Pm.exists_lens
  exact ⟨⟨Pm.eps, G, d, Pm.eps_mem, hd, hc, hi, him, hs, hb,
    fun u hu ξ hξ => (hbot u hu ξ hξ).1⟩⟩

/-- The interior of the cylinder. -/
theorem mem_interior_seamCylinder_iff {p : ℝ × ℝ × ℝ} :
    p ∈ interior σ.seamCylinder ↔ ‖σ.ell p‖ < 1 ∧ p.2.2 ∈ Ioo (37 / 64 : ℝ) 1 := by
  have hz : Continuous fun q : ℝ × ℝ × ℝ => q.2.2 := continuous_snd.comp continuous_snd
  refine ⟨fun h => ?_, fun h => interior_maximal
    (fun q (hq : ‖σ.ell q‖ < 1 ∧ q.2.2 ∈ Ioo (37 / 64 : ℝ) 1) =>
      (⟨hq.1.le, Ioo_subset_Icc_self hq.2⟩ : q ∈ σ.seamCylinder))
    ((isOpen_lt σ.continuous_ell.norm continuous_const).inter (isOpen_Ioo.preimage hz)) h⟩
  obtain ⟨h1, h2⟩ : p ∈ σ.seamCylinder := interior_subset h
  have hev : ∀ c : ℝ → ℝ × ℝ × ℝ, Continuous c → c 0 = p →
      ∀ᶠ s in 𝓝 (0 : ℝ), c s ∈ σ.seamCylinder := fun c hc e =>
    hc.continuousAt.preimage_mem_nhds (e ▸ mem_interior_iff_mem_nhds.1 h)
  refine ⟨h1.lt_of_ne fun e => ?_, h2.1.lt_of_ne fun e => ?_, h2.2.lt_of_ne fun e => ?_⟩
  · obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1
      (hev (fun s => σ.ellPoint ((1 + s) • σ.ell p) p.2.2) (σ.contDiff_ellPoint.continuous.comp
        (((continuous_const.add continuous_id).smul continuous_const).prodMk continuous_const))
          (by simp))
    have := (hb (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)).1
    rw [σ.ell_ellPoint, norm_smul, e, Real.norm_of_nonneg (by linarith), mul_one] at this
    linarith
  · obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1
      (hev (fun s => (p.1, p.2.1, p.2.2 - s)) (by fun_prop) (by simp))
    have := (hb (y := ε / 2)
        (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)).2.1
    simp only [← e] at this
    linarith
  · obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1
      (hev (fun s => (p.1, p.2.1, p.2.2 + s)) (by fun_prop) (by simp))
    have := (hb (y := ε / 2)
        (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)).2.2
    simp only [e] at this
    linarith

theorem rim_eq_one_iff {r : ℝ} : σ.rim r = 1 ↔ 1 ≤ r := by
  refine ⟨fun h => ?_, σ.rim_of_ge⟩
  by_contra hr
  have hd := sub_pos.2 σ.core_mem.2
  refine (ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (max_lt one_pos ?_))) h
  rw [div_lt_one hd]
  linarith [not_le.1 hr]

namespace Lens

variable {σ} (L : σ.Lens) (δ : ℝ)

/-- **The map of the right ball.** -/
def rightMap (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  cubeSpace (σ.magnify σ.rightFactor (σ.bend (L.toFun (coneMap (raiseCube δ) v))))

variable {δ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)

include hδ hδ' in
theorem raise_mem {v : ℝ × ℝ × ℝ} (hv : v ∈ spaceBall 1) :
    coneMap (raiseCube δ) v ∈ spaceBall 1 :=
  image_coneMap_raiseCube hδ hδ' ▸ mem_image_of_mem _ hv

include hδ hδ' in
theorem lens_mem {v : ℝ × ℝ × ℝ} (hv : v ∈ spaceBall 1) :
    L.toFun (coneMap (raiseCube δ) v) ∈ σ.seamCylinder :=
  L.image ▸ mem_image_of_mem _ (raise_mem hδ hδ' hv)

include hδ hδ' in
theorem height_pos {v : ℝ × ℝ × ℝ} (hv : v ∈ spaceBall 1) :
    0 < (σ.magnify σ.rightFactor (σ.bend (L.toFun (coneMap (raiseCube δ) v)))).2.2 := by
  have h : σ.bend (L.toFun (coneMap (raiseCube δ) v)) ∈ σ.aboveSeam :=
    σ.image_bend ▸ mem_image_of_mem _ (L.lens_mem hδ hδ' hv)
  rw [magnify_height]
  refine lt_of_lt_of_le ?_ h.2.1
  have := (σ.rim_mem ‖σ.ell (σ.bend (L.toFun (coneMap (raiseCube δ) v)))‖).1
  rw [seamGraph]
  linarith

include hδ hδ' in
theorem continuousOn_rightMap : ContinuousOn (L.rightMap δ) (spaceBall 1) := by
  have hr : ContinuousOn (coneMap (raiseCube δ)) (spaceBall 1) :=
    continuousOn_coneMap (continuous_raiseCube δ).continuousOn
      (fun p _ h => raiseCube_of_outside h) (show (0 : ℝ) < 3 / 4 by norm_num)
      fun p _ h => by rw [raiseCube_of_low hδ hδ' h]; rfl
  exact contDiff_cubeSpace.continuous.comp_continuousOn
    ((σ.continuous_magnify σ.contDiff_rightFactor.continuous).comp_continuousOn
      (σ.continuous_bend.comp_continuousOn
        (L.continuousOn.comp hr fun v hv => raise_mem hδ hδ' hv)))

include hδ hδ' in
theorem injOn_rightMap : InjOn (L.rightMap δ) (spaceBall 1) := by
  intro v hv w hw e
  have h := congrArg spaceCube e
  rw [rightMap, rightMap, spaceCube_cubeSpace (L.height_pos hδ hδ' hv),
    spaceCube_cubeSpace (L.height_pos hδ hδ' hw)] at h
  exact injOn_coneMap (injective_raiseCube hδ).injOn
    (fun p hp => (image_raiseCube hδ hδ' ▸ mem_image_of_mem _ hp : _ ∈ cubeSlice).1) hv hw
    (L.injOn (raise_mem hδ hδ' hv) (raise_mem hδ hδ' hw)
      (σ.injOn_bend (L.lens_mem hδ hδ' hv) (L.lens_mem hδ hδ' hw)
        ((σ.bijective_magnify σ.rightFactor_mem).injective h)))

include hδ hδ' in
/-- **The image** is the part above the seam. -/
theorem image_rightMap : L.rightMap δ '' spaceBall 1 = cubeSpace '' σ.aboveSeam := by
  rw [show L.rightMap δ = cubeSpace ∘ σ.magnify σ.rightFactor ∘ σ.bend ∘ L.toFun ∘
      coneMap (raiseCube δ) from rfl, image_comp, image_comp, image_comp, image_comp,
    image_coneMap_raiseCube hδ hδ', L.image, σ.image_bend, σ.image_magnify_aboveSeam]

include hδ hδ' in
theorem rightMap_side {v : ℝ × ℝ × ℝ} (hv : v ∈ spaceBall 1) :
    (0 ≤ v.2.2 → 0 ≤ (L.rightMap δ v).2.2) ∧ (v.2.2 ≤ 0 → (L.rightMap δ v).2.2 ≤ 0) := by
  have hr : (0 ≤ v.2.2 → 0 ≤ (coneMap (raiseCube δ) v).2.2) ∧
      (v.2.2 ≤ 0 → (coneMap (raiseCube δ) v).2.2 ≤ 0) := by
    by_cases hf : v.2.1 < 0
    · obtain ⟨k, hk, e⟩ := raiseCube_side (δ := δ) (spaceCube v)
      have hz : 0 ≤ (raiseCube δ (spaceCube v)).2.2 :=
        (image_raiseCube hδ hδ' ▸ mem_image_of_mem _
          (⟨spaceCube_height_pos hf, spaceCube_height_le_one_iff.2 hv⟩ :
            spaceCube v ∈ cubeSlice) : _ ∈ cubeSlice).1.le
      have hx : (spaceCube v).1 - 1 / 2 = v.2.2 / v.2.1 := by simp [spaceCube]
      rw [hx] at e
      have hfac := mul_nonneg hz (planeScale_pos (turnSpace (raiseCube δ (spaceCube v)))).le
      rw [coneMap_of_front hf, cubeSpace_apply]
      refine ⟨fun h => mul_nonneg hfac ?_, fun h => mul_nonpos_of_nonneg_of_nonpos hfac ?_⟩
      · nlinarith [mul_nonneg hk.le (neg_nonneg.2 (div_nonpos_of_nonneg_of_nonpos h hf.le))]
      · nlinarith [mul_nonneg hk.le (div_nonneg_of_nonpos h hf.le)]
    · rw [coneMap_of_not_front hf]
      exact ⟨id, id⟩
  obtain ⟨c, hc, e⟩ := σ.bend_side (L.lens_mem hδ hδ' hv)
  obtain ⟨c', hc', e'⟩ := σ.magnify_side σ.rightFactor_mem
    (σ.bend (L.toFun (coneMap (raiseCube δ) v)))
  rw [e, ← mul_assoc] at e'
  obtain ⟨hs, hs'⟩ := L.side _ (raise_mem hδ hδ' hv)
  have hfac := mul_nonneg (L.height_pos hδ hδ' hv).le
    (planeScale_pos (turnSpace (σ.magnify σ.rightFactor
      (σ.bend (L.toFun (coneMap (raiseCube δ) v)))))).le
  rw [rightMap, cubeSpace_apply]
  refine ⟨fun h => mul_nonneg hfac ?_, fun h => mul_nonpos_of_nonneg_of_nonpos hfac ?_⟩
  · nlinarith [mul_nonneg (mul_pos hc' hc).le (sub_nonneg.2 (hs (hr.1 h)))]
  · nlinarith [mul_nonneg (mul_pos hc' hc).le (sub_nonneg.2 (hs' (hr.2 h)))]

omit hδ hδ' in
/-- The disc of the right ball in cube coordinates. -/
def rightDisc (σ : FusionShape) (w : ℂ) : ℝ × ℝ × ℝ :=
  (1 / 2 - w.im, 1 / 4 + σ.right * w.re, 1)

include hδ hδ' in
theorem lens_disc {w : ℂ} (hw : ‖w‖ ≤ 1) :
    L.toFun (coneMap (raiseCube δ) (cubeSpace (rightDisc σ w))) =
      σ.ellPoint (seamReflection w) (37 / 64) := by
  obtain ⟨hr, hr'⟩ := σ.right_mem
  have hre := (Complex.abs_re_le_norm w).trans hw
  have him := (Complex.abs_im_le_norm w).trans hw
  have hy : |(rightDisc σ w).2.1 - 1 / 4| ≤ 1 / 16 := by
    simp only [rightDisc, add_sub_cancel_left, abs_mul, abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le hre).trans hr'
  have hx : |(rightDisc σ w).1 - 1 / 2| ≤ 1 := by
    simpa [rightDisc] using him
  rw [coneMap_cubeSpace (show (0 : ℝ) < (rightDisc σ w).2.2 from one_pos), raiseCube_core hy hx]
  simp only [rightDisc, topShift_one hδ, raiseHeight_two]
  have hw2 : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    have := Complex.sq_norm w
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg w]
  have hξ : |-(w.im / 8)| ≤ halfHeight (-w.re) := by
    rw [abs_neg, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 8 by norm_num), halfHeight]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    exact Real.abs_le_sqrt (by linarith [neg_sq w.re])
  have h := L.eq_bottom (-w.re) (by obtain ⟨a, b⟩ := abs_le.1 hre; constructor <;> linarith)
    (-(w.im / 8)) hξ
  rw [show (1 : ℝ) / 2 + (1 / 2 - w.im - 1 / 2) / 8 = 1 / 2 + -(w.im / 8) by ring,
    show 1 / 4 + σ.right * w.re = 1 / 4 - σ.right * -w.re by ring, h]
  simp [ellPoint, seamReflection]
  ring

include hδ hδ' in
/-- **The disc** goes to the seam by the reflection. -/
theorem rightMap_disc {w : ℂ} (hw : ‖w‖ ≤ 1) :
    L.rightMap δ (cubeSpace (rightDisc σ w)) = cubeSpace (σ.ellPoint
      (kink (1 / 60) (1 / 60 * (8 / σ.wE)) σ.core (seamReflection w)) (σ.seamGraph ‖w‖)) := by
  rw [rightMap, L.lens_disc hδ hδ' hw, σ.bend_bottom, norm_seamReflection]
  congr 1
  have hz : (σ.ellPoint (seamReflection w) (σ.seamGraph ‖w‖)).2.2 = σ.seamGraph ‖w‖ := rfl
  by_cases hc : ‖w‖ ≤ σ.core
  · have hk : σ.rightFactor (σ.seamGraph ‖w‖) = 8 / σ.wE := by
      rw [seamGraph, σ.rim_of_le hc]
      exact σ.rightFactor_of_le (by norm_num)
    rw [magnify, hz, σ.ell_ellPoint, hk]
  · have hn : σ.core ≤ ‖seamReflection w‖ := by
      rw [norm_seamReflection]
      exact le_of_not_ge hc
    rw [σ.magnify_of_ge (by rwa [σ.ell_ellPoint]), kink_of_ge hn]

include hδ hδ' in
/-- **The sphere** goes to the sphere, outside the open disc. -/
theorem sqRadius_rightMap_eq_one_iff {v : ℝ × ℝ × ℝ} (hv : v ∈ spaceBall 1) :
    sqRadius (L.rightMap δ v) = 1 ↔
      sqRadius v = 1 ∧ v ∉ (fun w => cubeSpace (rightDisc σ w)) '' Metric.ball 0 1 := by
  have hu := raise_mem (δ := δ) hδ hδ' hv
  set c := L.toFun (coneMap (raiseCube δ) v) with hc
  obtain ⟨hc1, hc2, hc3⟩ : c ∈ σ.seamCylinder := L.lens_mem hδ hδ' hv
  have hsph : sqRadius v = 1 ↔ ¬(‖σ.ell c‖ < 1 ∧ c.2.2 ∈ Ioo (37 / 64 : ℝ) 1) := by
    rw [← σ.mem_interior_seamCylinder_iff, ← L.image, hc,
      mem_interior_image_iff isCompact_spaceBall L.continuousOn L.injOn hu,
      mem_interior_spaceBall_iff, not_lt, ← sqRadius_coneMap_raiseCube hδ]
    exact ⟨fun h => h.ge, fun h => le_antisymm (le_of_le_of_eq hu (one_pow 2)) h⟩
  have htop : sqRadius (L.rightMap δ v) = 1 ↔ c.2.2 = 1 ∨ σ.rim ‖σ.ell c‖ = 1 := by
    rw [rightMap, sqRadius_cubeSpace,
      pow_eq_one_iff_of_nonneg (L.height_pos hδ hδ' hv).le two_ne_zero, magnify_height]
    show c.2.2 + σ.rim ‖σ.ell c‖ * (1 - c.2.2) = 1 ↔ _
    constructor
    · intro h
      rcases mul_eq_zero.1 (show (1 - σ.rim ‖σ.ell c‖) * (1 - c.2.2) = 0 by linarith) with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (h | h) <;> simp [h]
  have hdisc : v ∈ (fun w => cubeSpace (rightDisc σ w)) '' Metric.ball 0 1 ↔
      ‖σ.ell c‖ < 1 ∧ c.2.2 = 37 / 64 := by
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw' := mem_ball_zero_iff.1 hw
      rw [hc, L.lens_disc hδ hδ' hw'.le, σ.ell_ellPoint, norm_seamReflection]
      exact ⟨hw', rfl⟩
    · rintro ⟨h1, h2⟩
      have hn : ‖seamReflection (σ.ell c)‖ < 1 := by rwa [norm_seamReflection]
      refine ⟨_, mem_ball_zero_iff.2 hn, ?_⟩
      refine injOn_coneMap (injective_raiseCube hδ).injOn
        (fun p hp => (image_raiseCube hδ hδ' ▸ mem_image_of_mem _ hp : _ ∈ cubeSlice).1)
        (cubeSpace_mem_spaceBall ⟨one_pos, le_rfl⟩) hv
        (L.injOn (raise_mem hδ hδ' (cubeSpace_mem_spaceBall ⟨one_pos, le_rfl⟩)) hu ?_)
      rw [L.lens_disc hδ hδ' hn.le,
        show seamReflection (seamReflection (σ.ell c)) = σ.ell c by simp [seamReflection], ← h2,
        σ.ellPoint_ell, hc]
  rw [htop, hsph, hdisc, σ.rim_eq_one_iff]
  constructor
  · rintro (h | h)
    · exact ⟨fun h' => h'.2.2.ne h, fun h' => by rw [h'.2] at h; norm_num at h⟩
    · exact ⟨fun h' => (not_lt.2 h) h'.1, fun h' => (not_lt.2 h) h'.1⟩
  · rintro ⟨h1, h2⟩
    by_contra h
    obtain ⟨h3, h4⟩ := not_or.1 h
    exact h1 ⟨not_le.1 h4, hc2.lt_of_ne fun e => h2 ⟨not_le.1 h4, e.symm⟩, hc3.lt_of_ne h3⟩

include hδ hδ' in
/-- Over the core near the top nothing moves. -/
theorem rightMap_of_top {p : ℝ × ℝ × ℝ} (hz : p.2.2 ∈ Icc (301 / 500 : ℝ) 1)
    (hell : ‖σ.ell p‖ ≤ σ.core) (hx : |p.1 - 1 / 2| ≤ L.depth) :
    L.rightMap δ (cubeSpace p) = cubeSpace p := by
  have hy : 1 / 8 ≤ |p.2.1 - 1 / 4| := by
    refine le_abs.2 (Or.inl ?_)
    have h1 := (Complex.abs_re_le_norm (σ.ell p)).trans (hell.trans σ.core_mem.2.le)
    simp only [ell, abs_div, abs_of_pos σ.wE_pos, div_le_one σ.wE_pos] at h1
    linarith [σ.wE_mem.2, (abs_le.1 h1).1]
  have hu : |(p.2.1 - 3 / 4) / σ.wE| ≤ σ.bandHalf L.eps p.2.2 := by
    rw [σ.bandHalf_of_top hz.1]
    exact ((Complex.abs_re_le_norm (σ.ell p)).trans hell).trans σ.bandTop_mem.1.le
  have hb : σ.band ((p.2.1 - 3 / 4) / σ.wE, p.2.2) = (p.2.1, p.2.2) := by
    rw [σ.band_top (by linarith [hz.1]), mul_div_cancel₀ _ σ.wE_pos.ne']
    simp
  have hG := L.eq_band _ p.2.2 (p.1 - 1 / 2) ⟨by linarith [hz.1], hz.2⟩ hu hx
  rw [hb, mul_div_cancel₀ _ σ.wE_pos.ne', show 1 / 2 + (p.1 - 1 / 2) = p.1 by ring,
    show (3 : ℝ) / 4 + (p.2.1 - 3 / 4) = p.2.1 by ring] at hG
  rw [rightMap, coneMap_cubeSpace (show 0 < p.2.2 by linarith [hz.1]),
    raiseCube_of_far (Or.inl hy), hG, σ.bend_of_core hell,
    σ.magnify_of_one (σ.rightFactor_of_ge (by linarith [hz.1]))]

/-- **Along the band** the map is linear in each slice. -/
theorem rightMap_of_band {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.2) {u Z ξ : ℝ}
    (hq : raiseCube δ p = (1 / 2 + ξ, (σ.band (u, Z)).1, (σ.band (u, Z)).2))
    (hZ : Z ∈ Icc (37 / 64 : ℝ) 1) (hu : |u| ≤ σ.bandHalf L.eps Z) (hξ : |ξ| ≤ L.depth)
    (hell : ‖(⟨u, -8 * ξ⟩ : ℂ)‖ ≤ 1 / 60) :
    L.rightMap δ (cubeSpace p) =
      cubeSpace (1 / 2 + σ.rightFactor Z * ξ, 3 / 4 + σ.wE * (σ.rightFactor Z * u), Z) := by
  have he : σ.ell (1 / 2 + ξ, 3 / 4 + σ.wE * u, Z) = ⟨u, -8 * ξ⟩ := by
    apply Complex.ext <;> simp [ell, σ.wE_pos.ne']
  rw [rightMap, coneMap_cubeSpace hp, hq, L.eq_band u Z ξ hZ hu hξ,
    σ.bend_of_core (by rw [he]; exact hell.trans σ.radius_lt_core.le),
    σ.magnify_of_le (by rwa [he]), he]
  simp [ellPoint]
  ring_nf

end Lens

end FusionShape

end BordismPresentation.ModularFunctor

end
