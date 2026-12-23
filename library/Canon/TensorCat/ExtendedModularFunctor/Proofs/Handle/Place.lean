/-
The space of a handle as the image of a cylinder over the surface.
-/
import Canon.Lemmas.Bordism.StereographicSphere
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Level

/-!
# The space of a handle as a quotient of a region over the surface

The region of the pairs `(w, x)` with `-1 ≤ w` below the top of the handle over `x` maps onto the
space of the handle: below the middle by the slab, at the middle by the tube.  Two points have one
image only if they are on the middle, over corresponding points of the two feet.

## Main definitions

* `HandleSite.Placed`, `HandleSite.place`: the region and the map.

## Main results

* `HandleSite.place_eq_iff`, `HandleSite.image_place`.
* `HandleSite.preservesOrientationAt_top`: where the top is flat it has the orientation of the
  surface.
-/

open scoped Manifold ContDiff
open Set Function Filter Metric Topology BordismB

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The reflection is an involution. -/
theorem flip_flip (v : EuclideanSpace ℝ (Fin 2)) : flip (flip v) = v := by
  let r := Complex.orthonormalBasisOneI.repr
  show r (-starRingEnd ℂ (r.symm (r (-starRingEnd ℂ (r.symm v))))) = v
  rw [LinearIsometryEquiv.symm_apply_apply, map_neg (starRingEnd ℂ), Complex.conj_conj,
    neg_neg, LinearIsometryEquiv.apply_symm_apply]

/-- About every point of a closed oriented surface there is a positive smooth plane inside a given
neighbourhood. -/
theorem exists_positive_plane (M : ClosedOrientedManifold 2) {x : M.carrier} {U : Set M.carrier}
    (hU : U ∈ 𝓝 x) :
    ∃ P : EuclideanSpace ℝ (Fin 2) → M.carrier, IsOpenEmbedding P ∧ P 0 = x ∧ (∀ v, P v ∈ U) ∧
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ P 0 ∧
        (Manifold.Orientation.euclidean 2).PreservesAt M.orientation P 0 := by
  set e := chartAt (EuclideanSpace ℝ (Fin 2)) x
  have hx : x ∈ e.source := mem_chart_source _ x
  have h1 : ∀ᶠ y in 𝓝 (e x), y ∈ e.target ∧ e.symm y ∈ U :=
    (e.open_target.eventually_mem (e.map_source hx)).and
      ((e.continuousAt_symm (e.map_source hx)).preimage_mem_nhds (by rwa [e.left_inv hx]))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
  let u := OpenPartialHomeomorph.univBall (e x) ε
  have hu : ∀ v, u v ∈ ball (e x) ε := fun v => by
    have h := u.map_source (x := v) (by simp [u])
    rwa [OpenPartialHomeomorph.univBall_target _ hε] at h
  let D := u.trans e.symm
  have hDs : D.source = univ := eq_univ_of_forall fun v => ⟨by simp [u], (hball (hu v)).1⟩
  have hD : IsOpenEmbedding D := D.isOpenEmbedding hDs
  have hu0 : u 0 = e x := by simp [u]
  have hD0 : D 0 = x := by simp [D, hu0, e.left_inv hx]
  have hud : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ u 0 :=
    ⟨{ toPartialEquiv := u.toPartialEquiv
       open_source := u.open_source
       open_target := u.open_target
       contMDiffOn_toFun :=
        OpenPartialHomeomorph.contDiff_univBall.contDiffOn.contMDiffOn
       contMDiffOn_invFun := by
        show ContMDiffOn (𝓡 2) (𝓡 2) ∞ u.symm u.target
        rw [OpenPartialHomeomorph.univBall_target _ hε]
        exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn },
      by simp [u], fun _ _ => rfl⟩
  have hed : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e.symm (u 0) :=
    ⟨{ toPartialEquiv := e.symm.toPartialEquiv
       open_source := e.open_target
       open_target := e.open_source
       contMDiffOn_toFun := contMDiffOn_chart_symm
       contMDiffOn_invFun := contMDiffOn_chart }, by rw [hu0]; exact e.map_source hx,
      fun _ _ => rfl⟩
  have hDd : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ D 0 :=
    IsLocalDiffeomorphAt.comp (𝓡 2) M.carrier hud hed
  have hbij : Bijective (mfderiv (𝓡 2) (𝓡 2) D 0) := hDd.bijective_mfderiv (by simp)
  rcases (Manifold.Orientation.euclidean 2).preservesAt_or_neg M.orientation hbij with h | h
  · exact ⟨D, hD, hD0, fun v => (hball (hu v)).2, hDd, h⟩
  · have hf : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ flip 0 :=
      flip.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph 0
    have hf0 : flip 0 = 0 := map_zero flip
    refine ⟨D ∘ flip, hD.comp flip.toHomeomorph.isOpenEmbedding, by simp [hD0],
      fun v => (hball (hu _)).2, IsLocalDiffeomorphAt.comp (𝓡 2) M.carrier hf (hf0.symm ▸ hDd), ?_⟩
    have h2 := (Manifold.Orientation.PreservesAt.neg (hf0.symm ▸ h)).comp (preservesAt_neg_flip 0)
      (hf0.symm ▸ hDd.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
    rwa [Manifold.Orientation.neg_neg] at h2

namespace HandleSite

variable (K : HandleSite)

/-- A height below the top over a point of the surface. -/
def Placed (p : ℝ × K.surface.carrier) : Prop :=
  -1 ≤ p.1 ∧ p.1 ≤ topLevel (K.footSq p.2)

/-- The map of the region onto the space of the handle. -/
def place (p : ℝ × K.surface.carrier) : K.Ambient :=
  if p.1 < 0 then K.slabMap p
  else Function.extend (K.disc false) (fun v => K.tubeMap (p.1, v))
    (Function.extend (K.disc true) (fun v => K.tubeMap (-p.1, flip v)) fun _ => K.slabMap p) p.2

/-- Below the middle the map is the slab. -/
theorem place_of_neg {p : ℝ × K.surface.carrier} (h : p.1 < 0) : K.place p = K.slabMap p :=
  if_pos h

/-- Over the first foot the map is the tube. -/
theorem place_false {w : ℝ} (hw : w ∈ Ioc (-2 : ℝ) 0) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ‖v‖ < 1 / 2) : K.place (w, K.disc false v) = K.tubeMap (w, v) := by
  rcases hw.2.lt_or_eq with h | rfl
  · have hm : (w, v) ∈ tubeDomain := ⟨abs_lt.2 ⟨hw.1, by linarith⟩, hv⟩
    rw [K.place_of_neg (show (w, K.disc false v).1 < 0 from h), K.tubeMap_eq_slabMap hm h.ne,
      K.sideMap_of_neg h]
  · rw [place, if_neg (lt_irrefl _)]
    exact (K.isOpenEmbedding_disc false).injective.extend_apply _ _ _

/-- Over the second foot the map is the reflected tube. -/
theorem place_true {w : ℝ} (hw : w ∈ Ioc (-2 : ℝ) 0) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ‖v‖ < 1 / 2) : K.place (w, K.disc true v) = K.tubeMap (-w, flip v) := by
  rcases hw.2.lt_or_eq with h | rfl
  · have hp : (0 : ℝ) < -w := neg_pos.2 h
    have hm : (-w, flip v) ∈ tubeDomain :=
      ⟨abs_lt.2 ⟨by linarith, by linarith [hw.1]⟩, by simpa using hv⟩
    rw [K.place_of_neg (show (w, K.disc true v).1 < 0 from h), K.tubeMap_eq_slabMap hm hp.ne',
      K.sideMap_of_pos hp, neg_neg, flip_flip]
  · rw [place, if_neg (lt_irrefl _), extend_apply' _ _ _ fun ⟨u, hu⟩ =>
      disjoint_left.1 K.disjoint_range ⟨u, hu⟩ ⟨v, rfl⟩]
    exact (K.isOpenEmbedding_disc true).injective.extend_apply _ _ _

variable {K}

/-- A placed height is in `[-1, 0]`. -/
theorem Placed.mem_Icc {p : ℝ × K.surface.carrier} (hp : K.Placed p) : p.1 ∈ Icc (-1 : ℝ) 0 :=
  ⟨hp.1, hp.2.trans (topLevel_mem _).2⟩

/-- A placed height below the middle is in the slab. -/
theorem Placed.mem_slabDomain {p : ℝ × K.surface.carrier} (hp : K.Placed p) (h : p.1 < 0) :
    p ∈ K.slabDomain :=
  ⟨by linarith [hp.1], h⟩

/-- A placed point on the middle lies over a foot, near its centre. -/
theorem Placed.exists_disc {p : ℝ × K.surface.carrier} (hp : K.Placed p) (h : ¬p.1 < 0) :
    p.1 = 0 ∧ ∃ c v, ‖v‖ < 1 / 2 ∧ ‖v‖ ^ 2 ≤ 3 / 32 ∧ p.2 = K.disc c v := by
  have h0 : p.1 = 0 := le_antisymm hp.mem_Icc.2 (not_lt.1 h)
  have hm : K.footSq p.2 ≤ 3 / 32 :=
    topLevel_eq_zero_iff.1 (le_antisymm (topLevel_mem _).2 (h0 ▸ hp.2))
  refine ⟨h0, ?_⟩
  by_cases hr : ∃ c, p.2 ∈ range (K.disc c)
  · obtain ⟨c, v, hv⟩ := hr
    rw [← hv, footSq_disc] at hm
    exact ⟨c, v, by nlinarith [norm_nonneg v], hm, hv.symm⟩
  · rw [K.footSq_of_notMem (not_exists.1 hr)] at hm
    norm_num at hm

variable (K)

/-- The defining functions at a placed point. -/
theorem level_place {p : ℝ × K.surface.carrier} (hp : K.Placed p) :
    K.level (K.place p) = 1 / 4 - p.1 ^ 2 + cutoff (K.footSq p.2) ∧
      K.heightSq (K.place p) = p.1 ^ 2 := by
  by_cases h : p.1 < 0
  · rw [K.place_of_neg h, K.level_slabMap (hp.mem_slabDomain h),
      K.heightSq_slabMap (hp.mem_slabDomain h)]
    exact ⟨rfl, rfl⟩
  obtain ⟨h0, c, v, hv, -, he⟩ := hp.exists_disc h
  obtain ⟨w, x⟩ := p
  subst h0 he
  have hw : (0 : ℝ) ∈ Ioc (-2 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
  cases c
  · have hm : ((0 : ℝ), v) ∈ tubeDomain := ⟨by norm_num, hv⟩
    rw [K.place_false hw hv, K.level_tubeMap hm, K.heightSq_tubeMap hm, footSq_disc]
    exact ⟨rfl, rfl⟩
  · have hm : (-(0 : ℝ), flip v) ∈ tubeDomain := ⟨by norm_num, by simpa using hv⟩
    rw [K.place_true hw hv, K.level_tubeMap hm, K.heightSq_tubeMap hm, footSq_disc, neg_sq,
      LinearIsometryEquiv.norm_map]
    exact ⟨rfl, rfl⟩

/-- Placed points are in the space of the handle. -/
theorem place_mem_space {p : ℝ × K.surface.carrier} (hp : K.Placed p) : K.place p ∈ K.space := by
  obtain ⟨hl, hh⟩ := K.level_place hp
  refine ⟨hl ▸ (le_topLevel_iff hp.mem_Icc.2).1 hp.2, hh ▸ ?_⟩
  nlinarith [hp.mem_Icc.1, hp.mem_Icc.2]

/-- The map takes the region onto the space of the handle. -/
theorem image_place : K.place '' {p | K.Placed p} = K.space := by
  refine Subset.antisymm (image_subset_iff.2 fun p hp => K.place_mem_space hp) ?_
  rintro z ⟨hl, hh⟩
  have slab : ∀ u ∈ K.slabDomain, 1 / 4 - u.1 ^ 2 + cutoff (K.footSq u.2) ≤ 0 → u.1 ^ 2 ≤ 1 →
      K.slabMap u ∈ K.place '' {p | K.Placed p} := by
    intro u hu h1 h2
    obtain ⟨h3, h4⟩ : -2 < u.1 ∧ u.1 < 0 := hu
    exact ⟨u, ⟨by nlinarith, (le_topLevel_iff h4.le).2 h1⟩, K.place_of_neg h4⟩
  rcases K.exists_eq z with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · rw [K.level_slabMap hu] at hl
    rw [K.heightSq_slabMap hu] at hh
    exact slab u hu hl hh
  · rw [K.level_tubeMap hu] at hl
    rw [K.heightSq_tubeMap hu] at hh
    by_cases h0 : u.1 = 0
    · refine ⟨(0, K.disc false u.2), ⟨by norm_num, ?_⟩, ?_⟩
      · rw [footSq_disc, (topLevel_eq_zero_iff).2 (cutoff_le_iff.1 (by rw [h0] at hl; linarith))]
      · rw [K.place_false ⟨by norm_num, le_rfl⟩ hu.2]
        exact congrArg K.tubeMap (Prod.ext h0.symm rfl)
    · rw [K.tubeMap_eq_slabMap hu h0]
      refine slab _ ?_ ?_ ?_
      · show (K.sideMap u).1 ∈ Ioo (-2 : ℝ) 0
        rw [sideMap_fst]
        exact ⟨by linarith [hu.1], neg_neg_of_pos (abs_pos.2 h0)⟩
      · rwa [sideMap_fst, neg_sq, sq_abs, footSq_sideMap]
      · rwa [sideMap_fst, neg_sq, sq_abs]

/-- Two placed points have one image only if they are equal or lie on the middle over
corresponding points of the feet. -/
theorem place_eq_iff {p p' : ℝ × K.surface.carrier} (hp : K.Placed p) (hp' : K.Placed p') :
    K.place p = K.place p' ↔ p = p' ∨ p.1 = 0 ∧ p'.1 = 0 ∧ ∃ v, ‖v‖ ^ 2 ≤ 3 / 32 ∧
      ((p.2 = K.disc false v ∧ p'.2 = K.disc true (flip v)) ∨
        (p'.2 = K.disc false v ∧ p.2 = K.disc true (flip v))) := by
  have hw : (0 : ℝ) ∈ Ioc (-2 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
  have mid : ∀ {c : Bool} {v : EuclideanSpace ℝ (Fin 2)}, ‖v‖ < 1 / 2 →
      K.place ((0 : ℝ), K.disc c v) = K.tubeMap (0, if c then flip v else v) := by
    intro c v hv
    cases c
    · simpa using K.place_false hw hv
    · simpa using K.place_true hw hv
  constructor
  · intro h
    have hsq : p.1 ^ 2 = p'.1 ^ 2 := by
      rw [← (K.level_place hp).2, ← (K.level_place hp').2, h]
    have hfst : p.1 = p'.1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
      · exact e
      · linarith [hp.mem_Icc.2, hp'.mem_Icc.2]
    by_cases hn : p.1 < 0
    · rw [K.place_of_neg hn, K.place_of_neg (hfst ▸ hn)] at h
      exact Or.inl (K.injOn_slabMap (hp.mem_slabDomain hn) (hp'.mem_slabDomain (hfst ▸ hn)) h)
    obtain ⟨h0, c, v, hv, hm, he⟩ := hp.exists_disc hn
    obtain ⟨h0', c', v', hv', hm', he'⟩ := hp'.exists_disc (hfst ▸ hn)
    obtain ⟨w, x⟩ := p
    obtain ⟨w', x'⟩ := p'
    subst h0 he h0' he'
    rw [mid hv, mid hv'] at h
    have hd : ∀ {c : Bool} {v : EuclideanSpace ℝ (Fin 2)}, ‖v‖ < 1 / 2 →
        ((0 : ℝ), if c then flip v else v) ∈ tubeDomain := fun {c v} hv =>
      ⟨by norm_num, by cases c <;> simpa using hv⟩
    have h2 := (Prod.mk.inj (K.injOn_tubeMap (hd hv) (hd hv') h)).2
    cases c <;> cases c' <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
    · exact Or.inl (by rw [h2])
    · exact Or.inr ⟨rfl, rfl, v, hm, Or.inl ⟨rfl, by rw [h2, flip_flip]⟩⟩
    · exact Or.inr ⟨rfl, rfl, v', hm', Or.inr ⟨rfl, by rw [← h2, flip_flip]⟩⟩
    · exact Or.inl (by rw [flip.injective h2])
  · rintro (rfl | ⟨h0, h0', v, hm, h⟩)
    · rfl
    · have hv : ‖v‖ < 1 / 2 := by nlinarith [norm_nonneg v]
      obtain ⟨w, x⟩ := p
      obtain ⟨w', x'⟩ := p'
      subst h0 h0'
      rcases h with ⟨e, e'⟩ | ⟨e, e'⟩ <;> subst e e' <;>
        rw [mid hv, mid (v := flip v) (by simpa using hv)] <;> simp [flip_flip]

/-- The map is continuous on the region. -/
theorem continuousOn_place : ContinuousOn K.place {p | K.Placed p} := by
  intro p hp
  by_cases h : p.1 < 0
  · refine (ContinuousAt.congr (K.slabMap_regular (hp.mem_slabDomain h)).1.contMDiffAt.continuousAt
      ?_).continuousWithinAt
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h] with q hq
    exact (K.place_of_neg hq).symm
  obtain ⟨h0, c, v, hv, -, he⟩ := hp.exists_disc h
  let Φ := (K.isOpenEmbedding_disc c).toOpenPartialHomeomorph (K.disc c)
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u => if c then flip u else u
  let e : ℝ → ℝ := fun w => if c then -w else w
  have hgc : Continuous g := by cases c <;> simp [g] <;> fun_prop
  have hec : Continuous e := by cases c <;> simp [e] <;> fun_prop
  have hx : p.2 ∈ Φ.target := by simp [Φ, he]
  have hinv : Φ.symm p.2 = v := by
    rw [he]
    exact (K.isOpenEmbedding_disc c).toOpenPartialHomeomorph_left_inv
  have hd : (e p.1, g v) ∈ tubeDomain := by
    refine ⟨?_, ?_⟩ <;> cases c <;> simp [e, g, h0] <;> simpa using hv
  have hG : ContinuousAt
      (fun q : ℝ × K.surface.carrier => K.tubeMap (e q.1, g (Φ.symm q.2))) p := by
    refine ContinuousAt.comp (g := K.tubeMap)
      (by rw [hinv]; exact (K.tubeMap_regular hd).1.contMDiffAt.continuousAt) ?_
    exact (hec.continuousAt.comp continuousAt_fst).prodMk
      (hgc.continuousAt.comp ((Φ.continuousAt_symm hx).comp continuousAt_snd))
  refine hG.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hp
  have hnear : ∀ᶠ q in 𝓝 p, q.2 ∈ Φ.target ∧ ‖Φ.symm q.2‖ < 1 / 2 :=
    (continuousAt_snd.eventually (Φ.open_target.mem_nhds hx)).and
      (((Φ.continuousAt_symm hx).comp continuousAt_snd).norm.eventually_lt_const (by
        simpa [hinv] using hv))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hnear, self_mem_nhdsWithin]
    with q hq (hq' : K.Placed q)
  have hw : q.1 ∈ Ioc (-2 : ℝ) 0 := ⟨by linarith [hq'.1], hq'.mem_Icc.2⟩
  have he' : q.2 = K.disc c (Φ.symm q.2) := (Φ.right_inv hq.1).symm
  conv_lhs => rw [show q = (q.1, K.disc c (Φ.symm q.2)) from Prod.ext rfl he']
  cases c
  · simpa [e, g] using K.place_false hw hq.2
  · simpa [e, g] using K.place_true hw hq.2

/-- An affine map of the line with nonzero slope. -/
def affineLine (c : ℝ) {d : ℝ} (hd : d ≠ 0) : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ where
  toFun t := c + d * t
  invFun t := (t - c) / d
  left_inv t := by simp [hd]
  right_inv t := by field_simp; ring
  contMDiff_toFun := (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
  contMDiff_invFun := ((contDiff_id.sub contDiff_const).div_const d).contMDiff

/-- Over the flat part of the top the moving lowers the height at half speed. -/
theorem move_slabMap_flat {t : ℝ} (ht : |t| ≤ 1 / 16) {x : K.surface.carrier}
    (hx : 1 / 8 ≤ K.footSq x) :
    K.move (t, K.slabMap (-(1 / 2), x)) = K.slabMap (-(1 / 2) + -(1 / 2) * t, x) := by
  have hm : ((-(1 / 2) : ℝ), x) ∈ K.slabDomain := ⟨by norm_num, by norm_num⟩
  rw [K.move_slabMap _ hm, pushTime_of_abs_le ht, moveHeight_neg_half, K.slide_of_ge _ hx]
  congr 2
  ring

/-- Over the flat part a map into the top is regular where its projection to the surface is. -/
theorem isLocalDiffeomorphAt_top (sp : K.SpaceBordism)
    {P : EuclideanSpace ℝ (Fin 2) → K.surface.carrier} {v : EuclideanSpace ℝ (Fin 2)}
    (hd : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ P v)
    (hflat : ∀ᶠ u in 𝓝 v, 1 / 8 ≤ K.footSq (P u))
    {f : EuclideanSpace ℝ (Fin 2) → sp.top.carrier} (hf : ContinuousAt f v)
    (hfP : ∀ᶠ u in 𝓝 v, sp.topMap (f u) = K.slabMap (-(1 / 2), P u)) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f v := by
  let β : ℝ × sp.top.carrier → K.Ambient := fun q => K.move (q.1, sp.topMap q.2)
  have hβs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ β :=
    K.contMDiff_move.comp (contMDiff_fst.prodMk (sp.contMDiff_topMap.comp contMDiff_snd))
  obtain ⟨A, hA, -⟩ := sp.preservesAt_move (f v)
  have hβd : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ β (0, f v) := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun q => hβs q) ?_
    rw [show ⇑(mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) β (0, f v)) = A from
      funext fun v => (hA v).symm]
    exact A.bijective
  let s := affineLine (-(1 / 2)) (d := -(1 / 2)) (by norm_num)
  have hmem : (s 0, P v) ∈ K.slabDomain := ⟨show (-2 : ℝ) < -(1 / 2) + -(1 / 2) * 0 by norm_num,
    show -(1 / 2) + -(1 / 2) * (0 : ℝ) < 0 by norm_num⟩
  have hcol : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
      (K.slabMap ∘ Prod.map s P) (0, v) :=
    IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) K.Ambient ((s.isLocalDiffeomorph 0).prodMap hd)
      (K.slabMap_regular hmem).1
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), |t| ≤ 1 / 16 :=
    (isOpen_lt continuous_abs continuous_const).eventually_mem
      (show |(0 : ℝ)| < 1 / 16 by norm_num) |>.mono fun t h => le_of_lt h
  have he : β ∘ Prod.map id f =ᶠ[𝓝 ((0 : ℝ), v)] K.slabMap ∘ Prod.map s P := by
    filter_upwards [ht.prod_nhds (hflat.and hfP)] with q hq
    show K.move (q.1, sp.topMap (f q.2)) = K.slabMap (s q.1, P q.2)
    rw [hq.2.2, K.move_slabMap_flat hq.1 hq.2.1]
    rfl
  obtain ⟨Φ, hΦ, hΦe⟩ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (Prod.map (id : ℝ → ℝ) f) (0, v) :=
    Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt hβd
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hcol he.symm)
      (continuousAt_id.prodMap hf)
  have hG : ∀ᶠ u in 𝓝 v, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (Prod.map (id : ℝ → ℝ) f) (0, u) := by
    filter_upwards [(Φ.open_source.preimage (Continuous.prodMk_right (0 : ℝ))).mem_nhds hΦ]
      with u hu using ⟨Φ, hu, hΦe⟩
  have hfs : ∀ᶠ u in 𝓝 v, ContMDiffAt (𝓡 2) (𝓡 2) ∞ f u := hG.mono fun u hu =>
    contMDiffAt_snd.comp u (hu.contMDiffAt.comp u (contMDiffAt_const.prodMk contMDiffAt_id))
  have hfd : MDifferentiableAt (𝓡 2) (𝓡 2) f v := hfs.self_of_nhds.mdifferentiableAt (by simp)
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hfs ?_
  have h1 := hG.self_of_nhds.bijective_mfderiv (by simp)
  rw [mfderiv_prodMap mdifferentiableAt_id hfd] at h1
  refine ⟨fun u u' huv => ?_, fun w => ?_⟩
  · exact congrArg Prod.snd (h1.1 (a₁ := ((0 : ℝ), u)) (a₂ := ((0 : ℝ), u')) (Prod.ext rfl huv))
  · obtain ⟨u, hu⟩ := h1.2 ((0 : ℝ), w)
    exact ⟨u.2, congrArg Prod.snd hu⟩

/-- Where the top is flat, it has the orientation of the surface. -/
theorem preservesOrientationAt_top (sp : K.SpaceBordism)
    {P : EuclideanSpace ℝ (Fin 2) → K.surface.carrier}
    (hd : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ P 0)
    (ho : (Manifold.Orientation.euclidean 2).PreservesAt K.surface.orientation P 0)
    (hflat : ∀ u, 1 / 8 ≤ K.footSq (P u)) {f : EuclideanSpace ℝ (Fin 2) → sp.top.carrier}
    (hf : Continuous f) (hfP : ∀ u, sp.topMap (f u) = K.slabMap (-(1 / 2), P u)) :
    Surface.PreservesOrientationAt sp.top.orientation (f ∘ Surface.CircleDomain.planeEquiv) 0 := by
  let β : ℝ × sp.top.carrier → K.Ambient := fun q => K.move (q.1, sp.topMap q.2)
  have hβs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ β :=
    K.contMDiff_move.comp (contMDiff_fst.prodMk (sp.contMDiff_topMap.comp contMDiff_snd))
  have hloc := K.isLocalDiffeomorphAt_top sp hd (Eventually.of_forall hflat) hf.continuousAt
    (Eventually.of_forall hfP)
  have hfd : MDifferentiableAt (𝓡 2) (𝓡 2) f 0 := hloc.mdifferentiableAt (by simp)
  let s := affineLine (-(1 / 2)) (d := -(1 / 2)) (by norm_num)
  have hs : HasDerivAt s (-(1 / 2)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul (-(1 / 2))).const_add (-(1 / 2))).congr_deriv (mul_one _)
  have hmem : (s 0, P 0) ∈ K.slabDomain := ⟨show (-2 : ℝ) < -(1 / 2) + -(1 / 2) * 0 by norm_num,
    show -(1 / 2) + -(1 / 2) * (0 : ℝ) < 0 by norm_num⟩
  have hcolo : (Manifold.lineOrientation.prod (Manifold.Orientation.euclidean 2)).PreservesAt
      (-K.orientation) (K.slabMap ∘ Prod.map s P) (0, 0) := by
    have h1 := (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg hs (by norm_num)
      _ : Manifold.lineOrientation.PreservesAt (-Manifold.lineOrientation) s 0).prodMap ho
      (p := ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))))
      (hs.differentiableAt.mdifferentiableAt) (hd.mdifferentiableAt (by simp))
    rw [Manifold.Orientation.neg_prod] at h1
    exact Manifold.Orientation.PreservesAt.comp (g := K.slabMap) (f := Prod.map s P)
      (K.slabMap_regular hmem).2.neg h1
      ((K.slabMap_regular hmem).1.mdifferentiableAt (by simp))
      (hs.differentiableAt.mdifferentiableAt.prodMap (hd.mdifferentiableAt (by simp)))
  have he : β ∘ Prod.map id f =ᶠ[𝓝 ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))]
      K.slabMap ∘ Prod.map s P := by
    filter_upwards [((isOpen_lt continuous_abs continuous_const).preimage continuous_fst).mem_nhds
      (show |((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))).1| < 1 / 16 by norm_num)] with q hq
    show K.move (q.1, sp.topMap (f q.2)) = K.slabMap (s q.1, P q.2)
    rw [hfP, K.move_slabMap_flat (le_of_lt (show |q.1| < 1 / 16 from hq)) (hflat _)]
    rfl
  have hGo : (Manifold.lineOrientation.prod (Manifold.Orientation.euclidean 2)).PreservesAt
      (Manifold.lineOrientation.prod sp.top.orientation) (Prod.map id f) (0, 0) :=
    Manifold.Orientation.PreservesAt.of_comp_left (sp.preservesAt_move (f 0))
      (hcolo.congr_of_eventuallyEq he.symm) (hβs.mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMap hfd)
  have hfo : (Manifold.Orientation.euclidean 2).PreservesAt sp.top.orientation f 0 := by
    refine ((Manifold.Orientation.euclidean 2).preservesAt_or_neg _
      (hloc.bijective_mfderiv (by simp))).resolve_right fun hn => ?_
    have h1 := (Manifold.Orientation.preservesAt_id Manifold.lineOrientation (0 : ℝ)).prodMap hn
      (p := ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))) mdifferentiableAt_id hfd
    rw [Manifold.Orientation.prod_neg] at h1
    exact hGo.not_neg h1
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = Surface.CircleDomain.planeEquiv (0 : ℂ) :=
    (map_zero _).symm
  exact Surface.preservesOrientationAt_of_preservesAt hf (h0 ▸ hfd) (h0 ▸ hfo)

end HandleSite

end BordismPresentation.ModularFunctor

end
