import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.RegionTopology
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.CoordsMove
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Sections of a graph region

Sections of a graph region keep a margin from the two bounds, proportional to the width, and their
convex combinations are sections. A curve that leaves the vertex of a region with a slope between
those of the bounds runs into the region.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- A continuous function is a positive multiple of another positive one on a half open interval,
if at the closed left end both are positive, or both vanish with positive slopes. -/
lemma exists_pos_mul_le {f W : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hW : ContinuousOn W (Icc a b)) (hf0 : ∀ u ∈ Ioc a b, 0 < f u)
    (hW0 : ∀ u ∈ Ioc a b, 0 < W u)
    (ha : 0 < f a ∧ 0 < W a ∨ f a = 0 ∧ W a = 0 ∧ ∃ f' W' : ℝ, 0 < f' ∧ 0 < W' ∧
      HasDerivWithinAt f f' (Icc a b) a ∧ HasDerivWithinAt W W' (Icc a b) a) :
    ∃ τ > 0, ∀ u ∈ Ioc a b, τ * W u ≤ f u := by
  obtain ⟨L, hL, hlim⟩ : ∃ L > 0, Tendsto (fun u => f u / W u) (𝓝[Icc a b \ {a}] a) (𝓝 L) := by
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2, f', W', hf', hW', hdf, hdW⟩
    · exact ⟨f a / W a, div_pos h1 h2, ((hf a (left_mem_Icc.2 hab.le)).div
        (hW a (left_mem_Icc.2 hab.le)) h2.ne').mono_left (nhdsWithin_mono a sdiff_subset)⟩
    · refine ⟨f' / W', div_pos hf' hW', ((hasDerivWithinAt_iff_tendsto_slope.1 hdf).div
        (hasDerivWithinAt_iff_tendsto_slope.1 hdW) hW'.ne').congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [Pi.div_apply, slope_def_field, slope_def_field, h1, h2, sub_zero, sub_zero,
        div_div_div_cancel_right₀ (sub_ne_zero.2 hu.2)]
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhdsWithin_iff.1 (hlim (Ioi_mem_nhds (half_lt_self hL)))
  have hsub : Icc (min (a + δ / 2) b) b ⊆ Ioc a b := fun u hu =>
    ⟨lt_of_lt_of_le (lt_min (by linarith) hab) hu.1, hu.2⟩
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (min_le_right _ b))
    ((hf.mono (hsub.trans Ioc_subset_Icc_self)).div (hW.mono (hsub.trans Ioc_subset_Icc_self))
      fun u hu => (hW0 u (hsub hu)).ne')
  refine ⟨min (L / 2) (f m / W m), lt_min (by linarith) (div_pos (hf0 m (hsub hm)) (hW0 m (hsub
    hm))),
    fun u hu => ?_⟩
  rw [← le_div_iff₀ (hW0 u hu)]
  rcases lt_or_ge u (min (a + δ / 2) b) with h | h
  · have hd : u ∈ Metric.ball a δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hu.1)]
      linarith [h.trans_le (min_le_left _ _)]
    exact (min_le_left _ _).trans (show L / 2 < f u / W u from
      hball ⟨hd, Ioc_subset_Icc_self hu, hu.1.ne'⟩).le
  · exact (min_le_right _ _).trans (hmin ⟨h, hu.2⟩)

/-- A function on the unit interval that vanishes at an end with positive turned slope is positive
near it. -/
lemma eventually_pos_of_endSlope {f : ℝ → ℝ} {d : ℝ} {β : Bool} (hf : f (endParam β) = 0)
    (hd : HasDerivWithinAt f d (paramDomain true) (endParam β))
    (hpos : 0 < (bif β then (-1 : ℝ) else 1) * d) :
    ∀ᶠ t in 𝓝[paramDomain true \ {endParam β}] (endParam β), 0 < f t := by
  have h := hasDerivWithinAt_iff_tendsto_slope.1 hd
  cases β
  · filter_upwards [h (Ioi_mem_nhds (by simpa using hpos : (0 : ℝ) < d)), self_mem_nhdsWithin]
      with t ht hmem
    have h1 : 0 < t - endParam false := by
      have h2 : t ≠ 0 := by simpa [endParam] using hmem.2
      simpa [endParam] using lt_of_le_of_ne (show (0 : ℝ) ≤ t from hmem.1.1) h2.symm
    have ht' : 0 < slope f (endParam false) t := ht
    rw [slope_def_field, hf, sub_zero] at ht'
    exact (div_pos_iff_of_pos_right h1).1 ht'
  · filter_upwards [h (Iio_mem_nhds (by simpa using hpos : d < 0)), self_mem_nhdsWithin]
      with t ht hmem
    have h1 : t - endParam true < 0 := by
      have h2 : t ≠ 1 := by simpa [endParam] using hmem.2
      simpa [endParam] using lt_of_le_of_ne (show t ≤ (1 : ℝ) from hmem.1.2) h2
    have ht' : slope f (endParam true) t < 0 := ht
    rw [slope_def_field, hf, sub_zero] at ht'
    rcases div_neg_iff.1 ht' with h3 | h3
    · exact h3.1
    · linarith [h3.2]

/-- The turned slope of a function at an end where it is least is not negative. -/
lemma endSlope_nonneg {f : ℝ → ℝ} {d : ℝ} {β : Bool}
    (hd : HasDerivWithinAt f d (paramDomain true) (endParam β))
    (hmin : ∀ᶠ t in 𝓝[paramDomain true] (endParam β), f (endParam β) ≤ f t) :
    0 ≤ (bif β then (-1 : ℝ) else 1) * d := by
  by_contra hneg
  have := eventually_pos_of_endSlope (f := fun t => f (endParam β) - f t) (sub_self _)
    (hd.const_sub _) (by rw [mul_neg]; linarith)
  have hne : (𝓝[paramDomain true \ {endParam β}] (endParam β)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    cases β <;> simp [endParam, paramDomain]
  obtain ⟨t, h1, h2⟩ :=
    (this.and (hmin.filter_mono (nhdsWithin_mono _ sdiff_subset))).exists
  linarith

@[simp] lemma planePoint_apply_zero (u v : ℝ) : planePoint u v 0 = u := rfl

@[simp] lemma planePoint_apply_one (u v : ℝ) : planePoint u v 1 = v := rfl

namespace GraphRegion

variable (R : GraphRegion S)

/-- The width of a region. -/
def width (u : ℝ) : ℝ := R.hi u - R.lo u

lemma width_pos {u : ℝ} (hu : u ∈ Ioc R.a R.b) : 0 < R.width u := sub_pos.2 (R.lo_lt_hi u hu)

lemma bandRegion_subset_target : bandRegion R.a R.b R.lo R.hi ⊆ R.coords.target :=
  R.bandRegion_subset_closedBand.trans R.closedBand_subset_target

/-- The coordinates cut down to the open region. -/
def openCoords : PlaneCoords S :=
  R.coords.restrict R.isOpen_bandRegion R.bandRegion_subset_target

lemma openCoords_source : R.openCoords.source = R.carrier := R.carrier_eq.symm

lemma carrier_subset_freePoints : R.carrier ⊆ S.freePoints := by
  rintro _ ⟨z, ⟨hu, hv⟩, rfl⟩
  rw [← GraphRegion.planePoint_eta z]
  exact R.interior _ (Ioo_subset_Icc_self hu) _ (Ioo_subset_Icc_self hv)
    fun h => absurd h hu.1.ne'

/-- A point of the closed band at a marked point is the vertex. -/
lemma eq_of_invFun_mem_marked {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ R.closedBand)
    (hm : R.coords.invFun z ∈ S.marked) :
    R.lo R.a = R.hi R.a ∧ z = planePoint R.a (R.lo R.a) := by
  have h : ¬(z 0 = R.a → R.lo R.a < R.hi R.a) := fun h => by
    have := (R.interior _ hz.1 _ hz.2 h).2
    rw [GraphRegion.planePoint_eta] at this
    exact this hm
  obtain ⟨h0, h1⟩ := Classical.not_imp.1 h
  have hclosed : R.lo R.a = R.hi R.a := (R.left_end.resolve_left h1).1
  refine ⟨hclosed, ?_⟩
  conv_lhs => rw [← GraphRegion.planePoint_eta z, h0]
  have hv := hz.2
  rw [h0, ← hclosed] at hv
  rw [le_antisymm hv.2 hv.1]

namespace IsSection

variable {R} {g g' : ℝ → ℝ}

lemma contDiffOn (hg : R.IsSection g) : ContDiffOn ℝ ∞ g (Icc R.a R.b) := hg.1

lemma mem_band (hg : R.IsSection g) {u : ℝ} (hu : u ∈ Ioo R.a R.b) :
    planePoint u (g u) ∈ bandRegion R.a R.b R.lo R.hi :=
  ⟨by simpa using hu, by simpa using hg.2.1 u (Ioo_subset_Ioc_self hu)⟩

lemma mem_closedBand (hg : R.IsSection g) {u : ℝ} (hu : u ∈ Icc R.a R.b) :
    planePoint u (g u) ∈ R.closedBand := by
  refine ⟨by simpa using hu, ?_⟩
  simp only [planePoint_apply_one, planePoint_apply_zero]
  rcases eq_or_lt_of_le hu.1 with rfl | h
  · rcases R.left_end with h' | ⟨h', -⟩
    · exact Ioo_subset_Icc_self (hg.2.2.1 h')
    · rw [(hg.2.2.2 h').1, ← h']; exact left_mem_Icc.2 le_rfl
  · exact Ioo_subset_Icc_self (hg.2.1 u ⟨h, hu.2⟩)

lemma hasDerivWithinAt (hg : R.IsSection g) :
    HasDerivWithinAt g (derivWithin g (Icc R.a R.b) R.a) (Icc R.a R.b) R.a :=
  (hg.1.differentiableOn (by simp) _ (left_mem_Icc.2 R.lt.le)).hasDerivWithinAt

/-- A convex combination of sections is a section. -/
lemma combination (hg : R.IsSection g) (hg' : R.IsSection g') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    R.IsSection fun u => g u + t * (g' u - g u) := by
  have hmem : ∀ {l h x y : ℝ}, x ∈ Ioo l h → y ∈ Ioo l h → x + t * (y - x) ∈ Ioo l h :=
    fun hx hy => by
      have := (convex_Ioo _ _).add_smul_sub_mem hx hy ht
      simpa using this
  refine ⟨hg.1.add (contDiffOn_const.mul (hg'.1.sub hg.1)), fun u hu => hmem (hg.2.1 u hu)
    (hg'.2.1 u hu), fun h => hmem (hg.2.2.1 h) (hg'.2.2.1 h), fun h => ⟨?_, ?_⟩⟩
  · simp [(hg.2.2.2 h).1, (hg'.2.2.2 h).1]
  · have hd : HasDerivWithinAt (fun u => g u + t * (g' u - g u)) _ (Icc R.a R.b) R.a :=
      hg.hasDerivWithinAt.add ((hg'.hasDerivWithinAt.sub hg.hasDerivWithinAt).const_mul t)
    rw [hd.derivWithin (uniqueDiffOn_Icc R.lt _ (left_mem_Icc.2 R.lt.le))]
    exact hmem (hg.2.2.2 h).2 (hg'.2.2.2 h).2

/-- A section keeps a margin from both bounds. -/
lemma exists_margin (hg : R.IsSection g) : ∃ τ > 0, τ ≤ 1 / 2 ∧ ∀ u ∈ Ioc R.a R.b,
    τ * R.width u ≤ g u - R.lo u ∧ τ * R.width u ≤ R.hi u - g u := by
  have hd : ∀ f : ℝ → ℝ, ContDiffOn ℝ ∞ f (Icc R.a R.b) →
      HasDerivWithinAt f (derivWithin f (Icc R.a R.b) R.a) (Icc R.a R.b) R.a := fun f hf =>
    (hf.differentiableOn (by simp) _ (left_mem_Icc.2 R.lt.le)).hasDerivWithinAt
  have hlo := hd _ R.contDiffOn_lo
  have hhi := hd _ R.contDiffOn_hi
  have hW : ∀ u ∈ Ioc R.a R.b, 0 < R.width u := fun u hu => R.width_pos hu
  have hWc : ContinuousOn R.width (Icc R.a R.b) :=
    R.contDiffOn_hi.continuousOn.sub R.contDiffOn_lo.continuousOn
  obtain ⟨τ, hτ, hb⟩ := exists_pos_mul_le (f := fun u => g u - R.lo u) R.lt
    (hg.1.continuousOn.sub R.contDiffOn_lo.continuousOn) hWc
    (fun u hu => sub_pos.2 (hg.2.1 u hu).1) hW (by
      rcases R.left_end with h | ⟨h, -, hlt, -⟩
      · exact .inl ⟨sub_pos.2 (hg.2.2.1 h).1, sub_pos.2 h⟩
      · refine .inr ⟨sub_eq_zero.2 (hg.2.2.2 h).1, sub_eq_zero.2 h.symm, _, _,
          sub_pos.2 (hg.2.2.2 h).2.1, sub_pos.2 hlt, hg.hasDerivWithinAt.sub hlo, hhi.sub hlo⟩)
  obtain ⟨τ', hτ', hb'⟩ := exists_pos_mul_le (f := fun u => R.hi u - g u) R.lt
    (R.contDiffOn_hi.continuousOn.sub hg.1.continuousOn) hWc
    (fun u hu => sub_pos.2 (hg.2.1 u hu).2) hW (by
      rcases R.left_end with h | ⟨h, -, hlt, -⟩
      · exact .inl ⟨sub_pos.2 (hg.2.2.1 h).2, sub_pos.2 h⟩
      · refine .inr ⟨sub_eq_zero.2 (h ▸ (hg.2.2.2 h).1.symm), sub_eq_zero.2 h.symm, _, _,
          sub_pos.2 (hg.2.2.2 h).2.2, sub_pos.2 hlt, hhi.sub hg.hasDerivWithinAt, hhi.sub hlo⟩)
  refine ⟨min (min τ τ') (1 / 2), lt_min (lt_min hτ hτ') (by norm_num), min_le_right _ _,
    fun u hu => ⟨?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _))
      (hW u hu).le).trans (hb u hu)
  · exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _))
      (hW u hu).le).trans (hb' u hu)

end IsSection

/-- A curve that leaves the vertex with a slope between those of the bounds runs into the
region. -/
lemma eventually_mem_carrier (hclosed : R.lo R.a = R.hi R.a) {c : ℝ → S.carrier} {β : Bool}
    {d σ : ℝ} (hc : ContinuousWithinAt c (paramDomain true) (endParam β))
    (hend : c (endParam β) = R.vertex)
    (hderiv : HasDerivWithinAt (R.coords ∘ c) (d • planePoint 1 σ) (paramDomain true) (endParam β))
    (hd : 0 < (bif β then (-1 : ℝ) else 1) * d)
    (hσ : σ ∈ Ioo (derivWithin R.lo (Icc R.a R.b) R.a) (derivWithin R.hi (Icc R.a R.b) R.a)) :
    ∀ᶠ t in 𝓝[paramDomain true \ {endParam β}] (endParam β), c t ∈ R.carrier := by
  set e := endParam β
  set P := paramDomain true
  set sgn : ℝ := bif β then -1 else 1
  have hat : planePoint R.a (R.lo R.a) ∈ R.closedBand := by
    refine ⟨by simpa using R.lt.le, ?_⟩
    simp [hclosed]
  have hcd : R.coords (c e) = planePoint R.a (R.lo R.a) := by
    rw [hend]; exact R.coords.right_inv (R.closedBand_subset_target hat)
  have hU : HasDerivWithinAt (fun t => R.coords (c t) 0) d P e := by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt e hderiv
  have hV : HasDerivWithinAt (fun t => R.coords (c t) 1) (d * σ) P e := by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt e hderiv
  have hU0 : R.coords (c e) 0 = R.a := by rw [hcd]; rfl
  have hev1 : ∀ᶠ t in 𝓝[P \ {e}] e, 0 < R.coords (c t) 0 - R.a :=
    eventually_pos_of_endSlope (sub_eq_zero.2 hU0) (hU.sub_const R.a) hd
  have hev2 : ∀ᶠ t in 𝓝[P \ {e}] e, R.coords (c t) 0 < R.b :=
    (hU.continuousWithinAt.eventually_lt_const (hU0.trans_lt R.lt)).filter_mono
      (nhdsWithin_mono e sdiff_subset)
  have hsrc : ∀ᶠ t in 𝓝[P \ {e}] e, c t ∈ R.coords.source :=
    Filter.Eventually.filter_mono (nhdsWithin_mono e sdiff_subset)
      (hc.preimage_mem_nhdsWithin (R.coords.open_source.mem_nhds (by
        rw [hend]; exact R.coords.map_target (R.closedBand_subset_target hat))))
  -- the two bounds along the curve
  have key : ∀ f : ℝ → ℝ, ContDiffOn ℝ ∞ f (Icc R.a R.b) → f R.a = R.lo R.a → ∀ κ : ℝ,
      0 < κ * (σ - derivWithin f (Icc R.a R.b) R.a) →
      ∀ᶠ t in 𝓝[P \ {e}] e, 0 < κ * (R.coords (c t) 1 - f (R.coords (c t) 0)) := by
    intro f hf hfa κ hκ
    have hev3 : ∀ᶠ t in 𝓝[P] e, R.coords (c t) 0 ∈ Icc R.a R.b := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [eventually_nhdsWithin_iff.1 (hev1.and hev2)] with t ht hP
      by_cases hte : t = e
      · rw [hte, hU0]; exact left_mem_Icc.2 R.lt.le
      · obtain ⟨h1, h2⟩ := ht ⟨hP, hte⟩
        exact ⟨by linarith, h2.le⟩
    obtain ⟨V, hV', hVsub⟩ := eventually_iff_exists_mem.1 hev3
    have hfd : HasDerivWithinAt f (derivWithin f (Icc R.a R.b) R.a) (Icc R.a R.b)
        (R.coords (c e) 0) := by
      rw [hU0]
      exact (hf.differentiableOn (by simp) _ (left_mem_Icc.2 R.lt.le)).hasDerivWithinAt
    have h := ((hV.mono inter_subset_left).sub
      (hfd.comp e (hU.mono inter_subset_left) fun t (ht : t ∈ P ∩ V) => hVsub t ht.2)).const_mul κ
    refine eventually_pos_of_endSlope (show κ * (R.coords (c e) 1 - f (R.coords (c e) 0)) = 0 by
      rw [hcd]; simp [hfa])
      ((hasDerivWithinAt_inter' hV').1 h) ?_
    have : 0 < sgn * d * (κ * (σ - derivWithin f (Icc R.a R.b) R.a)) := mul_pos hd hκ
    calc (0 : ℝ) < _ := this
      _ = _ := by ring
  filter_upwards [hev1, hev2, hsrc, key R.lo R.contDiffOn_lo rfl 1 (by linarith [hσ.1]),
    key R.hi R.contDiffOn_hi hclosed.symm (-1) (by linarith [hσ.2])] with t h1 h2 h3 h4 h5
  rw [R.carrier_eq]
  exact ⟨h3, ⟨by linarith, h2⟩, by linarith, by linarith⟩

end GraphRegion

end Canon.MarkedSurface

end
