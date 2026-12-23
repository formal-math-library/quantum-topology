import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.BandSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeGermGluing
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The height on the cylinder surgered along a band

Off the tube of a band in the middle of the identity cylinder the time minus one half is unchanged
by the surgery. It extends over the new solid torus to a smooth function with the sign of the
time minus one half off the core, and the signed sine of the angle on the core.

## Main definitions

* `Canon.DecoratedSurface.BandSurgery.height`

## Main results

* `Canon.DecoratedSurface.BandSurgery.contMDiff_height`
* `Canon.DecoratedSurface.BandSurgery.height_glue_pos_iff`
-/

noncomputable section

open Set Filter Function Topology Real Module
open scoped Manifold ContDiff

namespace Canon.DecoratedSurface.BandSurgery

open Link (tubeCover surjective_tubeCover)

/-- A cutoff of the new solid torus, one near the core. -/
def coreBump : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The height on the new solid torus: the signed sine of the angle near the core, the time minus
one half away from it. -/
def tubeHeight (ε : ℤˣ) (q : Circle × ℂ) : ℝ :=
  coreBump q.2 * (((ε : ℤ) : ℝ) * (q.1 : ℂ).im) +
    (1 - coreBump q.2) * (arctan (‖q.2‖ * (((ε : ℤ) : ℝ) * (q.1 : ℂ).im)) / (2 * π))

lemma cast_units_mul_self (ε : ℤˣ) : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

private lemma arctan_div_pos {r s : ℝ} (hr : 0 < r) (hs : s ≠ 0) : 0 < arctan (r * s) / s := by
  rcases hs.lt_or_gt with h | h
  · exact div_pos_of_neg_of_neg (arctan_lt_zero.2 (mul_neg_of_pos_of_neg hr h)) h
  · exact div_pos (arctan_pos.2 (mul_pos hr h)) h

/-- The height on the torus is a positive multiple of the signed sine. -/
lemma exists_tubeHeight_eq (ε : ℤˣ) (q : Circle × ℂ) :
    ∃ c, 0 < c ∧ tubeHeight ε q = c * (((ε : ℤ) : ℝ) * (q.1 : ℂ).im) := by
  unfold tubeHeight
  set s := ((ε : ℤ) : ℝ) * (q.1 : ℂ).im
  set a := coreBump q.2
  rcases eq_or_ne s 0 with hs | hs
  · exact ⟨1, one_pos, by simp [hs]⟩
  rcases eq_or_ne q.2 0 with hv | hv
  · exact ⟨a, coreBump.pos_of_mem_ball (by simp [hv, coreBump]), by simp [hv]⟩
  refine ⟨a + (1 - a) * (arctan (‖q.2‖ * s) / s / (2 * π)), ?_, by field_simp⟩
  have hk : 0 < arctan (‖q.2‖ * s) / s / (2 * π) :=
    div_pos (arctan_div_pos (norm_pos_iff.2 hv) hs) two_pi_pos
  have ha0 : 0 ≤ a := coreBump.nonneg
  rcases (coreBump.le_one (x := q.2)).lt_or_eq with h | h
  · exact add_pos_of_nonneg_of_pos ha0 (mul_pos (sub_pos.2 h) hk)
  · simp [show a = 1 from h]

lemma tubeHeight_core (ε : ℤˣ) (z : Circle) :
    tubeHeight ε (z, 0) = ((ε : ℤ) : ℝ) * (z : ℂ).im := by
  simp [tubeHeight, coreBump.one_of_mem_closedBall (show (0 : ℂ) ∈ _ by simp [coreBump])]

lemma contMDiff_tubeHeight (ε : ℤˣ) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (tubeHeight ε) := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  let G : ℂ × ℂ → ℝ := fun p => coreBump p.2 * (((ε : ℤ) : ℝ) * p.1.im) +
    (1 - coreBump p.2) * (arctan (‖p.2‖ * (((ε : ℤ) : ℝ) * p.1.im)) / (2 * π))
  have ha : ContDiff ℝ ∞ fun p : ℂ × ℂ => coreBump p.2 := coreBump.contDiff.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun p : ℂ × ℂ => ((ε : ℤ) : ℝ) * p.1.im :=
    contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_fst)
  have hG : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 fun p => by
    rcases eq_or_ne p.2 0 with hv | hv
    · refine ((ha.mul hs).contDiffAt).congr_of_eventuallyEq ?_
      have h1 : ∀ᶠ x in 𝓝 p, coreBump x.2 = 1 :=
        (continuous_snd.tendsto' p 0 hv).eventually coreBump.eventuallyEq_one
      filter_upwards [h1] with x hx
      simp [G, hx]
    · have hn : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ => ‖x.2‖) p := contDiffAt_snd.norm ℝ hv
      exact (ha.mul hs).contDiffAt.add ((contDiffAt_const.sub ha.contDiffAt).mul
        ((contDiff_arctan.contDiffAt.comp p (hn.mul hs.contDiffAt)).div_const _))
  exact hG.contMDiff.comp
    (((contMDiff_coe_sphere (n := 1)).comp contMDiff_fst).prodMk_space contMDiff_snd)

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r} (B : S.BandSurgery)

/-- The time minus one half, extended over the new solid torus. -/
def height : B.manifold.carrier → ℝ :=
  extend (B.newTube 0) (tubeHeight B.sign) fun q => ((B.unglue q).2 : ℝ) - 1 / 2

theorem injective_newTube : Injective (B.newTube 0) :=
  (B.isSurgery.gluing.newTube_isOpenEmbedding 0).injective

theorem height_newTube (q : Circle × ℂ) : B.height (B.newTube 0 q) = tubeHeight B.sign q :=
  B.injective_newTube.extend_apply _ _ _

/-- On the new core the height is the signed sine of the angle. -/
theorem height_newTube_core (z : Circle) :
    B.height (B.newTube 0 (z, 0)) = ((B.sign : ℤ) : ℝ) * (z : ℂ).im :=
  (B.height_newTube _).trans (tubeHeight_core _ z)

/-- Off its core the new tube is the old one with the circles exchanged. -/
theorem newTube_eq {q : Circle × ℂ} (hq : q.2 ≠ 0) :
    B.newTube 0 q = B.glue (B.tube (exchangeCircles q)) ∧
      B.tube (exchangeCircles q) ∈ B.exterior := by
  have hx := exchangeCircles_snd_ne_zero (p := q) hq
  refine ⟨?_, (B.isSurgery.gluing.link.tube 0).notMem hx⟩
  rw [B.isSurgery.gluing.gluing 0 (exchangeCircles q).1 _ hx, Prod.mk.eta,
    exchangeCircles_exchangeCircles hq]

/-- The new tube in the coordinates of the band. -/
theorem newTube_eq_band (w : Circle) {v : ℂ} (hv : v ≠ 0) :
    B.newTube 0 (w, v) = B.glue (B.band (v.arg / (2 * π), ‖v‖ * (w : ℂ).re),
        middleTime (((B.sign : ℤ) : ℝ) * (‖v‖ * (w : ℂ).im))) ∧
      (B.band (v.arg / (2 * π), ‖v‖ * (w : ℂ).re),
        middleTime (((B.sign : ℤ) : ℝ) * (‖v‖ * (w : ℂ).im))) ∈ B.exterior := by
  have hx : exchangeCircles (w, v) = tubeCover (v.arg / (2 * π), (‖v‖ : ℂ) * w) :=
    Prod.ext (by simp [exchangeCircles, tubeCover, mul_div_cancel₀ _ two_pi_pos.ne']) rfl
  have h := B.tube_apply (v.arg / (2 * π), (‖v‖ : ℂ) * w)
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h
  rw [← h, ← hx]
  exact B.newTube_eq (q := (w, v)) hv

private theorem mem_range_tube {p : S.Tube} (hp : p ∈ B.exterior)
    (h : B.glue p ∈ range (B.newTube 0)) : p ∈ range B.tube := by
  obtain ⟨⟨w, v⟩, hq⟩ := h
  rcases eq_or_ne v 0 with rfl | hv
  · exact absurd (B.coreCircle_coreTube.ge ⟨w, hq⟩) (B.glue_notMem_core hp)
  · rw [(B.newTube_eq (q := (w, v)) hv).1] at hq
    rw [← B.injOn_glue (B.newTube_eq (q := (w, v)) hv).2 hp hq]
    exact mem_range_self _

/-- Off the tube the height is the time minus one half. -/
theorem height_glue {p : S.Tube} (hp : p ∉ range B.tube) :
    B.height (B.glue p) = (p.2 : ℝ) - 1 / 2 := by
  have hp' : p ∈ B.exterior := fun h => hp (coreCircle_subset_range _ h)
  rw [height, extend_apply' _ _ _ fun h => hp (B.mem_range_tube hp' h), B.unglue_glue hp']

/-- Off the core the height is a positive multiple of the time minus one half. -/
theorem exists_height_glue_eq {p : S.Tube} (hp : p ∈ B.exterior) :
    ∃ k, 0 < k ∧ B.height (B.glue p) = k * ((p.2 : ℝ) - 1 / 2) := by
  by_cases hpτ : p ∈ range B.tube
  swap
  · exact ⟨1, one_pos, by rw [B.height_glue hpτ, one_mul]⟩
  obtain ⟨⟨z, u⟩, rfl⟩ := hpτ
  have hu : u ≠ 0 := fun hu => hp ⟨z, by rw [hu]⟩
  obtain ⟨⟨a, u'⟩, hau⟩ := surjective_tubeCover (z, u)
  obtain rfl : u' = u := congrArg Prod.snd hau
  rw [B.isSurgery.gluing.gluing 0 z u' hu, B.height_newTube]
  obtain ⟨k, hk, hk'⟩ := exists_tubeHeight_eq B.sign (exchangeCircles (z, u'))
  rw [hk', ← hau, B.tube_apply, coe_middleTime, add_sub_cancel_left]
  have him : ((exchangeCircles (z, u')).1 : ℂ).im = u'.im / ‖u'‖ := by
    show (Circle.exp u'.arg : ℂ).im = _
    rw [coe_exp_arg_eq_div hu, Complex.div_ofReal_im]
  rw [← hau] at him
  simp only [him]
  rcases eq_or_ne (((B.sign : ℤ) : ℝ) * u'.im) 0 with h0 | h0
  · exact ⟨1, one_pos, by rw [h0, mul_div_assoc', h0]; simp⟩
  · refine ⟨k / ‖u'‖ / (arctan (1 * (((B.sign : ℤ) : ℝ) * u'.im)) /
      (((B.sign : ℤ) : ℝ) * u'.im)) * (2 * π), mul_pos
        (div_pos (div_pos hk (norm_pos_iff.2 hu)) (arctan_div_pos one_pos h0)) two_pi_pos, ?_⟩
    have : arctan (((B.sign : ℤ) : ℝ) * u'.im) ≠ 0 := arctan_eq_zero_iff.not.2 h0
    rw [one_mul]
    field_simp

theorem height_glue_pos_iff {p : S.Tube} (hp : p ∈ B.exterior) :
    0 < B.height (B.glue p) ↔ 1 / 2 < (p.2 : ℝ) := by
  obtain ⟨k, hk, hk'⟩ := B.exists_height_glue_eq hp
  rw [hk', mul_pos_iff_of_pos_left hk, sub_pos]

theorem height_glue_nonpos_iff {p : S.Tube} (hp : p ∈ B.exterior) :
    B.height (B.glue p) ≤ 0 ↔ (p.2 : ℝ) ≤ 1 / 2 := by
  rw [← not_lt, B.height_glue_pos_iff hp, not_lt]

theorem height_glue_eq_zero_iff {p : S.Tube} (hp : p ∈ B.exterior) :
    B.height (B.glue p) = 0 ↔ (p.2 : ℝ) = 1 / 2 := by
  obtain ⟨k, hk, hk'⟩ := B.exists_height_glue_eq hp
  rw [hk', mul_eq_zero, or_iff_right hk.ne', sub_eq_zero]

private theorem notMem_range_tube {p : S.Tube} (h : (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1) :
    p ∉ range B.tube := by
  rintro ⟨q, rfl⟩
  obtain ⟨h1, h2⟩ := (B.tube_mem q).2
  rcases h with h | h <;> linarith

theorem height_inFace (x : S.surface.carrier) : B.height (B.manifold.inFace x) = -(1 / 2) := by
  rw [← B.glue_inFace, B.height_glue (B.notMem_range_tube (.inl rfl))]
  norm_num

theorem height_outFace (x : S.surface.carrier) : B.height (B.manifold.outFace x) = 1 / 2 := by
  rw [← B.glue_outFace, B.height_glue (B.notMem_range_tube (.inr rfl))]
  norm_num

/-- The height is smooth. -/
theorem contMDiff_height : ContMDiff (collarModel 2) 𝓘(ℝ, ℝ) ∞ B.height := fun q => by
  set K := B.newTube 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) (1 / 2))
  have hKc : IsClosed K := ((isCompact_univ.prod (isCompact_closedBall _ _)).image
    (B.isSurgery.gluing.newTube_isOpenEmbedding 0).continuous).isClosed
  by_cases hq : q ∈ K
  · obtain ⟨z, -, rfl⟩ := hq
    refine (B.isSurgery.gluing.newTube_isLocalDiffeomorph 0 z).contMDiffAt_comp_iff_o.1 ?_
    rw [show B.height ∘ B.newTube 0 = tubeHeight B.sign from funext B.height_newTube]
    exact contMDiff_tubeHeight B.sign z
  have hq' : q ∈ (coreCircle B.coreTube)ᶜ := fun h => by
    obtain ⟨z, hz⟩ := B.coreCircle_coreTube.subset h
    exact hq ⟨(z, 0), ⟨mem_univ _, by simp⟩, hz⟩
  refine ((((contMDiff_subtypeVal_Icc (n := ∞)).comp contMDiff_snd).contMDiffAt.comp q
    (B.isLocalDiffeomorphAt_unglue hq').contMDiffAt).sub
      (contMDiffAt_const (c := (1 / 2 : ℝ)))).congr_of_eventuallyEq ?_
  filter_upwards [hKc.isOpen_compl.mem_nhds hq] with x hx
  by_cases hxr : x ∈ range (B.newTube 0)
  · obtain ⟨⟨w, v⟩, rfl⟩ := hxr
    have hv : 1 / 2 ≤ ‖v‖ :=
      le_of_lt (by simpa using fun hle => hx ⟨(w, v), ⟨mem_univ _, hle⟩, rfl⟩)
    have hv0 : v ≠ 0 := fun h0 => by simp [h0] at hv; linarith
    obtain ⟨e1, e2⟩ := B.newTube_eq_band w hv0
    have hz : coreBump v = 0 := coreBump.zero_of_le_dist (by simpa [coreBump] using hv)
    rw [B.height_newTube]
    simp only [comp_apply, e1, B.unglue_glue e2, coe_middleTime, tubeHeight, hz]
    ring_nf
  · exact extend_apply' _ _ _ hxr

end Canon.DecoratedSurface.BandSurgery

end
