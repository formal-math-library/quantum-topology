import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.DiscPlumbing.Squeeze
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.FigureEightResolution

/-!
# The squeezed crossing and its smoothings lie in the core

Each of the squeezed figure eight with either branch raised and its two smoothings consists of
points of the flat figure eight and of points over the window at heights close to the middle, so
all four links lie in the core of the thickened twice-punctured disc.
-/

noncomputable section

open Real Set

namespace Canon.Skein.DiscPlumbing

open Closure TwicePuncturedDisc
open Skein.Torus (toHeight coe_toHeight squash_eq_self Window)

/-- A flat point of the closed crossing lands in the core. -/
lemma squeezePoint_proj_mem_core_of_eight {u w q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1)
    (hu : u ^ 2 = gsq q) (hw : w ^ 2 = 64 * (q * (1 - q))) :
    (squeezePoint (pt u w 0)).proj ∈ core := by
  have hmem : (squeezeX u, w / 10) ∈ spine := by
    refine .inl (range_kinkCurve ▸ ⟨q, ⟨h₀, h₁⟩, ?_, ?_⟩)
    · rw [profileX, ← hu, sqrt_sq_eq_abs, abs_squeezeX]
    · rw [profileY, ← hw, sqrt_sq_eq_abs, abs_div]
      norm_num
  rw [squeezePoint_pt, discPoint_proj, height_zero]
  refine .inl ⟨?_, Subtype.ext (coe_toHeight (by norm_num))⟩
  rw [mem_preimage, coe_toDisc (spine_subset_disc hmem)]
  exact hmem

/-- A point close to the crossing lands in the core. -/
lemma squeezePoint_proj_mem_core_of_le {u w z : ℝ} (hu : u ^ 2 ≤ 9 / 16) (hw : w ^ 2 ≤ 9 / 16)
    (hz : |z| ≤ 3 / 4) : (squeezePoint (pt u w z)).proj ∈ core := by
  have hu' : |u| ≤ 3 / 4 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
  have hw' : |w| ≤ 3 / 4 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
  have hmem : (squeezeX u, w / 10) ∈ window := by
    refine mem_window.2 ⟨?_, ?_⟩
    · have h3 : |(|u| / 3)| ≤ 3 / 4 := by
        rw [abs_div, abs_abs]
        norm_num
        linarith
      rw [abs_squeezeX, squeezeX, squash_eq_self (by linarith)]
      nlinarith [holeScale_pos]
    · show |w / 10| ≤ 3 / 40
      rw [abs_div]
      norm_num
      linarith
  have hh : Window.height z ∈ Ioo (0 : ℝ) 1 := Window.height_mem (by linarith)
  rw [squeezePoint_pt, discPoint_proj]
  refine .inr ⟨?_, ?_⟩
  · rw [mem_preimage, coe_toDisc (window_subset_disc hmem)]
    exact hmem
  · show |(toHeight (Window.height z) : ℝ) - 1 / 2| ≤ 3 / 32
    rw [coe_toHeight hh, Window.height, add_sub_cancel_left, abs_div]
    norm_num
    linarith

/-- The points of the closed crossing with one branch raised, on either side, land in the core. -/
lemma squeezePoint_proj_mem_core_kink (t : ℝ) {u : ℝ} (hu : u ^ 2 = ucoord t ^ 2) :
    (squeezePoint (pt u (wcoord t) (zcoord t))).proj ∈ core := by
  by_cases hz : zcoord t = 0
  · rw [hz]
    exact squeezePoint_proj_mem_core_of_eight (sq_nonneg _) (sn_sq_le_one t)
      (hu.trans (ucoord_sq t)) (wcoord_sq t)
  · have hb := lt_of_bend_ne_zero (left_ne_zero_of_mul hz)
    have hc : 1 / 2 < cn t := by
      by_contra h
      exact right_ne_zero_of_mul hz (Real.smoothTransition.zero_of_nonpos (by linarith))
    have hq : sn t ^ 2 ≤ 1 / 4 := by
      have := wcoord_sq t
      have := sn_sq_add_cn_sq t
      nlinarith
    refine squeezePoint_proj_mem_core_of_le ?_ (by linarith) ?_
    · rw [hu, ucoord_sq, gsq_of_le hq, ← wcoord_sq]
      linarith
    · rw [zcoord, abs_mul, abs_of_nonneg (bend_nonneg _),
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      nlinarith [bend_le (wcoord t ^ 2), bend_nonneg (wcoord t ^ 2),
        Real.smoothTransition.nonneg (4 * cn t - 2), Real.smoothTransition.le_one (4 * cn t - 2)]

/-- A link given by squeezed points lies in the core if each of them does. -/
lemma image_subset_core {L : FramedLink discModel (twicePuncturedDisc × openUnitInterval)}
    {T : Set (EuclideanSpace ℝ (Fin 3))} (hL : L.support = squeezePoint '' T)
    (h : ∀ p ∈ T, (squeezePoint p).proj ∈ core) : L.image ⊆ core := by
  rw [FramedLink.image, hL, image_image]
  exact image_subset_iff.2 h

/-- The squeezed crossing lies in the core. -/
theorem image_kinkLink_subset_core : kinkLink.image ⊆ core :=
  image_subset_core support_kinkLink fun p hp => by
    rw [exists_pt p] at hp ⊢
    obtain ⟨t, hu, hw, hz⟩ := mem_kink_image.1 hp
    rw [← hw, ← hz]
    exact squeezePoint_proj_mem_core_kink t (by rw [hu])

/-- The squeezed crossing with the other branch raised lies in the core. -/
theorem image_switchedLink_subset_core : switchedLink.image ⊆ core :=
  image_subset_core support_switchedLink fun p hp => by
    obtain ⟨p, hp, rfl⟩ := hp
    rw [exists_pt p] at hp ⊢
    obtain ⟨t, hu, hw, hz⟩ := mem_kink_image.1 hp
    rw [transpose_pt, ← hw, ← hz]
    exact squeezePoint_proj_mem_core_kink t (by rw [hu, neg_sq])

/-- The squeezed smoothing with one circle lies in the core. -/
theorem image_oneLink_subset_core : oneLink.image ⊆ core :=
  image_subset_core support_oneLink fun p hp => by
    rw [exists_pt p] at hp ⊢
    obtain ⟨t, hu, hw, hz⟩ := mem_oneCircle_image.1 hp
    rw [← hu, ← hw, ← hz]
    by_cases hb : bend (ucoord t ^ 2) = 0
    · exact squeezePoint_proj_mem_core_of_eight (sq_nonneg _) (sn_sq_le_one t) (ucoord_sq t)
        (by rw [cn_mul_mcoord_sq, hb]; ring)
    · have hb' := lt_of_bend_ne_zero hb
      have hg := ucoord_sq t ▸ le_gsq (sq_nonneg (sn t))
      refine squeezePoint_proj_mem_core_of_le (by linarith) ?_ (by norm_num)
      rw [cn_mul_mcoord_sq]
      linarith [bend_le (ucoord t ^ 2)]

/-- The squeezed smoothing with two circles lies in the core. -/
theorem image_twoLink_subset_core : twoLink.image ⊆ core :=
  image_subset_core support_twoLink fun p hp => by
    rw [exists_pt p] at hp ⊢
    obtain ⟨t, hu, hw, hz⟩ := mem_twoCircles_image.1 hp
    rw [← hw, ← hz]
    have hu2 : (p 0 - p 1) ^ 2 = twoSq t := by rw [← sq_abs, hu, sq_sqrt (twoSq_pos t).le]
    by_cases h : 1 / 4 ≤ qcoord t ∨ bend (16 * sn t ^ 2) = 0
    · exact squeezePoint_proj_mem_core_of_eight (qcoord_nonneg t) (qcoord_le_one t)
        (hu2.trans (twoSq_eq h)) (by rw [qcoord_mul]; ring)
    · push Not at h
      have h16 := lt_of_bend_ne_zero h.2
      have hg := gsq_of_le h.1.le
      rw [qcoord_mul] at hg
      refine squeezePoint_proj_mem_core_of_le ?_ (by linarith) (by norm_num)
      rw [hu2, twoSq, hg]
      nlinarith [Real.smoothTransition.le_one (2 - 8 * qcoord t), bend_le (16 * sn t ^ 2),
        Real.smoothTransition.nonneg (2 - 8 * qcoord t), bend_nonneg (16 * sn t ^ 2)]

end Canon.Skein.DiscPlumbing

end
