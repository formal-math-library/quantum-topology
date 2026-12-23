import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.Crossings
import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.CrossingGerm
import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.Grid

/-!
# The neighbourhood of two curves meeting twice with opposite signs

Two transverse curves of an oriented surface that meet in two points with opposite signs are the
axes of a pillow map.
-/

noncomputable section

open Real Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.QuantumCommutation

open Skein Skein.Torus Skein.Plumbing

/-- Being the same point of the pillowcase is an equivalence relation. -/
theorem equivalence_pillowRel : Equivalence PillowRel where
  refl v := ⟨0, 0, .inl ⟨by simp, by simp⟩⟩
  symm := by
    rintro v w ⟨m, n, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
    · exact ⟨-m, -n, .inl ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
    · exact ⟨m, n, .inr ⟨by linarith, by linarith⟩⟩
  trans := by
    rintro u v w ⟨m, n, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ ⟨m', n', ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩⟩
    · exact ⟨m + m', n + n', .inl ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
    · exact ⟨m + m', n + n', .inr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
    · exact ⟨m - m', n - n', .inr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
    · exact ⟨m - m', n - n', .inl ⟨by push_cast; linarith, by push_cast; linarith⟩⟩

/-- Points of the pillowcase differ by symmetries of the grid. -/
lemma PillowRel.exists_gridSymm {v w : ℝ × ℝ} (h : PillowRel v w) :
    ∃ (σ : ℝ) (m n : ℤ), (σ = 1 ∨ σ = -1) ∧ v = gridSymm σ m n w ∧
      ∀ u, PillowRel (gridSymm σ m n u) u := by
  obtain ⟨m, n, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := h
  · refine ⟨1, 2 * m, 2 * n, .inl rfl, ?_, fun u => ⟨m, n, .inl ⟨?_, ?_⟩⟩⟩
    · ext <;> simp [gridSymm, h₁, h₂] <;> ring
    all_goals simp [gridSymm]; ring
  · refine ⟨-1, 2 * m + 1, 2 * n + 1, .inr rfl, ?_, fun u => ⟨m, n, .inr ⟨?_, ?_⟩⟩⟩
    · ext <;> simp [gridSymm, h₁, h₂] <;> ring
    all_goals simp [gridSymm]; ring

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {o : ManifoldOrientation (𝓡 2) F}

/-- Every curve is the core of a positive band with two given positive germs half a period
apart. -/
theorem exists_band_two_germs {c : SimpleClosedCurve (𝓡 2) F} {g₀ g₁ : ℝ × ℝ → F}
    (hg₀ : ∀ᶠ q in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g₀ q)
    (hp₀ : PreservesOrientationAt planeManifoldOrientation o g₀ 0)
    (ha₀ : ∀ᶠ u in 𝓝 0, g₀ (u, 0) = c (0 + u))
    (hg₁ : ∀ᶠ q in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g₁ q)
    (hp₁ : PreservesOrientationAt planeManifoldOrientation o g₁ 0)
    (ha₁ : ∀ᶠ u in 𝓝 0, g₁ (u, 0) = c (1 / 2 + u)) :
    ∃ e w, IsBandOn (EuclideanSpace ℝ (Fin 2)) e w ∧ (∀ t, e (t, 0) = c t) ∧
      (∀ q ∈ strip w, PreservesOrientationAt planeManifoldOrientation o e q) ∧
      (∀ k : ℤ, ∀ᶠ q in 𝓝 0, e ((k : ℝ) + q.1, q.2) = g₀ q) ∧
      ∀ k : ℤ, ∀ᶠ q in 𝓝 0, e (1 / 2 + (k : ℝ) + q.1, q.2) = g₁ q := by
  obtain ⟨e, w, he, hc, hp, hg⟩ := exists_band_germ hg₀ hp₀ ha₀
  obtain ⟨e', w', he', hc', hp', hg', hout⟩ :=
    he.exists_insert_germ hp hg₁ hp₁ (ha₁.mono fun u hu => hu.trans (hc _).symm)
      (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨e', w', he', fun t => (hc' t).trans (hc t), hp', fun k => ?_, fun k => ?_⟩
  · filter_upwards [hg, Metric.ball_mem_nhds (0 : ℝ × ℝ) (show (0 : ℝ) < 1 / 4 by norm_num)]
      with q hq hball
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hball
    rw [zero_add] at hq
    rw [add_comm (k : ℝ), he'.apply_add_int, hout _ _ ?_, hq]
    have h := round_le (q.1 - 1 / 2) 0
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hball.1
    by_contra hn
    have hlt := lt_of_not_ge hn
    obtain ⟨h₃, h₄⟩ := abs_lt.1 hlt
    have a : (-1 : ℝ) < round (q.1 - 1 / 2) := by linarith
    have b : ((round (q.1 - 1 / 2) : ℤ) : ℝ) < 0 := by linarith
    have a' : -1 < round (q.1 - 1 / 2) := by exact_mod_cast a
    have b' : round (q.1 - 1 / 2) < 0 := by exact_mod_cast b
    omega
  · filter_upwards [hg'] with q hq
    rw [add_right_comm, he'.apply_add_int, hq]

/-- Coordinates round two curves meeting at two crossings of opposite signs, half a period apart
on each. -/
theorem exists_pillowMap_of_germs {c d : SimpleClosedCurve (𝓡 2) F} {g₀ g₁ : ℝ × ℝ → F}
    (hg₀ : IsCrossingGerm c d 0 0 g₀) (hg₁ : IsCrossingGerm c d (1 / 2) (1 / 2) g₁)
    (hp₀ : PreservesOrientationAt planeManifoldOrientation o g₀ 0)
    (hn₁ : PreservesOrientationAt planeManifoldOrientation (-o) g₁ 0)
    (hmeet : ∀ s t, c s = d t → ∃ m n : ℤ,
      (s = m ∧ t = n) ∨ (s = 1 / 2 + m ∧ t = 1 / 2 + n)) :
    ∃ (P : ℝ × ℝ → F) (hP : IsPillowMap o P),
      (∀ t, hP.axisCurve t = c t) ∧ ∀ t, hP.crossCurve t = d t := by
  have hp₁ : PreservesOrientationAt planeManifoldOrientation o
      (g₁ ∘ IsCrossingGerm.reflect) 0 :=
    preservesOrientationAt_comp_linear hg₁.mdifferentiableAt
      (.inr ⟨by rw [IsCrossingGerm.det_reflect]; norm_num, hn₁⟩)
  have hs₁ := hg₁.eventually_smooth_comp IsCrossingGerm.reflect
  obtain ⟨e₁, w₁, he₁, hc₁, hpos₁, h₁₀, h₁₁⟩ := exists_band_two_germs (c := c) hg₀.smooth hp₀
    hg₀.fst_axis hs₁ hp₁
    (hg₁.fst_axis.mono fun u hu => by simpa [IsCrossingGerm.reflect_apply] using hu)
  obtain ⟨e₂, w₂, he₂, hc₂, hpos₂, h₂₀, h₂₁⟩ := exists_band_two_germs (c := d)
    (hg₀.eventually_smooth_comp (turned (-1)))
    (preservesOrientationAt_comp_linear hg₀.mdifferentiableAt
      (.inl ⟨det_turned_pos (by norm_num), hp₀⟩))
    (hg₀.snd_axis.mono fun v hv => by simpa [turned_apply] using hv)
    (g₁ := (g₁ ∘ IsCrossingGerm.reflect) ∘ turned 1)
    (((turned 1).continuous.tendsto' 0 0 (map_zero _)).eventually hs₁ |>.mono fun q hq =>
      hq.comp q (turned 1).contDiff.contMDiff.contMDiffAt)
    (preservesOrientationAt_comp_linear
      (hs₁.self_of_nhds.mdifferentiableAt (by simp)) (.inl ⟨det_turned_pos one_ne_zero, hp₁⟩))
    (hg₁.snd_axis.mono fun v hv => by
      simpa [turned_apply, IsCrossingGerm.reflect_apply] using hv)
  set H : ℝ × ℝ → F := fun v => if 0 < cos (v.2 / 2) then
    e₁ (v.1 / (4 * π), angleRed v.2 / (4 * π)) else
    e₁ ((2 * π - v.1) / (4 * π), -angleRed v.2 / (4 * π))
  set V : ℝ × ℝ → F := fun v => if 0 < cos (v.1 / 2) then
    e₂ (v.2 / (4 * π), -angleRed v.1 / (4 * π)) else
    e₂ ((2 * π - v.2) / (4 * π), angleRed v.1 / (4 * π))
  set Ψ : ℝ × ℝ → F := fun v => if cos v.1 ≤ cos v.2 then H v else V v
  have hπ : 4 * π ≠ 0 := by positivity
  have even_pos : ∀ (k : ℤ) (y : ℝ), y = ((2 * k : ℤ) : ℝ) * (2 * π) →
      ∀ᶠ u in 𝓝 y, 0 < cos (u / 2) := fun k y hy => by
    refine (continuous_cos.comp (continuous_id.div_const 2)).continuousAt.eventually
      (lt_mem_nhds ?_)
    show 0 < cos (y / 2)
    rw [hy, show ((2 * k : ℤ) : ℝ) * (2 * π) / 2 = k * (2 * π) by push_cast; ring,
      cos_int_mul_two_pi]
    exact one_pos
  have odd_neg : ∀ (k : ℤ) (y : ℝ), y = ((2 * k + 1 : ℤ) : ℝ) * (2 * π) →
      ∀ᶠ u in 𝓝 y, ¬0 < cos (u / 2) := fun k y hy => by
    refine ((continuous_cos.comp (continuous_id.div_const 2)).continuousAt.eventually
      (gt_mem_nhds (show cos (y / 2) < 0 from ?_))).mono fun u hu => not_lt.2 (le_of_lt hu)
    rw [hy, show ((2 * k + 1 : ℤ) : ℝ) * (2 * π) / 2 = π + k * (2 * π) by push_cast; ring,
      cos_add_int_mul_two_pi, cos_pi]
    norm_num
  -- the two bands in angle coordinates near the lines
  have hH0 : ∀ (v : ℝ × ℝ) (k : ℤ), v.2 = ((2 * k : ℤ) : ℝ) * (2 * π) → H =ᶠ[𝓝 v]
      fun u => e₁ ((v.1 / (4 * π), 0) + scaled (4 * π)⁻¹ (u - v)) := fun v k hk => by
    filter_upwards [continuous_snd.continuousAt.eventually (hk ▸ eventually_angleRed (2 * k)),
      continuous_snd.continuousAt.eventually (even_pos k v.2 hk)] with u hu hu'
    simp only [H, if_pos hu', hu, scaled_apply, Prod.mk_add_mk, Prod.fst_sub, Prod.snd_sub, hk]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp only <;> ring
  have hH1 : ∀ (v : ℝ × ℝ) (k : ℤ), v.2 = ((2 * k + 1 : ℤ) : ℝ) * (2 * π) → H =ᶠ[𝓝 v]
      fun u => e₁ (((2 * π - v.1) / (4 * π), 0) + scaled (-(4 * π)⁻¹) (u - v)) := fun v k hk => by
    filter_upwards [continuous_snd.continuousAt.eventually (hk ▸ eventually_angleRed (2 * k + 1)),
      continuous_snd.continuousAt.eventually (odd_neg k v.2 hk)] with u hu hu'
    simp only [H, if_neg hu', hu, scaled_apply, Prod.mk_add_mk, Prod.fst_sub, Prod.snd_sub, hk]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp only <;> ring
  have hV0 : ∀ (v : ℝ × ℝ) (k : ℤ), v.1 = ((2 * k : ℤ) : ℝ) * (2 * π) → V =ᶠ[𝓝 v]
      fun u => e₂ ((v.2 / (4 * π), 0) + turned (4 * π)⁻¹ (u - v)) := fun v k hk => by
    filter_upwards [continuous_fst.continuousAt.eventually (hk ▸ eventually_angleRed (2 * k)),
      continuous_fst.continuousAt.eventually (even_pos k v.1 hk)] with u hu hu'
    simp only [V, if_pos hu', hu, turned_apply, Prod.mk_add_mk, Prod.fst_sub, Prod.snd_sub, hk]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp only <;> ring
  have hV1 : ∀ (v : ℝ × ℝ) (k : ℤ), v.1 = ((2 * k + 1 : ℤ) : ℝ) * (2 * π) → V =ᶠ[𝓝 v]
      fun u => e₂ (((2 * π - v.2) / (4 * π), 0) + turned (-(4 * π)⁻¹) (u - v)) := fun v k hk => by
    filter_upwards [continuous_fst.continuousAt.eventually (hk ▸ eventually_angleRed (2 * k + 1)),
      continuous_fst.continuousAt.eventually (odd_neg k v.1 hk)] with u hu hu'
    simp only [V, if_neg hu', hu, turned_apply, Prod.mk_add_mk, Prod.fst_sub, Prod.snd_sub, hk]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp only <;> ring
  have agree : ∀ (v : ℝ × ℝ) (z₁ z₂ : ℝ) (L₁ L₂ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (G₁ G₂ : ℝ × ℝ → F),
      (∀ᶠ q in 𝓝 0, e₁ (z₁ + q.1, q.2) = G₁ q) → (∀ᶠ q in 𝓝 0, e₂ (z₂ + q.1, q.2) = G₂ q) →
      (∀ x, G₂ (L₂ x) = G₁ (L₁ x)) →
      (fun u => e₂ ((z₂, 0) + L₂ (u - v))) =ᶠ[𝓝 v] fun u => e₁ ((z₁, 0) + L₁ (u - v)) := by
    intro v z₁ z₂ L₁ L₂ G₁ G₂ h₁ h₂ h
    have ht : ∀ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, Tendsto (fun u => L (u - v)) (𝓝 v) (𝓝 0) := fun L =>
      (L.continuous.comp (continuous_id.sub continuous_const)).tendsto' _ _ (by simp)
    filter_upwards [(ht L₁).eventually h₁, (ht L₂).eventually h₂] with u hu₁ hu₂
    rw [show ∀ (r : ℝ) (q : ℝ × ℝ), (r, (0 : ℝ)) + q = (r + q.1, q.2) from fun r q => by
        ext <;> simp,
      show ∀ (r : ℝ) (q : ℝ × ℝ), (r, (0 : ℝ)) + q = (r + q.1, q.2) from fun r q => by
        ext <;> simp, hu₁, hu₂, h]
  have hΨH : ∀ v : ℝ × ℝ, cos v.2 = 1 → Ψ =ᶠ[𝓝 v] H := fun v h2 => by
    rcases (cos_le_one v.1).lt_or_eq with h1 | h1
    · filter_upwards [(continuous_cos.comp continuous_fst).continuousAt.eventually_lt
        (continuous_cos.comp continuous_snd).continuousAt
        (show cos v.1 < cos v.2 by rw [h2]; exact h1)] with u hu
      exact if_pos hu.le
    obtain ⟨m, hm⟩ := (cos_eq_one_iff _).1 h1
    obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 h2
    have hHV : V =ᶠ[𝓝 v] H := by
      rcases Int.even_or_odd' m with ⟨a, rfl | rfl⟩ <;>
        rcases Int.even_or_odd' n with ⟨b, rfl | rfl⟩
      · refine (hV0 v a hm.symm).trans (EventuallyEq.trans ?_ (hH0 v b hn.symm).symm)
        rw [← hm, ← hn, show ((2 * a : ℤ) : ℝ) * (2 * π) / (4 * π) = a by
            field_simp; push_cast; ring,
          show ((2 * b : ℤ) : ℝ) * (2 * π) / (4 * π) = b by field_simp; push_cast; ring]
        refine agree v _ _ _ _ _ _ (h₁₀ a) (h₂₀ b) fun x => ?_
        simp [scaled_apply, turned_apply]
      · refine (hV0 v a hm.symm).trans (EventuallyEq.trans ?_ (hH1 v b hn.symm).symm)
        rw [← hm, ← hn, show ((2 * b + 1 : ℤ) : ℝ) * (2 * π) / (4 * π) = 1 / 2 + b by
            field_simp; push_cast; ring,
          show (2 * π - ((2 * a : ℤ) : ℝ) * (2 * π)) / (4 * π) = 1 / 2 + ((-a : ℤ) : ℝ) by
            field_simp; push_cast; ring]
        refine agree v _ _ _ _ _ _ (h₁₁ (-a)) (h₂₁ b) fun x => ?_
        simp [scaled_apply, turned_apply, IsCrossingGerm.reflect_apply]
      · refine (hV1 v a hm.symm).trans (EventuallyEq.trans ?_ (hH0 v b hn.symm).symm)
        rw [← hm, ← hn, show ((2 * a + 1 : ℤ) : ℝ) * (2 * π) / (4 * π) = 1 / 2 + a by
            field_simp; push_cast; ring,
          show (2 * π - ((2 * b : ℤ) : ℝ) * (2 * π)) / (4 * π) = 1 / 2 + ((-b : ℤ) : ℝ) by
            field_simp; push_cast; ring]
        refine agree v _ _ _ _ _ _ (h₁₁ a) (h₂₁ (-b)) fun x => ?_
        simp [scaled_apply, turned_apply, IsCrossingGerm.reflect_apply]
      · refine (hV1 v a hm.symm).trans (EventuallyEq.trans ?_ (hH1 v b hn.symm).symm)
        rw [← hm, ← hn, show (2 * π - ((2 * a + 1 : ℤ) : ℝ) * (2 * π)) / (4 * π) =
            ((-a : ℤ) : ℝ) by field_simp; push_cast; ring,
          show (2 * π - ((2 * b + 1 : ℤ) : ℝ) * (2 * π)) / (4 * π) = ((-b : ℤ) : ℝ) by
            field_simp; push_cast; ring]
        refine agree v _ _ _ _ _ _ (h₁₀ (-a)) (h₂₀ (-b)) fun x => ?_
        simp [scaled_apply, turned_apply]
    filter_upwards [hHV] with u hu
    by_cases h : cos u.1 ≤ cos u.2
    · exact if_pos h
    · exact (if_neg h).trans hu
  have hvert : ∀ v ∈ grid, cos v.2 ≠ 1 → cos v.1 = 1 ∧ Ψ =ᶠ[𝓝 v] V := fun v hv h2 => by
    have h1 := hv.resolve_right h2
    refine ⟨h1, ?_⟩
    filter_upwards [(continuous_cos.comp continuous_snd).continuousAt.eventually_lt
      (continuous_cos.comp continuous_fst).continuousAt
      (show cos v.2 < cos v.1 by rw [h1]; exact (cos_le_one _).lt_of_ne h2)] with u hu
    exact if_neg (not_le.2 hu)
  have hloc : ∀ v ∈ grid, ∀ᶠ u in 𝓝 v, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Ψ u ∧
      PreservesOrientationAt planeManifoldOrientation o Ψ u := fun v hv => by
    have done : ∀ {f : ℝ × ℝ → F}, Ψ =ᶠ[𝓝 v] f → (∀ᶠ u in 𝓝 v,
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f u ∧
          PreservesOrientationAt planeManifoldOrientation o f u) →
        ∀ᶠ u in 𝓝 v, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Ψ u ∧
          PreservesOrientationAt planeManifoldOrientation o Ψ u := fun heq h => by
      filter_upwards [h, eventually_eventually_nhds.2 heq] with u hu hu'
      exact ⟨hu.1.congr_of_eventuallyEq hu', hu.2.congr hu'⟩
    have hk : (4 * π)⁻¹ ≠ 0 := inv_ne_zero hπ
    by_cases h2 : cos v.2 = 1
    · obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 h2
      rcases Int.even_or_odd' n with ⟨b, rfl | rfl⟩
      · exact done ((hΨH v h2).trans (hH0 v b hn.symm))
          (eventually_band_comp he₁ hpos₁ rfl (det_scaled_pos hk))
      · exact done ((hΨH v h2).trans (hH1 v b hn.symm))
          (eventually_band_comp he₁ hpos₁ rfl (det_scaled_pos (neg_ne_zero.2 hk)))
    · obtain ⟨h1, h⟩ := hvert v hv h2
      obtain ⟨m, hm⟩ := (cos_eq_one_iff _).1 h1
      rcases Int.even_or_odd' m with ⟨a, rfl | rfl⟩
      · exact done (h.trans (hV0 v a hm.symm))
          (eventually_band_comp he₂ hpos₂ rfl (det_turned_pos hk))
      · exact done (h.trans (hV1 v a hm.symm))
          (eventually_band_comp he₂ hpos₂ rfl (det_turned_pos (neg_ne_zero.2 hk)))
  -- grid points reduced to the two axes
  have hhor : ∀ v : ℝ × ℝ, cos v.2 = 1 →
      ∃ x, PillowRel v (x, 0) ∧ Ψ v = c (x / (4 * π)) := fun v h2 => by
    obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 h2
    rcases Int.even_or_odd' n with ⟨b, rfl | rfl⟩
    · refine ⟨v.1, ⟨0, b, .inl ⟨by simp, ?_⟩⟩, ?_⟩
      · rw [← hn]; push_cast; ring
      · rw [((hΨH v h2).trans (hH0 v b hn.symm)).self_of_nhds]
        simp [hc₁]
    · refine ⟨2 * π - v.1, ⟨0, b, .inr ⟨by simp, ?_⟩⟩, ?_⟩
      · rw [← hn]; push_cast; ring
      · rw [((hΨH v h2).trans (hH1 v b hn.symm)).self_of_nhds]
        simp [hc₁]
  have hver : ∀ v ∈ grid, cos v.2 ≠ 1 →
      ∃ y, PillowRel v (0, y) ∧ Ψ v = d (y / (4 * π)) ∧ cos y = cos v.2 := fun v hv h2 => by
    obtain ⟨h1, h⟩ := hvert v hv h2
    obtain ⟨m, hm⟩ := (cos_eq_one_iff _).1 h1
    rcases Int.even_or_odd' m with ⟨a, rfl | rfl⟩
    · refine ⟨v.2, ⟨a, 0, .inl ⟨?_, by simp⟩⟩, ?_, rfl⟩
      · rw [← hm]; push_cast; ring
      · rw [(h.trans (hV0 v a hm.symm)).self_of_nhds]
        simp [hc₂]
    · refine ⟨2 * π - v.2, ⟨a, 0, .inr ⟨?_, by simp⟩⟩, ?_, cos_two_pi_sub _⟩
      · rw [← hm]; push_cast; ring
      · rw [(h.trans (hV1 v a hm.symm)).self_of_nhds]
        simp [hc₂]
  have hgrid : ∀ v ∈ grid, ∀ w ∈ grid, Ψ v = Ψ w → PillowRel v w := by
    have mix : ∀ p ∈ grid, ∀ q ∈ grid, cos p.2 = 1 → cos q.2 ≠ 1 → Ψ p ≠ Ψ q := by
      intro p _ q hq hp2 hq2 e
      obtain ⟨x, -, hx⟩ := hhor p hp2
      obtain ⟨y, -, hy, hcy⟩ := hver q hq hq2
      rw [hx, hy] at e
      apply hq2
      obtain ⟨m, n, ⟨-, hn⟩ | ⟨-, hn⟩⟩ := hmeet _ _ e <;> rw [← hcy] <;> field_simp at hn
      · exact (cos_eq_one_iff _).2 ⟨2 * n, by push_cast; linarith⟩
      · exact (cos_eq_one_iff _).2 ⟨2 * n + 1, by push_cast; nlinarith [pi_pos]⟩
    intro v hv w hw h
    by_cases hv2 : cos v.2 = 1 <;> by_cases hw2 : cos w.2 = 1
    · obtain ⟨x, hx, hxv⟩ := hhor v hv2
      obtain ⟨y, hy, hyw⟩ := hhor w hw2
      rw [hxv, hyw] at h
      obtain ⟨k, hk⟩ := c.injective_mod _ _ h
      refine equivalence_pillowRel.trans hx (equivalence_pillowRel.trans
        ⟨-k, 0, .inl ⟨?_, by simp⟩⟩ (equivalence_pillowRel.symm hy))
      field_simp at hk
      push_cast
      linarith
    · exact absurd h (mix v hv w hw hv2 hw2)
    · exact absurd h.symm (mix w hw v hv hw2 hv2)
    · obtain ⟨x, hx, hxv, -⟩ := hver v hv hv2
      obtain ⟨y, hy, hyw, -⟩ := hver w hw hw2
      rw [hxv, hyw] at h
      obtain ⟨k, hk⟩ := d.injective_mod _ _ h
      refine equivalence_pillowRel.trans hx (equivalence_pillowRel.trans
        ⟨0, -k, .inl ⟨by simp, ?_⟩⟩ (equivalence_pillowRel.symm hy))
      field_simp at hk
      push_cast
      linarith
  have hinv : ∀ v ∈ pillowDomain, ∀ w ∈ pillowDomain, PillowRel v w → Ψ v = Ψ w := by
    intro v hv w hw hvw
    obtain ⟨σ, i, j, hσ, hvs, -⟩ := hvw.exists_gridSymm
    have c₁ : cos v.1 = cos w.1 := by rw [hvs]; exact (cos_gridSymm hσ i j w).1
    have c₂ : cos v.2 = cos w.2 := by rw [hvs]; exact (cos_gridSymm hσ i j w).2
    have hne : ¬(cos w.1 = -1 ∧ cos w.2 = -1) := by
      rintro ⟨h₁, h₂⟩
      obtain ⟨a, ha⟩ := (cos_eq_neg_one_iff).1 h₁
      obtain ⟨b, hb⟩ := (cos_eq_neg_one_iff).1 h₂
      exact (mem_pillowDomain_iff.1 hw) a b ⟨by linarith, by linarith⟩
    have half : ∀ {y y' : ℝ} {k : ℤ}, cos y ≠ -1 → y' = 2 * π - y + k * (4 * π) →
        ((0 < cos (y' / 2)) ↔ ¬0 < cos (y / 2)) ∧ angleRed y' = -angleRed y := by
      intro y y' k hy hy'
      have e : cos (y' / 2) = -cos (y / 2) := by
        rw [hy', show (2 * π - y + k * (4 * π)) / 2 = π - y / 2 + k * (2 * π) by ring,
          cos_add_int_mul_two_pi, cos_pi_sub]
      have h0 : cos (y / 2) ≠ 0 := fun h0 => hy <| by
        rw [show y = 2 * (y / 2) by ring, cos_two_mul, h0]; norm_num
      refine ⟨?_, ?_⟩
      · rw [e, neg_pos, not_lt]
        exact ⟨le_of_lt, fun h => h.lt_of_ne h0⟩
      · rw [angleRed_congr (y' := -y) (k := 2 * k + 1) (by rw [hy']; push_cast; ring),
          angleRed_neg hy]
    obtain ⟨m, n, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := hvw
    · have eH : H v = H w := by
        simp only [H]
        rw [show v.2 / 2 = w.2 / 2 + n * (2 * π) by linarith, cos_add_int_mul_two_pi,
          angleRed_congr (y' := w.2) (k := 2 * n) (by rw [h₂]; push_cast; ring),
          show v.1 / (4 * π) = w.1 / (4 * π) + m by rw [h₁]; field_simp,
          show (2 * π - v.1) / (4 * π) = (2 * π - w.1) / (4 * π) + ((-m : ℤ) : ℝ) by
            rw [h₁]; field_simp; push_cast; ring,
          he₁.apply_add_int, he₁.apply_add_int]
      have eV : V v = V w := by
        simp only [V]
        rw [show v.1 / 2 = w.1 / 2 + m * (2 * π) by linarith, cos_add_int_mul_two_pi,
          angleRed_congr (y' := w.1) (k := 2 * m) (by rw [h₁]; push_cast; ring),
          show v.2 / (4 * π) = w.2 / (4 * π) + n by rw [h₂]; field_simp,
          show (2 * π - v.2) / (4 * π) = (2 * π - w.2) / (4 * π) + ((-n : ℤ) : ℝ) by
            rw [h₂]; field_simp; push_cast; ring,
          he₂.apply_add_int, he₂.apply_add_int]
      simp only [Ψ, c₁, c₂, eH, eV]
    · simp only [Ψ, c₁, c₂]
      by_cases hle : cos w.1 ≤ cos w.2
      · rw [if_pos hle, if_pos hle]
        have hy : cos w.2 ≠ -1 := fun e =>
          hne ⟨le_antisymm (e ▸ hle) (neg_one_le_cos _), e⟩
        obtain ⟨hiff, hred⟩ := half hy h₂
        simp only [H]
        by_cases hw' : 0 < cos (w.2 / 2)
        · rw [if_pos hw', if_neg (fun h => hiff.1 h hw'), hred, neg_neg,
            show (2 * π - v.1) / (4 * π) = w.1 / (4 * π) + ((-m : ℤ) : ℝ) by
              rw [h₁]; field_simp; push_cast; ring,
            he₁.apply_add_int]
        · rw [if_neg hw', if_pos (hiff.2 hw'), hred,
            show v.1 / (4 * π) = (2 * π - w.1) / (4 * π) + m by rw [h₁]; field_simp,
            he₁.apply_add_int]
      · rw [if_neg hle, if_neg hle]
        have hx : cos w.1 ≠ -1 := fun e => hle (e ▸ neg_one_le_cos _)
        obtain ⟨hiff, hred⟩ := half hx h₁
        simp only [V]
        by_cases hw' : 0 < cos (w.1 / 2)
        · rw [if_pos hw', if_neg (fun h => hiff.1 h hw'), hred,
            show (2 * π - v.2) / (4 * π) = w.2 / (4 * π) + ((-n : ℤ) : ℝ) by
              rw [h₂]; field_simp; push_cast; ring,
            he₂.apply_add_int]
        · rw [if_neg hw', if_pos (hiff.2 hw'), hred, neg_neg,
            show v.2 / (4 * π) = (2 * π - w.2) / (4 * π) + n by rw [h₂]; field_simp,
            he₂.apply_add_int]
  have hsquare : ∀ v : ℝ × ℝ,
      ∃ w ∈ Icc (0 : ℝ) (4 * π) ×ˢ Icc (0 : ℝ) (4 * π), PillowRel w v := by
    intro v
    refine ⟨(4 * π * Int.fract (v.1 / (4 * π)), 4 * π * Int.fract (v.2 / (4 * π))),
      ⟨⟨by positivity, ?_⟩, by positivity, ?_⟩, ⟨-⌊v.1 / (4 * π)⌋, -⌊v.2 / (4 * π)⌋,
        .inl ⟨?_, ?_⟩⟩⟩
    · nlinarith [pi_pos, Int.fract_lt_one (v.1 / (4 * π))]
    · nlinarith [pi_pos, Int.fract_lt_one (v.2 / (4 * π))]
    · simp only [← Int.self_sub_floor]; push_cast; field_simp; ring
    · simp only [← Int.self_sub_floor]; push_cast; field_simp; ring
  obtain ⟨P, hPs, hPp, hPeq, hPΨ⟩ := exists_planeMap (o := o) (Ψ := Ψ) equivalence_pillowRel
    (fun v w h => h.exists_gridSymm) hsquare hinv hloc hgrid
  have hP : IsPillowMap o P := ⟨hPs, hPp, hPeq⟩
  have hval₁ : ∀ x : ℝ, P (x, 0) = c (x / (4 * π)) := fun x => by
    have h2 : cos ((x, (0 : ℝ)) : ℝ × ℝ).2 = 1 := cos_zero
    rw [hPΨ (x := (x, 0)) (.inr cos_zero),
      ((hΨH (x, 0) h2).trans (hH0 (x, 0) 0 (by simp))).self_of_nhds]
    simp [hc₁]
  have hab : c 0 = d 0 := by
    have h := hg₀.snd_axis.self_of_nhds
    rw [add_zero] at h
    exact hg₀.apply_zero.symm.trans h
  have hab' : c (1 / 2) = d (1 / 2) := by
    have h := hg₁.snd_axis.self_of_nhds
    rw [add_zero] at h
    exact hg₁.apply_zero.symm.trans h
  have hval₂ : ∀ y : ℝ, P (0, y) = d (y / (4 * π)) := fun y => by
    rw [hPΨ (x := (0, y)) (.inl cos_zero)]
    by_cases h2 : cos y = 1
    · obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 h2
      rcases Int.even_or_odd' n with ⟨b, rfl | rfl⟩
      · rw [((hΨH (0, y) h2).trans (hH0 (0, y) b hn.symm)).self_of_nhds, ← hn,
          show ((2 * b : ℤ) : ℝ) * (2 * π) / (4 * π) = 0 + b * 1 by field_simp; push_cast; ring,
          show d (0 + b * 1) = d 0 from (d.periodic.int_mul b) 0]
        simp [hc₁, hab]
      · rw [((hΨH (0, y) h2).trans (hH1 (0, y) b hn.symm)).self_of_nhds, ← hn,
          show ((2 * b + 1 : ℤ) : ℝ) * (2 * π) / (4 * π) = 1 / 2 + b * 1 by
            field_simp; push_cast; ring,
          show d (1 / 2 + b * 1) = d (1 / 2) from (d.periodic.int_mul b) _, ← hab']
        simp [hc₁, show (2 * π) / (4 * π) = (1 / 2 : ℝ) by field_simp; ring]
    · obtain ⟨-, h⟩ := hvert (0, y) (.inl cos_zero) h2
      rw [(h.trans (hV0 (0, y) 0 (by simp))).self_of_nhds]
      simp [hc₂]
  refine ⟨P, hP, ?_, ?_⟩
  · intro t
    rw [IsPillowMap.axisCurve_apply, hval₁]
    field_simp
  · intro t
    rw [IsPillowMap.crossCurve_apply, hval₂]
    field_simp

omit [T2Space F] in
/-- Curves with parallel velocities at a common point have the same positive sides. -/
theorem isPositiveSide_congr {c c' : SimpleClosedCurve (𝓡 2) F} {s s' : ℝ}
    {v v' : EuclideanSpace ℝ (Fin 2)} (hc : c' s' = c s) {k l : ℝ} (hk : 0 < k) (hl : 0 < l)
    (hcv : c'.velocity s' = k • c.velocity s) (hv : v' = l • v) :
    c'.IsPositiveSide o planeOrientation s' v' ↔ c.IsPositiveSide o planeOrientation s v := by
  set D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    (k • LinearMap.fst ℝ ℝ ℝ).prod (l • LinearMap.snd ℝ ℝ ℝ)
  have hdet : LinearMap.det D = k * l := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, D]
  have hD : PreservesOrientation D planeOrientation planeOrientation :=
    (preservesOrientation_self_iff_det_pos D planeOrientation).2 (hdet ▸ mul_pos hk hl)
  have hfl : (c'.frameLinear s' v').toLinearMap = (c.frameLinear s v).toLinearMap ∘ₗ D :=
    LinearMap.ext fun z => by
      show c'.frameLinear s' v' z = c.frameLinear s v (D z)
      simp [SimpleClosedCurve.frameLinear_apply, hcv, hv, D, smul_smul, mul_comm]
  unfold SimpleClosedCurve.IsPositiveSide
  rw [hfl, hc]
  exact ⟨fun h => PreservesOrientation.of_comp_right hD h, fun h => hD.comp h⟩

/-- Transverse curves meeting in two points with opposite signs are the axes of a pillow map, with
the crossings at the parameters `0` and `1/2`; the second curve may be run backwards. -/
theorem exists_pillowMap_parameters (o : ManifoldOrientation (𝓡 2) F)
    {c d : SimpleClosedCurve (𝓡 2) F}
    (ht : c.IsTransverse d) {s₀ s₁ t₀ t₁ : ℝ} (h₀ : c s₀ = d t₀) (h₁ : c s₁ = d t₁)
    (hne : c s₀ ≠ c s₁) (h : c.range ∩ d.range = {c s₀, c s₁})
    (hsign : c.IsPositiveSide o planeOrientation s₀ (d.velocity t₀) ↔
      ¬c.IsPositiveSide o planeOrientation s₁ (d.velocity t₁)) :
    ∃ (P : ℝ × ℝ → F) (hP : IsPillowMap o P) (u w : ℝ → ℝ) (τ : ℤ),
      SimpleClosedCurve.IsParameterChange u ∧ SimpleClosedCurve.IsParameterChange w ∧
      (τ = 1 ∨ τ = -1) ∧ (∀ t, u (t + 1) = u t + 1) ∧ (∀ t, w (t + 1) = w t + 1) ∧
      u 0 = s₀ ∧ u (1 / 2) = s₀ + Int.fract (s₁ - s₀) ∧
      w 0 = t₀ ∧ w (1 / 2) = t₀ + Int.fract (t₁ - t₀) ∧
      (∀ t, hP.axisCurve t = c (u t)) ∧ ∀ t, hP.crossCurve t = d (w (τ * t)) := by
  have norm : ∀ (γ : SimpleClosedCurve (𝓡 2) F) (a b : ℝ), γ a ≠ γ b →
      ∃ (u : ℝ → ℝ) (_ : SimpleClosedCurve.IsParameterChange u), (∀ t, u (t + 1) = u t + 1) ∧
        u 0 = a ∧ u (1 / 2) = a + Int.fract (b - a) ∧
        ∃ γ' : SimpleClosedCurve (𝓡 2) F, γ'.range = γ.range ∧ (∀ t, γ' t = γ (u t)) ∧
          γ' 0 = γ a ∧ γ' (1 / 2) = γ b ∧
        (∃ k : ℝ, 0 < k ∧ γ'.velocity 0 = k • γ.velocity a) ∧
          ∃ k : ℝ, 0 < k ∧ γ'.velocity (1 / 2) = k • γ.velocity b := by
    intro γ a b hab
    have hδ : Int.fract (b - a) ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨(Int.fract_nonneg _).lt_of_ne fun e => hab ?_, Int.fract_lt_one _⟩
      rw [← Int.self_sub_floor] at e
      rw [show b = a + ⌊b - a⌋ * 1 by linarith]
      exact ((γ.periodic.int_mul ⌊b - a⌋) a).symm
    obtain ⟨u, hu, hup, hu', hu0, hu1⟩ := exists_halfway_parameter (x := a) hδ
    have hvel : ∀ t, (γ.reparam u hu).velocity t = deriv u t • γ.velocity (u t) := fun t =>
      curveVelocity_comp (I := 𝓡 2) (γ := γ.toFun) (h := u) (t := t)
        (γ.contMDiff_toFun.mdifferentiableAt (by simp)) (hu.contDiff.differentiable (by simp) t)
    have hb : u (1 / 2) = b + ((-⌊b - a⌋ : ℤ) : ℝ) := by
      rw [hu1, ← Int.self_sub_floor]; push_cast; ring
    refine ⟨u, hu, hup, hu0, hu1, γ.reparam u hu, γ.range_reparam hu, fun t => rfl,
      congrArg γ.toFun hu0, ?_,
      ⟨_, hu' 0, by rw [hvel, hu0]⟩, _, hu' (1 / 2), by rw [hvel, hb, γ.velocity_add_int]⟩
    show γ (u (1 / 2)) = γ b
    rw [hb]
    simpa using (γ.periodic.int_mul (-⌊b - a⌋)) b
  obtain ⟨u, hu, hup, hu0, hu1, c', hcr, hcu, hc0, hc1, ⟨k, hk, hck⟩, k', hk', hck'⟩ :=
    norm c s₀ s₁ hne
  obtain ⟨w, hw, hwp, hw0, hw1, d', hdr, hdw, hd0, hd1, ⟨l, hl, hdl⟩, l', hl', hdl'⟩ :=
    norm d t₀ t₁ (by rwa [← h₀, ← h₁])
  have hz : c' 0 = d' 0 := by rw [hc0, hd0, h₀]
  have hhalf : c' (1 / 2) = d' (1 / 2) := by rw [hc1, hd1, h₁]
  have ht' : c'.IsTransverse d' := by
    intro s t e
    have hmem : c' s ∈ ({c s₀, c s₁} : Set F) := by
      rw [← h, ← hcr, ← hdr]
      exact ⟨⟨s, rfl⟩, t, e.symm⟩
    have hcase : ∀ (a b : ℝ) (x y : ℝ) (p q : ℝ), c' a = c x → d' b = d y → c x = d y →
        c'.velocity a = p • c.velocity x → d'.velocity b = q • d.velocity y → p ≠ 0 → q ≠ 0 →
        c' s = c x → Submodule.span ℝ {c'.velocity s, d'.velocity t} = ⊤ := by
      intro a b x y p q hax hby hxy hp hq hp0 hq0 hs
      obtain ⟨m, rfl⟩ := c'.injective_mod a s (hax.trans hs.symm)
      obtain ⟨n, rfl⟩ := d'.injective_mod b t (hby.trans (hxy.symm.trans (hs.symm.trans e)))
      rw [c'.velocity_add_int, d'.velocity_add_int, hp, hq, Submodule.span_insert,
        Submodule.span_singleton_smul_eq hp0.isUnit, Submodule.span_singleton_smul_eq hq0.isUnit,
        ← Submodule.span_insert]
      exact ht x y hxy
    rcases hmem with hm | hm
    · exact hcase 0 0 s₀ t₀ k l hc0 hd0 h₀ hck hdl hk.ne' hl.ne' hm
    · exact hcase (1 / 2) (1 / 2) s₁ t₁ k' l' hc1 hd1 h₁ hck' hdl' hk'.ne' hl'.ne' hm
  have hmeet : ∀ s t, c' s = d' t → ∃ m n : ℤ,
      (s = m ∧ t = n) ∨ (s = 1 / 2 + m ∧ t = 1 / 2 + n) := by
    intro s t e
    have hmem : c' s ∈ ({c s₀, c s₁} : Set F) := by
      rw [← h, ← hcr, ← hdr]
      exact ⟨⟨s, rfl⟩, t, e.symm⟩
    rcases hmem with hm | hm
    · obtain ⟨m, hm'⟩ := c'.injective_mod 0 s (hc0.trans hm.symm)
      obtain ⟨n, hn⟩ := d'.injective_mod 0 t (hd0.trans (h₀.symm.trans (hm.symm.trans e)))
      exact ⟨m, n, .inl ⟨by simpa using hm', by simpa using hn⟩⟩
    · obtain ⟨m, hm'⟩ := c'.injective_mod (1 / 2) s (hc1.trans hm.symm)
      obtain ⟨n, hn⟩ := d'.injective_mod (1 / 2) t (hd1.trans (h₁.symm.trans (hm.symm.trans e)))
      exact ⟨m, n, .inr ⟨hm', hn⟩⟩
  obtain ⟨g₀, hg₀⟩ := exists_isCrossingGerm o ht' hz
  obtain ⟨g₁, hg₁⟩ := exists_isCrossingGerm o ht' hhalf
  have hopp : PreservesOrientationAt planeManifoldOrientation o g₀ 0 ↔
      ¬PreservesOrientationAt planeManifoldOrientation o g₁ 0 := by
    rw [hg₀.positive_iff, hg₁.positive_iff,
      isPositiveSide_congr hc0 hk hl hck hdl, isPositiveSide_congr hc1 hk' hl' hck' hdl']
    exact hsign
  rcases hg₀.positive_or_negative (o := o) with hpos | hneg
  · obtain ⟨P, hP, hPc, hPd⟩ := exists_pillowMap_of_germs hg₀ hg₁ hpos
      ((hg₁.positive_or_negative).resolve_left (hopp.1 hpos)) hmeet
    exact ⟨P, hP, u, w, 1, hu, hw, .inl rfl, hup, hwp, hu0, hu1, hw0, hw1,
      fun t => (hPc t).trans (hcu t), fun t => by rw [hPd, hdw]; simp⟩
  -- otherwise the second curve is run backwards
  have hneg' := isParameterChange_affine (τ := -1) (.inr rfl) 0
  have hpos₁ : PreservesOrientationAt planeManifoldOrientation o g₁ 0 :=
    not_not.1 fun hn => (hopp.2 hn).not_neg hneg
  have hneg₁ : PreservesOrientationAt planeManifoldOrientation (-o)
      (g₁ ∘ IsCrossingGerm.reflect) 0 :=
    preservesOrientationAt_comp_linear hg₁.mdifferentiableAt
      (.inr ⟨by rw [IsCrossingGerm.det_reflect]; norm_num, by rwa [neg_neg]⟩)
  have hshift : ∀ v, (d'.reparam _ hneg') (1 / 2 + v) = d' (1 / 2 - v) := fun v => by
    show d' (0 + ((-1 : ℤ) : ℝ) * (1 / 2 + v)) = d' (1 / 2 - v)
    rw [show (1 : ℝ) / 2 - v = 0 + ((-1 : ℤ) : ℝ) * (1 / 2 + v) + 1 by push_cast; ring, d'.periodic]
  obtain ⟨P, hP, hPc, hPd⟩ := exists_pillowMap_of_germs
    (hg₀.comp_reflect (d' := d'.reparam _ hneg') (b' := 0) fun v => by
      show d' (0 + ((-1 : ℤ) : ℝ) * (0 + v)) = d' (0 - v)
      push_cast; ring_nf)
    (hg₁.comp_reflect hshift)
    (preservesOrientationAt_comp_linear hg₀.mdifferentiableAt
      (.inr ⟨by rw [IsCrossingGerm.det_reflect]; norm_num, hneg⟩))
    hneg₁ fun s t e => by
      obtain ⟨m, n, ⟨hs, hn⟩ | ⟨hs, hn⟩⟩ :=
        hmeet s _ (e : c' s = d' (0 + ((-1 : ℤ) : ℝ) * t))
      · exact ⟨m, -n, .inl ⟨hs, by push_cast at hn ⊢; linarith⟩⟩
      · exact ⟨m, -n - 1, .inr ⟨hs, by push_cast at hn ⊢; linarith⟩⟩
  refine ⟨P, hP, u, w, -1, hu, hw, .inr rfl, hup, hwp, hu0, hu1, hw0, hw1,
    fun t => (hPc t).trans (hcu t), fun t => ?_⟩
  rw [hPd]
  show d' (0 + ((-1 : ℤ) : ℝ) * t) = _
  rw [hdw, zero_add]

/-- Transverse curves meeting in two points with opposite signs are the axes of a pillow map. -/
theorem exists_pillowMap (o : ManifoldOrientation (𝓡 2) F) {c d : SimpleClosedCurve (𝓡 2) F}
    (ht : c.IsTransverse d) {s₀ s₁ t₀ t₁ : ℝ} (h₀ : c s₀ = d t₀) (h₁ : c s₁ = d t₁)
    (hne : c s₀ ≠ c s₁) (h : c.range ∩ d.range = {c s₀, c s₁})
    (hsign : c.IsPositiveSide o planeOrientation s₀ (d.velocity t₀) ↔
      ¬c.IsPositiveSide o planeOrientation s₁ (d.velocity t₁)) :
    ∃ (P : ℝ × ℝ → F) (hP : IsPillowMap o P),
      hP.axisCurve.range = c.range ∧ hP.crossCurve.range = d.range := by
  obtain ⟨P, hP, u, w, τ, hu, hw, hτ, -, -, -, -, -, -, hc, hd⟩ :=
    exists_pillowMap_parameters o ht h₀ h₁ hne h hsign
  have hτ' := isParameterChange_affine hτ 0
  refine ⟨P, hP, (congrArg Set.range (funext hc)).trans (c.range_reparam hu), ?_⟩
  refine (congrArg Set.range (funext fun t => ?_)).trans
    ((SimpleClosedCurve.range_reparam (d.reparam w hw) hτ').trans (d.range_reparam hw))
  rw [hd]
  show d (w (τ * t)) = d (w (0 + τ * t))
  rw [zero_add]

end Canon.QuantumCommutation

end
