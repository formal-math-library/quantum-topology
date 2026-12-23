import Canon.Other.Proofs.Lemmas.Skein.MarkedDiagram
import Canon.Other.Proofs.Lemmas.Skein.MarkedIsotopy

/-!
# Families of links of one shape

A step of homotopy is a smooth family of links whose curves keep their numbers. In such a family
curves through one time are injective near each of their parameters, uniformly in the time.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- A family of links with fixed numbering of the curves, smooth in the curves and continuous in
the heights, which keeps the comparisons of the ends at each marked point. -/
structure LinkFamily (S : MarkedSurface) where
  /-- The number of curves. -/
  numCurves : ℕ
  /-- Whether a curve is an arc. -/
  isArc : Fin numCurves → Bool
  /-- The curves at each time. -/
  curve : Fin numCurves → ℝ → ℝ → S.carrier
  /-- The heights at each time. -/
  height : Fin numCurves → ℝ → ℝ → ℝ
  isTransverse : ∀ s, IsTransverseMulticurve S isArc fun i => curve i s
  continuous_height : ∀ i s, Continuous (height i s)
  periodic_height : ∀ i s, isArc i = false → Function.Periodic (height i s) 1
  height_ne : ∀ s i j, ∀ t ∈ innerDomain (isArc i), ∀ u ∈ innerDomain (isArc j),
    curve i s t = curve j s u → ¬(i = j ∧ ∃ k : ℤ, u = t + k) → height i s t ≠ height j s u
  contMDiffOn : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q : ℝ × ℝ => curve i q.1 q.2)
    (univ ×ˢ paramDomain (isArc i))
  continuousOn_height : ∀ i, ContinuousOn (fun q : ℝ × ℝ => height i q.1 q.2)
    (univ ×ˢ paramDomain (isArc i))
  height_end_lt_iff : ∀ s s' i j a b, isArc i = true → isArc j = true →
    curve i s (endParam a) = curve j s (endParam b) →
    (height i s (endParam a) < height j s (endParam b) ↔
      height i s' (endParam a) < height j s' (endParam b))

namespace LinkFamily

variable (F : LinkFamily S)

/-- The link at one time. -/
def link (s : ℝ) : Link S where
  numCurves := F.numCurves
  isArc := F.isArc
  curve i := F.curve i s
  isTransverse := F.isTransverse s
  height i := F.height i s
  continuous_height i := F.continuous_height i s
  periodic_height i := F.periodic_height i s
  height_ne := F.height_ne s

lemma contMDiffOn_prod (i : Fin F.numCurves) : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
    (fun q : ℝ × ℝ => F.curve i q.1 q.2) (univ ×ˢ paramDomain (F.isArc i)) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact F.contMDiffOn i

/-- The ends stand still. -/
lemma curve_endParam {i : Fin F.numCurves} (hi : F.isArc i = true) (b : Bool) (s s' : ℝ) :
    F.curve i s (endParam b) = F.curve i s' (endParam b) :=
  family_end_eq F.contMDiffOn_prod F.isTransverse hi b s s'

/-- Near a parameter of a time the curve is injective at every time. -/
lemma exists_injective_nhds (i : Fin F.numCurves) (s₀ : ℝ) {a : ℝ}
    (ha : a ∈ paramDomain (F.isArc i)) :
    ∃ U ∈ 𝓝[univ ×ˢ paramDomain (F.isArc i)] (s₀, a), ∀ p ∈ U, ∀ q ∈ U,
      p.1 = q.1 → F.curve i p.1 p.2 = F.curve i q.1 q.2 → p.2 = q.2 := by
  obtain ⟨L, hcd, hd, hv⟩ := exists_chart_family F.contMDiffOn_prod (s₀ := s₀) ha
  have hne : L (0, 1) ≠ 0 := hv ▸ (F.isTransverse s₀).2.2.1 i a ha
  set D := (univ : Set ℝ) ×ˢ paramDomain (F.isArc i)
  set G := fun p : ℝ × ℝ => extChartAt (𝓡∂ 2) (F.curve i s₀ a) (F.curve i p.1 p.2)
  have hDu : UniqueDiffOn ℝ D := uniqueDiffOn_univ.prod (uniqueDiffOn_paramDomain _)
  obtain ⟨V, hV, hxV, hcV⟩ := hcd.contDiffOn' (m := 1) (by simp) (by simp)
  rw [insert_eq_of_mem (show (s₀, a) ∈ D from ⟨trivial, ha⟩)] at hcV
  have hL : fderivWithin ℝ G (D ∩ V) (s₀, a) = L := by
    rw [fderivWithin_inter (hV.mem_nhds hxV)]
    exact hd.fderivWithin (hDu _ ⟨trivial, ha⟩)
  have hc := (hcV.continuousOn_fderivWithin (hDu.inter hV) le_rfl _ ⟨⟨trivial, ha⟩, hxV⟩)
  have hε : 0 < ‖L (0, 1)‖ / 2 := half_pos (norm_pos_iff.2 hne)
  have hnear : ∀ᶠ p in 𝓝[D ∩ V] (s₀, a), ‖fderivWithin ℝ G (D ∩ V) p - L‖ ≤ ‖L (0, 1)‖ / 2 := by
    filter_upwards [hc.preimage_mem_nhdsWithin (Metric.closedBall_mem_nhds _ hε)] with p hp
    simpa [hL, dist_eq_norm] using hp
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  obtain ⟨δ', hδ', hballV⟩ := Metric.mem_nhds_iff.1 (hV.mem_nhds hxV)
  set U := Metric.ball (s₀, a) (min δ δ') ∩ D
  have hUV : U ⊆ D ∩ V := fun p hp =>
    ⟨hp.2, hballV (Metric.ball_subset_ball (min_le_right _ _) hp.1)⟩
  have hUc : Convex ℝ U := (convex_ball _ _).inter (convex_univ.prod (convex_paramDomain _))
  refine ⟨U, inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (lt_min hδ hδ')))
    self_mem_nhdsWithin, fun p hp q hq h1 he => ?_⟩
  have key := hUc.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := G)
    (f' := fderivWithin ℝ G (D ∩ V)) (φ := L) (C := ‖L (0, 1)‖ / 2)
    (fun r hr => (((hcV.differentiableOn (by simp)) r (hUV hr)).hasFDerivWithinAt).mono hUV)
    (fun r hr => hball ⟨Metric.ball_subset_ball (min_le_left _ _) hr.1, hUV hr⟩) hp hq
  have hG : G q = G p := congrArg (extChartAt (𝓡∂ 2) (F.curve i s₀ a)) he.symm
  have hqp : q - p = (q.2 - p.2) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp [h1]
  rw [hG, sub_self, zero_sub, norm_neg, hqp, map_smul, norm_smul, norm_smul,
    Prod.norm_def] at key
  simp only [norm_zero, norm_one, max_eq_right zero_le_one, mul_one, Real.norm_eq_abs] at key
  by_contra hne'
  nlinarith [abs_pos.2 (sub_ne_zero.2 (Ne.symm hne')), norm_pos_iff.2 hne]

end LinkFamily

/-- A step of homotopy is given by a family of links of one shape. -/
theorem Link.HomotopyStep.exists_linkFamily {L L' : Link S} (h : L.HomotopyStep L') :
    ∃ F : LinkFamily S, ((F.link 0).image = L.image ∧ (F.link 0).IsOver = L.IsOver) ∧
      ((F.link 1).image = L'.image ∧ (F.link 1).IsOver = L'.IsOver) := by
  obtain ⟨Φ, e, hA, hc, hk, hends, h0, h0h, h1, h1'⟩ := h
  let F : LinkFamily S :=
    { numCurves := L.numCurves
      isArc := L.isArc
      curve := fun i s => (Φ s).curve (e s i)
      height := fun i s => (Φ s).height (e s i)
      isTransverse := fun s => (Φ s).isTransverse.comp_equiv (e s) (hA s)
      continuous_height := fun i s => (Φ s).continuous_height _
      periodic_height := fun i s hi => (Φ s).periodic_height _ ((hA s i).trans hi)
      height_ne := fun s i j t ht u hu he hne => (Φ s).height_ne _ _ t (by rwa [hA]) u
        (by rwa [hA]) he fun h => hne ⟨(e s).injective h.1, h.2⟩
      contMDiffOn := fun i => by
        have h := hc i
        rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
      continuousOn_height := hk
      height_end_lt_iff := fun s s' i j a b hi hj he => by
        have he' : L.curve i (endParam a) = L.curve j (endParam b) := by
          rwa [← Link.family_apply_endParam hA hc h0 hi a s,
            ← Link.family_apply_endParam hA hc h0 hj b s]
        have hm : ∀ (k : Fin L.numCurves) (c : Bool), L.isArc k = true → (k, c) ∈ L.ends :=
          fun k c hk => Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩
        rw [hends s (i, a) (hm i a hi) (j, b) (hm j b hj) he',
          hends s' (i, a) (hm i a hi) (j, b) (hm j b hj) he'] }
  have himg : ∀ s, (F.link s).image = (Φ s).image := fun s => by
    show (⋃ i, (Φ s).curve (e s i) '' paramDomain (L.isArc i)) = ⋃ i, (Φ s).component i
    rw [← (e s).surjective.iUnion_comp]
    exact iUnion_congr fun i => by rw [CurveDiagram.component, hA]
  have hover : ∀ s, (F.link s).IsOver = (Φ s).IsOver := fun s => by
    have hd : ∀ (i : Fin L.numCurves) t u, (F.link s).IsStrandDirection i t u ↔
        (Φ s).IsStrandDirection (e s i) t u := fun i t u => by
      simp only [CurveDiagram.IsStrandDirection, LinkFamily.link, F, hA]
    funext x u w
    refine propext ⟨?_, ?_⟩
    · rintro ⟨i, t, ht, j, r, hr, hi, hj, hlt, hu, hw⟩
      exact ⟨e s i, t, (congrArg paramDomain (hA s i)).ge ht, e s j, r,
        (congrArg paramDomain (hA s j)).ge hr, hi, hj, hlt, (hd i t u).1 hu, (hd j r w).1 hw⟩
    · rintro ⟨i', t, ht, j', r, hr, hi, hj, hlt, hu, hw⟩
      obtain ⟨i, rfl⟩ := (e s).surjective i'
      obtain ⟨j, rfl⟩ := (e s).surjective j'
      rw [hA] at ht hr
      exact ⟨i, t, ht, j, r, hr, hi, hj, hlt, (hd i t u).2 hu, (hd j r w).2 hw⟩
  refine ⟨F, ⟨?_, ?_⟩, (himg 1).trans h1, (hover 1).trans h1'⟩
  · show (⋃ i, (Φ 0).curve (e 0 i) '' paramDomain (L.isArc i)) = ⋃ i, L.component i
    exact iUnion_congr fun i => image_congr (h0 i)
  · have hd : ∀ (i : Fin L.numCurves), ∀ t ∈ paramDomain (L.isArc i), ∀ u,
        (F.link 0).IsStrandDirection i t u ↔ L.IsStrandDirection i t u := fun i t ht u => by
      have hv : curveVelocityWithin S (L.isArc i) ((Φ 0).curve (e 0 i)) t =
          curveVelocityWithin S (L.isArc i) (L.curve i) t :=
        DFunLike.congr_fun (mfderivWithin_congr_of_mem (f := L.curve i)
          (f₁ := (Φ 0).curve (e 0 i)) (fun x hx => h0 i hx) ht) (1 : ℝ)
      simp only [CurveDiagram.IsStrandDirection, LinkFamily.link, F, hv]
    funext x u w
    refine propext ⟨?_, ?_⟩
    · rintro ⟨i, t, ht, j, r, hr, hi, hj, hlt, hu, hw⟩
      exact ⟨i, t, ht, j, r, hr, (h0 i ht).symm.trans hi, (h0 j hr).symm.trans hj,
        by rw [← h0h i ht, ← h0h j hr]; exact hlt, (hd i t ht u).1 hu, (hd j r hr w).1 hw⟩
    · rintro ⟨i, t, ht, j, r, hr, hi, hj, hlt, hu, hw⟩
      exact ⟨i, t, ht, j, r, hr, (h0 i ht).trans hi, (h0 j hr).trans hj,
        (h0h j hr).symm ▸ (h0h i ht).symm ▸ hlt, (hd i t ht u).2 hu, (hd j r hr w).2 hw⟩

end Canon.MarkedSurface
