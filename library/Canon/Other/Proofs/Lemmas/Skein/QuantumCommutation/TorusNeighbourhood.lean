import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.CrossingGerm
import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.Grid

/-!
# The neighbourhood of two curves meeting once

Two transverse curves of an oriented surface that meet in one point are the axes of an orientation
preserving embedding of the punctured torus.
-/

noncomputable section

open Real Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.QuantumCommutation

open Skein Skein.Torus Skein.Plumbing

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {o : ManifoldOrientation (𝓡 2) F}

/-- Coordinates of the plane round two curves meeting at a positive crossing. -/
theorem exists_planeMap_of_meet_once {c d : SimpleClosedCurve (𝓡 2) F} {a₀ b₀ : ℝ}
    {g : ℝ × ℝ → F} (hg : IsCrossingGerm c d a₀ b₀ g)
    (hpos : PreservesOrientationAt planeManifoldOrientation o g 0)
    (hmeet : ∀ s t, c s = d t → ∃ m n : ℤ, s = a₀ + m ∧ t = b₀ + n) :
    ∃ Q : ℝ × ℝ → F, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Q pillowDomain ∧
      (∀ v ∈ pillowDomain, PreservesOrientationAt planeManifoldOrientation o Q v) ∧
      (∀ v ∈ pillowDomain, ∀ w ∈ pillowDomain, Q v = Q w ↔ angleMap 1 v = angleMap 1 w) ∧
      (∀ x, Q (x, 0) = c (a₀ + x / (2 * π))) ∧ ∀ y, Q (0, y) = d (b₀ + y / (2 * π)) := by
  obtain ⟨e₁, w₁, he₁, hc₁, hp₁, hg₁⟩ := exists_band_germ hg.smooth hpos hg.fst_axis
  obtain ⟨e₂, w₂, he₂, hc₂, hp₂, hg₂⟩ := exists_band_germ (c := d) (x₀ := b₀)
    (hg.eventually_smooth_comp (turned (-1)))
    (preservesOrientationAt_comp_linear hg.mdifferentiableAt
      (.inl ⟨det_turned_pos (by norm_num), hpos⟩))
    (hg.snd_axis.mono fun v hv => by simpa [turned_apply] using hv)
  set H : ℝ × ℝ → F := fun v => e₁ (a₀ + v.1 / (2 * π), angleRed v.2 / (2 * π))
  set V : ℝ × ℝ → F := fun v => e₂ (b₀ + v.2 / (2 * π), -angleRed v.1 / (2 * π))
  set Ψ : ℝ × ℝ → F := fun v => if cos v.1 ≤ cos v.2 then H v else V v with hΨ
  have hπ : (2 * π) ≠ 0 := by positivity
  -- near the horizontal lines the map is that of the first band
  have hH : ∀ (v : ℝ × ℝ) (n : ℤ), v.2 = n * (2 * π) →
      H =ᶠ[𝓝 v] fun u => e₁ ((a₀ + v.1 / (2 * π), 0) + scaled (2 * π)⁻¹ (u - v)) := fun v n hn => by
    filter_upwards [continuous_snd.continuousAt.eventually (hn ▸ eventually_angleRed n)] with u hu
    simp only [H, hu, scaled_apply, Prod.mk_add_mk, Prod.fst_sub, Prod.snd_sub, hn]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp only <;> ring
  have hV : ∀ (v : ℝ × ℝ) (m : ℤ), v.1 = m * (2 * π) →
      V =ᶠ[𝓝 v] fun u => e₂ ((b₀ + v.2 / (2 * π), 0) + turned (2 * π)⁻¹ (u - v)) := fun v m hm => by
    filter_upwards [continuous_fst.continuousAt.eventually (hm ▸ eventually_angleRed m)] with u hu
    simp only [V, hu, turned_apply, Prod.mk_add_mk, Prod.fst_sub, Prod.snd_sub, hm]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp only <;> ring
  have hΨH : ∀ v : ℝ × ℝ, cos v.2 = 1 → Ψ =ᶠ[𝓝 v] H := fun v h2 => by
    rcases (cos_le_one v.1).lt_or_eq with h1 | h1
    · filter_upwards [(continuous_cos.comp continuous_fst).continuousAt.eventually_lt
        (continuous_cos.comp continuous_snd).continuousAt
        (show cos v.1 < cos v.2 by rw [h2]; exact h1)] with u hu
      exact if_pos hu.le
    obtain ⟨m, hm⟩ := (cos_eq_one_iff _).1 h1
    obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 h2
    have hHV : V =ᶠ[𝓝 v] H := by
      refine (hV v m hm.symm).trans (EventuallyEq.trans ?_ (hH v n hn.symm).symm)
      have hu : Tendsto (fun u => scaled (2 * π)⁻¹ (u - v)) (𝓝 v) (𝓝 0) :=
        ((scaled _).continuous.comp (continuous_id.sub continuous_const)).tendsto' _ _ (by simp)
      have hu' : Tendsto (fun u => turned (2 * π)⁻¹ (u - v)) (𝓝 v) (𝓝 0) :=
        ((turned _).continuous.comp (continuous_id.sub continuous_const)).tendsto' _ _ (by simp)
      filter_upwards [hu.eventually hg₁, hu'.eventually hg₂] with u h₁ h₂
      rw [← hm, ← hn, mul_div_cancel_right₀ _ hπ, mul_div_cancel_right₀ _ hπ,
        show ∀ (q : ℝ × ℝ) (r : ℝ) (k : ℤ), (r + (k : ℝ), 0) + q = (r + q.1 + k, q.2) from
          fun q r k => by ext <;> simp; ring,
        show ∀ (q : ℝ × ℝ) (r : ℝ) (k : ℤ), (r + (k : ℝ), 0) + q = (r + q.1 + k, q.2) from
          fun q r k => by ext <;> simp; ring,
        he₂.apply_add_int, he₁.apply_add_int, h₁, h₂, comp_apply]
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
  have hval₁ : ∀ v : ℝ × ℝ, cos v.2 = 1 → Ψ v = c (a₀ + v.1 / (2 * π)) := fun v h2 => by
    obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 h2
    rw [(hΨH v h2).self_of_nhds]
    simp only [H, ← hn, angleRed_int, zero_div, hc₁]
  have hval₂ : ∀ v ∈ grid, cos v.2 ≠ 1 → Ψ v = d (b₀ + v.2 / (2 * π)) := fun v hv h2 => by
    obtain ⟨h1, h⟩ := hvert v hv h2
    obtain ⟨m, hm⟩ := (cos_eq_one_iff _).1 h1
    rw [h.self_of_nhds]
    simp only [V, ← hm, angleRed_int, neg_zero, zero_div, hc₂]
  have hloc : ∀ v ∈ grid, ∀ᶠ u in 𝓝 v, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Ψ u ∧
      PreservesOrientationAt planeManifoldOrientation o Ψ u := fun v hv => by
    by_cases h2 : cos v.2 = 1
    · obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 h2
      have heq := (hΨH v h2).trans (hH v n hn.symm)
      filter_upwards [eventually_band_comp he₁ hp₁ (v := v) (z := (a₀ + v.1 / (2 * π), 0)) rfl
        (det_scaled_pos (inv_ne_zero hπ)), eventually_eventually_nhds.2 heq] with u hu hu'
      exact ⟨hu.1.congr_of_eventuallyEq hu', hu.2.congr hu'⟩
    · obtain ⟨h1, h⟩ := hvert v hv h2
      obtain ⟨m, hm⟩ := (cos_eq_one_iff _).1 h1
      have heq := h.trans (hV v m hm.symm)
      filter_upwards [eventually_band_comp he₂ hp₂ (v := v) (z := (b₀ + v.2 / (2 * π), 0)) rfl
        (det_turned_pos (inv_ne_zero hπ)), eventually_eventually_nhds.2 heq] with u hu hu'
      exact ⟨hu.1.congr_of_eventuallyEq hu', hu.2.congr hu'⟩
  have hgrid : ∀ v ∈ grid, ∀ w ∈ grid, Ψ v = Ψ w → angleMap 1 v = angleMap 1 w := by
    intro v hv w hw h
    have mix : ∀ p ∈ grid, ∀ q ∈ grid, cos p.2 = 1 → cos q.2 ≠ 1 → Ψ p ≠ Ψ q := by
      intro p _ q hq hp2 hq2 e
      rw [hval₁ p hp2, hval₂ q hq hq2] at e
      obtain ⟨-, n, -, hn⟩ := hmeet _ _ e
      refine hq2 ((cos_eq_one_iff _).2 ⟨n, ?_⟩)
      field_simp at hn
      linarith
    by_cases hv2 : cos v.2 = 1 <;> by_cases hw2 : cos w.2 = 1
    · rw [hval₁ v hv2, hval₁ w hw2] at h
      obtain ⟨m, hm⟩ := c.injective_mod _ _ h
      obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 hv2
      obtain ⟨n', hn'⟩ := (cos_eq_one_iff _).1 hw2
      refine angleMap_one_eq_iff.2 ⟨⟨-m, ?_⟩, n - n', by push_cast; linarith⟩
      field_simp at hm
      push_cast
      linarith
    · exact absurd h (mix v hv w hw hv2 hw2)
    · exact absurd h.symm (mix w hw v hv hw2 hv2)
    · rw [hval₂ v hv hv2, hval₂ w hw hw2] at h
      obtain ⟨n, hn⟩ := d.injective_mod _ _ h
      obtain ⟨m, hm⟩ := (cos_eq_one_iff _).1 (hvert v hv hv2).1
      obtain ⟨m', hm'⟩ := (cos_eq_one_iff _).1 (hvert w hw hw2).1
      refine angleMap_one_eq_iff.2 ⟨⟨m - m', by push_cast; linarith⟩, -n, ?_⟩
      field_simp at hn
      push_cast
      linarith
  obtain ⟨Q, hQs, hQp, hQeq, hQΨ⟩ := exists_planeMap (o := o) (Ψ := Ψ)
    (R := fun v w => angleMap 1 v = angleMap 1 w) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
    (fun v w h => by
      obtain ⟨⟨m, hm⟩, n, hn⟩ := angleMap_one_eq_iff.1 h
      refine ⟨1, m, n, .inl rfl, ?_, fun u => ?_⟩
      · rw [gridSymm, one_smul]; exact Prod.ext hm hn
      · rw [gridSymm, one_smul]; exact angleMap_one_add u m n)
    (fun v => by
      refine ⟨(2 * π * Int.fract (v.1 / (2 * π)), 2 * π * Int.fract (v.2 / (2 * π))),
        ⟨⟨by positivity, ?_⟩, by positivity, ?_⟩, angleMap_one_eq_iff.2 ⟨⟨-⌊v.1 / (2 * π)⌋, ?_⟩,
          -⌊v.2 / (2 * π)⌋, ?_⟩⟩
      · nlinarith [pi_pos, Int.fract_lt_one (v.1 / (2 * π))]
      · nlinarith [pi_pos, Int.fract_lt_one (v.2 / (2 * π))]
      · simp only [← Int.self_sub_floor]; push_cast; field_simp; ring
      · simp only [← Int.self_sub_floor]; push_cast; field_simp; ring)
    (fun v _ w _ h => by
      obtain ⟨⟨m, hm⟩, n, hn⟩ := angleMap_one_eq_iff.1 h
      have c₁ : cos v.1 = cos w.1 := by rw [hm, cos_add_int_mul_two_pi]
      have c₂ : cos v.2 = cos w.2 := by rw [hn, cos_add_int_mul_two_pi]
      have eH : H v = H w := by
        simp only [H]
        rw [angleRed_congr hn, hm, add_div, mul_div_cancel_right₀ _ hπ, ← add_assoc,
          he₁.apply_add_int]
      have eV : V v = V w := by
        simp only [V]
        rw [angleRed_congr hm, hn, add_div, mul_div_cancel_right₀ _ hπ, ← add_assoc,
          he₂.apply_add_int]
      simp only [Ψ, c₁, c₂, eH, eV])
    hloc hgrid
  refine ⟨Q, hQs, hQp, hQeq, fun x => ?_, fun y => ?_⟩
  · rw [hQΨ (x := (x, 0)) (.inr cos_zero), hval₁ (x, 0) cos_zero]
  · rw [hQΨ (x := (0, y)) (.inl cos_zero)]
    by_cases h2 : cos y = 1
    · obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 h2
      rw [hval₁ (0, y) h2, zero_div, add_zero, ← hn, mul_div_cancel_right₀ _ hπ]
      have hab : c a₀ = d b₀ := by
        have h := hg.snd_axis.self_of_nhds
        rw [add_zero] at h
        exact hg.apply_zero.symm.trans h
      rw [hab]
      simpa using (d.periodic.int_mul n b₀).symm
    · exact hval₂ (0, y) (.inl cos_zero) h2

omit [T2Space F] in
/-- Plane coordinates that identify points exactly by the translations by multiples of `2π` are
an embedding of the punctured torus. -/
theorem exists_puncturedMap_of_planeMap {Q : ℝ × ℝ → F}
    (hQs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Q pillowDomain)
    (hQp : ∀ v ∈ pillowDomain, PreservesOrientationAt planeManifoldOrientation o Q v)
    (hQeq : ∀ v ∈ pillowDomain, ∀ w ∈ pillowDomain, Q v = Q w ↔ angleMap 1 v = angleMap 1 w) :
    ∃ j : punctured → F, ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ j ∧ Injective j ∧
      IsOrientationPreserving puncturedOrientation o j ∧
      ∀ (z : punctured) (v : ℝ × ℝ), (z : Torus) = angleMap 1 v → j z = Q v := by
  let J : Torus → F := fun z => Q (angle z.1, angle z.2)
  have hmap : ∀ z : Torus, angleMap 1 (angle z.1, angle z.2) = z := fun z => by
    simp [angleMap, exp_angle]
  have hJ : ∀ v ∈ pillowDomain, J (angleMap 1 v) = Q v := fun v hv =>
    (hQeq _ (by rw [mem_pillowDomain_angleMap, hmap]; exact hv) _ hv).2 (hmap _)
  have hlift : ∀ z : punctured, ∃ v ∈ pillowDomain, angleMap 1 v = (z : Torus) := fun z =>
    ⟨_, by rw [mem_pillowDomain_angleMap, hmap]; exact z.2, hmap _⟩
  have hJs : ∀ z : Torus, z ≠ puncture → ContMDiffAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ J z := by
    intro z hz
    set ℓ : Torus → ℝ × ℝ :=
      fun y => (angle z.1 + angle (y.1 / z.1), angle z.2 + angle (y.2 / z.2))
    have hℓ : ∀ y, angleMap 1 (ℓ y) = y := fun y => by
      simp [ℓ, angleMap, Circle.exp_add, exp_angle]
    have hℓs : ContMDiffAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℝ) ∞ ℓ z := by
      have ha : ∀ x : Circle, ContMDiffAt (𝓡 1) 𝓘(ℝ) ∞ angle (x / x) := fun x => by
        rw [div_self']
        exact contMDiffAt_angle (by rw [angle_one]; exact pi_pos)
      exact ContMDiffAt.prodMk_space
        (contMDiffAt_const.add (ContMDiffAt.comp z (g := angle) (ha z.1)
          (contMDiffAt_fst.div contMDiffAt_const)))
        (contMDiffAt_const.add (ContMDiffAt.comp z (g := angle) (ha z.2)
          (contMDiffAt_snd.div contMDiffAt_const)))
    have hdom : ∀ y, y ≠ puncture → ℓ y ∈ pillowDomain := fun y hy => by
      rwa [mem_pillowDomain_angleMap, hℓ]
    refine ((hQs.contMDiffAt (isOpen_pillowDomain.mem_nhds (hdom z hz))).comp z
      hℓs).congr_of_eventuallyEq ?_
    filter_upwards [punctured.isOpen.mem_nhds (show z ∈ punctured from hz)] with y hy
    rw [comp_apply, ← hJ _ (hdom y hy), hℓ]
  have hJp : ∀ z : Torus, z ≠ puncture → PreservesOrientationAt orientation o J z := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := hlift ⟨z, hz⟩
    have hv' : PreservesOrientationAt planeManifoldOrientation o (J ∘ angleMap 1) v :=
      (hQp v hv).congr (by
        filter_upwards [isOpen_pillowDomain.mem_nhds hv] with u hu using hJ u hu)
    exact PreservesOrientationAt.of_comp_right (isOrientationPreserving_angleMap v) hv'
      ((hJs _ hz).mdifferentiableAt (by simp))
      ((contMDiff_angleMap 1).mdifferentiableAt (by simp))
  refine ⟨fun z => J z, fun z => (hJs _ z.2).comp z contMDiff_subtype_val.contMDiffAt,
    fun y z e => ?_, fun z => ?_, fun z v hv => ?_⟩
  · obtain ⟨v, hv, hvy⟩ := hlift y
    obtain ⟨w, hw, hwz⟩ := hlift z
    simp only [← hvy, ← hwz, hJ v hv, hJ w hw] at e
    exact Subtype.ext (by rw [← hvy, ← hwz, (hQeq v hv w hw).1 e])
  · exact (hJp _ z.2).comp (orientation.isOrientationPreserving_comap _ _ _ z)
      ((hJs _ z.2).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  · show J z = Q v
    rw [hv]
    exact hJ v (by rw [mem_pillowDomain_angleMap, ← hv]; exact z.2)

/-- Transverse curves meeting in one point are the axes of an embedded punctured torus. -/
theorem exists_puncturedTorus (o : ManifoldOrientation (𝓡 2) F)
    {c d : SimpleClosedCurve (𝓡 2) F} (ht : c.IsTransverse d) {p : F}
    (h : c.range ∩ d.range = {p}) :
    ∃ j : punctured → F, ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ j ∧ Injective j ∧
      IsOrientationPreserving puncturedOrientation o j ∧
      j '' x₁.range = c.range ∧ j '' x₂.range = d.range := by
  obtain ⟨⟨a₀, hp⟩, b₀, hq⟩ : p ∈ c.range ∩ d.range := h.symm ▸ rfl
  have hab : c a₀ = d b₀ := hp.trans hq.symm
  have hmeet : ∀ s t, c s = d t → ∃ m n : ℤ, s = a₀ + m ∧ t = b₀ + n := fun s t e => by
    have hm : c s ∈ ({p} : Set F) := h ▸ ⟨⟨s, rfl⟩, t, e.symm⟩
    obtain ⟨m, hm'⟩ := c.injective_mod a₀ s (hp.trans (mem_singleton_iff.1 hm).symm)
    obtain ⟨n, hn⟩ := d.injective_mod b₀ t (hq.trans ((mem_singleton_iff.1 hm).symm.trans e))
    exact ⟨m, n, hm', hn⟩
  obtain ⟨g, hg⟩ := exists_isCrossingGerm o ht hab
  obtain ⟨d', b', g', hg', hpos, hmeet', hrange⟩ : ∃ d' b' g', IsCrossingGerm c d' a₀ b' g' ∧
      PreservesOrientationAt planeManifoldOrientation o g' 0 ∧
      (∀ s t, c s = d' t → ∃ m n : ℤ, s = a₀ + m ∧ t = b' + n) ∧ d'.range = d.range := by
    rcases hg.positive_or_negative (o := o) with hpos | hneg
    · exact ⟨d, b₀, g, hg, hpos, hmeet, rfl⟩
    have hu := isParameterChange_affine (τ := -1) (.inr rfl) 0
    refine ⟨d.reparam _ hu, -b₀, g ∘ IsCrossingGerm.reflect, hg.comp_reflect fun v => ?_,
      preservesOrientationAt_comp_linear hg.mdifferentiableAt (.inr ⟨by
        rw [IsCrossingGerm.det_reflect]; norm_num, hneg⟩), fun s t e => ?_,
      SimpleClosedCurve.range_reparam _ hu⟩
    · show d (0 + ((-1 : ℤ) : ℝ) * (-b₀ + v)) = d (b₀ - v)
      push_cast; ring_nf
    · obtain ⟨m, n, hs, hn⟩ := hmeet s _ (e : c s = d (0 + ((-1 : ℤ) : ℝ) * t))
      exact ⟨m, -n, hs, by push_cast at hn ⊢; linarith⟩
  obtain ⟨Q, hQs, hQp, hQeq, hQc, hQd⟩ := exists_planeMap_of_meet_once hg' hpos hmeet'
  obtain ⟨j, hj, hinj, ho, hmap⟩ := exists_puncturedMap_of_planeMap hQs hQp hQeq
  have hr : ∀ (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured)
      (δ : SimpleClosedCurve (𝓡 2) F) (x : ℝ),
      (∀ t, j (γ t) = δ (x + t)) → j '' γ.range = δ.range := by
    intro γ δ x hγ
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨x + t, (hγ t).symm⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨γ (t - x), ⟨_, rfl⟩, by simp [hγ]⟩
  refine ⟨j, hj, hinj, ho, hr x₁ c a₀ fun t => ?_, hrange ▸ hr x₂ d' b' fun t => ?_⟩
  · rw [hmap _ _ (coe_x₁ t), hQc]
    field_simp
  · rw [hmap _ _ (coe_x₂ t), hQd]
    field_simp

end Canon.QuantumCommutation

end
