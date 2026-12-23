import Canon.Other.Proofs.Lemmas.Topology.WindingGap

/-!
# Windings of disjoint arcs with free ends

An end of a plane arc is free in a direction if the ray from it in that direction misses the arcs.
The winding gap about a point does not change as the point moves off the arcs, and two disjoint
arcs from one convex set to free ends have the same gap about it. So the gaps of velocities are
decided by one number, which a twist about the set removes. Three arcs to free ends fix the
orientation of the triangle of their first ends.

## Main results

* `Canon.hasWindingGap_deriv_of_chords`, `Canon.hasWindingGap_legs`,
  `Canon.false_of_legs_swapped`.
-/

noncomputable section

open Set Function Complex
open scoped Real ContDiff

namespace Canon

/-- Curves that agree on an interval have equal velocities there. -/
theorem deriv_eqOn_of_eqOn_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c c' : ℝ → E} {a b : ℝ} (hab : a < b) (hc : Differentiable ℝ c) (hc' : Differentiable ℝ c')
    (h : EqOn c c' (Icc a b)) : EqOn (deriv c) (deriv c') (Icc a b) := fun t ht ↦ by
  rw [← (hc t).derivWithin (uniqueDiffOn_Icc hab t ht),
    ← (hc' t).derivWithin (uniqueDiffOn_Icc hab t ht)]
  exact derivWithin_congr h (h ht)

namespace HasWindingGap

variable {f g : ℝ → ℂ} {a b c d : ℝ} {n : ℤ}

/-- An interval on which the paths agree, put before, does not change the gap. -/
theorem extend_left (hab : a ≤ b) (hbc : b ≤ c) (h : HasWindingGap f g b c n)
    (he : EqOn f g (Icc a b)) : HasWindingGap f g a c n := by
  obtain ⟨ℓ, hℓ, e, ea, eb⟩ := h
  refine ⟨fun t ↦ ℓ (max t b), hℓ.comp (continuous_id.max continuous_const).continuousOn
    fun t ht ↦ ⟨le_max_right _ _, max_le ht.2 hbc⟩, fun t ht ↦ ?_, by simp [hab, ea],
    by simp [hbc, eb]⟩
  show exp (ℓ (max t b)) * f t = g t
  rcases le_total t b with htb | htb
  · rw [max_eq_right htb, ea, exp_zero, one_mul]
    exact he ⟨ht.1, htb⟩
  · rw [max_eq_left htb]
    exact e t ⟨htb, ht.2⟩

/-- The paths run backwards have the opposite gap. -/
protected theorem reverse (h : HasWindingGap f g a b n) :
    HasWindingGap (fun t ↦ f (a + b - t)) (fun t ↦ g (a + b - t)) a b (-n) := by
  obtain ⟨ℓ, hℓ, e, ea, eb⟩ := h
  have hm : MapsTo (fun t ↦ a + b - t) (Icc a b) (Icc a b) := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun t ↦ ℓ (a + b - t) - ℓ b, (hℓ.comp (by fun_prop) hm).sub continuousOn_const,
    fun t ht ↦ ?_, by simp, by simp [ea, eb]⟩
  simp only [eb, exp_sub, exp_int_mul_two_pi_mul_I, div_one]
  exact e _ (hm ht)

/-- The gap is that of the middle interval if the paths agree on the outer ones. -/
theorem restrict (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hf : ContinuousOn f (Icc a d))
    (hg : ContinuousOn g (Icc a d)) (hf0 : ∀ t ∈ Icc a d, f t ≠ 0)
    (hg0 : ∀ t ∈ Icc a d, g t ≠ 0) (hl : EqOn f g (Icc a b)) (hr : EqOn f g (Icc c d))
    (h : HasWindingGap f g a d n) : HasWindingGap f g b c n := by
  have hs : Icc b c ⊆ Icc a d := Icc_subset_Icc hab hcd
  obtain ⟨m, hm⟩ := exists_hasWindingGap hbc (hf.mono hs) (hg.mono hs)
    (fun t ht ↦ hf0 t (hs ht)) (fun t ht ↦ hg0 t (hs ht)) (hl (right_mem_Icc.2 hab))
    (hr (left_mem_Icc.2 hcd))
  rwa [h.unique (hab.trans (hbc.trans hcd)) hf0
    ((hm.extend_right hbc hcd hr).extend_left hab (hbc.trans hcd) hl)]

/-- The gap about a point does not change as it moves along a segment off both paths. -/
theorem move_point (hab : a ≤ b) {γ γ' : ℝ → ℂ} (hγ : ContinuousOn γ (Icc a b))
    (hγ' : ContinuousOn γ' (Icc a b)) {p q : ℂ}
    (hseg : ∀ t ∈ Icc a b, γ t ∉ segment ℝ p q ∧ γ' t ∉ segment ℝ p q) (ha : γ a = γ' a)
    (hb : γ b = γ' b) (h : HasWindingGap (fun t ↦ γ t - p) (fun t ↦ γ' t - p) a b n) :
    HasWindingGap (fun t ↦ γ t - q) (fun t ↦ γ' t - q) a b n := by
  have hz : ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) • p + u • q ∈ segment ℝ p q := fun u hu ↦
    ⟨1 - u, u, sub_nonneg.2 hu.2, hu.1, sub_add_cancel 1 u, rfl⟩
  have hne : ∀ c : ℝ → ℂ, (∀ t ∈ Icc a b, c t ∉ segment ℝ p q) →
      ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b, c x.2 - ((1 - x.1) • p + x.1 • q) ≠ 0 :=
    fun c hc x hx h0 ↦ hc x.2 hx.2 (sub_eq_zero.1 h0 ▸ hz x.1 hx.1)
  have hcont : ∀ c : ℝ → ℂ, ContinuousOn c (Icc a b) →
      ContinuousOn (fun x : ℝ × ℝ ↦ c x.2 - ((1 - x.1) • p + x.1 • q))
        (Icc (0 : ℝ) 1 ×ˢ Icc a b) := fun c hc ↦
    (hc.comp continuousOn_snd fun x hx ↦ hx.2).sub (by fun_prop)
  have hq : ∀ t ∈ Icc a b, γ t - q ≠ 0 ∧ γ' t - q ≠ 0 := fun t ht ↦
    ⟨fun h0 ↦ (hseg t ht).1 (sub_eq_zero.1 h0 ▸ right_mem_segment ℝ p q),
      fun h0 ↦ (hseg t ht).2 (sub_eq_zero.1 h0 ▸ right_mem_segment ℝ p q)⟩
  obtain ⟨m, hm⟩ := exists_hasWindingGap hab (f := fun t ↦ γ t - q) (g := fun t ↦ γ' t - q)
    (hγ.sub continuousOn_const) (hγ'.sub continuousOn_const) (fun t ht ↦ (hq t ht).1)
    (fun t ht ↦ (hq t ht).2) (by simp [ha]) (by simp [hb])
  have e := hasWindingGap_square zero_le_one hab (hcont γ hγ) (hcont γ' hγ')
    (hne γ fun t ht ↦ (hseg t ht).1) (hne γ' fun t ht ↦ (hseg t ht).2)
    (nB := 0) (nT := 0) (nL := n) (nR := m)
    (HasWindingGap.refl.congr (fun _ _ ↦ rfl) fun s _ ↦ by simp [ha])
    (HasWindingGap.refl.congr (fun _ _ ↦ rfl) fun s _ ↦ by simp [hb])
    (h.congr (fun t _ ↦ by simp) fun t _ ↦ by simp)
    (hm.congr (fun t _ ↦ by simp) fun t _ ↦ by simp)
  simp only [zero_add, add_zero] at e
  rwa [e] at hm

end HasWindingGap

/-- A path turned about a point through angles that run from `2πn` to `0` loses `n` turns. -/
theorem hasWindingGap_twist {γ : ℝ → ℂ} {z : ℂ} {φ : ℝ → ℝ} {a b : ℝ} (n : ℤ)
    (hφ : ContinuousOn φ (Icc a b)) (ha : φ a = 1) (hb : φ b = 0) :
    HasWindingGap (fun t ↦ γ t - z)
      (fun t ↦ exp (2 * π * I * n * φ t) * (γ t - z)) a b (-n) := by
  refine ⟨fun t ↦ 2 * π * I * n * φ t - 2 * π * I * n,
    (continuousOn_const.mul (continuous_ofReal.comp_continuousOn hφ)).sub continuousOn_const,
    fun t _ ↦ ?_, by simp [ha], by simp [hb]; ring⟩
  rw [exp_sub, show exp (2 * π * I * n) = 1 by rw [mul_comm]; exact exp_int_mul_two_pi_mul_I n,
    div_one]

/-- The velocities of two arcs with the same germs at their ends have the gap of the chords from
the first end plus that of the chords to the last. -/
theorem hasWindingGap_deriv_of_chords {γ γ' : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ)
    (hγ' : ContDiff ℝ ∞ γ') (hi : InjOn γ (Icc 0 1)) (hi' : InjOn γ' (Icc 0 1))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0) (hd' : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ' t ≠ 0)
    {L : ℝ} (hL : L ∈ Ioo (0 : ℝ) (1 / 2)) (heq : EqOn γ' γ (Icc 0 L ∪ Icc (1 - L) 1)) {m n : ℤ}
    (hm : HasWindingGap (fun t ↦ γ t - γ 0) (fun t ↦ γ' t - γ 0) L 1 m)
    (hn : HasWindingGap (fun t ↦ γ 1 - γ t) (fun t ↦ γ 1 - γ' t) 0 (1 - L) n) :
    HasWindingGap (deriv γ) (deriv γ') 0 1 (m + n) := by
  obtain ⟨hL0, hL1⟩ := hL
  have hp : ∀ c : ℝ → ℂ, ContDiff ℝ ∞ c → ∀ t, HasDerivAt c (deriv c t) t := fun c hc t ↦
    (hc.differentiable (by simp) t).hasDerivAt
  have hc : ∀ c : ℝ → ℂ, ContDiff ℝ ∞ c → Continuous (deriv c) := fun c hc ↦
    hc.continuous_deriv (by simp)
  have hdl := deriv_eqOn_of_eqOn_Icc hL0 (hγ'.differentiable (by simp))
    (hγ.differentiable (by simp)) (heq.mono subset_union_left)
  have hdr := deriv_eqOn_of_eqOn_Icc (by linarith : 1 - L < 1) (hγ'.differentiable (by simp))
    (hγ.differentiable (by simp)) (heq.mono subset_union_right)
  have h0 : γ' 0 = γ 0 := heq (Or.inl ⟨le_rfl, hL0.le⟩)
  have h1 : γ' 1 = γ 1 := heq (Or.inr ⟨by linarith, le_rfl⟩)
  have hmean : ∀ c : ℝ → ℂ, ContDiff ℝ ∞ c → ∀ s t : ℝ,
      ((t - s : ℝ) : ℂ) * meanSlope (deriv c) s t = c t - c s := fun c hcs ↦
    sub_mul_meanSlope (hp c hcs) (hc c hcs)
  refine hasWindingGap_deriv (hp γ hγ) (hp γ' hγ') (hc γ hγ) (hc γ' hγ') hi hi' hd hd' ?_ ?_
  · refine (hm.of_ratio (fun t ht h ↦ ?_) fun t ht ↦ ?_).extend_left hL0.le (by linarith)
      fun t ht ↦ ?_
    · have := hi ⟨hL0.le.trans ht.1, ht.2⟩ (left_mem_Icc.2 zero_le_one) (sub_eq_zero.1 h)
      linarith [ht.1]
    · rw [← hmean γ hγ 0 t, ← h0, ← hmean γ' hγ' 0 t]
      ring
    · refine intervalIntegral.integral_congr fun r hr ↦ (hdl ?_).symm
      rw [uIcc_of_le zero_le_one] at hr
      simp only [sub_zero, zero_add]
      exact ⟨mul_nonneg hr.1 ht.1, (mul_le_of_le_one_left ht.1 hr.2).trans ht.2⟩
  · refine (hn.of_ratio (fun t ht h ↦ ?_) fun t ht ↦ ?_).extend_right (by linarith) (by linarith)
      fun t ht ↦ ?_
    · have := hi (right_mem_Icc.2 zero_le_one) ⟨ht.1, ht.2.trans (by linarith)⟩
        (sub_eq_zero.1 h)
      linarith [ht.2]
    · rw [← hmean γ hγ t 1, ← h1, ← hmean γ' hγ' t 1]
      ring
    · refine intervalIntegral.integral_congr fun r hr ↦ (hdr ?_).symm
      rw [uIcc_of_le zero_le_one] at hr
      exact ⟨by nlinarith [ht.1, ht.2, hr.1], by nlinarith [ht.2, hr.2]⟩

/-- Two disjoint arcs that start in one convex set and end at free ends have, against two others
with the same germs, the same gap about a point of the set. -/
theorem hasWindingGap_legs {K : Set ℂ} (hK : Convex ℝ K) {z : ℂ} (hz : z ∈ K)
    {γ γ' : Fin 2 → ℝ → ℂ} (hγ : ∀ i, ContinuousOn (γ i) (Icc 0 1))
    (hγ' : ∀ i, ContinuousOn (γ' i) (Icc 0 1))
    (hdisj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ 0 s ≠ γ 1 t ∧ γ' 0 s ≠ γ' 1 t)
    (hp : ∀ i, γ i 0 = γ' i 0 ∧ γ i 0 ∈ K) (hb : ∀ i, γ i 1 = γ' i 1)
    (hoff : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (γ i t ∈ K → t = 0) ∧ (γ' i t ∈ K → t = 0))
    (hseg : ∀ i j, γ i 0 ∈ segment ℝ z (γ j 0) → i = j)
    {d : Fin 2 → ℂ} (hd : ∀ i, d i ≠ 0)
    (hfree : ∀ i j, i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, 0 ≤ r →
      γ i t ≠ γ j 1 + r • d j ∧ γ' i t ≠ γ j 1 + r • d j) {n : ℤ}
    (hn : HasWindingGap (fun t ↦ γ 0 t - z) (fun t ↦ γ' 0 t - z) 0 1 n) :
    HasWindingGap (fun t ↦ γ 1 t - z) (fun t ↦ γ' 1 t - z) 0 1 n := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have havoid : ∀ i j, i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1,
      γ i t ∉ segment ℝ z (γ j 0) ∧ γ' i t ∉ segment ℝ z (γ j 0) := fun i j hij t ht ↦ by
    have hs := hK.segment_subset hz (hp j).2
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain rfl := (hoff i t ht).1 (hs h)
      exact hij (hseg i j h)
    · obtain rfl := (hoff i t ht).2 (hs h)
      exact hij (hseg i j ((hp i).1 ▸ h))
  have hray : ∀ i j, i ≠ j →
      HasWindingGap (fun t ↦ γ i t - γ j 1) (fun t ↦ γ' i t - γ j 1) 0 1 0 := fun i j hij ↦
    hasWindingGap_of_ray (hd j) ((hγ i).sub continuousOn_const) ((hγ' i).sub continuousOn_const)
      (fun t ht r hr h ↦ (hfree i j hij t ht r hr).1 (by rw [← h]; ring))
      (fun t ht r hr h ↦ (hfree i j hij t ht r hr).2 (by rw [← h]; ring))
      (by simp [(hp i).1]) (by simp [hb i])
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, γ 1 t - z ≠ 0 ∧ γ' 1 t - z ≠ 0 := fun t ht ↦
    ⟨fun h ↦ (havoid 1 0 h01.symm t ht).1 (sub_eq_zero.1 h ▸ left_mem_segment ℝ _ _),
      fun h ↦ (havoid 1 0 h01.symm t ht).2 (sub_eq_zero.1 h ▸ left_mem_segment ℝ _ _)⟩
  obtain ⟨m, hm⟩ := exists_hasWindingGap zero_le_one (f := fun t ↦ γ 1 t - z)
    (g := fun t ↦ γ' 1 t - z) ((hγ 1).sub continuousOn_const) ((hγ' 1).sub continuousOn_const)
    (fun t ht ↦ (hne t ht).1) (fun t ht ↦ (hne t ht).2) (by simp [(hp 1).1]) (by simp [hb 1])
  have hB := hn.move_point zero_le_one (hγ 0) (hγ' 0) (havoid 0 1 h01) (hp 0).1 (hb 0)
  have hA := hm.move_point zero_le_one (hγ 1) (hγ' 1) (havoid 1 0 h01.symm) (hp 1).1 (hb 1)
  have hneA : ∀ t ∈ Icc (0 : ℝ) 1, γ 1 t - γ 0 0 ≠ 0 := fun t ht h ↦
    (havoid 1 0 h01.symm t ht).1 (sub_eq_zero.1 h ▸ right_mem_segment ℝ _ _)
  have hneb : ∀ t ∈ Icc (0 : ℝ) 1, γ 1 t - γ 0 1 ≠ 0 := fun t ht h ↦
    (hfree 1 0 h01.symm t ht 0 le_rfl).1 (by simp [sub_eq_zero.1 h])
  have hc : ∀ c : Fin 2 → ℝ → ℂ, (∀ i, ContinuousOn (c i) (Icc 0 1)) →
      ContinuousOn (fun x : ℝ × ℝ ↦ c 0 x.1 - c 1 x.2) (Icc 0 1 ×ˢ Icc 0 1) := fun c hc ↦
    ((hc 0).comp continuousOn_fst fun x hx ↦ hx.1).sub
      ((hc 1).comp continuousOn_snd fun x hx ↦ hx.2)
  have e := hasWindingGap_square zero_le_one zero_le_one (hc γ hγ) (hc γ' hγ')
    (fun x hx ↦ sub_ne_zero.2 (hdisj x.1 hx.1 x.2 hx.2).1)
    (fun x hx ↦ sub_ne_zero.2 (hdisj x.1 hx.1 x.2 hx.2).2)
    (nB := n) (nT := 0) (nL := m) (nR := 0)
    (hB.congr (fun s _ ↦ rfl) fun s _ ↦ by simp [(hp 1).1])
    ((hray 0 1 h01).congr (fun s _ ↦ rfl) fun s _ ↦ by simp [hb 1])
    ((hA.of_ratio hneA fun t _ ↦ by rw [(hp 0).1]; ring).congr (fun t _ ↦ rfl) fun t _ ↦ rfl)
    (((hray 1 0 h01.symm).of_ratio hneb fun t _ ↦ by rw [hb 0]; ring).congr (fun t _ ↦ rfl)
      fun t _ ↦ rfl)
  simp only [add_zero] at e
  rwa [e]

/-- The quotient of the ends of a segment that misses zero is off the negative axis. -/
private theorem div_mem_slitPlane {a b : ℂ} (h : (0 : ℂ) ∉ segment ℝ a b) :
    a / b ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra hne
  simp only [not_or, not_lt, ne_eq, not_not] at hne
  have hb : b ≠ 0 := fun hb ↦ h (hb ▸ right_mem_segment ℝ a b)
  set c := (a / b).re
  have ha : a = c • b := by
    rw [real_smul, ← div_eq_iff hb]
    exact Complex.ext (by simp [c]) (by simp [hne.2])
  refine h ⟨1 / (1 - c), -c / (1 - c), one_div_nonneg.2 (by linarith [hne.1]),
    div_nonneg (neg_nonneg.2 hne.1) (by linarith [hne.1]), ?_, ?_⟩
  · rw [← add_div, ← sub_eq_add_neg, div_self (by linarith [hne.1])]
  · rw [ha, smul_smul, ← add_smul]
    convert zero_smul ℝ b
    ring

/-- Along a segment off zero the logarithm changes by that of the quotient of the ends. -/
private theorem log_segment {a b : ℂ} (h : (0 : ℂ) ∉ segment ℝ a b) {θ : ℝ → ℂ}
    (hθ : ContinuousOn θ (Icc 0 1)) {w : ℂ} (hw : w ≠ 0)
    (he : ∀ u ∈ Icc (0 : ℝ) 1, exp (θ u) * w = (1 - u) • a + u • b) :
    θ 1 - θ 0 = log (b / a) := by
  have ha : a ≠ 0 := fun ha ↦ h (ha ▸ left_mem_segment ℝ a b)
  have hs : ∀ u ∈ Icc (0 : ℝ) 1, ((1 - u) • a + u • b) / a ∈ slitPlane := fun u hu ↦
    div_mem_slitPlane fun h0 ↦ h ((convex_segment a b).segment_subset
      ⟨1 - u, u, sub_nonneg.2 hu.2, hu.1, sub_add_cancel 1 u, rfl⟩ (left_mem_segment ℝ a b) h0)
  have h1 : ∀ u ∈ Icc (0 : ℝ) 1,
      exp (θ u) = exp (log (((1 - u) • a + u • b) / a) + log (a / w)) := fun u hu ↦ by
    rw [exp_add, exp_log (slitPlane_ne_zero (hs u hu)), exp_log (div_ne_zero ha hw),
      ← he u hu]
    field_simp
  have := sub_eq_sub_of_exp_eqOn isPreconnected_Icc hθ
    (((((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn.div_const a).clog hs |>.add
        continuousOn_const) h1 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simpa [div_self ha] using this

/-- For three disjoint arcs from a triangle to free ends the angles of the triangle are given by
the free ends. -/
private theorem log_triangle {K : Set ℂ} (hK : Convex ℝ K) {γ : Fin 3 → ℝ → ℂ}
    (hγ : ∀ i, ContinuousOn (γ i) (Icc 0 1)) (hp : ∀ i, γ i 0 ∈ K)
    (hdisj : ∀ i j, i ≠ j → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ i s ≠ γ j t)
    (hoff : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, γ i t ∈ K → t = 0) (hT : ∀ i, γ i 1 ∉ K)
    (hnc : ∀ i j k, γ i 0 ∈ segment ℝ (γ j 0) (γ k 0) → i = j ∨ i = k)
    {θ : Fin 3 → ℂ → ℂ} {d : Fin 3 → ℂ} (hd : ∀ i, d i ≠ 0)
    (hθe : ∀ i j, i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1, exp (θ i (γ j t)) * d i = γ i 1 - γ j t)
    (hθγ : ∀ i j, i ≠ j → ContinuousOn (fun t ↦ θ i (γ j t)) (Icc 0 1))
    (hθK : ∀ i, ContinuousOn (θ i) K)
    (hθKe : ∀ i, ∀ q ∈ K, exp (θ i q) * d i = γ i 1 - q) :
    ∑ i, log ((γ i 0 - γ (i + 1) 0) / (γ i 0 - γ (i + 2) 0)) =
      -∑ i, (θ (i + 1) (γ i 1) - θ i (γ (i + 1) 1)) := by
  have := (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1) |>.contractibleSpace
    ⟨(0, 0), left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
  have := ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).locallyPathConnectedSpace
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  classical
  -- a logarithm of the difference of each pair
  have hex : ∀ i j : Fin 3, ∃ Λ : ℝ × ℝ → ℂ, i ≠ j → ContinuousOn Λ (Icc 0 1 ×ˢ Icc 0 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, exp (Λ x) = γ i x.1 - γ j x.2 := fun i j ↦ by
    by_cases hij : i = j
    · exact ⟨0, fun h ↦ absurd hij h⟩
    obtain ⟨Λ, hΛ, hΛe⟩ := exists_continuous_log
      (X := ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) (f := fun x ↦ γ i x.1.1 - γ j x.1.2)
      (((hγ i).comp continuousOn_fst fun x hx ↦ hx.1).sub
        ((hγ j).comp continuousOn_snd fun x hx ↦ hx.2)).domRestrict
      fun x ↦ sub_ne_zero.2 (hdisj i j hij _ x.2.1 _ x.2.2)
    refine ⟨fun x ↦ if hx : x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 then Λ ⟨x, hx⟩ else 0, fun _ ↦
      ⟨continuousOn_iff_continuous_domRestrict.2 ?_,
        fun x hx ↦ (congrArg exp (dif_pos hx)).trans (hΛe _)⟩⟩
    convert hΛ using 1
    exact funext fun x ↦ dif_pos x.2
  choose Λ hΛ using hex
  set P : Fin 3 → ℂ := fun i ↦ γ i 0
  set T : Fin 3 → ℂ := fun i ↦ γ i 1
  -- along the first side it is a logarithm of the arc about the other port
  set Δ : Fin 3 → Fin 3 → ℂ := fun i j ↦ Λ i j (1, 0) - Λ i j (0, 0)
  have hswap : ∀ i j, i ≠ j → Δ i j + (θ i (T j) - θ i (P j)) =
      Δ j i + (θ j (T i) - θ j (P i)) := fun i j hij ↦ by
    have hl : ∀ u v, u ≠ v → ∀ a ∈ Icc (0 : ℝ) 1, ContinuousOn (fun t ↦ Λ u v (a, t))
        (Icc 0 1) ∧ ContinuousOn (fun t ↦ Λ u v (t, a)) (Icc 0 1) := fun u v huv a ha ↦
      ⟨(hΛ u v huv).1.comp (by fun_prop) fun t ht ↦ ⟨ha, ht⟩,
        (hΛ u v huv).1.comp (by fun_prop) fun t ht ↦ ⟨ht, ha⟩⟩
    have hπ : exp (π * I) = -1 := exp_pi_mul_I
    have hR := sub_eq_sub_of_exp_eqOn isPreconnected_Icc (hl i j hij 1 h1).1
      ((hθγ i j hij).add (continuousOn_const (c := log (d i)))) (fun t ht ↦ by
        rw [(hΛ i j hij).2 _ ⟨h1, ht⟩, Pi.add_apply, exp_add, exp_log (hd i),
          hθe i j hij t ht]) h0 h1
    have hB := sub_eq_sub_of_exp_eqOn isPreconnected_Icc (hl i j hij 0 h0).1
      ((hl j i hij.symm 0 h0).2.add (continuousOn_const (c := (π : ℂ) * I))) (fun t ht ↦ by
        rw [(hΛ i j hij).2 _ ⟨h0, ht⟩, Pi.add_apply, exp_add,
          (hΛ j i hij.symm).2 _ ⟨ht, h0⟩, hπ]
        ring) h0 h1
    have hT' := sub_eq_sub_of_exp_eqOn isPreconnected_Icc (hl i j hij 1 h1).2
      ((hθγ j i hij.symm).add (continuousOn_const (c := log (d j) + π * I))) (fun t ht ↦ by
        rw [(hΛ i j hij).2 _ ⟨ht, h1⟩, Pi.add_apply, exp_add, exp_add, exp_log (hd j),
          ← mul_assoc, hθe j i hij.symm t ht, hπ]
        ring) h0 h1
    simp only [Pi.add_apply, add_sub_add_right_eq_sub] at hR hB hT'
    simp only [Δ, T, P]
    linear_combination hB + hT' - hR
  have hmove : ∀ i j k, i ≠ j → i ≠ k →
      Δ i j - Δ i k = log ((T i - P j) / (T i - P k)) - log ((P i - P j) / (P i - P k)) := by
    intro i j k hij hik
    have hs : ∀ t ∈ Icc (0 : ℝ) 1, (γ i t - P j) / (γ i t - P k) ∈ slitPlane := fun t ht ↦ by
      refine div_mem_slitPlane fun h ↦ ?_
      obtain ⟨a, b, ha, hb, hab, e⟩ := h
      have hmem : γ i t ∈ segment ℝ (P j) (P k) := ⟨a, b, ha, hb, hab, by
        rw [real_smul, real_smul] at e ⊢
        have : (a : ℂ) + b = 1 := by exact_mod_cast hab
        linear_combination (γ i t) * this - e⟩
      obtain rfl := hoff i t ht (hK.segment_subset (hp j) (hp k) hmem)
      rcases hnc i j k hmem with h | h
      exacts [hij h, hik h]
    have hl : ∀ v, i ≠ v → ContinuousOn (fun t ↦ Λ i v (t, 0)) (Icc 0 1) := fun v hv ↦
      (hΛ i v hv).1.comp (by fun_prop) fun t ht ↦ ⟨ht, h0⟩
    have := sub_eq_sub_of_exp_eqOn isPreconnected_Icc ((hl j hij).sub (hl k hik))
      ((((hγ i).sub continuousOn_const).div ((hγ i).sub continuousOn_const) fun t ht ↦
        sub_ne_zero.2 (hdisj i k hik t ht 0 h0)).clog hs) (fun t ht ↦ by
        simp only [Pi.sub_apply, Pi.div_apply]
        rw [exp_sub, (hΛ i j hij).2 _ ⟨ht, h0⟩, (hΛ i k hik).2 _ ⟨ht, h0⟩,
          exp_log (slitPlane_ne_zero (hs t ht))]) h0 h1
    simp only [Pi.sub_apply] at this
    simp only [Δ, T, P]
    linear_combination this
  have hnear : ∀ i j k : Fin 3, θ i (P j) - θ i (P k) = log ((T i - P j) / (T i - P k)) := by
    intro i j k
    have h : (0 : ℂ) ∉ segment ℝ (T i - P k) (T i - P j) := fun h0 ↦ hT i (by
      obtain ⟨a, b, ha, hb, hab, e⟩ := h0
      refine hK.segment_subset (hp k) (hp j) ⟨a, b, ha, hb, hab, ?_⟩
      rw [real_smul, real_smul] at e ⊢
      have : (a : ℂ) + b = 1 := by exact_mod_cast hab
      linear_combination (T i) * this - e)
    have := log_segment h (θ := fun u : ℝ ↦ θ i ((1 - u) • P k + u • P j))
      ((hθK i).comp (by fun_prop) fun u hu ↦ hK.segment_subset (hp k) (hp j)
        ⟨1 - u, u, sub_nonneg.2 hu.2, hu.1, sub_add_cancel 1 u, rfl⟩) (hd i) fun u hu ↦ by
      rw [hθKe i _ (hK.segment_subset (hp k) (hp j)
        ⟨1 - u, u, sub_nonneg.2 hu.2, hu.1, sub_add_cancel 1 u, rfl⟩)]
      simp only [real_smul, T]
      push_cast
      ring
    simpa using this
  simp only [Fin.sum_univ_three, Fin.reduceAdd, zero_add]
  have e1 := hswap 0 1 (by decide)
  have e2 := hswap 1 2 (by decide)
  have e3 := hswap 2 0 (by decide)
  have m1 := hmove 0 1 2 (by decide) (by decide)
  have m2 := hmove 1 2 0 (by decide) (by decide)
  have m3 := hmove 2 0 1 (by decide) (by decide)
  have n1 := hnear 0 1 2
  have n2 := hnear 1 2 0
  have n3 := hnear 2 0 1
  linear_combination m1 + m2 + m3 - e1 - e2 - e3 - n1 - n2 - n3

/-- Two systems of three disjoint arcs from the corners of a triangle to free ends, the rays from
which miss the arcs and the convex set round the triangle, do not exchange two ends. -/
theorem false_of_legs_swapped {K : Set ℂ} (hK : Convex ℝ K) {γ γ' : Fin 3 → ℝ → ℂ}
    (hγ : ∀ i, ContinuousOn (γ i) (Icc 0 1)) (hγ' : ∀ i, ContinuousOn (γ' i) (Icc 0 1))
    (hp : ∀ i, γ i 0 = γ' i 0 ∧ γ i 0 ∈ K) (hT : ∀ i, γ' i 1 = γ (Equiv.swap 1 2 i) 1)
    (hdisj : ∀ i j, i ≠ j → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      γ i s ≠ γ j t ∧ γ' i s ≠ γ' j t)
    (hoff : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (γ i t ∈ K → t = 0) ∧ (γ' i t ∈ K → t = 0))
    (htri : ∀ i : Fin 3, 0 < ((γ i 0 - γ (i + 1) 0) / (γ i 0 - γ (i + 2) 0)).im)
    {d : Fin 3 → ℂ} (hd : ∀ i, d i ≠ 0)
    (hfree : ∀ i, ∀ q ∈ K ∪ ((⋃ j, γ j '' Icc 0 1) ∪ ⋃ j, γ' j '' Icc 0 1), q ≠ γ i 1 →
      ∀ r : ℝ, 0 ≤ r → q ≠ γ i 1 + r • d i) : False := by
  set X := ∑ i, log ((γ i 0 - γ (i + 1) 0) / (γ i 0 - γ (i + 2) 0)) with hX
  set θ : Fin 3 → ℂ → ℂ := fun i q ↦ log (-((q - γ i 1) / d i))
  have hs : ∀ i, ∀ q ∈ K ∪ ((⋃ j, γ j '' Icc 0 1) ∪ ⋃ j, γ' j '' Icc 0 1), q ≠ γ i 1 →
      -((q - γ i 1) / d i) ∈ slitPlane := fun i q hq hne ↦ by
    rw [mem_slitPlane_iff]
    by_contra h
    simp only [neg_re, neg_im, not_or, not_lt, ne_eq, not_not, neg_eq_zero, neg_nonpos] at h
    refine hfree i q hq hne _ h.1 ?_
    rw [real_smul, ← sub_eq_iff_eq_add', ← div_eq_iff (hd i)]
    exact Complex.ext (by simp) (by simp [h.2])
  have hTK : ∀ i, γ i 1 ∉ K := fun i h ↦
    one_ne_zero ((hoff i 1 (right_mem_Icc.2 zero_le_one)).1 h)
  have hnc : ∀ i j k, γ i 0 ∈ segment ℝ (γ j 0) (γ k 0) → i = j ∨ i = k := by
    intro i j k hmem
    by_contra hne
    rw [not_or] at hne
    by_cases hjk : j = k
    · subst hjk
      rw [segment_same, mem_singleton_iff] at hmem
      exact (hdisj i j hne.1 0 (left_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one)).1 hmem
    obtain ⟨a, b, -, -, hab, e⟩ := hmem
    have : j = i + 1 ∧ k = i + 2 ∨ j = i + 2 ∧ k = i + 1 := by omega
    have key : ∀ p q : ℂ, ∀ x y : ℝ, x + y = 1 → x • p + y • q = γ i 0 →
        ((γ i 0 - p) / (γ i 0 - q)).im = 0 := fun p q x y hxy e ↦ by
      have hy : (y : ℂ) = 1 - x := by rw [eq_sub_iff_add_eq', ← ofReal_add, hxy, ofReal_one]
      rw [real_smul, real_smul, hy] at e
      rcases eq_or_ne (p - q) 0 with hpq | hpq
      · rw [sub_eq_zero.1 hpq] at e ⊢
        rw [← e]
        ring_nf
        simp
      · rw [← e, show (x : ℂ) * p + (1 - x) * q - p = -((1 - x : ℂ)) * (p - q) by ring,
          show (x : ℂ) * p + (1 - x) * q - q = (x : ℂ) * (p - q) by ring,
          mul_div_mul_right _ _ hpq,
          show -((1 - x : ℂ)) / (x : ℂ) = (((x - 1) / x : ℝ) : ℂ) by push_cast; ring]
        exact ofReal_im _
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (htri i).ne' (key _ _ a b hab e)
    · exact (htri i).ne' (key _ _ b a (by linarith) (by rw [← e, add_comm]))
  have side : ∀ (c : Fin 3 → ℝ → ℂ) (σ : Fin 3 → Fin 3), (∀ i, ContinuousOn (c i) (Icc 0 1)) →
      (∀ i, c i 0 = γ i 0) → (∀ i, c i 1 = γ (σ i) 1) →
      (∀ i j, i ≠ j → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, c i s ≠ c j t) →
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, c i t ∈ K → t = 0) →
      (∀ i, c i '' Icc 0 1 ⊆ (⋃ j, γ j '' Icc 0 1) ∪ ⋃ j, γ' j '' Icc 0 1) →
      X = -∑ i, (θ (σ (i + 1)) (γ (σ i) 1) - θ (σ i) (γ (σ (i + 1)) 1)) := by
    intro c σ hc hc0 hc1 hcd hco hcm
    have hex : ∀ i, ∀ q ∈ K ∪ ((⋃ j, γ j '' Icc 0 1) ∪ ⋃ j, γ' j '' Icc 0 1), q ≠ γ i 1 →
        exp (θ i q) * d i = γ i 1 - q := fun i q hq hne ↦ by
      rw [exp_log (slitPlane_ne_zero (hs i q hq hne)), neg_mul, div_mul_cancel₀ _ (hd i)]
      ring
    have hne : ∀ i j, i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1, c j t ≠ γ (σ i) 1 := fun i j hij t ht h ↦
      hcd i j hij 1 (right_mem_Icc.2 zero_le_one) t ht ((hc1 i).trans h.symm)
    have hKne : ∀ i, ∀ q ∈ K, q ≠ γ (σ i) 1 := fun i q hq h ↦ hTK _ (h ▸ hq)
    have := log_triangle hK hc (fun i ↦ (hc0 i).symm ▸ (hp i).2) hcd hco
      (fun i ↦ (hc1 i).symm ▸ hTK _) (fun i j k h ↦ hnc i j k (by simpa [hc0] using h))
      (θ := fun i ↦ θ (σ i)) (d := fun i ↦ d (σ i)) (fun i ↦ hd _)
      (fun i j hij t ht ↦ by
        rw [hc1, hex _ _ (Or.inr (hcm j ⟨t, ht, rfl⟩)) (hne i j hij t ht)])
      (fun i j hij ↦ (((hc j).sub continuousOn_const).div_const _).neg.clog fun t ht ↦
        hs _ _ (Or.inr (hcm j ⟨t, ht, rfl⟩)) (hne i j hij t ht))
      (fun i ↦ ((continuousOn_id.sub continuousOn_const).div_const _).neg.clog fun q hq ↦
        hs _ _ (Or.inl hq) (hKne i q hq))
      fun i q hq ↦ by rw [hc1, hex _ _ (Or.inl hq) (hKne i q hq)]
    simpa [hX, hc0, hc1] using this
  have e1 := side γ id hγ (fun i ↦ rfl) (fun i ↦ rfl)
    (fun i j h s hs t ht ↦ (hdisj i j h s hs t ht).1)
    (fun i t ht ↦ (hoff i t ht).1) fun i ↦
      (subset_iUnion (fun j ↦ γ j '' Icc (0 : ℝ) 1) i).trans subset_union_left
  have e2 := side γ' (Equiv.swap 1 2) hγ' (fun i ↦ (hp i).1.symm) hT
    (fun i j h s hs t ht ↦ (hdisj i j h s hs t ht).2) (fun i t ht ↦ (hoff i t ht).2) fun i ↦
      (subset_iUnion (fun j ↦ γ' j '' Icc (0 : ℝ) 1) i).trans subset_union_right
  have hw : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  simp only [Fin.sum_univ_three, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right, hw,
    zero_add, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl] at e1 e2
  have h0 : X = 0 := by linear_combination (e1 + e2) / 2
  have hpos : 0 < X.im := by
    rw [hX, im_sum]
    refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
    rw [log_im]
    exact lt_of_le_of_ne (arg_nonneg_iff.2 (htri i).le) fun h ↦ (htri i).ne'
      (arg_eq_zero_iff.1 h.symm).2
  simp [h0] at hpos

end Canon

end
