import Canon.Other.Proofs.Lemmas.Topology.Plane.ConvexCrossCuts

/-!
# Innermost chords of the disc

The chord from `a` to `b` cuts off the cap `lineHeight a b ≤ 0` of the closed unit disc, whose arc
runs anticlockwise from `a` to `b`. If one of finitely many disjoint chords cuts off a cap without
points of a given subset of the circle, then one of them cuts off such a cap that no other chord
meets.

## Main results

* `Canon.exists_innermost_chord`
* `Canon.exists_capPath`
-/

noncomputable section

open Set Metric Complex
open scoped Real ComplexConjugate

namespace Canon

/-- A point of the closed disc on the line of a chord lies on the chord. -/
lemma mem_segment_of_lineHeight_eq_zero {a b z : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hne : a ≠ b)
    (hz : ‖z‖ ≤ 1) (h : lineHeight a b z = 0) : z ∈ segment ℝ a b := by
  have hsq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := fun w =>
    (normSq_eq_norm_sq w).symm.trans (normSq_apply w)
  have he := eq_segmentArc_of_lineHeight_eq_zero hne h
  set t := ((z - a) / (b - a)).re
  have hzr : z.re = (1 - t) * a.re + t * b.re := by rw [he]; simp [segmentArc]
  have hzi : z.im = (1 - t) * a.im + t * b.im := by rw [he]; simp [segmentArc]
  have e : ‖z‖ ^ 2 = (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 - t * (1 - t) * ‖b - a‖ ^ 2 := by
    simp only [hsq, sub_re, sub_im, hzr, hzi]
    ring
  rw [ha, hb] at e
  have hd : 0 < ‖b - a‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
    positivity
  have ht : 0 ≤ t * (1 - t) := by nlinarith [pow_le_one₀ (n := 2) (norm_nonneg z) hz]
  rw [segment_eq_image]
  exact ⟨t, ⟨by nlinarith, by nlinarith⟩, he.symm⟩

/-- A segment of the closed disc that misses a chord does not cross its line. -/
lemma mul_lineHeight_pos_of_disjoint {a b p q : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hne : a ≠ b)
    (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (hd : Disjoint (segment ℝ p q) (segment ℝ a b)) :
    0 < lineHeight a b p * lineHeight a b q := by
  set c := fun t : ℝ => (1 - t) • p + t • q with hc
  have hne0 : ∀ t ∈ Icc (0 : ℝ) 1, lineHeight a b (c t) ≠ 0 := fun t ht e => by
    refine disjoint_left.1 hd ((segment_eq_image ℝ p q).symm ▸ mem_image_of_mem c ht)
      (mem_segment_of_lineHeight_eq_zero ha hb hne ?_ e)
    exact mem_closedBall_zero_iff.1 ((convex_closedBall (0 : ℂ) 1).segment_subset
      (mem_closedBall_zero_iff.2 hp) (mem_closedBall_zero_iff.2 hq)
      ((segment_eq_image ℝ p q).symm ▸ mem_image_of_mem c ht))
  by_contra hle
  push Not at hle
  have h0 : lineHeight a b p ≠ 0 := by simpa [hc] using hne0 0 (left_mem_Icc.2 zero_le_one)
  set t := lineHeight a b p / (lineHeight a b p - lineHeight a b q)
  have hden : lineHeight a b p - lineHeight a b q ≠ 0 := fun e => by
    rw [← sub_eq_zero.1 e] at hle
    exact not_le.2 (mul_self_pos.2 h0) hle
  refine hne0 t ⟨?_, ?_⟩ ?_
  · rcases lt_or_gt_of_ne h0 with h | h
    · exact div_nonneg_of_nonpos h.le (by nlinarith)
    · exact div_nonneg h.le (by nlinarith)
  · rcases lt_or_gt_of_ne h0 with h | h
    · rw [div_le_one_of_neg (lt_of_le_of_ne (by nlinarith) hden)]; nlinarith
    · rw [div_le_one (lt_of_le_of_ne (by nlinarith) hden.symm)]; nlinarith
  · rw [hc, lineHeight_combo]
    simp only [t]
    field_simp
    ring

/-- If one of finitely many disjoint chords of the disc cuts off a cap without points of `M`,
then one of them cuts off such a cap that no other chord meets. -/
theorem exists_innermost_chord {ι : Type*} [Finite ι] {M : Set ℂ} {a : ι → Bool → ℂ}
    (ha : ∀ i c, ‖a i c‖ = 1) (hM : ∀ p ∈ M, ‖p‖ ≤ 1) (hne : ∀ i, a i false ≠ a i true)
    (hd : Pairwise fun i j =>
      Disjoint (segment ℝ (a i false) (a i true)) (segment ℝ (a j false) (a j true)))
    (hfree : ∃ i c, ∀ p ∈ M, 0 < lineHeight (a i c) (a i !c) p) :
    ∃ i c, (∀ p ∈ M, 0 < lineHeight (a i c) (a i !c) p) ∧
      ∀ j, j ≠ i → ∀ z ∈ segment ℝ (a j false) (a j true), 0 < lineHeight (a i c) (a i !c) z := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hne' : ∀ i c, a i c ≠ a i !c := fun i c => by
    cases c
    exacts [hne i, (hne i).symm]
  have hseg : ∀ i c, segment ℝ (a i c) (a i !c) = segment ℝ (a i false) (a i true) := fun i c => by
    cases c
    exacts [rfl, segment_symm ℝ _ _]
  let N : ι × Bool → ℕ := fun k =>
    (Finset.univ.filter fun e : ι × Bool => lineHeight (a k.1 k.2) (a k.1 !k.2)
      (a e.1 e.2) ≤ 0).card
  obtain ⟨i₀, c₀, h₀⟩ := hfree
  obtain ⟨⟨i, c⟩, hic, hmin⟩ := (Finset.univ.filter fun k : ι × Bool =>
    ∀ p ∈ M, 0 < lineHeight (a k.1 k.2) (a k.1 !k.2) p).exists_min_image N
      ⟨(i₀, c₀), by simpa using h₀⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hic hmin
  refine ⟨i, c, hic, fun j hj => ?_⟩
  set x := a i c
  set y := a i !c
  have hxy : segment ℝ x y = segment ℝ (a i false) (a i true) := hseg i c
  have hdij : 0 < lineHeight x y (a j false) * lineHeight x y (a j true) :=
    mul_lineHeight_pos_of_disjoint (ha i c) (ha i !c) (hne' i c) (ha j false).le
    (ha j true).le (hxy.symm ▸ hd hj)
  suffices hpos : 0 < lineHeight x y (a j false) by
    have hpos' : 0 < lineHeight x y (a j true) := (pos_iff_pos_of_mul_pos hdij).1 hpos
    rintro _ ⟨u, v, hu, hv, huv, rfl⟩
    rw [show u = 1 - v by linarith, lineHeight_combo]
    rcases hv.eq_or_lt with rfl | hv
    · simpa using hpos
    · nlinarith
  by_contra hle
  -- the cap of `j` towards `x` lies in that of `i`
  obtain ⟨d, hdx⟩ : ∃ d, 0 < lineHeight (a j d) (a j !d) x := by
    have hx := mul_lineHeight_pos_of_disjoint (ha j false) (ha j true) (hne j) (ha i c).le
      (ha i c).le (p := x) (q := x) (by
        rw [segment_same, disjoint_singleton_left]
        exact fun h => disjoint_left.1 (hd hj) h (hxy ▸ left_mem_segment ℝ x y))
    rcases lt_or_gt_of_ne (show lineHeight (a j false) (a j true) x ≠ 0 by
        intro e; simp [e] at hx) with h | h
    · refine ⟨true, ?_⟩
      have : lineHeight (a j true) (a j false) x = -lineHeight (a j false) (a j true) x := by
        simp [lineHeight, mul_im]; ring
      simpa [this] using h
    · exact ⟨false, h⟩
  have hneg : ∀ z ∈ segment ℝ (a j d) (a j !d), lineHeight x y z < 0 := by
    have h1 : lineHeight x y (a j false) < 0 :=
      lt_of_le_of_ne (not_lt.1 hle) fun e => by simp [e] at hdij
    have h2 : lineHeight x y (a j true) < 0 := by nlinarith
    rw [hseg]
    rintro _ ⟨u, v, hu, hv, huv, rfl⟩
    rw [show u = 1 - v by linarith, lineHeight_combo]
    rcases hv.eq_or_lt with rfl | hv
    · simpa using h1
    · nlinarith
  have key : ∀ z : ℂ, ‖z‖ ≤ 1 → 0 < lineHeight x y z → 0 < lineHeight (a j d) (a j !d) z :=
    fun z hz hpz => by
      refine (pos_iff_pos_of_mul_pos (mul_lineHeight_pos_of_disjoint (ha j d) (ha j !d) (hne' j d)
        (ha i c).le hz (disjoint_left.2 ?_))).1 hdx
      rintro _ ⟨u, v, hu, hv, huv, rfl⟩ hmem
      have := hneg _ hmem
      rw [show u = 1 - v by linarith, lineHeight_combo, show lineHeight x y x = 0 by
        simp [lineHeight]] at this
      nlinarith
  refine absurd (hmin (j, d) fun p hp => key p (hM p hp) (hic p hp))
    (not_le.2 (Finset.card_lt_card ?_))
  refine (Finset.ssubset_iff_of_subset fun e he => ?_).2 ⟨(i, c), ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact not_lt.1 fun h => absurd (key _ (ha e.1 e.2).le h) (not_lt.2 he)
  · simp [lineHeight]
  · simpa using hdx

/-- The arc of the circle that bounds the cap cut off by a chord. -/
theorem exists_capPath {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hne : a ≠ b) :
    ∃ c : ℝ → ℂ, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ‖c t‖ = 1 ∧ lineHeight a b (c t) ≤ 0 := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  obtain ⟨θ, hθ, hb'⟩ : ∃ θ ∈ Ioo (0 : ℝ) (2 * π), b = a * exp (θ * I) := by
    have h1 : ‖b / a‖ = 1 := by simp [ha, hb]
    have e : exp (arg (b / a) * I) = b / a := by
      conv_rhs => rw [← norm_mul_exp_arg_mul_I (b / a), h1, ofReal_one, one_mul]
    have h0 : arg (b / a) ≠ 0 := fun h => hne <| by
      rw [h] at e
      simp only [ofReal_zero, zero_mul, exp_zero] at e
      rwa [eq_comm, div_eq_one_iff_eq ha0, eq_comm] at e
    rcases lt_or_gt_of_ne h0 with h | h
    · refine ⟨arg (b / a) + 2 * π, ⟨?_, by linarith⟩, ?_⟩
      · linarith [neg_pi_lt_arg (b / a), Real.pi_pos]
      · rw [ofReal_add, add_mul, exp_add, e]
        push_cast
        rw [exp_two_pi_mul_I, mul_one, mul_div_cancel₀ _ ha0]
    · exact ⟨arg (b / a), ⟨h, by linarith [arg_le_pi (b / a), Real.pi_pos]⟩,
        by rw [e, mul_div_cancel₀ _ ha0]⟩
  refine ⟨fun t => a * exp ((t * θ : ℝ) * I), by fun_prop, by simp, by simp [hb'],
    fun t ht => ⟨by rw [norm_mul, norm_exp_ofReal_mul_I, ha, one_mul], ?_⟩⟩
  have hn : a.re * a.re + a.im * a.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, ha, one_pow]
  set φ := t * θ
  have e : lineHeight a b (a * exp (φ * I)) = Real.sin (φ - θ) - Real.sin φ + Real.sin θ := by
    rw [hb']
    simp only [lineHeight, mul_im, mul_re, sub_re, sub_im, conj_re, conj_im,
      exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.sin_sub]
    linear_combination (Real.sin φ * Real.cos θ - Real.cos φ * Real.sin θ - Real.sin φ +
      Real.sin θ) * hn
  have key : Real.sin (φ - θ) - Real.sin φ + Real.sin θ =
      -4 * (Real.sin (φ / 2) * Real.sin (θ / 2) * Real.sin ((θ - φ) / 2)) := by
    obtain ⟨P, hP⟩ : ∃ P, φ = 2 * P := ⟨φ / 2, by ring⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, θ = 2 * Q := ⟨θ / 2, by ring⟩
    rw [hP, hQ, show 2 * P / 2 = P by ring, show 2 * Q / 2 = Q by ring,
      show (2 * Q - 2 * P) / 2 = Q - P by ring, Real.sin_sub, Real.sin_sub, Real.sin_two_mul,
      Real.sin_two_mul, Real.cos_two_mul', Real.cos_two_mul']
    linear_combination (-(2 * Real.sin Q * Real.cos Q)) * Real.sin_sq_add_cos_sq P +
      (2 * Real.sin P * Real.cos P) * Real.sin_sq_add_cos_sq Q
  have hφ : φ ∈ Icc 0 θ := ⟨by nlinarith [ht.1, hθ.1], by nlinarith [ht.2, hθ.1]⟩
  have s1 := Real.sin_nonneg_of_mem_Icc (x := φ / 2) ⟨by linarith [hφ.1], by linarith [hφ.2, hθ.2]⟩
  have s2 := Real.sin_nonneg_of_mem_Icc (x := θ / 2) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have s3 := Real.sin_nonneg_of_mem_Icc (x := (θ - φ) / 2)
    ⟨by linarith [hφ.2], by linarith [hφ.1, hθ.2]⟩
  rw [e, key]
  nlinarith [mul_nonneg (mul_nonneg s1 s2) s3]

end Canon

end
