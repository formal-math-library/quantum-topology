import Canon.Other.Proofs.Lemmas.Topology.Plane.ConvexCrossCuts
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Straightening arcs that run into the centre of a disc

Two arcs from the centre to the circle are carried to radii, the first one exactly, by a
homeomorphism fixing the centre and the outside of the disc; squaring then turns a half disc into
the disc slit along a radius, with the square root as inverse. Images of segments under a power
map meet in finite sets unless they share their ends on the circle.
-/

noncomputable section

open Set Metric Function Topology
open scoped NNReal

namespace Canon

/-- For `‖c‖ < 1` a homeomorphism of the plane, the identity outside the open unit disc, takes
every radius linearly onto the segment from `c` to the same point of the circle. -/
theorem exists_homeomorph_moveCenter {c : ℂ} (hc : ‖c‖ < 1) :
    ∃ P : ℂ ≃ₜ ℂ, (∀ x, 1 ≤ ‖x‖ → P x = x) ∧
      ∀ q : ℂ, ‖q‖ = 1 → ∀ t ∈ Icc (0 : ℝ) 1, P (t • q) = (1 - t) • c + t • q := by
  set f : ℂ → ℂ := fun y => y + max 0 (1 - ‖y‖) • c
  have hg : ∀ y z : ℂ, |max 0 (1 - ‖y‖) - max 0 (1 - ‖z‖)| ≤ ‖y - z‖ := fun y z =>
    calc |max 0 (1 - ‖y‖) - max 0 (1 - ‖z‖)| ≤ max |0 - 0| |(1 - ‖y‖) - (1 - ‖z‖)| :=
          abs_max_sub_max_le_max _ _ _ _
      _ ≤ ‖y - z‖ := max_le (by simp) (by
          rw [show (1 - ‖y‖) - (1 - ‖z‖) = ‖z‖ - ‖y‖ by ring, abs_sub_comm]
          exact abs_norm_sub_norm_le y z)
  have hf : ApproximatesLinearOn f
      ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) univ ‖c‖₊ := by
    intro y _ z _
    have e : f y - f z - ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (y - z) =
        (max 0 (1 - ‖y‖) - max 0 (1 - ‖z‖)) • c := by
      simp only [f, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply, sub_smul]
      abel
    rw [e, norm_smul, Real.norm_eq_abs, mul_comm, coe_nnnorm]
    exact mul_le_mul_of_nonneg_left (hg y z) (norm_nonneg _)
  refine ⟨hf.toHomeomorph f (.inr ?_), fun x hx => ?_, fun q hq t ht => ?_⟩
  · simpa using (show ‖c‖₊ < 1 from hc)
  · show f x = x
    simp [f, max_eq_left (sub_nonpos.2 hx)]
  · show f (t • q) = _
    simp [f, hq, abs_of_nonneg ht.1, max_eq_right (sub_nonneg.2 ht.2)]
    abel

/-- Of two disjoint arcs from the circle to the centre, the first is carried onto its radius by a
homeomorphism that fixes the centre and the outside of the disc. -/
theorem exists_homeomorph_slit {Γ Δ : ℝ → ℂ} (hΓ : ContinuousOn Γ (Icc 0 1))
    (hΔ : ContinuousOn Δ (Icc 0 1)) (hΓi : InjOn Γ (Icc 0 1)) (hΔi : InjOn Δ (Icc 0 1))
    (hΓ₀ : ‖Γ 0‖ = 1) (hΔ₀ : ‖Δ 0‖ = 1) (hΓ₁ : Γ 1 = 0) (hΔ₁ : Δ 1 = 0)
    (hΓm : MapsTo Γ (Ioo 0 1) (ball 0 1)) (hΔm : MapsTo Δ (Ioo 0 1) (ball 0 1))
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Γ s = Δ t → s = 1 ∧ t = 1) :
    ∃ χ : ℂ ≃ₜ ℂ, (∀ x, 1 ≤ ‖x‖ → χ x = x) ∧ χ 0 = 0 ∧
      χ '' (Γ '' Ioo 0 1) = openSegment ℝ 0 (Γ 0) := by
  classical
  set γ : ℝ → ℂ := fun t => if t ≤ 1 / 2 then Γ (2 * t) else Δ (2 - 2 * t) with hγ
  have hl : ∀ t, t ≤ 1 / 2 → γ t = Γ (2 * t) := fun t ht => if_pos ht
  have hr : ∀ t, 1 / 2 ≤ t → γ t = Δ (2 - 2 * t) := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · rw [hl _ le_rfl]; norm_num [hΓ₁, hΔ₁]
    · exact if_neg ht.not_ge
  have hI : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → t ≤ 1 / 2 → 2 * t ∈ Icc (0 : ℝ) 1 := fun ht h =>
    ⟨by linarith [ht.1], by linarith⟩
  have hJ : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → 1 / 2 ≤ t → 2 - 2 * t ∈ Icc (0 : ℝ) 1 := fun ht h =>
    ⟨by linarith [ht.2], by linarith⟩
  have hmid : γ (1 / 2) = 0 := by rw [hl _ le_rfl]; norm_num [hΓ₁]
  have hcl : ∀ x : ℂ, ‖x‖ = 1 → x ∈ frontier (closedBall (0 : ℂ) 1) := fun x hx => by
    rw [frontier_closedBall _ one_ne_zero]; exact mem_sphere_zero_iff_norm.2 hx
  have hγc : IsConvexCrossCut (closedBall 0 1) γ := by
    refine ⟨?_, fun s hs t ht h => ?_, ?_, ?_, fun t ht => ?_⟩
    · rw [show Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 from
        (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · exact (hΓ.comp (by fun_prop) fun t ht => hI ⟨ht.1, by linarith [ht.2]⟩ ht.2).congr
          fun t ht => hl t ht.2
      · exact (hΔ.comp (by fun_prop) fun t ht => hJ ⟨by linarith [ht.1], ht.2⟩ ht.1).congr
          fun t ht => hr t ht.1
    · rcases le_total s (1 / 2) with hs' | hs' <;> rcases le_total t (1 / 2) with ht' | ht'
      · rw [hl s hs', hl t ht'] at h
        linarith [hΓi (hI hs hs') (hI ht ht') h]
      · rw [hl s hs', hr t ht'] at h
        obtain ⟨a, b⟩ := hd _ (hI hs hs') _ (hJ ht ht') h
        linarith
      · rw [hr s hs', hl t ht'] at h
        obtain ⟨a, b⟩ := hd _ (hI ht ht') _ (hJ hs hs') h.symm
        linarith
      · rw [hr s hs', hr t ht'] at h
        linarith [hΔi (hJ hs hs') (hJ ht ht') h]
    · rw [hl 0 (by norm_num)]; exact hcl _ (by simpa using hΓ₀)
    · rw [hr 1 (by norm_num)]; exact hcl _ (by norm_num [hΔ₀])
    · rw [interior_closedBall _ one_ne_zero]
      rcases lt_trichotomy t (1 / 2) with h | rfl | h
      · rw [hl t h.le]; exact hΓm ⟨by linarith [ht.1], by linarith⟩
      · rw [hmid]; simp
      · rw [hr t h.le]; exact hΔm ⟨by linarith [ht.2], by linarith⟩
  have e₀ : γ 0 = Γ 0 := by rw [hl 0 (by norm_num), mul_zero]
  have e₁ : γ 1 = Δ 0 := by rw [hr 1 (by norm_num)]; norm_num
  have hne : γ 0 ≠ γ 1 := fun h => zero_ne_one
    (hγc.injOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h)
  have hseg : openSegment ℝ (γ 0) (γ 1) ⊆ interior (closedBall (0 : ℂ) 1) :=
    (strictConvex_closedBall ℝ (0 : ℂ) 1).openSegment_subset
      (by rw [e₀]; simp [hΓ₀]) (by rw [e₁]; simp [hΔ₀]) hne
  obtain ⟨χ, hχ, hχγ⟩ := exists_homeomorph_crossCut (convex_closedBall _ _)
    (isCompact_closedBall _ _) ⟨0, by rw [interior_closedBall _ one_ne_zero]; simp⟩ hγc
    (isConvexCrossCut_segmentArc hγc.zero_mem hγc.one_mem hne hseg)
    (by simp [segmentArc]) (by simp [segmentArc])
  set c := segmentArc (γ 0) (γ 1) (1 / 2) with hcdef
  have hc : ‖c‖ < 1 := by
    have h := hseg (segmentArc_image_Ioo (γ 0) (γ 1) ▸ mem_image_of_mem _
      (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num))
    rwa [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at h
  obtain ⟨P, hP, hPr⟩ := exists_homeomorph_moveCenter hc
  have hPc : P 0 = c := by simpa using hPr 1 (by simp) 0 (left_mem_Icc.2 zero_le_one)
  refine ⟨χ.trans P.symm, fun x hx => ?_, ?_, ?_⟩
  · show P.symm (χ x) = x
    rw [hχ x (by rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff]; exact hx.not_gt),
      P.symm_apply_eq, hP x hx]
  · show P.symm (χ 0) = 0
    rw [P.symm_apply_eq, hPc, ← hmid, hχγ _ ⟨by norm_num, by norm_num⟩]
  · show (P.symm ∘ χ) '' (Γ '' Ioo 0 1) = _
    rw [image_image, ← segmentArc_image_Ioo]
    have key : ∀ t ∈ Ioo (0 : ℝ) 1, P.symm (χ (Γ t)) = segmentArc 0 (Γ 0) (1 - t) := by
      intro t ht
      have e : Γ t = γ (t / 2) := by rw [hl _ (by linarith [ht.2])]; congr 1; ring
      rw [e, hχγ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, P.symm_apply_eq,
        show segmentArc 0 (Γ 0) (1 - t) = (1 - t) • Γ 0 by simp [segmentArc],
        hPr _ hΓ₀ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, hcdef]
      simp only [segmentArc, e₀, Complex.real_smul]
      push_cast
      ring
    refine (image_congr key).trans ?_
    rw [← image_image (segmentArc 0 (Γ 0)) (fun t => 1 - t)]
    simp

/-- The square root with values in the upper half plane, its branch cut on the positive axis. -/
def upperSqrt (w : ℂ) : ℂ := Complex.I * (-w) ^ (2⁻¹ : ℂ)

/-- The upper square root is a square root. -/
lemma upperSqrt_sq (w : ℂ) : upperSqrt w ^ 2 = w := by
  rw [upperSqrt, mul_pow, Complex.I_sq, ← Complex.cpow_nat_mul]
  norm_num

@[simp] lemma upperSqrt_zero : upperSqrt 0 = 0 := by simp [upperSqrt]

/-- The upper square root takes the norm to its square root. -/
lemma norm_upperSqrt_sq (w : ℂ) : ‖upperSqrt w‖ ^ 2 = ‖w‖ := by
  rw [← norm_pow, upperSqrt_sq]

/-- Off the non-negative axis the upper square root is in the open upper half plane. -/
lemma upperSqrt_im_pos {w : ℂ} (hw : -w ∈ Complex.slitPlane) : 0 < (upperSqrt w).im := by
  have hne : -w ≠ 0 := Complex.slitPlane_ne_zero hw
  rw [upperSqrt, Complex.I_mul_im, Complex.cpow_def_of_ne_zero hne, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h₁ := Complex.neg_pi_lt_log_im (-w)
  have h₂ : (Complex.log (-w)).im < Real.pi := lt_of_le_of_ne (Complex.log_im_le_pi _) fun e =>
    (Complex.slitPlane_arg_ne_pi hw) (by rwa [Complex.log_im] at e)
  have e : (Complex.log (-w) * (2⁻¹ : ℂ)).im = (Complex.log (-w)).im / 2 := by
    simp [Complex.mul_im, div_eq_mul_inv]
  rw [e]
  constructor <;> linarith

/-- The upper square root is continuous at zero and off the non-negative axis. -/
lemma continuousAt_upperSqrt {w : ℂ} (hw : -w ∈ Complex.slitPlane ∨ w = 0) :
    ContinuousAt upperSqrt w := by
  refine continuousAt_const.mul ?_
  rcases hw with hw | rfl
  · exact (continuousAt_cpow_const hw).comp continuous_neg.continuousAt
  · exact (Complex.continuousAt_cpow_const_of_re_pos (by simp) (by norm_num)).comp
      continuous_neg.continuousAt

/-- The points of the segments `p q` and `p' q'` with the same image under the rotated power maps
are finitely many, when the ends on the circle have different images. -/
theorem finite_powSegment_inter {n : ℕ} {u v p q p' q' : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hn : n = 2 ∨ n = 1 ∧ u = v ∧ 0 < q.im ∧ 0 < q'.im) (hq : ‖q‖ = 1) (hq' : ‖q'‖ = 1)
    (hp' : p' = 0 ∨ ‖p'‖ = 1) (hpq' : p' ≠ q')
    (h₁ : u * q ^ n ≠ v * q' ^ n) (h₂ : ‖p'‖ = 1 → u * q ^ n ≠ v * p' ^ n) :
    ((fun z => u * z ^ n) '' segment ℝ p q ∩ (fun z => v * z ^ n) '' segment ℝ p' q').Finite := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  set μ₀ : ℂ := (u / v) ^ ((n : ℂ)⁻¹) with hμ₀
  have hroot : ∀ z w, u * z ^ n = v * w ^ n → w = μ₀ * z ∨ n = 2 ∧ w = -(μ₀ * z) := by
    intro z w h
    rcases hn with rfl | ⟨rfl, -, -, -⟩
    · have e : μ₀ ^ 2 = u / v := by
        rw [hμ₀, ← Complex.cpow_nat_mul]; norm_num
      have : w ^ 2 = (μ₀ * z) ^ 2 := by
        rw [mul_pow, e]; field_simp; linear_combination -h
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with a | a
      exacts [.inl a, .inr ⟨rfl, a⟩]
    · left
      rw [pow_one, pow_one] at h
      rw [hμ₀]; simp only [Nat.cast_one, inv_one, Complex.cpow_one]
      field_simp
      linear_combination -h
  have hμn : ∀ μ : ℂ, μ = μ₀ ∨ n = 2 ∧ μ = -μ₀ → v * μ ^ n = u := by
    rintro μ (rfl | ⟨rfl, rfl⟩)
    · rw [hμ₀, ← Complex.cpow_nat_mul]
      rcases hn with rfl | ⟨rfl, -⟩ <;> simp <;> field_simp
    · rw [neg_sq, hμ₀, ← Complex.cpow_nat_mul]
      simp; field_simp
  -- on one branch the segments meet at most once
  have branch : ∀ μ : ℂ, μ = μ₀ ∨ n = 2 ∧ μ = -μ₀ →
      (segment ℝ p q ∩ (fun z => μ * z) ⁻¹' segment ℝ p' q').Subsingleton := by
    intro μ hμ z₁ hz₁ z₂ hz₂
    by_contra hne
    have hμv := hμn μ hμ
    have hμ1 : ‖μ‖ = 1 := by
      have h := congrArg norm hμv
      rw [norm_mul, norm_pow, hu, hv, one_mul] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by rcases hn with rfl | ⟨rfl, -⟩ <;> simp)).1
        h
    obtain ⟨t₁, -, e₁⟩ := segment_eq_image ℝ p q ▸ hz₁.1
    obtain ⟨t₂, -, e₂⟩ := segment_eq_image ℝ p q ▸ hz₂.1
    obtain ⟨r₁, -, f₁⟩ := segment_eq_image ℝ p' q' ▸ hz₁.2
    obtain ⟨r₂, -, f₂⟩ := segment_eq_image ℝ p' q' ▸ hz₂.2
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one] at e₁ e₂ f₁ f₂
    have ht : t₁ ≠ t₂ := fun h => hne (by rw [← e₁, ← e₂, h])
    -- the point `μ q` is on the line through `p'` and `q'`
    set r : ℝ := r₁ + (1 - t₁) * (r₂ - r₁) / (t₂ - t₁) with hr
    have hline : μ * q = p' + (r : ℂ) * (q' - p') := by
      have h₁' : μ * (p + t₁ * (q - p)) = p' + r₁ * (q' - p') := by
        linear_combination (μ) * e₁ - f₁
      have h₂' : μ * (p + t₂ * (q - p)) = p' + r₂ * (q' - p') := by
        linear_combination (μ) * e₂ - f₂
      have hd : (t₂ : ℂ) - t₁ ≠ 0 := sub_ne_zero.2 fun h => ht (Complex.ofReal_injective h).symm
      rw [hr]
      push_cast
      field_simp
      linear_combination (↑t₂ - (1 : ℂ)) * h₁' + ((1 : ℂ) - ↑t₁) * h₂'
    -- a line meets the circle only twice
    have hcircle : ∀ a b : ℝ, ‖p' + (a : ℂ) * (q' - p')‖ = 1 → ‖p' + (b : ℂ) * (q' - p')‖ = 1 →
        a ≠ 1 → b ≠ 1 → a = b := by
      intro a b ha hb ha1 hb1
      have key : ∀ x : ℝ, ‖p' + (x : ℂ) * (q' - p')‖ = 1 →
          (x - 1) * ((x + 1) * Complex.normSq (q' - p') +
            2 * (p' * (starRingEnd ℂ) (q' - p')).re) = 0 := by
        intro x hx
        have h0 : Complex.normSq (p' + (x : ℂ) * (q' - p')) = Complex.normSq q' := by
          rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hx, hq']
        simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
          Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.conj_re, Complex.conj_im] at h0 ⊢
        linear_combination h0
      have ka := (mul_eq_zero.1 (key a ha)).resolve_left (sub_ne_zero.2 ha1)
      have kb := (mul_eq_zero.1 (key b hb)).resolve_left (sub_ne_zero.2 hb1)
      have hd : Complex.normSq (q' - p') ≠ 0 :=
        mt Complex.normSq_eq_zero.1 (sub_ne_zero.2 (Ne.symm hpq'))
      exact add_right_cancel (mul_right_cancel₀ hd (by linarith : (a + 1) * _ = (b + 1) * _))
    have hr1 : r ≠ 1 := fun h => h₁ (by
      rw [← hμv, mul_assoc, ← mul_pow, hline, h]; simp)
    have hnr : ‖p' + (r : ℂ) * (q' - p')‖ = 1 := by rw [← hline, norm_mul, hμ1, hq, one_mul]
    rcases hp' with rfl | hp'
    · have hr' := hcircle r (-1) hnr (by simp [hq']) hr1 (by norm_num)
      rw [hr', zero_add, sub_zero] at hline
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at hline
      rcases hn with rfl | ⟨rfl, huv, hi, hi'⟩
      · apply h₁
        rw [← hμv, mul_assoc, ← mul_pow, hline, neg_sq]
      · have : μ = 1 := by
          rw [pow_one, huv] at hμv
          exact mul_left_cancel₀ hv0 (hμv.trans (mul_one v).symm)
        rw [this, one_mul] at hline
        rw [hline, Complex.neg_im] at hi
        linarith
    · have hr' := hcircle r 0 hnr (by simp [hp']) hr1 (by norm_num)
      rw [hr'] at hline
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at hline
      apply h₂ hp'
      rw [← hμv, mul_assoc, ← mul_pow, hline]
  have hfin := ((branch μ₀ (.inl rfl)).finite.union
    (show (segment ℝ p q ∩ (fun z => -μ₀ * z) ⁻¹' segment ℝ p' q' ∩ {_z | n = 2}).Finite from by
      by_cases h : n = 2
      · exact (branch (-μ₀) (.inr ⟨h, rfl⟩)).finite.inter_of_left _
      · simp [h])).image fun z => u * z ^ n
  refine hfin.subset ?_
  rintro _ ⟨⟨z, hz, rfl⟩, w, hw, e⟩
  rcases hroot z w e.symm with rfl | ⟨h, rfl⟩
  · exact mem_image_of_mem _ (.inl ⟨hz, hw⟩)
  · exact mem_image_of_mem _ (.inr ⟨⟨hz, by simpa [neg_mul] using hw⟩, h⟩)

end Canon
