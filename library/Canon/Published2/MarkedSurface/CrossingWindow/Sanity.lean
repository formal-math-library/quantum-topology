import Canon.Lemmas.Links2.MarkedSurface.CrossSquare
import Canon.Published2.MarkedSurface.CrossingWindow
import Canon.MarkedSurface.CurveDiagram.Sanity

/-!
# Tests for `Published2.MarkedSurface.IsCrossingWindow`

* `isCrossing_iff_exists_isCrossingWindow`: the crossings of a diagram are the points over the
  origin of its crossing windows.
* `isCrossing_symm_iff`: a crossing window shows one crossing, over the origin.
* `isResolution_iff_exists_isCrossingWindow`: the two resolutions of a crossing are the diagrams
  that are the two smoothings in a crossing window and agree with the diagram outside of it.
* Examples: the two axes of the plane, with and without marked points in the square; three lines
  through one point; a line; the loop in the shape of the digit eight.
-/

namespace Published2.MarkedSurface.CrossingWindowSanity

open Set Topology
open _root_.MarkedSurface (IsCrossing IsResolution PlanarAt cross smoothing exists_chart_of_forall
  exists_chart_plane planarAt_line_of_cross_chart not_planarAt_line_and_cross
  image_inter_source_eq_iff)

variable {S : Type*} [TopologicalSpace S] {M K : Set S} {e : OpenPartialHomeomorph S ℂ} {p : S}
  {z : ℂ}

/-- The square without its boundary is open. -/
theorem isOpen_square : IsOpen {z : ℂ | |z.re| < 1 ∧ |z.im| < 1} :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

/-- Around every point over the open square a crossing window restricts to a chart in which the
diagram is the cross. -/
theorem exists_chart (h : IsCrossingWindow M K e) (hz : |z.re| < 1 ∧ |z.im| < 1) :
    ∃ e' : OpenPartialHomeomorph S ℂ, e.symm z ∈ e'.source ∧ e' (e.symm z) = z ∧
      e' '' (K ∩ e'.source) = cross ∩ e'.target := by
  have hzt := (h z hz.1.le hz.2.le).1
  obtain ⟨e', h1, h2, h3⟩ := exists_chart_of_forall e (e.map_target hzt) isOpen_square
    (by rwa [e.right_inv hzt]) (Homeomorph.refl ℂ) (K := K) (A := cross) fun x hx hxV => by
      have := (h (e x) hxV.1.le hxV.2.le).2.2
      rwa [e.left_inv hx] at this
  exact ⟨e', h1, h2.trans (e.right_inv hzt), h3⟩

/-- **One crossing.** Among the points over the open square of a crossing window exactly the point
over the origin is a crossing of the diagram. -/
theorem isCrossing_symm_iff (h : IsCrossingWindow M K e) (hz : |z.re| < 1 ∧ |z.im| < 1) :
    IsCrossing M K (e.symm z) ↔ z = 0 := by
  obtain ⟨e', h1, h2, h3⟩ := exists_chart h hz
  constructor
  · intro hc
    by_contra h0
    exact not_planarAt_line_and_cross
      (planarAt_line_of_cross_chart e' h3 h1 hc.1 (by rwa [h2])) hc.2.2
  · rintro rfl
    have h0 := h 0 (by simp) (by simp)
    exact ⟨h0.2.2.2 (Or.inl rfl), h0.2.1, e', h1, h2, h3⟩

/-- **Every crossing has a window.** When the marked points form a closed set, for example a finite
set in a surface, the crossings of a diagram are the points over the origin of its crossing
windows. -/
theorem isCrossing_iff_exists_isCrossingWindow (hM : IsClosed M) :
    IsCrossing M K p ↔ ∃ e, IsCrossingWindow M K e ∧ e.symm 0 = p := by
  constructor
  · intro h
    obtain ⟨K₁, K₂, e, hpe, hp0, hsq, heM, hK, -⟩ := h.exists_isResolution hM
    let φ : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ 2 two_ne_zero
    have hsymm : ∀ z, (e.transHomeomorph φ).symm z = e.symm (2⁻¹ * z) := fun z => rfl
    refine ⟨e.transHomeomorph φ, fun z hx hy => ?_, ?_⟩
    · have hre : (2⁻¹ * z).re = z.re / 2 := by simp [div_eq_inv_mul]
      have him : (2⁻¹ * z).im = z.im / 2 := by simp [div_eq_inv_mul]
      have hz : |(2⁻¹ * z).re| + |(2⁻¹ * z).im| ≤ 1 := by
        rw [hre, him, abs_div, abs_div, abs_two]
        linarith
      have hzt := hsq hz
      rw [hsymm]
      refine ⟨hzt, fun hzM => ?_, ?_⟩
      · have := heM _ ⟨e.map_target hzt, hzM⟩
        rw [e.right_inv hzt] at this
        exact this.not_ge hz
      · rw [(image_inter_source_eq_iff e).1 hK _ (e.map_target hzt), e.right_inv hzt]
        simp [cross]
    · rw [hsymm, mul_zero, ← hp0, e.left_inv hpe]
  · rintro ⟨e, he, rfl⟩
    exact (isCrossing_symm_iff he (by simp)).2 rfl

open CrossSquare in
/-- **The relation.** If the marked points form a closed set, then `K₁` and `K₂` are the two
resolutions of the diagram `K` at its crossing `p` if and only if `K` has a crossing window with `p`
over the origin in which they are the two smoothings of the cross, at half size, while outside of it
they are `K`. -/
theorem isResolution_iff_exists_isCrossingWindow (hM : IsClosed M) {K₁ K₂ : Set S} :
    IsResolution M K p K₁ K₂ ↔ ∃ e, IsCrossingWindow M K e ∧ e.symm 0 = p ∧
      (∀ z : ℂ, |z.re| ≤ 1 → |z.im| ≤ 1 →
        (e.symm z ∈ K₁ ↔ (2 : ℝ) • z ∈ smoothing 1) ∧
          (e.symm z ∈ K₂ ↔ (2 : ℝ) • z ∈ smoothing (-1))) ∧
      ∀ x, (∀ z : ℂ, |z.re| ≤ 1 → |z.im| ≤ 1 → e.symm z ≠ x) →
        (x ∈ K₁ ↔ x ∈ K) ∧ (x ∈ K₂ ↔ x ∈ K) := by
  constructor
  · rintro ⟨e, hpe, hp0, hsq, heM, hK, hK₁, hK₂, h₁, h₂⟩
    rw [image_inter_source_eq_iff] at hK hK₁ hK₂
    -- a slightly larger square without marked points
    obtain ⟨ε, hε, hεV⟩ := exists_size_lt_subset (e.isOpen_inter_preimage_symm hM.isOpen_compl)
      fun z hz => ⟨hsq hz, fun hzM => by
        have := heM _ ⟨e.map_target (hsq hz), hzM⟩
        rw [e.right_inv (hsq hz)] at this
        exact this.not_ge hz⟩
    let δ : ℝ := min (ε / 2) 1
    have hδ : 0 < δ := lt_min (half_pos hε) one_pos
    have hδε : δ ≤ ε / 2 := min_le_left _ _
    have hδ2 : δ ≤ 2 := (min_le_right _ _).trans one_le_two
    have hf := fun z => factor_pos hδ hδ2 (size z)
    -- the chart is stretched, so that the square of the window lies in the larger square
    have hsize : ∀ z : ℂ, 1 / 2 ≤ size z → factor δ (size z) * size z = 1 + δ * (size z - 1 / 2) :=
      fun z hz => factor_mul hz
    have hmem : ∀ z : ℂ, |z.re| ≤ 1 → |z.im| ≤ 1 →
        factor δ (size z) • z ∈ e.target ∩ e.symm ⁻¹' Mᶜ := by
      intro z hx hy
      refine hεV _ ?_
      rw [size_smul (hf z).le]
      have h2 : size z ≤ 2 := by rw [size]; linarith
      rcases le_total (size z) (1 / 2) with h | h
      · rw [factor_of_le h]
        linarith
      · rw [hsize z h]
        nlinarith
    have hle : ∀ z : ℂ, 1 ≤ factor δ (size z) * size z ↔ 1 ≤ 2 * size z := by
      intro z
      rcases le_total (size z) (1 / 2) with h | h
      · rw [factor_of_le h]
      · rw [hsize z h]
        exact iff_of_true (by nlinarith) (by linarith)
    have heq : ∀ z : ℂ, factor δ (size z) * size z = 1 ↔ 2 * size z = 1 := by
      intro z
      rcases le_total (size z) (1 / 2) with h | h
      · rw [factor_of_le h]
      · rw [hsize z h, add_eq_left, mul_eq_zero, or_iff_right hδ.ne']
        constructor <;> intro h' <;> linarith
    refine ⟨e.transHomeomorph (squeeze hδ hδ2).symm, fun z hx hy => ?_, ?_, fun z hx hy => ?_,
      fun x hx => ?_⟩
    · obtain ⟨hz, hzM⟩ := hmem z hx hy
      refine ⟨hz, hzM, (hK _ (e.map_target hz)).trans ?_⟩
      rw [e.right_inv hz, smul_mem_cross_iff (hf z)]
      rfl
    · change e.symm (factor δ (size 0) • 0) = p
      rw [smul_zero, ← hp0, e.left_inv hpe]
    · obtain ⟨hz, -⟩ := hmem z hx hy
      refine ⟨(hK₁ _ (e.map_target hz)).trans ?_, (hK₂ _ (e.map_target hz)).trans ?_⟩ <;>
        rw [e.right_inv hz] <;> exact smul_mem_smoothing_iff (hf z) two_pos (hle z) (heq z)
    · by_cases hxe : x ∈ e.source
      · have hlt : 1 < size (e x) := by
          obtain ⟨z, hz⟩ := (squeeze hδ hδ2).surjective (e x)
          have hz1 : 1 < size z := by
            by_contra h
            have h : |z.re| + |z.im| ≤ 1 := not_lt.1 h
            refine hx z (by linarith [abs_nonneg z.im]) (by linarith [abs_nonneg z.re]) ?_
            change e.symm (squeeze hδ hδ2 z) = x
            rw [hz, e.left_inv hxe]
          rw [← hz]
          change 1 < size (factor δ (size z) • z)
          rw [size_smul (hf z).le, hsize z (by linarith)]
          nlinarith
        rw [hK₁ x hxe, hK₂ x hxe, hK x hxe]
        exact ⟨mem_smoothing_iff_of_lt hlt, mem_smoothing_iff_of_lt hlt⟩
      · exact ⟨⟨fun h => (h₁.subset ⟨h, hxe⟩).1, fun h => (h₁.superset ⟨h, hxe⟩).1⟩,
          fun h => (h₂.subset ⟨h, hxe⟩).1, fun h => (h₂.superset ⟨h, hxe⟩).1⟩
  · rintro ⟨e, he, rfl, hK₁₂, hout⟩
    have htarget : ∀ {z : ℂ}, |z.re| ≤ 1 → |z.im| ≤ 1 → z ∈ e.target := fun hx hy => (he _ hx hy).1
    have h0 : (0 : ℂ) ∈ e.target := htarget (by simp) (by simp)
    -- the open square, in the doubled coordinate
    let V : Set ℂ := {z : ℂ | |z.re| < 1 ∧ |z.im| < 1}
    have hU : IsOpen (e.source ∩ e ⁻¹' V) := e.isOpen_inter_preimage isOpen_square
    let e' := (e.restrOpen _ hU).transHomeomorph (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero)
    have hs : ∀ {x}, x ∈ e'.source ↔ x ∈ e.source ∧ e x ∈ V :=
      ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    have hv : ∀ x, e' x = (2 : ℝ) • e x := fun _ => rfl
    have hK : ∀ x ∈ e'.source, x ∉ M ∧ (x ∈ K ↔ e' x ∈ cross) ∧ (x ∈ K₁ ↔ e' x ∈ smoothing 1) ∧
        (x ∈ K₂ ↔ e' x ∈ smoothing (-1)) := by
      intro x hx
      obtain ⟨hx, hxV⟩ := hs.1 hx
      have h1 := he (e x) hxV.1.le hxV.2.le
      have h2 := hK₁₂ (e x) hxV.1.le hxV.2.le
      rw [e.left_inv hx] at h1 h2
      exact ⟨h1.2.1, h1.2.2.trans (smul_mem_cross_iff two_pos).symm, h2⟩
    have hK' : ∀ x ∉ e'.source, (x ∈ K₁ ↔ x ∈ K) ∧ (x ∈ K₂ ↔ x ∈ K) := by
      intro x hx
      by_cases h : ∃ z : ℂ, |z.re| ≤ 1 ∧ |z.im| ≤ 1 ∧ e.symm z = x
      · obtain ⟨z, h1, h2, rfl⟩ := h
        have hz : 1 ≤ size z := by
          by_contra h
          have h : |z.re| + |z.im| < 1 := not_le.1 h
          refine hx (hs.2 ⟨e.map_target (htarget h1 h2), ?_⟩)
          rw [e.right_inv (htarget h1 h2)]
          exact ⟨by linarith [abs_nonneg z.im], by linarith [abs_nonneg z.re]⟩
        have hz2 : 1 < size ((2 : ℝ) • z) := by
          rw [size_smul zero_le_two]
          linarith
        have hc : (2 : ℝ) • z ∈ cross ↔ e.symm z ∈ K :=
          (smul_mem_cross_iff two_pos).trans (he z h1 h2).2.2.symm
        exact ⟨(hK₁₂ z h1 h2).1.trans ((mem_smoothing_iff_of_lt hz2).trans hc),
          (hK₁₂ z h1 h2).2.trans ((mem_smoothing_iff_of_lt hz2).trans hc)⟩
      · exact hout x fun z h1 h2 h3 => h ⟨z, h1, h2, h3⟩
    have htarget' : ∀ w, size w ≤ 1 → w ∈ e'.target := by
      intro w hw
      have h1 : |w.re| + |w.im| ≤ 1 := hw
      have hV : (2⁻¹ : ℝ) • w ∈ V := by
        constructor
        · rw [Complex.smul_re, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
          linarith [abs_nonneg w.im]
        · rw [Complex.smul_im, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
          linarith [abs_nonneg w.re]
      have ht := htarget hV.1.le hV.2.le
      have h2 := e'.map_source (hs.2 ⟨e.map_target ht, by rwa [e.right_inv ht]⟩)
      rwa [hv, e.right_inv ht, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul] at h2
    refine ⟨e', hs.2 ⟨e.map_target h0, ?_⟩, ?_, htarget', fun x hx => ?_,
      (image_inter_source_eq_iff e').2 fun x hx => (hK x hx).2.1,
      (image_inter_source_eq_iff e').2 fun x hx => (hK x hx).2.2.1,
      (image_inter_source_eq_iff e').2 fun x hx => (hK x hx).2.2.2,
      Set.ext fun x => and_congr_left fun hx => (hK' x hx).1,
      Set.ext fun x => and_congr_left fun hx => (hK' x hx).2⟩
    · rw [e.right_inv h0]
      simp [V]
    · rw [hv, e.right_inv h0, smul_zero]
    · exact absurd hx.2 (hK x hx.1).1

/-! ### Examples -/

/-- **The two axes.** The identity of the plane is a crossing window of the two axes exactly when no
marked point lies in the closed square. -/
theorem isCrossingWindow_refl_iff {M : Set ℂ} :
    IsCrossingWindow M {z | z.re = 0 ∨ z.im = 0} (OpenPartialHomeomorph.refl ℂ) ↔
      ∀ z ∈ M, |z.re| ≤ 1 → 1 < |z.im| := by
  constructor
  · intro h z hz hx
    by_contra hy
    exact (h z hx (not_lt.1 hy)).2.1 hz
  · exact fun h z hx hy => ⟨mem_univ z, fun hz => (h z hz hx).not_ge hy, Iff.rfl⟩

/-- **Three lines.** The identity of the plane is no crossing window of three lines through the
origin. -/
theorem not_isCrossingWindow_three_lines : ¬ IsCrossingWindow ∅
    {z | z.re = 0 ∨ z.im = 0 ∨ z.re = z.im} (OpenPartialHomeomorph.refl ℂ) := by
  intro h
  have := (h (1 + Complex.I) (by simp) (by simp)).2.2.1 (Or.inr (Or.inr (by simp)))
  simp at this

/-- **A line** has no crossing window. -/
theorem not_isCrossingWindow_line (M : Set ℂ) (e : OpenPartialHomeomorph ℂ ℂ) :
    ¬ IsCrossingWindow M {z : ℂ | z.im = 0} e := by
  intro h
  obtain ⟨h0, -, hc⟩ := (isCrossing_symm_iff h (z := 0) (by simp)).2 rfl
  refine not_planarAt_line_and_cross (exists_chart_plane isOpen_univ (mem_univ _)
    (Homeomorph.addRight (-e.symm 0)) (add_neg_cancel _) fun z _ => ?_) hc
  change z.im = 0 ↔ (z + -e.symm 0).im = 0
  rw [Complex.add_im, Complex.neg_im, show (e.symm 0).im = 0 from h0, neg_zero, add_zero]

/-- **The digit eight.** The loop `t ↦ sin 2πt + i sin 4πt` in the plane has a crossing window over
the origin, where it crosses itself, and over no other point. -/
theorem exists_isCrossingWindow_eight_iff {p : ℂ} :
    (∃ e, IsCrossingWindow (∅ : Set ℂ) (range fun t : ℝ =>
      (Real.sin (2 * Real.pi * t) : ℂ) + (Real.sin (2 * (2 * Real.pi * t)) : ℂ) * Complex.I) e ∧
        e.symm 0 = p) ↔ p = 0 := by
  rw [← isCrossing_iff_exists_isCrossingWindow isClosed_empty]
  exact _root_.MarkedSurface.isCrossing_eightCurve_iff p

end Published2.MarkedSurface.CrossingWindowSanity
