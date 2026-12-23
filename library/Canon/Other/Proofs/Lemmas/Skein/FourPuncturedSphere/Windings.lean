import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.Cuts
import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.CornerLoops

/-!
# Windings of the curves of the four-punctured sphere

The axes, the diagonals and the loops around the corners of the pillowcase, and the ellipses and
circles of the marked half plane, with the punctures about which they wind and the rays that they
avoid.

## Main results

* `Canon.Skein.FourPuncturedSphere.winds_ellipsePoint`
* `Canon.Skein.FourPuncturedSphere.winds_diagonalLine`
* `Canon.Skein.FourPuncturedSphere.winds_cornerCurve_first`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Function

namespace Canon.Skein.FourPuncturedSphere

open Canon.QuantumCommutation Canon.Skein.Torus

/-- A periodic loop winds also if the positive arc comes first. -/
lemma winds_of_crossing' {f : ℝ × ℝ → ℂ} {c : ℝ → ℝ × ℝ} (hc : Periodic c 1)
    (hf : ∀ t, f (c t) ≠ 0) {a b : ℝ} (hab : a < b) (hba : b < a + 1)
    (hsign : (f (c a)).im * (f (c b)).im < 0)
    (hpos : ∀ t ∈ Icc a b, (f (c t)).im = 0 → 0 < (f (c t)).re)
    (hneg : ∀ t ∈ Icc b (a + 1), (f (c t)).im = 0 → (f (c t)).re < 0) : Winds f c := by
  refine winds_of_crossing hf hba (by linarith) ?_ hneg fun t ht => ?_
  · rw [hc a, mul_comm]; exact hsign
  · rw [← sub_add_cancel t 1, hc]
    exact hpos _ ⟨by linarith [ht.1], by linarith [ht.2]⟩

section ellipse

variable {O U V : ℝ × ℝ}

/-- An ellipse with a vertical second semi-diameter winds about the puncture inside it. -/
theorem winds_ellipsePoint (i : Fin 3) (hm : ∀ t, ellipsePoint O U V t ∈ markedPlane) (hV : V.1 = 0)
    (hV2 : 0 < V.2) (h₀ : (puncture i).1 < O.1 + U.1) (h₁ : O.1 - U.1 < (puncture i).1)
    (h : (O.2 - (puncture i).2 + U.2 * (((puncture i).1 - O.1) / U.1)) ^ 2 <
      V.2 ^ 2 * (1 - (((puncture i).1 - O.1) / U.1) ^ 2)) :
    Winds (offset i) (ellipsePoint O U V) := by
  have hU : 0 < U.1 := by linarith
  set c₀ := ((puncture i).1 - O.1) / U.1 with hc₀
  set K := O.2 - (puncture i).2 + U.2 * c₀
  have key : ∀ t, (offset i (ellipsePoint O U V t)).im = 0 →
      (offset i (ellipsePoint O U V t)).re = K + V.2 * sin (2 * π * t) ∧
        K ^ 2 < (V.2 * sin (2 * π * t)) ^ 2 := fun t e => by
    have hc : cos (2 * π * t) = c₀ := by
      simp [offset_im, ellipsePoint, hV] at e
      rw [hc₀, eq_div_iff hU.ne']
      linarith
    refine ⟨?_, ?_⟩
    · simp [offset_re, ellipsePoint, K, hc]; ring
    · rw [mul_pow, sin_sq, hc]; exact h
  refine winds_of_crossing (fun t e => (mem_markedPlane.1 (hm t)).2 i
    ((sees_offset i _ (mem_markedPlane.1 (hm t)).1).2 e)) (a := 1 / 2) (b := 1) (by norm_num)
    (by norm_num) ?_ (fun t ht e => ?_) fun t ht e => ?_
  · simp [offset_im, ellipsePoint, show 2 * π * (2 : ℝ)⁻¹ = π by ring]
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  · obtain ⟨hre, hlt⟩ := key t e
    have hs : sin (2 * π * t) ≤ 0 := by
      rw [← sin_sub_two_pi]
      exact sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [pi_pos, ht.2])
        (by nlinarith [pi_pos, ht.1])
    rw [← neg_sq (V.2 * _)] at hlt
    rw [hre]
    linarith [(abs_lt.1 (abs_lt_of_sq_lt_sq hlt (by nlinarith))).2]
  · obtain ⟨hre, hlt⟩ := key t e
    have hs : 0 ≤ sin (2 * π * t) := by
      rw [← sin_sub_two_pi]
      exact sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos, ht.1])
        (by nlinarith [pi_pos, ht.2])
    rw [hre]
    linarith [(abs_lt.1 (abs_lt_of_sq_lt_sq hlt (by positivity))).1]

end ellipse

lemma levelCoord_fst (p : ℝ × ℝ) : (levelCoord p).1 = (p.1 + p.2) / 2 := rfl

lemma levelCoord_snd (p : ℝ × ℝ) : (levelCoord p).2 =
    log (3 / 7) * (levelCoord p).1 ^ 2 - log (2 / 7 * (p.1 - p.2 + 3 / 2)) := rfl

/-- A small circle winds about its centre in the level coordinates. -/
theorem winds_holeLoop (i : Fin 3) :
    Winds (levelOffset i) fun t => (holeLoop i t : ℝ × ℝ) := by
  set q := fun t => (holeLoop i t : ℝ × ℝ) with hq
  have hval : ∀ t, q t = ((puncture i).1 + cos (2 * π * t) / 10,
      (puncture i).2 + sin (2 * π * t) / 10) := fun t => by
    show ellipsePoint (puncture i) (1 / 10, 0) (0, 1 / 10) t = _
    simp [ellipsePoint, Prod.ext_iff]; constructor <;> ring
  have hre : ∀ t, (levelOffset i (q t)).re = (cos (2 * π * t) + sin (2 * π * t)) / 20 := fun t => by
    have h := congrArg Prod.fst (levelCoord_puncture i)
    simp only [levelCoord_fst] at h
    rw [levelOffset_re, levelCoord_fst, hval, ← h]
    ring
  have him : ∀ t, cos (2 * π * t) + sin (2 * π * t) = 0 → (levelOffset i (q t)).im =
      log (2 / 7 * ((puncture i).1 - (puncture i).2 + 3 / 2)) -
        log (2 / 7 * ((puncture i).1 - (puncture i).2 + cos (2 * π * t) / 5 + 3 / 2)) := fun t h =>
            by
    have e : (levelCoord (q t)).1 = (levelCoord (puncture i)).1 := by
      rw [levelCoord_fst, levelCoord_fst, hval]; linear_combination h / 20
    have h0 := congrArg Prod.snd (levelCoord_puncture i)
    rw [levelCoord_snd] at h0
    rw [levelOffset_im, levelCoord_snd, e, hval]
    simp only at h0 ⊢
    rw [show (puncture i).1 + cos (2 * π * t) / 10 - ((puncture i).2 + sin (2 * π * t) / 10) =
      (puncture i).1 - (puncture i).2 + cos (2 * π * t) / 5 by linear_combination -h / 10]
    linarith
  have hA : 0 ≤ (puncture i).1 - (puncture i).2 := by fin_cases i <;> norm_num [puncture]
  have e₁ : 2 * π * (3 / 8) = π - π / 4 := by ring
  have e₂ : 2 * π * (7 / 8) = 2 * π - π / 4 := by ring
  have nz : ∀ t, (levelOffset i (q t)).im = 0 → cos (2 * π * t) + sin (2 * π * t) ≠ 0 := fun t e h
      => by
    rw [him t h, sub_eq_zero] at e
    have := log_injOn_pos (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by
      linarith [neg_one_le_cos (2 * π * t)])) e
    have hc : cos (2 * π * t) = 0 := by linarith
    have hs : sin (2 * π * t) = 0 := by linarith
    simpa [hc, hs] using sin_sq_add_cos_sq (2 * π * t)
  refine winds_of_crossing (fun t e => (mem_markedPlane.1 (holeLoop i t).2).2 i
    ((sees_levelOffset i _ (mem_markedPlane.1 (holeLoop i t).2).1).2 e)) (a := 3 / 8) (b := 7 / 8)
    (by norm_num) (by norm_num) ?_ (fun t ht e => ?_) fun t ht e => ?_
  · rw [him _ (by rw [e₁, cos_pi_sub, sin_pi_sub, cos_pi_div_four, sin_pi_div_four]; ring),
      him _ (by rw [e₂, cos_two_pi_sub, sin_two_pi_sub, cos_pi_div_four, sin_pi_div_four]; ring),
      e₁, e₂, cos_pi_sub, cos_two_pi_sub, cos_pi_div_four]
    have := Real.sqrt_pos.2 (two_pos (α := ℝ))
    have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 4 by norm_num)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le] at this
    refine mul_neg_of_pos_of_neg (sub_pos.2 (log_lt_log (by linarith) (by linarith)))
      (sub_neg.2 (log_lt_log (by linarith) (by linarith)))
  · have : cos (2 * π * t - π / 4) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le
      (by nlinarith [pi_pos, ht.1]) (by nlinarith [pi_pos, ht.2])
    rw [cos_sub, cos_pi_div_four, sin_pi_div_four, ← add_mul] at this
    have h := nonpos_of_mul_nonpos_left this (by positivity)
    rw [hre]
    linarith [lt_of_le_of_ne h (nz t e)]
  · have : 0 ≤ cos (2 * π * t - π / 4) := by
      rw [← cos_sub_two_pi]
      exact cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith [pi_pos, ht.1])
        (by nlinarith [pi_pos, ht.2])
    rw [cos_sub, cos_pi_div_four, sin_pi_div_four, ← add_mul] at this
    have h := nonneg_of_mul_nonneg_left this (by positivity)
    rw [hre]
    linarith [lt_of_le_of_ne h (nz t e).symm]

/-- The small circles lie near their centres in the level coordinates. -/
lemma abs_levelCoord_holeLoop (i : Fin 3) (t : ℝ) :
    |(levelCoord (holeLoop i t)).1 - ((i : ℝ) - 1)| < 1 / 2 := by
  have h := congrArg Prod.fst (levelCoord_puncture i)
  simp only [levelCoord_fst] at h
  have e : (holeLoop i t : ℝ × ℝ) = ellipsePoint (puncture i) (1 / 10, 0) (0, 1 / 10) t := rfl
  rw [levelCoord_fst, e, ← h, abs_lt]
  simp [ellipsePoint]
  constructor <;> linarith [neg_one_le_cos (2 * π * t), cos_le_one (2 * π * t),
    neg_one_le_sin (2 * π * t), sin_le_one (2 * π * t)]

lemma levelCoord_outerLoop (t : ℝ) : levelCoord (outerLoop t) =
    (2 * cos (2 * π * t),
      log (3 / 7) * (2 * cos (2 * π * t)) ^ 2 - 4 * sin (2 * π * t)) := by
  show levelCoord (halfPlanePoint (ellipsePoint 0 (4, 0) (0, 4) t)) = _
  simp [levelCoord, halfPlaneCoord_point, ellipsePoint]
  constructor <;> ring

lemma abs_log_three_sevenths : |log (3 / 7)| < 1 := by
  rw [abs_of_neg (log_neg (by norm_num) (by norm_num)), neg_lt, lt_log_iff_exp_lt (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (zero_le_one (α := ℝ)) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [exp_neg, inv_lt_comm₀ (exp_pos 1) (by norm_num)]
  linarith

/-- On the outer loop, where it is level it is far from the middle. -/
lemma outerLoop_facts (t : ℝ) :
    1 / 4 < cos (2 * π * t) ^ 2 ∨
      1 / 2 < |log (3 / 7) * (2 * cos (2 * π * t)) ^ 2 - 4 * sin (2 * π * t)| := by
  refine or_iff_not_imp_left.2 fun h => ?_
  rw [not_lt] at h
  obtain ⟨hl₁, hl₂⟩ := abs_lt.1 abs_log_three_sevenths
  have hsc := sin_sq_add_cos_sq (2 * π * t)
  rw [lt_abs]
  rcases le_or_gt 0 (sin (2 * π * t)) with hs | hs
  · right
    have : 4 / 5 ≤ sin (2 * π * t) := by nlinarith
    nlinarith [sq_nonneg (cos (2 * π * t))]
  · left
    have : sin (2 * π * t) ≤ -(4 / 5) := by nlinarith
    nlinarith [sq_nonneg (cos (2 * π * t))]

lemma pillow_curve_level {V : ℝ → ℝ × ℝ} (h : IsPillowPath V) (t : ℝ) :
    levelCoord (isPillowMap_pillowMap.curve h t : ℝ × ℝ) = stereo (V t) := by
  show levelCoord (pillowMap (V t) : ℝ × ℝ) = _
  rw [coe_pillowMap (h.mem t), levelCoord_point]

lemma sqrt_two_bounds : 7 / 5 < √2 ∧ √2 < 3 / 2 :=
  ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

lemma pillowNorm_of_mul_eq_zero {v : ℝ × ℝ} (h : pillowX v * pillowY v = 0) :
    pillowNorm v = √2 := by
  rw [pillowNorm, mul_assoc, ← mul_pow, h]; simp

section pillow

variable {V : ℝ → ℝ × ℝ} (h : IsPillowPath V)
include h

lemma curve_level_snd (t : ℝ) : (levelCoord (isPillowMap_pillowMap.curve h t : ℝ × ℝ)).2 = 0 ↔
    pillowW (V t) = 0 := by
  rw [pillow_curve_level]
  simp [stereo, (pillowDen_pos (h.mem t)).ne']

/-- A pillow curve winds about a puncture if between its sign changes its crossings of the level
line are on alternating sides of it. -/
lemma winds_curve (i : Fin 3) {a b : ℝ} (hab : a < b) (hba : b < a + 1)
    (hsign : pillowW (V a) * pillowW (V b) < 0)
    (hneg : ∀ t ∈ Icc a b, pillowW (V t) = 0 → (stereo (V t)).1 < (i : ℝ) - 1)
    (hpos : ∀ t ∈ Icc b (a + 1), pillowW (V t) = 0 → (i : ℝ) - 1 < (stereo (V t)).1) :
    Winds (levelOffset i) fun t => (isPillowMap_pillowMap.curve h t : ℝ × ℝ) := by
  refine winds_of_crossing (fun t e => (mem_markedPlane.1 (isPillowMap_pillowMap.curve h t).2).2 i
    ((sees_levelOffset i _ (mem_markedPlane.1 (isPillowMap_pillowMap.curve h t).2).1).2 e)) hab hba
    ?_ (fun t ht e => ?_) fun t ht e => ?_
  · simp only [levelOffset_im, pillow_curve_level, stereo]
    have := pillowDen_pos (h.mem a)
    have := pillowDen_pos (h.mem b)
    rw [div_mul_div_comm, div_neg_iff]
    refine .inr ⟨?_, by positivity⟩
    nlinarith [Real.mul_self_sqrt (zero_le_two (α := ℝ))]
  · rw [levelOffset_re, pillow_curve_level, sub_neg]
    exact hneg t ht ((curve_level_snd h t).1 (by rwa [levelOffset_im] at e))
  · rw [levelOffset_re, pillow_curve_level, sub_pos]
    exact hpos t ht ((curve_level_snd h t).1 (by rwa [levelOffset_im] at e))

/-- A pillow curve seen from the edge of the half plane. -/
lemma winds_curve_edge {e : ℝ} {a b : ℝ} (hab : a < b) (hba : b < a + 1)
    (hf : ∀ t, edgeOffset e (isPillowMap_pillowMap.curve h t : ℝ × ℝ) ≠ 0)
    (hsign : pillowW (V a) * pillowW (V b) < 0)
    (hneg : ∀ t ∈ Icc a b, pillowW (V t) = 0 → (stereo (V t)).1⁻¹ + e < 0)
    (hpos : ∀ t ∈ Icc b (a + 1), pillowW (V t) = 0 → 0 < (stereo (V t)).1⁻¹ + e) :
    Winds (edgeOffset e) fun t => (isPillowMap_pillowMap.curve h t : ℝ × ℝ) := by
  have hn : ∀ t, 0 < (stereo (V t)).1 ^ 2 + (stereo (V t)).2 ^ 2 := fun t => by
    have := sq_add_sq_ne_zero (levelCoord_ne_zero (isPillowMap_pillowMap.curve h t).2)
    rw [pillow_curve_level] at this
    exact lt_of_le_of_ne (by positivity) this.symm
  have zero : ∀ t, (edgeOffset e (isPillowMap_pillowMap.curve h t : ℝ × ℝ)).im = 0 →
      pillowW (V t) = 0 ∧ (edgeOffset e (isPillowMap_pillowMap.curve h t : ℝ × ℝ)).re =
        (stereo (V t)).1⁻¹ + e := fun t he => by
    rw [edgeOffset_im, invert, div_eq_zero_iff, pillow_curve_level, or_iff_left (hn t).ne'] at he
    refine ⟨(curve_level_snd h t).1 (by rwa [pillow_curve_level]), ?_⟩
    rw [edgeOffset_re, invert, pillow_curve_level, he]
    rcases eq_or_ne (stereo (V t)).1 0 with h0 | h0
    · simp [h0]
    · field_simp; ring
  refine winds_of_crossing hf hab hba ?_ (fun t ht he => ?_) fun t ht he => ?_
  · simp only [edgeOffset_im, invert, pillow_curve_level]
    have := pillowDen_pos (h.mem a)
    have := pillowDen_pos (h.mem b)
    rw [div_mul_div_comm, div_neg_iff]
    refine .inr ⟨?_, mul_pos (hn a) (hn b)⟩
    simp only [stereo]
    rw [div_mul_div_comm, div_neg_iff]
    exact .inr ⟨by nlinarith [Real.mul_self_sqrt (zero_le_two (α := ℝ))], by positivity⟩
  · rw [(zero t he).2]; exact hneg t ht (zero t he).1
  · rw [(zero t he).2]; exact hpos t ht (zero t he).1

end pillow

lemma sin_nonpos_of_mem {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) : sin (2 * π * t) ≤ 0 := by
  rw [← sin_sub_two_pi]
  exact sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [pi_pos, ht.2])
    (by nlinarith [pi_pos, ht.1])

lemma sin_nonneg_of_mem {t : ℝ} (ht : t ∈ Icc (1 : ℝ) (3 / 2)) : 0 ≤ sin (2 * π * t) := by
  rw [← sin_sub_two_pi]
  exact sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos, ht.1]) (by nlinarith [pi_pos, ht.2])

lemma crossLine_values (t : ℝ) : pillowX (linePath (0, 0) 0 1 t) = 0 ∧
    pillowY (linePath (0, 0) 0 1 t) = sin (2 * π * t) ∧
      pillowW (linePath (0, 0) 0 1 t) = cos (2 * π * t) := by
  simp [pillowX, pillowY, pillowW, linePath, show t * (4 * π) / 2 = 2 * π * t by ring]

lemma axisLine_values (t : ℝ) : pillowX (linePath (0, 0) 1 0 t) = sin (2 * π * t) ∧
    pillowY (linePath (0, 0) 1 0 t) = 0 ∧
      pillowW (linePath (0, 0) 1 0 t) = cos (2 * π * t) := by
  simp [pillowX, pillowY, pillowW, linePath, show t * (4 * π) / 2 = 2 * π * t by ring]

lemma crossLine_zero {t : ℝ} (h : pillowW (linePath (0, 0) 0 1 t) = 0) :
    ∃ y : ℝ, (y = 1 ∨ y = -1) ∧ y = sin (2 * π * t) ∧
      (stereo (linePath (0, 0) 0 1 t)).1 = y / (√2 - y) := by
  obtain ⟨hX, hY, hW⟩ := crossLine_values t
  refine ⟨_, sq_eq_one_iff.1 (by rw [sin_sq, ← hW, h]; ring), rfl, ?_⟩
  simp [stereo, pillowDen, pillowNorm_of_mul_eq_zero (show _ * _ = (0 : ℝ) by rw [hX, zero_mul]),
    hX, hY]

lemma axisLine_zero {t : ℝ} (h : pillowW (linePath (0, 0) 1 0 t) = 0) :
    ∃ x : ℝ, (x = 1 ∨ x = -1) ∧ x = sin (2 * π * t) ∧
      (stereo (linePath (0, 0) 1 0 t)).1 = x / (√2 + x) := by
  obtain ⟨hX, hY, hW⟩ := axisLine_values t
  refine ⟨_, sq_eq_one_iff.1 (by rw [sin_sq, ← hW, h]; ring), rfl, ?_⟩
  simp [stereo, pillowDen, pillowNorm_of_mul_eq_zero (show _ * _ = (0 : ℝ) by rw [hY, mul_zero]),
    hX, hY]

lemma line_bounds : 2 < 1 / (√2 - 1) ∧ (-1) / (√2 - -1) < 0 ∧ -1 < (-1) / (√2 - -1) ∧
    1 / (√2 + 1) < 1 ∧ 0 < 1 / (√2 + 1) ∧ (-1) / (√2 + -1) < -2 := by
  obtain ⟨h₁, h₂⟩ := sqrt_two_bounds
  refine ⟨?_, div_neg_of_neg_of_pos (by norm_num) (by linarith), ?_, ?_, by positivity, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

lemma line_sign (f : ℝ × ℝ → ℝ) (V : ℝ → ℝ × ℝ) (h : ∀ t, f (V t) = cos (2 * π * t)) :
    f (V (1 / 2)) * f (V 1) < 0 := by
  simp [h, show 2 * π * (2 : ℝ)⁻¹ = π by ring]

/-- The vertical axis winds about the middle and the right puncture. -/
theorem winds_crossCurve (i : Fin 3) (hi : i ≠ 0) :
    Winds (levelOffset i) fun t =>
      (isPillowMap_pillowMap.curve isPillowPath_crossLine t : ℝ × ℝ) := by
  obtain ⟨b₁, b₂, -⟩ := line_bounds
  have hi' : (0 : ℝ) ≤ (i : ℝ) - 1 ∧ (i : ℝ) - 1 ≤ 1 := by fin_cases i <;> simp at hi <;> norm_num
  refine winds_curve isPillowPath_crossLine i (a := 1 / 2) (b := 1) (by norm_num) (by norm_num)
    (line_sign _ _ fun t => (crossLine_values t).2.2) (fun t ht e => ?_) fun t ht e => ?_ <;>
    obtain ⟨y, rfl | rfl, hy, hs⟩ := crossLine_zero e <;> rw [hs]
  · linarith [sin_nonpos_of_mem ht]
  · linarith
  · linarith
  · linarith [sin_nonneg_of_mem (show t ∈ Icc (1 : ℝ) (3 / 2) from ⟨ht.1, by linarith [ht.2]⟩)]

/-- The horizontal axis winds about the middle and the left puncture. -/
theorem winds_axisCurve (i : Fin 3) (hi : i ≠ 2) :
    Winds (levelOffset i) fun t =>
      (isPillowMap_pillowMap.curve isPillowPath_axisLine t : ℝ × ℝ) := by
  obtain ⟨-, -, -, -, b₅, b₆⟩ := line_bounds
  have hi' : (-1 : ℝ) ≤ (i : ℝ) - 1 ∧ (i : ℝ) - 1 ≤ 0 := by fin_cases i <;> simp at hi <;> norm_num
  refine winds_curve isPillowPath_axisLine i (a := 1 / 2) (b := 1) (by norm_num) (by norm_num)
    (line_sign _ _ fun t => (axisLine_values t).2.2) (fun t ht e => ?_) fun t ht e => ?_ <;>
    obtain ⟨x, rfl | rfl, hx, hs⟩ := axisLine_zero e <;> rw [hs]
  · linarith [sin_nonpos_of_mem ht]
  · linarith
  · linarith
  · linarith [sin_nonneg_of_mem (show t ∈ Icc (1 : ℝ) (3 / 2) from ⟨ht.1, by linarith [ht.2]⟩)]

/-- The vertical axis winds about the edge and the left puncture in their cut. -/
theorem winds_crossCurve_edge (e : ℝ) (he : e = 0 ∨ e = 1) :
    Winds (edgeOffset e) fun t =>
      (isPillowMap_pillowMap.curve isPillowPath_crossLine t : ℝ × ℝ) := by
  obtain ⟨b₁, b₂, b₃, -⟩ := line_bounds
  have hinv : (((-1 : ℝ) / (√2 - -1)))⁻¹ < -1 := by
    rw [inv_lt_of_neg b₂ (by norm_num)]
    simpa using b₃
  refine winds_curve_edge isPillowPath_crossLine (a := 1 / 2) (b := 1) (by norm_num) (by norm_num)
    (fun t => ?_) (line_sign _ _ fun t => (crossLine_values t).2.2) (fun t ht h => ?_)
    fun t ht h => ?_
  · rcases he with rfl | rfl
    · exact (isCutChart_outerChart.continuous_left _ (isPillowMap_pillowMap.curve _ t).2).2
    · exact (isCutChart_outerChart.continuous_right _ (isPillowMap_pillowMap.curve _ t).2).2
  all_goals obtain ⟨y, rfl | rfl, hy, hs⟩ := crossLine_zero h <;> rw [hs]
  · linarith [sin_nonpos_of_mem ht]
  · rcases he with rfl | rfl <;> linarith
  · have := inv_pos.2 (two_pos.trans b₁)
    rcases he with rfl | rfl <;> linarith
  · linarith [sin_nonneg_of_mem (show t ∈ Icc (1 : ℝ) (3 / 2) from ⟨ht.1, by linarith [ht.2]⟩)]

/-- The curves of slope `±1` wind about the two outer punctures and avoid a vertical ray from the
middle one. -/
theorem winds_diagonalLine {V : ℝ → ℝ × ℝ} (h : IsPillowPath V) {κ : ℝ} (hκ : κ = 1 ∨ κ = -1)
    (hX : ∀ t, pillowX (V t) = cos (2 * π * t)) (hY : ∀ t, pillowY (V t) = sin (2 * π * t))
    (hW : ∀ t, pillowW (V t) = κ * (sin (2 * π * t) * cos (2 * π * t))) :
    Winds (levelOffset 0) (fun t => (isPillowMap_pillowMap.curve h t : ℝ × ℝ)) ∧
    Winds (levelOffset 2) (fun t => (isPillowMap_pillowMap.curve h t : ℝ × ℝ)) ∧
    ∀ t, ¬((levelCoord (isPillowMap_pillowMap.curve h t : ℝ × ℝ)).1 = 0 ∧
      0 ≤ κ * (levelCoord (isPillowMap_pillowMap.curve h t : ℝ × ℝ)).2) := by
  obtain ⟨hb₁, hb₂⟩ := sqrt_two_bounds
  have hκ0 : κ ≠ 0 := by rcases hκ with rfl | rfl <;> norm_num
  have hκ2 : κ * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
  have zero : ∀ t, pillowW (V t) = 0 →
      (cos (2 * π * t) = 0 ∧ (sin (2 * π * t) = 1 ∨ sin (2 * π * t) = -1) ∨
        sin (2 * π * t) = 0 ∧ (cos (2 * π * t) = 1 ∨ cos (2 * π * t) = -1)) ∧
      (stereo (V t)).1 = (cos (2 * π * t) + sin (2 * π * t)) /
        (√2 + cos (2 * π * t) - sin (2 * π * t)) := fun t e => by
    have e' : sin (2 * π * t) * cos (2 * π * t) = 0 := by simpa [hW, hκ0] using e
    refine ⟨?_, ?_⟩
    · rcases mul_eq_zero.1 e' with e | e
      · exact .inr ⟨e, sin_eq_zero_iff_cos_eq.1 e⟩
      · exact .inl ⟨e, sq_eq_one_iff.1 (by rw [sin_sq, e]; ring)⟩
    · simp only [stereo, pillowDen,
        pillowNorm_of_mul_eq_zero (show _ * _ = (0 : ℝ) by rw [hX, hY, mul_comm, e']), hX, hY]
  have half : ∀ a : ℝ, sin (2 * π * a) * cos (2 * π * a) = sin (2 * (2 * π * a)) / 2 := fun a => by
    rw [sin_two_mul]; ring
  have sgn : ∀ b : ℝ, b = 5 / 8 ∨ b = 9 / 8 → pillowW (V (3 / 8)) * pillowW (V b) < 0 := by
    intro b hb
    have ha : sin (2 * (2 * π * (3 / 8 : ℝ))) = -1 := by
      rw [show 2 * (2 * π * (3 / 8 : ℝ)) = π + π / 2 by ring, sin_add, sin_pi, cos_pi]; simp
    have hb' : sin (2 * (2 * π * b)) = 1 := by
      rcases hb with rfl | rfl
      · rw [show 2 * (2 * π * (5 / 8 : ℝ)) = π / 2 + 2 * π by ring, sin_add_two_pi, sin_pi_div_two]
      · rw [show 2 * (2 * π * (9 / 8 : ℝ)) = π / 2 + 2 * π + 2 * π by ring, sin_add_two_pi,
          sin_add_two_pi, sin_pi_div_two]
    rw [hW, hW, half, half, ha, hb']
    nlinarith
  have low : ∀ x : ℝ, -(3 * π / 4) ≤ x → x ≤ 3 * π / 4 → -1 < cos x := fun x h₁ h₂ => by
    rw [← cos_abs, ← cos_pi]
    exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg x) le_rfl
      (by rw [abs_lt]; constructor <;> linarith [pi_pos])
  refine ⟨winds_curve h 0 (a := 3 / 8) (b := 5 / 8) (by norm_num) (by norm_num) (sgn _ (.inl rfl))
      (fun t ht e => ?_) fun t ht e => ?_,
    winds_curve h 2 (a := 3 / 8) (b := 9 / 8) (by norm_num) (by norm_num) (sgn _ (.inr rfl))
      (fun t ht e => ?_) fun t ht e => ?_, fun t ⟨e₁, e₂⟩ => ?_⟩
  · have hc : cos (2 * π * t) < 0 := cos_neg_of_pi_div_two_lt_of_lt
      (by nlinarith [pi_pos, ht.1]) (by nlinarith [pi_pos, ht.2])
    obtain ⟨hcase, hs⟩ := zero t e
    rcases hcase with ⟨c, -⟩ | ⟨s, c | c⟩
    · linarith
    · linarith
    · rw [hs, s, c, div_lt_iff₀ (by linarith)]; simp; linarith
  · have hc : -1 < cos (2 * π * t) := by
      rw [← cos_sub_two_pi]
      exact low _ (by nlinarith [pi_pos, ht.1]) (by nlinarith [pi_pos, ht.2])
    obtain ⟨hcase, hs⟩ := zero t e
    rcases hcase with ⟨c, s | s⟩ | ⟨s, c | c⟩ <;> rw [hs, s, c]
    all_goals first
      | linarith
      | (norm_num; done)
      | (rw [lt_div_iff₀ (by linarith)]; norm_num; done)
      | (rw [lt_div_iff₀ (by linarith)]; simp; linarith)
  · have hsn : sin (2 * π * t) < 1 := by
      have := low (2 * π * t - π / 2 - π) (by nlinarith [pi_pos, ht.1])
        (by nlinarith [pi_pos, ht.2])
      rw [cos_sub_pi, cos_sub_pi_div_two] at this
      linarith
    obtain ⟨hcase, hs⟩ := zero t e
    rcases hcase with ⟨c, s | s⟩ | ⟨s, c | c⟩ <;> rw [hs, s, c]
    all_goals first
      | linarith
      | (norm_num; done)
      | (rw [div_lt_iff₀ (by linarith)]; norm_num; done)
      | (rw [div_lt_iff₀ (by linarith)]; simp; linarith)
  · have hsn : 0 < sin (2 * π * t) := by
      rw [← sin_sub_two_pi]
      exact sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos, ht.1]) (by nlinarith [pi_pos, ht.2])
    obtain ⟨hcase, hs⟩ := zero t e
    rcases hcase with ⟨c, s | s⟩ | ⟨s, -⟩
    · rw [hs, s, c, lt_div_iff₀ (by linarith)]; norm_num; linarith
    all_goals linarith
  · rw [pillow_curve_level] at e₁ e₂
    have hD := pillowDen_pos (h.mem t)
    simp only [stereo, div_eq_zero_iff, or_iff_left hD.ne'] at e₁ e₂
    rw [hX, hY] at e₁
    rw [hW, show sin (2 * π * t) = -cos (2 * π * t) by linarith, mul_div_assoc'] at e₂
    have hc : 0 < cos (2 * π * t) ^ 2 := by
      have := sin_sq_add_cos_sq (2 * π * t)
      rw [show sin (2 * π * t) = -cos (2 * π * t) by linarith, neg_sq] at this
      linarith
    have := (le_div_iff₀ hD).1 e₂
    nlinarith [mul_pos (show (0 : ℝ) < √2 by positivity) hc]

lemma risingLine_values (t : ℝ) : pillowX (linePath (π, 0) 1 1 t) = cos (2 * π * t) ∧
    pillowY (linePath (π, 0) 1 1 t) = sin (2 * π * t) ∧
      pillowW (linePath (π, 0) 1 1 t) = -1 * (sin (2 * π * t) * cos (2 * π * t)) := by
  simp [pillowX, pillowY, pillowW, linePath, show t * (4 * π) / 2 = 2 * π * t by ring,
    show (π + t * (4 * π)) / 2 = 2 * π * t + π / 2 by ring, sin_add_pi_div_two, cos_add_pi_div_two]

lemma fallingLine_values (t : ℝ) : pillowX (linePath (π, 0) (-1) 1 t) = cos (2 * π * t) ∧
    pillowY (linePath (π, 0) (-1) 1 t) = sin (2 * π * t) ∧
      pillowW (linePath (π, 0) (-1) 1 t) = 1 * (sin (2 * π * t) * cos (2 * π * t)) := by
  simp [pillowX, pillowY, pillowW, linePath, show t * (4 * π) / 2 = 2 * π * t by ring,
    show (π + -(t * (4 * π))) / 2 = π / 2 - 2 * π * t by ring, sin_pi_div_two_sub,
    cos_pi_div_two_sub]

/-- The halves of a rounded square. -/
lemma square_halves {t : ℝ} :
    (t ∈ Icc (0 : ℝ) (1 / 2) → squareY (4 * π * t) < π) ∧
      (t ∈ Icc (1 / 2 : ℝ) 1 → π < squareX (4 * π * t)) := by
  have hπ := pi_gt_three
  have first : ∀ τ ∈ Icc (0 : ℝ) (2 * π), squareY τ < π := fun τ hτ => by
    rcases le_total τ π with h | h
    · obtain ⟨-, hc⟩ := cornerDist_mem (abs_le.2 ⟨by linarith [hτ.1], h⟩)
      simp only [squareY, squarePoint]
      rw [squareWave_of_abs_le (abs_le.2 ⟨by linarith [hτ.1], hτ.2⟩),
        squareWave_add_two_pi (abs_le.2 ⟨by linarith [hτ.1], by linarith⟩)]
      linarith [hτ.1]
    · obtain ⟨r, rfl⟩ : ∃ r, τ = r + 2 * π := ⟨τ - 2 * π, by ring⟩
      obtain ⟨-, hc⟩ := cornerDist_mem (r := r) (abs_le.2 ⟨by linarith, by linarith [hτ.2]⟩)
      simp only [squareY, squarePoint, show r + 2 * π + 2 * π = r + 4 * π by ring,
        squareWave_add_four_pi]
      rw [squareWave_add_two_pi (abs_le.2 ⟨by linarith, by linarith [hτ.2]⟩),
        squareWave_of_abs_le (abs_le.2 ⟨by linarith, by linarith [hτ.2]⟩)]
      linarith [hτ.2]
  refine ⟨fun h => first _ ⟨by nlinarith [h.1], by nlinarith [h.2]⟩, fun h => ?_⟩
  have e := first (4 * π * t - 2 * π) ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
  rw [show 4 * π * t = 4 * π * t - 2 * π + 2 * π by ring]
  simp only [squareX, squareY, squarePoint,
    show 4 * π * t - 2 * π + 2 * π + 2 * π = 4 * π * t - 2 * π + 4 * π by ring,
    squareWave_add_four_pi] at e ⊢
  linarith

/-- The sines of the halves of the coordinates of a rounded square. -/
def squareSin (t : ℝ) : ℝ × ℝ := (sin (squareX (4 * π * t) / 2), sin (squareY (4 * π * t) / 2))

lemma cornerPath_values {i j : ℤ} (hi : i = 1 ∨ i = -1) (hj : j = 1 ∨ j = -1) (t : ℝ) :
    pillowX (cornerPath i j t) = i * (squareSin t).1 ∧
    pillowY (cornerPath i j t) = j * (squareSin t).2 ∧
    pillowW (cornerPath i j t) =
      cos (squareX (4 * π * t) / 2) * cos (squareY (4 * π * t) / 2) := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp [pillowX, pillowY, pillowW, squareSin, cornerPath, neg_div]

lemma squareSin_bounds (t : ℝ) : 0 ≤ (squareSin t).1 ∧ 0 ≤ (squareSin t).2 ∧
    0 < (squareSin t).1 + (squareSin t).2 := by
  obtain ⟨hx, hy, -, hv⟩ := square_bounds (4 * π * t)
  have ha : 0 ≤ (squareSin t).1 :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2])
  have hb : 0 ≤ (squareSin t).2 :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hy.1]) (by linarith [hy.2])
  refine ⟨ha, hb, lt_of_le_of_ne (by linarith) fun e => hv ?_⟩
  have zero : ∀ x ∈ Icc (0 : ℝ) (2 * π), sin (x / 2) = 0 → x = 0 ∨ x = 2 * π := fun x hx e => by
    rcases hx.1.eq_or_lt with h | h
    · exact .inl h.symm
    rcases hx.2.eq_or_lt with h' | h'
    · exact .inr h'
    linarith [sin_pos_of_pos_of_lt_pi (x := x / 2) (by linarith) (by linarith)]
  exact ⟨zero _ hx (by simp only [squareSin] at *; linarith),
    zero _ hy (by simp only [squareSin] at *; linarith)⟩

/-- A rounded square is level where one coordinate is `π`. -/
lemma squareSin_zero {t : ℝ}
    (h : cos (squareX (4 * π * t) / 2) * cos (squareY (4 * π * t) / 2) = 0) :
    ((squareSin t).1 = 1 ∧ (squareSin t).2 < 1 ∨ (squareSin t).2 = 1 ∧ (squareSin t).1 < 1) ∧
      (t ∈ Icc (0 : ℝ) (1 / 2) → (squareSin t).1 = 1) ∧
      (t ∈ Icc (1 / 2 : ℝ) 1 → (squareSin t).2 = 1) := by
  obtain ⟨hx, hy, hc, -⟩ := square_bounds (4 * π * t)
  have key : ∀ x ∈ Icc (0 : ℝ) (2 * π), (cos (x / 2) = 0 ↔ x = π) ∧
      (x ≠ π → sin (x / 2) < 1) := fun x hx => by
    have iff : cos (x / 2) = 0 ↔ x = π := by
      refine ⟨fun e => ?_, fun e => by rw [e, cos_pi_div_two]⟩
      have := injOn_cos ⟨by linarith [hx.1], by linarith [hx.2]⟩
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (e.trans cos_pi_div_two.symm)
      linarith
    refine ⟨iff, fun e => lt_of_le_of_ne (sin_le_one _) fun s => e (iff.1 ?_)⟩
    exact sq_eq_zero_iff.1 (by rw [cos_sq', s]; ring)
  simp only [squareSin]
  rcases mul_eq_zero.1 h with h | h
  · have e := (key _ hx).1.1 h
    refine ⟨.inl ⟨by rw [e, sin_pi_div_two], (key _ hy).2 fun e' => hc ⟨e, e'⟩⟩,
      fun _ => by rw [e, sin_pi_div_two], fun ht => ?_⟩
    exact absurd e (square_halves.2 ht).ne'
  · have e := (key _ hy).1.1 h
    refine ⟨.inr ⟨by rw [e, sin_pi_div_two], (key _ hx).2 fun e' => hc ⟨e', e⟩⟩,
      fun ht => absurd e (square_halves.1 ht).ne, fun _ => by rw [e, sin_pi_div_two]⟩

lemma cornerPath_sign {i j : ℤ} (hi : i = 1 ∨ i = -1) (hj : j = 1 ∨ j = -1) :
    pillowW (cornerPath i j 0) * pillowW (cornerPath i j (1 / 2)) < 0 := by
  have hπ := pi_gt_three
  have hc₀ := cornerDist_pos 0
  obtain ⟨-, hc⟩ := cornerDist_mem (r := 0) (by simpa using pi_pos.le)
  have h₀ : squareWave 0 = cornerDist 0 - 2 * π := squareWave_of_abs_le (by simp [pi_pos.le])
  have h₁ : squareWave (2 * π) = 0 := by
    simpa using squareWave_add_two_pi (r := 0) (by simp; linarith)
  have h₂ : squareWave (4 * π) = 2 * π - cornerDist 0 := by
    have := squareWave_add_four_pi 0
    rw [zero_add, h₀] at this
    linarith
  rw [(cornerPath_values hi hj 0).2.2, (cornerPath_values hi hj (1 / 2)).2.2]
  simp only [squareX, squareY, squarePoint, mul_zero, zero_add, h₀, h₁,
    show 4 * π * (1 / 2 : ℝ) = 2 * π by ring, show 2 * π + 2 * π = 4 * π by ring, h₂]
  rw [show (π + (cornerDist 0 - 2 * π + 0) / 2) / 2 = cornerDist 0 / 4 by ring,
    show (π + (cornerDist 0 - 2 * π - 0) / 2) / 2 = cornerDist 0 / 4 by ring,
    show (π + (2 * π - cornerDist 0) / 2) / 2 = π - cornerDist 0 / 4 by ring,
    show (π + (0 - (2 * π - cornerDist 0)) / 2) / 2 = cornerDist 0 / 4 by ring, cos_pi_sub]
  have : 0 < cos (cornerDist 0 / 4) :=
    cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  nlinarith [mul_pos (mul_pos this this) (mul_pos this this)]

lemma squareSin_norm {i j : ℤ} (hi : i = 1 ∨ i = -1) (hj : j = 1 ∨ j = -1) (t : ℝ) :
    0 < pillowNorm (cornerPath i j t) ∧ pillowNorm (cornerPath i j t) ^ 2 =
      2 + 2 * (squareSin t).1 ^ 2 * (squareSin t).2 ^ 2 := by
  refine ⟨Real.sqrt_pos.2 (by positivity), ?_⟩
  rw [pillowNorm_sq, (cornerPath_values hi hj t).1, (cornerPath_values hi hj t).2.1, mul_pow,
    mul_pow, sq (i : ℝ), sq (j : ℝ), sign_cast hi, sign_cast hj, one_mul, one_mul]

/-- The loops around the corners `(π, π)` and `(-π, -π)` wind about the right and the left
puncture and stay on their side of the middle one. -/
theorem winds_cornerCurve_first {i : ℤ} (hi : i = 1 ∨ i = -1) (k : Fin 3)
    (hk : (k : ℝ) - 1 = i) :
    Winds (levelOffset k) (fun t => (isPillowMap_pillowMap.cornerCurve hi hi t : ℝ × ℝ)) ∧
      ∀ t, 0 < i * (levelCoord (isPillowMap_pillowMap.cornerCurve hi hi t : ℝ × ℝ)).1 := by
  have hs : ∀ t, (stereo (cornerPath i i t)).1 = i * ((squareSin t).1 + (squareSin t).2) /
      (pillowNorm (cornerPath i i t) + i * ((squareSin t).1 - (squareSin t).2)) := fun t => by
    obtain ⟨hX, hY, -⟩ := cornerPath_values hi hi t
    simp only [stereo, pillowDen, hX, hY]
    rw [← mul_add, show pillowNorm (cornerPath i i t) + i * (squareSin t).1 - i * (squareSin t).2 =
      pillowNorm (cornerPath i i t) + i * ((squareSin t).1 - (squareSin t).2) by ring]
  have hD : ∀ t, 0 < pillowNorm (cornerPath i i t) +
      i * ((squareSin t).1 - (squareSin t).2) := fun t => by
    obtain ⟨hX, hY, -⟩ := cornerPath_values hi hi t
    have := pillowDen_pos ((isPillowPath_cornerPath hi hi).mem t)
    rw [pillowDen, hX, hY] at this
    linarith
  refine ⟨winds_curve (isPillowPath_cornerPath hi hi) k (a := 0) (b := 1 / 2) (by norm_num)
    (by norm_num) (cornerPath_sign hi hi) (fun t ht e => ?_) fun t ht e => ?_, fun t => ?_⟩
  · rw [(cornerPath_values hi hi t).2.2] at e
    obtain ⟨hor, hfst, -⟩ := squareSin_zero e
    obtain ⟨hR₀, hR⟩ := squareSin_norm hi hi t
    obtain ⟨-, hb, -⟩ := squareSin_bounds t
    have ha := hfst ht
    have hb1 : (squareSin t).2 < 1 := by rcases hor with h | h <;> linarith
    have hd := hD t
    rw [hs, hk, div_lt_iff₀ hd]
    rw [ha] at hR hd ⊢
    rcases hi with rfl | rfl <;> push_cast at hd ⊢ <;> nlinarith
  · rw [(cornerPath_values hi hi t).2.2] at e
    obtain ⟨hor, -, hsnd⟩ := squareSin_zero e
    obtain ⟨hR₀, hR⟩ := squareSin_norm hi hi t
    obtain ⟨ha, -, -⟩ := squareSin_bounds t
    have hb := hsnd ⟨ht.1, by linarith [ht.2]⟩
    have ha1 : (squareSin t).1 < 1 := by rcases hor with h | h <;> linarith
    have hd := hD t
    rw [hs, hk, lt_div_iff₀ hd]
    rw [hb] at hR hd ⊢
    rcases hi with rfl | rfl <;> push_cast at hd ⊢ <;> nlinarith
  · rw [pillow_curve_level, hs, mul_div_assoc', ← mul_assoc, sign_cast hi, one_mul]
    exact div_pos (squareSin_bounds t).2.2 (hD t)

/-- The loop around the corner `(π, -π)` winds about the middle puncture. -/
theorem winds_cornerCurve_middle :
    Winds (levelOffset 1) (fun t =>
      (isPillowMap_pillowMap.cornerCurve (i := 1) (j := -1) (.inl rfl) (.inr rfl) t : ℝ × ℝ)) ∧
    ∀ t, |(levelCoord
        (isPillowMap_pillowMap.cornerCurve (i := 1) (j := -1) (.inl rfl) (.inr rfl) t :
      ℝ × ℝ)).1| < 1 := by
  set V := cornerPath 1 (-1) with hV
  have h : IsPillowPath V := isPillowPath_cornerPath (.inl rfl) (.inr rfl)
  have hval : ∀ t, pillowX (V t) = (squareSin t).1 ∧ pillowY (V t) = -(squareSin t).2 := fun t => by
    obtain ⟨hX, hY, -⟩ := cornerPath_values (i := 1) (j := -1) (.inl rfl) (.inr rfl) t
    simp [hV, hX, hY]
  have hs : ∀ t, (stereo (V t)).1 = ((squareSin t).1 - (squareSin t).2) /
      (pillowNorm (V t) + (squareSin t).1 + (squareSin t).2) := fun t => by
    simp [stereo, pillowDen, (hval t).1, (hval t).2, sub_eq_add_neg]
  have hD : ∀ t, 0 < pillowNorm (V t) + (squareSin t).1 + (squareSin t).2 := fun t => by
    have : 0 ≤ pillowNorm (V t) := Real.sqrt_nonneg _
    obtain ⟨-, -, hab⟩ := squareSin_bounds t
    linarith
  refine ⟨?_, fun t => ?_⟩
  · refine winds_of_crossing' (fun t => congrArg Subtype.val
      ((isPillowMap_pillowMap.curve h).periodic t))
      (fun t e => (mem_markedPlane.1 (isPillowMap_pillowMap.curve h t).2).2 1
        ((sees_levelOffset 1 _ (mem_markedPlane.1 (isPillowMap_pillowMap.curve h t).2).1).2 e))
      (a := 0) (b := 1 / 2) (by norm_num) (by norm_num) ?_ (fun t ht e => ?_) fun t ht e => ?_
    · show (levelOffset 1 (isPillowMap_pillowMap.curve h 0)).im *
        (levelOffset 1 (isPillowMap_pillowMap.curve h (1 / 2))).im < 0
      simp only [levelOffset_im, pillow_curve_level, stereo]
      have := pillowDen_pos (h.mem 0)
      have := pillowDen_pos (h.mem (1 / 2))
      rw [div_mul_div_comm, div_neg_iff]
      refine .inr ⟨?_, by positivity⟩
      have := cornerPath_sign (i := 1) (j := -1) (.inl rfl) (.inr rfl)
      nlinarith [Real.mul_self_sqrt (zero_le_two (α := ℝ))]
    · have e' := (curve_level_snd h t).1 (by rwa [levelOffset_im] at e)
      rw [hV, (cornerPath_values (.inl rfl) (.inr rfl) t).2.2] at e'
      obtain ⟨hor, hfst, -⟩ := squareSin_zero e'
      show 0 < (levelOffset 1 (isPillowMap_pillowMap.curve h t)).re
      rw [levelOffset_re, pillow_curve_level, hs]
      norm_num
      refine div_pos ?_ (hD t)
      rcases hor with h | h <;> linarith [hfst ht]
    · have e' := (curve_level_snd h t).1 (by rwa [levelOffset_im] at e)
      rw [hV, (cornerPath_values (.inl rfl) (.inr rfl) t).2.2] at e'
      obtain ⟨hor, -, hsnd⟩ := squareSin_zero e'
      show (levelOffset 1 (isPillowMap_pillowMap.curve h t)).re < 0
      rw [levelOffset_re, pillow_curve_level, hs]
      norm_num
      refine div_neg_of_neg_of_pos ?_ (hD t)
      rcases hor with h | h <;> linarith [hsnd ⟨ht.1, by linarith [ht.2]⟩]
  · show |(levelCoord (isPillowMap_pillowMap.curve h t : ℝ × ℝ)).1| < 1
    rw [pillow_curve_level, hs, abs_div, abs_of_pos (hD t), div_lt_one (hD t), abs_lt]
    obtain ⟨ha, hb, -⟩ := squareSin_bounds t
    have : 0 < pillowNorm (V t) := Real.sqrt_pos.2 (by positivity)
    constructor <;> linarith

/-- The loop around the corner `(-π, π)` in the cut around the edge: it winds about the edge
only and avoids the segment. -/
theorem winds_cornerCurve_edge :
    Winds (edgeOffset 0) (fun t =>
      (isPillowMap_pillowMap.cornerCurve (i := -1) (j := 1) (.inr rfl) (.inl rfl) t : ℝ × ℝ)) ∧
    ¬Winds (edgeOffset 1) (fun t =>
      (isPillowMap_pillowMap.cornerCurve (i := -1) (j := 1) (.inr rfl) (.inl rfl) t : ℝ × ℝ)) ∧
    ∀ t, ∃ q ∈ twicePuncturedDisc, outerChart q =
      isPillowMap_pillowMap.cornerCurve (i := -1) (j := 1) (.inr rfl) (.inl rfl) t := by
  set V := cornerPath (-1) 1 with hV
  have h : IsPillowPath V := isPillowPath_cornerPath (.inr rfl) (.inl rfl)
  have hval : ∀ t, pillowX (V t) = -(squareSin t).1 ∧ pillowY (V t) = (squareSin t).2 := fun t => by
    obtain ⟨hX, hY, -⟩ := cornerPath_values (i := -1) (j := 1) (.inr rfl) (.inl rfl) t
    simp [hV, hX, hY]
  have hs : ∀ t, (stereo (V t)).1 = ((squareSin t).2 - (squareSin t).1) / pillowDen (V t) :=
    fun t => by simp [stereo, (hval t).1, (hval t).2, sub_eq_neg_add]
  have hD : ∀ t, 0 < pillowDen (V t) := fun t => pillowDen_pos (h.mem t)
  have hW : ∀ t, pillowW (V t) =
      cos (squareX (4 * π * t) / 2) * cos (squareY (4 * π * t) / 2) := fun t =>
    (cornerPath_values (.inr rfl) (.inl rfl) t).2.2
  have side : ∀ t, pillowW (V t) = 0 →
      ((squareSin t).1 = 1 → (stereo (V t)).1 < 0) ∧
        ((squareSin t).2 = 1 → 1 < (stereo (V t)).1) := fun t e => by
    rw [hW] at e
    obtain ⟨hor, -⟩ := squareSin_zero e
    obtain ⟨hR₀, hR⟩ := squareSin_norm (i := -1) (j := 1) (.inr rfl) (.inl rfl) t
    have hd := hD t
    refine ⟨fun ha => ?_, fun hb => ?_⟩
    · rw [hs]
      refine div_neg_of_neg_of_pos ?_ hd
      rcases hor with h | h <;> linarith
    · have ha : (squareSin t).1 < 1 := by rcases hor with h | h <;> linarith
      rw [hs, lt_div_iff₀ hd, pillowDen, (hval t).1, (hval t).2, hb, hV]
      rw [hb] at hR
      nlinarith [(squareSin_bounds t).1]
  have ne : ∀ e, e = 0 ∨ e = 1 → ∀ t,
      edgeOffset e (isPillowMap_pillowMap.curve h t : ℝ × ℝ) ≠ 0 := fun e he t => by
    rcases he with rfl | rfl
    · exact (isCutChart_outerChart.continuous_left _ (isPillowMap_pillowMap.curve h t).2).2
    · exact (isCutChart_outerChart.continuous_right _ (isPillowMap_pillowMap.curve h t).2).2
  refine ⟨?_, ?_, fun t => ?_⟩
  · refine winds_curve_edge h (a := 0) (b := 1 / 2) (by norm_num) (by norm_num) (ne 0 (.inl rfl))
      (cornerPath_sign (.inr rfl) (.inl rfl)) (fun t ht e => ?_) fun t ht e => ?_
    · have e' := hW t ▸ e
      rw [add_zero, inv_lt_zero]
      exact (side t e).1 ((squareSin_zero e').2.1 ht)
    · have e' := hW t ▸ e
      rw [add_zero, inv_pos]
      linarith [(side t e).2 ((squareSin_zero e').2.2 ⟨ht.1, by linarith [ht.2]⟩)]
  · refine not_winds_of_slit ?_ (fun t => congrArg Subtype.val
      ((isPillowMap_pillowMap.curve h).periodic t)) (u := 1) (by simp) fun t => ?_
    · exact ContinuousOn.comp_continuous (g := edgeOffset 1)
        (fun p hp => (isCutChart_outerChart.continuous_right p hp).1.continuousWithinAt)
        (continuous_subtype_val.comp (isPillowMap_pillowMap.curve h).contMDiff_toFun.continuous)
        fun t => (isPillowMap_pillowMap.curve h t).2
    · rw [one_mul]
      refine .inl ?_
      show 0 < (edgeOffset 1 (isPillowMap_pillowMap.curve h t)).re
      have hn := sq_add_sq_ne_zero (levelCoord_ne_zero (isPillowMap_pillowMap.curve h t).2)
      rw [pillow_curve_level] at hn
      rw [edgeOffset_re, invert, pillow_curve_level, div_add_one hn]
      refine div_pos ?_ (lt_of_le_of_ne (by positivity) hn.symm)
      have hd := hD t
      have key : (stereo (V t)).1 + ((stereo (V t)).1 ^ 2 + (stereo (V t)).2 ^ 2) =
          (pillowNorm (V t) + 2 * pillowY (V t)) / pillowDen (V t) := by
        simp only [stereo]
        field_simp
        rw [Real.sq_sqrt zero_le_two, pillowW_sq, pillowDen]
        linear_combination -pillowNorm_sq (V t)
      rw [key]
      refine div_pos ?_ hd
      rw [(hval t).2]
      linarith [(squareSin_bounds t).2.1,
          (squareSin_norm (i := -1) (j := 1) (.inr rfl) (.inl rfl) t).1]
  · refine exists_outerChart_eq (isPillowMap_pillowMap.curve h t) fun ⟨e₁, e₂, e₃⟩ => ?_
    have e := (curve_level_snd h t).1 e₁
    rw [pillow_curve_level] at e₂ e₃
    rcases (squareSin_zero (hW t ▸ e)).1 with ⟨ha, -⟩ | ⟨hb, -⟩
    · linarith [(side t e).1 ha]
    · linarith [(side t e).2 hb]

/-- The outer loop winds about the edge only and avoids the segment. -/
theorem winds_outerLoop :
    Winds (edgeOffset 0) (fun t => (outerLoop t : ℝ × ℝ)) ∧
    ¬Winds (edgeOffset 1) (fun t => (outerLoop t : ℝ × ℝ)) ∧
    ∀ t, ∃ q ∈ twicePuncturedDisc, outerChart q = outerLoop t := by
  have hn : ∀ t, 0 < (levelCoord (outerLoop t)).1 ^ 2 + (levelCoord (outerLoop t)).2 ^ 2 :=
    fun t => lt_of_le_of_ne (by positivity)
      (sq_add_sq_ne_zero (levelCoord_ne_zero (outerLoop t).2)).symm
  have far : ∀ t, (levelCoord (outerLoop t)).2 = 0 → 1 < |(levelCoord (outerLoop t)).1| :=
    fun t e => by
      rw [levelCoord_outerLoop] at e ⊢
      rcases outerLoop_facts t with h | h
      · rw [lt_abs]
        by_contra! h'
        nlinarith
      · simp only at e
        rw [e, abs_zero] at h
        linarith
  refine ⟨?_, ?_, fun t => exists_outerChart_eq (outerLoop t) fun ⟨e₁, e₂, e₃⟩ => ?_⟩
  · refine winds_of_crossing (fun t => (isCutChart_outerChart.continuous_left _ (outerLoop t).2).2)
      (a := 1 / 4) (b := 3 / 4) (by norm_num) (by norm_num) ?_ (fun t ht e => ?_) fun t ht e => ?_
    · simp only [edgeOffset_im, invert]
      rw [div_mul_div_comm, div_neg_iff]
      refine .inr ⟨?_, mul_pos (hn _) (hn _)⟩
      simp only [levelCoord_outerLoop, show 2 * π * (1 / 4) = π / 2 by ring,
        show 2 * π * (3 / 4) = π / 2 + π by ring, cos_add_pi, sin_add_pi, cos_pi_div_two,
        sin_pi_div_two]
      norm_num
    all_goals
      rw [edgeOffset_im, invert, div_eq_zero_iff, or_iff_left (hn t).ne'] at e
      have hf := far t e
      rw [edgeOffset_re, invert, add_zero]
      rw [levelCoord_outerLoop] at hf
    · refine div_neg_of_neg_of_pos ?_ (hn t)
      have hc : cos (2 * π * t) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le
        (by nlinarith [pi_pos, ht.1]) (by nlinarith [pi_pos, ht.2])
      rw [levelCoord_outerLoop]
      simp only at hf ⊢
      rcases lt_abs.1 hf with h | h <;> linarith
    · refine div_pos ?_ (hn t)
      have hc : 0 ≤ cos (2 * π * t) := by
        rw [← cos_sub_two_pi]
        exact cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith [pi_pos, ht.1])
          (by nlinarith [pi_pos, ht.2])
      rw [levelCoord_outerLoop]
      simp only at hf ⊢
      rcases lt_abs.1 hf with h | h <;> linarith
  · refine not_winds_of_slit ?_ (fun t => congrArg Subtype.val (outerLoop.periodic t)) (u := 1)
      (by simp) fun t => ?_
    · exact ContinuousOn.comp_continuous (g := edgeOffset 1)
        (fun p hp => (isCutChart_outerChart.continuous_right p hp).1.continuousWithinAt)
        (continuous_subtype_val.comp outerLoop.contMDiff_toFun.continuous)
        fun t => (outerLoop t).2
    · rw [one_mul]
      refine .inl ?_
      show 0 < (edgeOffset 1 (outerLoop t)).re
      rw [edgeOffset_re, invert, div_add_one (hn t).ne']
      refine div_pos ?_ (hn t)
      rw [levelCoord_outerLoop]
      simp only
      rcases outerLoop_facts t with h | h
      · nlinarith [sq_nonneg (log (3 / 7) * (2 * cos (2 * π * t)) ^ 2 - 4 * sin (2 * π * t)),
          sq_nonneg (2 * cos (2 * π * t) + 1)]
      · rw [← sq_abs (log (3 / 7) * _ - _)]
        nlinarith [sq_nonneg (2 * cos (2 * π * t) + 1 / 2)]
  · have := far t e₁
    rw [abs_of_pos e₂] at this
    linarith

end Canon.Skein.FourPuncturedSphere

end
