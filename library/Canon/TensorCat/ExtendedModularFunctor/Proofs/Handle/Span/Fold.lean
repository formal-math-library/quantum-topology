/-
The fold of a punctured tube onto the two sides of a seam.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The fold of a tube about an axis

A cylinder `(ℂ ∖ 0) × [-1, 1]` over a punctured plane is folded onto the points `(w, t)` of the
same cylinder with `1 ≤ ‖w‖`, less the circle at height `0` over the unit circle.  Rays go to
rays.  Over the closed unit disc the cone from the axis point at height `0` is taken, so that the
top and the bottom of the disc go to the unit circle; from the radius `2` nothing moves.

This is the shape of the result of surgery along the loop of a handle followed by the reversed
handle: the two sides of the seam, thickened.

## Main definitions

* `BordismPresentation.ModularFunctor.foldRadius`, `foldHeight`, `foldTube`.

## Main results

* `BordismPresentation.ModularFunctor.injOn_foldTube`, `surjOn_foldTube`.
* `BordismPresentation.ModularFunctor.norm_foldTube_eq_one_iff`.
-/

open Set Metric

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The radius to which the point of radius `ρ` at height `t` is folded. -/
def foldRadius (ρ t : ℝ) : ℝ :=
  max ρ 1 + (1 - |t|) / 2 * max 0 (min ρ (2 - ρ))

/-- The height to which the point of radius `ρ` at height `t` is folded. -/
def foldHeight (ρ t : ℝ) : ℝ :=
  min ρ 1 * t

/-- The fold of the cylinder over the punctured plane. -/
def foldTube (p : ℂ × ℝ) : ℂ × ℝ :=
  ((foldRadius ‖p.1‖ p.2 / ‖p.1‖) • p.1, foldHeight ‖p.1‖ p.2)

variable {ρ t : ℝ}

theorem foldRadius_of_le_one (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    foldRadius ρ t = 1 + ρ * ((1 - |t|) / 2) := by
  rw [foldRadius, max_eq_right h₁, min_eq_left (by linarith), max_eq_right h₀, mul_comm]

theorem foldRadius_of_le_two (h₁ : 1 ≤ ρ) (h₂ : ρ ≤ 2) :
    foldRadius ρ t = ρ + (2 - ρ) * ((1 - |t|) / 2) := by
  rw [foldRadius, max_eq_left h₁, min_eq_right (by linarith), max_eq_right (by linarith), mul_comm]

theorem foldRadius_of_two_le (h₂ : 2 ≤ ρ) : foldRadius ρ t = ρ := by
  rw [foldRadius, max_eq_left (by linarith), max_eq_left ((min_le_right _ _).trans (by linarith)),
    mul_zero, add_zero]

/-- At the two ends the radius is kept outside the disc and one inside. -/
theorem foldRadius_of_abs_eq_one (h : |t| = 1) : foldRadius ρ t = max ρ 1 := by
  simp [foldRadius, h]

theorem foldHeight_of_one_le (h : 1 ≤ ρ) : foldHeight ρ t = t := by
  rw [foldHeight, min_eq_right h, one_mul]

theorem foldHeight_of_le_one (h : ρ ≤ 1) : foldHeight ρ t = ρ * t := by
  rw [foldHeight, min_eq_left h]

theorem one_le_foldRadius (h : |t| ≤ 1) : 1 ≤ foldRadius ρ t := by
  have : 0 ≤ (1 - |t|) / 2 * max 0 (min ρ (2 - ρ)) :=
    mul_nonneg (by linarith) (le_max_left _ _)
  rw [foldRadius]
  linarith [le_max_right ρ 1]

/-- Inside the unit disc the folded radius is near `1` where the radius is small. -/
theorem foldRadius_le (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) : foldRadius ρ t ≤ 1 + ρ := by
  rw [foldRadius_of_le_one h₀ h₁]
  nlinarith [abs_nonneg t]

theorem abs_foldHeight_le (h₀ : 0 ≤ ρ) (h : |t| ≤ 1) : |foldHeight ρ t| ≤ min ρ 1 := by
  rw [foldHeight, abs_mul, abs_of_nonneg (le_min h₀ zero_le_one)]
  exact mul_le_of_le_one_right (le_min h₀ zero_le_one) h

/-- Beyond the disc the folded radius exceeds `1`. -/
theorem lt_foldRadius (h₁ : 1 < ρ) (h : |t| ≤ 1) : 1 < foldRadius ρ t := by
  rcases le_total ρ 2 with h₂ | h₂
  · rw [foldRadius_of_le_two h₁.le h₂]
    nlinarith
  · rw [foldRadius_of_two_le h₂]
    linarith

/-- The folded point lies on the seam exactly over the two ends of the closed disc. -/
theorem foldRadius_eq_one_iff (h₀ : 0 < ρ) (h : |t| ≤ 1) :
    foldRadius ρ t = 1 ↔ ρ ≤ 1 ∧ |t| = 1 := by
  refine ⟨fun e => ?_, fun ⟨h₁, ht⟩ => by rw [foldRadius_of_abs_eq_one ht, max_eq_right h₁]⟩
  have h₁ : ρ ≤ 1 := le_of_not_gt fun h₁ => (lt_foldRadius h₁ h).ne' e
  rw [foldRadius_of_le_one h₀.le h₁] at e
  exact ⟨h₁, by nlinarith⟩

/-- The folded radius and height determine the radius and the height. -/
theorem eq_of_fold_eq {ρ' t' : ℝ} (h₀ : 0 < ρ) (h₀' : 0 < ρ') (h : |t| ≤ 1) (h' : |t'| ≤ 1)
    (eR : foldRadius ρ t = foldRadius ρ' t') (eH : foldHeight ρ t = foldHeight ρ' t') :
    ρ = ρ' ∧ t = t' := by
  -- `|height| + 2 (radius - 1)` is at most one exactly over the disc, and there it is the radius
  have key : ∀ {r s : ℝ}, 0 < r → |s| ≤ 1 →
      (r ≤ 1 → |foldHeight r s| + 2 * (foldRadius r s - 1) = r) ∧
      (1 < r → 1 < |foldHeight r s| + 2 * (foldRadius r s - 1)) := by
    intro r s hr hs
    refine ⟨fun h₁ => ?_, fun h₁ => ?_⟩
    · rw [foldHeight_of_le_one h₁, foldRadius_of_le_one hr.le h₁, abs_mul, abs_of_pos hr]
      ring
    · rw [foldHeight_of_one_le h₁.le]
      rcases le_total r 2 with h₂ | h₂
      · rw [foldRadius_of_le_two h₁.le h₂]
        nlinarith [abs_nonneg s]
      · rw [foldRadius_of_two_le h₂]
        linarith [abs_nonneg s]
  obtain ⟨k₁, k₂⟩ := key h₀ h
  obtain ⟨k₁', k₂'⟩ := key h₀' h'
  rw [eR, eH] at k₁ k₂
  rcases le_or_gt ρ 1 with h₁ | h₁ <;> rcases le_or_gt ρ' 1 with h₁' | h₁'
  · obtain rfl : ρ = ρ' := (k₁ h₁).symm.trans (k₁' h₁')
    rw [foldHeight_of_le_one h₁, foldHeight_of_le_one h₁] at eH
    exact ⟨rfl, mul_left_cancel₀ h₀.ne' eH⟩
  · linarith [k₁ h₁, k₂' h₁']
  · linarith [k₁' h₁', k₂ h₁]
  · rw [foldHeight_of_one_le h₁.le, foldHeight_of_one_le h₁'.le] at eH
    subst eH
    refine ⟨?_, rfl⟩
    rcases le_total ρ 2 with h₂ | h₂ <;> rcases le_total ρ' 2 with h₂' | h₂'
    · rw [foldRadius_of_le_two h₁.le h₂, foldRadius_of_le_two h₁'.le h₂'] at eR
      nlinarith [abs_nonneg t]
    · rw [foldRadius_of_le_two h₁.le h₂, foldRadius_of_two_le h₂'] at eR
      nlinarith [abs_nonneg t]
    · rw [foldRadius_of_two_le h₂, foldRadius_of_le_two h₁'.le h₂'] at eR
      nlinarith [abs_nonneg t]
    · rwa [foldRadius_of_two_le h₂, foldRadius_of_two_le h₂'] at eR

/-- Every radius from `1` and height between `-1` and `1` is reached, except radius `1` with
height `0`. -/
theorem exists_fold_eq {R H : ℝ} (hR : 1 ≤ R) (hH : |H| ≤ 1) (hne : R ≠ 1 ∨ H ≠ 0) :
    ∃ ρ > (0 : ℝ), ∃ t : ℝ, |t| ≤ 1 ∧ foldRadius ρ t = R ∧ foldHeight ρ t = H := by
  rcases le_or_gt 2 R with h₂ | h₂
  · exact ⟨R, by linarith, H, hH, foldRadius_of_two_le h₂, foldHeight_of_one_le (by linarith)⟩
  rcases le_or_gt (|H| + 2 * (R - 1)) 1 with hv | hv
  · set v := |H| + 2 * (R - 1) with hvdef
    have hv0 : 0 < v := by
      rcases hne with h | h
      · linarith [abs_nonneg H, lt_of_le_of_ne hR (Ne.symm h)]
      · linarith [abs_pos.2 h]
    refine ⟨v, hv0, H / v, ?_, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hv0, div_le_one hv0]
      linarith
    · rw [foldRadius_of_le_one hv0.le hv, abs_div, abs_of_pos hv0]
      field_simp
      linarith
    · rw [foldHeight_of_le_one hv, mul_div_cancel₀ _ hv0.ne']
  · set c := (1 - |H|) / 2 with hc
    have h0 := abs_nonneg H
    have hc1 : 0 < 1 - c := by linarith
    set ρ := (R - 2 * c) / (1 - c) with hρ
    have h1 : 1 < ρ := by rw [hρ, lt_div_iff₀ hc1]; linarith
    have h3 : ρ ≤ 2 := by rw [hρ, div_le_iff₀ hc1]; linarith
    refine ⟨ρ, by linarith, H, hH, ?_, foldHeight_of_one_le h1.le⟩
    rw [foldRadius_of_le_two h1.le h3, ← hc]
    have : ρ * (1 - c) = R - 2 * c := by rw [hρ, div_mul_cancel₀ _ hc1.ne']
    linarith

variable {p p' : ℂ × ℝ}

/-- The norm of a folded point. -/
theorem norm_foldTube (hp : p.1 ≠ 0) (ht : |p.2| ≤ 1) :
    ‖(foldTube p).1‖ = foldRadius ‖p.1‖ p.2 := by
  have h := norm_pos_iff.2 hp
  rw [foldTube, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos
    (lt_of_lt_of_le one_pos (one_le_foldRadius ht)) h), div_mul_cancel₀ _ h.ne']

/-- Folded points lie outside the open unit disc. -/
theorem one_le_norm_foldTube (hp : p.1 ≠ 0) (ht : |p.2| ≤ 1) : 1 ≤ ‖(foldTube p).1‖ :=
  (one_le_foldRadius ht).trans_eq (norm_foldTube hp ht).symm

/-- The folded point is on the unit circle exactly over the ends of the closed disc. -/
theorem norm_foldTube_eq_one_iff (hp : p.1 ≠ 0) (ht : |p.2| ≤ 1) :
    ‖(foldTube p).1‖ = 1 ↔ ‖p.1‖ ≤ 1 ∧ |p.2| = 1 := by
  rw [norm_foldTube hp ht, foldRadius_eq_one_iff (norm_pos_iff.2 hp) ht]

/-- From the radius `2` nothing moves. -/
theorem foldTube_of_two_le (h : 2 ≤ ‖p.1‖) : foldTube p = p := by
  rw [foldTube, foldRadius_of_two_le h, foldHeight_of_one_le (by linarith),
    div_self (by linarith), one_smul]

/-- At the ends nothing moves outside the disc. -/
theorem foldTube_of_abs_eq_one (h : 1 ≤ ‖p.1‖) (ht : |p.2| = 1) : foldTube p = p := by
  rw [foldTube, foldRadius_of_abs_eq_one ht, max_eq_left h, foldHeight_of_one_le h,
    div_self (by linarith), one_smul]

/-- The ends of the disc go to the unit circle along the rays. -/
theorem foldTube_of_norm_le_one (h : ‖p.1‖ ≤ 1) (ht : |p.2| = 1) :
    foldTube p = (‖p.1‖⁻¹ • p.1, ‖p.1‖ * p.2) := by
  rw [foldTube, foldRadius_of_abs_eq_one ht, max_eq_right h, foldHeight_of_le_one h, one_div]

/-- The heights stay between `-1` and `1`. -/
theorem abs_foldTube_snd_le (ht : |p.2| ≤ 1) : |(foldTube p).2| ≤ 1 :=
  (abs_foldHeight_le (norm_nonneg _) ht).trans (min_le_right _ _)

/-- The fold is injective. -/
theorem injOn_foldTube : InjOn foldTube ({0}ᶜ ×ˢ Icc (-1 : ℝ) 1) := by
  rintro p ⟨hp, ht⟩ p' ⟨hp', ht'⟩ e
  have ha := abs_le.2 ht
  have ha' := abs_le.2 ht'
  have eR : foldRadius ‖p.1‖ p.2 = foldRadius ‖p'.1‖ p'.2 := by
    rw [← norm_foldTube hp ha, ← norm_foldTube hp' ha', e]
  obtain ⟨en, et⟩ := eq_of_fold_eq (norm_pos_iff.2 hp) (norm_pos_iff.2 hp') ha ha' eR
    (congrArg Prod.snd e)
  refine Prod.ext ?_ et
  have e₁ := congrArg Prod.fst e
  simp only [foldTube, en, et] at e₁
  exact smul_right_injective ℂ (div_pos (lt_of_lt_of_le one_pos (one_le_foldRadius ha'))
    (norm_pos_iff.2 hp')).ne' e₁

/-- The fold reaches every point outside the open unit disc off the middle circle of the seam. -/
theorem surjOn_foldTube {w : ℂ} {H : ℝ} (hw : 1 ≤ ‖w‖) (hH : |H| ≤ 1)
    (hne : ‖w‖ ≠ 1 ∨ H ≠ 0) :
    ∃ z ≠ (0 : ℂ), ∃ t ∈ Icc (-1 : ℝ) 1, foldTube (z, t) = (w, H) := by
  obtain ⟨ρ, hρ, t, ht, eR, eH⟩ := exists_fold_eq hw hH hne
  have hw0 : 0 < ‖w‖ := by linarith
  have hn : ‖(ρ / ‖w‖) • w‖ = ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρ hw0), div_mul_cancel₀ _ hw0.ne']
  refine ⟨(ρ / ‖w‖) • w, norm_pos_iff.1 (by rwa [hn]), t, abs_le.1 ht, ?_⟩
  rw [foldTube]
  simp only [hn, eR, eH, smul_smul]
  rw [show ‖w‖ / ρ * (ρ / ‖w‖) = 1 by field_simp, one_smul]

/-- The fold is continuous off the axis. -/
theorem continuousOn_foldTube : ContinuousOn foldTube {p : ℂ × ℝ | p.1 ≠ 0} := by
  have hc : Continuous fun p : ℂ × ℝ => foldRadius ‖p.1‖ p.2 := by
    unfold foldRadius
    fun_prop
  have hh : Continuous fun p : ℂ × ℝ => foldHeight ‖p.1‖ p.2 := by
    unfold foldHeight
    fun_prop
  exact (((hc.continuousOn.div (continuous_fst.norm.continuousOn)
    fun p hp => norm_ne_zero_iff.2 hp).smul continuousOn_fst).prodMk hh.continuousOn)

end BordismPresentation.ModularFunctor

end
