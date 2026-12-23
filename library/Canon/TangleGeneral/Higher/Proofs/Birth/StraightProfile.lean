import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Configuration
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Straight lines of profiles

A profile with positive third derivative has at most one inflection, where its slope is least.  The
straight line between two profiles with one inflection keeps it, so it has critical points exactly
where the slope there is not positive, and their values lie between the outer ones of the two
profiles.  So a profile moves straight to the cubic with the same value, slope and inflection,
which is the standard family of cubics of a pair.

## Main definitions

* `TangleGeneral.Higher.inflectionCubic x₀ e c`: the cubic.
* `TangleGeneral.Higher.IsInflectedProfile μ x₀`: the profiles with the inflection `x₀`.

## Main results

* `TangleGeneral.Higher.IsInflectedProfile.blend`: straight lines keep the inflection.
* `TangleGeneral.Higher.IsInflectedProfile.exists_critical`: critical points on both sides.
* `TangleGeneral.Higher.IsInflectedProfile.blend_critical_mem`: the values on straight lines.
-/

open Set
open CobordismLow.Sites (pairProfile)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

/-- The cubic with inflection `x₀` and the value `e` and the slope `c` there. -/
def inflectionCubic (x₀ e c X : ℝ) : ℝ :=
  e + c * (X - x₀) + (X - x₀) ^ 3 / 2

/-- The standard cubics of a pair are such cubics. -/
theorem inflectionCubic_zero (t X : ℝ) :
    inflectionCubic 0 0 (-(3 * (1 - 2 * t)) / 2) X = pairProfile t X := by
  simp only [inflectionCubic, pairProfile]
  ring

/-- It depends smoothly on its numbers. -/
theorem contDiff_inflectionCubic :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ ↦ inflectionCubic q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  unfold inflectionCubic
  fun_prop

/-- A smooth profile with positive third derivative and an inflection at `x₀`. -/
structure IsInflectedProfile (μ : ℝ → ℝ) (x₀ : ℝ) : Prop where
  /-- The profile is three times differentiable. -/
  contDiff : ContDiff ℝ 3 μ
  /-- Its third derivative is positive. -/
  third : ∀ X, 0 < iteratedDeriv 3 μ X
  /-- The second derivative vanishes at the inflection. -/
  inflection : deriv (deriv μ) x₀ = 0

/-- The cubic has this inflection. -/
theorem isInflectedProfile_inflectionCubic (x₀ e c : ℝ) :
    IsInflectedProfile (inflectionCubic x₀ e c) x₀ ∧ deriv (inflectionCubic x₀ e c) x₀ = c ∧
      inflectionCubic x₀ e c x₀ = e := by
  have h₁ : deriv (inflectionCubic x₀ e c) = fun X ↦ c + 3 * (X - x₀) ^ 2 / 2 := funext fun X ↦ by
    have h := ((((hasDerivAt_id X).sub_const x₀).const_mul c).const_add e).add
      ((((hasDerivAt_id X).sub_const x₀).pow 3).div_const 2)
    refine h.deriv.trans ?_
    simp
  have h₂ : deriv (fun X : ℝ ↦ c + 3 * (X - x₀) ^ 2 / 2) = fun X ↦ 3 * (X - x₀) :=
    funext fun X ↦ by
      have h := (((((hasDerivAt_id X).sub_const x₀).pow 2).const_mul 3).div_const 2).const_add c
      refine h.deriv.trans ?_
      simp
      ring
  refine ⟨⟨by unfold inflectionCubic; fun_prop, fun X ↦ ?_, ?_⟩, by simp [h₁],
    by simp [inflectionCubic]⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h₁, h₂]
    simp
  · simp [h₁, h₂]

namespace IsInflectedProfile

variable {μ ν : ℝ → ℝ} {x₀ X Y t : ℝ} (h : IsInflectedProfile μ x₀) (h' : IsInflectedProfile ν x₀)
include h

/-- The derivative is twice differentiable. -/
theorem contDiff_deriv : ContDiff ℝ 2 (deriv μ) :=
  ContDiff.deriv' (n := 2) (by simpa [show (2 : WithTop ℕ∞) + 1 = 3 by norm_num] using h.contDiff)

/-- The second derivative increases. -/
theorem strictMono_deriv_deriv : StrictMono (deriv (deriv μ)) :=
  strictMono_of_deriv_pos fun X ↦ by simpa [iteratedDeriv_eq_iterate] using h.third X

/-- The slope increases after the inflection. -/
theorem strictMonoOn_deriv : StrictMonoOn (deriv μ) (Ici x₀) :=
  strictMonoOn_of_deriv_pos (convex_Ici x₀) h.contDiff_deriv.continuous.continuousOn fun X hX ↦ by
    rw [interior_Ici] at hX
    simpa [h.inflection] using h.strictMono_deriv_deriv hX

/-- The mirrored profile has the mirrored inflection. -/
theorem mirror : IsInflectedProfile (fun X ↦ -μ (-X)) (-x₀) ∧
    ∀ X, deriv (fun X ↦ -μ (-X)) X = deriv μ (-X) := by
  have h₁ : deriv (fun X ↦ -μ (-X)) = fun X ↦ deriv μ (-X) := funext fun X ↦ by
    simp [deriv.fun_neg, deriv_comp_neg]
  have h₂ : deriv (fun X ↦ deriv μ (-X)) = fun X ↦ -deriv (deriv μ) (-X) :=
    funext fun X ↦ deriv_comp_neg (deriv μ) X
  refine ⟨⟨(h.contDiff.comp contDiff_neg).neg, fun X ↦ ?_, ?_⟩, congrFun h₁⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h₁, h₂, deriv.fun_neg,
      deriv_comp_neg, neg_neg]
    simpa [iteratedDeriv_eq_iterate] using h.third (-X)
  · simp [h₁, deriv_comp_neg, h.inflection]

/-- **The slope is least at the inflection.** -/
theorem deriv_le (X : ℝ) : deriv μ x₀ ≤ deriv μ X := by
  rcases le_total x₀ X with hX | hX
  · exact h.strictMonoOn_deriv.monotoneOn self_mem_Ici hX hX
  · obtain ⟨hm, he⟩ := h.mirror
    simpa [he] using hm.strictMonoOn_deriv.monotoneOn self_mem_Ici (neg_le_neg hX) (neg_le_neg hX)

/-- A critical point after the inflection has the least value there. -/
theorem le_of_critical (hX : x₀ ≤ X) (hd : deriv μ X = 0) (hY : x₀ ≤ Y) : μ X ≤ μ Y := by
  have hc : Continuous μ := h.contDiff.continuous
  have hdiff : Differentiable ℝ μ := h.contDiff.differentiable (by simp)
  rcases le_total X Y with hXY | hXY
  · refine monotoneOn_of_deriv_nonneg (convex_Ici X) hc.continuousOn hdiff.differentiableOn
      (fun Z hZ ↦ ?_) self_mem_Ici hXY hXY
    rw [interior_Ici] at hZ
    exact hd ▸ (h.strictMonoOn_deriv hX (hX.trans hZ.le) hZ).le
  · refine antitoneOn_of_deriv_nonpos (convex_Icc x₀ X) hc.continuousOn hdiff.differentiableOn
      (fun Z hZ ↦ ?_) ⟨hY, hXY⟩ ⟨hX, le_rfl⟩ hXY
    rw [interior_Icc] at hZ
    exact hd ▸ (h.strictMonoOn_deriv hZ.1.le hX hZ.2).le

/-- A critical point before the inflection has the greatest value there. -/
theorem ge_of_critical (hX : X ≤ x₀) (hd : deriv μ X = 0) (hY : Y ≤ x₀) : μ Y ≤ μ X := by
  obtain ⟨hm, he⟩ := h.mirror
  simpa using hm.le_of_critical (neg_le_neg hX) (by rw [he, neg_neg, hd]) (neg_le_neg hY)

/-- **A profile with slope not positive at the inflection** has a critical point after it. -/
theorem exists_critical_ge (hc : deriv μ x₀ ≤ 0) : ∃ X, x₀ ≤ X ∧ deriv μ X = 0 := by
  set a := deriv (deriv μ) (x₀ + 1)
  have ha : 0 < a := by simpa [h.inflection] using h.strictMono_deriv_deriv (lt_add_one x₀)
  set Z := x₀ + 1 + |deriv μ (x₀ + 1)| / a with hZdef
  have hZ : x₀ + 1 ≤ Z := le_add_of_nonneg_right (div_nonneg (abs_nonneg _) ha.le)
  have hgrow : a * (Z - (x₀ + 1)) ≤ deriv μ Z - deriv μ (x₀ + 1) := by
    refine (convex_Ici (x₀ + 1)).mul_sub_le_image_sub_of_le_deriv
      h.contDiff_deriv.continuous.continuousOn
      (h.contDiff_deriv.differentiable two_ne_zero).differentiableOn (fun W hW ↦ ?_) _
      self_mem_Ici _ hZ hZ
    rw [interior_Ici] at hW
    exact (h.strictMono_deriv_deriv.monotone hW.le)
  have hpos : 0 ≤ deriv μ Z := by
    have e : a * (Z - (x₀ + 1)) = |deriv μ (x₀ + 1)| := by
      rw [hZdef, add_sub_cancel_left, mul_div_cancel₀ _ ha.ne']
    linarith [neg_abs_le (deriv μ (x₀ + 1))]
  obtain ⟨X, hX, hd⟩ := intermediate_value_Icc (by linarith : x₀ ≤ Z)
    h.contDiff_deriv.continuous.continuousOn ⟨hc, hpos⟩
  exact ⟨X, hX.1, hd⟩

/-- It then has critical points on both sides. -/
theorem exists_critical (hc : deriv μ x₀ ≤ 0) :
    (∃ X, X ≤ x₀ ∧ deriv μ X = 0) ∧ ∃ X, x₀ ≤ X ∧ deriv μ X = 0 := by
  obtain ⟨hm, he⟩ := h.mirror
  obtain ⟨X, hX, hd⟩ := hm.exists_critical_ge (by rwa [he, neg_neg])
  exact ⟨⟨-X, by linarith, by rwa [← he]⟩, h.exists_critical_ge hc⟩

/-- **With positive slope at the inflection** there is no critical point. -/
theorem deriv_ne_zero (hc : 0 < deriv μ x₀) (X : ℝ) : deriv μ X ≠ 0 :=
  (hc.trans_le (h.deriv_le X)).ne'

/-- **With slope zero at the inflection** it is the only critical point. -/
theorem deriv_eq_zero_iff (hc : deriv μ x₀ = 0) : deriv μ X = 0 ↔ X = x₀ := by
  refine ⟨fun hd ↦ ?_, fun e ↦ e ▸ hc⟩
  rcases lt_trichotomy X x₀ with hX | hX | hX
  · obtain ⟨hm, he⟩ := h.mirror
    have := hm.strictMonoOn_deriv self_mem_Ici (neg_lt_neg hX).le (neg_lt_neg hX)
    simp [he, hc, hd] at this
  · exact hX
  · have := h.strictMonoOn_deriv self_mem_Ici hX.le hX
    simp [hc, hd] at this

include h'

/-- The derivatives of a straight line of profiles. -/
theorem deriv_blend (t : ℝ) :
    deriv (fun X ↦ (1 - t) * μ X + t * ν X) = fun X ↦ (1 - t) * deriv μ X + t * deriv ν X :=
  funext fun X ↦ (((h.contDiff.differentiable (by simp) X).hasDerivAt.const_mul (1 - t)).add
    ((h'.contDiff.differentiable (by simp) X).hasDerivAt.const_mul t)).deriv

/-- **Straight lines keep the inflection.** -/
theorem blend (ht : t ∈ Icc (0 : ℝ) 1) :
    IsInflectedProfile (fun X ↦ (1 - t) * μ X + t * ν X) x₀ := by
  refine ⟨(contDiff_const.mul h.contDiff).add (contDiff_const.mul h'.contDiff), fun X ↦ ?_, ?_⟩
  · rw [show (fun X ↦ (1 - t) * μ X + t * ν X) = (fun X ↦ (1 - t) * μ X) + fun X ↦ t * ν X from rfl,
      iteratedDeriv_add (contDiff_const.mul h.contDiff).contDiffAt
        (contDiff_const.mul h'.contDiff).contDiffAt,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    exact (convex_Ioi (0 : ℝ)) (h.third X) (h'.third X) (sub_nonneg.2 ht.2) ht.1
      (sub_add_cancel 1 t)
  · have hd := (((h.contDiff_deriv.differentiable two_ne_zero) x₀).hasDerivAt.const_mul
      (1 - t)).fun_add (((h'.contDiff_deriv.differentiable two_ne_zero) x₀).hasDerivAt.const_mul t)
    rw [h.deriv_blend h', hd.deriv]
    simp [h.inflection, h'.inflection]

/-- **The critical values on a straight line** lie in each open interval which holds those of both
profiles, when these have slopes at the inflection which are not positive. -/
theorem blend_critical_mem (hc : deriv μ x₀ ≤ 0) (hc' : deriv ν x₀ ≤ 0) {lo hi : ℝ}
    (hμ : ∀ Y, deriv μ Y = 0 → μ Y ∈ Ioo lo hi) (hν : ∀ Y, deriv ν Y = 0 → ν Y ∈ Ioo lo hi)
    (ht : t ∈ Icc (0 : ℝ) 1) (hd : deriv (fun X ↦ (1 - t) * μ X + t * ν X) X = 0) :
    (1 - t) * μ X + t * ν X ∈ Ioo lo hi := by
  have hb := h.blend h' ht
  obtain ⟨⟨a, ha, hda⟩, b, hb', hdb⟩ := h.exists_critical hc
  obtain ⟨⟨a', ha', hda'⟩, b', hb'', hdb'⟩ := h'.exists_critical hc'
  have mem : ∀ {x y : ℝ}, x ∈ Ioo lo hi → y ∈ Ioo lo hi → (1 - t) * x + t * y ∈ Ioo lo hi :=
    fun {x y} hx hy ↦ (convex_Ioo lo hi) hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hlow : ∀ {Y}, x₀ ≤ Y → lo < μ Y ∧ lo < ν Y := fun hY ↦
    ⟨(hμ b hdb).1.trans_le (h.le_of_critical hb' hdb hY),
      (hν b' hdb').1.trans_le (h'.le_of_critical hb'' hdb' hY)⟩
  have hhigh : ∀ {Y}, Y ≤ x₀ → μ Y < hi ∧ ν Y < hi := fun hY ↦
    ⟨(h.ge_of_critical ha hda hY).trans_lt (hμ a hda).2,
      (h'.ge_of_critical ha' hda' hY).trans_lt (hν a' hda').2⟩
  have hmid := mem ⟨(hlow le_rfl).1, (hhigh le_rfl).1⟩ ⟨(hlow le_rfl).2, (hhigh le_rfl).2⟩
  rcases le_total x₀ X with hX | hX
  · refine ⟨(convex_Ioi lo) (hlow hX).1 (hlow hX).2 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t),
      ?_⟩
    exact (hb.le_of_critical hX hd le_rfl).trans_lt hmid.2
  · refine ⟨?_, (convex_Iio hi) (hhigh hX).1 (hhigh hX).2 (sub_nonneg.2 ht.2) ht.1
      (sub_add_cancel 1 t)⟩
    exact hmid.1.trans_le (hb.ge_of_critical hX hd le_rfl)

end IsInflectedProfile

end TangleGeneral.Higher
