/-
Where the circle of a dot crosses a line of the second axis.
-/
import Canon.Trisection.Proofs.Evaluation.PlumbingDot

/-!
# The crossings of a circle of a dot with lines across it

An offset of absolute value below one is taken once on each of the two half circles, the offsets
decreasing along the upper half, around the parameter one half, and increasing along the other.

## Main results

* `HandleCalculus.exists_dotOffset_eq`: an offset is taken on either half.
* `HandleCalculus.strictAntiOn_dotOffset`, `HandleCalculus.strictMonoOn_dotOffset`: once.
-/

noncomputable section

open Set
open scoped Real

namespace HandleCalculus

/-- An offset below one has a small sine. -/
theorem abs_sin_lt_of_abs_dotOffset_lt {θ : ℝ} (h : |dotOffset θ| < 1) :
    |Real.sin θ| < 2 / 5 := by
  by_contra hc
  have h1 := Real.abs_sin_le_one θ
  have hs := sq_abs (Real.sin θ)
  rw [dotOffset, Real.cos_sq', abs_mul,
    abs_of_nonneg (show 0 ≤ 1 + 2 * (1 - Real.sin θ ^ 2) by nlinarith)] at h
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ 2 * |Real.sin θ| ^ 2 + 2 * |Real.sin θ| - 1 by
    nlinarith [not_lt.1 hc])]

/-- An offset below one keeps off the middle heights. -/
theorem half_lt_abs_cos_of_abs_dotOffset_lt {θ : ℝ} (h : |dotOffset θ| < 1) :
    1 / 2 < |Real.cos θ| := by
  by_contra hc
  exact absurd (one_le_abs_dotOffset (not_lt.1 hc)) (not_le.2 h)

/-- The offset grows with the sine as long as this is small. -/
theorem dotOffset_lt_of_sin_lt {θ θ' : ℝ} (h : |Real.sin θ| ≤ 2 / 5) (h' : |Real.sin θ'| ≤ 2 / 5)
    (hlt : Real.sin θ < Real.sin θ') : dotOffset θ < dotOffset θ' := by
  rw [dotOffset, dotOffset, Real.cos_sq', Real.cos_sq']
  obtain ⟨a, b⟩ := abs_le.1 h
  obtain ⟨a', b'⟩ := abs_le.1 h'
  nlinarith [mul_pos (sub_pos.2 hlt)
    (show 0 < 3 - 2 * (Real.sin θ ^ 2 + Real.sin θ * Real.sin θ' + Real.sin θ' ^ 2) by nlinarith)]

/-- The parameters at which the offset is below one, on the half about `c` turns. -/
def dotHalf (c : ℝ) : Set ℝ := {t | t ∈ Icc (c - 1 / 4) (c + 1 / 4) ∧ |dotOffset (2 * π * t)| < 1}

/-- On the upper half the offset decreases. -/
theorem strictAntiOn_dotOffset :
    StrictAntiOn (fun t => dotOffset (2 * π * t)) (dotHalf (1 / 2)) := by
  rintro s ⟨hs, hs'⟩ t ⟨ht, ht'⟩ hst
  refine dotOffset_lt_of_sin_lt (abs_sin_lt_of_abs_dotOffset_lt ht').le
    (abs_sin_lt_of_abs_dotOffset_lt hs').le ?_
  rw [← Real.sin_pi_sub (2 * π * t), ← Real.sin_pi_sub (2 * π * s)]
  apply Real.strictMonoOn_sin <;>
    first
    | (constructor <;> nlinarith [Real.pi_pos, hs.1, hs.2, ht.1, ht.2])
    | nlinarith [Real.pi_pos]

/-- On the other half it increases. -/
theorem strictMonoOn_dotOffset : StrictMonoOn (fun t => dotOffset (2 * π * t)) (dotHalf 1) := by
  rintro s ⟨hs, hs'⟩ t ⟨ht, ht'⟩ hst
  refine dotOffset_lt_of_sin_lt (abs_sin_lt_of_abs_dotOffset_lt hs').le
    (abs_sin_lt_of_abs_dotOffset_lt ht').le ?_
  rw [← Real.sin_sub_two_pi (2 * π * t), ← Real.sin_sub_two_pi (2 * π * s)]
  apply Real.strictMonoOn_sin <;>
    first
    | (constructor <;> nlinarith [Real.pi_pos, hs.1, hs.2, ht.1, ht.2])
    | nlinarith [Real.pi_pos]

/-- An offset below one is taken on the upper and on the lower half. -/
theorem exists_dotOffset_eq {x : ℝ} (hx : |x| < 1) :
    (∃ t ∈ Ioo (1 / 4 : ℝ) (3 / 4), dotOffset (2 * π * t) = x) ∧
      ∃ t ∈ Ioo (3 / 4 : ℝ) (5 / 4), dotOffset (2 * π * t) = x := by
  have hc : Continuous fun t => dotOffset (2 * π * t) := by unfold dotOffset; fun_prop
  have h1 : dotOffset (2 * π * (1 / 4)) = 1 := by
    rw [show 2 * π * (1 / 4) = π / 2 by ring]; simp [dotOffset]
  have h3 : dotOffset (2 * π * (3 / 4)) = -1 := by
    rw [show 2 * π * (3 / 4) = π / 2 + π by ring]
    simp [dotOffset, Real.sin_add_pi, Real.cos_add_pi]
  have h5 : dotOffset (2 * π * (5 / 4)) = 1 := by
    rw [show 2 * π * (5 / 4) = π / 2 + 2 * π by ring]
    simp [dotOffset, Real.sin_add_two_pi, Real.cos_add_two_pi]
  obtain ⟨hl, hr⟩ := abs_lt.1 hx
  exact ⟨intermediate_value_Ioo' (by norm_num) hc.continuousOn (by rw [h1, h3]; exact ⟨hl, hr⟩),
    intermediate_value_Ioo (by norm_num) hc.continuousOn (by rw [h3, h5]; exact ⟨hl, hr⟩)⟩

/-- A parameter with an offset below one is on the upper half exactly when its cosine is
negative. -/
theorem mem_dotHalf_of_abs_lt {t : ℝ} (ht : t ∈ Ioc (1 / 4 : ℝ) (5 / 4))
    (h : |dotOffset (2 * π * t)| < 1) :
    t ∈ dotHalf (1 / 2) ∧ Real.cos (2 * π * t) < -(1 / 2) ∨
      t ∈ dotHalf 1 ∧ 1 / 2 < Real.cos (2 * π * t) := by
  have hc := lt_abs.1 (half_lt_abs_cos_of_abs_dotOffset_lt h)
  rcases le_or_gt t (3 / 4) with ht' | ht'
  · refine .inl ⟨⟨⟨by linarith [ht.1], by linarith⟩, h⟩, ?_⟩
    have : Real.cos (2 * π * t) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le
      (by nlinarith [Real.pi_pos, ht.1]) (by nlinarith [Real.pi_pos])
    rcases hc with hc | hc <;> linarith
  · refine .inr ⟨⟨⟨by linarith, by linarith [ht.2]⟩, h⟩, ?_⟩
    have : 0 ≤ Real.cos (2 * π * t) := by
      rw [← Real.cos_sub_two_pi]
      exact Real.cos_nonneg_of_mem_Icc
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos, ht.2]⟩
    rcases hc with hc | hc <;> linarith

end HandleCalculus
