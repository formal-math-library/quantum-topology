import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Numbers between labelled points of a line

Finitely many points of a line carry labels, points with smaller labels lying strictly below
points with larger ones.  For every `j` this file gives two numbers between the points with label
below `j` and the others, monotone in `j` and depending smoothly on the points: a soft maximum,
at a scale below all the gaps, of the points with label below `j` and of a number below all
points, moved up by the scale once and twice.

## Main results

* `TangleGeneral.DimensionZero.lt_bandLower`, `bandUpper_lt`: the numbers separate the points.
* `TangleGeneral.DimensionZero.bandLower_mono`, `contDiff_bandLower`: monotonicity and
  smoothness.
-/

open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionZero

variable {α : Type*} {T : Finset α} {c : α → ℕ} {x : α → ℝ}

/-- The pairs of points with increasing labels. -/
def orderedPairs (T : Finset α) (c : α → ℕ) : Finset (α × α) :=
  (T ×ˢ T).filter fun p => c p.1 < c p.2

/-- Membership in the pairs with increasing labels. -/
theorem mem_orderedPairs {p : α × α} :
    p ∈ orderedPairs T c ↔ p.1 ∈ T ∧ p.2 ∈ T ∧ c p.1 < c p.2 := by
  simp [orderedPairs, and_assoc]

/-- A scale below all gaps between points with increasing labels. -/
def bandScale (T : Finset α) (c : α → ℕ) (x : α → ℝ) : ℝ :=
  (((T.card : ℝ) + 3) * (1 + ∑ p ∈ orderedPairs T c, (x p.2 - x p.1)⁻¹))⁻¹

/-- A number below all points, with margin. -/
def bandBase (T : Finset α) (x : α → ℝ) : ℝ :=
  -2 - ∑ p ∈ T, √(x p ^ 2 + 1)

/-- The sum of exponentials of the points with label below `j`. -/
def bandSum (T : Finset α) (c : α → ℕ) (x : α → ℝ) (j : ℕ) : ℝ :=
  Real.exp (bandBase T x / bandScale T c x) +
    ∑ p ∈ T.filter fun p => c p < j, Real.exp (x p / bandScale T c x)

/-- The lower number of the band after the labels below `j`. -/
def bandLower (T : Finset α) (c : α → ℕ) (x : α → ℝ) (j : ℕ) : ℝ :=
  bandScale T c x * Real.log (bandSum T c x j) + bandScale T c x

/-- The upper number of the band after the labels below `j`. -/
def bandUpper (T : Finset α) (c : α → ℕ) (x : α → ℝ) (j : ℕ) : ℝ :=
  bandLower T c x j + bandScale T c x

/-- Points with smaller labels lie strictly below. -/
def IsLabelOrdered (T : Finset α) (c : α → ℕ) (x : α → ℝ) : Prop :=
  ∀ p ∈ T, ∀ q ∈ T, c p < c q → x p < x q

/-- One plus the sum of the inverse gaps is at least one. -/
theorem one_le_one_add_sum (h : IsLabelOrdered T c x) :
    1 ≤ 1 + ∑ p ∈ orderedPairs T c, (x p.2 - x p.1)⁻¹ :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun p hp => by
    obtain ⟨h₁, h₂, h₃⟩ := mem_orderedPairs.1 hp
    exact (inv_pos.2 (sub_pos.2 (h p.1 h₁ p.2 h₂ h₃))).le)

/-- The scale is positive. -/
theorem bandScale_pos (h : IsLabelOrdered T c x) : 0 < bandScale T c x := by
  have := one_le_one_add_sum h
  exact inv_pos.2 (mul_pos (by positivity) (by linarith))

/-- The scale times the number of points, with three more, is at most one. -/
theorem bandScale_mul_le_one (h : IsLabelOrdered T c x) :
    bandScale T c x * ((T.card : ℝ) + 3) ≤ 1 := by
  rw [bandScale, mul_inv, mul_comm ((T.card : ℝ) + 3)⁻¹, mul_assoc,
    inv_mul_cancel₀ (by positivity), mul_one]
  exact inv_le_one_of_one_le₀ (one_le_one_add_sum h)

/-- The scale times the number of points, with three more, is below each gap. -/
theorem bandScale_mul_le_sub (h : IsLabelOrdered T c x) {p q : α} (hp : p ∈ T) (hq : q ∈ T)
    (hc : c p < c q) : bandScale T c x * ((T.card : ℝ) + 3) ≤ x q - x p := by
  rw [bandScale, mul_inv, mul_comm ((T.card : ℝ) + 3)⁻¹, mul_assoc,
    inv_mul_cancel₀ (by positivity), mul_one]
  have hd := sub_pos.2 (h p hp q hq hc)
  refine inv_le_of_inv_le₀ hd ?_
  have hle := Finset.single_le_sum (f := fun r : α × α => (x r.2 - x r.1)⁻¹)
    (fun r hr => by
      obtain ⟨h₁, h₂, h₃⟩ := mem_orderedPairs.1 hr
      exact (inv_pos.2 (sub_pos.2 (h r.1 h₁ r.2 h₂ h₃))).le)
    (mem_orderedPairs.2 ⟨hp, hq, hc⟩ : (p, q) ∈ orderedPairs T c)
  simp only at hle
  linarith

/-- The base lies below every point by more than one. -/
theorem bandBase_add_one_lt {p : α} (hp : p ∈ T) : bandBase T x + 1 < x p := by
  have h₁ : -x p ≤ √(x p ^ 2 + 1) :=
    (neg_le_abs _).trans (Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith))
  have h₂ := Finset.single_le_sum (f := fun r => √(x r ^ 2 + 1))
    (fun r _ => Real.sqrt_nonneg _) hp
  simp only [bandBase]
  linarith

/-- The sum of exponentials is positive. -/
theorem bandSum_pos (j : ℕ) : 0 < bandSum T c x j :=
  add_pos_of_pos_of_nonneg (Real.exp_pos _) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

/-- A point with label below `j` lies below the band. -/
theorem lt_bandLower (h : IsLabelOrdered T c x) {p : α} (hp : p ∈ T) {j : ℕ} (hj : c p < j) :
    x p < bandLower T c x j := by
  have hε := bandScale_pos h
  have hle : Real.exp (x p / bandScale T c x) ≤ bandSum T c x j :=
    (Finset.single_le_sum (f := fun r => Real.exp (x r / bandScale T c x))
      (fun r _ => (Real.exp_pos _).le) (Finset.mem_filter.2 ⟨hp, hj⟩)).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)
  have := mul_le_mul_of_nonneg_left ((Real.le_log_iff_exp_le (bandSum_pos j)).2 hle) hε.le
  rw [mul_div_cancel₀ _ hε.ne'] at this
  simp only [bandLower]
  linarith

/-- A point with label from `j` on lies above the band. -/
theorem bandUpper_lt (h : IsLabelOrdered T c x) {q : α} (hq : q ∈ T) {j : ℕ} (hj : j ≤ c q) :
    bandUpper T c x j < x q := by
  have hε := bandScale_pos h
  let z := (x q - bandScale T c x * ((T.card : ℝ) + 3)) / bandScale T c x
  have hz : ∀ v, v + bandScale T c x * ((T.card : ℝ) + 3) ≤ x q →
      Real.exp (v / bandScale T c x) ≤ Real.exp z := fun v hv =>
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) hε.le)
  have hb : bandBase T x + bandScale T c x * ((T.card : ℝ) + 3) ≤ x q := by
    linarith [bandBase_add_one_lt (x := x) hq, bandScale_mul_le_one h]
  have hsum : bandSum T c x j ≤ ((T.card : ℝ) + 1) * Real.exp z := by
    have h₁ : ∑ p ∈ T.filter (fun p => c p < j), Real.exp (x p / bandScale T c x) ≤
        (T.card : ℝ) * Real.exp z := by
      refine (Finset.sum_le_sum fun p hp => hz (x p) ?_).trans ?_
      · obtain ⟨hp, hpj⟩ := Finset.mem_filter.1 hp
        linarith [bandScale_mul_le_sub h hp hq (hpj.trans_le hj)]
      · rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _)
          (Real.exp_pos _).le
    have h₂ := hz _ hb
    simp only [bandSum]
    linarith
  have hlog : Real.log (bandSum T c x j) ≤ (T.card : ℝ) + z := by
    refine (Real.log_le_log (bandSum_pos j) hsum).trans ?_
    rw [Real.log_mul (by positivity) (Real.exp_pos z).ne', Real.log_exp]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (T.card : ℝ) + 1 by positivity)
    linarith
  have := mul_le_mul_of_nonneg_left hlog hε.le
  rw [mul_add, mul_div_cancel₀ _ hε.ne'] at this
  simp only [bandUpper, bandLower]
  linarith

/-- The lower numbers increase with the label. -/
theorem bandLower_mono (h : IsLabelOrdered T c x) {i j : ℕ} (hij : i ≤ j) :
    bandLower T c x i ≤ bandLower T c x j := by
  refine add_le_add_left (mul_le_mul_of_nonneg_left (Real.log_le_log (bandSum_pos i) ?_)
    (bandScale_pos h).le) _
  refine add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
    fun _ _ _ => (Real.exp_pos _).le) _
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.trans_le hij⟩

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {y : α → E → ℝ}

/-- The scale depends smoothly on the points. -/
theorem contDiff_bandScale (hy : ∀ p ∈ T, ContDiff ℝ ∞ (y p))
    (h : ∀ e, IsLabelOrdered T c fun p => y p e) :
    ContDiff ℝ ∞ fun e => bandScale T c fun p => y p e := by
  refine ((contDiff_const.mul (contDiff_const.add (ContDiff.sum fun r hr => ?_))).inv
    fun e => ?_)
  · obtain ⟨h₁, h₂, h₃⟩ := mem_orderedPairs.1 hr
    exact ((hy _ h₂).sub (hy _ h₁)).inv fun e => (sub_pos.2 (h e _ h₁ _ h₂ h₃)).ne'
  · exact mul_ne_zero (by positivity) (by linarith [one_le_one_add_sum (h e)])

/-- The lower numbers depend smoothly on the points. -/
theorem contDiff_bandLower (hy : ∀ p ∈ T, ContDiff ℝ ∞ (y p))
    (h : ∀ e, IsLabelOrdered T c fun p => y p e) (j : ℕ) :
    ContDiff ℝ ∞ fun e => bandLower T c (fun p => y p e) j := by
  have hs := contDiff_bandScale hy h
  have hexp : ∀ {v : E → ℝ}, ContDiff ℝ ∞ v →
      ContDiff ℝ ∞ fun e => Real.exp (v e / bandScale T c fun p => y p e) :=
    fun hv => (hv.div hs fun e => (bandScale_pos (h e)).ne').exp
  refine (hs.mul ((ContDiff.add (hexp ?_) (ContDiff.sum fun p hp => hexp ?_)).log
    fun e => (bandSum_pos j).ne')).add hs
  · exact contDiff_const.sub (ContDiff.sum fun p hp =>
      (((hy p hp).pow 2).add contDiff_const).sqrt fun e => by positivity)
  · exact hy p (Finset.mem_filter.1 hp).1

/-- The upper numbers depend smoothly on the points. -/
theorem contDiff_bandUpper (hy : ∀ p ∈ T, ContDiff ℝ ∞ (y p))
    (h : ∀ e, IsLabelOrdered T c fun p => y p e) (j : ℕ) :
    ContDiff ℝ ∞ fun e => bandUpper T c (fun p => y p e) j :=
  (contDiff_bandLower hy h j).add (contDiff_bandScale hy h)

end Smooth

end TangleGeneral.DimensionZero
