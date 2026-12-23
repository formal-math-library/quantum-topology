/-
The line with two loops one after the other, a singular long knot with two double points.
-/
import Canon.GaussDiagram.Formula.LongFiniteType
import Canon.Lemmas.GaussDiagram.Formula.KinkCurve
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The line with two loops

The line with two flat loops one after the other is a singular long knot with two double points,
where the line leaves the first double point for good before it comes to the second.

* `Published.LongKnot.twoLoops`: this singular long knot.
-/

noncomputable section

open Knot Knot.LongKnot Knot.LongKnot.Kink

open scoped ContDiff

namespace Published.LongKnot

/-- The bump function of the loops is at most two. -/
theorem bump_le_two (t : ℝ) : bump t ≤ 2 := by
  have h3 : (0 : ℝ) < 3 / 4 := by norm_num
  rw [bump, div_le_iff₀ (expNegInvGlue.pos_of_pos h3)]
  rcases le_or_gt (1 - t ^ 2) 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos h]
    exact mul_nonneg zero_le_two (expNegInvGlue.nonneg _)
  have he : Real.exp (1 / 3) ≤ 2 := by
    refine le_of_pow_le_pow_left₀ three_ne_zero zero_le_two ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  rw [expNegInvGlue, expNegInvGlue, if_neg (not_le.2 h), if_neg (not_le.2 h3)]
  calc Real.exp (-(1 - t ^ 2)⁻¹) ≤ Real.exp (1 / 3 + -(3 / 4)⁻¹) := by
        rw [Real.exp_le_exp]
        have := one_le_inv₀ h |>.2 (by nlinarith [sq_nonneg t])
        norm_num
        linarith
    _ ≤ 2 * Real.exp (-(3 / 4)⁻¹) := by
        rw [Real.exp_add]
        gcongr

/-- The line with two flat loops, one on each side of the origin. -/
def twoLoopsCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  curve 1 1 0 (t + 1) + curve 1 1 0 (t - 1) - line t

/-- On the left the curve is the first loop. -/
theorem twoLoopsCurve_of_nonpos {t : ℝ} (h : t ≤ 0) :
    twoLoopsCurve t = curve 1 1 0 (t + 1) - line 1 := by
  rw [twoLoopsCurve, curve_eq_axis 1 1 0 (t := t - 1) (le_abs.2 (Or.inr (by linarith)))]
  ext i
  fin_cases i <;> simp [line]
  ring

/-- On the right the curve is the second loop. -/
theorem twoLoopsCurve_of_nonneg {t : ℝ} (h : 0 ≤ t) :
    twoLoopsCurve t = curve 1 1 0 (t - 1) + line 1 := by
  rw [twoLoopsCurve, curve_eq_axis 1 1 0 (t := t + 1) (le_abs.2 (Or.inl (by linarith)))]
  ext i
  fin_cases i <;> simp [line]
  ring

/-- Before its end a loop has not reached the point where it leaves the axis for good. -/
theorem curve_zero_lt_one {t : ℝ} (h : t < 1) : curve 1 1 0 t 0 < 1 := by
  have h0 : curve 1 1 0 t 0 = t * (1 - bump t) := by simp [curve]
  rw [h0]
  rcases le_or_gt t (-1) with ht | ht
  · rw [bump_eq_zero (le_abs.2 (Or.inr (by linarith)))]
    linarith
  · have h1 := bump_nonneg t
    have h2 := bump_le_two t
    rcases le_or_gt 0 t with h3 | h3
    · nlinarith
    · nlinarith

/-- The first loop lies on the negative side. -/
theorem twoLoopsCurve_zero_neg {t : ℝ} (h : t < 0) : twoLoopsCurve t 0 < 0 := by
  have := curve_zero_lt_one (t := t + 1) (by linarith)
  rw [twoLoopsCurve_of_nonpos h.le, PiLp.sub_apply]
  simpa [line] using this

/-- The curve is nowhere on the positive side before the origin. -/
theorem twoLoopsCurve_zero_nonpos {t : ℝ} (h : t ≤ 0) : twoLoopsCurve t 0 ≤ 0 := by
  rcases h.lt_or_eq with h | rfl
  · exact (twoLoopsCurve_zero_neg h).le
  · rw [twoLoopsCurve_of_nonpos le_rfl, curve_eq_axis 1 1 0 (by simp)]
    simp [line]

/-- The second loop lies on the positive side. -/
theorem twoLoopsCurve_zero_pos {t : ℝ} (h : 0 < t) : 0 < twoLoopsCurve t 0 := by
  have h1 := curve_zero_lt_one (t := -(t - 1)) (by linarith)
  have h2 : curve 1 1 0 (-(t - 1)) 0 = -curve 1 1 0 (t - 1) 0 := by
    simp only [curve, bump_neg, PiLp.toLp_apply, Matrix.cons_val_zero]
    ring
  rw [twoLoopsCurve_of_nonneg h.le, PiLp.add_apply]
  simp only [line, PiLp.toLp_apply, Matrix.cons_val_zero]
  linarith

/-- The curve is smooth. -/
theorem contDiff_twoLoopsCurve : ContDiff ℝ ∞ twoLoopsCurve := by
  have hl : ContDiff ℝ ∞ line := by
    refine (contDiff_euclidean (𝕜 := ℝ)).2 fun i => ?_
    fin_cases i
    · exact contDiff_id
    · exact contDiff_const
    · exact contDiff_const
  exact ((contDiff_curve contDiff_const contDiff_const contDiff_const
    (contDiff_id.add contDiff_const)).add (contDiff_curve contDiff_const contDiff_const
      contDiff_const (contDiff_id.sub contDiff_const))).sub hl

/-- The velocity of the fixed line. -/
theorem hasDerivAt_line (t : ℝ) : HasDerivAt line (line 1) t := by
  have h : HasDerivAt (fun x : ℝ => ![x, 0, 0]) ![1, 0, 0] t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact hasDerivAt_id t
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
  exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt t h

/-- The velocity on the left of the origin is that of the first loop. -/
theorem deriv_twoLoopsCurve_of_nonpos {t : ℝ} (h : t ≤ 0) :
    deriv twoLoopsCurve t = velocity 1 1 0 (t + 1) := by
  have ht : 1 ≤ |t - 1| := le_abs.2 (Or.inr (by linarith))
  have h2 : velocity 1 1 0 (t - 1) = line 1 := by
    ext i
    fin_cases i <;> simp [velocity, line, bump_eq_zero ht, deriv_bump_eq_zero ht]
  have h3 := (((hasDerivAt_curve 1 1 0 (t + 1)).comp_add_const t 1).add
    ((hasDerivAt_curve 1 1 0 (t - 1)).comp_sub_const t 1)).sub (hasDerivAt_line t)
  rw [h2, add_sub_cancel_right] at h3
  exact h3.deriv

/-- The velocity on the right of the origin is that of the second loop. -/
theorem deriv_twoLoopsCurve_of_nonneg {t : ℝ} (h : 0 ≤ t) :
    deriv twoLoopsCurve t = velocity 1 1 0 (t - 1) := by
  have ht : 1 ≤ |t + 1| := le_abs.2 (Or.inl (by linarith))
  have h2 : velocity 1 1 0 (t + 1) = line 1 := by
    ext i
    fin_cases i <;> simp [velocity, line, bump_eq_zero ht, deriv_bump_eq_zero ht]
  have h3 := (((hasDerivAt_curve 1 1 0 (t + 1)).comp_add_const t 1).add
    ((hasDerivAt_curve 1 1 0 (t - 1)).comp_sub_const t 1)).sub (hasDerivAt_line t)
  rw [h2, add_sub_cancel_left] at h3
  exact h3.deriv

/-- The two parameters over the double point of a loop. -/
def loopEnd (b : Bool) : ℝ := if b then -(1 / 2) else 1 / 2

/-- A flat loop meets itself only at its double point. -/
theorem curve_eq_iff (s t : ℝ) :
    curve 1 1 0 s = curve 1 1 0 t ↔ s = t ∨ ∃ b, s = loopEnd b ∧ t = loopEnd !b := by
  constructor
  · intro h
    rcases eq_or_crossing one_ne_zero (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h)
        (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h) with h' | ⟨h', hs, hb⟩
    · exact Or.inl h'
    · rw [one_mul] at hb
      rcases eq_or_eq_neg_of_bump_eq (hb.trans bump_half.symm) hs with h2 | h2
      · exact Or.inr ⟨false, by simp [loopEnd, h2], by rw [h2] at h'; simp [loopEnd]; linarith⟩
      · exact Or.inr ⟨true, by simp [loopEnd, h2], by rw [h2] at h'; simp [loopEnd]; linarith⟩
  · rintro (rfl | ⟨b, rfl, rfl⟩)
    · rfl
    · have e : curve 1 1 0 (1 / 2) = curve 1 1 0 (-(1 / 2)) := by
        rw [curve, curve, bump_neg, bump_half]
        norm_num
      cases b
      · exact e
      · exact e.symm

/-- The centre of a loop. -/
def loopCentre (j : Fin 2) : ℝ := if j = 0 then -1 else 1

/-- The line with two flat loops one after the other: a singular long knot with two double points,
the second one met only after the first has been passed twice. -/
def twoLoops : SingularLongKnot 2 where
  toFun := twoLoopsCurve
  branch j b := loopCentre j + loopEnd b
  contDiff' := contDiff_twoLoopsCurve
  deriv_ne_zero' t := by
    have h (t : ℝ) := velocity_ne_zero (a := 1) (c := 0) one_ne_zero
      (Or.inl (by simpa using one_lt_bump_zero.ne')) t
    rcases le_total t 0 with ht | ht
    · rw [deriv_twoLoopsCurve_of_nonpos ht]
      exact h _
    · rw [deriv_twoLoopsCurve_of_nonneg ht]
      exact h _
  eq_iff' s t := by
    constructor
    · intro h
      have h0 : twoLoopsCurve s 0 = twoLoopsCurve t 0 := by rw [h]
      rcases le_or_gt s 0 with hs | hs <;> rcases le_or_gt t 0 with ht | ht
      · rw [twoLoopsCurve_of_nonpos hs, twoLoopsCurve_of_nonpos ht, sub_left_inj,
          curve_eq_iff] at h
        exact h.imp (fun h => by linarith) fun ⟨b, h, h'⟩ =>
          ⟨0, b, by simp [loopCentre]; linarith, by simp [loopCentre]; linarith⟩
      · exact absurd h0 ((twoLoopsCurve_zero_nonpos hs).trans_lt (twoLoopsCurve_zero_pos ht)).ne
      · exact absurd h0 ((twoLoopsCurve_zero_nonpos ht).trans_lt (twoLoopsCurve_zero_pos hs)).ne'
      · rw [twoLoopsCurve_of_nonneg hs.le, twoLoopsCurve_of_nonneg ht.le, add_left_inj,
          curve_eq_iff] at h
        exact h.imp (fun h => by linarith) fun ⟨b, h, h'⟩ =>
          ⟨1, b, by simp [loopCentre]; linarith, by simp [loopCentre]; linarith⟩
    · rintro (rfl | ⟨j, b, rfl, rfl⟩)
      · rfl
      · have h (b : Bool) : |loopEnd b| ≤ 1 / 2 := by cases b <;> simp [loopEnd, abs_of_pos]
        have h1 := abs_le.1 (h b)
        have h2 := abs_le.1 (h !b)
        have e := (curve_eq_iff (loopEnd b) (loopEnd !b)).2 (Or.inr ⟨b, rfl, rfl⟩)
        obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        · simp only [loopCentre, if_pos]
          rw [twoLoopsCurve_of_nonpos (by linarith), twoLoopsCurve_of_nonpos (by linarith),
            neg_add_cancel_comm, neg_add_cancel_comm, e]
        · simp only [loopCentre, one_ne_zero, if_false]
          rw [twoLoopsCurve_of_nonneg (by linarith), twoLoopsCurve_of_nonneg (by linarith),
            add_sub_cancel_left, add_sub_cancel_left, e]
  branch_injective' j b j' b' h := by
    fin_cases j <;> fin_cases j' <;> cases b <;> cases b' <;>
      simp [loopCentre, loopEnd] at h ⊢ <;> norm_num at h
  branch_lt' j := by simp [loopEnd]
  branch_strictMono' i j h := by
    fin_cases i <;> fin_cases j <;> simp [loopCentre] at h ⊢
  transversal' j := by
    have h : LinearIndependent ℝ ![velocity 1 1 0 (loopEnd true), velocity 1 1 0 (loopEnd false)] := by
      simp only [loopEnd, if_pos, Bool.false_eq_true, if_false]
      rw [velocity, velocity, deriv_bump_half, deriv_bump_neg_half, bump_neg, bump_half,
        LinearIndependent.pair_iff]
      intro p q h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      simp at h0 h1
      exact ⟨by linarith, by linarith⟩
    have h' (b : Bool) : |loopEnd b| ≤ 1 / 2 := by cases b <;> simp [loopEnd, abs_of_pos]
    have h1 := abs_le.1 (h' true)
    have h2 := abs_le.1 (h' false)
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · simp only [loopCentre, if_pos]
      rwa [deriv_twoLoopsCurve_of_nonpos (by linarith), deriv_twoLoopsCurve_of_nonpos (by linarith),
        neg_add_cancel_comm, neg_add_cancel_comm]
    · simp only [loopCentre, one_ne_zero, if_false]
      rwa [deriv_twoLoopsCurve_of_nonneg (by linarith), deriv_twoLoopsCurve_of_nonneg (by linarith),
        add_sub_cancel_left, add_sub_cancel_left]
  eq_line' := ⟨2, fun t ht => by
    have h1 : 1 ≤ |t + 1| := by
      have := abs_sub_abs_le_abs_sub t (-1)
      rw [abs_neg, abs_one, sub_neg_eq_add] at this
      linarith
    have h2 : 1 ≤ |t - 1| := by
      have := abs_sub_abs_le_abs_sub t 1
      rw [abs_one] at this
      linarith
    show twoLoopsCurve t = line t
    rw [twoLoopsCurve, curve_eq_axis 1 1 0 h1, curve_eq_axis 1 1 0 h2]
    ext i
    fin_cases i <;> simp [line]⟩

end Published.LongKnot
