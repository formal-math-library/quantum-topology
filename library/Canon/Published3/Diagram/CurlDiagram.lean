/-
The diagrams of the unknot with one crossing.
-/
import Canon.Diagram.Plane
import Canon.Lemmas.Diagram.PlaneCurves
import Canon.Lemmas.Diagram.PlaneDet
import Canon.Published3.Geometry.FigureEightCurve

/-!
# The curls

The figure-eight curve has a single double point.  With one of its two branches passing over the
other it is a diagram of the unknot with one crossing, a *curl*.

## Main definitions

* `Published3.curlDiagram`: the two diagrams of the unknot with one crossing on the figure-eight
  curve.
-/

open scoped ContDiff

namespace Published3

open Diagram

/-- The figure-eight curve has period `2π`. -/
theorem periodic_figureEightCurve : Function.Periodic figureEightCurve (2 * Real.pi) := fun t => by
  have h : Real.sin (2 * (t + 2 * Real.pi)) = Real.sin (2 * t) := by
    rw [show 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi]
  rw [figureEightCurve, Real.sin_add_two_pi, h, figureEightCurve]

/-- The velocity of the figure-eight curve. -/
theorem deriv_figureEightCurve (t : ℝ) :
    deriv figureEightCurve t = !₂[Real.cos t, 2 * Real.cos (2 * t)] := by
  refine (Knot.hasDerivAt_euclidean_iff.2 fun i => ?_).deriv
  fin_cases i
  · exact Real.hasDerivAt_sin t
  · exact (((hasDerivAt_id t).const_mul 2).sin).congr_deriv (by simp [mul_comm])

/-- The figure-eight curve passes through the origin at the zeros of the sine. -/
theorem figureEightCurve_eq_zero {t : ℝ} (h : Real.sin t = 0) : figureEightCurve t = 0 := by
  ext i
  fin_cases i
  · exact h
  · show Real.sin (2 * t) = 0
    rw [Real.sin_two_mul, h, mul_zero, zero_mul]

/-- Two different points of the circle with the same image on the figure-eight curve are `0` and
`π`. -/
theorem figureEightCurve_double_point {i j : Fin 1} {s t : ℝ}
    (h : figureEightCurve s = figureEightCurve t) (hne : ¬ SameParam i j s t) :
    Real.sin s = 0 ∧ Real.sin t = 0 ∧ Real.cos s = -Real.cos t ∧
      (Real.cos s = 1 ∨ Real.cos s = -1) := by
  have h0 : Real.sin s = Real.sin t := congrArg (· 0) h
  have h1 : Real.sin (2 * s) = Real.sin (2 * t) := congrArg (· 1) h
  rw [Real.sin_two_mul, Real.sin_two_mul] at h1
  refine kinkCurve_double_point ?_ fun hk => hne ⟨Subsingleton.elim i j, hk⟩
  ext k
  fin_cases k
  · exact h0
  · show Real.sin s * Real.cos s = Real.sin t * Real.cos t
    linarith

/-- The diagram of the unknot with one crossing, or **curl**, on the figure-eight curve.  The
crossing is positive if `positive` is true and negative otherwise: of the two branches through the
origin, the one that rises to the right passes over in the first case and the one that rises to the
left in the second.

See more: lipshitz-sarkar-khovanov-homotopy-type p.58 -/
noncomputable def curlDiagram (positive : Bool) : PlaneDiagram 1 where
  toFun _ := figureEightCurve
  contDiff' _ := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact Real.contDiff_sin
    · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  periodic' _ := periodic_figureEightCurve
  deriv_ne_zero' _ t h := by
    rw [deriv_figureEightCurve] at h
    have h0 : Real.cos t = 0 := congrArg (· 0) h
    have h1 : 2 * Real.cos (2 * t) = 0 := congrArg (· 1) h
    rw [Real.cos_two_mul, h0] at h1
    norm_num at h1
  transversal' i j s t h hne := by
    obtain ⟨hs, ht, hc, h1⟩ := figureEightCurve_double_point h hne
    refine linearIndependent_of_planeDet_ne_zero ?_
    rw [deriv_figureEightCurve, deriv_figureEightCurve]
    show Real.cos s * (2 * Real.cos (2 * t)) - 2 * Real.cos (2 * s) * Real.cos t ≠ 0
    rw [Real.cos_two_mul, Real.cos_two_mul, ← neg_eq_iff_eq_neg.2 hc]
    rcases h1 with h1 | h1 <;> rw [h1] <;> norm_num
  no_triple' i j k s t u h h' := by
    by_contra! hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    obtain ⟨hs, -, hc, -⟩ := figureEightCurve_double_point h h1
    obtain ⟨-, hu, hc', -⟩ := figureEightCurve_double_point h' h2
    exact h3 ⟨Subsingleton.elim i k,
      Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by rw [hc, hc', neg_neg]) (hs.trans hu.symm)⟩
  IsOver _ t := Real.cos t = if positive then 1 else -1
  isOver_periodic' _ t := by rw [Real.cos_add_two_pi]
  isOver_crossing' i s h := by
    have hs : Real.sin s = 0 := by
      have h3 := Real.sin_sq_add_cos_sq s
      rw [h] at h3
      cases positive <;> simpa using h3
    refine ⟨i, s + Real.pi, ?_, ?_⟩
    · rw [figureEightCurve_eq_zero hs, figureEightCurve_eq_zero (by rw [Real.sin_add_pi, hs, neg_zero])]
    · rintro ⟨-, m, hm⟩
      have h1 : Real.cos s = Real.cos (s + Real.pi) := by
        rw [← Real.cos_add_int_mul_two_pi (s + Real.pi) m, ← hm, add_sub_cancel]
      rw [Real.cos_add_pi, h] at h1
      cases positive <;> norm_num at h1
  isOver_xor' i j s t h hne := by
    obtain ⟨-, -, hc, h1⟩ := figureEightCurve_double_point h hne
    rw [← neg_eq_iff_eq_neg.2 hc]
    rcases h1 with h1 | h1 <;> rw [h1] <;> cases positive <;> norm_num

end Published3
