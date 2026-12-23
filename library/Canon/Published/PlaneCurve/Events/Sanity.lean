/-
Tests for the events in one-parameter families of plane curves.
-/
import Canon.Published.PlaneCurve.Events
import Canon.Lemmas.Links.PlaneCurve.PolynomialCurve
import Canon.GaussDiagram.Formula.LongKnot
import Mathlib

/-!
# Tests for the events in one-parameter families of plane curves

* Each event occurs in a family of curves with polynomial coordinates.  In the first family a loop
  is born, in the second two double points are born, and the third passes through a triple point.
* A family in which only the parametrisation of a curve changes has no event.  Neither has a family
  with a corner in the time, a degenerate cusp, touching branches of equal curvature, a quadruple
  point, or two singularities at the same time.
* The projection of a family of long knots has no event at a time when it is regular, and two events
  of different kinds do not occur at the same time.
-/

namespace Published.PlaneCurve

namespace EventsSanity

open Polynomial
open scoped ContDiff

/-- Example. The family `(t², t³ - u t)` has a cusp event at the time `0`. -/
theorem isCuspEvent_loop : IsCuspEvent (fun u t => !₂[t ^ 2, t ^ 3 - u * t]) 0 := by
  have hc : (fun u t => (!₂[t ^ 2, t ^ 3 - u * t] : EuclideanSpace ℝ (Fin 2))) =
      fun u => polynomialCurve (X ^ 2) (X ^ 3 - C u * X) := by simp [polynomialCurve, funext_iff]
  have h1 (u t : ℝ) : deriv (polynomialCurve (X ^ 2) (X ^ 3 - C u * X)) t =
      !₂[2 * t, 3 * t ^ 2 - u] := by
    simp [deriv_polynomialCurve, polynomialCurve]
    norm_num
  have inj (s t : ℝ) (h : polynomialCurve (X ^ 2) (X ^ 3 - C 0 * X) s =
      polynomialCurve (X ^ 2) (X ^ 3 - C 0 * X) t) : s = t := by
    have h' : s ^ 3 = t ^ 3 := by simpa [polynomialCurve] using congrArg (· 1) h
    exact (Odd.strictMono_pow (by decide)).injective h'
  rw [hc]
  refine ⟨?_, fun s t hst h => absurd (inj s t h) hst, fun s t u h _ => Or.inl (inj s t h), 0,
    fun t => ?_, ?_, ?_⟩
  · rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp [polynomialCurve] <;> fun_prop
  · rw [h1, ← sub_zero t]
    constructor
    · intro h
      simpa using congrArg (· 0) h
    · intro h
      ext i
      fin_cases i <;> simp_all
  · rw [linearIndependent_iff_det_ne_zero]
    simp [deriv_polynomialCurve, polynomialCurve]
    norm_num
  · have h2 : (fun u => deriv (polynomialCurve (X ^ 2) (X ^ 3 - C u * X)) 0) =
        polynomialCurve 0 (-X) := by
      funext u
      rw [h1]
      simp [polynomialCurve]
    rw [h2, deriv_polynomialCurve, linearIndependent_iff_det_ne_zero]
    simp [deriv_polynomialCurve, polynomialCurve]

/-- Example. The family `(t², t ((t² - 1)² - u))` has a tangency event at the time `0`. -/
theorem isTangencyEvent_touch :
    IsTangencyEvent (fun u t => !₂[t ^ 2, t * ((t ^ 2 - 1) ^ 2 - u)]) 0 := by
  let c (u t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[t ^ 2, t * ((t ^ 2 - 1) ^ 2 - u)]
  have h0 : c 0 = touchCurve := funext fun t => by simp only [c, touchCurve_apply, sub_zero]
  change IsTangencyEvent c 0
  unfold IsTangencyEvent
  rw [h0]
  refine ⟨?_, fun t h => ?_, fun s t u h h' => ?_, 1, -1, by norm_num, ?_, fun s t hst h => ?_,
    ⟨-1, ?_, ?_⟩, ?_⟩
  · rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp [c] <;> fun_prop
  · rw [deriv_touchCurve] at h
    have ht : t = 0 := by simpa using congrArg (· 0) h
    simpa [ht] using congrArg (· 1) h
  · by_cases hst : s = t
    · exact Or.inl hst
    · by_cases htu : t = u
      · exact Or.inr (Or.inl htu)
      · exact Or.inr (Or.inr (by
          rw [(eq_of_touchCurve_eq hst h).1, (eq_of_touchCurve_eq htu h').1, neg_neg]))
  · rw [touchCurve_apply, touchCurve_apply]
    norm_num
  · left
    rw [h, touchCurve_apply, touchCurve_apply, (eq_of_touchCurve_eq hst h).2]
    norm_num
  · rw [deriv_touchCurve, deriv_touchCurve]
    ext i
    fin_cases i <;> norm_num
  · rw [linearIndependent_iff_det_ne_zero, deriv_touchCurve, deriv_two_touchCurve,
      deriv_two_touchCurve]
    norm_num
  · have h2 : (fun u : ℝ => (!₂[1 ^ 2, 1 * ((1 ^ 2 - 1) ^ 2 - u)] : EuclideanSpace ℝ (Fin 2)) -
        !₂[(-1) ^ 2, -1 * (((-1) ^ 2 - 1) ^ 2 - u)]) = polynomialCurve 0 (C (-2) * X) := by
      funext u
      ext i
      fin_cases i <;> simp [polynomialCurve]
      ring
    rw [h2, deriv_touchCurve, deriv_polynomialCurve, linearIndependent_iff_det_ne_zero]
    simp [polynomialCurve]

/-- Example. The family `(t³ - t, t⁴ - (1 - u) t²)` has a triple event at the time `0`. -/
theorem isTripleEvent_cross :
    IsTripleEvent (fun u t => !₂[t ^ 3 - t, t ^ 4 - (1 - u) * t ^ 2]) 0 := by
  let c (u t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[t ^ 3 - t, t ^ 4 - (1 - u) * t ^ 2]
  have h0 : c 0 = crossCurve := funext fun t => by
    simp only [c, crossCurve_apply]
    ring_nf
  change IsTripleEvent c 0
  unfold IsTripleEvent
  rw [h0]
  refine ⟨?_, deriv_crossCurve_ne_zero, fun s t => linearIndependent_deriv_crossCurve, 0,
    ncard_crossCurve_preimage, fun s t u h h' => ?_, ?_⟩
  · rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp [c] <;> fun_prop
  · by_cases hst : s = t
    · exact Or.inl hst
    · exact Or.inr (Or.inr (Or.inr (h.trans (crossCurve_eq_zero_of_eq hst h))))
  · rintro ⟨w, hw⟩
    have h2 (t : ℝ) (ht : crossCurve t = 0) :
        ∃ r : ℝ, r * (3 * t ^ 2 - 1) = w 0 ∧ r * (4 * t ^ 3 - 2 * t) = w 1 - t ^ 2 := by
      have h3 : (fun u : ℝ => (!₂[t ^ 3 - t, t ^ 4 - (1 - u) * t ^ 2] : EuclideanSpace ℝ (Fin 2))) =
          polynomialCurve (C (t ^ 3 - t)) (C (t ^ 4 - t ^ 2) + C (t ^ 2) * X) := by
        funext u
        simp [polynomialCurve]
        ring
      have h4 := hw t ht
      rw [h3, deriv_crossCurve, deriv_polynomialCurve, derivative_C, derivative_add, derivative_C,
        derivative_C_mul, derivative_X, Submodule.mem_span_singleton] at h4
      obtain ⟨r, hr⟩ := h4
      refine ⟨r, ?_, ?_⟩
      · simpa [polynomialCurve] using congrArg (· 0) hr
      · simpa [polynomialCurve] using congrArg (· 1) hr
    obtain ⟨r, hr, hr'⟩ := h2 0 (crossCurve_eq_zero_iff.2 (Or.inr (Or.inl rfl)))
    obtain ⟨s, hs, hs'⟩ := h2 1 (crossCurve_eq_zero_iff.2 (Or.inr (Or.inr rfl)))
    obtain ⟨t, ht, ht'⟩ := h2 (-1) (crossCurve_eq_zero_iff.2 (Or.inl rfl))
    norm_num at hr hr' hs hs' ht ht'
    linarith

/-- Property. The curve `(t², t³ - u t)` has a double point for `u > 0` only: at the time `0` a loop
is born. -/
theorem exists_double_loop_iff (u : ℝ) :
    (∃ s t : ℝ, s ≠ t ∧ (!₂[s ^ 2, s ^ 3 - u * s] : EuclideanSpace ℝ (Fin 2)) =
      !₂[t ^ 2, t ^ 3 - u * t]) ↔ 0 < u := by
  constructor
  · rintro ⟨s, t, hst, h⟩
    have h1 : s ^ 2 = t ^ 2 := congrArg (· 0) h
    have h2 : s ^ 3 - u * s = t ^ 3 - u * t := congrArg (· 1) h
    obtain rfl := (sq_eq_sq_iff_eq_or_eq_neg.1 h1).resolve_left hst
    have ht : t ≠ 0 := fun h0 => hst (by simp [h0])
    have h3 : t * (t ^ 2 - u) = 0 := by linarith
    have h4 := (mul_eq_zero.1 h3).resolve_left ht
    have := sq_pos_of_ne_zero ht
    linarith
  · intro hu
    refine ⟨√u, -√u, ?_, ?_⟩
    · have := Real.sqrt_pos.2 hu
      linarith [this]
    · have h : √u ^ 3 = u * √u := by rw [pow_succ, Real.sq_sqrt hu.le]
      have h' : (-√u) ^ 3 = -(u * √u) := by rw [← h]; ring
      rw [neg_sq, h, h']
      simp

/-- Property. At every time except `0` the curve `(t³ - t, t⁴ - (1 - u) t²)` has no triple point. -/
theorem eq_or_eq_of_cross_eq {u r s t : ℝ} (hu : u ≠ 0)
    (h : (!₂[r ^ 3 - r, r ^ 4 - (1 - u) * r ^ 2] : EuclideanSpace ℝ (Fin 2)) =
      !₂[s ^ 3 - s, s ^ 4 - (1 - u) * s ^ 2])
    (h' : (!₂[s ^ 3 - s, s ^ 4 - (1 - u) * s ^ 2] : EuclideanSpace ℝ (Fin 2)) =
      !₂[t ^ 3 - t, t ^ 4 - (1 - u) * t ^ 2]) : r = s ∨ s = t ∨ r = t := by
  have h0 : r ^ 3 - r = s ^ 3 - s := congrArg (· 0) h
  have h1 : r ^ 4 - (1 - u) * r ^ 2 = s ^ 4 - (1 - u) * s ^ 2 := congrArg (· 1) h
  have h0' : s ^ 3 - s = t ^ 3 - t := congrArg (· 0) h'
  have h1' : s ^ 4 - (1 - u) * s ^ 2 = t ^ 4 - (1 - u) * t ^ 2 := congrArg (· 1) h'
  by_cases hrs : r = s
  · exact Or.inl hrs
  by_cases hst : s = t
  · exact Or.inr (Or.inl hst)
  have h2 : (r - s) * (s ^ 3 - s + u * (r + s)) = 0 := by linear_combination h1 - r * h0
  have h3 : (s - t) * (s ^ 3 - s + u * (s + t)) = 0 := by linear_combination h1' - t * h0'
  have h4 := (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hrs)
  have h5 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hst)
  have h6 : u * (r - t) = 0 := by linarith
  exact Or.inr (Or.inr (sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_left hu)))

/-- Non-example. A family in which only the parametrisation of a curve changes has no cusp event. -/
theorem not_isCuspEvent_reparametrization (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (k e : ℝ) :
    ¬ IsCuspEvent (fun u t => γ (t + k * u)) e := by
  rintro ⟨-, -, -, a, -, -, h⟩
  have h1 (u : ℝ) : deriv (fun t => γ (t + k * u)) = fun t => deriv γ (t + k * u) :=
    funext fun t => deriv_comp_add_const ..
  have h3 : (fun u => deriv (fun t => γ (t + k * u)) a) = fun u => deriv γ (a + k * u) := by
    simp only [h1]
  have h4 : deriv^[2] (fun t => γ (t + k * e)) a = deriv (deriv γ) (a + k * e) := by
    rw [Function.iterate_succ_apply, Function.iterate_one, h1, deriv_comp_add_const]
  rw [h3, h4, deriv_comp_mul_left k (fun v => deriv γ (a + v)), deriv_comp_const_add] at h
  exact not_linearIndependent_smul _ _ h

/-- Non-example. A family in which only the parametrisation of a curve changes has no tangency
event. -/
theorem not_isTangencyEvent_reparametrization (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (k e : ℝ) :
    ¬ IsTangencyEvent (fun u t => γ (t + k * u)) e := by
  rintro ⟨hc, -, -, a, b, -, -, -, ⟨r, hr, -⟩, h⟩
  have hγ : Differentiable ℝ γ := by
    have : ContDiff ℝ ∞ fun t : ℝ => γ (t + k * 0) :=
      hc.comp (contDiff_const.prodMk contDiff_id)
    simpa using this.differentiable (by simp)
  have hd (t : ℝ) : DifferentiableAt ℝ (fun u => γ (t + k * u)) e := by fun_prop
  have h2 (t : ℝ) : deriv (fun u => γ (t + k * u)) e = k • deriv γ (t + k * e) := by
    rw [deriv_comp_mul_left k (fun v => γ (t + v)), deriv_comp_const_add]
  rw [deriv_comp_add_const, deriv_comp_add_const] at hr
  rw [deriv_fun_sub (hd a) (hd b), h2, h2, hr, smul_smul, ← sub_smul, deriv_comp_add_const] at h
  exact not_linearIndependent_smul _ _ h

/-- Non-example. A family in which only the parametrisation of a curve changes has no triple
event. -/
theorem not_isTripleEvent_reparametrization (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (k e : ℝ) :
    ¬ IsTripleEvent (fun u t => γ (t + k * u)) e := by
  rintro ⟨-, -, -, p, -, -, h⟩
  refine h ⟨0, fun t _ => ?_⟩
  rw [deriv_comp_mul_left k (fun v => γ (t + v)), deriv_comp_const_add, deriv_comp_add_const,
    zero_sub, ← neg_smul]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- Non-example. A smooth family whose curves are moved by `|u - k| v`, with a corner at the time
`k`, has no event. -/
theorem not_event_of_corner {c : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 p.2) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (k e : ℝ) : ¬ IsCuspEvent (fun u t => c u t + |u - k| • v) e ∧
      ¬ IsTangencyEvent (fun u t => c u t + |u - k| • v) e ∧
      ¬ IsTripleEvent (fun u t => c u t + |u - k| • v) e := by
  have key : ¬ ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 p.2 + |p.1 - k| • v := by
    intro h
    have h1 : ContDiff ℝ ∞ fun u : ℝ => |u| * ‖v‖ ^ 2 := by
      have h2 := ((h.sub hc).comp
        ((contDiff_id.add contDiff_const).prodMk contDiff_const : ContDiff ℝ ∞ fun u : ℝ =>
          (u + k, (0 : ℝ)))).inner ℝ (contDiff_const (c := v))
      simpa [Function.comp_def, inner_smul_left] using h2
    have h2 : ContDiff ℝ ∞ fun u : ℝ => |u| := by
      have := h1.mul (contDiff_const (c := (‖v‖ ^ 2)⁻¹))
      simpa [mul_assoc, hv] using this
    exact not_differentiableAt_abs_zero (h2.differentiable (by simp) 0)
  exact ⟨fun h => key h.1, fun h => key h.1, fun h => key h.1⟩

/-- Non-example. The cusp of the curve `(t², t⁵)` is degenerate, as its second and its third
derivative are dependent, so that the family `(t², t⁵ - u t)` has no cusp event. -/
theorem not_isCuspEvent_degenerate : ¬ IsCuspEvent (fun u t => !₂[t ^ 2, t ^ 5 - u * t]) 0 := by
  rintro ⟨-, -, -, a, ha, h, -⟩
  have hc : (fun t : ℝ => (!₂[t ^ 2, t ^ 5 - 0 * t] : EuclideanSpace ℝ (Fin 2))) =
      polynomialCurve (X ^ 2) (X ^ 5) := by simp [polynomialCurve, funext_iff]
  beta_reduce at ha h
  rw [hc] at ha h
  obtain rfl := (ha 0).1 (by ext i; fin_cases i <;> simp [deriv_polynomialCurve, polynomialCurve])
  rw [linearIndependent_iff_det_ne_zero] at h
  simp [deriv_polynomialCurve, polynomialCurve] at h

/-- Non-example. The two branches of the curve `(t², t (t² - 1)³)` at the point `(1, 0)` have the
same curvature, so that the family `(t², t ((t² - 1)³ - u))` has no tangency event. -/
theorem not_isTangencyEvent_osculating :
    ¬ IsTangencyEvent (fun u t => !₂[t ^ 2, t * ((t ^ 2 - 1) ^ 3 - u)]) 0 := by
  rintro ⟨-, -, -, a, b, hab, hc, -, ⟨r, -, h⟩, -⟩
  have h0 : (fun t : ℝ => (!₂[t ^ 2, t * ((t ^ 2 - 1) ^ 3 - 0)] : EuclideanSpace ℝ (Fin 2))) =
      polynomialCurve (X ^ 2) (X * (X ^ 2 - 1) ^ 3) := by simp [polynomialCurve, funext_iff]
  beta_reduce at hc h
  rw [h0] at h
  have h1 : a ^ 2 = b ^ 2 := congrArg (· 0) hc
  have h2 : a * ((a ^ 2 - 1) ^ 3 - 0) = b * ((b ^ 2 - 1) ^ 3 - 0) := congrArg (· 1) hc
  rw [h1, ← sub_eq_zero, ← sub_mul, mul_eq_zero, or_iff_right (sub_ne_zero.2 hab), sub_zero,
    pow_eq_zero_iff three_ne_zero] at h2
  rw [linearIndependent_iff_det_ne_zero] at h
  refine h ?_
  simp [deriv_polynomialCurve, polynomialCurve, derivative_pow, h1, h2]

/-- Non-example. A quadruple point is no triple point. -/
theorem not_isTripleEvent_quadruple :
    ¬ IsTripleEvent (fun u t => !₂[(t ^ 2 - 1) * (t ^ 2 - 4),
      t * ((t ^ 2 - 1) * (t ^ 2 - 4)) + u * t ^ 2]) 0 := by
  rintro ⟨-, -, -, p, hp, h, -⟩
  have h1 := h 1 (-1) 2 (by norm_num) (by norm_num)
  norm_num at h1
  have h2 : ({1, -1, 2, -2} : Finset ℝ).card ≤ 3 := by
    rw [← hp, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Set.finite_of_ncard_ne_zero (by omega))
    rw [← h1]
    simp [Set.insert_subset_iff]
    norm_num
  norm_num [Finset.card_insert_of_notMem] at h2

/-- Non-example. Two cusps at the same time, at the parameters `1` and `-1`, are no cusp event. -/
theorem not_isCuspEvent_two :
    ¬ IsCuspEvent (fun u t => !₂[t ^ 3 - 3 * t, (t ^ 2 - 1) ^ 2 + u * t]) 0 := by
  rintro ⟨-, -, -, a, h, -⟩
  have h0 : (fun t : ℝ => (!₂[t ^ 3 - 3 * t, (t ^ 2 - 1) ^ 2 + 0 * t] :
      EuclideanSpace ℝ (Fin 2))) =
      polynomialCurve (X ^ 3 - C 3 * X) ((X ^ 2 - 1) ^ 2) := by simp [polynomialCurve, funext_iff]
  beta_reduce at h
  rw [h0] at h
  have h1 := (h 1).1 (by
    ext i
    fin_cases i <;> simp [deriv_polynomialCurve, polynomialCurve, derivative_pow])
  have h2 := (h (-1)).1 (by
    ext i
    fin_cases i <;> simp [deriv_polynomialCurve, polynomialCurve, derivative_pow])
  linarith

/-- Non-example. Two tangencies at the same time, at the points `(1, 0)` and `(4, 0)`, are no
tangency event. -/
theorem not_isTangencyEvent_two :
    ¬ IsTangencyEvent (fun u t => !₂[t ^ 2, t * (((t ^ 2 - 1) * (t ^ 2 - 4)) ^ 2 - u)]) 0 := by
  rintro ⟨-, -, -, a, b, -, -, h, -⟩
  have h0 : (fun t : ℝ => (!₂[t ^ 2, t * (((t ^ 2 - 1) * (t ^ 2 - 4)) ^ 2 - 0)] :
      EuclideanSpace ℝ (Fin 2))) =
      polynomialCurve (X ^ 2) (X * ((X ^ 2 - 1) * (X ^ 2 - C 4)) ^ 2) := by
    simp [polynomialCurve, funext_iff]
  beta_reduce at h
  rw [h0] at h
  have h1 (t : ℝ) (ht : (t ^ 2 - 1) * (t ^ 2 - 4) = 0) (ht' : t ≠ -t) : t ^ 2 = a ^ 2 := by
    refine (h t (-t) ht' (by simp [ht])).elim
      (fun h => by simpa [polynomialCurve] using congrArg (· 0) h) fun h => ?_
    rw [linearIndependent_iff_det_ne_zero] at h
    simp [deriv_polynomialCurve, polynomialCurve, derivative_pow, ht] at h
  have h2 := h1 1 (by norm_num) (by norm_num)
  have h3 := h1 2 (by norm_num) (by norm_num)
  linarith

/-- Non-example. Two triple points at the same time, `(6, 0)` and `(-6, 0)`, are no triple event. -/
theorem not_isTripleEvent_two :
    ¬ IsTripleEvent (fun u t => !₂[t ^ 3 - 7 * t,
      t * ((t ^ 3 - 7 * t) ^ 2 - 36) + u * t ^ 2]) 0 := by
  rintro ⟨-, -, -, p, -, h, -⟩
  have h1 := h 1 2 (-3) (by norm_num) (by norm_num)
  have h2 := h (-1) (-2) 3 (by norm_num) (by norm_num)
  norm_num at h1 h2
  rw [← h2] at h1
  have := congrArg (· 0) h1
  norm_num at this

/-- Non-example. The curve `(t², t³ (t² - 1)²)` has a cusp at the parameter `0` and a tangency at
`1` and `-1`, so that neither event takes place. -/
theorem not_event_cusp_tangency :
    ¬ IsCuspEvent (fun u t => !₂[t ^ 2, t ^ 3 * (t ^ 2 - 1) ^ 2 - u * t]) 0 ∧
      ¬ IsTangencyEvent (fun u t => !₂[t ^ 2, t ^ 3 * (t ^ 2 - 1) ^ 2 - u * t]) 0 := by
  have h0 : (fun t : ℝ => (!₂[t ^ 2, t ^ 3 * (t ^ 2 - 1) ^ 2 - 0 * t] :
      EuclideanSpace ℝ (Fin 2))) =
      polynomialCurve (X ^ 2) (X ^ 3 * (X ^ 2 - 1) ^ 2) := by simp [polynomialCurve, funext_iff]
  constructor
  · rintro ⟨-, h, -⟩
    beta_reduce at h
    rw [h0] at h
    have h1 := h 1 (-1) (by norm_num) (by simp)
    rw [linearIndependent_iff_det_ne_zero] at h1
    simp [deriv_polynomialCurve, polynomialCurve, derivative_pow] at h1
  · rintro ⟨-, h, -⟩
    beta_reduce at h
    rw [h0] at h
    refine h 0 ?_
    ext i
    fin_cases i <;> simp [deriv_polynomialCurve, polynomialCurve]

/-- Non-example. The curve `(x, t² x)` with `x = (t + 6) (t + 3) (t - 2)` has a cusp at the
parameter `0` and a triple point at `-6`, `-3` and `2`, so that neither event takes place. -/
theorem not_event_cusp_triple :
    ¬ IsCuspEvent (fun u t => !₂[(t + 6) * (t + 3) * (t - 2),
        t ^ 2 * ((t + 6) * (t + 3) * (t - 2)) + u * t]) 0 ∧
      ¬ IsTripleEvent (fun u t => !₂[(t + 6) * (t + 3) * (t - 2),
        t ^ 2 * ((t + 6) * (t + 3) * (t - 2)) + u * t]) 0 := by
  constructor
  · rintro ⟨-, -, h, -⟩
    have h1 := h (-6) (-3) 2 (by simp) (by simp)
    norm_num at h1
  · rintro ⟨-, h, -⟩
    have h0 : (fun t : ℝ => (!₂[(t + 6) * (t + 3) * (t - 2),
        t ^ 2 * ((t + 6) * (t + 3) * (t - 2)) + 0 * t] : EuclideanSpace ℝ (Fin 2))) =
        polynomialCurve (X ^ 3 + C 7 * X ^ 2 - C 36) (X ^ 5 + C 7 * X ^ 4 - C 36 * X ^ 2) := by
      funext t
      ext i
      fin_cases i <;> simp [polynomialCurve] <;> ring
    beta_reduce at h
    rw [h0] at h
    refine h 0 ?_
    ext i
    fin_cases i <;> simp [deriv_polynomialCurve, polynomialCurve]

/-- Non-example. The curve `(x, (x - 6) (54 t - 13 t² - t⁴))` with `x = t³ - 7 t` has a tangency at
the parameters `1` and `2` and a triple point at `-1`, `-2` and `3`, so that neither event takes
place. -/
theorem not_event_tangency_triple :
    ¬ IsTangencyEvent (fun u t => !₂[t ^ 3 - 7 * t,
        (t ^ 3 - 7 * t - 6) * (54 * t - 13 * t ^ 2 - t ^ 4) + u * t]) 0 ∧
      ¬ IsTripleEvent (fun u t => !₂[t ^ 3 - 7 * t,
        (t ^ 3 - 7 * t - 6) * (54 * t - 13 * t ^ 2 - t ^ 4) + u * t]) 0 := by
  constructor
  · rintro ⟨-, -, h, -⟩
    have h1 := h (-1) (-2) 3 (by norm_num) (by norm_num)
    norm_num at h1
  · rintro ⟨-, -, h, -⟩
    have h0 : (fun t : ℝ => (!₂[t ^ 3 - 7 * t,
        (t ^ 3 - 7 * t - 6) * (54 * t - 13 * t ^ 2 - t ^ 4) + 0 * t] : EuclideanSpace ℝ (Fin 2))) =
        polynomialCurve (X ^ 3 - C 7 * X)
          ((X ^ 3 - C 7 * X - C 6) * (C 54 * X - C 13 * X ^ 2 - X ^ 4)) := by
      simp [polynomialCurve, funext_iff]
    have h1 := h 1 2 (by norm_num) (by norm_num)
    beta_reduce at h1
    rw [h0, linearIndependent_iff_det_ne_zero] at h1
    simp [deriv_polynomialCurve, polynomialCurve] at h1
    norm_num at h1

/-- Property. The projection of a family of long knots has no event at a time when it is regular. -/
theorem no_event_of_isRegular {F : ℝ → Knot.LongKnot} {e : ℝ} (h : (F e).IsRegular) :
    ¬ IsCuspEvent (fun u => (F u).proj) e ∧ ¬ IsTangencyEvent (fun u => (F u).proj) e ∧
      ¬ IsTripleEvent (fun u => (F u).proj) e := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨-, -, -, a, ha, -⟩
    exact h.1 a ((ha a).2 rfl)
  · rintro ⟨-, -, -, a, b, hab, hc, -, ⟨r, hr, -⟩, -⟩
    have h' := h.2.1 a b hab hc
    rw [hr] at h'
    exact not_linearIndependent_smul _ _ h'
  · rintro ⟨-, -, -, p, hp, -⟩
    obtain ⟨r, s, t, hrs, hrt, hst, hp⟩ := Set.ncard_eq_three.1 hp
    have hm (q : ℝ) (hq : q ∈ ({r, s, t} : Set ℝ)) : (F e).proj q = p := by
      rw [← hp] at hq
      exact hq
    have := h.2.2 r s t ((hm r (by simp)).trans (hm s (by simp)).symm)
      ((hm s (by simp)).trans (hm t (by simp)).symm)
    tauto

/-- Property. Two events of different kinds do not occur at the same time. -/
theorem events_exclusive (c : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (e : ℝ) :
    ¬ (IsCuspEvent c e ∧ IsTangencyEvent c e) ∧ ¬ (IsCuspEvent c e ∧ IsTripleEvent c e) ∧
      ¬ (IsTangencyEvent c e ∧ IsTripleEvent c e) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨-, -, -, a, ha, -⟩, ⟨-, h, -⟩⟩
    exact h a ((ha a).2 rfl)
  · rintro ⟨⟨-, -, -, a, ha, -⟩, ⟨-, h, -⟩⟩
    exact h a ((ha a).2 rfl)
  · rintro ⟨⟨-, -, -, a, b, hab, hc, -, ⟨r, hr, -⟩, -⟩, ⟨-, -, h, -⟩⟩
    have h' := h a b hab hc
    rw [hr] at h'
    exact not_linearIndependent_smul _ _ h'

end EventsSanity

end Published.PlaneCurve
