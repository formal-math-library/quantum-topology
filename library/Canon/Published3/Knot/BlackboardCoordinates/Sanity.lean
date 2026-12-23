/-
Tests for the normal coordinates of the blackboard framing.
-/
import Canon.Published3.Knot.BlackboardCoordinates
import Canon.Published3.Knot.PushOff
import Canon.Lemmas.Diagram.BlackboardWitness

/-!
# Tests for the normal coordinates of the blackboard framing

Around the round circle they are the usual coordinates of a solid torus.  Along every smooth curve
the Jacobian at the curve is the squared speed of the projected curve, so the coordinates preserve
the orientation and are local coordinates exactly where the projection is immersed.
-/

namespace Published3.BlackboardCoordinatesSanity

open Knot

/-- The coordinates `(t, 0)` are those of the point `γ t` of the curve. -/
theorem blackboardCoordinates_zero (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    blackboardCoordinates γ (t, 0) = γ t := by
  simp [blackboardCoordinates]

/-- Around the circle `(cos t, sin t, 0)` the real part of the second coordinate is the way to the
centre, and the imaginary part is the height. -/
theorem blackboardCoordinates_unknot (t : ℝ) (w : ℂ) :
    blackboardCoordinates (unknot 0) (t, w) =
      !₂[(1 - w.re) * Real.cos t, (1 - w.re) * Real.sin t, w.im] := by
  have h : blackboardField (unknot 0) t = !₂[-Real.cos t, -Real.sin t, 0] := by
    show !₂[-(deriv (unknot 0) t 1), deriv (unknot 0) t 0, 0] = _
    rw [Diagram.deriv_unknot]
    simp
  show unknot 0 t + w.re • blackboardField (unknot 0) t + w.im • EuclideanSpace.single 2 1 = _
  rw [h]
  ext j
  fin_cases j <;> simp [Knot.unknot, Knot.unknotCurve] <;> ring

/-- The coordinates with `‖w‖ < 1` describe an open solid torus around the round circle: the second
coordinate of a point of the solid torus is unique, and the first one is unique up to the period. -/
theorem eq_of_blackboardCoordinates_unknot_eq {s t : ℝ} {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1)
    (h : blackboardCoordinates (unknot 0) (s, w) = blackboardCoordinates (unknot 0) (t, z)) :
    w = z ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  rw [blackboardCoordinates_unknot, blackboardCoordinates_unknot] at h
  have h0 : (1 - w.re) * Real.cos s = (1 - z.re) * Real.cos t :=
    congrFun (congrArg WithLp.ofLp h) 0
  have h1 : (1 - w.re) * Real.sin s = (1 - z.re) * Real.sin t :=
    congrFun (congrArg WithLp.ofLp h) 1
  have h2 : w.im = z.im := congrFun (congrArg WithLp.ofLp h) 2
  have hw' : 0 < 1 - w.re := by linarith [(abs_lt.1 ((Complex.abs_re_le_norm w).trans_lt hw)).2]
  have hz' : 0 < 1 - z.re := by linarith [(abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)).2]
  have h3 : (1 - w.re) ^ 2 = (1 - z.re) ^ 2 := by
    have e1 := Real.sin_sq_add_cos_sq s
    have e2 := Real.sin_sq_add_cos_sq t
    linear_combination (-(1 - w.re) ^ 2) * e1 + (1 - z.re) ^ 2 * e2 +
      ((1 - w.re) * Real.cos s + (1 - z.re) * Real.cos t) * h0 +
      ((1 - w.re) * Real.sin s + (1 - z.re) * Real.sin t) * h1
  have h4 : 1 - w.re = 1 - z.re := (pow_left_inj₀ hw'.le hz'.le two_ne_zero).1 h3
  rw [h4] at h0 h1
  have h5 := mul_left_cancel₀ hz'.ne' h0
  have h6 := mul_left_cancel₀ hz'.ne' h1
  refine ⟨Complex.ext (by linarith) h2, ?_⟩
  have h7 : (s : Real.Angle) = t := Real.Angle.cos_sin_inj h5 h6
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h7
  exact ⟨k, by rw [hk]; ring⟩

/-- If a framed link carries the field of the blackboard framing, the line of the points `(t, ε)`
with a real number `ε` is the push-off by `ε` of the component. -/
theorem blackboardCoordinates_ofReal {n : ℕ} (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (hK : K.framing i = blackboardField (K.toFun i)) (ε t : ℝ) :
    blackboardCoordinates (K.toFun i) (t, (ε : ℂ)) = FramedLink.pushOff K i ε t := by
  simp [blackboardCoordinates, FramedLink.pushOff, hK]

/-- At a point of the curve the differential of the coordinates takes the three axes to the
velocity, to the vector of the blackboard framing and to the upward vertical unit vector. -/
theorem fderiv_blackboardCoordinates {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ 2 γ)
    (t s : ℝ) (w : ℂ) :
    fderiv ℝ (blackboardCoordinates γ) (t, 0) (s, w) =
      s • deriv γ t + w.re • blackboardField γ t + w.im • EuclideanSpace.single 2 1 := by
  have h1 : HasFDerivAt (fun p : ℝ × ℂ => γ p.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv γ t)).comp (.fst ℝ ℝ ℂ)) (t, 0) :=
    HasFDerivAt.comp (t, (0 : ℂ))
      ((hγ.differentiable two_ne_zero).differentiableAt.hasDerivAt.hasFDerivAt) hasFDerivAt_fst
  have h2 : DifferentiableAt ℝ (blackboardField γ) t := by
    have h3 : Differentiable ℝ (deriv γ) := (hγ.deriv' (n := 1)).differentiable one_ne_zero
    have h4 : ∀ i, DifferentiableAt ℝ (fun u => deriv γ u i) t :=
      differentiableAt_euclidean.1 h3.differentiableAt
    refine differentiableAt_euclidean.2 fun i => ?_
    fin_cases i
    · exact (h4 1).neg
    · exact h4 0
    · exact differentiableAt_const _
  have h5 : HasFDerivAt (fun p : ℝ × ℂ => blackboardField γ p.1)
      ((fderiv ℝ (blackboardField γ) t).comp (.fst ℝ ℝ ℂ)) (t, 0) :=
    HasFDerivAt.comp (g := blackboardField γ) (t, (0 : ℂ)) h2.hasFDerivAt hasFDerivAt_fst
  have h6 : HasFDerivAt (fun p : ℝ × ℂ => p.2.re) (Complex.reCLM.comp (.snd ℝ ℝ ℂ)) (t, 0) :=
    (Complex.reCLM.comp (.snd ℝ ℝ ℂ)).hasFDerivAt
  have h7 : HasFDerivAt (fun p : ℝ × ℂ => p.2.im) (Complex.imCLM.comp (.snd ℝ ℝ ℂ)) (t, 0) :=
    (Complex.imCLM.comp (.snd ℝ ℝ ℂ)).hasFDerivAt
  have h8 := (h1.add (h6.smul h5)).add (h7.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  have h9 : HasFDerivAt (blackboardCoordinates γ) _ (t, 0) := h8
  rw [h9.fderiv]
  simp

/-- **Local coordinates.**  The Jacobian determinant of the coordinates at a point of the curve is
the squared speed of the projected curve.  It is positive exactly where the velocity is not
vertical. -/
theorem det_fderiv_blackboardCoordinates {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ 2 γ)
    (t : ℝ) :
    (Matrix.of fun i j : Fin 3 => fderiv ℝ (blackboardCoordinates γ) (t, 0)
      (![(1, 0), (0, 1), (0, Complex.I)] j) i).det = deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, fderiv_blackboardCoordinates hγ]
  simp [blackboardField]
  ring

end Published3.BlackboardCoordinatesSanity
