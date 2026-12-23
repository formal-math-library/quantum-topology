/-
The unknot drawn with a single curl, with the blackboard framing.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Framed

/-!
# The unknot with one curl

A diagram of the unknot with exactly one crossing is a figure eight.  With the blackboard framing it
presents the unknot with framing `1` or `-1`, according to the sign of the crossing: inserting such
a curl, or kink, into a strand is the first Reidemeister move, which keeps the link and changes its
blackboard framing by one.

## Main definitions

* `Published2.FramedUnlink.curledUnknot ε`: the framed knot drawn by the figure eight whose only
  crossing has the sign `ε`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.FramedUnlink

/-- The curve `t ↦ (cos t, sin 2t, ε sin t)`, for a sign `ε`. -/
private def curlCurve (ε : ℤˣ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos t, Real.sin (2 * t), ((ε : ℤ) : ℝ) * Real.sin t]

private theorem contDiff_curlCurve (ε : ℤˣ) : ContDiff ℝ ∞ (curlCurve ε) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  · exact contDiff_const.mul Real.contDiff_sin

private theorem periodic_curlCurve (ε : ℤˣ) : Function.Periodic (curlCurve ε) (2 * Real.pi) := by
  intro t
  have h2 : 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
  simp only [curlCurve, h2, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.sin_add_nat_mul_two_pi]

/-- The velocity at `t` is `(-sin t, 2 cos 2t, ε cos t)`. -/
private theorem deriv_curlCurve (ε : ℤˣ) (t : ℝ) : deriv (curlCurve ε) t =
    !₂[-Real.sin t, 2 * Real.cos (2 * t), ((ε : ℤ) : ℝ) * Real.cos t] := by
  refine HasDerivAt.deriv (Knot.hasDerivAt_euclidean_iff.2 fun i => ?_)
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · exact Knot.hasDerivAt_sin_mul 2 t
  · exact (Real.hasDerivAt_sin t).const_mul _

/-- The vertical vector is nowhere tangent: the velocity of the figure eight `t ↦ (cos t, sin 2t)`
vanishes nowhere. -/
private theorem vertical_ne_smul_deriv (ε : ℤˣ) (t c : ℝ) :
    EuclideanSpace.single 2 (1 : ℝ) ≠ c • deriv (curlCurve ε) t := by
  rw [deriv_curlCurve]
  intro h
  have h0 : 0 = c * -Real.sin t := by simpa using congrFun (congrArg WithLp.ofLp h) 0
  have h1 : 0 = c * (2 * Real.cos (2 * t)) := by simpa using congrFun (congrArg WithLp.ofLp h) 1
  have h2 : 1 = c * (((ε : ℤ) : ℝ) * Real.cos t) := by
    simpa using congrFun (congrArg WithLp.ofLp h) 2
  have hc : c ≠ 0 := fun h => by simp [h] at h2
  have hs : Real.sin t = 0 := by simpa [hc] using h0.symm
  rw [Real.cos_two_mul, Real.cos_sq', hs] at h1
  exact hc (by linarith)

private theorem deriv_curlCurve_ne_zero (ε : ℤˣ) (t : ℝ) : deriv (curlCurve ε) t ≠ 0 := by
  rw [deriv_curlCurve]
  intro h
  have h0 : -Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h2 : ((ε : ℤ) : ℝ) * Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h) 2
  have hε : ((ε : ℤ) : ℝ) ≠ 0 := by exact_mod_cast ε.ne_zero
  have hc : Real.cos t = 0 := by simpa [hε] using h2
  nlinarith [Real.sin_sq_add_cos_sq t]

private theorem curlCurve_injective (ε : ℤˣ) {s t : ℝ} (h : curlCurve ε s = curlCurve ε t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : Real.cos s = Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
  have h2 : ((ε : ℤ) : ℝ) * Real.sin s = ((ε : ℤ) : ℝ) * Real.sin t :=
    congrFun (congrArg WithLp.ofLp h) 2
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h0
    (mul_left_cancel₀ (by exact_mod_cast ε.ne_zero) h2)

/-- The **unknot with one curl** of sign `ε = ±1`, also called a kink: the framed knot of `ℝ³` with
the curve `t ↦ (cos t, sin 2t, ε sin t)` and the constant field `(0, 0, 1)`.  Seen from above it is
the figure eight `t ↦ (cos t, sin 2t)`, a diagram with exactly one crossing, of sign `ε`, and the
framing is the blackboard framing of this diagram.  The knot is the unknot, and its framing number
is `ε`.

See more: blanchet-hecke-algebras-modular p.12
See more: bonahon-wong-quantum-traces p.16
See more: cdm-vassiliev-book p.33
Convention: the diagram is the projection along the third axis, seen from large third coordinate; the sign of the curl is that of its crossing, so it is the framing number. -/
def curledUnknot (ε : ℤˣ) : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.FramedLink.ofContDiff (fun _ => curlCurve ε) (fun _ _ => EuclideanSpace.single 2 1)
    (fun _ => contDiff_curlCurve ε) (fun _ => periodic_curlCurve ε)
    (fun _ => deriv_curlCurve_ne_zero ε)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, curlCurve_injective ε h⟩)
    (fun _ => contDiff_const) (fun _ _ => rfl) (fun _ => vertical_ne_smul_deriv ε)

end Published2.FramedUnlink

end
