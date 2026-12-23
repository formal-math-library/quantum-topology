/-
The unknot with an integer framing.
-/
import Canon.Knot.Framed
import Canon.Knot.Standard

/-!
# The unknot with framing `k`

The plane circle framed by a normal field that turns `k` times around it.  The unknots with the
framings `1` and `-1` are the components that a Kirby move of the first kind adds or removes, and
they normalise the invariants of 3-manifolds that are defined by surgery.

## Main definitions

* `Published3.framedUnknot k`: the unknot with framing `k`.
-/

open scoped ContDiff

namespace Published3

/-- The field of the plane circle that turns `k` times around it: at the point
`(cos t, sin t, 0)` it is `cos (k t)` times the outward unit vector `(cos t, sin t, 0)` minus
`sin (k t)` times the vertical unit vector `(0, 0, 1)`. -/
noncomputable def turningField (k : ℤ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (k * t) * Real.cos t, Real.cos (k * t) * Real.sin t, -Real.sin (k * t)]

/-- The field that turns `k` times around the plane circle is smooth. -/
theorem contDiff_turningField (k : ℤ) : ContDiff ℝ ∞ (turningField k) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => (k : ℝ) * t := contDiff_const.mul contDiff_id
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (Real.contDiff_cos.comp h).mul Real.contDiff_cos
  · exact (Real.contDiff_cos.comp h).mul Real.contDiff_sin
  · exact (Real.contDiff_sin.comp h).neg

/-- The field that turns `k` times around the plane circle has period `2π`. -/
theorem periodic_turningField (k : ℤ) : Function.Periodic (turningField k) (2 * Real.pi) := by
  intro t
  have h : (k : ℝ) * (t + 2 * Real.pi) = k * t + k * (2 * Real.pi) := by ring
  simp only [turningField, h, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The field that turns `k` times around the plane circle is nowhere tangent to it. -/
theorem turningField_ne_smul_deriv (k : ℤ) (i : Fin 1) (t c : ℝ) :
    turningField k t ≠ c • deriv (Knot.unknot.toFun i) t := by
  intro h
  have hd : deriv (Knot.unknot.toFun i) t = !₂[-Real.sin t, Real.cos t, 0] :=
    (Knot.hasDerivAt_unknotCurve t).deriv
  rw [hd] at h
  have h0 : Real.cos (k * t) * Real.cos t = c * -Real.sin t := congrArg (fun v => v 0) h
  have h1 : Real.cos (k * t) * Real.sin t = c * Real.cos t := congrArg (fun v => v 1) h
  have h2 : -Real.sin (k * t) = c * 0 := congrArg (fun v => v 2) h
  have hc : Real.cos (k * t) = 0 := by
    linear_combination Real.cos t * h0 + Real.sin t * h1 -
      Real.cos (k * t) * Real.sin_sq_add_cos_sq t
  have := Real.sin_sq_add_cos_sq (k * t)
  rw [hc, show Real.sin (k * t) = 0 by linarith] at this
  norm_num at this

/-- The *unknot with framing `k`*, written `U_k`: the plane circle `t ↦ (cos t, sin t, 0)` with a
normal field that turns `k` times around it, so that the linking number of the circle with its
copy pushed off along the field is `k`.  For `k = 0` the field is the outward one; the unknots
`U₊` and `U₋` are the cases `k = 1` and `k = -1`.

See more: blanchet-hecke-algebras-modular p.12
See more: bgrt-aarhus-integral-rational p.62
Convention: the sources use the framings `-1`, `0` and `1`, here any integer is allowed; the framed knot is determined by its framing up to isotopy, and this is an explicit model in `ℝ³`. -/
noncomputable def framedUnknot (k : ℤ) : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 where
  toLink := Knot.unknot
  framing _ := turningField k
  contDiff_framing' _ := contDiff_turningField k
  periodic_framing' _ := periodic_turningField k
  not_tangent' := turningField_ne_smul_deriv k

end Published3
