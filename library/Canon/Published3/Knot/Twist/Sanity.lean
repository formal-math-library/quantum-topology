/-
Tests for the twist of a framed curve.
-/
import Canon.Published3.Knot.Twist
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Tests for the twist of a framed curve

* For a unit normal field the rate of twist is the inner product of `ν'` with `T × ν`.
* It does not depend on the length of the field, and changes with the parameter as a density does.
* Turning the field by an angle `θ` about the curve adds `θ'` to the rate.
* A normal field which turns `n` times along a circle has the total twist `n`; the principal normal
  of a helix has the twist given by the torsion.
-/

namespace Published3.TwistSanity

/-- The length of the cross product, by Lagrange's identity. -/
theorem norm_cross_sq (a b : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 (crossProduct ⇑a ⇑b)‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - inner ℝ a b ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, cross_apply, PiLp.inner_apply]
  simp
  ring

/-- The mixed product is the inner product with the cross product. -/
theorem det_eq_inner_cross (a b c : EuclideanSpace ℝ (Fin 3)) :
    Matrix.det (Matrix.of ![⇑a, ⇑b, ⇑c]) = inner ℝ c (WithLp.toLp 2 (crossProduct ⇑a ⇑b)) := by
  simp only [Matrix.det_fin_three, Fin.sum_univ_three, cross_apply, PiLp.inner_apply]
  simp
  ring

/-- For a field of unit length which is normal to the curve, the rate of twist is the inner product
of `ν'` with `T × ν`, `T` the unit tangent vector. -/
theorem twistRate_eq_inner {γ ν : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hγ : deriv γ t ≠ 0)
    (hν : ‖ν t‖ = 1) (hn : inner ℝ (deriv γ t) (ν t) = 0) :
    twistRate γ ν t = inner ℝ (deriv ν t)
      (WithLp.toLp 2 (crossProduct ⇑(‖deriv γ t‖⁻¹ • deriv γ t) ⇑(ν t))) := by
  have h0 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.2 hγ
  rw [twistRate, norm_cross_sq, det_eq_inner_cross, hν, hn]
  have h1 : (WithLp.toLp 2 (crossProduct ⇑(‖deriv γ t‖⁻¹ • deriv γ t) ⇑(ν t)) :
      EuclideanSpace ℝ (Fin 3)) =
      ‖deriv γ t‖⁻¹ • WithLp.toLp 2 (crossProduct ⇑(deriv γ t) ⇑(ν t)) := by
    ext i
    fin_cases i <;> simp [cross_apply, mul_sub]
  rw [h1, inner_smul_right]
  field_simp
  ring

/-- The rate of twist does not depend on the length of the field. -/
theorem twistRate_smul {γ ν : ℝ → EuclideanSpace ℝ (Fin 3)} {f : ℝ → ℝ} {t : ℝ}
    (hν : DifferentiableAt ℝ ν t) (hf : DifferentiableAt ℝ f t) (h0 : f t ≠ 0) :
    twistRate γ (fun s => f s • ν s) t = twistRate γ ν t := by
  have h : deriv (fun s => f s • ν s) t = f t • deriv ν t + deriv f t • ν t := deriv_smul hf hν
  have h1 : Matrix.det (Matrix.of ![⇑(deriv γ t), ⇑(f t • ν t), ⇑(deriv (fun s => f s • ν s) t)]) =
      f t ^ 2 * Matrix.det (Matrix.of ![⇑(deriv γ t), ⇑(ν t), ⇑(deriv ν t)]) := by
    rw [h]
    simp [Matrix.det_fin_three]
    ring
  have h2 : ‖WithLp.toLp 2 (crossProduct ⇑(deriv γ t) ⇑(f t • ν t))‖ ^ 2 =
      f t ^ 2 * ‖WithLp.toLp 2 (crossProduct ⇑(deriv γ t) ⇑(ν t))‖ ^ 2 := by
    rw [norm_cross_sq, norm_cross_sq, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow,
      sq_abs]
    ring
  rw [twistRate, twistRate, h1, h2, mul_left_comm, mul_div_mul_left _ _ (pow_ne_zero 2 h0)]

/-- In another parameter the rate of twist is multiplied by the speed of the change. -/
theorem twistRate_comp {γ ν : ℝ → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → ℝ} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ (φ t)) (hν : DifferentiableAt ℝ ν (φ t))
    (hφ : DifferentiableAt ℝ φ t) (h0 : deriv φ t ≠ 0) :
    twistRate (γ ∘ φ) (ν ∘ φ) t = |deriv φ t| * twistRate γ ν (φ t) := by
  have h1 : deriv (γ ∘ φ) t = deriv φ t • deriv γ (φ t) := deriv.scomp t hγ hφ
  have h2 : deriv (ν ∘ φ) t = deriv φ t • deriv ν (φ t) := deriv.scomp t hν hφ
  have h3 : Matrix.det (Matrix.of ![⇑(deriv φ t • deriv γ (φ t)), ⇑(ν (φ t)),
      ⇑(deriv φ t • deriv ν (φ t))]) = deriv φ t ^ 2 *
      Matrix.det (Matrix.of ![⇑(deriv γ (φ t)), ⇑(ν (φ t)), ⇑(deriv ν (φ t))]) := by
    simp [Matrix.det_fin_three]
    ring
  have h4 : ‖WithLp.toLp 2 (crossProduct ⇑(deriv φ t • deriv γ (φ t)) ⇑(ν (φ t)))‖ ^ 2 =
      deriv φ t ^ 2 * ‖WithLp.toLp 2 (crossProduct ⇑(deriv γ (φ t)) ⇑(ν (φ t)))‖ ^ 2 := by
    rw [norm_cross_sq, norm_cross_sq, norm_smul, real_inner_smul_left, Real.norm_eq_abs, mul_pow,
      sq_abs]
    ring
  rw [twistRate, twistRate, h1, h2, Function.comp_apply, h3, h4, norm_smul, Real.norm_eq_abs,
    mul_left_comm (_ * _), mul_div_mul_left _ _ (pow_ne_zero 2 h0), mul_assoc, mul_div_assoc]

/-- Let `ν` and `μ` be normal fields which make with the unit tangent vector a positive orthonormal
frame. Turning `ν` towards `μ` by the angle `θ` adds `θ'` to the rate of twist. -/
theorem twistRate_turn {γ ν μ : ℝ → EuclideanSpace ℝ (Fin 3)} {θ : ℝ → ℝ} {t : ℝ}
    (hγ : deriv γ t ≠ 0) (hν : DifferentiableAt ℝ ν t) (hμ : DifferentiableAt ℝ μ t)
    (hθ : DifferentiableAt ℝ θ t) (h1 : ∀ s, ‖ν s‖ = 1) (h2 : ∀ s, ‖μ s‖ = 1)
    (h3 : ∀ s, inner ℝ (ν s) (μ s) = 0) (hn : inner ℝ (deriv γ t) (ν t) = 0)
    (hm : WithLp.toLp 2 (crossProduct ⇑(deriv γ t) ⇑(ν t)) = ‖deriv γ t‖ • μ t) :
    twistRate γ (fun s => Real.cos (θ s) • ν s + Real.sin (θ s) • μ s) t =
      twistRate γ ν t + deriv θ t := by
  have h0 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.2 hγ
  have e1 : inner ℝ (deriv ν t) (ν t) = 0 := by
    have h := (hν.hasDerivAt.inner ℝ hν.hasDerivAt).deriv
    rw [show (fun s => inner ℝ (ν s) (ν s)) = fun _ => (1 : ℝ) from
      funext fun s => by rw [real_inner_self_eq_norm_sq, h1, one_pow], deriv_const,
      real_inner_comm] at h
    linarith
  have e2 : inner ℝ (deriv μ t) (μ t) = 0 := by
    have h := (hμ.hasDerivAt.inner ℝ hμ.hasDerivAt).deriv
    rw [show (fun s => inner ℝ (μ s) (μ s)) = fun _ => (1 : ℝ) from
      funext fun s => by rw [real_inner_self_eq_norm_sq, h2, one_pow], deriv_const,
      real_inner_comm] at h
    linarith
  have e3 : inner ℝ (deriv μ t) (ν t) = -inner ℝ (deriv ν t) (μ t) := by
    have h := (hν.hasDerivAt.inner ℝ hμ.hasDerivAt).deriv
    rw [funext h3, deriv_const, real_inner_comm] at h
    linarith
  have hd : deriv (fun s => Real.cos (θ s) • ν s + Real.sin (θ s) • μ s) t =
      (Real.cos (θ t) • deriv ν t + (-Real.sin (θ t) * deriv θ t) • ν t) +
        (Real.sin (θ t) • deriv μ t + (Real.cos (θ t) * deriv θ t) • μ t) :=
    ((hθ.hasDerivAt.cos.smul hν.hasDerivAt).add (hθ.hasDerivAt.sin.smul hμ.hasDerivAt)).deriv
  have hc : (WithLp.toLp 2 (crossProduct ⇑(deriv γ t) ⇑(μ t)) : EuclideanSpace ℝ (Fin 3)) =
      -‖deriv γ t‖ • ν t := by
    have h : (WithLp.toLp 2 (crossProduct ⇑(deriv γ t) (crossProduct ⇑(deriv γ t) ⇑(ν t))) :
        EuclideanSpace ℝ (Fin 3)) =
        inner ℝ (deriv γ t) (ν t) • deriv γ t - ‖deriv γ t‖ ^ 2 • ν t := by
      ext i
      fin_cases i <;> simp [cross_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
        PiLp.inner_apply] <;> ring
    have h' : crossProduct ⇑(deriv γ t) ⇑(ν t) = ‖deriv γ t‖ • ⇑(μ t) := congrArg WithLp.ofLp hm
    rw [h', map_smul, WithLp.toLp_smul, hn, zero_smul, zero_sub, sq, mul_smul, ← smul_neg] at h
    rw [smul_right_injective _ h0 h, neg_smul]
  have hc2 : (WithLp.toLp 2 (crossProduct ⇑(deriv γ t)
      ⇑(Real.cos (θ t) • ν t + Real.sin (θ t) • μ t)) : EuclideanSpace ℝ (Fin 3)) =
      ‖deriv γ t‖ • (Real.cos (θ t) • μ t - Real.sin (θ t) • ν t) := by
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, map_add, map_smul, map_smul,
      WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul, hm, hc]
    module
  have hs : ‖Real.cos (θ t) • μ t - Real.sin (θ t) • ν t‖ ^ 2 = 1 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, h1, h2, real_inner_smul_left, inner_smul_right,
      real_inner_comm, h3, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    linarith [Real.sin_sq_add_cos_sq (θ t)]
  rw [twistRate, twistRate, det_eq_inner_cross, det_eq_inner_cross, hc2, hm, hd, norm_smul,
    norm_smul, mul_pow, mul_pow, hs, h2, norm_norm]
  simp only [inner_smul_right, inner_sub_right, inner_add_left, real_inner_smul_left, e1, e2, e3,
    real_inner_self_eq_norm_sq, h1, h2, h3, real_inner_comm (ν t) (μ t)]
  field_simp
  linear_combination (inner ℝ (deriv ν t) (μ t) + deriv θ t) * Real.sin_sq_add_cos_sq (θ t)

/-- The derivative of a curve given by its coordinates. -/
theorem hasDerivAt_coordinates {f g h : ℝ → ℝ} {a b c t : ℝ} (hf : HasDerivAt f a t)
    (hg : HasDerivAt g b t) (hh : HasDerivAt h c t) :
    HasDerivAt (fun s => (!₂[f s, g s, h s] : EuclideanSpace ℝ (Fin 3))) !₂[a, b, c] t := by
  have h1 : HasDerivAt (fun s => ![f s, g s, h s]) ![a, b, c] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hf
    · exact hg
    · exact hh
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt t h1

/-- The derivatives of the parametrised third axis and of a field which turns about it. -/
theorem line_value {γ ν : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ∀ t, γ t = !₂[0, 0, t])
    (hν : ∀ t, ν t = !₂[Real.cos t, Real.sin t, 0]) (t : ℝ) :
    deriv γ t = !₂[0, 0, 1] ∧ deriv ν t = !₂[-Real.sin t, Real.cos t, 0] := by
  rw [funext hγ, funext hν]
  exact ⟨(hasDerivAt_coordinates (hasDerivAt_const t 0) (hasDerivAt_const t 0)
    (hasDerivAt_id t)).deriv,
    (hasDerivAt_coordinates (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t)
    (hasDerivAt_const t 0)).deriv⟩

/-- A field which turns once about the third axis has the total twist one. -/
theorem totalTwist_line {γ ν : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ∀ t, γ t = !₂[0, 0, t])
    (hν : ∀ t, ν t = !₂[Real.cos t, Real.sin t, 0]) : totalTwist γ ν 0 (2 * Real.pi) = 1 := by
  have h : ∀ t, twistRate γ ν t = 1 := fun t => by
    rw [twistRate, (line_value hγ hν t).1, (line_value hγ hν t).2, hν]
    simp [Matrix.det_fin_three, cross_apply, EuclideanSpace.norm_eq, Fin.sum_univ_three, ← sq]
  simp [totalTwist, h]

/-- The normal field which turns `n` times about the unit circle has the rate of twist `n`. -/
theorem twistRate_circle (n : ℤ) {γ ν : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ t, γ t = !₂[Real.cos t, Real.sin t, 0])
    (hν : ∀ t, ν t = !₂[Real.cos (n * t) * Real.cos t, Real.cos (n * t) * Real.sin t,
      -Real.sin (n * t)]) (t : ℝ) : twistRate γ ν t = n := by
  have h1 : deriv γ t = !₂[-Real.sin t, Real.cos t, 0] := by
    rw [funext hγ]
    exact (hasDerivAt_coordinates (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t)
      (hasDerivAt_const t 0)).deriv
  have hn : HasDerivAt (fun s : ℝ => n * s) n t := by
    simpa using (hasDerivAt_id t).const_mul (n : ℝ)
  have hc : HasDerivAt (fun s : ℝ => Real.cos (n * s)) (-Real.sin (n * t) * n) t := hn.cos
  have hs : HasDerivAt (fun s : ℝ => Real.sin (n * s)) (Real.cos (n * t) * n) t := hn.sin
  have h2 : deriv ν t = !₂[-Real.sin (n * t) * n * Real.cos t + Real.cos (n * t) * -Real.sin t,
      -Real.sin (n * t) * n * Real.sin t + Real.cos (n * t) * Real.cos t,
      -(Real.cos (n * t) * n)] := by
    rw [funext hν]
    exact (hasDerivAt_coordinates (hc.mul (Real.hasDerivAt_cos t)) (hc.mul (Real.hasDerivAt_sin t))
      hs.neg).deriv
  have h3 : ‖deriv γ t‖ = 1 := by
    rw [h1, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  have h4 : inner ℝ (deriv γ t) (ν t) = 0 := by
    rw [h1, hν]
    simp [PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have h5 : ‖ν t‖ ^ 2 = 1 := by
    rw [hν, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_three]
    simp
    nlinarith [Real.sin_sq_add_cos_sq t, Real.sin_sq_add_cos_sq (n * t)]
  rw [twistRate, norm_cross_sq, h3, h4, h5, h1, h2, hν, Matrix.det_fin_three]
  simp
  linear_combination n * (Real.sin t ^ 2 + Real.cos t ^ 2) * Real.sin_sq_add_cos_sq (n * t) +
    n * Real.sin_sq_add_cos_sq t

/-- The normal field which turns `n` times about the unit circle has the total twist `n`. -/
theorem totalTwist_circle (n : ℤ) {γ ν : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ t, γ t = !₂[Real.cos t, Real.sin t, 0])
    (hν : ∀ t, ν t = !₂[Real.cos (n * t) * Real.cos t, Real.cos (n * t) * Real.sin t,
      -Real.sin (n * t)]) : totalTwist γ ν 0 (2 * Real.pi) = n := by
  rw [totalTwist, intervalIntegral.integral_congr fun t _ => twistRate_circle n hγ hν t]
  simp

/-- The principal normal of the right-handed helix of radius one and slope `h` has the rate of twist
`h / √(1 + h²)`, the torsion times the speed. -/
theorem twistRate_helix (h : ℝ) {γ ν : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ t, γ t = !₂[Real.cos t, Real.sin t, h * t])
    (hν : ∀ t, ν t = !₂[-Real.cos t, -Real.sin t, 0]) (t : ℝ) :
    twistRate γ ν t = h / √(1 + h ^ 2) := by
  have hh : HasDerivAt (fun s : ℝ => h * s) h t := by simpa using (hasDerivAt_id t).const_mul h
  have h1 : deriv γ t = !₂[-Real.sin t, Real.cos t, h] := by
    rw [funext hγ]
    exact (hasDerivAt_coordinates (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t) hh).deriv
  have h2 : deriv ν t = !₂[- -Real.sin t, -Real.cos t, 0] := by
    rw [funext hν]
    exact (hasDerivAt_coordinates (Real.hasDerivAt_cos t).neg (Real.hasDerivAt_sin t).neg
      (hasDerivAt_const t 0)).deriv
  have h3 : ‖deriv γ t‖ = √(1 + h ^ 2) := by
    rw [h1, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  have h4 : inner ℝ (deriv γ t) (ν t) = 0 := by
    rw [h1, hν]
    simp [PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have h5 : ‖ν t‖ ^ 2 = 1 := by
    rw [hν, EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_three]
  rw [twistRate, norm_cross_sq, h3, h4, h5, h1, h2, hν, Matrix.det_fin_three]
  simp
  have h6 : h * Real.cos t * Real.cos t + h * Real.sin t * Real.sin t = h := by
    linear_combination h * Real.sin_sq_add_cos_sq t
  rw [h6, sq (√_), mul_div_mul_left _ _ (Real.sqrt_ne_zero'.2 (by positivity))]

end Published3.TwistSanity
