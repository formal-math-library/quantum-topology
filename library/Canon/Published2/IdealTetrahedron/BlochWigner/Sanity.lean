/-
Tests for the Bloch-Wigner dilogarithm.
-/
import Canon.Lemmas.Dilogarithm.Deriv
import Canon.Lemmas.FurtherTheory.KnotResurgence.QuadType.RealDilogarithm
import Canon.Lemmas.StateIntegral.Volume
import Canon.Published2.IdealTetrahedron.AngleVolume.Sanity
import Canon.Published2.IdealTetrahedron.BlochWigner

/-!
# Tests for `Published2.IdealTetrahedron.blochWigner`

* In the upper half-plane it is the volume of an ideal tetrahedron, the sum of the Lobachevsky
  function at the dihedral angles.
* It changes its sign under complex conjugation and vanishes on the real line.
* On the unit circle the value at `exp (iθ)` is `2 Λ(θ/2)`; at `i` it is `2 Λ(π/4)`.
-/

namespace Published2.IdealTetrahedron.Sanity

open Complex Hyperbolic
open scoped Real ComplexConjugate

/-- Comparison. It is the function that the library uses. -/
theorem blochWigner_eq (z : ℂ) : blochWigner z = Complex.blochWigner z := rfl

/-- On the half-line from `0` in the direction `θ`, at the distance `e ^ s` from `0`, the formula of
the Bloch–Wigner function is the sum of the Lobachevsky function at the angles of the triangle. -/
theorem im_dilog_add_arg_mul {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π) (s : ℝ) :
    (dilog (exp (s + θ * I))).im + arg (1 - exp (s + θ * I)) * s =
      lobachevsky θ + lobachevsky (-arg (1 - exp (s + θ * I))) +
        lobachevsky (π - θ + arg (1 - exp (s + θ * I))) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 h1
  set F : ℝ → ℝ := fun s => (dilog (exp (s + θ * I))).im + arg (1 - exp (s + θ * I)) * s -
    lobachevsky (-arg (1 - exp (s + θ * I))) - lobachevsky (π - θ + arg (1 - exp (s + θ * I)))
    with hF
  have him {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (h : HasDerivAt f f' s) :
      HasDerivAt (fun s => (f s).im) f'.im s := imCLM.hasFDerivAt.comp_hasDerivAt s h
  have hd : ∀ s, HasDerivAt F 0 s := by
    intro s
    obtain ⟨z, hz⟩ : ∃ z, z = exp (s + θ * I) := ⟨_, rfl⟩
    have hre : z.re = Real.exp s * Real.cos θ := by simp [hz, exp_re]
    have hzi : z.im = Real.exp s * Real.sin θ := by simp [hz, exp_im]
    have hz0 : z ≠ 0 := hz ▸ exp_ne_zero _
    have hzpos : 0 < z.im := hzi ▸ mul_pos (Real.exp_pos s) hs
    have hw : 1 - z ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr (by simp [hzpos.ne']))
    have hw0 : 1 - z ≠ 0 := slitPlane_ne_zero hw
    have hn : 0 < ‖1 - z‖ := norm_pos_iff.2 hw0
    have hze : HasDerivAt (fun x : ℂ => exp (x + θ * I)) z s := by
      simpa [hz] using ((hasDerivAt_id (s : ℂ)).add_const (θ * I)).cexp
    have hdil : HasDerivAt (fun s : ℝ => (dilog (exp (s + θ * I))).im) (-arg (1 - z)) s := by
      have h := (hasDerivAt_dilog_of_one_sub_mem_slitPlane hz0 hw)
      rw [hz] at h
      have h := him (h.comp (s : ℂ) (hz ▸ hze)).comp_ofReal
      rwa [← hz, div_mul_cancel₀ _ hz0, neg_im, log_im] at h
    obtain ⟨A, hA⟩ : ∃ A, HasDerivAt (fun s : ℝ => arg (1 - exp (s + θ * I))) A s := by
      have h := him ((hze.const_sub 1).clog (hz ▸ hw)).comp_ofReal
      simp only [log_im] at h
      exact ⟨_, h⟩
    have hsβ : Real.sin (-arg (1 - z)) = Real.exp s * Real.sin θ / ‖1 - z‖ := by
      rw [Real.sin_neg, sin_arg, sub_im, one_im, hzi]
      ring
    have hsγ : Real.sin (π - θ + arg (1 - z)) = Real.sin θ / ‖1 - z‖ := by
      rw [show π - θ + arg (1 - z) = π - (θ - arg (1 - z)) by ring, Real.sin_pi_sub, Real.sin_sub,
        sin_arg, cos_arg hw0, sub_im, sub_re, one_im, one_re, hzi, hre]
      field_simp
      ring
    have hβ := (hasDerivAt_lobachevsky_log (θ := -arg (1 - exp (s + θ * I)))
      (by rw [← hz, hsβ]; positivity)).comp s hA.neg
    have hγ := (hasDerivAt_lobachevsky_log (θ := π - θ + arg (1 - exp (s + θ * I)))
      (by rw [← hz, hsγ]; positivity)).comp s (hA.const_add (π - θ))
    refine (((hdil.add (hA.mul (hasDerivAt_id s))).sub hβ).sub hγ).congr_deriv ?_
    have hlog : Real.log (2 * (Real.exp s * Real.sin θ / ‖1 - z‖)) =
        s + Real.log (2 * (Real.sin θ / ‖1 - z‖)) := by
      rw [← Real.log_exp s, ← Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
      congr 1
      ring
    rw [← hz, hsβ, hsγ, hlog]
    simp only [id]
    ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) s 0
  have h2 : F 0 = lobachevsky θ := by
    have harg : arg (1 - exp (θ * I)) = θ / 2 - π / 2 := by
      have he : 1 - exp (θ * I) = (2 * Real.sin (θ / 2) : ℝ) * exp ((θ / 2 - π / 2 : ℝ) * I) := by
        have hθ : θ = 2 * (θ / 2) := by ring
        apply Complex.ext
        · rw [re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_sub_pi_div_two, sub_re, one_re,
            exp_ofReal_mul_I_re, hθ, Real.cos_two_mul, Real.cos_sq']
          ring_nf
        · rw [im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_sub_pi_div_two, sub_im, one_im,
            exp_ofReal_mul_I_im, hθ, Real.sin_two_mul]
          ring_nf
      have hp := Real.sin_pos_of_pos_of_lt_pi (x := θ / 2) (by linarith) (by linarith)
      rw [he, arg_real_mul _ (by positivity), arg_exp_mul_I, toIocMod_eq_self]
      constructor <;> linarith
    simp only [hF, ofReal_zero, zero_add, mul_zero, add_zero, harg, dilog_exp_mul_I_im]
    have h := lobachevsky_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, show θ / 2 + π / 2 = -(π / 2 - θ / 2) + π by ring,
      lobachevsky_add_pi, lobachevsky_neg] at h
    rw [show -(θ / 2 - π / 2) = π / 2 - θ / 2 by ring,
      show π - θ + (θ / 2 - π / 2) = π / 2 - θ / 2 by ring]
    linarith
  simp only [hF] at hc h2
  linarith

/-- Comparison. In the upper half-plane the Bloch–Wigner function is the volume of the ideal
tetrahedron with the vertices `∞`, `0`, `1` and `z`, the sum of the Lobachevsky function at the
dihedral angles. -/
theorem blochWigner_eq_angleVolume {z : ℂ} (hz : 0 < z.im) : blochWigner z = angleVolume z := by
  have h0 : z ≠ 0 := fun h => by simp [h] at hz
  have hpos : 0 < arg z := (arg_nonneg_iff.2 hz.le).lt_of_ne fun h =>
    hz.ne' (arg_eq_zero_iff_zero_le.1 h.symm).2.symm
  have hlt : arg z < π := (arg_le_pi z).lt_of_ne fun h => hz.ne' (arg_eq_pi_iff.1 h).2
  have h := im_dilog_add_arg_mul hpos hlt (Real.log ‖z‖)
  obtain ⟨e0, e1, e2⟩ := angles hz
  rw [exp_add, ← ofReal_exp, Real.exp_log (norm_pos_iff.2 h0), norm_mul_exp_arg_mul_I] at h
  rw [angleVolume, e0, e1, e2]
  exact h

/-- Property. The Bloch–Wigner function vanishes on the real line, also on the cut `x > 1` of the
dilogarithm. -/
theorem blochWigner_ofReal (x : ℝ) : blochWigner x = 0 :=
  FurtherTheory.QuadType.blochWigner_ofReal x

/-- Property. The Bloch–Wigner function changes its sign under complex conjugation: the ideal
tetrahedra of conjugate shapes are mirror images. -/
theorem blochWigner_conj (z : ℂ) : blochWigner (conj z) = -blochWigner z := by
  rcases eq_or_ne z.im 0 with h | h
  · rw [conj_eq_iff_im.2 h, show z = z.re from Complex.ext rfl h, blochWigner_ofReal, neg_zero]
  · have hw : 1 - z ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr (by simpa using h))
    have ha : arg (1 - conj z) = -arg (1 - z) := by
      rw [← map_one conj, ← map_sub, arg_conj, if_neg (slitPlane_arg_ne_pi hw), map_one]
    have hd : dilog (conj z) = conj (dilog z) := by
      rw [dilog, dilog, map_neg, ← intervalIntegral.intervalIntegral_conj]
      congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      have h' := log_conj _ (slitPlane_arg_ne_pi (one_sub_mul_mem_slitPlane hw ht))
      simp only [map_sub, map_one, map_mul, conj_ofReal] at h'
      simp only [map_div₀, conj_ofReal, h']
    rw [blochWigner_eq, blochWigner_eq, Complex.blochWigner, Complex.blochWigner, ha, norm_conj, hd,
      conj_im]
    ring

/-- Value. On the unit circle the Bloch–Wigner function is `2 Λ(θ/2)`. -/
theorem blochWigner_exp (θ : ℝ) : blochWigner (exp (θ * I)) = 2 * lobachevsky (θ / 2) := by
  rw [blochWigner, Complex.blochWigner, norm_exp_ofReal_mul_I, Real.log_one, mul_zero, add_zero,
    dilog_exp_mul_I_im]

end Published2.IdealTetrahedron.Sanity
