/-
Tests for the linking integral of Gauss.
-/
import Canon.Published3.Knot.GaussLinkingIntegral
import Canon.Knot.PairLinkingNumber.Sanity

/-!
# Tests for the linking integral of Gauss

The integrand on two perpendicular lines and on a circle and a line, its symmetry and its behaviour
under reversal; the integral as the linking number of two closed curves and of two components of a
link; its integrality and its invariance under deformations; and its values on linked and on
unlinked circles.
-/

namespace Published3.GaussLinkingIntegralSanity

open Knot
open scoped Manifold

variable {A B : ℝ → EuclideanSpace ℝ (Fin 3)}

/-! ### The integrand -/

/-- Property. The integrand in the coordinates of `ℝ³`. -/
theorem gaussLinkingDensity_eq_gaussIntegrand (A B : ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) :
    gaussLinkingDensity A B s t = GaussLinking.gaussIntegrand (deriv (fun s => coords3 (A s)) s)
      (deriv (fun t => coords3 (B t)) t) (coords3 (A s) - coords3 (B t)) := by
  simp only [gaussLinkingDensity, deriv_coords3_comp_eq, ← map_sub, GaussLinking.gaussIntegrand,
    sqrt_dot3_coords3_eq_norm]
  congr 1
  rw [Matrix.det_fin_three]
  simp only [GaussLinking.det3, coords3_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Property. The integrand is symmetric in the two curves. -/
theorem gaussLinkingDensity_comm (A B : ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) :
    gaussLinkingDensity A B s t = gaussLinkingDensity B A t s := by
  rw [gaussLinkingDensity_eq_gaussIntegrand, gaussLinkingDensity_eq_gaussIntegrand,
    ← GaussLinking.gaussIntegrand_swap, neg_sub]

/-- The derivative of a curve in `ℝ³` that is given by its coordinates. -/
private theorem hasDerivAt_vec {f g h : ℝ → ℝ} {f' g' h' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun t => (!₂[f t, g t, h t] : EuclideanSpace ℝ (Fin 3))) !₂[f', g', h'] t := by
  have hd : HasDerivAt (fun t => ![f t, g t, h t]) ![f', g', h'] t :=
    hasDerivAt_pi.2 fun i => by fin_cases i; exacts [hf, hg, hh]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t hd

/-- Value. For two perpendicular lines at the heights one and two, the second of which runs over the
first in a negative crossing. -/
theorem gaussLinkingDensity_lines (s t : ℝ) :
    gaussLinkingDensity (fun s => !₂[s, 0, 1]) (fun t => !₂[0, t, 2]) s t =
      -1 / Real.sqrt (s ^ 2 + t ^ 2 + 1) ^ 3 := by
  have h1 : deriv (fun s : ℝ => (!₂[s, 0, 1] : EuclideanSpace ℝ (Fin 3))) s = !₂[1, 0, 0] :=
    (hasDerivAt_vec (hasDerivAt_id s) (hasDerivAt_const s 0) (hasDerivAt_const s 1)).deriv
  have h2 : deriv (fun t : ℝ => (!₂[0, t, 2] : EuclideanSpace ℝ (Fin 3))) t = !₂[0, 1, 0] :=
    (hasDerivAt_vec (hasDerivAt_const t 0) (hasDerivAt_id t) (hasDerivAt_const t 2)).deriv
  have h3 : (!₂[s, 0, 1] - !₂[0, t, 2] : EuclideanSpace ℝ (Fin 3)) = !₂[s, -t, -1] := by
    ext i
    fin_cases i
    · exact sub_zero s
    · exact zero_sub t
    · exact (by norm_num : (1 : ℝ) - 2 = -1)
  rw [gaussLinkingDensity, h1, h2, h3, Matrix.det_fin_three, EuclideanSpace.norm_eq,
    Fin.sum_univ_three]
  simp

/-- Value. For the unit circle, run counterclockwise, and the vertical line through the point
`(a, b)`, run upwards. For the axis `a = b = 0` it is the inverse cube of the distance. -/
theorem gaussLinkingDensity_circle_line (a b s t : ℝ) :
    gaussLinkingDensity (fun s => !₂[Real.cos s, Real.sin s, 0]) (fun t => !₂[a, b, t]) s t =
      (1 - a * Real.cos s - b * Real.sin s) /
        √((Real.cos s - a) ^ 2 + (Real.sin s - b) ^ 2 + t ^ 2) ^ 3 := by
  have h1 := (hasDerivAt_vec (Real.hasDerivAt_cos s) (Real.hasDerivAt_sin s)
    (hasDerivAt_const s 0)).deriv
  have h2 := (hasDerivAt_vec (hasDerivAt_const t a) (hasDerivAt_const t b) (hasDerivAt_id' t)).deriv
  have h := Real.sin_sq_add_cos_sq s
  rw [gaussLinkingDensity, h1, h2, EuclideanSpace.norm_eq]
  congr 1
  · simp [Matrix.det_fin_three]
    linarith
  · simp [Fin.sum_univ_three]

/-- Value. The integrand vanishes at parameters where the chord and the two tangents are parallel to
a plane; here for two curves in the plane `z = 0`. -/
theorem gaussLinkingDensity_plane {f g f₁ g₁ : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (hf₁ : Differentiable ℝ f₁) (hg₁ : Differentiable ℝ g₁) (s t : ℝ) :
    gaussLinkingDensity (fun s => !₂[f s, g s, 0]) (fun t => !₂[f₁ t, g₁ t, 0]) s t = 0 := by
  have h1 := (hasDerivAt_vec (hf s).hasDerivAt (hg s).hasDerivAt (hasDerivAt_const s 0)).deriv
  have h2 := (hasDerivAt_vec (hf₁ t).hasDerivAt (hg₁ t).hasDerivAt (hasDerivAt_const t 0)).deriv
  rw [gaussLinkingDensity, h1, h2, Matrix.det_fin_three]
  simp

/-! ### The integral and the linking number -/

/-- Property. The integral in the coordinates of `ℝ³`. -/
theorem gaussLinkingIntegral_eq_gaussLinking (A B : ℝ → EuclideanSpace ℝ (Fin 3)) :
    gaussLinkingIntegral A B =
      GaussLinking.gaussLinking 1 (fun s => coords3 (A s)) (fun t => coords3 (B t)) /
        (4 * Real.pi) := by
  simp only [gaussLinkingIntegral, GaussLinking.gaussLinking, gaussLinkingDensity_eq_gaussIntegrand]

/-- Property. Curves of period `2π` run through in unit time have `1 / 4π` times the linking
integral of the library for such curves. -/
theorem gaussLinkingIntegral_comp_two_pi_mul (A B : ℝ → EuclideanSpace ℝ (Fin 3)) :
    gaussLinkingIntegral (fun s => A (2 * Real.pi * s)) (fun t => B (2 * Real.pi * t)) =
      linkingIntegral A B / (4 * Real.pi) := by
  have h0 : 2 * Real.pi ≠ 0 := by positivity
  have h := GaussLinking.gaussLinking_comp_mul_left h0 (2 * Real.pi) (fun s => coords3 (A s))
    fun t => coords3 (B t)
  rw [div_self h0] at h
  rw [gaussLinkingIntegral_eq_gaussLinking, linkingIntegral, h]

/-- Property. The integral is the linking number of two disjoint closed curves. -/
theorem gaussLinkingIntegral_eq_lk (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (hpA : Function.Periodic A (2 * Real.pi)) (hpB : Function.Periodic B (2 * Real.pi))
    (hne : ∀ s t, A s ≠ B t) :
    gaussLinkingIntegral (fun s => A (2 * Real.pi * s)) (fun t => B (2 * Real.pi * t)) =
      lk A B := by
  rw [gaussLinkingIntegral_comp_two_pi_mul, LkSanity.lk_cast hA hB hpA hpB hne,
    integral_det_eq_linkingIntegral]
  ring

/-- Property. The integral is the linking number of two components of a link. -/
theorem gaussLinkingIntegral_eq_linkingNumber {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {i j : Fin n} (hij : i ≠ j) :
    gaussLinkingIntegral (fun s => L i (2 * Real.pi * s)) (fun t => L j (2 * Real.pi * t)) =
      L.linkingNumber i j := by
  rw [gaussLinkingIntegral_comp_two_pi_mul, LinkingNumberSanity.linkingNumber_cast L hij]

/-- Property. For disjoint closed curves the integral is an integer. -/
theorem exists_int_gaussLinkingIntegral (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (hpA : Function.Periodic A 1) (hpB : Function.Periodic B 1) (hne : ∀ s t, A s ≠ B t) :
    ∃ k : ℤ, gaussLinkingIntegral A B = k := by
  obtain ⟨k, hk⟩ := GaussLinking.exists_int_gaussLinking (coords3.contDiff.comp hA)
    (coords3.contDiff.comp hB) (fun s => congrArg coords3 (hpA s))
    (fun t => congrArg coords3 (hpB t)) fun s t h => hne s t (coords3_injective h)
  refine ⟨k, ?_⟩
  rw [gaussLinkingIntegral_eq_gaussLinking, div_eq_iff (by positivity), mul_comm]
  exact hk

/-- Property. The integral is symmetric in two disjoint curves. -/
theorem gaussLinkingIntegral_comm (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (hne : ∀ s t, A s ≠ B t) : gaussLinkingIntegral A B = gaussLinkingIntegral B A := by
  rw [gaussLinkingIntegral_eq_gaussLinking, gaussLinkingIntegral_eq_gaussLinking]
  congr 1
  exact GaussLinking.gaussLinking_symm zero_le_one (coords3.contDiff.comp hA)
    (coords3.contDiff.comp hB) fun s t h => hne s t (coords3_injective h)

/-- Property. Running one of the closed curves backwards changes the sign. -/
theorem gaussLinkingIntegral_comp_neg_left (hpA : Function.Periodic A 1)
    (B : ℝ → EuclideanSpace ℝ (Fin 3)) :
    gaussLinkingIntegral (fun s => A (-s)) B = -gaussLinkingIntegral A B := by
  rw [gaussLinkingIntegral_eq_gaussLinking, gaussLinkingIntegral_eq_gaussLinking, ← neg_div]
  congr 1
  exact GaussLinking.gaussLinking_comp_neg_left (c₁ := fun s => coords3 (A s)) _
    fun s => congrArg coords3 (hpA s)

/-- Property. The integral does not change when the two closed curves are deformed without meeting
each other. -/
theorem gaussLinkingIntegral_eq_of_family {g₁ g₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ContDiff ℝ 2 fun p : ℝ × ℝ => g₁ p.1 p.2)
    (h₂ : ContDiff ℝ 2 fun p : ℝ × ℝ => g₂ p.1 p.2) (hp₁ : ∀ u, Function.Periodic (g₁ u) 1)
    (hp₂ : ∀ u, Function.Periodic (g₂ u) 1) (hne : ∀ u s t, g₁ u s ≠ g₂ u t) (u u' : ℝ) :
    gaussLinkingIntegral (g₁ u) (g₂ u) = gaussLinkingIntegral (g₁ u') (g₂ u') := by
  rw [gaussLinkingIntegral_eq_gaussLinking, gaussLinkingIntegral_eq_gaussLinking]
  congr 1
  exact GaussLinking.gaussLinking_eq_of_smooth_family
    (g₁ := fun u s => coords3 (g₁ u s)) (g₂ := fun u t => coords3 (g₂ u t))
    (coords3.contDiff.comp h₁) (coords3.contDiff.comp h₂)
    (fun u s => congrArg coords3 (hp₁ u s)) (fun u t => congrArg coords3 (hp₂ u t))
    (fun u s t h => hne u s t (coords3_injective h)) u u'

/-! ### Circles -/

/-- Value. The two circles of the Hopf link. -/
theorem gaussLinkingIntegral_hopf :
    gaussLinkingIntegral
      (fun s => !₂[Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0])
      (fun t => !₂[1 + Real.cos (2 * Real.pi * t), 0, Real.sin (2 * Real.pi * t)]) = -1 := by
  rw [gaussLinkingIntegral_comp_two_pi_mul (fun s => !₂[Real.cos s, Real.sin s, 0])
    (fun t => !₂[1 + Real.cos t, 0, Real.sin t]), ← integral_det_eq_linkingIntegral,
    integral_det_eq_of_eq_hopfCurve (fun _ => rfl) (fun _ => rfl), neg_div, div_self (by positivity)]

/-- Value. The circles of the Hopf link when the first is run through in the other direction. -/
theorem gaussLinkingIntegral_hopf_neg :
    gaussLinkingIntegral
      (fun s => !₂[Real.cos (2 * Real.pi * s), -Real.sin (2 * Real.pi * s), 0])
      (fun t => !₂[1 + Real.cos (2 * Real.pi * t), 0, Real.sin (2 * Real.pi * t)]) = 1 := by
  have h := gaussLinkingIntegral_comp_neg_left
    (A := fun s => !₂[Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0])
    (fun s => by simp [mul_add])
    (fun t => !₂[1 + Real.cos (2 * Real.pi * t), 0, Real.sin (2 * Real.pi * t)])
  rw [gaussLinkingIntegral_hopf, neg_neg] at h
  simpa [mul_neg] using h

/-- Value. Two disjoint circles of one plane are not linked. -/
theorem gaussLinkingIntegral_distant_circles :
    gaussLinkingIntegral
      (fun s => !₂[Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0])
      (fun t => !₂[3 + Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0]) = 0 := by
  have h : ∀ s t : ℝ, gaussLinkingDensity
      (fun s => !₂[Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0])
      (fun t => !₂[3 + Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0]) s t = 0 :=
    gaussLinkingDensity_plane (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  simp [gaussLinkingIntegral, h]

end Published3.GaussLinkingIntegralSanity
