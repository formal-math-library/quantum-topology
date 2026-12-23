import Canon.Other.Proofs.Lemmas.Manifold.TransverseDisc
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsFaces

/-!
# The winding function of the round pants

The function `(z - profile |x|) + i y` vanishes in the pants on the three arcs between spheres
alone, is submersive at their inner points and restricts to each sphere as a positive multiple of
a homotopy of the grading function. Its direction gives the class of the pants.

## Main definitions

* `Canon.RoundPants.arcFunction`, `Canon.RoundPants.arcDirection k l r`.
-/

noncomputable section

open Set Metric Module Function Canon.Manifold
open scoped Manifold ContDiff Topology Real

namespace Canon.RoundPants

open DecoratedSurface (gradingFunction)

/-- The function whose zeros in the pants are the three arcs between spheres. -/
def arcFunction (v : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((v 2 - profile |v 0| : ℝ) : ℂ) + (v 1 : ℝ) * Complex.I

theorem continuous_arcFunction : Continuous arcFunction := by
  have := continuous_profile
  unfold arcFunction
  fun_prop

theorem arcFunction_eq_zero {v : EuclideanSpace ℝ (Fin 3)} :
    arcFunction v = 0 ↔ v 2 = profile |v 0| ∧ v 1 = 0 := by
  simp [arcFunction, Complex.ext_iff, sub_eq_zero]

theorem arcFunction_core {δ : ℝ} (hδ : δ ∈ Icc 0 portOffset) (i : Fin 6) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : arcFunction (core δ i t) = 0 ↔ i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 5 := by
  have h := profile_core hδ i ht
  rw [arcFunction_eq_zero]
  simp only [core, planePoint_zero, planePoint_one, planePoint_two, and_true]
  split_ifs at h with hi
  · exact iff_of_false h.ne' (by tauto)
  · exact iff_of_true h.symm (by tauto)

theorem re_arcFunction_neg {v : EuclideanSpace ℝ (Fin 3)} (h : v 2 ≤ 0) :
    (arcFunction v).re < 0 := by
  have := profile_pos (abs_nonneg (v 0))
  simp [arcFunction]
  linarith

theorem contDiffAt_arcFunction (δ : ℝ) {i : Fin 6} (hi : i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 5) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ ∞ arcFunction (core δ i t) := by
  have hf : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) ↦ profile |v 0|) (core δ i t) :=
    (contDiffAt_profile_abs δ i hi ht).comp (f := fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0)
      (core δ i t) (by fun_prop)
  have h2 : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2 - profile |v 0|) (core δ i t) :=
    ContDiffAt.sub (by fun_prop) hf
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ h2).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ (by fun_prop)).mul contDiffAt_const)

theorem surjective_fderiv_arcFunction {v : EuclideanSpace ℝ (Fin 3)}
    (h : DifferentiableAt ℝ arcFunction v) : Surjective (fderiv ℝ arcFunction v) := fun w ↦ by
  refine ⟨!₂[0, w.im, w.re], ?_⟩
  have hd : HasDerivAt (fun a : ℝ ↦ arcFunction (v + a • !₂[0, w.im, w.re])) w 0 := by
    have h0 : HasDerivAt (fun a : ℝ ↦ ((v 2 + a * w.re - profile |v 0| : ℝ) : ℂ) +
        ((v 1 + a * w.im : ℝ) : ℂ) * Complex.I) w 0 := by
      have e1 := ((((hasDerivAt_id' (0 : ℝ)).mul_const w.re).const_add (v 2)).sub_const
        (profile |v 0|)).ofReal_comp
      have e2 := ((((hasDerivAt_id' (0 : ℝ)).mul_const w.im).const_add (v 1)).ofReal_comp).mul_const
        Complex.I
      exact (e1.add e2).congr_deriv (by apply Complex.ext <;> simp)
    refine h0.congr_of_eventuallyEq (.of_forall fun a ↦ ?_)
    simp [arcFunction]
  exact (h.hasFDerivAt.hasLineDerivAt _).unique hd

/-- A number with the imaginary part `c * b` and real part of the sign of `u` where `b = 0` is
off the ray opposite to `u + b i`. -/
theorem div_mem_slitPlane {A u b c : ℝ} (hc : 0 < c) (h : u ≠ 0 ∨ b ≠ 0)
    (hp : b = 0 → 0 < A * u) :
    ((A : ℂ) + ((c * b : ℝ) : ℂ) * Complex.I) / ((u : ℂ) + (b : ℂ) * Complex.I) ∈
      Complex.slitPlane := by
  have hN : 0 < u * u + b * b := by
    rcases h with h | h <;>
      nlinarith [mul_self_pos.2 h, mul_self_nonneg u, mul_self_nonneg b]
  rw [Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, zero_add, add_zero, sub_zero]
  rw [← add_div, ← sub_div]
  rcases eq_or_ne b 0 with hb | hb
  · exact Or.inl (div_pos (by rw [hb]; simpa using hp hb) hN)
  · rcases eq_or_ne A (c * u) with hA | hA
    · exact Or.inl (div_pos (by rw [hA]; nlinarith) hN)
    · refine Or.inr (div_ne_zero (fun e ↦ hA ?_) hN.ne')
      exact mul_left_cancel₀ hb (by linarith)

theorem arcFunction_div_large {y : UnitSphere 2} (h : gradingFunction y ≠ 0) :
    arcFunction ((4 : ℝ) • (y : EuclideanSpace ℝ (Fin 3))) / gradingFunction y ∈
      Complex.slitPlane := by
  have hs := SphereCurves.sum_sq y
  set Y := (y : EuclideanSpace ℝ (Fin 3)) with hY
  have e : arcFunction ((4 : ℝ) • Y) = ((4 * Y 2 - profile (4 * |Y 0|) : ℝ) : ℂ) +
      ((4 * Y 1 : ℝ) : ℂ) * Complex.I := by
    simp [arcFunction, abs_mul]
  have hne : Y 2 - 3 / 5 ≠ 0 ∨ Y 1 ≠ 0 := by
    by_contra hh
    push Not at hh
    exact h (by unfold gradingFunction; rw [← hY, hh.1, hh.2]; simp)
  rw [e]
  refine div_mem_slitPlane (by norm_num) hne fun hb ↦ ?_
  refine mul_pos_large (by rw [hb] at hs; linarith) fun hw ↦ ?_
  exact hne.elim (fun g ↦ g (by linarith)) fun g ↦ g hb

theorem arcFunction_div_small {y : UnitSphere 2} (h : gradingFunction y ≠ 0) {s : ℝ}
    (hs : s = 2 ∨ s = -2) :
    arcFunction (planePoint s 0 + (y : EuclideanSpace ℝ (Fin 3))) / gradingFunction y ∈
      Complex.slitPlane := by
  have hq := SphereCurves.sum_sq y
  set Y := (y : EuclideanSpace ℝ (Fin 3)) with hY
  have hY0 : Y 0 ^ 2 ≤ 1 := by nlinarith
  have e : arcFunction (planePoint s 0 + Y) = ((Y 2 - profile |s + Y 0| : ℝ) : ℂ) +
      ((1 * Y 1 : ℝ) : ℂ) * Complex.I := by
    simp [arcFunction]
  have hne : Y 2 - 3 / 5 ≠ 0 ∨ Y 1 ≠ 0 := by
    by_contra hh
    push Not at hh
    exact h (by unfold gradingFunction; rw [← hY, hh.1, hh.2]; simp)
  rw [e]
  refine div_mem_slitPlane one_pos hne fun hb ↦ ?_
  have hw : Y 2 ≠ 3 / 5 := fun hw ↦ hne.elim (fun g ↦ g (by linarith)) fun g ↦ g hb
  rw [hb] at hq
  rcases hs with rfl | rfl
  · rw [abs_of_nonneg (by nlinarith)]
    exact mul_pos_small (by linarith) hw
  · rw [abs_of_nonpos (by nlinarith), show -(-2 + Y 0) = 2 + -Y 0 by ring]
    exact mul_pos_small (by linarith) hw

variable (k l : ℤ) (r : ℕ) [r.AtLeastTwo]

theorem arcFunction_val_ne_zero {z : domain.Space} (hz : z ∉ (graph k l r).image) :
    arcFunction (domain.val z) ≠ 0 := fun h ↦ by
  obtain ⟨h2, h1⟩ := arcFunction_eq_zero.1 h
  obtain ⟨i, h₃, h₄, h₅, t, ht, e⟩ := exists_core_eq (offset k l) (domain.val_mem z) h1 h2
  refine hz ((mem_image k l r).2 (Or.inl ⟨i, (mem_slots k l).2 ?_, t, ht, e⟩))
  obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six i <;> simp [legDegree] at h₃ h₄ h₅ ⊢

/-- The direction of the function off the graph. -/
def arcDirection : C(↥(graph k l r).imageᶜ, {z : ℂ // z ≠ 0}) :=
  ⟨fun z ↦ ⟨(‖arcFunction (domain.val z.1)‖ : ℂ)⁻¹ * arcFunction (domain.val z.1),
    mul_ne_zero (inv_ne_zero (by simpa using arcFunction_val_ne_zero k l r z.2))
      (arcFunction_val_ne_zero k l r z.2)⟩,
    by
      have hc : Continuous fun z : ↥(graph k l r).imageᶜ ↦ arcFunction (domain.val z.1) :=
        continuous_arcFunction.comp (domain.continuous_val.comp continuous_subtype_val)
      exact (((Complex.continuous_ofReal.comp hc.norm).inv₀ fun z ↦ by
        simpa using arcFunction_val_ne_zero k l r z.2).mul hc).subtype_mk _⟩

theorem coe_arcDirection (z : ↥(graph k l r).imageᶜ) :
    (arcDirection k l r z : ℂ) =
      (‖arcFunction (domain.val z.1)‖ : ℂ)⁻¹ * arcFunction (domain.val z.1) := rfl

theorem arcDirection_div_mem_slitPlane {z : ↥(graph k l r).imageᶜ} {g : ℂ}
    (h : arcFunction (domain.val z.1) / g ∈ Complex.slitPlane) :
    (arcDirection k l r z : ℂ) / g ∈ Complex.slitPlane := by
  have hpos : 0 < ‖arcFunction (domain.val z.1)‖⁻¹ :=
    inv_pos.2 (norm_pos_iff.2 (arcFunction_val_ne_zero k l r z.2))
  rw [coe_arcDirection, mul_div_assoc, ← Complex.ofReal_inv]
  rw [Complex.mem_slitPlane_iff] at h ⊢
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  exact h.imp (mul_pos hpos) (mul_ne_zero hpos.ne')

theorem arcDirection_of_base {z : ↥(graph k l r).imageᶜ} (h1 : domain.val z.1 1 = 0)
    (h2 : domain.val z.1 2 ≤ 0) : (arcDirection k l r z : ℂ) = -1 := by
  have hre := re_arcFunction_neg h2
  set x := (arcFunction (domain.val z.1)).re with hx
  have e : arcFunction (domain.val z.1) = (x : ℂ) :=
    Complex.ext rfl (by simp [arcFunction, h1])
  rw [coe_arcDirection, e, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hre]
  push_cast
  field_simp [Complex.ofReal_ne_zero.2 hre.ne]

end Canon.RoundPants
