/-
Tests for open tubes in space.
-/
import Canon.Published3.Knot.OpenTube
import Canon.Knot.Tube
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests for `Published3.IsOpenTube`

The smooth open tubes are the tubes of the smooth knots of three-space; the image of an open tube
is open; the complement of a line is the image of an open tube around a circle.  The same tube run
through twice is not an open tube, nor is one whose parametrisation stops on a cylinder, nor a
linear isomorphism of `ℝ × ℂ` with space.
-/

namespace Published3
namespace IsOpenTubeSanity

open scoped Manifold ContDiff
open Real

/-- Property: the smooth open tubes are the tubes of the smooth knots of three-space. -/
theorem infty_iff (T : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) : IsOpenTube ∞ T ↔
    ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T' : Knot.Tube K), T' 0 = T := by
  constructor
  · intro h
    let K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
      { toFun := fun _ t => T (t, 0)
        contMDiff' := fun _ => (h.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
        periodic' := fun _ t => h.periodic t 0
        mfderiv_ne_zero' := fun _ t h0 => by
          rw [mfderiv_eq_fderiv] at h0
          have h1 : HasFDerivAt (fun t : ℝ => T (t, (0 : ℂ))) _ t :=
            HasFDerivAt.comp t (f := fun t : ℝ => (t, (0 : ℂ)))
              (h.contDiff.differentiable (by simp) (t, 0)).hasFDerivAt
              ((hasFDerivAt_id t).prodMk (hasFDerivAt_const (0 : ℂ) t))
          have h2 : fderiv ℝ T (t, 0) (1, 0) = fderiv ℝ T (t, 0) 0 := by
            rw [map_zero]
            exact congr($(h1.fderiv.symm.trans h0) 1)
          simpa using h.injective_fderiv (t, 0) h2
        injective' := fun i j s t hst => ⟨Subsingleton.elim _ _, (h.injective _ _ hst).2⟩ }
    exact ⟨K,
      { toFun := fun _ => T
        contMDiff' := fun _ => Knot.Tube.contMDiff_of_contDiff h.contDiff
        periodic' := fun _ => h.periodic
        mfderiv_injective' := fun _ p => by
          rw [Knot.Tube.mfderiv_eq_fderiv_of_euclidean]
          exact h.injective_fderiv p
        injective' := fun i j s t w w' hst => ⟨Subsingleton.elim _ _, h.injective _ _ hst⟩
        core' := fun _ _ => rfl }, rfl⟩
  · rintro ⟨K, T', rfl⟩
    refine ⟨?_, T'.periodic 0, fun p => ?_, fun p p' h => (T'.injective h).2⟩
    · have h := T'.contMDiff 0
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
      exact h.contDiff
    · rw [← Knot.Tube.mfderiv_eq_fderiv_of_euclidean]
      exact T'.mfderiv_injective 0 p

/-- Property: an open tube of class `C^r`, `r ≥ 1`, is an open map, so its image is open. -/
theorem isOpenMap {r : WithTop ℕ∞} (hr : r ≠ 0) {T : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (h : IsOpenTube r T) : IsOpenMap T := by
  refine isOpenMap_iff_nhds_le.2 fun p => ?_
  have h1 : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [Complex.finrank_real_complex]
  have h2 : (fderiv ℝ T p).range = ⊤ :=
    LinearMap.range_eq_top.2
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank h1).1 (h.injective_fderiv p))
  exact ((h.contDiff.contDiffAt.hasStrictFDerivAt hr).map_nhds_eq_of_surj h2).ge

/-- The derivative of the tube around the unit circle that fills the complement of the third
axis. -/
theorem fderiv_axisTube (p v : ℝ × ℂ) : fderiv ℝ (fun p : ℝ × ℂ =>
      !₂[exp p.2.re * cos p.1, exp p.2.re * sin p.1, p.2.im]) p v =
    !₂[exp p.2.re * (cos p.1 * v.2.re - sin p.1 * v.1),
      exp p.2.re * (sin p.1 * v.2.re + cos p.1 * v.1), v.2.im] := by
  have h1 : HasFDerivAt (fun p : ℝ × ℂ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℂ) p := hasFDerivAt_fst
  have hre : HasFDerivAt (fun p : ℝ × ℂ => p.2.re)
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt
  have him : HasFDerivAt (fun p : ℝ × ℂ => p.2.im)
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt
  set T : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun p =>
    !₂[exp p.2.re * cos p.1, exp p.2.re * sin p.1, p.2.im]
  have hT : DifferentiableAt ℝ T p := by
    refine differentiableAt_euclidean.2 fun i => ?_
    fin_cases i
    · exact (hre.exp.mul h1.cos).differentiableAt
    · exact (hre.exp.mul h1.sin).differentiableAt
    · exact him.differentiableAt
  have key (i : Fin 3) {f' : ℝ × ℂ →L[ℝ] ℝ} (h : HasFDerivAt (fun p => T p i) f' p) :
      fderiv ℝ T p v i = f' v := by
    have h2 := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp p
      hT.hasFDerivAt).unique h
    exact congr($h2 v)
  ext i
  fin_cases i
  · refine (key 0 (hre.exp.mul h1.cos)).trans ?_
    simp
    ring
  · refine (key 1 (hre.exp.mul h1.sin)).trans ?_
    simp
    ring
  · exact key 2 him

/-- Example: the complement of the third axis is the image of an open tube around the unit
circle. -/
theorem isOpenTube_axisTube : IsOpenTube ∞ (fun p : ℝ × ℂ =>
    !₂[exp p.2.re * cos p.1, exp p.2.re * sin p.1, p.2.im]) where
  contDiff := by
    refine contDiff_euclidean.2 fun i => ?_
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.1 := contDiff_fst
    have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re :=
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).contDiff
    have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im :=
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).contDiff
    fin_cases i
    · exact hre.exp.mul h1.cos
    · exact hre.exp.mul h1.sin
    · exact him
  periodic t w := by simp
  injective_fderiv p := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [fderiv_axisTube] at hv
    have h0 := congr($hv 0)
    have h1 := congr($hv 1)
    have h2 := congr($hv 2)
    simp [(exp_pos p.2.re).ne'] at h0 h1 h2
    have hs := sin_sq_add_cos_sq p.1
    refine Prod.ext ?_ (Complex.ext ?_ h2)
    · simp only [Prod.fst_zero]
      linear_combination cos p.1 * h1 - sin p.1 * h0 - v.1 * hs
    · simp only [Prod.snd_zero, Complex.zero_re]
      linear_combination cos p.1 * h0 + sin p.1 * h1 - v.2.re * hs
  injective p p' h := by
    have h0 : exp p.2.re * cos p.1 = exp p'.2.re * cos p'.1 := congr($h 0)
    have h1 : exp p.2.re * sin p.1 = exp p'.2.re * sin p'.1 := congr($h 1)
    have h2 : p.2.im = p'.2.im := congr($h 2)
    have h3 : Complex.exp (p.2.re + p.1 * Complex.I) =
        Complex.exp (p'.2.re + p'.1 * Complex.I) := by
      apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im, h0, h1]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
    have hr := congr(Complex.re $hk)
    have hi := congr(Complex.im $hk)
    simp at hr hi
    exact ⟨Complex.ext hr h2, k, by linarith⟩

/-- Non-example: the tube that runs around the axis twice is not an open tube. -/
theorem not_isOpenTube_twice : ¬ IsOpenTube 1 (fun p : ℝ × ℂ =>
    !₂[exp p.2.re * cos (2 * p.1), exp p.2.re * sin (2 * p.1), p.2.im]) := by
  intro h
  obtain ⟨-, k, hk⟩ := h.injective (π, 0) (0, 0) (by simp [cos_two_pi, sin_two_pi])
  have h1 : (1 : ℝ) = k * 2 := by
    refine mul_right_cancel₀ pi_ne_zero ?_
    linear_combination hk
  have h2 : (1 : ℤ) = k * 2 := by exact_mod_cast h1
  omega

/-- Non-example: a smooth injective parametrisation whose derivative vanishes in a direction along
the cylinder around the axis is not an open tube. -/
theorem not_isOpenTube_cube : ¬ IsOpenTube 1 (fun p : ℝ × ℂ =>
    !₂[exp (p.2.re ^ 3) * cos p.1, exp (p.2.re ^ 3) * sin p.1, p.2.im]) := by
  intro h
  have h1 : HasDerivAt (fun s : ℝ => ((0 : ℝ), (s : ℂ))) (0, 1) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk Complex.ofRealCLM.hasDerivAt
  have h2 := (h.contDiff.differentiable (by simp) (0, ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) h1
  have h3 : HasDerivAt (fun s : ℝ => exp (s ^ 3)) 0 0 := by
    simpa using (hasDerivAt_pow 3 (0 : ℝ)).exp
  refine absurd (h.injective_fderiv (0, ((0 : ℝ) : ℂ)) (a₁ := (0, 1)) (a₂ := 0) ?_) (by simp)
  rw [map_zero]
  ext i
  refine ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) h2).unique ?_
  fin_cases i
  · simpa [Function.comp_def] using h3
  · simpa [Function.comp_def] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa [Function.comp_def] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

/-- Non-example: a linear isomorphism of `ℝ × ℂ` with space is not an open tube. -/
theorem not_isOpenTube_linear :
    ¬ IsOpenTube 1 (fun p : ℝ × ℂ => !₂[p.1, p.2.re, p.2.im]) := by
  intro h
  have h1 : (0 : ℝ) + 2 * π = 0 := congr($(h.periodic 0 0) 0)
  linarith [pi_pos]

end IsOpenTubeSanity
end Published3
