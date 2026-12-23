/-
Tests for functions of one variable with non-degenerate critical points.
-/
import Canon.Published3.Analysis.MorseOnLine
import Canon.Export.Manifold.PseudoGradient
import Canon.Lemmas.Analysis.SecondDerivative
import Canon.Lemmas.Manifold.Morse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for `Published3.HasNondegenerateCriticalPoints`

* Properties: the condition says that the second derivative is not zero at the zeros of the first;
  with smoothness it is the condition `Export.Manifold.IsMorseFunction` for the line as a manifold;
  the critical points are isolated.
* Examples: the sine, with several critical points of the same value; functions without critical
  points.
* Non-examples: `x ^ 3`, whose only critical point is degenerate, and constant functions.
-/

namespace Published3

namespace MorseOnLineSanity

open Filter
open scoped Manifold ContDiff Topology

variable {f : ℝ → ℝ}

private theorem isCriticalPoint_iff_deriv {x : ℝ} :
    Manifold.IsCriticalPoint 𝓘(ℝ, ℝ) f x ↔ DifferentiableAt ℝ f x ∧ deriv f x = 0 := by
  rw [Manifold.isCriticalPoint_iff_fderiv]
  exact and_congr_right fun _ => ⟨fun h => by rw [← fderiv_apply_one_eq_deriv, h]; rfl,
    fun h => by ext; rw [fderiv_apply_one_eq_deriv, h]; rfl⟩

/-- The condition with derivatives: the second derivative does not vanish where the first does. -/
theorem hasNondegenerateCriticalPoints_iff (hf : Differentiable ℝ f) :
    HasNondegenerateCriticalPoints f ↔ ∀ x, deriv f x = 0 → deriv (deriv f) x ≠ 0 := by
  refine forall_congr' fun x => ?_
  rw [isCriticalPoint_iff_deriv, and_iff_right (hf x)]
  refine forall_congr' fun h => ?_
  rw [Manifold.isNondegenerateCriticalPoint_iff_fderiv, ← Manifold.isCriticalPoint_iff_fderiv,
    and_iff_right (isCriticalPoint_iff_deriv.2 ⟨hf x, h⟩)]
  refine ⟨fun h => ?_, fun h u hu => ⟨1, ?_⟩⟩
  · obtain ⟨v, hv⟩ := h 1 one_ne_zero
    rw [SecondDerivative.fderiv_fderiv_real] at hv
    exact right_ne_zero_of_mul hv
  · rw [SecondDerivative.fderiv_fderiv_real, mul_one]
    exact mul_ne_zero hu h

/-- A smooth function on the line has the property exactly when it is a Morse function on the
line as a manifold with one coordinate. -/
theorem isMorseFunction_iff (hf : ContDiff ℝ ∞ f) :
    Export.Manifold.IsMorseFunction 1 (fun x : EuclideanSpace ℝ (Fin 1) => f (x 0)) ↔
      HasNondegenerateCriticalPoints f := by
  let π : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by decide)
  have hd : Differentiable ℝ f := hf2.differentiable two_ne_zero
  have hd' : Differentiable ℝ (deriv f) := (hf2.deriv' (n := 1)).differentiable one_ne_zero
  have h1 : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) => f (x 0)) (deriv f (x 0) • π) x := fun x => (hd (x 0)).hasDerivAt.comp_hasFDerivAt x π.hasFDerivAt
  have h2 : ∀ x u v : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ (fderiv ℝ fun x : EuclideanSpace ℝ (Fin 1) => f (x 0)) x u v =
        u 0 * v 0 * deriv (deriv f) (x 0) := fun x u v => by
    have e0 : HasDerivAt (deriv f) (deriv (deriv f) (x 0)) (π x) := (hd' (x 0)).hasDerivAt
    have e1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) => deriv f (x 0))
        (deriv (deriv f) (x 0) • π) x := e0.comp_hasFDerivAt x π.hasFDerivAt
    rw [funext fun x => (h1 x).fderiv, (e1.smul_const π).fderiv]
    change deriv (deriv f) (x 0) * u 0 * v 0 = _
    ring
  have h0 : ∀ x : EuclideanSpace ℝ (Fin 1), Manifold.IsCriticalPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      (fun x : EuclideanSpace ℝ (Fin 1) => f (x 0)) x ↔ deriv f (x 0) = 0 := fun x => by
    rw [Manifold.isCriticalPoint_iff_fderiv, and_iff_right (h1 x).differentiableAt, (h1 x).fderiv]
    refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
    have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ => L (EuclideanSpace.single 0 1)) h
    simpa [π] using h3
  rw [hasNondegenerateCriticalPoints_iff hd]
  constructor
  · intro h x hx
    have h3 := h.nondegenerate (EuclideanSpace.single 0 x) ((h0 _).2 (by simpa using hx))
    obtain ⟨v, hv⟩ := (Manifold.isNondegenerateCriticalPoint_iff_fderiv.1 h3).2
      (EuclideanSpace.single 0 1) (by simp)
    rw [h2] at hv
    simpa using right_ne_zero_of_mul hv
  · intro h
    refine ⟨(hf.comp π.contDiff).contMDiff, fun x hx => ?_⟩
    rw [Manifold.isNondegenerateCriticalPoint_iff_fderiv, ← Manifold.isCriticalPoint_iff_fderiv]
    refine ⟨hx, fun u hu => ⟨u, ?_⟩⟩
    have hu0 : u 0 ≠ 0 := fun h0 => hu (by ext i; rw [Subsingleton.elim i 0]; exact h0)
    rw [h2]
    exact mul_ne_zero (mul_ne_zero hu0 hu0) (h _ ((h0 x).1 hx))

/-- The critical points are isolated. -/
theorem eventually_deriv_ne_zero (hf : Differentiable ℝ f) (h : HasNondegenerateCriticalPoints f)
    {x : ℝ} (hx : deriv f x = 0) : ∀ᶠ y in 𝓝[≠] x, deriv f y ≠ 0 := by
  have h1 := (hasNondegenerateCriticalPoints_iff hf).1 h x hx
  have h2 := (differentiableAt_of_deriv_ne_zero h1).hasDerivAt.eventually_ne (c := 0) h1
  exact h2

/-- Example. The critical points of the sine are non-degenerate: where the cosine vanishes the sine
does not. -/
theorem hasNondegenerateCriticalPoints_sin : HasNondegenerateCriticalPoints Real.sin := by
  rw [hasNondegenerateCriticalPoints_iff Real.differentiable_sin]
  intro x hx h
  rw [Real.deriv_sin] at hx h
  rw [Real.deriv_cos] at h
  have h1 := Real.sin_sq_add_cos_sq x
  rw [hx, neg_eq_zero.1 h] at h1
  norm_num at h1

/-- Example. A function without critical points has the property. -/
theorem hasNondegenerateCriticalPoints_id : HasNondegenerateCriticalPoints id := by
  rw [hasNondegenerateCriticalPoints_iff differentiable_id]
  intro x hx
  simp at hx

/-- Non-example. The critical point `0` of `x ^ 3` is degenerate. -/
theorem not_hasNondegenerateCriticalPoints_cube :
    ¬ HasNondegenerateCriticalPoints fun x => x ^ 3 := by
  rw [hasNondegenerateCriticalPoints_iff (by fun_prop)]
  intro h
  have h1 : deriv (fun x : ℝ => x ^ 3) = fun x => 3 * x ^ 2 := by
    funext x
    simp
  rw [h1] at h
  exact h 0 (by simp) (by simp)

/-- Non-example. The critical points of a constant function are degenerate. -/
theorem not_hasNondegenerateCriticalPoints_const (c : ℝ) :
    ¬ HasNondegenerateCriticalPoints fun _ => c := by
  rw [hasNondegenerateCriticalPoints_iff (by fun_prop)]
  simp

end MorseOnLineSanity

end Published3
