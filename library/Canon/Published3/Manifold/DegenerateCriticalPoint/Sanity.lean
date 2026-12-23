import Canon.Published3.Manifold.DegenerateCriticalPoint
import Canon.Lemmas.Analysis.SecondDerivative
import Canon.Lemmas.Manifold.Morse
import Canon.Published2.BirthDeath.Point

/-!
# Tests for `Published3.IsDegenerateCriticalPoint`

* They are the interior critical points whose Hessian has a non-zero vector in its kernel; on a
  manifold without boundary a critical point is either non-degenerate or degenerate; in one variable
  they are the common zeros of the first two derivatives.
* Birth–death points of a family of functions are degenerate critical points.
* Quadratic functions.  The origin is a degenerate critical point of `x ^ 2` on the plane and not on
  the line.  On the line it is one for `x ^ 3`.
-/

namespace Published3.DegenerateCriticalPointSanity

open Manifold Set
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ} {x : M}

/-- An interior critical point is degenerate exactly when the Hessian has a non-zero vector in its
kernel. -/
theorem isDegenerateCriticalPoint_iff_exists [IsManifold I 2 M] :
    IsDegenerateCriticalPoint I f x ↔ I.IsInteriorPoint x ∧ IsCriticalPoint I f x ∧
      ∃ v : E, v ≠ 0 ∧ chartHessianB I f x v = 0 := by
  refine and_congr_right fun hx => and_congr_right fun hc => ?_
  rw [isNondegenerateCriticalPoint_iff_of_isInteriorPoint hx, not_and, forall_prop_of_true hc]
  push Not
  exact exists_congr fun v => and_congr_right fun _ => ⟨fun h => by ext u; exact h u,
    fun h u => by rw [h]; rfl⟩

/-- On a manifold without boundary every critical point is either non-degenerate or degenerate. -/
theorem xor_isDegenerateCriticalPoint [IsManifold I 2 M] [BoundarylessManifold I M]
    (h : IsCriticalPoint I f x) :
    Xor (IsNondegenerateCriticalPointB I f x) (IsDegenerateCriticalPoint I f x) := by
  have hx : I.IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  simp [IsDegenerateCriticalPoint, hx, h, Xor, em]

/-- At a birth–death point of a family the function has a degenerate critical point. -/
theorem isDegenerateCriticalPoint_of_isBirthDeathPoint [IsManifold I ∞ M] {F : ℝ → M → ℝ} {s : ℝ}
    (h : Published2.BirthDeath.IsBirthDeathPoint I F s x) :
    IsDegenerateCriticalPoint I (F s) x := by
  obtain ⟨-, hx, hc, v, hv, hK, -⟩ := h
  exact isDegenerateCriticalPoint_iff_exists.2
    ⟨hx, hc, v, hv, LinearMap.mem_ker.1 (hK ▸ Submodule.mem_span_singleton_self v)⟩

end General

section Quadratic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The origin is a degenerate critical point of a quadratic function `B v v` exactly when the
symmetric part of `B` is degenerate. -/
theorem isDegenerateCriticalPoint_bilin_self_iff (B : E →L[ℝ] E →L[ℝ] ℝ) :
    IsDegenerateCriticalPoint 𝓘(ℝ, E) (fun v => B v v) 0 ↔ ∃ v ≠ 0, ∀ w, B v w + B w v = 0 := by
  have h1 : IsCriticalPoint 𝓘(ℝ, E) (fun v => B v v) 0 := by
    rw [isCriticalPoint_iff_fderiv, SecondDerivative.fderiv_bilin_self]
    exact ⟨(SecondDerivative.hasFDerivAt_bilin_self B 0).differentiableAt, map_zero _⟩
  rw [isDegenerateCriticalPoint_iff_exists, chartHessian_eq_fderiv_fderiv,
    SecondDerivative.fderiv_fderiv_bilin_self, and_iff_right BoundarylessManifold.isInteriorPoint,
    and_iff_right h1]
  exact exists_congr fun v => and_congr_right fun _ => ContinuousLinearMap.ext_iff

/-- On the plane the origin is a degenerate critical point of `x ^ 2`, though the Hessian is not
zero. -/
theorem isDegenerateCriticalPoint_plane_sq :
    IsDegenerateCriticalPoint 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => p.1 * p.1) 0 :=
  (isDegenerateCriticalPoint_bilin_self_iff
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ))).2
    ⟨(0, 1), by simp, by simp⟩

/-- The origin is a non-degenerate critical point of `x y`. -/
theorem not_isDegenerateCriticalPoint_saddle :
    ¬ IsDegenerateCriticalPoint 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => p.1 * p.2) 0 := by
  refine fun h => ?_
  obtain ⟨v, hv, h⟩ := (isDegenerateCriticalPoint_bilin_self_iff
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ))).1 h
  refine hv (Prod.ext ?_ ?_)
  · simpa using h (0, 1)
  · simpa using h (1, 0)

end Quadratic

section Line

/-- In one variable a degenerate critical point is a common zero of the first two derivatives. -/
theorem isDegenerateCriticalPoint_real_iff {f : ℝ → ℝ} {x : ℝ} :
    IsDegenerateCriticalPoint 𝓘(ℝ, ℝ) f x ↔
      DifferentiableAt ℝ f x ∧ deriv f x = 0 ∧ deriv (deriv f) x = 0 := by
  have h1 : fderiv ℝ f x = 0 ↔ deriv f x = 0 :=
    ⟨fun h => by rw [← fderiv_apply_one_eq_deriv, h]; rfl,
      fun h => by ext; rw [fderiv_apply_one_eq_deriv, h]; rfl⟩
  rw [isDegenerateCriticalPoint_iff_exists, isCriticalPoint_iff_fderiv, h1, and_assoc,
    chartHessian_eq_fderiv_fderiv]
  refine (and_iff_right BoundarylessManifold.isInteriorPoint).trans
    (and_congr_right fun _ => and_congr_right fun _ => ⟨?_, fun h => ⟨1, one_ne_zero, ?_⟩⟩)
  · rintro ⟨v, hv, h⟩
    have h2 : fderiv ℝ (fderiv ℝ f) x v 1 = 0 := by rw [h]; rfl
    rw [SecondDerivative.fderiv_fderiv_real, mul_one] at h2
    exact (mul_eq_zero.1 h2).resolve_left hv
  · refine ContinuousLinearMap.ext fun u => ?_
    rw [SecondDerivative.fderiv_fderiv_real, h, mul_zero]
    rfl

/-- The origin is a degenerate critical point of `x ^ n` exactly for `n ≥ 3` and for `n = 0`. -/
theorem isDegenerateCriticalPoint_pow_iff {n : ℕ} :
    IsDegenerateCriticalPoint 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ n) 0 ↔ n = 0 ∨ 3 ≤ n := by
  have h1 : deriv (fun x : ℝ => x ^ n) = fun x => (n : ℝ) * x ^ (n - 1) := by
    funext x
    simp
  have h2 : deriv (fun x : ℝ => (n : ℝ) * x ^ (n - 1)) 0 = n * ((n - 1 : ℕ) * 0 ^ (n - 1 - 1)) := by
    simp
  rw [isDegenerateCriticalPoint_real_iff, h1, h2, and_iff_right (by fun_prop)]
  obtain rfl | rfl | rfl | h := (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n)
  · simp
  · simp
  · simp
  · simp [h, show n - 1 ≠ 0 by omega, show n - 1 - 1 ≠ 0 by omega]

end Line

end Published3.DegenerateCriticalPointSanity
