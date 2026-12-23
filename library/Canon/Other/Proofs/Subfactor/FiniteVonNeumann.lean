import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Finite von Neumann algebras and II₁ factors

We use the space-free description: a unital C⋆-algebra with a normalised faithful trace, whose
closed unit ball is complete for the distance given by the trace.

## Main definitions

* `Canon.FiniteVonNeumannAlgebra M`: a finite von Neumann algebra with its trace.
* `Canon.IIOneFactor M`: an infinite dimensional finite von Neumann algebra with trivial centre.
* `Canon.FiniteVonNeumannAlgebra.twoNorm`: the norm `‖x‖₂ = tr(x⋆x)^{1/2}`.
-/

open scoped ComplexOrder
open Filter Topology

universe u

namespace Canon

/-- A finite von Neumann algebra: a unital C⋆-algebra with a normalised, faithful, positive trace,
such that the closed unit ball of the C⋆-norm is complete for the metric of the trace.

-/
class FiniteVonNeumannAlgebra (M : Type u) [CStarAlgebra M] where
  /-- The normalised trace. -/
  tr : M →ₗ[ℂ] ℂ
  /-- The trace is tracial. -/
  tr_mul_comm : ∀ a b : M, tr (a * b) = tr (b * a)
  /-- The trace is normalised. -/
  tr_one : tr 1 = 1
  /-- The trace is positive and faithful. -/
  tr_star_mul_self_pos : ∀ a : M, a ≠ 0 → 0 < tr (star a * a)
  /-- A sequence in the unit ball that is Cauchy for the metric of the trace has a limit there. -/
  complete_unitBall : ∀ x : ℕ → M, (∀ n, ‖x n‖ ≤ 1) →
    (∀ ε > (0 : ℝ), ∃ K, ∀ m ≥ K, ∀ n ≥ K,
      (tr (star (x m - x n) * (x m - x n))).re < ε) →
    ∃ a : M, ‖a‖ ≤ 1 ∧ Tendsto (fun n => (tr (star (x n - a) * (x n - a))).re) atTop (𝓝 0)

/-- A II₁ factor: a finite von Neumann algebra of infinite dimension whose centre consists of the
scalars only.
-/
class IIOneFactor (M : Type u) [CStarAlgebra M] [FiniteVonNeumannAlgebra M] : Prop where
  /-- Only the scalars are central. -/
  center_eq : Set.center M = Set.range (algebraMap ℂ M)
  /-- A II₁ factor is infinite dimensional over `ℂ`. -/
  not_finiteDimensional : ¬ FiniteDimensional ℂ M

namespace FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M]

/-- The norm `‖x‖₂ = tr(x⋆x)^{1/2}` of the trace.
-/
noncomputable def twoNorm (x : M) : ℝ := Real.sqrt (tr (star x * x)).re

theorem tr_star_mul_self_nonneg (a : M) : 0 ≤ tr (star a * a) := by
  by_cases h : a = 0
  · simp [h]
  · exact (tr_star_mul_self_pos a h).le

theorem tr_star_mul_self_re_nonneg (a : M) : 0 ≤ (tr (star a * a)).re :=
  (Complex.nonneg_iff.1 (tr_star_mul_self_nonneg a)).1

theorem tr_star_mul_self_re_le (a : M) : (tr (star a * a)).re ≤ ‖a‖ ^ 2 := by
  let _ := CStarAlgebra.spectralOrder M
  have := CStarAlgebra.spectralOrderedRing M
  have pos : ∀ x : M, 0 ≤ x → 0 ≤ tr x := by
    intro x hx
    rw [StarOrderedRing.nonneg_iff] at hx
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy => obtain ⟨s, rfl⟩ := hy; exact tr_star_mul_self_nonneg s
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact add_nonneg hy hz
  have h := pos _ (sub_nonneg.2 (CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := a)))
  have h' : tr (algebraMap ℝ M (‖a‖ ^ 2)) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ M, Algebra.algebraMap_eq_smul_one, map_smul, tr_one]
    simp
  rw [map_sub, h'] at h
  simpa [← Complex.ofReal_pow] using (Complex.nonneg_iff.1 h).1

theorem tr_star_mul_self_re_add_le (a b : M) :
    (tr (star (a + b) * (a + b))).re ≤
      2 * (tr (star a * a)).re + 2 * (tr (star b * b)).re := by
  have h : star (a + b) * (a + b) + star (a - b) * (a - b) =
      star a * a + star a * a + (star b * b + star b * b) := by
    simp only [star_add, star_sub]; noncomm_ring
  have := congrArg (fun x => (tr x).re) h
  simp only [map_add, Complex.add_re] at this
  linarith [tr_star_mul_self_re_nonneg (a - b)]

theorem eq_zero_of_trace_star_mul_self_re_le_zero {a : M} (h : (tr (star a * a)).re ≤ 0) :
    a = 0 := by
  by_contra ha
  have := (Complex.lt_def.1 (tr_star_mul_self_pos a ha)).1
  simp only [Complex.zero_re] at this
  linarith

end FiniteVonNeumannAlgebra

end Canon
