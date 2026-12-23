/-
Tests of the variation of the trace.
-/
import Canon.Published3.Goldman.TraceVariation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The variation of the trace, tested

The value at `A` is the one element of the Lie algebra whose products with the others have the
derivatives of the trace at `A` as traces.  It is equivariant, zero exactly at the central elements,
and half the difference of `A` and `A⁻¹` for `2 × 2` matrices.
-/

namespace Published3.TraceVariationSanity

open Matrix LieAlgebra.SpecialLinear NormedSpace
open scoped Matrix.Norms.Operator

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [CharZero K]

/-- The variation is the only element of the Lie algebra with the products `tr (A X)`. -/
theorem eq_traceVariation_iff (A : SpecialLinearGroup n K) (Y : sl n K) :
    Y = traceVariation A ↔ ∀ X : sl n K, (Y.1 * X.1).trace = (A.1 * X.1).trace := by
  have key : ∀ X : sl n K, ((traceVariation A).1 * X.1).trace = (A.1 * X.1).trace := fun X => by
    have hX : X.1.trace = 0 := X.2
    rw [traceVariation, sub_mul, smul_mul_assoc, one_mul, trace_sub, trace_smul, hX, smul_zero,
      sub_zero]
  refine ⟨fun h X => h ▸ key X, fun h => Subtype.ext (ext_iff_trace_mul_right.2 fun M => ?_)⟩
  have hM : (M - (M.trace / Fintype.card n) • (1 : Matrix n n K)) ∈ sl n K := by
    show (_ : Matrix n n K).trace = 0
    rcases isEmpty_or_nonempty n with hn | hn
    · exact Finset.sum_of_isEmpty _
    · simp
  have hY : Y.1.trace = 0 := Y.2
  have hA : (traceVariation A).1.trace = 0 := (traceVariation A).2
  have h' := (h ⟨_, hM⟩).trans (key ⟨_, hM⟩).symm
  simpa [mul_sub, hY, hA] using h'

/-- Along a one-parameter group through `A` the real part of the trace has the real part of
`tr (F(A) X)` as derivative. -/
theorem hasDerivAt_re_trace (A : SpecialLinearGroup n ℂ) (X : sl n ℂ) :
    HasDerivAt (fun t : ℝ => (A.1 * exp (t • X.1)).trace.re)
      (((traceVariation A).1 * X.1).trace.re) 0 := by
  rw [(eq_traceVariation_iff A _).1 rfl X]
  have h : HasDerivAt (fun t : ℝ => A.1 * exp (t • X.1)) (A.1 * X.1) 0 := by
    have := HasDerivAt.const_mul A.1 (hasDerivAt_exp_smul_const X.1 (0 : ℝ))
    rwa [zero_smul, exp_zero, one_mul] at this
  exact (Complex.reLm ∘ₗ traceLinearMap n ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h

/-- For `2 × 2` matrices the variation is half the difference of `A` and its inverse. -/
theorem traceVariation_fin_two (A : SpecialLinearGroup (Fin 2) K) :
    (2 : K) • (traceVariation A).1 = A.1 - A⁻¹.1 := by
  rw [SpecialLinearGroup.coe_inv, adjugate_fin_two, traceVariation]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [trace_fin_two] <;> ring

/-- The variation is equivariant. -/
theorem traceVariation_conj (A P : SpecialLinearGroup n K) :
    (traceVariation (P * A * P⁻¹)).1 = P.1 * (traceVariation A).1 * P⁻¹.1 := by
  have hP : P.1 * P⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel P)
  have hP' : P⁻¹.1 * P.1 = 1 := congrArg Subtype.val (inv_mul_cancel P)
  have hA : (P * A * P⁻¹).1 = P.1 * A.1 * P⁻¹.1 := rfl
  show (P * A * P⁻¹).1 - ((P * A * P⁻¹).1.trace / Fintype.card n) • 1 =
    P.1 * (A.1 - (A.1.trace / Fintype.card n) • 1) * P⁻¹.1
  rw [hA, trace_mul_comm, ← mul_assoc, hP', one_mul, mul_sub, sub_mul, mul_smul_comm, mul_one,
    smul_mul_assoc, hP]

/-- The variation is zero exactly at the central elements. -/
theorem traceVariation_eq_zero_iff (A : SpecialLinearGroup n K) :
    traceVariation A = 0 ↔ A ∈ Subgroup.center (SpecialLinearGroup n K) := by
  rw [SpecialLinearGroup.mem_center_iff, Subtype.ext_iff]
  constructor
  · intro h
    have hA : A.1 = scalar n (A.1.trace / Fintype.card n) := by
      rw [scalar_apply, ← smul_one_eq_diagonal]
      exact sub_eq_zero.1 h
    refine ⟨A.1.trace / Fintype.card n, ?_, hA.symm⟩
    have := A.2
    rwa [hA, scalar_apply, det_diagonal, Finset.prod_const] at this
  · rintro ⟨r, -, hr⟩
    show A.1 - (A.1.trace / Fintype.card n) • 1 = 0
    rw [← hr, scalar_apply, trace_diagonal]
    rcases isEmpty_or_nonempty n with hn | hn
    · exact Subsingleton.elim _ _
    · simp [smul_one_eq_diagonal]

end Published3.TraceVariationSanity
