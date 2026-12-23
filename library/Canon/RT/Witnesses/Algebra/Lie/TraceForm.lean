import Canon.Algebra.Lie.TraceForm
import Canon.Algebra.Lie.TraceForm.Sanity


section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RT.Witnesses.Algebra.Lie.TraceForm

open Matrix

theorem toEnd_gl2_std (A : gl2) : LieModule.toEnd ℚ gl2 (Fin 2 → ℚ) A = Matrix.toLin' A := by
  rw [LieModule.toEnd_matrix]; rfl

/-- On the standard representation of `gl₂(ℚ)`, the trace form is `(X, Y) ↦ Tr(XY)`. -/
theorem traceForm_gl2_std_apply (X Y : gl2) :
    LieModule.traceForm ℚ gl2 (Fin 2 → ℚ) X Y = (X * Y).trace := by
  rw [LieModule.traceForm_apply_apply, toEnd_gl2_std, toEnd_gl2_std, ← Matrix.toLin'_mul,
    Matrix.trace_toLin'_eq]

/-- The trace form `Tr(XY)` of the standard representation `ℚ²` of `gl₂(ℚ)` is an invariant
inner product. -/
theorem traceFormGl2 :
    (LieModule.traceForm ℚ gl2 (Fin 2 → ℚ)).IsSymm ∧
      (LieModule.traceForm ℚ gl2 (Fin 2 → ℚ)).lieInvariant gl2 :=
  traceForm_isSymm_and_lieInvariant ℚ gl2 (Fin 2 → ℚ)

/-- The trace form `Tr(XY)` on `gl₂(ℚ)` is nondegenerate: `Tr(X E_{ji}) = X_{ij}`. -/
theorem traceForm_gl2_std_nondegenerate :
    (LieModule.traceForm ℚ gl2 (Fin 2 → ℚ)).Nondegenerate := by
  refine ⟨fun X hX => ?_, fun Y hY => ?_⟩
  · ext i j
    have h := hX (Matrix.single j i 1)
    rw [traceForm_gl2_std_apply] at h
    fin_cases i <;> fin_cases j <;>
      simpa [Matrix.trace, Matrix.mul_apply, Matrix.single, Fin.sum_univ_two] using h
  · ext i j
    have h := hY (Matrix.single j i 1)
    rw [traceForm_gl2_std_apply] at h
    fin_cases i <;> fin_cases j <;>
      simpa [Matrix.trace, Matrix.mul_apply, Matrix.single, Fin.sum_univ_two] using h

end RT.Witnesses.Algebra.Lie.TraceForm

end
