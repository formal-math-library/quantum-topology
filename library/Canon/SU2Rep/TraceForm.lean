import Canon.SU2Rep.LieAlgebra

/-!
# The trace form and the standard generators of `su(2)`

On the real Lie algebra `su(2)` of traceless skew-Hermitian `2 × 2` complex matrices
(`SU2Rep.su2`) the trace of a product, `(X, Y) ↦ Tr (X Y)`, is a real symmetric bilinear form,
invariant under the bracket and negative definite. The three matrices `T_a = -(i / 2) σ_a`, with
`σ_a` the Pauli matrices, are a basis of `su(2)` in which the bracket has the structure constants
`ε_{abc}` and the trace form is `-1 / 2` times the identity.

* `SU2Rep.pauliMatrix`: the Pauli matrices `σ₁`, `σ₂`, `σ₃`.
* `SU2Rep.traceForm`: the trace form of `su(2)`.
* `SU2Rep.standardGenerator`: the standard generators `T₁`, `T₂`, `T₃` of `su(2)`.
-/

namespace SU2Rep

open Matrix

/-- The Pauli matrices `σ₁ = !![0, 1; 1, 0]`, `σ₂ = !![0, -i; i, 0]`, `σ₃ = !![1, 0; 0, -1]`,
listed as `pauliMatrix 0`, `pauliMatrix 1`, `pauliMatrix 2`. -/
def pauliMatrix : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The trace form of `su(2)`: the real bilinear form that sends two matrices `X`, `Y` of `su(2)`
to the trace of their product `X * Y`.

See more: standard textbooks
Convention: the trace of a product of two matrices of `su(2)` is a real number; the form is given as its real part, so that it takes its values in `ℝ`. -/
noncomputable def traceForm : LinearMap.BilinForm ℝ su2 :=
  LinearMap.mk₂ ℝ
    (fun X Y : su2 => (Matrix.trace ((X : Matrix (Fin 2) (Fin 2) ℂ) * (Y : Matrix (Fin 2) (Fin 2) ℂ))).re)
    (fun X X' Y => by simp [add_mul])
    (fun c X Y => by simp [trace_smul])
    (fun X Y Y' => by simp [mul_add])
    (fun c X Y => by simp [trace_smul])

/-- The standard generators `T₁`, `T₂`, `T₃` of `su(2)`: the matrix `T_a` is the Pauli matrix
`σ_a` multiplied by `-(i / 2)`.

See more: standard textbooks
Convention: the generators `T₁`, `T₂`, `T₃` are listed as the values at `0`, `1`, `2`. -/
noncomputable def standardGenerator (a : Fin 3) : su2 :=
  ⟨(-(Complex.I / 2)) • pauliMatrix a, by
    refine ⟨?_, ?_⟩
    · fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [pauliMatrix, Complex.ext_iff] <;> norm_num
    · fin_cases a <;> simp [pauliMatrix, trace_fin_two]⟩

end SU2Rep
