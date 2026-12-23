import Canon.RepresentationTheory.Modular.GAlgebra
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Rat.Defs

namespace RT.Witnesses.RepresentationTheory.Modular.GAlgebra

/-- The matrix unit `E₁₁` of `M₂(ℚ)`. -/
def matrixUnitOneOne : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 0]

/-- The matrix unit `E₁₁ ∈ M₂(ℚ)` is a primitive idempotent: if `E₁₁ = f + g` with `f, g`
orthogonal idempotents, then `f = E₁₁ f E₁₁` is a scalar multiple `a E₁₁` with `a² = a`, so
`f = 0` or `f = E₁₁` (and then `g = 0`). Projection onto the indecomposable summand `ℚ × 0`
of `ℚ²`; webb-finite-group-rep-theory, §11.1, p. 189. -/
theorem isPrimitiveIdempotentElem_matrixUnitOneOne :
    IsPrimitiveIdempotentElem matrixUnitOneOne where
  isIdempotentElem := by
    rw [IsIdempotentElem, matrixUnitOneOne, Matrix.mul_fin_two]
    norm_num
  ne_zero := by
    intro h
    have := congrFun (congrFun h 0) 0
    simp [matrixUnitOneOne] at this
  eq_zero_or_eq_zero f g hf hg hfg hgf hsum := by
    have hfe : f * matrixUnitOneOne = f := by rw [← hsum, mul_add, hf.eq, hfg, add_zero]
    have hef : matrixUnitOneOne * f = f := by rw [← hsum, add_mul, hf.eq, hgf, add_zero]
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℚ, f = !![a, b; c, d] :=
      ⟨f 0 0, f 0 1, f 1 0, f 1 1, (Matrix.eta_fin_two f)⟩
    simp only [matrixUnitOneOne, Matrix.mul_fin_two] at hfe hef
    have hb : b = 0 := by
      have := congrFun (congrFun hfe 0) 1; simp at this; exact this.symm
    have hc : c = 0 := by
      have := congrFun (congrFun hef 1) 0; simp at this; exact this.symm
    have hd : d = 0 := by
      have := congrFun (congrFun hfe 1) 1; simp at this; exact this.symm
    subst hb hc hd
    have ha : a * a = a := by
      have := congrFun (congrFun hf.eq 0) 0
      simpa [Matrix.mul_fin_two] using this
    rcases mul_eq_zero.1 (show a * (a - 1) = 0 by rw [mul_sub, ha, mul_one, sub_self])
      with h | h
    · subst h
      left
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    · obtain rfl : a = 1 := sub_eq_zero.1 h
      right
      have : g = matrixUnitOneOne - !![1, 0; 0, 0] := by rw [← hsum]; abel
      rw [this, matrixUnitOneOne, sub_self]

end RT.Witnesses.RepresentationTheory.Modular.GAlgebra
