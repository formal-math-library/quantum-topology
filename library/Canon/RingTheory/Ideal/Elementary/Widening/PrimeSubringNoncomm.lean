import Canon.RingTheory.Ideal.Elementary
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.Notation

namespace IdealElementaryWidening

/-- In the ring `M₂(ℤ)` of `2 × 2` integer matrices, the prime subring `⊥` is the range of
`ℤ → M₂(ℤ)`, holds the scalar matrix `2` and not the matrix unit `E₀₁ = !![0, 1; 0, 0]`, and the
characteristic is `0`; and `M₂(ℤ)` is not commutative: `E₀₁ E₁₀ ≠ E₁₀ E₀₁`. -/
theorem primeSubring_matrix_int :
    (⊥ : Subring (Matrix (Fin 2) (Fin 2) ℤ)) = (Int.castRingHom (Matrix (Fin 2) (Fin 2) ℤ)).range ∧
      (2 : Matrix (Fin 2) (Fin 2) ℤ) ∈ (⊥ : Subring (Matrix (Fin 2) (Fin 2) ℤ)) ∧
      !![(0 : ℤ), 1; 0, 0] ∉ (⊥ : Subring (Matrix (Fin 2) (Fin 2) ℤ)) ∧
      ringChar (Matrix (Fin 2) (Fin 2) ℤ) = 0 ∧
      ¬ ∀ a b : Matrix (Fin 2) (Fin 2) ℤ, a * b = b * a := by
  refine ⟨rfl, Subring.mem_bot.mpr ⟨2, by norm_num⟩, fun h => ?_, ringChar.eq _ 0, fun h => ?_⟩
  · obtain ⟨n, hn⟩ := Subring.mem_bot.mp h
    have h01 := congrFun (congrFun hn 0) 1
    simp [Matrix.intCast_apply] at h01
  · have h1 := congrFun (congrFun (h !![0, 1; 0, 0] !![0, 0; 1, 0]) 0) 0
    simp at h1

end IdealElementaryWidening
