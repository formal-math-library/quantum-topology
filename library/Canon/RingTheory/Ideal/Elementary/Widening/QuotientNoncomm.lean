import Canon.RingTheory.Ideal.Elementary
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.Notation

namespace IdealElementaryWidening

/-- In `M₂(ℤ) ⧸ I`, `I` the kernel of reduction mod `2`, the class of the scalar matrix `2` is
`0` and the class of `1` is not `0`; and `M₂(ℤ)` is not commutative: `E₀₁ E₁₀ ≠ E₁₀ E₀₁`. -/
theorem quotient_matrix_int_mod_two :
    Ideal.Quotient.mk (RingHom.ker (RingHom.mapMatrix (m := Fin 2) (Int.castRingHom (ZMod 2)))) 2
        = 0 ∧
      Ideal.Quotient.mk (RingHom.ker (RingHom.mapMatrix (m := Fin 2) (Int.castRingHom (ZMod 2)))) 1
        ≠ 0 ∧
      ¬ ∀ a b : Matrix (Fin 2) (Fin 2) ℤ, a * b = b * a := by
  refine ⟨Ideal.Quotient.eq_zero_iff_mem.mpr (RingHom.mem_ker.mpr ?_), fun h => ?_, fun h => ?_⟩
  · rw [map_ofNat]
    exact_mod_cast CharP.cast_eq_zero (Matrix (Fin 2) (Fin 2) (ZMod 2)) 2
  · have h1 := RingHom.mem_ker.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    rw [map_one] at h1
    exact one_ne_zero h1
  · have h1 := congrFun (congrFun (h !![0, 1; 0, 0] !![0, 0; 1, 0]) 0) 0
    simp at h1

end IdealElementaryWidening
