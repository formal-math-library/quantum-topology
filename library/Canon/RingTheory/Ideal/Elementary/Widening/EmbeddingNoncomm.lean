import Canon.RingTheory.Ideal.Elementary
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.Matrix.Notation

namespace IdealElementaryWidening

/-- The entrywise map `M₂(ℤ) → M₂(ℚ)` is an injective ring homomorphism with kernel `{0}`; and
`M₂(ℤ)` is not commutative: `E₀₁ E₁₀ ≠ E₁₀ E₀₁`. -/
theorem mapMatrix_intCast_injective :
    Function.Injective (RingHom.mapMatrix (m := Fin 2) (Int.castRingHom ℚ)) ∧
      RingHom.ker (RingHom.mapMatrix (m := Fin 2) (Int.castRingHom ℚ)) = ⊥ ∧
      ¬ ∀ a b : Matrix (Fin 2) (Fin 2) ℤ, a * b = b * a := by
  have hinj : Function.Injective (RingHom.mapMatrix (m := Fin 2) (Int.castRingHom ℚ)) := by
    intro A B h
    ext i j
    have hij := congrFun (congrFun h i) j
    simpa using hij
  refine ⟨hinj, (RingHom.injective_iff_ker_eq_bot _).mp hinj, fun h => ?_⟩
  have h1 := congrFun (congrFun (h !![0, 1; 0, 0] !![0, 0; 1, 0]) 0) 0
  simp at h1

/-- Between commutative rings, as in the source: the inclusion `ℤ → ℚ` is injective with kernel
`{0}`. -/
theorem intCast_rat_injective :
    Function.Injective (Int.castRingHom ℚ) ∧ RingHom.ker (Int.castRingHom ℚ) = ⊥ :=
  ⟨Int.cast_injective, (RingHom.injective_iff_ker_eq_bot _).mp Int.cast_injective⟩

end IdealElementaryWidening
