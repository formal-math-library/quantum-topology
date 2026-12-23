import Canon.Published3.Braid.FourStrandsToSL
import Canon.Surface.SphereFour
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# Tests of the homomorphism from the braid group on four strands to `SL(2, ℤ)`

The homomorphism is surjective, the generators go to matrices of trace `2`, and the half turn of all
strands goes to the matrix of the hyperelliptic involution.  On words it is the matrix by which
pseudo-Anosov mapping classes of the sphere with four punctures are defined.
-/

namespace Published3.Braid.FourStrandsToSLTests

open _root_.Braid
open scoped MatrixGroups

/-- The braid group on four strands maps onto `SL(2, ℤ)`. -/
theorem fourStrandsToSL_surjective : Function.Surjective fourStrandsToSL := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← SpecialLinearGroup.SL2Z_generators,
    Subgroup.closure_le]
  rintro x (rfl | rfl)
  · exact ⟨(BraidGroup.σ 0 * BraidGroup.σ 1 * BraidGroup.σ 0)⁻¹, by
      simp only [map_inv, map_mul, fourStrandsToSL, BraidGroup.lift_σ]; decide⟩
  · exact ⟨BraidGroup.σ 0, by simp only [fourStrandsToSL, BraidGroup.lift_σ]; decide⟩

/-- The generators go to matrices of trace `2` other than the unit matrix, as Dehn twists do. -/
theorem trace_fourStrandsToSL_σ (i : Fin (4 - 1)) :
    (fourStrandsToSL (BraidGroup.σ i)).1.trace = 2 ∧ fourStrandsToSL (BraidGroup.σ i) ≠ 1 := by
  rw [fourStrandsToSL, BraidGroup.lift_σ]
  revert i
  decide

/-- A half turn of the row of strands lifts to the hyperelliptic involution, which is `-1` on the
homology, and a full turn to the identity. -/
theorem fourStrandsToSL_halfTurn :
    fourStrandsToSL ((BraidGroup.σ 0 * BraidGroup.σ 1 * BraidGroup.σ 2) ^ 2) = -1 ∧
      fourStrandsToSL ((BraidGroup.σ 0 * BraidGroup.σ 1 * BraidGroup.σ 2) ^ 4) = 1 := by
  simp only [map_pow, map_mul, fourStrandsToSL, BraidGroup.lift_σ]
  decide

/-- On the braid of a word it is the matrix of the word in the half twists of the sphere with four
punctures. -/
theorem fourStrandsToSL_mk (w : FreeGroup (Fin 3)) :
    fourStrandsToSL (BraidGroup.mk 4 w) = Surface.SphereFour.homologyMatrix w := by
  rw [fourStrandsToSL, BraidGroup.lift_mk, Surface.SphereFour.homologyMatrix]
  congr 2
  funext i
  fin_cases i <;> rfl

end Published3.Braid.FourStrandsToSLTests
