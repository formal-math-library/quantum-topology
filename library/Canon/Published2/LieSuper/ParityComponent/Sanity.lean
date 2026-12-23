import Canon.Published2.LieSuper.ParityComponent
import Mathlib.Tactic

/-!
# Tests for the components of a matrix over a super vector space
-/

namespace Published2.LieSuper.ParityComponentSanity

open Matrix

variable {R : Type*} {ι : Type*} [CommRing R] {ε : ι → ZMod 2} {i j : ZMod 2} {X Y Z : Matrix ι ι R}

/-- The component of degree `i` has degree `i`. -/
theorem parityComponent_mem (X : Matrix ι ι R) : parityComponent ε i X ∈ parityPart ε i :=
  fun _ _ h => if_neg h

/-- A matrix is the sum of its two components. -/
theorem parityComponent_add (X : Matrix ι ι R) :
    parityComponent ε 0 X + parityComponent ε 1 X = X := by
  ext a b
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (ε a + ε b) with h | h <;>
    simp [parityComponent, h]

/-- A matrix of degree `i` is its component of degree `i`, and its other component is zero. -/
theorem parityComponent_of_mem (h : X ∈ parityPart ε i) :
    parityComponent ε j X = if j = i then X else 0 := by
  ext a b
  by_cases hj : ε a + ε b = j
  · subst hj
    by_cases hi : ε a + ε b = i
    · simp [parityComponent, hi]
    · simp [parityComponent, hi, h a b hi]
  · by_cases hi : j = i
    · subst hi
      simp [parityComponent, hj, h a b hj]
    · simp [parityComponent, hi, hj]

/-- The components are the only even and the only odd matrix whose sum is the given one. -/
theorem eq_parityComponent (hY : Y ∈ parityPart ε 0) (hZ : Z ∈ parityPart ε 1) :
    parityComponent ε 0 (Y + Z) = Y ∧ parityComponent ε 1 (Y + Z) = Z := by
  simp [parityComponent_of_mem hY, parityComponent_of_mem hZ]

/-- The component of degree `i` maps the vectors of degree `j`, with entries at the indices of
degree `j` alone, to vectors of degree `i + j`. -/
theorem parityComponent_mulVec [Fintype ι] {v : ι → R} (hv : ∀ a, ε a ≠ j → v a = 0) {a : ι}
    (ha : ε a ≠ i + j) : (parityComponent ε i X *ᵥ v) a = 0 := by
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : ε b = j
  · refine mul_eq_zero_of_left (parityComponent_mem X a b fun h => ha ?_) _
    rw [← h, hb, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · rw [hv b hb, mul_zero]

/-- For one even and one odd basis vector the even component is the diagonal part. -/
theorem parityComponent_two (a b c d : ℚ) :
    parityComponent ![0, 1] 0 !![a, b; c, d] = !![a, 0; 0, d] ∧
      parityComponent ![0, 1] 1 !![a, b; c, d] = !![0, b; c, 0] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [parityComponent, show (1 : ZMod 2) + 1 = 0 from rfl]

end Published2.LieSuper.ParityComponentSanity
