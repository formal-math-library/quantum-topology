import Canon.RingTheory.Idempotent.Block
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.LocalRing.Basic

namespace IsCentralIdempotentElem.Sanity

/-- In any ring, `0` and `1` are idempotent. -/
theorem isIdempotentElem_zero_and_one (A : Type*) [Ring A] :
    IsIdempotentElem (0 : A) ∧ IsIdempotentElem (1 : A) :=
  ⟨IsIdempotentElem.zero, IsIdempotentElem.one⟩

/-- The opposite ring `Aᵐᵒᵖ` is commutative if and only if `A` is, and `A` is isomorphic to
`(Aᵐᵒᵖ)ᵐᵒᵖ` as a ring. -/
theorem mulOpposite_comm_iff_and_opOp (A : Type*) [Ring A] :
    ((∀ a b : Aᵐᵒᵖ, a * b = b * a) ↔ ∀ a b : A, a * b = b * a) ∧
      Nonempty (A ≃+* Aᵐᵒᵖᵐᵒᵖ) := by
  refine ⟨⟨fun h a b => ?_, fun h a b => ?_⟩, ⟨RingEquiv.opOp A⟩⟩
  · apply MulOpposite.op_injective
    rw [MulOpposite.op_mul, MulOpposite.op_mul]
    exact h _ _
  · apply MulOpposite.unop_injective
    rw [MulOpposite.unop_mul, MulOpposite.unop_mul]
    exact h _ _

/-- A commutative ring with a unique maximal ideal is local in the (possibly noncommutative)
sense of `IsLocalRing`. -/
theorem isLocalRing_of_existsUnique_isMaximal (R : Type*) [CommRing R]
    (h : ∃! I : Ideal R, I.IsMaximal) : IsLocalRing R :=
  IsLocalRing.of_unique_max_ideal h

/-- In any ring, `0` and `1` are central idempotents. -/
theorem isCentralIdempotentElem_zero_and_one (A : Type*) [Ring A] :
    IsCentralIdempotentElem (0 : A) ∧ IsCentralIdempotentElem (1 : A) :=
  ⟨⟨IsIdempotentElem.zero, Subring.zero_mem _⟩, ⟨IsIdempotentElem.one, Subring.one_mem _⟩⟩

/-- In a product of rings `A × B`, the element `(1, 0)` is a central idempotent, the one cutting out
the factor `A`. -/
theorem isCentralIdempotentElem_prod_one_zero (A B : Type*) [Ring A] [Ring B] :
    IsCentralIdempotentElem ((1, 0) : A × B) := by
  refine ⟨?_, Subring.mem_center_iff.mpr fun g => ?_⟩
  · exact Prod.ext (mul_one 1) (mul_zero 0)
  · exact Prod.ext ((mul_one g.1).trans (one_mul g.1).symm)
      ((mul_zero g.2).trans (zero_mul g.2).symm)

/-- The matrix unit `E₁₁` of `M₂(ℤ)` is idempotent but not a central idempotent: it does not
commute with `E₁₂`. -/
theorem matrixUnit_isIdempotentElem_and_not_isCentralIdempotentElem :
    IsIdempotentElem (Matrix.of ![![1, 0], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℤ) ∧
      ¬ IsCentralIdempotentElem (Matrix.of ![![1, 0], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℤ) := by
  refine ⟨?_, fun h => ?_⟩
  · unfold IsIdempotentElem
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · have hc := congrFun (congrFun
      (Subring.mem_center_iff.mp h.2
        (Matrix.of ![![0, 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℤ)) 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at hc

/-- The integer `2` is central in `ℤ` but is not a central idempotent, since `2 * 2 ≠ 2`. -/
theorem two_mem_center_and_not_isCentralIdempotentElem :
    (2 : ℤ) ∈ Subring.center ℤ ∧ ¬ IsCentralIdempotentElem (2 : ℤ) := by
  refine ⟨Subring.mem_center_iff.mpr fun g => mul_comm g 2, fun h => ?_⟩
  have h2 : (2 : ℤ) * 2 = 2 := h.1
  norm_num at h2

end IsCentralIdempotentElem.Sanity
