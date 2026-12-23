/-
Tests of the centre of the arc algebra.
-/
import Canon.Published3.ArcAlgebra.Centre

/-!
# The centre of the arc algebra, tested

* A central element `z` is the sum of its family, whose members are `1_a z`.
* The ring `H¹` is commutative.  When there are two matchings the unit `1_a` is not central, so `H²`
  is not commutative.
-/

namespace Published3.ArcAlgebra.CentreSanity

open KhovanovArc

/-- A central element is the sum of the members of its family. -/
theorem sum_centreEquiv (n : ℕ) (z : Subring.center (ArcAlgebra n)) :
    ∑ a, ((centreEquiv n z).1 a : ArcAlgebra n) = z :=
  sum_diagonal_of_mem_center z.2

/-- The member at `a` of the family of a central element `z` is `1_a z`. -/
theorem coe_centreEquiv (n : ℕ) (z : Subring.center (ArcAlgebra n)) (a : Matching n) :
    ((centreEquiv n z).1 a : ArcAlgebra n) = (1 : summand a a) * (z : ArcAlgebra n) := by
  refine (mul_assoc _ _ _).trans ?_
  rw [← Subring.mem_center_iff.1 z.2, ← mul_assoc, coe_one_mul]

/-- The unit `1_a` is not central when there is another matching. -/
theorem coe_one_notMem_center (n : ℕ) (a b : Matching n) (hab : a ≠ b) :
    ((1 : summand a a) : ArcAlgebra n) ∉ Subring.center (ArcAlgebra n) := by
  intro h
  have h := Subring.mem_center_iff.1 h (1 : summand b a)
  rw [mul_coe_one, mul_eq_zero_of_ne (1 : summand a a).2 (1 : summand b a).2 hab] at h
  exact one_ne_zero (((coe_one_apply b a ⟨(a, b), fun _ => false⟩).trans
    (if_pos ⟨rfl, fun _ => rfl⟩)).symm.trans (congrFun h _))

/-- The ring `H¹` is commutative. -/
theorem center_one : Subring.center (ArcAlgebra 1) = ⊤ := by
  obtain ⟨a, ha⟩ : ∃ a : Matching 1, ∀ v : Generator (vertical 1) (verticalState 1),
      v.1 = (a, a) := by
    decide +kernel
  refine eq_top_iff.2 fun z _ => Subring.mem_center_iff.2 fun x => ?_
  have h := congrArg Subtype.val
    (mul_comm (⟨x, fun v _ => ha v⟩ : summand a a) ⟨z, fun v _ => ha v⟩)
  rwa [coe_mul, coe_mul] at h

end Published3.ArcAlgebra.CentreSanity
