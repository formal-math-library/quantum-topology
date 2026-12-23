/-
Tests of the commutator relation of the four-holed sphere.
-/
import Canon.Published2.FourHoledSphere
import Canon.Skein.Torus.CyclicCommutator
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests of the commutator relation of the four-holed sphere

* For `p = 0` the three relations are the cyclic commutator relations of the torus.
* At `q = 1` the relation says that `x` and `y` commute.
* The relation gives `z` and `p` up to a common shift.
* In a commutative ring it follows from `x y = (q + q⁻¹) z - p`.
* Matrices over `ℤ/17`, with `q = 2`, which satisfy the relation with `p ≠ 0` and do not commute; in
  the other order they do not satisfy it.
-/

namespace Published2.FourHoledSphereSanity

open FourHoledSphere

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B]

/-- The relation written out. -/
theorem commutatorRelation_iff (q : Rˣ) (x y z p : B) :
    CommutatorRelation q x y z p ↔ (q : R) • (x * y) - ((q⁻¹ : Rˣ) : R) • (y * x) =
      ((q : R) ^ 2 - ((q⁻¹ : Rˣ) : R) ^ 2) • z - ((q : R) - ((q⁻¹ : Rˣ) : R)) • p :=
  Iff.rfl

/-- **The torus.**  Without the boundary terms the three relations of three elements in their cyclic
order are the cyclic commutator relations, which hold in the skein algebra of the torus. -/
theorem forall_commutatorRelation_zero_iff (q : Rˣ) (x : Fin 3 → B) :
    (∀ i, CommutatorRelation q (x i) (x (i + 1)) (x (i + 2)) 0) ↔
      Skein.cyclicCommutatorRelators q x ⊆ {0} := by
  rw [Skein.cyclicCommutatorRelators, Set.range_subset_iff]
  refine forall_congr' fun i => ?_
  rw [commutatorRelation_iff, smul_zero, sub_zero, Set.mem_singleton_iff, sub_eq_zero (b := _ • x (i + 2))]

/-- At `q = 1` the relation says that the first two elements commute. -/
theorem commutatorRelation_one_iff (x y z p : B) :
    CommutatorRelation (1 : Rˣ) x y z p ↔ x * y = y * x := by
  rw [commutatorRelation_iff]
  simp [sub_eq_zero]

/-- The last two elements may be shifted together: `z` by `t` and `p` by `(q + q⁻¹) t`. -/
theorem commutatorRelation_add_iff (q : Rˣ) (x y z p t : B) :
    CommutatorRelation q x y (z + t) (p + ((q : R) + ((q⁻¹ : Rˣ) : R)) • t) ↔
      CommutatorRelation q x y z p := by
  rw [commutatorRelation_iff, commutatorRelation_iff]
  have h : ((q : R) ^ 2 - ((q⁻¹ : Rˣ) : R) ^ 2) • (z + t) -
      ((q : R) - ((q⁻¹ : Rˣ) : R)) • (p + ((q : R) + ((q⁻¹ : Rˣ) : R)) • t) =
      ((q : R) ^ 2 - ((q⁻¹ : Rˣ) : R) ^ 2) • z - ((q : R) - ((q⁻¹ : Rˣ) : R)) • p := by
    module
  rw [h]

/-- In a commutative ring the relation follows from `x y = (q + q⁻¹) z - p`. -/
theorem commutatorRelation_of_mul_eq (q : Rˣ) {x y z p : R}
    (h : x * y = ((q : R) + ((q⁻¹ : Rˣ) : R)) * z - p) : CommutatorRelation q x y z p := by
  rw [commutatorRelation_iff]
  simp only [smul_eq_mul]
  linear_combination ((q : R) - ((q⁻¹ : Rˣ) : R)) * h

/-- Over `ℤ/17`, with `q = 2` and `q⁻¹ = 9`, two matrices that do not commute satisfy the relation
with a third one and the boundary term `11`, and do not satisfy it in the other order. -/
theorem commutatorRelation_matrix :
    CommutatorRelation (⟨2, 9, by decide, by decide⟩ : (ZMod 17)ˣ)
        (!![0, 11; 11, 0] : Matrix (Fin 2) (Fin 2) (ZMod 17)) !![0, -44; 44, 0] !![12, 0; 0, -10]
        !![11, 0; 0, 11] ∧
      ¬ CommutatorRelation (⟨2, 9, by decide, by decide⟩ : (ZMod 17)ˣ)
        (!![0, -44; 44, 0] : Matrix (Fin 2) (Fin 2) (ZMod 17)) !![0, 11; 11, 0] !![12, 0; 0, -10]
        !![11, 0; 0, 11] := by
  rw [commutatorRelation_iff, commutatorRelation_iff]
  decide

end Published2.FourHoledSphereSanity
