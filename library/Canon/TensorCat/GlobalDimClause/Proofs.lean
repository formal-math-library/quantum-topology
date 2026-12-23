/-
The global dimension of a fusion category is a square root of that of its centre: proof.
-/
import Canon.TensorCat.GlobalDimClause.Statements
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.GlobalDimCenter

/-!
# The square root of the dimension of the centre: proof

The centre of a fusion category in characteristic zero is fusion
(`TensorCat.DrinfeldCenter.isFusion_of_isFusion_of_charZero`) and its global dimension is the
square of that of the category (`TensorCat.globalDim_drinfeldCenter_eq_sq`).
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The centre of a fusion category is fusion, and the global dimension of the category squares
to the global dimension of the centre.

Route: Theorem 2.15 of Etingof–Nikshych–Ostrik is obtained there from weak Hopf algebras and their
quantum doubles. Departure: that the centre is fusion is
`TensorCat.DrinfeldCenter.isFusion_of_isFusion_of_charZero`, by averaging over the simple objects,
and the dimension formula is `TensorCat.globalDim_drinfeldCenter_eq_sq`, by counting the left and
right dimensions of the simple objects of the centre through induction. -/
theorem exists_globalDim_and_sq_drinfeldCenter_proved (k : Type w) [Field k] [IsAlgClosed k]
    [CharZero k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsFusion k C] :
    DrinfeldCenter.IsInherited k C ∧ IsFusion k (DrinfeldCenter C) ∧
      ∃ x : k, globalDim k C = x ∧ globalDim k (DrinfeldCenter C) = x ^ 2 :=
  ⟨DrinfeldCenter.isInherited k C, DrinfeldCenter.isFusion_of_isFusion_of_charZero k,
    globalDim k C, rfl,
    globalDim_drinfeldCenter_eq_sq k C⟩

end TensorCat
