import Canon.RingTheory.HopfAlgebra.FiniteType
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.Data.Rat.Defs

open TensorProduct

namespace HopfAlgebraFiniteTypeWidening.SemigroupLike

/-- The unit `1 ∈ ℤ`, in `ℤ` viewed as a bialgebra over the ring `ℤ`, is semigroup-like:
`δ(1) = 1 ⊗ 1`. The ground ring `ℤ` is not a field (`not_isField_int`, below), so the source, which
works over a field, does not speak of this instance.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §A.2.2,
unnumbered Definition (pdf p. 474).
Catalogue: qt-def-semigroup-like-element-bialgebra. -/
theorem isSemigroupLikeElem_int_one : IsSemigroupLikeElem ℤ (1 : ℤ) := by
  unfold IsSemigroupLikeElem
  rw [CommSemiring.comul_apply]

/-- The source's standing assumption fails at that instance: the ground ring `ℤ` is not a field.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §A.2.2,
unnumbered Definition (pdf p. 474).
Catalogue: qt-def-semigroup-like-element-bialgebra. -/
theorem not_isField_int : ¬ IsField ℤ := Int.not_isField

/-- Not every element of `ℤ` is semigroup-like: `δ(2) ≠ 2 ⊗ 2`, since the linear
identification `ℤ ⊗ ℤ ≅ ℤ` sends the two sides to `2` and `4`. So the instance above is not met
vacuously.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §A.2.2,
unnumbered Definition (pdf p. 474).
Catalogue: qt-def-semigroup-like-element-bialgebra. -/
theorem not_isSemigroupLikeElem_int_two : ¬ IsSemigroupLikeElem ℤ (2 : ℤ) := by
  unfold IsSemigroupLikeElem
  rw [CommSemiring.comul_apply]
  intro h
  have h' := congrArg (TensorProduct.lid ℤ ℤ) h
  simp only [TensorProduct.lid_tmul, smul_eq_mul] at h'
  norm_num at h'

/-- An instance in the source's case: over the field `ℚ` (a bialgebra over itself), `1` is
semigroup-like.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §A.2.2,
unnumbered Definition (pdf p. 474).
Catalogue: qt-def-semigroup-like-element-bialgebra. -/
theorem isSemigroupLikeElem_rat_one : IsSemigroupLikeElem ℚ (1 : ℚ) := by
  unfold IsSemigroupLikeElem
  rw [CommSemiring.comul_apply]

end HopfAlgebraFiniteTypeWidening.SemigroupLike
