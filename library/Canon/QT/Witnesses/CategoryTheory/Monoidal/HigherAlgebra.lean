import Canon.CategoryTheory.Monoidal.HigherAlgebra
import Canon.CategoryTheory.Monoidal.HigherAlgebra.Sanity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Polynomial.AlgebraMap


open CategoryTheory MonoidalCategory Limits

open scoped Polynomial

namespace QT.Witnesses.CategoryTheory.Monoidal.HigherAlgebra

noncomputable def polyMon : Mon (ModuleCat.{0} ℚ) :=
  letI := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℚ ℚ[X])
  Mon.mk (ModuleCat.of ℚ ℚ[X])

noncomputable instance polyMon_isComm : IsCommMonObj polyMon.X where
  mul_comm := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro p q
    exact @mul_comm ℚ[X] _ q p



theorem polyMon_X : (polyMon.X : Type) = ℚ[X] := rfl













noncomputable def vectBraided : BraidedTensorCat.{1, 0} :=
  BraidedTensorCat.mk (ModuleCat.{0} ℚ)


noncomputable def vectHalfBraided : vectBraided.HalfBraidedBialgebra vectBraided :=
  CategoryTheory.HigherAlgebraSanity.idHalfBraidedBialgebra vectBraided


noncomputable def vectLinearAbelian : LinearAbelianCat.{0, 1, 0} ℚ :=
  LinearAbelianCat.mk (ModuleCat.{0} ℚ)


end QT.Witnesses.CategoryTheory.Monoidal.HigherAlgebra
