import Canon.TensorCat.WittTheorems.Statements
import Canon.Lemmas.TensorCat.WittGroup.CenterLagrangian
import Canon.Lemmas.TensorCat.WittGroup.LagrangianCenter

/-!
# Drinfeld centres are the categories with a Lagrangian algebra

A braided fusion category is the centre of a fusion category exactly when it has trivial Müger
centre and a Lagrangian algebra `A` (Davydov–Müger–Nikshych–Ostrik 2013): the `A`-modules form
the fusion category, and conversely the central functor provides the algebra.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- A braided fusion category is braided equivalent to a Drinfeld centre exactly when it is
non-degenerate and has a Lagrangian algebra.

Route: that of the paper. For a Lagrangian algebra `A` the central functor into the centre of the
fusion category of `A`-modules (`ProjMod.isFusion`) is full and faithful (`ProjMod.central_full`,
`ProjMod.central_faithful_of_finrank_eq_one`). The dimension of a centre is the square of that of
the fusion category (`DrinfeldCenter.FPdimCat_eq_sq`), and that of the category of modules is the
quotient by the dimension of `A` (`ProjMod.FPdimCat_mul_FPdim`). So the centre has the dimension
of the category (`ProjMod.FPdimCat_drinfeldCenter_mul_FPdim_sq`) and the functor is an equivalence
(`essSurj_of_FPdimCat_le`): this is `ProjMod.isBraidedEquivalent_drinfeldCenter`.
A centre is non-degenerate (`DrinfeldCenter.hasTrivialMugerCenter_of_isFusion`). The right adjoint
of its forgetful functor sends the unit to a connected étale algebra
(`exists_condensable_of_central`) with the dimension of the fusion category
(`FPdimCat_eq_mul_FPdim_of_surjective`, as the forgetful functor is surjective by
`DrinfeldCenter.exists_forget_map_ne_zero`), so the algebra is Lagrangian
(`exists_condensable_FPdim_sq_eq_of_center`).
-/
theorem exists_isBraidedEquivalent_drinfeldCenter_iff_exists_isLagrangianAlgebra_proved
    (k : Type v) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [IsFusion k C] :
    IsFusionCenter k C ↔
    HasTrivialMugerCenter C ∧ ∃ (A : C) (_ : MonObj A), IsLagrangianAlgebra k A := by
  constructor
  · rintro ⟨D, _, _, _, _, _, _, hD, h⟩
    let _ : RigidCategory D := IsMultitensor.rigidCategory k D
    have hC : HasTrivialMugerCenter C := h.hasTrivialMugerCenter_iff.2
      (DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k inferInstance)
    obtain ⟨A, i, hA, hd⟩ := exists_condensable_FPdim_sq_eq_of_center k h
    exact ⟨hC, A, i, hA, hd⟩
  · rintro ⟨hC, A, i, hA, hd⟩
    exact exists_isBraidedEquivalent_drinfeldCenter_of_FPdim_sq_eq k hC hA hd

end TensorCat
