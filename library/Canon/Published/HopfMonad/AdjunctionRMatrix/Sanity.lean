/-
Tests for the R-matrix of a monoidal adjunction.
-/
import Canon.Hopf.FDRep.InductionOpmonoidal
import Canon.Lemmas.CategoryTheory.BimonadAutonomy
import Canon.Lemmas.CategoryTheory.BraidedGradedLines
import Canon.Lemmas.Checks.HopfMonad.RMatrixBijection
import Canon.Published.HopfMonad.AdjunctionRMatrix
import Canon.Published.HopfMonad.ModuleBraiding

/-!
# Tests for the R-matrix of a monoidal adjunction

* For the modules of a Hopf monad it is an R-matrix, and this is inverse to the braided category of
  modules of an R-matrix.
* For the induction along a morphism of bialgebras it is the family that the universal R-matrix
  induces.
* For the identity adjunction of a braided category it is the braiding.
-/

noncomputable section

namespace Published.HopfMonad.AdjunctionRMatrixSanity

universe v u

open CategoryTheory MonoidalCategory Monad

/-- Braided structures with the same braiding are equal. -/
theorem braidedCategory_ext {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {b b' : BraidedCategory C} (h : b.braiding = b'.braiding) : b = b' := by
  cases b
  cases b'
  cases h
  rfl

section Modules

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {T : Monad C} [T.toFunctor.OplaxMonoidal] [T.IsHopfMonad]

attribute [local instance] Monad.Algebra.monoidalCategory Monad.forgetMonoidal

omit [RightRigidCategory C] in
/-- For the modules of a Hopf monad the R-matrix is the braiding of the free modules after the
units. -/
theorem adjunctionRMatrix_eq (b : BraidedCategory T.Algebra) :
    adjunctionRMatrix T.adj = Checks.HopfMonad.rMatrixOfBraiding b := by
  funext X Y
  rw [adjunctionRMatrix, adj_unit]
  change (T.η.app X ⊗ₘ T.η.app Y) ≫ 𝟙 _ ≫ Checks.HopfMonad.freeBraid b X Y ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]
  rfl

/-- Property. For a braiding of the modules of a Hopf monad the family is an R-matrix. -/
theorem isRMatrix_adjunctionRMatrix (b : BraidedCategory T.Algebra) :
    T.IsRMatrix (adjunctionRMatrix T.adj) := by
  rw [adjunctionRMatrix_eq b]
  exact Checks.HopfMonad.isRMatrix_rMatrixOfBraiding b

/-- Property. The braided category of modules of an R-matrix gives this R-matrix back. -/
theorem adjunctionRMatrix_modulesBraidedCategory {R : ∀ X Y : C, X ⊗ Y ⟶ T.obj Y ⊗ T.obj X}
    (hR : T.IsRMatrix R) :
    letI := modulesBraidedCategory hR
    adjunctionRMatrix T.adj = R := by
  let b := modulesBraidedCategory hR
  funext X Y
  have h : adjunctionRMatrix T.adj X Y = Checks.HopfMonad.rMatrixOfBraiding b X Y :=
    congrFun (congrFun (adjunctionRMatrix_eq b) X) Y
  refine h.trans ?_
  change (T.η.app X ⊗ₘ T.η.app Y) ≫ R _ _ ≫ (T.μ.app Y ⊗ₘ T.μ.app X) = R X Y
  rw [reassoc_of% (hR.natural (T.η.app X) (T.η.app Y)), tensorHom_comp_tensorHom, T.right_unit,
    T.right_unit]
  exact (congrArg (R X Y ≫ ·) (id_tensorHom_id _ _)).trans (Category.comp_id _)

/-- Property. Every braiding of the modules is the braiding of its R-matrix. -/
theorem modulesBraidedCategory_adjunctionRMatrix (b : BraidedCategory T.Algebra) :
    modulesBraidedCategory (isRMatrix_adjunctionRMatrix b) = b := by
  refine braidedCategory_ext ?_
  funext M N
  refine Iso.ext (Algebra.Hom.ext ?_)
  change adjunctionRMatrix T.adj M.A N.A ≫ (N.a ⊗ₘ M.a) = _
  rw [adjunctionRMatrix_eq b]
  exact (Checks.HopfMonad.braid_eq b M N).symm

end Modules

section Induction

open Hopf TensorProduct

/-- Value. For the induction along a morphism of bialgebras the R-matrix is the family that the
universal R-matrix induces. -/
theorem adjunctionRMatrix_induceAdjunction {k : Type u} {A : Type v} {B : Type u} [Field k]
    [Ring A] [Bialgebra k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B] (φ : A →ₐc[k] B)
    {R : B ⊗[k] B} (hR : IsUniversalRMatrix k R) (X Y : FDRep k A) :
    let _ := FDRep.braidedCategory hR
    adjunctionRMatrix (FDRep.induceAdjunction (φ : A →ₐ[k] B)) X Y =
      FDRep.inducedRMatrix φ hR X Y := rfl

end Induction

section Identity

/-- Value. For the identity adjunction of a braided category the R-matrix is the braiding. -/
theorem adjunctionRMatrix_id {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (X Y : C) : adjunctionRMatrix (Adjunction.id (C := C)) X Y = (β_ X Y).hom := by
  simp [adjunctionRMatrix]

open RibbonBalancedSanity

/-- Value. For graded lines with the braiding `2 ^ (a c)` and the identity adjunction the R-matrix
in the degrees `1` and `3` is the scalar `8`, where the mirror braiding has `1 / 8`. -/
theorem adjunctionRMatrix_lines :
    v (adjunctionRMatrix (Adjunction.id (C := Ln ℤ)) ⟨1⟩ ⟨3⟩) = 8 := by
  rw [adjunctionRMatrix_id]
  refine (v_braidingZ ⟨1⟩ ⟨3⟩).trans ?_
  norm_num

end Identity

end Published.HopfMonad.AdjunctionRMatrixSanity

end
