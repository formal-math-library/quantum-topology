import Canon.Published2.SplitCategory
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.SimpleModule.Rank

/-!
# Tests for split linear categories

The endomorphism algebra of a simple object of a split category is the field.  Over an algebraically
closed field a category with finite-dimensional morphism spaces is split, and so is the category of
vector spaces over any field.  The category of complex vector spaces, seen as a linear category over
the real numbers, is not split.
-/

namespace Published2.SplitCategorySanity

universe w v u

open CategoryTheory

section

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

/-- A category is split exactly when `k` is the endomorphism algebra of each simple object. -/
theorem isSplitCategory_iff :
    IsSplitCategory k C ↔ ∀ (X : C) [Simple X], Function.Bijective (algebraMap k (End X)) := by
  refine forall₂_congr fun X _ => ⟨fun h => ⟨?_, fun f => ?_⟩, fun h f => ?_⟩
  · have : Nontrivial (End X) := ⟨𝟙 X, 0, id_nonzero X⟩
    exact (algebraMap k (End X)).injective
  · obtain ⟨c, rfl⟩ := h f
    exact ⟨c, Algebra.algebraMap_eq_smul_one c⟩
  · obtain ⟨c, hc⟩ := h.2 f
    exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one (A := End X) c)⟩

/-- Over an algebraically closed field a category with finite-dimensional morphism spaces is
split. -/
theorem isSplitCategory_of_isAlgClosed [IsAlgClosed k] [Limits.HasKernels C]
    [∀ X : C, FiniteDimensional k (X ⟶ X)] : IsSplitCategory k C := fun X _ f => by
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f
  exact ⟨c, hc.symm⟩

end

/-- The category of vector spaces is split. -/
theorem isSplitCategory_moduleCat (k : Type u) [Field k] : IsSplitCategory k (ModuleCat.{u} k) := by
  intro X hX f
  obtain ⟨c, hc, -⟩ := f.hom.existsUnique_eq_smul_id_of_finrank_eq_one
    (isSimpleModule_iff_finrank_eq_one.1 ((simple_iff_isSimpleModule' X).1 hX))
  exact ⟨c, ModuleCat.hom_ext hc⟩

/-- The category of complex vector spaces is not split over the real numbers. -/
theorem not_isSplitCategory_complex : ¬ IsSplitCategory ℝ (ModuleCat.{0} ℂ) := by
  intro h
  obtain ⟨c, hc⟩ := h (ModuleCat.of ℂ ℂ) (ModuleCat.ofHom (Complex.I • LinearMap.id))
  have h1 : Complex.I * 1 = (c : ℂ) * 1 := ConcreteCategory.congr_hom hc (1 : ℂ)
  simpa using congrArg Complex.im h1

end Published2.SplitCategorySanity
