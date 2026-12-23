import Canon.Published3.TensorCat.SixjCat
import Canon.CategoryTheory.GradedVecCategories
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.CategoryTheory.Equivalence
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for the objects of the tensor category of a system of 6j-symbols

Over the complex numbers the objects and morphisms are those of `Vec_M`. The spaces are
finite-dimensional.
-/

namespace Published3.SixjCatSanity

universe u w

open CategoryTheory SixjSymbols

noncomputable section

variable {k : Type u} [Field k] {M : Type w} [Fintype M] [DecidableEq M] {D : SixjSymbols k M}

/-- The space of polynomials does not occur in an object: its dimension is infinite. -/
theorem not_exists_polynomial (D : SixjSymbols k M) (a : M) :
    ¬ ∃ A : D.Cat, Nonempty (A.space a ≃ₗ[k] Polynomial k) := by
  rintro ⟨A, ⟨e⟩⟩
  have := A.finite a
  have := Module.Finite.equiv e
  exact Polynomial.not_finite this

/-- The dimensions of the spaces of an object may be prescribed. -/
theorem exists_finrank_eq (D : SixjSymbols k M) (n : M → ℕ) :
    ∃ A : D.Cat, ∀ a, Module.finrank k (A.space a) = n a :=
  ⟨{ space := fun a => ULift.{w} (Fin (n a)) → k }, fun a => by
    change Module.finrank k (ULift.{w} (Fin (n a)) → k) = n a
    simp⟩

/-- Over the complex numbers the objects and morphisms are those of `Vec_M`: the families of
finite-dimensional vector spaces and the families of linear maps. -/
def toVec (D : SixjSymbols ℂ M) : D.Cat ⥤ (gradedVecCategories.{w, w} M).2 where
  obj A := ⟨A.space, A.addCommGroup, A.module, A.finite, Set.toFinite _⟩
  map f := f

theorem isEquivalence_toVec (D : SixjSymbols ℂ M) : (toVec D).IsEquivalence where
  faithful := ⟨fun h => h⟩
  full := ⟨fun f => ⟨f, rfl⟩⟩
  essSurj := ⟨fun X => ⟨@Cat.mk _ _ _ _ _ D X.1 X.2.1 X.2.2.1 X.2.2.2.1, ⟨Iso.refl _⟩⟩⟩

end

end Published3.SixjCatSanity
