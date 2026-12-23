/-
Proof that the adjoint and pointed subcategories of a non-degenerate braided fusion category
centralize each other.
-/
import Canon.Lemmas.TensorCat.UniversalGrading.AdjointSubcategory
import Canon.Lemmas.TensorCat.UniversalGrading.Centralizer
import Canon.Lemmas.TensorCat.UniversalGrading.PointedSimple
import Canon.TensorCat.UniversalGrading.Statements

/-!
# The adjoint and pointed subcategories of a non-degenerate braided fusion category

* `TensorCat.centralizer_adjointSubcategory_eq_maximalPointedSubcategory_proved`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- **The adjoint and pointed subcategories centralize each other**, in a non-degenerate braided
fusion category.

Proves: `TensorCat.centralizer_adjointSubcategory_eq_maximalPointedSubcategory`.

Route: the proof of Drinfeld–Gelaki–Nikshych–Ostrik, Corollary 3.27, from their Proposition 3.25 and
Theorem 3.10. Proposition 3.25, for the whole category, is
`TensorCat.centralizer_eq_maximalPointedSubcategory_of_adjointGenerators`: non-degeneracy turns the
scalar double braidings into invertibility. It rests on Proposition 3.22, that a simple object
centralizes `Y ⊗ Yᘁ` exactly when its double braiding with `Y` is a scalar:
`TensorCat.exists_doubleBraiding_eq_smul_of_centralize` with
`TensorCat.centralize_tensor_of_doubleBraiding_eq_smul`. The double centralizer property (Theorem
3.10) is `TensorCat.centralizer_centralizer_eq_of_mugerCenter_simple_iso_unit`. These give
`TensorCat.centralizer_adjointPart` and `TensorCat.centralizer_maximalPointedSubcategory`, read for
the adjoint subcategory by `TensorCat.adjointSubcategory_eq_adjointPart`; the simple objects of the
pointed subcategory are found by `TensorCat.maximalPointedSubcategory_iff_isInvertible`. -/
theorem centralizer_adjointSubcategory_eq_maximalPointedSubcategory_proved [CharZero k]
    [BraidedCategory C] [RightRigidCategory C] [HasBinaryBiproducts C]
    (hC : HasTrivialMugerCenter C) :
    centralizer (adjointSubcategory C) = maximalPointedSubcategory k C ∧
    centralizer (maximalPointedSubcategory k C) = adjointSubcategory C ∧
    ∀ (X : C), Simple X ∧ maximalPointedSubcategory k C X ↔ IsInvertible X := by
  rw [adjointSubcategory_eq_adjointPart k]
  refine ⟨centralizer_adjointPart k hC, centralizer_maximalPointedSubcategory k hC,
    fun X => ⟨fun h => have := h.1; (maximalPointedSubcategory_iff_isInvertible k X).1 h.2,
      fun h => ⟨?_, fun P _ hP => hP X h⟩⟩⟩
  have := IsFusion.simple_unit k C
  have := h.simple_tensor_left k (𝟙_ C)
  exact Simple.of_iso (ρ_ X).symm

end TensorCat
