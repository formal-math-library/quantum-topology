import Canon.Lemmas.Links2.Semigroupal.Examples
import Canon.Published2.Semigroupal.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests for semigroup categories

* The notion is the one of the library.
* Every monoidal category is a semigroup category, and so is every commutative group with its
  multiplication as tensor product of morphisms.
* The empty category is a semigroup category; the first projection of types is a tensor product
  for which no object is a unit.
-/

namespace Published2.Semigroupal.Tests

universe v u

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod

/-- The notion is the semigroup category of the library. -/
theorem semigroupCategory_eq (C : Type u) [Category.{v} C] :
    SemigroupCategory C = CategoryTheory.SemigroupCategory C :=
  rfl

/-- Every monoidal category is a semigroup category with the same tensor product. -/
theorem exists_of_monoidalCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    ∃ S : SemigroupCategory C, S.tensor = tensor C :=
  ⟨SemigroupCategory.ofMonoidal C, rfl⟩

/-- A commutative group, as the category with one object, is a semigroup category for its
multiplication. -/
theorem exists_of_commGroup (A : Type) [CommGroup A] :
    ∃ S : SemigroupCategory (SingleObj A), ∀ {W X Y Z : SingleObj A} (f : W ⟶ X) (g : Y ⟶ Z),
      S.tensor.map (f ×ₘ g) = (f * g : A) :=
  ⟨SemigroupCategory.ofCommGroup A, fun _ _ => rfl⟩

/-- The empty category is a semigroup category, as the empty set is a semigroup, although it has no
object that could be a unit. -/
theorem nonempty_empty : Nonempty (SemigroupCategory (Discrete Empty)) :=
  ⟨SemigroupCategory.fst _⟩

/-- On types, the first projection is the tensor product of a semigroup category for which no object
is a left unit: it does not come from a monoidal category. -/
theorem exists_without_unit : ∃ S : SemigroupCategory Type,
    ∀ e : Type, IsEmpty (𝟭 Type ≅ Prod.sectR e Type ⋙ S.tensor) := by
  refine ⟨SemigroupCategory.fst Type, fun e => ⟨fun l => ?_⟩⟩
  have h : TypeCat.ofHom id = TypeCat.ofHom not :=
    (cancel_mono (l.hom.app Bool)).1 ((l.hom.naturality _).trans
      (l.hom.naturality (TypeCat.ofHom not)).symm)
  exact absurd (congrArg (fun k : Bool ⟶ Bool => k true) h) (by decide)

end Published2.Semigroupal.Tests
