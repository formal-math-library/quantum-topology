import Canon.Published2.DayConvolution.Monoidal
import Canon.Lemmas.Links2.DayConvolution.Existence
import Canon.Lemmas.Links2.DayConvolution.Extension

/-!
# Tests of the Day convolution monoidal structure

The structure exists for every small linear monoidal category. The Yoneda embedding is a monoidal
functor, and tensoring with a presheaf preserves colimits.
-/

namespace Published2.DayConvolution.MonoidalSanity

open CategoryTheory MonoidalCategory Opposite Limits
open CategoryTheory.Linear (LeftModule DayConvolution yonedaModule)

universe w v u

/-- On a small linear monoidal category any two linear presheaves have a Day convolution, so that the
monoidal structure exists. -/
theorem exists_forall {k : Type w} [CommRing k] {A : Type w} [SmallCategory A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] :
    Nonempty (∀ F G : LeftModule k A, DayConvolution k F G) :=
  ⟨fun F G => Classical.choice (exists_dayConvolution F G)⟩

variable {k : Type v} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (d : ∀ F G : LeftModule k C, DayConvolution k F G)

/-- The tensor product of two representable presheaves is represented by the tensor product. -/
theorem nonempty_tensorObj_iso (A B : C) :
    Nonempty ((monoidalCategory d).tensorObj ((yonedaModule k C).obj A) ((yonedaModule k C).obj B) ≅
      (yonedaModule k C).obj (A ⊗ B)) :=
  ⟨yonedaIso _⟩

/-- The Yoneda embedding is a monoidal functor. -/
theorem nonempty_monoidal :
    letI := monoidalCategory d
    Nonempty (yonedaModule k C).Monoidal :=
  letI := monoidalCategory d
  ⟨(coreMonoidal d).toMonoidal⟩

/-- Tensoring with a presheaf, on either side, preserves colimits. -/
theorem preservesColimitsOfShape {J : Type*} [Category* J] (F : LeftModule k C) :
    letI := monoidalCategory d
    PreservesColimitsOfShape J (tensorLeft F) ∧ PreservesColimitsOfShape J (tensorRight F) :=
  ⟨preservesColimitsOfShape_tensorLeft d F, preservesColimitsOfShape_tensorRight d F⟩

end Published2.DayConvolution.MonoidalSanity
