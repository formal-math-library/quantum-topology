import Canon.TensorCat.DrinfeldCenter
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The two embeddings of a braided category into its Drinfeld centre

For a braided monoidal category `C` with braiding `c`, an object `X` carries two half-braidings:
`c_{X,U} : X ⊗ U ≅ U ⊗ X` and `c_{U,X}⁻¹ : X ⊗ U ≅ U ⊗ X`.  They give two functors from `C`
to its Drinfeld centre, both the identity on morphisms:

* `TensorCat.DrinfeldCenter.ofBraided C`, with `X ↦ (X, c_{X,–})`;
* `TensorCat.DrinfeldCenter.ofReverseBraided C`, with `Y ↦ (Y, c_{–,Y}⁻¹)`.

Both are monoidal functors whose coherence isomorphisms are identity morphisms of `C`.  The
first is braided; the second is braided as a functor from `C` with Mathlib's reversed braiding
`CategoryTheory.reverseBraiding C`, whose value at `X`, `Y` is `c_{Y,X}⁻¹`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v u

namespace DrinfeldCenter

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The embedding of a braided monoidal category `C` into its Drinfeld centre with its
structure of a braided monoidal functor: Mathlib's `Center.ofBraided C`, which sends an object
`X` to `X` with the half-braiding `X ⊗ U ≅ U ⊗ X` given by the braiding `c_{X,U}` of `C` and a
morphism to itself, Mathlib's monoidal structure on it, whose structure morphisms are
identities, and the law that it carries the braiding of `C` to the braiding of the centre. -/
@[reducible]
def ofBraidedBundle : (F : C ⥤ DrinfeldCenter C) × F.Braided :=
  ⟨Center.ofBraided C,
    ({ braided := fun X Y => by
        apply Center.Hom.ext
        change 𝟙 _ ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id] } : (Center.ofBraided C).Braided)⟩

/-- The embedding of a braided monoidal category `C` into its Drinfeld centre, a braided
monoidal functor: an object `X` is sent to `X` with the half-braiding `X ⊗ U ≅ U ⊗ X` given by
the braiding `c_{X,U}` of `C`, and a morphism is sent to itself.  This is Mathlib's
`Center.ofBraided C` with values in `TensorCat.DrinfeldCenter C`, the functor of the package
`DrinfeldCenter.ofBraidedBundle C`; its structure of a braided monoidal functor, with
identities as structure morphisms, is the other component of that package and is declared as
an instance after it.

See more: muger-subfactors-categories-ii p.44 -/
def ofBraided : C ⥤ DrinfeldCenter C :=
  (ofBraidedBundle C).1

instance ofBraidedBraided : (ofBraided C).Braided :=
  (ofBraidedBundle C).2

instance ofBraidedMonoidal : (ofBraided C).Monoidal :=
  (ofBraidedBundle C).2.toMonoidal

/-- The embedding into its Drinfeld centre of a braided monoidal category `C` taken with the
reversed braiding, with its structure of a braided monoidal functor: the functor sending an
object `Y` to `Y` with the half-braiding `Y ⊗ U ≅ U ⊗ Y` given by the inverse `c_{U,Y}⁻¹` of
the braiding of `C` and a morphism to itself, Mathlib's monoidal structure on it, whose
structure morphisms are identities, and the law that it carries the reversed braiding
`c_{Y,X}⁻¹` of `C`, Mathlib's `CategoryTheory.reverseBraiding C`, to the braiding of the
centre. -/
@[reducible]
def ofReverseBraidedBundle :
    (F : C ⥤ DrinfeldCenter C) ×
      @Functor.Braided C _ _ (reverseBraiding C) (DrinfeldCenter C) _ _ _ F :=
  ⟨{ obj := fun Y => (⟨Y,
        { β := fun U => (β_ U Y).symm
          monoidal := fun U U' => by simp
          naturality := fun f => by simp }⟩ : Center C)
     map := fun {X Y} f => ({ f := f, comm := fun U => by simp } : Center.Hom _ _) },
    @Functor.Braided.mk C _ _ (reverseBraiding C) (Center C) _ _ _ _
      (@Center.instMonoidalOfBraided C _ _ (reverseBraiding C)) (fun X Y => by
        apply Center.Hom.ext
        change 𝟙 _ ≫ (β_ Y X).inv = (β_ Y X).inv ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id])⟩

/-- The embedding into its Drinfeld centre of a braided monoidal category `C` taken with the
reversed braiding, a braided monoidal functor for that braiding: an object `Y` is sent to `Y`
with the half-braiding `Y ⊗ U ≅ U ⊗ Y` given by the inverse `c_{U,Y}⁻¹` of the braiding of
`C` at `U`, `Y`, and a morphism is sent to itself.  The reversed braiding of `C` is
`c̃_{Y,U} = c_{U,Y}⁻¹`, Mathlib's `CategoryTheory.reverseBraiding C`, and this functor is
Mathlib's `Center.ofBraided` for it; the centre is the same, since it depends only on the
monoidal structure of `C`.  It is the functor of the package
`DrinfeldCenter.ofReverseBraidedBundle C`, whose other component is its structure of a braided
monoidal functor on `C` with the reversed braiding.

See more: muger-subfactors-categories-ii p.44 -/
def ofReverseBraided : C ⥤ DrinfeldCenter C :=
  (ofReverseBraidedBundle C).1

instance ofReverseBraidedMonoidal : (ofReverseBraided C).Monoidal :=
  (ofReverseBraidedBundle C).2.toMonoidal

end DrinfeldCenter

end TensorCat
