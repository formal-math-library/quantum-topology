/-
Tests of the canonical functor to the Drinfeld centre of a braided category.
-/
import Canon.Published3.Category.PairFunctor
import Canon.TensorCat.DrinfeldCenter.CanonicalFunctor
import Canon.TensorCat.DrinfeldCenter.Embedding.Sanity
import Canon.TensorCat.Factorizable

/-!
# The canonical functor to the Drinfeld centre of a braided category, tested

The half-braiding of a pair is computed; the functor restricts to the two embeddings, is braided for
the braiding on the first copy and the reversed braiding on the second, and is what the functor on
the Deligne product gives on pairs.  In a pointed category its half-braidings are scalars.
-/

namespace Published3.PairFunctorSanity

open CategoryTheory MonoidalCategory TensorCat TensorCat.DrinfeldCenter Published3.DrinfeldCenter

universe w v u u'

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- On underlying objects and morphisms the functor is the tensor product of `C`. -/
theorem pairFunctor_comp_forget : pairFunctor C ⋙ forget C = tensor C :=
  rfl

/-- On pairs the functor is the functor of two variables by which factorizable categories are
defined. -/
theorem uncurry_factorizationBifunctor :
    Functor.uncurry.obj (factorizationBifunctor C) = pairFunctor C :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ((Category.id_comp _).trans ((Category.comp_id _).trans (tensorHom_def _ _))).symm

/-- The half-braiding of the value at `(X, Y)` moves `U` past `Y` by the inverse braiding and then
past `X` by the braiding. -/
theorem halfBraiding_pairFunctor (X Y U : C) :
    (halfBraiding ((pairFunctor C).obj (X, Y)) U).hom = (α_ X Y U).hom ≫ X ◁ (β_ U Y).inv ≫
      (α_ X U Y).inv ≫ (β_ X U).hom ▷ Y ≫ (α_ U X Y).hom :=
  rfl

/-- On the first copy the functor is the embedding with the braiding as half-braiding. -/
theorem nonempty_iso_ofBraided (X : C) :
    Nonempty ((pairFunctor C).obj (X, 𝟙_ C) ≅ (ofBraided C).obj X) :=
  ⟨whiskerLeftIso _ (Functor.Monoidal.εIso (ofReverseBraided C)).symm ≪≫ ρ_ _⟩

/-- On the second copy the functor is the embedding with the inverse braiding as half-braiding. -/
theorem nonempty_iso_ofReverseBraided (Y : C) :
    Nonempty ((pairFunctor C).obj (𝟙_ C, Y) ≅ (ofReverseBraided C).obj Y) :=
  ⟨whiskerRightIso (Functor.Monoidal.εIso (ofBraided C)).symm _ ≪≫ λ_ _⟩

/-- The functor is braided for the braiding of `C` on the first copy and the reversed braiding on
the second. -/
theorem isProdBraided_pairFunctor :
    @IsProdBraided C _ _ _ C _ _ (reverseBraiding C) (TensorCat.DrinfeldCenter C) _ _ _
      (pairFunctor C) _ :=
  fun X X' Y Y' => μ_prod_comp_map_braiding C X X' Y Y'

end General

/-- The canonical functor on the Deligne product of a braided fusion category with itself restricts
to this functor on the objects `X ⊠ Y`. -/
theorem exists_iso_of_isCanonicalFunctor (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [BraidedCategory C] [IsFusion k C] {P : Type u'} [Category.{v} P]
    [Preadditive P] [Linear k P] [MonoidalCategory P] [BraidedCategory P] {T : C × C ⥤ P}
    [T.Monoidal] {G : P ⥤ TensorCat.DrinfeldCenter C} [G.Braided] [G.Additive] [G.Linear k]
    [G.Faithful] (h : IsCanonicalFunctor k T G) :
    ∃ e : T ⋙ G ≅ pairFunctor C, NatTrans.IsMonoidal e.hom :=
  h.exists_iso

section Pointed

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] (b : Bicharacter G R)

/-- In the pointed category of a bicharacter `b` the half-braiding of the value at `(x, y)`, at `u`,
is the scalar `b(u, y)⁻¹ b(x, u)`. -/
theorem scalar_halfBraiding_pairFunctor (x y u : Pointed b) :
    Pointed.scalar (halfBraiding ((pairFunctor (Pointed b)).obj (x, y)) u).hom =
      ((b.toFun u.deg y.deg)⁻¹ : Rˣ) * b.toFun x.deg u.deg := by
  have h : Pointed.scalar ((α_ x y u).hom ≫ x ◁ (β_ u y).inv ≫ (α_ x u y).inv ≫
      (β_ x u).hom ▷ y ≫ (α_ u x y).hom) =
        ((b.toFun u.deg y.deg)⁻¹ : Rˣ) * b.toFun x.deg u.deg := by
    simp
  exact h

/-- For the bicharacter `2 ^ (m n)` on the integers the values at `(1, 0)` and at `(0, 1)` are not
isomorphic. -/
theorem isEmpty_iso_powTwo :
    IsEmpty ((pairFunctor (Pointed powTwo)).obj (⟨1⟩, 𝟙_ _) ≅
      (pairFunctor (Pointed powTwo)).obj (𝟙_ _, ⟨1⟩)) := by
  obtain ⟨e₁⟩ := nonempty_iso_ofBraided (⟨1⟩ : Pointed powTwo)
  obtain ⟨e₂⟩ := nonempty_iso_ofReverseBraided (⟨1⟩ : Pointed powTwo)
  exact ⟨fun e => isEmpty_iso_ofBraided_ofReverseBraided_powTwo.false (e₁.symm ≪≫ e ≪≫ e₂)⟩

end Pointed

end Published3.PairFunctorSanity
