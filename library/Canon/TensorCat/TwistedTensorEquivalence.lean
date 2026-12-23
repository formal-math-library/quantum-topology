/-
Tensor equivalences twisted by a 3-cocycle of the grading group.
-/
import Canon.TensorCat.Graded
import Canon.GroupCohomology.Cocycle3

/-!
# Tensor equivalences twisted by a 3-cocycle

Let `C` and `D` be `k`-linear monoidal categories, `C` graded by a group `A`, and let `ω` be a
3-cocycle on `A` with values in the units of `k`. A `k`-linear equivalence `F : C ⥤ D` with
isomorphisms `J X Y : F X ⊗ F Y ≅ F (X ⊗ Y)` is an `ω`-twisted tensor equivalence when it
satisfies the associativity law of a tensor functor up to the scalar `ω a b c` on homogeneous
objects of degrees `a`, `b`, `c`. Such an `F` identifies `D` with `C` whose associativity
isomorphism has been multiplied by `ω`.

## Main definition

* `TensorCat.Grading.IsTwistedTensorEquivalence γ ω F J`: the functor `F` with the
  isomorphisms `J` is a tensor equivalence twisted by `ω`, for the grading `γ` of the source.
-/

namespace TensorCat

namespace Grading

open CategoryTheory MonoidalCategory groupCohomology

universe w' w v₁ v₂ u₁ u₂

/-- A functor `F : C ⥤ D` between `k`-linear monoidal categories, together with isomorphisms
`J X Y : F X ⊗ F Y ≅ F (X ⊗ Y)` for all objects `X`, `Y` of `C`, is a *tensor equivalence
twisted by `ω`*, for a grading `γ` of `C` by a group `A` and a function `ω : A → A → A → kˣ`,
when

* `ω` is a 3-cocycle;
* `F` is an equivalence of categories and is `k`-linear;
* `J` is natural in both objects;
* for homogeneous objects `X`, `Y`, `Z` of degrees `a`, `b`, `c`, the composite
  `(F X ⊗ F Y) ⊗ F Z ⟶ F X ⊗ (F Y ⊗ F Z) ⟶ F X ⊗ F (Y ⊗ Z) ⟶ F (X ⊗ (Y ⊗ Z))` of the
  associativity isomorphism of `D` with `J Y Z` and `J X (Y ⊗ Z)` is `ω a b c` times the
  composite `(F X ⊗ F Y) ⊗ F Z ⟶ F (X ⊗ Y) ⊗ F Z ⟶ F ((X ⊗ Y) ⊗ Z) ⟶ F (X ⊗ (Y ⊗ Z))` of
  `J X Y` and `J (X ⊗ Y) Z` with the image under `F` of the associativity isomorphism of `C`.

Convention: there is no datum and no law for the unit objects; `C` and `D` are any `k`-linear monoidal categories, tensor categories over `k` being a case of both; the cocycle is a function of three arguments, one after the other.

See more: egno-tensor-categories p.283 -/
structure IsTwistedTensorEquivalence {k : Type w'} [Field k] {A : Type w} [Group A]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (γ : Grading A C) (ω : A → A → A → kˣ) (F : C ⥤ D)
    (J : ∀ X Y : C, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)) : Prop where
  /-- The function `ω` is a 3-cocycle. -/
  cocycle : IsMulCocycle₃B ω
  /-- The functor is an equivalence of categories. -/
  isEquivalence : F.IsEquivalence
  /-- The functor is additive. -/
  additive : F.Additive
  /-- The functor is `k`-linear. -/
  linear : F.Linear k
  /-- The isomorphisms `J` are natural in both objects. -/
  natural : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
    (F.map f ⊗ₘ F.map g) ≫ (J X' Y').hom = (J X Y).hom ≫ F.map (f ⊗ₘ g)
  /-- The associativity law of a tensor functor, up to the scalar `ω a b c` on homogeneous
  objects of degrees `a`, `b`, `c`. -/
  associativity : ∀ {a b c : A} {X Y Z : C}, γ.component a X → γ.component b Y →
    γ.component c Z →
    (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ (J Y Z).hom ≫ (J X (Y ⊗ Z)).hom =
      (ω a b c : k) • ((J X Y).hom ▷ F.obj Z ≫ (J (X ⊗ Y) Z).hom ≫ F.map (α_ X Y Z).hom)

end Grading

end TensorCat
