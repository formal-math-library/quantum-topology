/-
Half-braidings twisted by a comonoidal endofunctor.
-/
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Twisted half-braidings

A half-braiding on an object `X` of a monoidal category moves `X` past every other object. When it
is twisted by a comonoidal endofunctor `T`, the functor is applied to each object that passes `X`.
The objects with a twisted half-braiding form the centre relative to `T`. For the double dual it is
the Drinfeld cocentre; in a crossed extension the objects of degree `g` have half-braidings twisted
by the action of `g`.

## Main definitions

* `Published2.IsTwistedHalfBraiding T σ`: the natural transformation `σ`, with components
  `X ⊗ Y ⟶ T Y ⊗ X`, is a half-braiding on `X` twisted by `T`.
-/

universe v u

namespace Published2

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Let `T` be a comonoidal endofunctor, with the comparisons `T 𝟙 ⟶ 𝟙` and `T (Y ⊗ Z) ⟶ T Y ⊗ T Z`.
A natural transformation with components `σ_Y : X ⊗ Y ⟶ T Y ⊗ X` is a **half-braiding** on the
object `X`, **twisted** by `T`, when

* `σ_𝟙` followed by the comparison `T 𝟙 ⊗ X ⟶ 𝟙 ⊗ X` is the identity of `X`;
* `σ_{Y ⊗ Z}` followed by the comparison `T (Y ⊗ Z) ⊗ X ⟶ T Y ⊗ T Z ⊗ X` is `σ_Y ⊗ Z` followed by
  `T Y ⊗ σ_Z`.

The pairs of such an `X` and `σ` are the objects of the centre relative to `T`.

See more: bruguieres-virelizier-quantum-double-hopf p.30
Convention: the category need not be strict, so the unitors and the associators are written. -/
structure IsTwistedHalfBraiding (T : C ⥤ C) [T.OplaxMonoidal] {X : C}
    (σ : tensorLeft X ⟶ T ⋙ tensorRight X) : Prop where
  unit : σ.app (𝟙_ C) ≫ η T ▷ X = (ρ_ X).hom ≫ (λ_ X).inv
  tensor (Y Z : C) : σ.app (Y ⊗ Z) ≫ δ T Y Z ▷ X =
    (α_ X Y Z).inv ≫ σ.app Y ▷ Z ≫ (α_ (T.obj Y) X Z).hom ≫ T.obj Y ◁ σ.app Z ≫
      (α_ (T.obj Y) (T.obj Z) X).inv

end Published2
