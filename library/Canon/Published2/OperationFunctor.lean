/-
The functor of several variables of an operation.
-/
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Pi.Basic

/-!
# The functor of an operation

Let `F` give categories for the objects of a category of operators, for instance for the families of
manifolds. When `F` takes the family `X` of the objects `X i` to the product of the categories
`F(X i)`, an operation `f` from the `X i` to `Y` gives a functor of several variables: factorization
homology turns embeddings of disjoint unions into multiplications and actions in this way.

## Main definition

* `Published2.IsOperationFunctor F ρ f T`: the functor `T` of several variables is the one of `f`.
-/

universe v u

open CategoryTheory Bicategory

namespace Published2

/-- Let `F` be a pseudofunctor to categories, `ρ i : X ⟶ Z i` morphisms and `f : X ⟶ Y` a morphism.
The functor `T` from the product of the categories `F(Z i)` to `F(Y)` is **the functor `⊗_f`** of
the operation `f` if the functors `F(ρ i)` give an equivalence from `F(X)` to this product and its
composite with `T` is isomorphic to `F(f)`.

See more: lurie-ha p.182
See more: lurie-ha p.167
Convention: categories in place of ∞-categories; the coCartesian fibration is given as a pseudofunctor, and the functor of an operation, which is defined up to isomorphism, as a condition. -/
def IsOperationFunctor {B : Type*} [Bicategory B] (F : B ⥤ᵖ Cat.{v, u}) {ι : Type*} {X Y : B}
    {Z : ι → B} (ρ : ∀ i, X ⟶ Z i) (f : X ⟶ Y) (T : (∀ i, F.obj (Z i)) ⥤ F.obj Y) : Prop :=
  (Functor.pi' fun i => (F.map (ρ i)).toFunctor).IsEquivalence ∧
    Nonempty ((Functor.pi' fun i => (F.map (ρ i)).toFunctor) ⋙ T ≅ (F.map f).toFunctor)

end Published2
