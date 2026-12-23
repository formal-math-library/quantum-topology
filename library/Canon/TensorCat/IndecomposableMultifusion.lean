/-
Indecomposable multifusion categories.
-/
import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Products.Basic

/-!
# Indecomposable multifusion categories

* `TensorCat.IsIndecomposableMultifusion k C`: the multifusion category `C` is not zero and does
  not split monoidally as a product of two categories that are both not zero.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

/-- An indecomposable multifusion category over `k`: a multifusion category which is not the
zero category and is not monoidally equivalent to the direct sum (the product category with
the tensor product of pairs) of two monoidal categories that are both not zero.

Convention: the two summands range over all monoidal categories in the universes of `C` and the equivalence over all monoidal equivalences; for multifusion `C` such summands are again multifusion, with linear structures taken from that of `C`.

See more: kong-zheng-center-functor-fully p.13 -/
def IsIndecomposableMultifusion (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] : Prop :=
  IsMultifusion k C ∧ (∃ X : C, ¬ IsZero X) ∧
    ∀ (C₁ C₂ : Type u) [Category.{v} C₁] [Category.{v} C₂] [MonoidalCategory C₁]
      [MonoidalCategory C₂] (F : C ⥤ C₁ × C₂) [F.Monoidal], F.IsEquivalence →
        (∀ X : C₁, IsZero X) ∨ ∀ X : C₂, IsZero X

end TensorCat
