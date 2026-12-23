import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The idempotent complete Deligne product of semisimple linear categories

For `k`-linear categories `C` and `D`, the pairs `(X, Y)` with the morphism spaces
`Hom(X, X') ⊗ₖ Hom(Y, Y')` generate, under finite direct sums and direct summands, an idempotent
complete `k`-linear category.  When `C` and `D` are the categories of finite-dimensional modules
over semisimple algebras `A` and `B` with `A ⊗ₖ B` semisimple, it is the category of
finite-dimensional modules over `A ⊗ₖ B`, and it is universal among bilinear functors to idempotent
complete categories with direct sums.

`TensorCat.IsKaroubiDeligneProduct k T` says that the functor `T : C × D ⥤ E` exhibits `E` as this
category.  Direct summands cannot be left out when simple objects have endomorphism rings larger
than `k`: over `ℝ` the object `ℂ ⊠ ℂ` is the sum of two simple objects, neither of which is a sum
of objects `X ⊠ Y`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits TensorProduct

universe w v u₁ u₂ u₃

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]

/-- A functor `T : C × D ⥤ E` between `k`-linear categories exhibits `E` as the Deligne product
`C ⊠ D` of semisimple linear categories, over any field `k`:

* `E` has finite biproducts and its idempotents split;
* for all objects `X`, `X'` of `C` and `Y`, `Y'` of `D`, the assignment `f ⊗ g ↦ T (f, g)` is a
  `k`-linear isomorphism from `Hom(X, X') ⊗ₖ Hom(Y, Y')` onto `Hom(T (X, Y), T (X', Y'))`;
* every object `Z` of `E` is a direct summand of a finite direct sum of objects `T (X i, Y i)`:
  there are morphisms `into i : Z ⟶ T (X i, Y i)` and `back i : T (X i, Y i) ⟶ Z` with
  `∑ i, into i ≫ back i = 𝟙 Z`.

See more: carqueville-runkel-introductory-lectures-tqft p.35
Convention: of the three descriptions of p.35 the formal sums of pairs are completed by direct summands, without which the three are not equivalent over a field that is not algebraically closed; this is `rep(A ⊗ₖ B)` whenever that algebra is semisimple. -/
structure IsKaroubiDeligneProduct (T : C × D ⥤ E) : Prop where
  /-- The target has finite direct sums. -/
  hasFiniteBiproducts : HasFiniteBiproducts E
  /-- Idempotents of the target split. -/
  isIdempotentComplete : IsIdempotentComplete E
  /-- `f ⊗ g ↦ T (f, g)` is an isomorphism `Hom(X, X') ⊗ Hom(Y, Y') ≃ Hom(T(X,Y), T(X',Y'))`. -/
  exists_homEquiv (X X' : C) (Y Y' : D) :
    ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) ≃ₗ[k] (T.obj (X, Y) ⟶ T.obj (X', Y')),
      ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g)
  /-- Every object of the target is a direct summand of a finite direct sum of objects
  `T (X, Y)`. -/
  exists_retract (Z : E) :
    ∃ (n : ℕ) (X : Fin n → C) (Y : Fin n → D) (into : ∀ i, Z ⟶ T.obj (X i, Y i))
      (back : ∀ i, T.obj (X i, Y i) ⟶ Z), ∑ i, into i ≫ back i = 𝟙 Z

end TensorCat
