import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The Deligne product of semisimple linear categories

For `k`-linear categories `C` and `D`, the `k`-linear product `C ⊗ₖ D` has the pairs `(X, Y)`
as objects and the tensor products `Hom(X, X') ⊗ₖ Hom(Y, Y')` as morphism spaces.  Müger's
product `C ⊠ D` is its completion under finite direct sums.  For semisimple categories whose
simple objects have only scalar endomorphisms (fusion categories over an algebraically closed
field, for example) this completion is Deligne's tensor product of abelian categories.

The completion is not constructed here.  `TensorCat.IsDeligneProduct k T` is the property of
a functor `T : C × D ⥤ E` of exhibiting `E` as that completion: `T` induces isomorphisms on
the tensor products of morphism spaces, `E` has finite direct sums, and each object of `E`
is a finite direct sum of objects `T (X, Y)`.  The property determines `E` and `T` up to a
`k`-linear equivalence: a functor has it exactly when `E` is equivalent, by a `k`-linear
equivalence compatible with `T`, to the completion under finite direct sums of `C ⊗ₖ D`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits TensorProduct

universe w v u₁ u₂ u₃

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]

/-- A functor `T : C × D ⥤ E` between `k`-linear categories exhibits `E` as the Deligne
product `C ⊠ D`, in Müger's form: `E` is the completion under finite direct sums of the
`k`-linear product of `C` and `D`.  That is,

* `E` has finite biproducts;
* for all objects `X`, `X'` of `C` and `Y`, `Y'` of `D`, the assignment `f ⊗ g ↦ T (f, g)`
  is a `k`-linear isomorphism from `Hom(X, X') ⊗ₖ Hom(Y, Y')` onto
  `Hom(T (X, Y), T (X', Y'))` (so `T` is bilinear on morphisms);
* every object of `E` is isomorphic to a biproduct of a finite family of objects
  `T (X i, Y i)`.

See more: muger-subfactors-categories-ii p.6
See more: muger-structure-modular-categories p.11
Convention: Müger's completion under finite direct sums, with no idempotent completion; this is Deligne's universal product (EGNO Definition 1.11.1) when `C` and `D` are semisimple and their simple objects have endomorphism ring `k`, and is not claimed to be it otherwise. -/
structure IsDeligneProduct (T : C × D ⥤ E) : Prop where
  /-- The target has finite direct sums. -/
  hasFiniteBiproducts : HasFiniteBiproducts E
  /-- `f ⊗ g ↦ T (f, g)` is an isomorphism `Hom(X, X') ⊗ Hom(Y, Y') ≃ Hom(T(X,Y), T(X',Y'))`. -/
  exists_homEquiv (X X' : C) (Y Y' : D) :
    ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) ≃ₗ[k] (T.obj (X, Y) ⟶ T.obj (X', Y')),
      ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g)
  /-- Every object of the target is a finite direct sum of objects `T (X, Y)`. -/
  exists_biproduct (Z : E) :
    ∃ (n : ℕ) (X : Fin n → C) (Y : Fin n → D) (b : Bicone fun i => T.obj (X i, Y i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z)

end TensorCat
