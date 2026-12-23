/-
Traces on preadditive categories.
-/
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Traces on a preadditive category

A trace on a preadditive category `C` with values in an abelian group `A` assigns to every
endomorphism of every object an element of `A`, additively, and takes the same value on `F ≫ G`
and on `G ≫ F`.  The trace of matrices and the trace of endomorphisms of finite-dimensional
vector spaces are examples.

## Main definitions

* `CategoryTheory.Preadditive.Trace C A`: the traces on `C` with values in `A`.
-/

noncomputable section

open CategoryTheory

universe w v u

namespace CategoryTheory.Preadditive

variable (C : Type u) [Category.{v} C] [Preadditive C] (A : Type w) [AddCommGroup A]

/-- A trace on the preadditive category `C` with values in the abelian group `A`: for each object
`X` an additive map `τ_X : End(X) →+ A`, such that `τ_X (F ≫ G) = τ_Y (G ≫ F)` for all
`F : X ⟶ Y` and `G : Y ⟶ X`.  The family `(τ_X)` is the same datum as one additive map on the
direct sum `⊕_X End(X)`, by the universal property of the direct sum.  The preadditive structure
of `C` is part of the data.

See more: bar-natan-tangles-cobordisms p.44 -/
structure Trace where
  /-- The value of `τ` on endomorphisms of `X`, additive. -/
  toFun : ∀ X : C, (X ⟶ X) →+ A
  /-- The trace relation `τ(FG) = τ(GF)`. -/
  comp_comm : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), toFun X (f ≫ g) = toFun Y (g ≫ f)

end CategoryTheory.Preadditive
