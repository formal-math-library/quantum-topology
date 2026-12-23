/-
Gradings of a fusion category by a group, as degrees of the simple objects.
-/
import Canon.TensorCat.Simples
import Mathlib.CategoryTheory.Retract

/-!
# Gradings of a fusion category by a group

A grading of a fusion category `C` by a group `G` is a function `deg` from the isomorphism
classes of simple objects of `C` to `G` such that `deg Z = deg X * deg Y` whenever the simple
object `Z` is a direct summand of the tensor product `X ⊗ Y` of two simple objects.

* `TensorCat.FusionGrading k G C`: such a function, with this property.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w w' v u

/-- A grading of a fusion category `C` over `k` by a group `G`: a function `deg` from the
set of isomorphism classes of simple objects of `C` to `G` such that, whenever `X`, `Y` and
`Z` are simple objects of `C` and `Z` is a direct summand of `X ⊗ Y`, the degree of `Z` is
the product of the degree of `X` and the degree of `Y`.

Convention: the degree of a simple object is the value of `deg` at its isomorphism class; `Z` is a direct summand of `X ⊗ Y` when it is a retract of it, that is when there are morphisms `Z ⟶ X ⊗ Y` and `X ⊗ Y ⟶ Z` whose composite is the identity of `Z`.

See more: dgno-braided-fusion-i p.7; dgno-braided-fusion-i p.7 -/
structure FusionGrading (k : Type w) [Field k] (G : Type w') [Group G] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] where
  /-- The degree of an isomorphism class of simple objects. -/
  deg : SimpleClass C → G
  /-- The degree of a simple direct summand of `X ⊗ Y`, for simple objects `X` and `Y`, is
  the product of the degrees of `X` and `Y`. -/
  deg_eq_mul : ∀ (X Y Z : C) [Simple X] [Simple Y] [Simple Z], Nonempty (Retract Z (X ⊗ Y)) →
    deg (SimpleClass.mk Z) = deg (SimpleClass.mk X) * deg (SimpleClass.mk Y)

end TensorCat
