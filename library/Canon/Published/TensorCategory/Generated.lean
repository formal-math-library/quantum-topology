/-
Collections of objects that generate a tensor category.
-/
import Canon.Skein.Spider.WordProduct
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# Collections of objects that generate a tensor category

Every representation of a compact group of matrices is a piece of a sum of tensor products of copies
of the given representation and of its dual.  So these two objects generate the tensor category of
all representations.

## Main definition

* `Published.IsTensorGeneratedBy X`: the objects `X a` generate the tensor category.
-/

open CategoryTheory Limits

universe u v w

namespace Published

/-- The tensor category `C` is **tensor-generated** by the collection of objects `X a` when every
object `V` of `C` is a subquotient of a finite direct sum `B` of tensor products of these objects:
there are a subobject `W` of `B` and an epimorphism from `W` to `V`.

See more: egno-tensor-categories p.126 -/
def IsTensorGeneratedBy {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]
    {α : Type w} (X : α → C) : Prop :=
  ∀ V : C, ∃ (N : ℕ) (s : Fin N → List α) (B : Bicone fun i => Skein.tensorWord X (s i)) (W : C)
    (i : W ⟶ B.pt) (p : W ⟶ V), Nonempty B.IsBilimit ∧ Mono i ∧ Epi p

end Published
