/-
Braided actions of a group on a braided monoidal category.
-/
import Canon.TensorCat.GroupAction
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braided actions of a group on a braided category

An action of a group `G` on a braided monoidal category `C` is braided when each of the
monoidal autoequivalences `T_g` by which the elements of `G` act is a braided functor: it takes
the braiding of two objects to the braiding of their images, the tensor products of the images
being identified with the images of the tensor products by the tensor structure of `T_g`.

* `TensorCat.GroupAction.IsBraided T`: the action `T` is braided.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

/-- An action `T` of a group `G` on a braided monoidal category `C` is braided when, for every
`g`, the monoidal autoequivalence `T_g = T.F g` is braided: for all objects `X` and `Y` the
image under `T_g` of the braiding `X ⊗ Y ≅ Y ⊗ X` is the braiding
`T_g X ⊗ T_g Y ≅ T_g Y ⊗ T_g X` of the images, carried along the isomorphisms
`T_g X ⊗ T_g Y ≅ T_g (X ⊗ Y)` and `T_g Y ⊗ T_g X ≅ T_g (Y ⊗ X)` of the tensor structure
of `T_g`.

Convention: `C` is any braided monoidal category, where the source takes a braided fusion category and an action by tensor autoequivalences; on a linear category the functors `T.F g` are asked to be additive and linear by separate hypotheses, as for `TensorCat.GroupAction`.

See more: egno-tensor-categories p.268 -/
def GroupAction.IsBraided {G : Type w} [Group G] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] (T : GroupAction G C) : Prop :=
  ∀ (g : G) (X Y : C),
    (T.F g).map (β_ X Y).hom =
      δ (T.F g) X Y ≫ (β_ ((T.F g).obj X) ((T.F g).obj Y)).hom ≫ μ (T.F g) Y X

end TensorCat
