import Canon.TensorCat.Basic
import Canon.TensorCat.Centralizer.Subcategory
import Canon.TensorCat.Functor
import Canon.TensorCat.SuperVec

/-!
# Slightly degenerate braided fusion categories

The Müger centre `C'` of a braided fusion category `C` is the full subcategory of the objects
that centralize every object of `C`; it is a symmetric fusion category.  The category `C` is
non-degenerate when `C'` is trivial, and it is slightly degenerate when `C'` is as small as a
non-trivial centre without bosons can be: the category `sVec` of super vector spaces.

## Main definition

* `TensorCat.IsSlightlyDegenerate k C`: the Müger centre of the braided fusion category `C`
  over `k` is braided equivalent to the category `TensorCat.SuperVec k` of super vector spaces.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- A braided fusion category `C` over a field `k` is slightly degenerate when its Müger
centre `C'`, the full braided subcategory of the objects of `C` that centralize every object
of `C`, is equivalent to the category `sVec` of super vector spaces over `k` as a symmetric
fusion category: some braided tensor functor from `C'` to `TensorCat.SuperVec k` is an
equivalence of categories.

Convention: the field `k` may be any field, not only an algebraically closed one of characteristic `0`; in characteristic `2`, outside the source's domain, the braiding of `TensorCat.SuperVec k` is the exchange of the two factors without sign.

See more: egno-tensor-categories p.335
See more: eno-weakly-group-theoretical p.6
See more: egno-tensor-categories p.335
See more: eno-weakly-group-theoretical p.6 -/
def IsSlightlyDegenerate (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C] : Prop :=
  IsBraidedEquivalent k (mugerCenter C).FullSubcategory (SuperVec k).1

end TensorCat
