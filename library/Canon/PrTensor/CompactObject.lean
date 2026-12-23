/-
Compact objects of a linear category.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Limits.Preserves.Filtered

/-!
# Compact objects of a linear category

An object `c` of a `k`-linear category is compact when the functor `Hom(c, -)`, with values in
`k`-vector spaces, preserves filtered colimits.  A `k`-linear category is a category `C` with
`Preadditive C` and `Linear k C` for a field `k`; the filtered diagrams are the small ones,
indexed by categories in the universe of the morphisms of `C`.

## Main definitions

* `PrTensor.IsCompactObject k c`: the linear functor `Hom(c, -)` preserves filtered colimits.
-/

namespace PrTensor

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- An object `c` of a `k`-linear category is **compact** when the functor `Hom(c, -)`, taken
with values in `k`-vector spaces, preserves filtered colimits: it carries each colimit cocone of
a small filtered diagram in the category to a colimit cocone of vector spaces, so that the
comparison map from the colimit of the spaces `Hom(c, F j)` to `Hom(c, colim F)` is an
isomorphism.

Convention: a `k`-linear category is a category whose morphisms form `k`-vector spaces with
bilinear composition; tensors of objects by vector spaces are not asked for, and the field `k`
may have any characteristic.

See more: brochier-jordan-snyder-dualizability p.20 -/
def IsCompactObject (c : C) : Prop :=
  PreservesFilteredColimits ((linearCoyoneda k C).obj (op c))

end PrTensor
