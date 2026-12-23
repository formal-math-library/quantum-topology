import Canon.TensorCat.Centralizer
import Canon.TensorCat.Invertible
import Canon.TensorCat.Subcategory
import Canon.TensorCat.SuperVec
import Mathlib.CategoryTheory.EssentialImage

/-!
# s-simple braided categories

A braided s-category is a braided fusion category with a braided tensor functor from the
super vector spaces to its Müger centre.  Its s-subcategories are the fusion subcategories that
contain the image of this functor.

* `TensorCat.IsSSimple k e`: the braided s-category given by `e` is s-simple.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- A braided fusion category `C` over `k` with a `k`-linear braided functor `e` from the super
vector spaces is an s-simple braided s-category when the image of `e` lies in the Müger centre,
`C` is not pointed, and the only fusion subcategories of `C` that contain the image of `e` are
this image and all of `C`.

Convention: `sVec` in `C` is `e`'s essential image, given with `C` as an s-category; read literally, so `C` may be symmetric (the Remark's slightly degenerate is for `C' ≠ C`); a fusion subcategory is given by its class of objects; any field, the source's algebraically closed of characteristic `0`.

See more: dno-structure-witt-group p.19 -/
def IsSSimple (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]
    (e : (SuperVec k).1 ⥤ C) [e.Braided] [e.Additive] [e.Linear k] : Prop :=
  e.essImage ≤ mugerCenter C ∧ ¬ IsPointed C ∧
    ∀ P : ObjectProperty C, IsFusionSubcategory k P → e.essImage ≤ P → P = e.essImage ∨ P = ⊤

end TensorCat
