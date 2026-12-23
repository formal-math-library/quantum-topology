/-
Slightly degenerate subcategories of a braided fusion category over super vector spaces.
-/
import Canon.TensorCat.Centralizer
import Canon.TensorCat.Subcategory
import Canon.TensorCat.SuperVec
import Mathlib.CategoryTheory.EssentialImage

/-!
# Slightly degenerate s-subcategories

Let `C` be a braided fusion category with a braided tensor functor from the category `sVec` of super
vector spaces.  The s-subcategories of `C` are the fusion subcategories that contain the image of
`sVec`.  An s-subcategory is slightly degenerate when this image is its Müger centre.

## Main definitions

* `Published2.SSubcategory.IsSlightlyDegenerate k e P`: the class `P` of objects of `C` is a slightly
  degenerate s-subcategory.
-/

universe w v u

open CategoryTheory TensorCat

namespace Published2.SSubcategory

/-- Let `C` be a braided fusion category over `k` with a `k`-linear braided functor `e` from the super
vector spaces.  The fusion subcategory `P` of `C` is a **slightly degenerate s-subcategory** when its
Müger centre, formed by the objects of `P` that centralize every object of `P`, is the image of `e`.  In
particular `P` contains the image of `e`.

See more: dno-structure-witt-group p.19
See more: dno-structure-witt-group p.5
Convention: `sVec` in `C` is the essential image of `e`; a fusion subcategory is given by the class of its objects; any field, where the source's is algebraically closed of characteristic `0`. -/
structure IsSlightlyDegenerate (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]
    (e : (SuperVec k).1 ⥤ C) [e.Braided] [e.Additive] [e.Linear k] (P : ObjectProperty C) :
    Prop where
  /-- The class `P` is a fusion subcategory. -/
  isFusionSubcategory : IsFusionSubcategory k P
  /-- The Müger centre of `P` is the image of `sVec`. -/
  inf_centralizer_eq : P ⊓ centralizer P = e.essImage

end Published2.SSubcategory
