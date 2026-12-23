import Canon.TensorCat.Basic
import Canon.TensorCat.Centralizer
import Canon.TensorCat.SuperVec
import Mathlib.CategoryTheory.EssentialImage

/-!
# Braided fusion categories over super vector spaces

A braided fusion category over the category `sVec` of super vector spaces is a braided fusion
category together with a braided full embedding of `sVec` whose image is the Müger centre.

## Main definition

* `TensorCat.IsOverSuperVec k e`: the functor `e` from `sVec` makes its target a braided fusion
  category over `sVec`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The braided fusion category `D` over the field `k`, together with the braided functor `e` from
the category `sVec` of super vector spaces over `k`, is a **braided fusion category over `sVec`**:
`e` is additive, `k`-linear, full and faithful, and its image is the Müger centre of `D`, that is,
the objects isomorphic to some `e V` are exactly those that centralize all objects of `D`.

See more: egno-tensor-categories p.280
See more: egno-tensor-categories p.280
Convention: the image of `sVec` is the whole Müger centre; any field `k`, where the source has an algebraically closed one of characteristic `0`. -/
class IsOverSuperVec (k : Type w) [Field k] {D : Type u} [Category.{v} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [BraidedCategory D] [IsFusion k D]
    (e : (SuperVec k).1 ⥤ D) [e.Braided] : Prop extends
    e.Additive, e.Linear k, e.Full, e.Faithful where
  /-- The objects isomorphic to super vector spaces are those of the Müger centre. -/
  essImage_eq_mugerCenter : e.essImage = mugerCenter D

end TensorCat
