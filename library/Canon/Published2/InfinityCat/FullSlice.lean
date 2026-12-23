import Canon.InfinityCat.OverSlice
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Objects of a full subcategory over an object

For a full subcategory `D` of an ∞-category `C` and an object `x` of `C`, the values of a left Kan
extension from `D` to `C` are colimits over the objects of `D` over `x`.

## Main definition

* `Published2.fullSlice D t`: the ∞-category `D_{/t}` of the objects of `D` over a diagram `t`.
-/

universe u

open CategoryTheory SSet InfinityCat

namespace Published2

variable {C Y : SSet.{u}}

/-- Let `D` be a full subcategory of an ∞-category `C` and `t : Y ⟶ C` a diagram. The ∞-category
`D_{/t}` of the *objects of `D` over `t`* is the full subcategory of the slice `C_{/t}` spanned by
the objects that the projection from `C_{/t}` to `C` sends into `D`. If `t` is a single object `x`
of `C`, these are the morphisms from objects of `D` to `x`.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.160.
See more: lurie-htt p.289 ; Lurie, Higher Topos Theory, arXiv:math/0608040, Notation 4.3.2.1
Convention: a simplex of the slice belongs to `D_{/t}` when its projection to `C` belongs to `D`, which defines `D_{/t}` for every simplicial subset `D` of a simplicial set `C`; the slice is the fat slice. -/
noncomputable def fullSlice (D : C.Subcomplex) (t : Y ⟶ C) : (altSliceOver t).Subcomplex :=
  D.preimage (altSliceOver.forget t)

end Published2
