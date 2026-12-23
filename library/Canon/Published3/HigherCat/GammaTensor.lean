import Canon.Published3.HigherCat.GammaCategory

/-!
# The tensor product of a special Γ-category

In a special Γ-category `P` the value `P⟨2⟩` is equivalent to the pairs of objects of the underlying
category `P⟨1⟩`. Inverting this equivalence and folding gives a tensor product on `P⟨1⟩`, and the
value `P⟨0⟩` gives its unit.

## Main definitions

* `Published3.GammaCategory.tensor`: the tensor product of the underlying category.
* `Published3.GammaCategory.unit`: its unit.
-/

universe v u

namespace Published3.GammaCategory

open CategoryTheory HigherCat

variable {P : SegalGamma ⥤ Cat.{v, u}} (hP : IsSpecial P)

/-- The tensor product on the underlying category `P⟨1⟩` of a special Γ-category `P`: the inverse
of the equivalence from `P⟨2⟩` to the pairs of objects of `P⟨1⟩`, followed by the functor of the
fold map `⟨2⟩ ⟶ ⟨1⟩`.

See more: lurie-ha p.167
Convention: the inverse of the equivalence is chosen; the tensor product is determined up to isomorphism. -/
noncomputable def tensor : gammaLevel P 1 × gammaLevel P 1 ⥤ gammaLevel P 1 :=
  SegalDiagram.tensorFunctor hP

/-- The unit of the tensor product on the underlying category `P⟨1⟩` of a special Γ-category `P`:
the image of an object of `P⟨0⟩` under the functor of the map `⟨0⟩ ⟶ ⟨1⟩`.

See more: lurie-ha p.167
Convention: the object of `P⟨0⟩` is chosen; any two are isomorphic. -/
noncomputable def unit : gammaLevel P 1 :=
  SegalDiagram.unitObj hP

end Published3.GammaCategory
