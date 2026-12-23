import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Subobject.Lattice

/-!
# The subcomplex of chains of a subspace

The singular simplices of a subspace `A` of a space `X` are singular simplices of `X`, so that the
chains of `A` are a subcomplex of those of `X`. Sums and intersections of such subcomplexes are
formed in the lattice of subobjects of the complex of `X`.

## Main definitions

* `Published2.SingularExcision.chains M A`: the subcomplex `S_*(A; M)` of `S_*(X; M)`.
-/

universe v u w

open CategoryTheory Limits AlgebraicTopology

noncomputable section

namespace Published2.SingularExcision

variable {C : Type w} [Category.{v} C] [Abelian C] [HasCoproducts.{u} C]

/-- The **subcomplex of chains of a subspace** `A` of `X`: the image of `S_*(A; M)` in the complex
`S_*(X; M)` of singular chains with coefficients in `M`.

See more: standard textbooks
Convention: the coefficients are an object of an abelian category with coproducts, for instance a module over a ring. -/
def chains (M : C) {X : TopCat.{u}} (A : Set X) :
    Subobject (((singularChainComplexFunctor C).obj M).obj X) :=
  imageSubobject (((singularChainComplexFunctor C).obj M).map
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of A ⟶ X))

end Published2.SingularExcision
