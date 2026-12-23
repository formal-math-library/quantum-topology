import Canon.Lemmas.Links3.FusionCategory.SimpleSubquotients
import Canon.TensorCat.FusionSubcategory

/-!
# The fusion subcategory with given simple objects

A fusion subcategory of a fusion category is determined by the simple objects that it contains. A
set of isomorphism classes of simple objects arises in this way if it contains the class of the
unit object and all classes that occur in the product of two classes of the set.

## Main definition

* `Published3.fusionSubcategoryOfSimples`: the fusion subcategory with given simple objects.
-/

universe w v u

namespace Published3

open CategoryTheory MonoidalCategory TensorCat

/-- The fusion subcategory of a fusion category `C` whose simple objects are those of a given set
`S` of isomorphism classes. The set `S` must contain the class of the unit object, and with two
classes `a` and `b` every class `c` that occurs in the product of `a` and `b`, that is, with
`N_{ab}^c ≠ 0`. An object of `C` belongs to the subcategory if all its simple subquotients belong to
`S`; since `C` is semisimple, these objects are the finite direct sums of simple objects of `S`.

See more: standard notion (fusion subcategories and based subrings; Etingof, Gelaki, Nikshych and Ostrik, Tensor Categories) -/
def fusionSubcategoryOfSimples (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] {S : Set (SimpleClass C)}
    (hone : SimpleClass.unit k C ∈ S)
    (hmul : ∀ a b c : SimpleClass C, a ∈ S → b ∈ S → fusionCoeff k a.out b.out c.out ≠ 0 → c ∈ S) :
    FusionSubcategory k C where
  obj := simpleSubquotientsIn S
  isFusionSubcategory := isFusionSubcategory_simpleSubquotientsIn k hone hmul

end Published3
