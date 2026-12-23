/-
The trivial component of a grading of a tensor category by a group.
-/
import Canon.TensorCat.Graded

/-!
# The trivial component of a grading

For a grading `C = ⊕_{g ∈ G} C_g` of a tensor category by a group `G`, the trivial component is
the subcategory `C_1` of the objects of degree `1`, the identity element of `G`.  It is a tensor
subcategory of `C`, and `C` is called an extension of `C_1`.

## Main definition

* `TensorCat.Grading.trivialComponent γ`: the trivial component of the grading `γ`, as a class
  of objects of `C`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v₁ u₁

namespace Grading

variable {G : Type w} [Group G] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [MonoidalCategory C]

/-- The trivial component `C_1` of a grading `γ` of a monoidal preadditive category `C` by a
group `G`: the full subcategory of the objects that are homogeneous of degree `1`, the identity
element of `G`.  It contains the unit object and is closed under tensor products, so that it is
a tensor subcategory of `C`; one says that `C` is an extension of `C_1`.

See more: egno-tensor-categories p.100
See more: egno-tensor-categories p.101
See more: egno-tensor-categories p.101
Convention: the full subcategory is given by its class of objects, a `CategoryTheory.ObjectProperty`; the category is any monoidal preadditive category with a grading `TensorCat.Grading`, not only a tensor category. -/
def trivialComponent (γ : Grading G C) : ObjectProperty C :=
  γ.component 1

end Grading

end TensorCat
