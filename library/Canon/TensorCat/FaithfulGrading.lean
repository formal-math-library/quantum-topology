import Canon.TensorCat.Graded

/-!
# Faithful gradings: no component is zero

A grading of a tensor category by a group is faithful when none of its components is the zero
category.

* `TensorCat.Grading.HasNonzeroComponents γ`: for no `g` are all the objects of degree `g` zero
  objects.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ u₁

namespace Grading

variable {G : Type w} [Group G] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [MonoidalCategory C]

/-- A grading `γ` of a monoidal preadditive category by a group `G` is faithful when none of
its components is zero: for every `g : G`, not all the objects that are homogeneous of degree
`g` are zero objects.

See more: egno-tensor-categories p.101
See more: egno-tensor-categories p.101
Convention: a component is zero when all its objects are zero objects; the category is any monoidal preadditive category with a grading `TensorCat.Grading`, not only a tensor category. -/
def HasNonzeroComponents (γ : Grading G C) : Prop :=
  ∀ g : G, ¬ ∀ X : C, γ.component g X → IsZero X

end Grading

end TensorCat
