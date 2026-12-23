/-
Trivial gradings of a tensor category.
-/
import Canon.TensorCat.TrivialComponent

/-!
# Trivial gradings

A grading `C = ⊕_{g ∈ G} C_g` of a tensor category by a group `G` is trivial when its component
`C_1` is the whole category, so that the other components are zero.

## Main definition

* `Published3.IsTrivialGrading γ`: the grading `γ` is trivial.
-/

namespace Published3

open CategoryTheory

universe w v u

/-- The grading `γ` of `C` by the group `G` is **trivial**: the trivial component `C_1`, the full
subcategory of the objects of degree `1`, is all of `C`.

See more: standard textbooks
See more: egno-tensor-categories p.101
Convention: `C` is any preadditive monoidal category with a grading `TensorCat.Grading`, not only a tensor category. -/
def IsTrivialGrading {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] (γ : TensorCat.Grading G C) : Prop :=
  γ.trivialComponent = ⊤

end Published3
