/-
Rotating a triangle in a pivotal 2-category.
-/
import Canon.Published2.PivotalTwoCategory.Transpose

/-!
# Rotations of 1-morphisms in a pivotal 2-category

A 1-morphism `A ⊠ X ⟶ Y` of a pivotal 2-category labels a triangle whose edges are labelled with
`A`, `X` and `Y`. If the last vertex of the triangle is counted first, the labels of the edges are
`Y#`, `A` and `X#`, and the triangle is labelled with a 1-morphism `Y# ⊠ A ⟶ X#`.

## Main definitions

* `Published2.PivotalTwoCategory.Rotation V f`: the rotations of `f : A ⊠ X ⟶ Y`.
-/

namespace Published2.PivotalTwoCategory

open CategoryTheory Bicategory SemistrictMonoidal

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (V : Pivotal P) {A X Y : B}

/-- A *rotation* of a 1-morphism `f : A ⊠ X ⟶ Y` of a pivotal 2-category: a 1-morphism
`g : Y# ⊠ A ⟶ X#` with an isomorphism between the composites of `g ⊠ X` with the evaluation
`X# ⊠ X ⟶ I` and of `Y# ⊠ f` with the evaluation `Y# ⊠ Y ⟶ I`.

See more: standard textbooks -/
structure Rotation (f : M.tensorObj A X ⟶ Y) where
  /-- The rotated 1-morphism `g`. -/
  hom : M.tensorObj (V.dualObj Y) A ⟶ V.dualObj X
  /-- The isomorphism of the two composites, both from `Y# ⊠ A ⊠ X` to `I`. -/
  iso : (bendRight V (M.tensorObj (V.dualObj Y) A) X).obj hom ≅
    eqToHom (M.tensorObj_assoc (V.dualObj Y) A X) ≫ (bendLeft V (M.tensorObj A X) Y).obj f

end Published2.PivotalTwoCategory
