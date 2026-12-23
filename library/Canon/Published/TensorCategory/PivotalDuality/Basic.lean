import Canon.Lemmas.TensorCat.DoubleDualChoice

/-!
# Pivotal dualities

In a monoidal category with chosen right duals, the dual `Xᘁ` of an object `X` comes with a
coevaluation `𝟙_ C ⟶ X ⊗ Xᘁ` and an evaluation `Xᘁ ⊗ X ⟶ 𝟙_ C`. A pivotal duality adds a
coevaluation `𝟙_ C ⟶ Xᘁ ⊗ X` and an evaluation `X ⊗ Xᘁ ⟶ 𝟙_ C`, which make `Xᘁ` a dual of `X` on
the other side too, in such a way that the two duality functors are the same monoidal functor.
A monoidal category with such a duality is a pivotal category.

## Main definitions

* `Published.TensorCategory.PivotalDuality C`: the pivotal dualities on `C`.
-/

universe v u

namespace Published.TensorCategory

open CategoryTheory MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A pivotal duality on a monoidal category `C` with chosen right duals: for every object `X`, a
coevaluation `𝟙_ C ⟶ Xᘁ ⊗ X` and an evaluation `X ⊗ Xᘁ ⟶ 𝟙_ C` which satisfy the two zigzag
identities, so that `Xᘁ` is a left dual of `X` as well as its right dual. The left and the right
duality functor that result have the same values on objects; they are required to have the same
values on morphisms and the same comparison isomorphisms `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`. Then their comparison
isomorphisms `(𝟙_ C)ᘁ ≅ 𝟙_ C` are the same, too.

See more: geer-patureau-virelizier-traces-ideals p.3
Convention: the category need not be strict, and a right dual is Mathlib's, with evaluation `Xᘁ ⊗ X ⟶ 𝟙_ C`; the source calls this a left duality. -/
structure PivotalDuality where
  /-- The coevaluation `𝟙_ C ⟶ Xᘁ ⊗ X` and the evaluation `X ⊗ Xᘁ ⟶ 𝟙_ C` of an object `X`. -/
  pairing (X : C) : ExactPairing (Xᘁ : C) X
  /-- The left dual and the right dual of a morphism are equal. -/
  mate_eq {X Y : C} (f : X ⟶ Y) :
    @leftAdjointMate C _ _ X Y (@HasLeftDual.mk C _ _ X (Xᘁ : C) (pairing X))
      (@HasLeftDual.mk C _ _ Y (Yᘁ : C) (pairing Y)) f = rightAdjointMate f
  /-- The left dual and the right dual of a tensor product are compared with the tensor product of
  the duals by the same isomorphism. -/
  tensorIso_eq (X Y : C) :
    @leftDualTensorIso C _ _ X Y (@HasLeftDual.mk C _ _ X (Xᘁ : C) (pairing X))
      (@HasLeftDual.mk C _ _ Y (Yᘁ : C) (pairing Y))
      (@HasLeftDual.mk C _ _ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (pairing (X ⊗ Y))) = rightDualTensorIso X Y

namespace PivotalDuality

variable {C} (D : PivotalDuality C)

/-- The evaluation `X ⊗ Xᘁ ⟶ 𝟙_ C` of a pivotal duality. -/
def evaluation (X : C) : X ⊗ (Xᘁ : C) ⟶ 𝟙_ C :=
  (D.pairing X).evaluation'

/-- Sliding a morphism through the evaluation of a pivotal duality turns it into its dual. -/
theorem whiskerRight_comp_evaluation {X Y : C} (f : X ⟶ Y) :
    f ▷ (Yᘁ : C) ≫ D.evaluation Y = X ◁ rightAdjointMate f ≫ D.evaluation X := by
  rw [← D.mate_eq]
  exact (@leftAdjointMate_comp_evaluation C _ _ X Y
    (@HasLeftDual.mk C _ _ X (Xᘁ : C) (D.pairing X))
    (@HasLeftDual.mk C _ _ Y (Yᘁ : C) (D.pairing Y)) f).symm

/-- The evaluation of a tensor product is the tensor product of the evaluations, once the dual of
the tensor product is identified with the tensor product of the duals. -/
theorem tensor_evaluation (X Y : C) :
    (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫ D.evaluation (X ⊗ Y) =
      𝟙 _ ⊗≫ X ◁ (D.evaluation Y ▷ (Xᘁ : C)) ⊗≫ D.evaluation X := by
  have h := TensorCat.whiskerLeft_leftDualIso_hom_comp_evaluation
    (@ExactPairing.tensor C _ _ (Yᘁ : C) (Xᘁ : C) Y X (D.pairing Y) (D.pairing X))
    (D.pairing (X ⊗ Y))
  rw [← D.tensorIso_eq]
  exact h

end PivotalDuality

end Published.TensorCategory
