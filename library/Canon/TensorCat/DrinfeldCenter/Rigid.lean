import Canon.TensorCat.DrinfeldCenter
import Canon.Lemmas.DrinfeldCenter.DualInvertible
import Canon.Lemmas.DrinfeldCenter.Forget
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Duals in the Drinfeld centre

The Drinfeld centre of a rigid monoidal category `C` is rigid.  The right dual of an object
`X` with half-braiding `e` is the right dual `Xᘁ` of the underlying object, with the
half-braiding whose component at `U` is the composite

`Xᘁ ⊗ U ⟶ Xᘁ ⊗ U ⊗ X ⊗ Xᘁ ⟶ Xᘁ ⊗ X ⊗ U ⊗ Xᘁ ⟶ U ⊗ Xᘁ`

of the coevaluation of `X`, the inverse of `e` at `U`, and the evaluation of `X`.  The left
dual is the left dual `ᘁX` of the underlying object, with the half-braiding whose inverse at
`U` is the composite

`U ⊗ ᘁX ⟶ ᘁX ⊗ X ⊗ U ⊗ ᘁX ⟶ ᘁX ⊗ U ⊗ X ⊗ ᘁX ⟶ ᘁX ⊗ U`

of the coevaluation, `e` at `U`, and the evaluation.  In both cases the evaluation and the
coevaluation of the dual pair in the centre are those of `C`.

The half-braidings of the duals are isomorphisms because every object of `C` has duals
(`CategoryTheory.HalfBraiding.isIso_rotate_inv`, `CategoryTheory.HalfBraiding.isIso_rotateLeft`).

* `TensorCat.DrinfeldCenter.instRigidCategory`: the centre is rigid, with these right duals and
  left duals.
-/

noncomputable section

namespace TensorCat

namespace DrinfeldCenter

open CategoryTheory MonoidalCategory ExactPairing

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The Drinfeld centre of a rigid monoidal category `C` is rigid.  The right dual of an object
`X` of the centre has as underlying object the right dual `Xᘁ` in `C` of the underlying object
of `X`, and its half-braiding at `U` is the composite of the coevaluation `𝟙_ C ⟶ X ⊗ Xᘁ`
placed on the right of `Xᘁ ⊗ U`, the inverse of the half-braiding of `X` at `U`, and the
evaluation `Xᘁ ⊗ X ⟶ 𝟙_ C` on the left.  The left dual has as underlying object the left dual
`ᘁX` in `C`, and the inverse of its half-braiding at `U` is the composite of the coevaluation
`𝟙_ C ⟶ ᘁX ⊗ X` placed on the left of `U ⊗ ᘁX`, the half-braiding of `X` at `U`, and the
evaluation `X ⊗ ᘁX ⟶ 𝟙_ C` on the right.  The coevaluations and the evaluations of both dual
pairs in the centre are those of `C`.

See more: egno-tensor-categories p.179
See more: muger-subfactors-categories-ii p.11
Convention: the right dual `Xᘁ` is Mathlib's, with evaluation on `Xᘁ ⊗ X`: it is the left dual `X*` of Etingof, Gelaki, Nikshych and Ostrik. `C` is rigid, since the half-braiding of a dual and its inverse use duals of all objects. Half-braidings are `X ⊗ U ≅ U ⊗ X`, the inverses of that source's. -/
instance instRigidCategory : RigidCategory (DrinfeldCenter C) where
  rightDual X :=
    { rightDual := mk ((forget C).obj X)ᘁ
        { β := fun U => @asIso _ _ _ _
            (𝟙 _ ⊗≫ (((forget C).obj X)ᘁ ⊗ U) ◁ η_ ((forget C).obj X) ((forget C).obj X)ᘁ ⊗≫
              ((forget C).obj X)ᘁ ◁ (halfBraiding X U).inv ▷ ((forget C).obj X)ᘁ ⊗≫
                ε_ ((forget C).obj X) ((forget C).obj X)ᘁ ▷ (U ⊗ ((forget C).obj X)ᘁ) ⊗≫ 𝟙 _ :
              ((forget C).obj X)ᘁ ⊗ U ⟶ U ⊗ ((forget C).obj X)ᘁ)
            (HalfBraiding.isIso_rotate_inv (X := (forget C).obj X) (Sigma.snd X) _ U)
          monoidal := HalfBraiding.rotate_inv_monoidal (X := (forget C).obj X) (Sigma.snd X) _
          naturality := HalfBraiding.rotate_inv_naturality (X := (forget C).obj X) (Sigma.snd X) _ }
      exact :=
        { coevaluation' := homMk (η_ ((forget C).obj X) ((forget C).obj X)ᘁ)
            (HalfBraiding.coevaluation_comm (X := (forget C).obj X) (Sigma.snd X) _)
          evaluation' := homMk (ε_ ((forget C).obj X) ((forget C).obj X)ᘁ)
            (HalfBraiding.evaluation_comm (X := (forget C).obj X) (Sigma.snd X) _)
          coevaluation_evaluation' := coevaluation_evaluation_of_forget _ _
            (coevaluation_evaluation ((forget C).obj X) ((forget C).obj X)ᘁ)
          evaluation_coevaluation' := evaluation_coevaluation_of_forget _ _
            (evaluation_coevaluation ((forget C).obj X) ((forget C).obj X)ᘁ) } }
  leftDual X :=
    { leftDual := mk (ᘁ((forget C).obj X))
        { β := fun U => (@asIso _ _ _ _
            (𝟙 _ ⊗≫ η_ (ᘁ((forget C).obj X)) ((forget C).obj X) ▷ (U ⊗ (ᘁ((forget C).obj X))) ⊗≫
              (ᘁ((forget C).obj X)) ◁ (halfBraiding X U).hom ▷ (ᘁ((forget C).obj X)) ⊗≫
                ((ᘁ((forget C).obj X)) ⊗ U) ◁ ε_ (ᘁ((forget C).obj X)) ((forget C).obj X) ⊗≫ 𝟙 _ :
              U ⊗ (ᘁ((forget C).obj X)) ⟶ (ᘁ((forget C).obj X)) ⊗ U)
            (HalfBraiding.isIso_rotateLeft (X := (forget C).obj X) (Sigma.snd X) _ U)).symm
          monoidal := fun _ _ => HalfBraiding.hom_monoidal_of_inv_eq_rotateLeft
            (X := (forget C).obj X) (Sigma.snd X) _ _ _ _ (rotateLeft_eq _ _ _).symm
            (rotateLeft_eq _ _ _).symm (rotateLeft_eq _ _ _).symm
          naturality := fun f => HalfBraiding.hom_naturality_of_inv_eq_rotateLeft
            (X := (forget C).obj X) (Sigma.snd X) _ _ _ (rotateLeft_eq _ _ _).symm
            (rotateLeft_eq _ _ _).symm f }
      exact :=
        { coevaluation' := homMk (η_ (ᘁ((forget C).obj X)) ((forget C).obj X))
            fun _ => HalfBraiding.coevaluation_comm_left (X := (forget C).obj X) (Sigma.snd X) _ _
              (rotateLeft_eq _ _ _).symm
          evaluation' := homMk (ε_ (ᘁ((forget C).obj X)) ((forget C).obj X))
            fun _ => HalfBraiding.evaluation_comm_left (X := (forget C).obj X) (Sigma.snd X) _ _
              (rotateLeft_eq _ _ _).symm
          coevaluation_evaluation' := coevaluation_evaluation_of_forget _ _
            (coevaluation_evaluation (ᘁ((forget C).obj X)) ((forget C).obj X))
          evaluation_coevaluation' := evaluation_coevaluation_of_forget _ _
            (evaluation_coevaluation (ᘁ((forget C).obj X)) ((forget C).obj X)) } }

end DrinfeldCenter

end TensorCat
