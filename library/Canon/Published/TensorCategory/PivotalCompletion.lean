import Canon.Lemmas.Links.TensorCategory.KaroubiTensorDuals
import Canon.TensorCat.Pivotal

/-!
# The pivotal structure of the idempotent completion

The idempotent completion, or Karoubi envelope, of a monoidal category `C` with right duals is
again a monoidal category with right duals: `(X, p) ⊗ (Y, q) = (X ⊗ Y, p ⊗ q)`, and the dual of
`(X, p)` is `(Xᘁ, pᘁ)`, with the coevaluation and the evaluation of `X` cut down by `p` and `pᘁ`.
If `C` is pivotal, so is its completion, and the pivotal isomorphism of `(X, p)` is that of `X` cut
down by `p`.

## Main definitions

* `Published.TensorCategory.karoubiPivotalCategory`: the pivotal structure of the idempotent
  completion of a pivotal category.
-/

universe v u

namespace Published.TensorCategory

open CategoryTheory MonoidalCategory Idempotents PivotalCategoryB

attribute [local instance] Karoubi.monoidalCategoryStruct Karoubi.monoidalCategory
  Karoubi.rightRigidCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The pivotal isomorphism of an object `(X, p)` of the idempotent completion of a pivotal
category: `p` followed by the pivotal isomorphism of `X`. -/
noncomputable def karoubiPivotalIso (P : Karoubi C) : P ≅ ((Pᘁ : Karoubi C)ᘁ : Karoubi C) where
  hom :=
    { f := P.p ≫ (pivotalIso P.X).hom
      comm := by
        change P.p ≫ (P.p ≫ (pivotalIso P.X).hom) ≫ rightAdjointMate (rightAdjointMate P.p) =
          P.p ≫ (pivotalIso P.X).hom
        rw [Category.assoc, ← pivotalIso_naturality, P.idem_assoc, P.idem_assoc] }
  inv :=
    { f := (pivotalIso P.X).inv ≫ P.p
      comm := by
        change rightAdjointMate (rightAdjointMate P.p) ≫ ((pivotalIso P.X).inv ≫ P.p) ≫ P.p =
          (pivotalIso P.X).inv ≫ P.p
        rw [Category.assoc, P.idem, ← cancel_epi (pivotalIso P.X).hom, Iso.hom_inv_id_assoc,
          ← reassoc_of% (pivotalIso_naturality P.p), Iso.hom_inv_id_assoc, P.idem] }
  hom_inv_id := by
    apply Karoubi.Hom.ext
    change (P.p ≫ (pivotalIso P.X).hom) ≫ (pivotalIso P.X).inv ≫ P.p = P.p
    rw [Category.assoc, Iso.hom_inv_id_assoc, P.idem]
  inv_hom_id := by
    apply Karoubi.Hom.ext
    change ((pivotalIso P.X).inv ≫ P.p) ≫ P.p ≫ (pivotalIso P.X).hom =
      rightAdjointMate (rightAdjointMate P.p)
    rw [Category.assoc, P.idem_assoc, pivotalIso_naturality, Iso.inv_hom_id_assoc]

theorem karoubiPivotalIso_naturality {P Q : Karoubi C} (f : P ⟶ Q) :
    f ≫ (karoubiPivotalIso Q).hom =
      (karoubiPivotalIso P).hom ≫ rightAdjointMate (rightAdjointMate f) := by
  apply Karoubi.Hom.ext
  rw [Karoubi.comp_f, Karoubi.comp_f, Karoubi.rightAdjointMate_f, Karoubi.rightAdjointMate_f]
  change f.f ≫ Q.p ≫ (pivotalIso Q.X).hom =
    (P.p ≫ (pivotalIso P.X).hom) ≫ rightAdjointMate (C := C) (rightAdjointMate (C := C) f.f)
  rw [Karoubi.comp_p_assoc, Category.assoc, ← pivotalIso_naturality, Karoubi.p_comp_assoc]

theorem karoubiPivotalIso_tensor (P Q : Karoubi C) :
    (karoubiPivotalIso (P ⊗ Q)).hom ≫ doubleDualTensorHom P Q =
      (karoubiPivotalIso P).hom ⊗ₘ (karoubiPivotalIso Q).hom := by
  unfold doubleDualTensorHom
  rw [← Category.assoc, ← Iso.eq_comp_inv]
  apply Karoubi.Hom.ext
  rw [Karoubi.comp_f, Karoubi.comp_f, Karoubi.rightAdjointMate_f, karoubi_rightDualTensorIso_inv,
    karoubi_rightDualTensorIso_inv]
  change ((P.p ⊗ₘ Q.p) ≫ (pivotalIso (P.X ⊗ Q.X)).hom) ≫
      rightAdjointMate (C := C) ((rightAdjointMate Q.p ⊗ₘ rightAdjointMate P.p) ≫
        (rightDualTensorIso P.X Q.X).inv) =
    ((P.p ≫ (pivotalIso P.X).hom) ⊗ₘ (Q.p ≫ (pivotalIso Q.X).hom)) ≫
      (rightAdjointMate (rightAdjointMate P.p) ⊗ₘ rightAdjointMate (rightAdjointMate Q.p)) ≫
        (rightDualTensorIso (Q.Xᘁ : C) (P.Xᘁ : C)).inv
  have h := pivotalIso_tensor P.X Q.X
  unfold doubleDualTensorHom at h
  rw [← Category.assoc, ← Iso.eq_comp_inv] at h
  rw [comp_rightAdjointMate, Category.assoc, reassoc_of% h, tensorHom_rightDualTensorIso_inv,
    ← tensorHom_comp_tensorHom, Category.assoc]

/-- The pivotal structure of the idempotent completion of a pivotal category `C`. An object of the
completion is a pair `(X, p)` of an object of `C` and an idempotent `p` of it; its dual is
`(Xᘁ, pᘁ)`, with the coevaluation and the evaluation of `X` cut down by `p` and `pᘁ`, and its
pivotal isomorphism is that of `X` cut down by `p`.

See more: muger-subfactors-categories-i p.10
See more: muger-subfactors-categories-i p.11
Convention: the source describes the structure of a strict category by its duality morphisms; here the category need not be strict, and the structure is given by its isomorphisms with the double duals. -/
@[implicit_reducible]
noncomputable def karoubiPivotalCategory : PivotalCategoryB (Karoubi C) where
  pivotalIso := karoubiPivotalIso
  pivotalIso_naturality := karoubiPivotalIso_naturality
  pivotalIso_tensor := karoubiPivotalIso_tensor

end Published.TensorCategory
