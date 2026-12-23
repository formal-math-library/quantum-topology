import Canon.Lemmas.TensorCat.VecSpherical
import Canon.Published.TensorCategory.PivotalCompletion
import Canon.Published.TensorCategory.PivotalDuality.Basic.Sanity
import Canon.TensorCat.IdempotentCompletion

/-!
# First properties of the pivotal structure of the idempotent completion

The second coevaluation and the second evaluation of `(X, p)` are those of `X` cut down by the
idempotents, traces are those of the original category, and the completion has no other pivotal
structure that extends the given one. In vector spaces, the dimension of `(V, p)` is the trace of
`p`.
-/

namespace Published.TensorCategory.PivotalCompletionTest

open CategoryTheory MonoidalCategory Idempotents PivotalCategoryB

universe w v u

attribute [local instance] Karoubi.monoidalCategoryStruct Karoubi.monoidalCategory
  Karoubi.rightRigidCategory karoubiPivotalCategory

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The inverse of the pivotal isomorphism is natural. -/
theorem doubleMate_comp_pivotalIso_inv {X Y : C} (f : X ⟶ Y) :
    rightAdjointMate (rightAdjointMate f) ≫ (pivotalIso Y).inv = (pivotalIso X).inv ≫ f := by
  rw [Iso.comp_inv_eq, Category.assoc, pivotalIso_naturality, Iso.inv_hom_id_assoc]

/-- On the objects of the original category the pivotal isomorphism is the original one. -/
theorem pivotalIso_toKaroubi (X : C) :
    (pivotalIso ((toKaroubi C).obj X)).hom.f = (pivotalIso X).hom :=
  Category.id_comp _

/-- The evaluation `(X, p) ⊗ (X, p)ᘁ ⟶ 𝟙` is that of `X` cut down by `p` and `pᘁ`. -/
theorem evaluation_eq (P : Karoubi C) :
    ((PivotalDualityTest.ofPivotal (karoubiPivotalCategory (C := C))).evaluation P).f =
      (P.p ⊗ₘ rightAdjointMate P.p) ≫
        (PivotalDualityTest.ofPivotal ‹PivotalCategoryB C›).evaluation P.X := by
  change ((P.p ≫ (pivotalIso P.X).hom) ⊗ₘ rightAdjointMate P.p) ≫
      (rightAdjointMate (rightAdjointMate P.p) ⊗ₘ rightAdjointMate P.p) ≫
        ε_ (P.Xᘁ : C) ((P.Xᘁ : C)ᘁ : C) =
    (P.p ⊗ₘ rightAdjointMate P.p) ≫ (pivotalIso P.X).hom ▷ (P.Xᘁ : C) ≫
      ε_ (P.Xᘁ : C) ((P.Xᘁ : C)ᘁ : C)
  rw [tensorHom_comp_tensorHom_assoc, Category.assoc, ← pivotalIso_naturality, P.idem_assoc,
    Karoubi.rightAdjointMate_idem P.idem, tensorHom_comp_whiskerRight_assoc]

/-- The coevaluation `𝟙 ⟶ (X, p)ᘁ ⊗ (X, p)` is that of `X` cut down by `pᘁ` and `p`. -/
theorem coevaluation_eq (P : Karoubi C) :
    ((PivotalDualityTest.ofPivotal (karoubiPivotalCategory (C := C))).pairing P).coevaluation'.f =
      ((PivotalDualityTest.ofPivotal ‹PivotalCategoryB C›).pairing P.X).coevaluation' ≫
        (rightAdjointMate P.p ⊗ₘ P.p) := by
  change (η_ (P.Xᘁ : C) ((P.Xᘁ : C)ᘁ : C) ≫
      (rightAdjointMate P.p ⊗ₘ rightAdjointMate (rightAdjointMate P.p))) ≫
        (rightAdjointMate P.p ⊗ₘ ((pivotalIso P.X).inv ≫ P.p)) =
    (η_ (P.Xᘁ : C) ((P.Xᘁ : C)ᘁ : C) ≫ (P.Xᘁ : C) ◁ (pivotalIso P.X).inv) ≫
      (rightAdjointMate P.p ⊗ₘ P.p)
  rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom,
    reassoc_of% (doubleMate_comp_pivotalIso_inv P.p), P.idem,
    Karoubi.rightAdjointMate_idem P.idem, whiskerLeft_comp_tensorHom]

/-- The left trace of an endomorphism of `(X, p)` is that of the underlying endomorphism of `X`. -/
theorem leftTrace_eq {P : Karoubi C} (F : P ⟶ P) : (leftTrace F).f = leftTrace F.f := by
  change (η_ (P.Xᘁ : C) ((P.Xᘁ : C)ᘁ : C) ≫
      (rightAdjointMate P.p ⊗ₘ rightAdjointMate (rightAdjointMate P.p))) ≫
        (rightAdjointMate P.p ⊗ₘ (((pivotalIso P.X).inv ≫ P.p) ≫ F.f)) ≫
          (rightAdjointMate P.p ⊗ₘ P.p) ≫ ε_ P.X (P.Xᘁ : C) =
    η_ (P.Xᘁ : C) ((P.Xᘁ : C)ᘁ : C) ≫ (P.Xᘁ : C) ◁ ((pivotalIso P.X).inv ≫ F.f) ≫
      ε_ P.X (P.Xᘁ : C)
  have hp := Karoubi.rightAdjointMate_idem P.idem
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, hp, Karoubi.comp_p, Karoubi.p_comp,
    reassoc_of% (doubleMate_comp_pivotalIso_inv P.p)]
  rw [tensorHom_def', Category.assoc, rightAdjointMate_comp_evaluation,
    ← whiskerLeft_comp_assoc, Category.assoc, Karoubi.comp_p]

/-- The right trace of an endomorphism of `(X, p)` is that of the underlying endomorphism of
`X`. -/
theorem rightTrace_eq {P : Karoubi C} (F : P ⟶ P) : (rightTrace F).f = rightTrace F.f := by
  change (η_ P.X (P.Xᘁ : C) ≫ (P.p ⊗ₘ rightAdjointMate P.p)) ≫
    ((F.f ≫ P.p ≫ (pivotalIso P.X).hom) ⊗ₘ rightAdjointMate P.p) ≫
      (rightAdjointMate (rightAdjointMate P.p) ⊗ₘ rightAdjointMate P.p) ≫
        ε_ (P.Xᘁ : C) ((P.Xᘁ : C)ᘁ : C) =
    η_ P.X (P.Xᘁ : C) ≫ (F.f ≫ (pivotalIso P.X).hom) ▷ (P.Xᘁ : C) ≫
      ε_ (P.Xᘁ : C) ((P.Xᘁ : C)ᘁ : C)
  have hp := Karoubi.rightAdjointMate_idem P.idem
  rw [Category.assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, hp, hp,
    Category.assoc, Category.assoc, Category.assoc, ← pivotalIso_naturality, P.idem_assoc,
    Karoubi.p_comp_assoc, Karoubi.comp_p_assoc, tensorHom_def, Category.assoc,
    ← rightAdjointMate_comp_evaluation, ← comp_whiskerRight_assoc, Category.assoc,
    ← pivotalIso_naturality, Karoubi.comp_p_assoc]

/-- The dimension of `(X, p)` is the trace of `p`. -/
theorem dim_eq (P : Karoubi C) : (dim P).f = leftTrace P.p :=
  leftTrace_eq (𝟙 P)

/-- The completion is spherical exactly when the original category is. -/
theorem isSpherical_iff : IsSpherical (Karoubi C) ↔ IsSpherical C := by
  refine ⟨fun h => ⟨fun {X} f => ?_⟩, fun h => ⟨fun F => Karoubi.Hom.ext ?_⟩⟩
  · have h' := congrArg Karoubi.Hom.f (h.1 ((toKaroubi C).map f))
    rwa [leftTrace_eq, rightTrace_eq] at h'
  · rw [leftTrace_eq, rightTrace_eq, h.1]

/-- The completion has only one pivotal structure that extends the given one. -/
theorem eq_of_extends (P : PivotalCategoryB (Karoubi C))
    (h : ∀ X : C, (P.pivotalIso ((toKaroubi C).obj X)).hom.f = (pivotalIso X).hom) :
    P = karoubiPivotalCategory := by
  have key (Q : PivotalCategoryB (Karoubi C)) (Y : Karoubi C) : (Q.pivotalIso Y).hom =
      Y.decompId_i ≫ (Q.pivotalIso ((toKaroubi C).obj Y.X)).hom ≫
        rightAdjointMate (rightAdjointMate Y.decompId_p) := by
    rw [← Category.assoc]
    refine Eq.trans ?_ (congrArg (· ≫ rightAdjointMate (rightAdjointMate Y.decompId_p))
      (Q.pivotalIso_naturality Y.decompId_i)).symm
    rw [Category.assoc, ← comp_rightAdjointMate, ← comp_rightAdjointMate, ← Y.decompId,
      rightAdjointMate_id, rightAdjointMate_id, Category.comp_id]
  have h' (X : C) : P.pivotalIso ((toKaroubi C).obj X) =
      karoubiPivotalCategory.pivotalIso ((toKaroubi C).obj X) :=
    Iso.ext (Karoubi.Hom.ext ((h X).trans (pivotalIso_toKaroubi X).symm))
  refine PivotalDualityTest.pivotal_ext (funext fun Y => Iso.ext ?_)
  rw [key P, key karoubiPivotalCategory, h']

end General

/-- For a linear category this is a pivotal structure on its idempotent completion. -/
theorem exists_idempotentCompletion {k : Type w} [Field k]
    (C : LinearMonoidalCat.{w, v, u} k) [RightRigidCategory C] [PivotalCategoryB C] :
    ∃ P : PivotalCategoryB (TensorCat.idempotentCompletion C),
      ∀ Y : Karoubi C, (P.pivotalIso Y).hom.f = Y.p ≫ (pivotalIso Y.X).hom :=
  ⟨karoubiPivotalCategory (C := C), fun _ => rfl⟩

/-- In the category of finite-dimensional vector spaces, the dimension of `(V, p)` is the dimension
of the image of `p`. -/
theorem dim_vec {K : Type u} [Field K] [PivotalCategoryB (FGModuleCat.{u} K)]
    (P : Karoubi (FGModuleCat.{u} K)) :
    (dim P).f =
      (Module.finrank K (LinearMap.range P.p.hom.hom) : K) • 𝟙 (𝟙_ (FGModuleCat.{u} K)) := by
  rw [dim_eq, TensorCat.fgModuleCat_pivotal_leftTrace]
  have h : IsIdempotentElem P.p.hom.hom := congrArg (fun f : P.X ⟶ P.X => f.hom.hom) P.idem
  rw [(LinearMap.IsIdempotentElem.isProj_range _ h).trace]

end Published.TensorCategory.PivotalCompletionTest
