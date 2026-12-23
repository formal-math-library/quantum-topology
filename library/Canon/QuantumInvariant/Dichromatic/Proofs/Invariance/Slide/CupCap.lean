import Canon.Other.Proofs.Lemmas.Category.Ribbon.SlideKink
import Canon.Other.Proofs.Category.Ribbon.Pivotal
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# A pivotal functor carries cups and caps to cups and caps

A monoidal functor of pivotal categories that carries both evaluations of a dual to the two
evaluations of the dual of the image carries both coevaluations as well. The hypothesis is stated
as in the definition of a pivotal functor, for each object by one morphism between the duals.

## Main results

* `HandleCalculus.exists_dualIso_of_preservesEvaluations`: the comparison of the duals carries the
  two cups and the two caps.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Canon Canon.StateSum

namespace HandleCalculus

universe v u v' u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Canon.PivotalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [RightRigidCategory D]
  [Canon.PivotalCategory D]
  (F : C ⥤ D) [F.Monoidal]

omit [RightRigidCategory D] [Canon.PivotalCategory D] in
/-- Two coevaluations with one evaluation, one of them satisfying the left and the other the right
triangle, are equal. -/
theorem coevaluation_unique {A B : D} (g g' : 𝟙_ D ⟶ B ⊗ A) (e : A ⊗ B ⟶ 𝟙_ D)
    (hg : g ▷ B ⊗≫ B ◁ e = ⊗𝟙.hom) (hg' : A ◁ g' ⊗≫ e ▷ A = ⊗𝟙.hom) : g = g' := by
  calc g = 𝟙 _ ⊗≫ g ⊗≫ B ◁ (A ◁ g' ⊗≫ e ▷ A) ⊗≫ 𝟙 _ := by rw [hg']; monoidal
    _ = 𝟙 _ ⊗≫ (g ▷ 𝟙_ D ≫ (B ⊗ A) ◁ g') ⊗≫ B ◁ e ▷ A ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ g' ⊗≫ (g ▷ B ⊗≫ B ◁ e) ▷ A ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = g' := by rw [hg]; monoidal

/-- The right cap on an object and its dual, read with the pivotal isomorphism, is the
evaluation. -/
theorem capR_pivotalIso (a : C) : capR (Canon.PivotalCategory.pivotalIso a) = ε_ a aᘁ := by
  rw [capR, pivotalEvaluation, pivotalIso_rightDual, rightAdjointMate_comp_evaluation,
    ← whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- If for every object one morphism between the duals carries both evaluations, an isomorphism
between the duals carries the image of both cups and both caps. -/
theorem exists_dualIso_of_preservesEvaluations
    (hF : ∀ X : C, ∃ φ : F.obj (Xᘁ) ⟶ (F.obj X)ᘁ,
      φ ▷ F.obj X ≫ ε_ (F.obj X) (F.obj X)ᘁ =
          μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ Functor.OplaxMonoidal.η F ∧
        F.obj X ◁ φ ≫ pivotalEvaluation (F.obj X) =
          μ F X Xᘁ ≫ F.map (pivotalEvaluation X) ≫ Functor.OplaxMonoidal.η F)
    (a : C) :
    ∃ ψ : F.obj aᘁ ≅ (F.obj a)ᘁ,
      Functor.LaxMonoidal.ε F ≫ F.map (η_ a aᘁ) ≫ δ F a aᘁ = cupR ψ ∧
      μ F a aᘁ ≫ F.map (pivotalEvaluation a) ≫ Functor.OplaxMonoidal.η F = capR ψ ∧
      Functor.LaxMonoidal.ε F ≫ F.map (pivotalCoevaluation a) ≫ δ F aᘁ a = cupL ψ ∧
      μ F aᘁ a ≫ F.map (ε_ a aᘁ) ≫ Functor.OplaxMonoidal.η F = capL ψ := by
  obtain ⟨φ, h₁, h₂⟩ := hF a
  let p : ExactPairing (F.obj a) (F.obj aᘁ) := Functor.Monoidal.mapExactPairing F a aᘁ
  let ψ : F.obj aᘁ ≅ (F.obj a)ᘁ := rightDualIso p inferInstance
  have hs₁ : @ExactPairing.coevaluation _ _ _ _ _ p ≫ F.obj a ◁ ψ.hom =
      η_ (F.obj a) (F.obj a)ᘁ := by
    have h := @coevaluation_comp_rightAdjointMate D _ _ (F.obj a) (F.obj a) ⟨(F.obj a)ᘁ⟩
      ⟨F.obj aᘁ⟩ (𝟙 (F.obj a))
    simpa [ψ, rightDualIso] using h
  have hs₂ : ψ.hom ▷ F.obj a ≫ ε_ (F.obj a) (F.obj a)ᘁ =
      @ExactPairing.evaluation _ _ _ _ _ p := by
    have h := @rightAdjointMate_comp_evaluation D _ _ (F.obj a) (F.obj a) ⟨(F.obj a)ᘁ⟩
      ⟨F.obj aᘁ⟩ (𝟙 (F.obj a))
    simpa [ψ, rightDualIso] using h
  have hφ : φ = ψ.hom := by
    have h := congrArg (tensorRightHomEquiv _ (F.obj a) (F.obj a)ᘁ (𝟙_ D)) (h₁.trans hs₂.symm)
    simp only [tensorRightHomEquiv_whiskerRight_comp_evaluation] at h
    exact (cancel_mono _).1 h
  subst hφ
  have hcap : μ F a aᘁ ≫ F.map (pivotalEvaluation a) ≫ Functor.OplaxMonoidal.η F = capR ψ :=
    h₂.symm
  refine ⟨ψ, ?_, hcap, ?_, hs₂.symm⟩
  · rw [cupR, ← hs₁, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
    rfl
  · refine coevaluation_unique _ _ (capR ψ) ?_ (cupL_capR ψ)
    let q : ExactPairing (F.obj aᘁ) (F.obj a) :=
      @Functor.Monoidal.mapExactPairing _ _ _ _ _ _ F _ aᘁ a (exactPairingDualSelf a)
    rw [← hcap]
    exact @ExactPairing.evaluation_coevaluation'' D _ _ (F.obj aᘁ) (F.obj a) q

end HandleCalculus
