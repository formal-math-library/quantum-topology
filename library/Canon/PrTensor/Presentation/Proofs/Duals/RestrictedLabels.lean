import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Composites
import Canon.PrTensor.Presentation.Proofs.Duals.Labels

/-!
# Labels of restricted algebras

The label of an identity restricted along a functor, followed by the label of an algebra, labels
that algebra restricted along the functor, on either side, and restricting twice is restricting
along the composite.

* `BraidedDualizability.BrTensModel.Duals.hom_restrictSource_comp`, `hom_comp_restrictTarget`
* `BraidedDualizability.BrTensModel.Duals.hom_restrictSource_restrictSource`,
  `hom_restrictTarget_restrictTarget`
-/

universe v u

open CategoryTheory MonoidalCategory HigherCat PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel.Duals

section Structures

variable {k : Type u} [Field k] {A A₁ A₂ B B₁ B₂ : Canon.BraidedTensorCat.{u, u, u + 1} k}

/-- Restriction on the first side respects isomorphisms of central structures. -/
noncomputable def restrictSourceIso {T : Canon.TensorCat.{u, u, u + 1} k}
    {s t : Canon.CentralStructure k A₁.carrier B.carrier T.carrier} (e : CentralStructureIso s t)
    (H : A.carrier ⥤ A₁.carrier) [H.Braided] (hH : Canon.IsCocontinuousLinear k H) :
    CentralStructureIso (Objects.restrictSource ⟨T, s⟩ H hH).central
      (Objects.restrictSource ⟨T, t⟩ H hH).central where
  leftIso := Functor.isoWhiskerLeft H e.leftIso
  leftIso_isMonoidal :=
    inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerLeft H e.leftIso.hom))
  rightIso := e.rightIso
  rightIso_isMonoidal := e.rightIso_isMonoidal

/-- Restriction on the second side respects isomorphisms of central structures. -/
noncomputable def restrictTargetIso {T : Canon.TensorCat.{u, u, u + 1} k}
    {s t : Canon.CentralStructure k A.carrier B₁.carrier T.carrier} (e : CentralStructureIso s t)
    (H : B.carrier ⥤ B₁.carrier) [H.Braided] (hH : Canon.IsCocontinuousLinear k H) :
    CentralStructureIso (Objects.restrictTarget ⟨T, s⟩ H hH).central
      (Objects.restrictTarget ⟨T, t⟩ H hH).central where
  leftIso := e.leftIso
  leftIso_isMonoidal := e.leftIso_isMonoidal
  rightIso := Functor.isoWhiskerLeft H e.rightIso
  rightIso_isMonoidal :=
    inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerLeft H e.rightIso.hom))

/-- Restricting twice on the first side is restricting along the composite. -/
noncomputable def restrictSourceTwice (Z : Canon.CentralAlgebra A₂ B)
    (F : A.carrier ⥤ A₁.carrier) [F.Braided] (hF : Canon.IsCocontinuousLinear k F)
    (G : A₁.carrier ⥤ A₂.carrier) [G.Braided] (hG : Canon.IsCocontinuousLinear k G) :
    CentralStructureIso (Objects.restrictSource (Objects.restrictSource Z G hG) F hF).central
      (Objects.restrictSource Z (F ⋙ G) (hF.comp hG)).central where
  leftIso := (Functor.associator F G Z.central.left).symm
  leftIso_isMonoidal := by dsimp; infer_instance
  rightIso := Iso.refl _
  rightIso_isMonoidal := inferInstanceAs (NatTrans.IsMonoidal (𝟙 _))

/-- Restricting twice on the second side is restricting along the composite. -/
noncomputable def restrictTargetTwice (Z : Canon.CentralAlgebra A B₂)
    (F : B.carrier ⥤ B₁.carrier) [F.Braided] (hF : Canon.IsCocontinuousLinear k F)
    (G : B₁.carrier ⥤ B₂.carrier) [G.Braided] (hG : Canon.IsCocontinuousLinear k G) :
    CentralStructureIso (Objects.restrictTarget (Objects.restrictTarget Z G hG) F hF).central
      (Objects.restrictTarget Z (F ⋙ G) (hF.comp hG)).central where
  leftIso := Iso.refl _
  leftIso_isMonoidal := inferInstanceAs (NatTrans.IsMonoidal (𝟙 _))
  rightIso := (Functor.associator F G Z.central.right).symm
  rightIso_isMonoidal := by dsimp; infer_instance

end Structures

attribute [local instance] brBraided

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A) {X Y W : BrTensCat k}

/-- A restricted identity followed by an algebra labels the algebra restricted on the first
side. -/
theorem hom_restrictSource_comp (H : (br X).carrier ⥤ (br W).carrier) [H.Braided]
    (hH : Canon.IsCocontinuousLinear k H) (Z : Canon.CentralAlgebra (br W) (br Y)) :
    hom P (Objects.restrictSource (Canon.CentralAlgebra.id (br W)) H hH) ≫ hom P Z =
      hom P (Objects.restrictSource Z H hH) := by
  obtain ⟨c⟩ := Objects.exists_composite_source H hH (algBack Z)
    (s := (Objects.restrictSource Z H hH).central) (restrictSourceIso (algBackIso Z) H hH)
  exact Objects.arrLabel_composite P c

/-- An algebra followed by a restricted identity labels the algebra restricted on the second
side. -/
theorem hom_comp_restrictTarget (H : (br X).carrier ⥤ (br W).carrier) [H.Braided]
    (hH : Canon.IsCocontinuousLinear k H) (Z : Canon.CentralAlgebra (br Y) (br W)) :
    hom P Z ≫ hom P (Objects.restrictTarget (Canon.CentralAlgebra.id (br W)) H hH) =
      hom P (Objects.restrictTarget Z H hH) := by
  obtain ⟨c⟩ := Objects.exists_composite_target H hH (algBack Z)
    (s := (Objects.restrictTarget Z H hH).central) (restrictTargetIso (algBackIso Z) H hH)
  exact Objects.arrLabel_composite P c

variable {W' : BrTensCat k} (F : (br X).carrier ⥤ (br W).carrier) [F.Braided]
  (hF : Canon.IsCocontinuousLinear k F) (G : (br W).carrier ⥤ (br W').carrier) [G.Braided]
  (hG : Canon.IsCocontinuousLinear k G)

/-- Restricting twice on the first side is restricting along the composite. -/
theorem hom_restrictSource_restrictSource (Z : Canon.CentralAlgebra (br W') (br Y)) :
    hom P (Objects.restrictSource (Objects.restrictSource Z G hG) F hF) =
      hom P (Objects.restrictSource Z (F ⋙ G) (hF.comp hG)) :=
  (hom_eq_iff P _ _).2 (CentralStructureIso.areEquivalent_left
    (restrictSourceTwice Z F hF G hG).symm ((hom_eq_iff P _ _).1 rfl))

/-- Restricting twice on the second side is restricting along the composite. -/
theorem hom_restrictTarget_restrictTarget (Z : Canon.CentralAlgebra (br Y) (br W')) :
    hom P (Objects.restrictTarget (Objects.restrictTarget Z G hG) F hF) =
      hom P (Objects.restrictTarget Z (F ⋙ G) (hF.comp hG)) :=
  (hom_eq_iff P _ _).2 (CentralStructureIso.areEquivalent_left
    (restrictTargetTwice Z F hF G hG).symm ((hom_eq_iff P _ _).1 rfl))

end BraidedDualizability.BrTensModel.Duals
