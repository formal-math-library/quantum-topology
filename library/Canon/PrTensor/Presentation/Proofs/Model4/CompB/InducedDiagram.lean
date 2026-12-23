import Canon.PrTensor.Presentation
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CenteredHom
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.InducedHom

/-!
# Diagrams induced on centred collages of composites

A diagram of centered bimodule functors and transformations induced on composites along a
1-morphism gives morphisms and icons between the centred collages on `[2]` of the composites,
whose faces are the morphisms and icons of the three diagrams.

## Main results

* `BraidedDualizability.BrTensModel.exists_inducedHom_diagram`: the morphisms and icons of an
  induced diagram.
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial
open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe u v w

attribute [local instance] bimoduleCategory

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k} {C D E : PrTensor.CentralAlg A B}
  {M M' : PrTensor.CenteredBimod C D} {N N' : PrTensor.CenteredBimod D E}
  {Q Q' : PrTensor.CenteredBimod C E} {c : PrTensor.CenteredBimod.Composite M N Q}
  {c' : PrTensor.CenteredBimod.Composite M' N' Q'}

/-- The morphism of a centered functor is the identity at the source,
up to the equality of the restricted collages. -/
theorem centeredHomFunctor_source_heq (M M' : PrTensor.CenteredBimod C D) (f : M ⟶ M') :
    HEq (((centeredHomFunctor M M').obj f).restrict sourcePoint)
      (CentredCollage.Hom.id (centralCollage C)) :=
  heq_of_eq (centeredHomFunctor_source M M' f)

/-- The morphism of a centered functor is the identity at the target,
up to the equality of the restricted collages. -/
theorem centeredHomFunctor_target_heq (M M' : PrTensor.CenteredBimod C D) (f : M ⟶ M') :
    HEq (((centeredHomFunctor M M').obj f).restrict targetPoint)
      (CentredCollage.Hom.id (centralCollage D)) :=
  heq_of_eq (centeredHomFunctor_target M M' f)

/-- An induced diagram gives morphisms of the centred collages of the composites, one for each
index, and for each arrow an icon invertible on the diagonal, with the three diagrams as faces. -/
theorem exists_inducedHom_diagram {J : Type w} [Category.{v} J] {Φ₁ : J ⥤ (M ⟶ M')}
    {Φ₂ : J ⥤ (N ⟶ N')} {Φ₃ : J ⥤ (Q ⟶ Q')}
    (h : PrTensor.BimodCatB.IsInducedDiagram c.toComposite c'.toComposite
      (Φ₁ ⋙ PrTensor.CenteredBimod.toHomFunctor M M')
      (Φ₂ ⋙ PrTensor.CenteredBimod.toHomFunctor N N')
      (Φ₃ ⋙ PrTensor.CenteredBimod.toHomFunctor Q Q')) :
    ∃ L : J → CentredCollage.Hom (compositeCollage c) (compositeCollage c'),
      (∀ j, HEq ((L j).restrict (faceMap 2)) ((centeredHomFunctor M M').obj (Φ₁.obj j)) ∧
        HEq ((L j).restrict (faceMap 0)) ((centeredHomFunctor N N').obj (Φ₂.obj j)) ∧
        HEq ((L j).restrict (faceMap 1)) ((centeredHomFunctor Q Q').obj (Φ₃.obj j))) ∧
      ∀ {i j : J} (s : i ⟶ j), ∃ v : L i ⟶ L j,
        HEq ((CentredCollage.Hom.restrictFunctor (faceMap 2)).map v)
            ((centeredHomFunctor M M').map (Φ₁.map s)) ∧
          HEq ((CentredCollage.Hom.restrictFunctor (faceMap 0)).map v)
              ((centeredHomFunctor N N').map (Φ₂.map s)) ∧
            HEq ((CentredCollage.Hom.restrictFunctor (faceMap 1)).map v)
                ((centeredHomFunctor Q Q').map (Φ₃.map s)) ∧
              ∀ x X, IsIso ((v.icon.app x x le_rfl).app X) := by
  obtain ⟨e, he, hs⟩ := h
  choose L hL l₂ l₀ l₁ using fun j ↦ exists_inducedHom c c' (e j) (he j)
    ((centeredHomFunctor M M').obj (Φ₁.obj j)) ((centeredHomFunctor N N').obj (Φ₂.obj j))
    ((centeredHomFunctor Q Q').obj (Φ₃.obj j)) rfl rfl rfl
    (centeredHomFunctor_source_heq _ _ _) (centeredHomFunctor_target_heq _ _ _)
    (centeredHomFunctor_source_heq _ _ _) (centeredHomFunctor_target_heq _ _ _)
    (centeredHomFunctor_source_heq _ _ _) (centeredHomFunctor_target_heq _ _ _)
  exact ⟨L, fun j ↦ ⟨l₂ j, l₀ j, l₁ j⟩, fun {i j} s ↦
    exists_inducedIcon c c' (e i) (he i) (e j) (he j) (hs s) (hL i) (hL j) (l₂ i) (l₂ j) (l₀ i)
      (l₀ j) (l₁ i) (l₁ j) _ _ _ HEq.rfl HEq.rfl HEq.rfl⟩

end BraidedDualizability.BrTensModel

end
