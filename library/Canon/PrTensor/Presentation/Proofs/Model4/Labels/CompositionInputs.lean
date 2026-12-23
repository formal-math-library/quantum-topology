import Canon.PrTensor.Presentation

/-!
# Inputs for the composition of labels

A functor induced on composites is a constant induced diagram, so composites of diagrams contain
those of single functors.

## Main results

* `BraidedDualizability.BrTensModel.isHInducedDiagram_const`, `isInducedDiagram_const`
-/

universe u v w

noncomputable section

open CategoryTheory
open PrTensor

namespace BraidedDualizability.BrTensModel

variable {k : Type u} [Field k] {J : Type w} [Category.{v} J]

section Horizontal

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {A₁ A₂ A₃ : BrTensCat k} {C₁ D₁ : CentralAlg A₁ A₂} {C₂ D₂ : CentralAlg A₂ A₃}
  {CC DD : CentralAlg A₁ A₃} {M M' : CenteredBimod C₁ D₁} {N N' : CenteredBimod C₂ D₂}
  {cC : CentralAlg.Composite C₁ C₂ CC} {cD : CentralAlg.Composite D₁ D₂ DD}
  {Q Q' : CenteredBimod CC DD} {c : CenteredBimod.HComposite M N cC cD Q}
  {c' : CenteredBimod.HComposite M' N' cC cD Q'}

/-- A centered bimodule functor induced on composites along an object is a constant induced
diagram. -/
theorem isHInducedDiagram_const {F : M ⟶ M'} {G : N ⟶ N'} {H : Q ⟶ Q'}
    (h : CenteredBimod.IsHInducedFunctor c c' F G H) :
    CenteredBimod.IsHInducedDiagram c c' ((Functor.const J).obj F) ((Functor.const J).obj G)
      ((Functor.const J).obj H) := by
  obtain ⟨e, h₁, h₂, h₃, h₄⟩ := h
  refine ⟨fun _ => e, fun _ => h₁, fun _ => h₂, fun _ => h₃, fun _ => h₄, fun _ m n => ?_⟩
  change 𝟙 _ ≫ (e m n).hom = (e m n).hom ≫ (c'.functor.functor.map (𝟙 _)).app _ ≫
    (c'.functor.functor.obj _).map (𝟙 _)
  simp

end Horizontal

section Vertical

variable {A B : BrTensCat k} {C D E : CentralAlg A B} {M M' : CenteredBimod C D}
  {N N' : CenteredBimod D E} {Q Q' : CenteredBimod C E}
  {c : CenteredBimod.Composite M N Q} {c' : CenteredBimod.Composite M' N' Q'}

/-- A bimodule functor induced on composites along a 1-morphism is a constant induced diagram of
underlying bimodule functors. -/
theorem isInducedDiagram_const {F : M ⟶ M'} {G : N ⟶ N'} {H : Q ⟶ Q'}
    (h : BimodCatB.IsInducedFunctor c.toComposite c'.toComposite F.toHom G.toHom H.toHom) :
    BimodCatB.IsInducedDiagram c.toComposite c'.toComposite
      ((Functor.const J).obj F ⋙ CenteredBimod.toHomFunctor M M')
      ((Functor.const J).obj G ⋙ CenteredBimod.toHomFunctor N N')
      ((Functor.const J).obj H ⋙ CenteredBimod.toHomFunctor Q Q') := by
  obtain ⟨e, he⟩ := h
  refine ⟨fun _ => e, fun _ => he, fun _ m n => ?_⟩
  change 𝟙 _ ≫ (e m n).hom = (e m n).hom ≫ (c'.toComposite.functor.functor.map (𝟙 _)).app _ ≫
    (c'.toComposite.functor.functor.obj _).map (𝟙 _)
  simp

end Vertical

end BraidedDualizability.BrTensModel

end
