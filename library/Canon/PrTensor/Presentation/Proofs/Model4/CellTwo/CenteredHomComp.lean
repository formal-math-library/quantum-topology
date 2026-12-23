import Canon.PrTensor.Presentation.Proofs.Model.CodeComposition
import Canon.PrTensor.Presentation.Proofs.Model.CollageComposition
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CenteredFunctorCode
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CenteredHom

/-!
# Composites of the morphisms of centered bimodule functors

The morphisms of centred collages of two centered bimodule functors compose to that of the
composite functor, up to an icon that fixes the ends and is natural in both functors.

## Main definitions

* `BraidedDualizability.BrTensModel.centeredHomComp`: the comparison.

## Main results

* `BraidedDualizability.BrTensModel.centeredHomComp_naturality`: it is natural.
-/

noncomputable section

open CategoryTheory MonoidalCategory Bicategory Limits Simplicial
open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

attribute [local instance] bimoduleCategory

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}
  {M N L : PrTensor.CenteredBimod C D}

/-- The morphisms of two centered functors compose to that of the composite, up to an icon. -/
def centeredHomComp (f : M ⟶ N) (g : N ⟶ L) :
    ((centeredHomFunctor M N).obj f).comp ((centeredHomFunctor N L).obj g) ≅
      (centeredHomFunctor M L).obj (f ≫ g) :=
  CentredCollage.Hom.isoMk
    (TensModel.TensorCatBimodule.collageMapComp (bimod M.toBimodCatB) (bimod N.toBimodCatB)
      (bimod L.toBimodCatB) (toBimHom f.toHom) (toBimHom g.toHom))
    (fun q a ↦ by
      fin_cases q
      · erw [TensModel.TensorCatBimodule.collageMapComp_source]
        exact (Category.comp_id _).trans (Category.comp_id _)
      · erw [TensModel.TensorCatBimodule.collageMapComp_target]
        exact (Category.comp_id _).trans (Category.comp_id _))
    fun q b ↦ by
      fin_cases q
      · erw [TensModel.TensorCatBimodule.collageMapComp_source]
        exact (Category.comp_id _).trans (Category.comp_id _)
      · erw [TensModel.TensorCatBimodule.collageMapComp_target]
        exact (Category.comp_id _).trans (Category.comp_id _)

/-- The comparison is natural in both functors. -/
theorem centeredHomComp_naturality {f f' : M ⟶ N} {g g' : N ⟶ L} (η : f ⟶ f') (θ : g ⟶ g') :
    (centeredHomComp f g).hom.icon ≫
        ((centeredHomFunctor M L).map ((η ▷ g) ≫ (f' ◁ θ))).icon =
      CollageHom.hcomp ((centeredHomFunctor M N).map η).icon
          ((centeredHomFunctor N L).map θ).icon ≫
        (centeredHomComp f' g').hom.icon :=
  TensModel.TensorCatBimodule.collageMapComp_naturality
    (M := bimod M.toBimodCatB) (N := bimod N.toBimodCatB) (R := bimod L.toBimodCatB)
    (toBimHomTransformation (f := f.toHom) (g := f'.toHom) η)
    (toBimHomTransformation (f := g.toHom) (g := g'.toHom) θ)
    (toBimHomTransformation (f := (f ≫ g).toHom) (g := (f' ≫ g').toHom) ((η ▷ g) ≫ (f' ◁ θ)))
    fun _ ↦ rfl

end BraidedDualizability.BrTensModel

end
