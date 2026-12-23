import Canon.PrTensor.Presentation.Proofs.Model.BalancedSquare
import Canon.PrTensor.Presentation.Proofs.Model.CellComposite
import Canon.PrTensor.Presentation.Proofs.Model.CollageTriangleHom

/-!
# Maps between triangle collages of composed bimodule categories

A horizontal composite of cocontinuous bimodule functors gives a map of the triangle collages of
the two balanced Deligne–Kelly products over the maps of the three functors, and a horizontal
transformation an icon over their three icons.

## Main definitions

* `BraidedDualizability.TensModel.HorizontalComposite.collageMap`: the map of triangle collages.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial

namespace BraidedDualizability.TensModel.HorizontalComposite

open Canon

universe u

variable {k : Type u} [Field k] {C D E : Canon.TensorCat.{u, u, u + 1} k}
  {M M' : Canon.TensorCatBimodule C D} {N N' : Canon.TensorCatBimodule D E}
  {R R' : Canon.TensorCatBimodule C E}
  {B : Canon.BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier R.carrier}
  {B' : Canon.BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M'.carrier N'.carrier
    R'.carrier}
  {F F₁ : BimHom k C.carrier D.carrier M.carrier M'.carrier}
  {G G₁ : BimHom k D.carrier E.carrier N.carrier N'.carrier}
  {H H₁ : BimHom k C.carrier E.carrier R.carrier R'.carrier}
  (h : HorizontalComposite B B' F.obj G.obj H.obj)
  {hc : IsCocontinuousBilinear k B.toFunctor} {hc' : IsCocontinuousBilinear k B'.toFunctor}

/-- The morphism of collages of a horizontal composite of bimodule functors. -/
def collageMap : CollageHom (BimoduleBalancedFunctor.collage B hc)
    (BimoduleBalancedFunctor.collage B' hc') :=
  Collage.compositeMap h.codedSquare

/-- Its first face is the morphism of the first functor. -/
theorem collageMap_first :
    HEq ((h.collageMap (hc := hc) (hc' := hc')).pullback (SimplexCategory.δ 2))
      ((TensorCatBimodule.collageMap M M').obj F) :=
  Collage.compositeMap_pullback_first h.codedSquare

/-- Its second face is the morphism of the second functor. -/
theorem collageMap_second :
    HEq ((h.collageMap (hc := hc) (hc' := hc')).pullback (SimplexCategory.δ 0))
      ((TensorCatBimodule.collageMap N N').obj G) :=
  Collage.compositeMap_pullback_second h.codedSquare

/-- Its middle face is the morphism of the composite. -/
theorem collageMap_composed :
    HEq ((h.collageMap (hc := hc) (hc' := hc')).pullback (SimplexCategory.δ 1))
      ((TensorCatBimodule.collageMap R R').obj H) :=
  Collage.compositeMap_pullback_composed h.codedSquare

/-- The icon of a horizontal transformation, with its three faces and invertible components on
the diagonal. -/
theorem exists_icon {h₁ : HorizontalComposite B B' F₁.obj G₁.obj H₁.obj} {η : F ⟶ F₁}
    {θ : G ⟶ G₁} {ζ : H ⟶ H₁}
    (ht : h.IsHorizontalTransformation h₁ η.hom θ.hom ζ.hom) :
    ∃ w : h.collageMap (hc := hc) (hc' := hc') ⟶ h₁.collageMap (hc := hc) (hc' := hc'),
      HEq ((CollageHom.pullbackFunctor (SimplexCategory.δ 2)).map w)
          ((TensorCatBimodule.collageMap M M').map η) ∧
        HEq ((CollageHom.pullbackFunctor (SimplexCategory.δ 0)).map w)
          ((TensorCatBimodule.collageMap N N').map θ) ∧
        HEq ((CollageHom.pullbackFunctor (SimplexCategory.δ 1)).map w)
          ((TensorCatBimodule.collageMap R R').map ζ) ∧
        ∀ i X, IsIso ((w.app i i le_rfl).app X) :=
  ⟨Collage.compositeIcon (IsHorizontalTransformation.coded ht),
    Collage.compositeIcon_pullback_first (IsHorizontalTransformation.coded ht),
    Collage.compositeIcon_pullback_second (IsHorizontalTransformation.coded ht),
    Collage.compositeIcon_pullback_composed (IsHorizontalTransformation.coded ht), fun i X ↦ by
      fin_cases i <;> exact inferInstanceAs (IsIso (𝟙 _))⟩

end BraidedDualizability.TensModel.HorizontalComposite

end
