/-
Pairs of products of bimodule categories under maps of diagrams.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.MoritaAssembly
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.TupleExists
import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.FlipCells

/-!
# Pairs of products of bimodule categories under maps of diagrams

* `mapCell₁_map_bimoduleProd`: a map of diagrams of spaces takes the pair of a Deligne product of
  bimodule categories to one with the images of the factors and of the product.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open MonoidalLeftAction MonoidalRightAction
open scoped CategoryTheory.Prod

namespace FusionFieldTheory.ZeroUniverse

open Canon

open MultiSimplicialSpace GammaSpace in
/-- The image of the pair of a product of bimodule categories under a map of diagrams has the
images of the factors and of the product as components and product. -/
theorem mapCell₁_map_bimoduleProd {k : Type} [Field k] {X Z : GammaSpace.{0} 3}
    {A : TensorMoritaCells k X} (c : TensorMoritaCells.ProductCells A) (ψ : X ⟶ Z)
    {C C' Q D D' Q' : FiniteTensorCat.{0, 0, 1} k}
    {eC : FiniteTensorCat.ExternalProduct C C' Q} {eD : FiniteTensorCat.ExternalProduct D D' Q'}
    {M : FiniteBimoduleCat.{0, 0, 1} k C.carrier D.carrier}
    {M' : FiniteBimoduleCat.{0, 0, 1} k C'.carrier D'.carrier}
    {R : FiniteBimoduleCat.{0, 0, 1} k Q.carrier Q'.carrier}
    (e : FiniteBimoduleCat.ExternalProduct eC eD M M' R) :
    let x := (Object.map (mapHom ((Functor.curry.map ψ).app (SegalGamma.mk 2)) _ _)
      (c.bimoduleProd e)).1
    mapCell₁ Z.pairFst x = ((A.map ψ).bimodule M).1 ∧
      mapCell₁ Z.pairSnd x = ((A.map ψ).bimodule M').1 ∧
      mapCell₁ Z.pairMul x = ((A.map ψ).bimodule R).1 :=
  ⟨mapCell₁_levelMap_of_levelMap ψ _ (c.faces_bimoduleProd e).1,
    mapCell₁_levelMap_of_levelMap ψ _ (c.faces_bimoduleProd e).2.1,
    mapCell₁_levelMap_of_levelMap ψ _ (c.faces_bimoduleProd e).2.2⟩

end FusionFieldTheory.ZeroUniverse

end
