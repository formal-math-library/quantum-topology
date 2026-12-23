import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomInvariance
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StrictCells

/-!
# Strict cells along a map of diagrams of spaces

Strict cells of a sub-4-category in a diagram of 4-uple simplicial spaces have images along every
map of diagrams.

## Main definitions

* `BraidedDualizability.BrTensModel.StrictCells4.map`: the images of the cells.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel.StrictCells4

open Canon Canon.MultiSimplicialSpace PrTensor

variable {k : Type u} [Field k] {S : SubBrTens k} {X Y : GammaSpace.{u + 1} 4}

/-- The images of strict cells along a map of diagrams of spaces. -/
def map (K : StrictCells4 S X) (η : X ⟶ Y) : StrictCells4 S Y where
  obj A := Object.map ((Functor.curry.map η).app (Canon.SegalGamma.mk 1)) (K.obj A)
  one C := Object.map (mapHom ((Functor.curry.map η).app (Canon.SegalGamma.mk 1)) _ _) (K.one C)
  two M := Object.map
    (mapHom (mapHom ((Functor.curry.map η).app (Canon.SegalGamma.mk 1)) _ _) _ _) (K.two M)
  three F := Object.map
    (mapHom (mapHom (mapHom ((Functor.curry.map η).app (Canon.SegalGamma.mk 1)) _ _) _ _) _ _)
    (K.three F)
  four f := Object.map
    (mapHom (mapHom (mapHom (mapHom ((Functor.curry.map η).app (Canon.SegalGamma.mk 1)) _ _) _ _)
      _ _) _ _) (K.four f)

end BraidedDualizability.BrTensModel.StrictCells4

end
