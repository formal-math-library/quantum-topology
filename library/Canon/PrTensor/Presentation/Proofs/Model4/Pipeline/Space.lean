import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectiveReplacement
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Direction
import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.StringSpace

/-!
# The space of a diagram of strings of grids

The spaces of strings of grids are replaced injectively fibrantly and classified along the
lengths of strings, and replaced once more.  This gives a functor from Segal's category to 4-uple
simplicial spaces; its completion is the model of the Morita 4-category.

## Main definitions

* `GridDiagram.replacedStrings`, `GridDiagram.gridSpace`, `GridDiagram.replacedGrids`,
  `GridDiagram.upleSpace`
-/

universe w

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel.GridDiagram

open Canon Universe

variable (G : GridDiagram.{w})

/-- The injectively fibrant replacement of the spaces of strings of grids. -/
noncomputable def replacedStrings : GammaSpace.{w} 4 :=
  InjectiveReplacement.obj G.stringSpace

/-- The classification of the replaced strings of grids along the lengths of strings. -/
noncomputable def gridSpace : GammaSpace.{w} 4 :=
  GammaSpace.classify 2 G.replacedStrings

/-- The injectively fibrant replacement of the classified strings of grids. -/
noncomputable def replacedGrids : GammaSpace.{w} 4 :=
  InjectiveReplacement.obj G.gridSpace

/-- The diagram over Segal's category of 4-uple simplicial spaces of a diagram of strings of
grids. -/
noncomputable def upleSpace :
    HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{w} 4 :=
  HigherCat.Bridge.ofGammaSpace G.replacedGrids

end BraidedDualizability.BrTensModel.GridDiagram
