import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectiveReplacement
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Assembly
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StringSpace

/-!
# The space of a diagram of strings

From the space of strings of a diagram of categories of strings the space underlying a model of the
Morita 3-category is made in five steps: injectively fibrant replacement, classification in the
second direction, replacement, classification in the first direction and a last replacement.
-/

universe w

open CategoryTheory

namespace BraidedDualizability.BrTensModel.Universe.TensorMoritaDiagram

open Canon

variable (P : TensorMoritaDiagram.{w})

/-- The injectively fibrant replacement of the space of strings. -/
noncomputable def replacedStrings : GammaSpace.{w} 3 :=
  InjectiveReplacement.obj P.stringSpace

/-- The classification of the replaced strings in the direction of their lengths. -/
noncomputable def columnStage : GammaSpace.{w} 3 :=
  GammaSpace.classify 1 P.replacedStrings

/-- The injectively fibrant replacement of the column stage. -/
noncomputable def replacedColumns : GammaSpace.{w} 3 :=
  InjectiveReplacement.obj P.columnStage

/-- The classification of the replaced columns in the direction of the diagrams. -/
noncomputable def edgeStage : GammaSpace.{w} 3 :=
  GammaSpace.classify 0 P.replacedColumns

/-- The space of a diagram of strings: the injectively fibrant replacement of the edge stage. -/
noncomputable def moritaSpace : GammaSpace.{w} 3 :=
  InjectiveReplacement.obj P.edgeStage

end BraidedDualizability.BrTensModel.Universe.TensorMoritaDiagram
