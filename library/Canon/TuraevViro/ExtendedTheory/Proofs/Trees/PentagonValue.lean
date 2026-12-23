/-
The values of the two sides of the pentagon.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData
import Canon.TuraevViro.ExtendedTheory.Proofs.Trees.Pentagon

/-!
# The values of the two sides of the pentagon

For the data of a pseudomonoid the two sides of the pentagon have equal values.

## Main results

* `evalParagraph_pentagon`: **the two values agree.**
-/

universe w v u₁ u

open CategoryTheory Bicategory ParagraphCalculus RibbonGen₁ BordismPresentation

namespace ShortProofs.TuraevViroExtended

/-- **The two sides of the pentagon have equal values.** -/
theorem evalParagraph_pentagon {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)
    (hD : Pseudomonoid.PentagonLaw N.monoidal.pentagonator D.mul D.assoc) :
    N.evalParagraph (fun _ : PUnit.{u + 1} => D.obj) (dataHom D)
        (fun c : CylinderCell.{u} _ _ => dataHom₂ D c.1) pentagonLeft =
      N.evalParagraph (fun _ : PUnit.{u + 1} => D.obj) (dataHom D)
        (fun c : CylinderCell.{u} _ _ => dataHom₂ D c.1) pentagonRight := by
  exact (dataValue_pentagon_iff.{w, v, u₁, u} D).2 hD

end ShortProofs.TuraevViroExtended
