/-
The generators of the open-closed cobordism category as one family.
-/
import Canon.Bordism.OpenClosed.WordGenerators
import Canon.Geometry.Manifold.Bordism.OpenClosed.Generators

/-!
# The generators of `2Cob^ext`

The category `2Cob^ext` of open-closed cobordisms is generated, as a symmetric monoidal category, by
ten morphisms: the multiplication, the comultiplication, the unit and the counit of the circle and
of the interval, the zipper and the cozipper.

## Main definitions

* `Published3.OpenClosed.generatorHom g`: the morphism of `2Cob^ext` named by the symbol `g`.
-/

namespace Published3.OpenClosed

open CategoryTheory OpenClosedWord

/-- The **generators of `2Cob^ext`**: to each of the ten symbols of the theory of knowledgeable
Frobenius algebras belongs a morphism between the sequences that are its source and its target.  The
closed multiplication is the pair of pants, the closed unit the disc; the open multiplication is the
flat strip which merges two intervals, the open unit the half disc; the comultiplications and the
counits are these surfaces read backwards.  The zipper is the annulus from the circle to the
interval, the cozipper the zipper read backwards.

See more: lauda-pfeiffer-open-closed-strings p.18 -/
noncomputable def generatorHom :
    ∀ g : OpenClosedGenerator, (⟨g.sourceSeq⟩ : OpenClosedWord) ⟶ ⟨g.targetSeq⟩
  | .mulClosed => pantsHom
  | .comulClosed => copantsHom
  | .unitClosed => discHom
  | .counitClosed => capHom
  | .mulOpen => mergeHom
  | .comulOpen => splitHom
  | .unitOpen => halfDiscHom
  | .counitOpen => halfDiscCapHom
  | .zipper => zipperHom
  | .cozipper => cozipperHom

end Published3.OpenClosed
