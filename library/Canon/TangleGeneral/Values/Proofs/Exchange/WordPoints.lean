import Canon.CobordismGeneral.Values.Proofs.Exchange.Words.Strict
import Canon.TangleGeneral.Values.Proofs.Three

/-!
# Points over all chains of words in a solid

In a solid two points of the fibres over two objects, back and forth, give points over all chains
of alternating words, those over single letters in the components of the two points.

## Main results

* `TangleGeneral.Values.IsSolid.exists_wordPoints`: **word points of two 1-morphisms in a solid.**
-/

open CategoryTheory Simplicial HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Exchange (Objects tripleCells chainFibre edgeShape IsAlternating WordPoints
  oneWord)

noncomputable section

namespace TangleGeneral.Values

/-- **Word points of two 1-morphisms in a solid.** -/
theorem IsSolid.exists_wordPoints {Z : Local.Diagram 3} (hZ : IsSolid Z)
    (mark : Bool → Objects (tripleCells Z))
    (a : ∀ s, levelPoint ((chainFibre (tripleCells Z)).obj (edgeShape (mark s) (mark (!s)))) 0) :
    ∃ D : WordPoints (tripleCells Z) mark, ∀ (s : Bool) (h : IsAlternating s (!s) 1),
      SSet.π₀.mk (mapPoint ((chainFibre (tripleCells Z)).map (WordPoints.oneShape 1 h))
        (D.point (oneWord 1 h))) = SSet.π₀.mk (a s) :=
  CobordismGeneral.Exchange.exists_wordPoints hZ.fibrant hZ.segal.1 mark a

end TangleGeneral.Values
