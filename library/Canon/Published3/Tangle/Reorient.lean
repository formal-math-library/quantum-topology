/-
Reversal of the orientation of chosen components of a sliced link diagram.
-/
import Canon.Published3.Tangle.SlicedTangle

/-!
# Reversal of components in sliced diagrams

In a sliced diagram of a link the components are told apart by their colours, and every strand
carries a direction.  The orientation of some of the components is reversed by changing the
directions of their strands in all slices.

## Main definitions

* `SlicedTangle.reorient`: the diagram with the orientation of the chosen components reversed.
-/

universe u v

namespace Published3

variable {I : Type u} {K : Type v}

/-- The end `e`, with the other direction if its colour is chosen by `ε`. -/
def TangleEnd.reorient (ε : I → Bool) (e : TangleEnd I) : TangleEnd I :=
  if ε e.1 then e.flip else e

theorem TangleEnd.reorient_flip (ε : I → Bool) (e : TangleEnd I) :
    e.flip.reorient ε = (e.reorient ε).flip :=
  (apply_ite TangleEnd.flip _ _ _).symm

/-- The elementary tangle `g`, with the strands of the colours chosen by `ε` reversed: at a crossing
the same strand passes over, and cups and caps stay where they are. -/
def ElementaryTangle.reorient (ε : I → Bool) (g : ElementaryTangle I K) : ElementaryTangle I K :=
  let r := TangleEnd.reorient ε
  Sum.map id (Sum.map r (Sum.map r (Prod.map r (Prod.map r id)))) g

/-- The simple tangle `l`, with the strands of the colours chosen by `ε` reversed. -/
def SimpleTangle.reorient (ε : I → Bool) (l : SimpleTangle I K) : SimpleTangle I K :=
  (l.1.map (TangleEnd.reorient ε), ElementaryTangle.reorient ε l.2.1,
    l.2.2.map (TangleEnd.reorient ε))

namespace SlicedTangle

variable [IsEmpty K] {bot top : K → List (TangleEnd I)} {s t : List (TangleEnd I)}

open Diagram.Layered in
theorem isPath_reorient (ε : I → Bool) {w : List (SimpleTangle I K)}
    (h : IsPath TangleEnd.flip bot top s w t) :
    IsPath TangleEnd.flip bot top (s.map (TangleEnd.reorient ε))
      (w.map (SimpleTangle.reorient ε)) (t.map (TangleEnd.reorient ε)) := by
  induction w generalizing s with
  | nil => exact congrArg _ h
  | cons l w ih =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨p, k | a | a | ⟨a, b, over⟩, q⟩ := l
    · exact isEmptyElim k
    all_goals exact ⟨by simp [Layer.dom, Piece.dom, SimpleTangle.reorient,
      ElementaryTangle.reorient, TangleEnd.reorient_flip], by
        simpa [Layer.cod, Piece.cod, SimpleTangle.reorient, ElementaryTangle.reorient,
          TangleEnd.reorient_flip] using ih h⟩

/-- The diagram `T` of an oriented link, or of an oriented tangle, with the orientation of chosen
components reversed: those whose colour `i` has `ε i = true`.  The strands of these components
change their directions in all slices; the crossings, the turning points and the strands that pass
over stay.

See more: friedl-vidussi-survey-twisted-alexander p.11
Convention: the components of the diagram are told apart by their colours, and `ε i = true` stands for the sign -1; the diagrams of links are those without ends, and there are no coupons. -/
def reorient (ε : I → Bool) (T : SlicedTangle bot top s t) :
    SlicedTangle bot top (s.map (TangleEnd.reorient ε)) (t.map (TangleEnd.reorient ε)) :=
  ⟨T.1.map (SimpleTangle.reorient ε), isPath_reorient ε T.2⟩

end SlicedTangle

end Published3
