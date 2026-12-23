/-
Moves between marked sliced diagrams of a knot.
-/
import Canon.Lemmas.Links2.RowReplacement

/-!
# Moves of marked knot diagrams

A knot diagram in bridge position is cut into rows with one crossing, maximum or minimum each.  Its
marked point is the global minimum, the minimum of the last row.  The moves given here join any two
such diagrams of one knot.

## Main definitions

* `Published2.BridgeMove.IsBridgeMove`: the bridge moves, with their pictures `BridgePicture`.
* `Published2.BridgeMove.IsPointedReidemeisterMove`: the Reidemeister moves away from the marked
  point, with their pictures `ReidemeisterPicture`.
* `Published2.BridgeMove.IsMarkedMove`: one of these moves, or the marked minimum turned round.
-/

namespace Published2.BridgeMove

open Diagram BorderedKnot Diagram.Sliced

/-- The pictures of the **bridge moves**, before and after the move, drawn on the strands that take
part: a pair of a maximum and a minimum is created on a strand, a maximum or a minimum slides
through a crossing, or two distant special points exchange their heights.

See more: ozsvath-szabo-kauffman-states-bordered p.99
See more: ozsvath-szabo-kauffman-states-bordered p.101
Convention: a picture is a list of rows from the top down; vertical strands alone have no rows. -/
inductive BridgePicture : List (List Elementary) → List (List Elementary) → Prop
  /-- Pair creation, the maximum on the left. -/
  | pair : BridgePicture [] [[.max, .id], [.id, .min]]
  /-- Pair creation, the maximum on the right. -/
  | pair' : BridgePicture [] [[.id, .max], [.min, .id]]
  /-- The trident move of a maximum. -/
  | tridentMax (e e' : Elementary) (he : e.isCross) (he' : e'.isCross) (h : e ≠ e') :
      BridgePicture [[.id, .max], [e, .id]] [[.max, .id], [.id, e']]
  /-- The trident move of a minimum. -/
  | tridentMin (e e' : Elementary) (he : e.isCross) (he' : e'.isCross) (h : e ≠ e') :
      BridgePicture [[e, .id], [.id, .min]] [[.id, e'], [.min, .id]]
  /-- The commutation of `e` and `e'`, with `j` strands between them. -/
  | commutation (e e' : Elementary) (j : ℕ) :
      BridgePicture [pad 0 (j + e'.ends true) [e], pad (e.ends false + j) 0 [e']]
        [pad (e.ends true + j) 0 [e'], pad 0 (j + e'.ends false) [e]]

/-- The pictures of the three **Reidemeister moves**, before and after the move, drawn on the
strands that take part.

See more: ozsvath-szabo-kauffman-states-bordered p.98
See more: ozsvath-szabo-kauffman-states-bordered p.106
Convention: the curl of the first move is drawn at a maximum or at a minimum. -/
inductive ReidemeisterPicture : List (List Elementary) → List (List Elementary) → Prop
  /-- The first move at a maximum. -/
  | firstMax (e : Elementary) (he : e.isCross) : ReidemeisterPicture [[.max]] [[.max], [e]]
  /-- The first move at a minimum. -/
  | firstMin (e : Elementary) (he : e.isCross) : ReidemeisterPicture [[.min]] [[e], [.min]]
  /-- The second move. -/
  | second (e e' : Elementary) (he : e.isCross) (he' : e'.isCross) (h : e ≠ e') :
      ReidemeisterPicture [] [[e], [e']]
  /-- The third move, of three strands at different heights above the plane. -/
  | third (e₁ e₂ e₃ : Elementary) (h₁ : e₁.isCross) (h₂ : e₂.isCross) (h₃ : e₃.isCross)
      (h : e₁ = e₂ ∨ e₂ = e₃) :
      ReidemeisterPicture [[e₁, .id], [.id, e₂], [e₃, .id]] [[.id, e₃], [e₂, .id], [.id, e₁]]

/-- A **bridge move** between two diagrams in bridge position: a part of the diagram above the
marked minimum looks like one side of a picture of `BridgePicture`, and is replaced by the other
side.

See more: ozsvath-szabo-kauffman-states-bordered p.99 -/
def IsBridgeMove (D D' : MarkedSlicedDiagram) : Prop :=
  ∃ M M' B, (BridgePicture M M' ∨ BridgePicture M' M) ∧ B ≠ [] ∧ IsReplacement M M' B D D'

/-- A **pointed Reidemeister move** between two diagrams in bridge position: a Reidemeister move
away from the marked point, which lies on the minimum of the last row.

See more: ozsvath-szabo-kauffman-states-bordered p.98 -/
def IsPointedReidemeisterMove (D D' : MarkedSlicedDiagram) : Prop :=
  ∃ M M' B, (ReidemeisterPicture M M' ∨ ReidemeisterPicture M' M) ∧ B ≠ [] ∧
    IsReplacement M M' B D D'

/-- A **move of marked diagrams**: a bridge move, a pointed Reidemeister move, or a crossing drawn
directly above the marked minimum or taken away there, which turns the marked minimum round.

See more: ozsvath-szabo-kauffman-states-bordered p.105
See more: ozsvath-szabo-kauffman-states-bordered p.106 -/
def IsMarkedMove (D D' : MarkedSlicedDiagram) : Prop :=
  IsBridgeMove D D' ∨ IsPointedReidemeisterMove D D' ∨
    ∃ e : Elementary, e.isCross ∧
      (IsReplacement [[.min]] [[e], [.min]] [] D D' ∨ IsReplacement [[e], [.min]] [[.min]] [] D D')

end Published2.BridgeMove
