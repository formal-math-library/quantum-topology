/-
Sliced diagrams of coloured tangles turned upside down.
-/
import Canon.Published3.Tangle.DualEnds
import Canon.Published3.Tangle.SlicedTangleOperations

/-!
# Sliced diagrams upside down

A sliced diagram of a tangle can be reflected in a horizontal line.  If every strand is reversed at
the same time, then the ends of strands point up or down as before, and a diagram from the row `s`
to the row `t` becomes one from `t` to `s`.  In a category with adjoint morphisms this is the
picture of the adjoint.

## Main definitions

* `ElementaryTangle.upsideDown`: an elementary tangle upside down.
* `SlicedTangle.upsideDown`: a sliced diagram upside down.
-/

universe u v

namespace Published3

open Diagram.Layered

variable {I : Type u} {K : Type v}

/-- An elementary tangle upside down, with its strands reversed, so that the ends below it are those
that were above it.  A crossing stays a crossing in which the same strand passes over; the strand
that came from the lower left now comes from the lower right.  Cups and caps change places.  A
coupon keeps its name, and its two rows of ends change places.

See more: mww-invariants-4-manifolds p.32
See more: standard textbooks
See more: P. Selinger, A survey of graphical languages for monoidal categories, Section 7
Convention: diagrams are read from the bottom to the top, where the second source reads them from left to right. -/
def ElementaryTangle.upsideDown : ElementaryTangle I K → ElementaryTangle I K
  | .inl k => Piece.node k
  | .inr (.inl a) => Piece.cup (TangleEnd.flip a)
  | .inr (.inr (.inl a)) => Piece.cap (TangleEnd.flip a)
  | .inr (.inr (.inr (a, b, over))) => Piece.cross b a (!over)

/-- The ends below an elementary tangle upside down are those above the tangle. -/
theorem ElementaryTangle.bottom_upsideDown (top : K → List (TangleEnd I))
    (g : ElementaryTangle I K) : g.upsideDown.bottom top = g.top top := by
  rcases g with k | a | a | ⟨a, b, over⟩
  exacts [rfl, rfl, congrArg (fun x => [x, TangleEnd.flip a]) (TangleEnd.flip_flip a), rfl]

/-- The ends above an elementary tangle upside down are those below the tangle. -/
theorem ElementaryTangle.top_upsideDown (bot : K → List (TangleEnd I))
    (g : ElementaryTangle I K) : g.upsideDown.top bot = g.bottom bot := by
  rcases g with k | a | a | ⟨a, b, over⟩
  exacts [rfl, congrArg (fun x => [TangleEnd.flip a, x]) (TangleEnd.flip_flip a), rfl, rfl]

/-- A simple tangle upside down: the elementary tangle between the same vertical strands. -/
def SimpleTangle.upsideDown (l : SimpleTangle I K) : SimpleTangle I K :=
  (l.1, ElementaryTangle.upsideDown l.2.1, l.2.2)

namespace SlicedTangle

variable {bot top : K → List (TangleEnd I)} {s t : List (TangleEnd I)}

/-- Simple tangles that lead from `s` to `t`, each turned upside down and read from the top, lead
from `t` to `s`. -/
theorem isPath_upsideDown {w : List (SimpleTangle I K)} (h : IsPath TangleEnd.flip bot top s w t) :
    IsPath TangleEnd.flip top bot t (w.map SimpleTangle.upsideDown).reverse s := by
  induction w generalizing s with
  | nil => exact Eq.symm h
  | cons l w ih =>
    rw [List.map_cons, List.reverse_cons]
    refine isPath_append (ih h.2) ⟨?_, ?_⟩
    · exact congrArg (fun x => l.1 ++ x ++ l.2.2)
        (ElementaryTangle.bottom_upsideDown top l.2.1).symm
    · exact (congrArg (fun x => l.1 ++ x ++ l.2.2)
        (ElementaryTangle.top_upsideDown bot l.2.1)).trans h.1.symm

/-- The diagram `T` **upside down**: `T` is reflected in a horizontal line, and every strand is
reversed, so that its ends point up or down as before.  The diagram from `s` to `t` becomes a
diagram from `t` to `s`.  The strands that pass over still do so, hence every crossing changes its
sign.  In a category with adjoint morphisms this is the diagram of the adjoint.

See more: mww-invariants-4-manifolds p.32
See more: standard textbooks
See more: P. Selinger, A survey of graphical languages for monoidal categories, Section 7
Convention: diagrams are read from the bottom to the top, where the second source reads them from left to right; the coupon that is upside down has the name of the coupon, with its rows of ends exchanged. -/
def upsideDown (T : SlicedTangle bot top s t) : SlicedTangle top bot t s :=
  ⟨(T.1.map SimpleTangle.upsideDown).reverse, isPath_upsideDown T.2⟩

end SlicedTangle

end Published3
