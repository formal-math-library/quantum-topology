/-
The standard boundary of a sequence of signed colours.
-/
import Canon.RibbonGraph.RibCat

/-!
# Standard boundaries of coloured ribbon graphs

The objects of the category of coloured ribbon graphs are finite sequences of pairs `(V, ε)` of an
object and a sign.  Such a sequence stands for the end points of ribbons on a line, from left to
right, in which the ribbons arrive flat in the plane of the picture.

## Main definitions

* `Published2.ColouredRibbonGraph.standardBoundary η`: the end points of the sequence `η`.
-/

universe u

noncomputable section

namespace Published2.ColouredRibbonGraph

/-- The standard boundary of a sequence `η` of pairs `(V, ε)`, an object of the category of coloured
ribbon graphs in a strip: the entries stand on the centre line of the square, equally spaced and in
their order from left to right.  The point of the entry `(V, ε)` has the colour `V` and the
direction `ε`, and the band that ends there lies flat in the plane of the picture, with its front
side towards the viewer.

See more: bcgp-non-semisimple-tqft p.7
See more: bbc-spin-modular-categories p.12
Convention: `ε` is `true` for a band that is directed upwards; the viewer stands on the side of large first coordinate, and left to right is the direction of the second coordinate. -/
def standardBoundary {C : Type u} (η : List (C × Bool)) : RibbonGraphB.Boundary C :=
  RibbonGraphB.RibCat.row η

end Published2.ColouredRibbonGraph

end
