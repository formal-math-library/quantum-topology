/-
Growing a whisker at the base point of a space.
-/
import Canon.Topology.Homotopy.NDRPair

/-!
# The whiskered space

An interval attached at its end `0` to the base point of a space is a whisker.  Its other end `1` is
the base point of the whiskered space, and it is always a non-degenerate one.

## Main definitions

* `Published2.Whisker.whiskered X`: the space `X` with a whisker.
-/

universe u

namespace Published2.Whisker

/-- The *whiskered space* `wX` of a pointed space `X`: the wedge `X ∨ I` of `X` with the unit
interval `I`, in which the base point of `X` is joined to the end `0` of `I`.  The base point of
`wX` is the other end `1` of the interval.

Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.369.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §3, before Proposition 20 -/
def whiskered (X : PointedTopCat.{u}) : PointedTopCat.{u} :=
  .of (Whiskered X.pt) (Whiskered.pt X.pt)

end Published2.Whisker
