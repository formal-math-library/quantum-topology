/-
Virtual links: Gauss diagrams up to the Reidemeister moves on Gauss diagrams.
-/
import Canon.GaussDiagram.Reidemeister

/-!
# Virtual links

The Reidemeister moves on Gauss diagrams make sense for all Gauss diagrams, whether or not they
come from a diagram in the plane.  A virtual link is a Gauss diagram considered up to these moves,
that is, a class of Gauss diagrams; a virtual knot is a virtual link with one component.

## Main definitions

* `Virtual.VirtualLink n`: the virtual links with `n` components.
-/

namespace Virtual

/-- An oriented virtual link with `n` components: a Gauss diagram on `n` circles considered up to
renumbering and the Reidemeister moves on Gauss diagrams.  It is given by the class of its Gauss
diagrams: there is one, and the others are the Gauss diagrams joined to it by a chain of
renumberings and moves.  A virtual knot is a virtual link with one component.

See more: cdm-vassiliev-book p.35
Convention: the source defines virtual knots, the case `n = 1`; here `n ≥ 0` is any number of circles, and the components of a virtual link are not numbered, since the equivalence includes the renumbering of the circles; virtual links are oriented, since the circles of a Gauss diagram are. -/
structure VirtualLink (n : ℕ) where
  /-- The Gauss diagrams of the virtual link. -/
  diagrams : Set (GaussDiagramB n)
  /-- A virtual link has a Gauss diagram. -/
  nonempty : diagrams.Nonempty
  /-- The Gauss diagrams of the virtual link are those that a chain of renumberings and moves joins
  to any one of them. -/
  mem_iff : ∀ G ∈ diagrams, ∀ G', G' ∈ diagrams ↔ G.VirtualEquiv G'

end Virtual
