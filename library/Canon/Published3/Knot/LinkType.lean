/-
The topological types of links in a manifold.
-/
import Canon.Lemmas.Knot.Isotopy

/-!
# Link types

What is called a link in topology is seldom one embedding of circles: links that can be moved to
each other are not distinguished.  The class of the links equivalent to `L` is the link type of `L`.

## Main definition

* `Published3.LinkType I M n`: the types of links with `n` components in the manifold `M`.
-/

open scoped Manifold ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] (n : ℕ)

/-- Equivalence of links, the relation whose classes are the link types. -/
def linkSetoid : Setoid (Knot.Link I M n) where
  r := Knot.Link.Equivalent
  iseqv := Knot.Link.equivalent_equivalence

/-- A *link type*, or topological type of links: the class of all links with `n` components in `M`
that are equivalent to a given link.

See more: cdm-vassiliev-book p.21
Convention: the links are oriented and their components are not numbered, so that equivalence is isotopy after a renumbering of the components. -/
def LinkType : Type _ := Quotient (linkSetoid I M n)

variable {I M n}

/-- The type of a link. -/
def LinkType.mk (L : Knot.Link I M n) : LinkType I M n := Quotient.mk (linkSetoid I M n) L

end Published3
