/-
Mapping path spaces and homotopy fibres of maps of simplicial spaces.
-/
import Canon.Published2.HomotopyFibreProduct.Levelwise

/-!
# Mapping path spaces and homotopy fibres

A map `f : X ⟶ Z` of spaces factors through its mapping path space, the space of pairs of a point
`x` of `X` and a path in `Z` that starts at `f x`, and the homotopy fibre of `f` over a point `z` is
the space of those pairs whose path ends at `z`.  For a map of simplicial, bisimplicial or n-fold
simplicial spaces both are formed level by level.  The maps that belong to them are in
`Canon.Published2.HomotopyFibreProduct.MappingPathMaps`.

## Main definitions

* `Published2.HomotopyFibreProduct.mappingPathSpace f`: the mapping path space of `f`.
* `Published2.HomotopyFibreProduct.homotopyFibre f z`: the homotopy fibre of `f` over `z`.
-/

universe u

open CategoryTheory Simplicial

namespace Published2.HomotopyFibreProduct

variable {J : Type*} [Category J] {X Z : J ⥤ SSet.{u}}

/-- The *mapping path space* of a map `f : X ⟶ Z` of diagrams of spaces, for instance of simplicial
or bisimplicial spaces: the diagram whose level at an index `j` consists of the pairs of a point `x`
of `X j` and a path in `Z j` that starts at `f x`.  It is written as the homotopy fibre product of
`f` with the identity of `Z`, so that the end of the path is listed along with the pair.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.136.
See more: May, A Concise Course in Algebraic Topology, Ch. 7 §2–3
See more: antieau-elmanto-primer-unstable-motivic p.5
Convention: spaces are simplicial sets, and maps of diagrams are treated level by level; a standard treatment has the case of one map of spaces. The result has the right homotopy type when the levels of Z are Kan complexes. -/
noncomputable def mappingPathSpace (f : X ⟶ Z) : J ⥤ SSet.{u} :=
  levelwise f (𝟙 Z)

/-- The *homotopy fibre* of a map `f : X ⟶ Z` of diagrams of spaces over a point `z` of `Z`: the
diagram whose level at an index `j` consists of the pairs of a point `x` of `X j` and a path in
`Z j` from `f x` to the point `z j`.  A point of a diagram is a compatible family of points of its
levels, a map from the constant diagram at the one-point space.

See more: antieau-elmanto-primer-unstable-motivic p.6
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.151.
See more: Friedl, Algebraic Topology I–VI, §112.6, Proposition 112.17 (2) and Definition; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467
Convention: spaces are simplicial sets, and maps of diagrams are treated level by level; a standard treatment has the case of one map of spaces. The result has the right homotopy type when the levels of Z are Kan complexes. -/
noncomputable def homotopyFibre (f : X ⟶ Z) (z : (Functor.const J).obj Δ[0] ⟶ Z) : J ⥤ SSet.{u} :=
  levelwise f z

end Published2.HomotopyFibreProduct
