/-
The maps of the mapping path space and of the homotopy fibre.
-/
import Canon.Published2.HomotopyFibreProduct.LevelwiseMaps
import Canon.Published2.HomotopyFibreProduct.MappingPath

/-!
# The maps of the mapping path space

The mapping path space of a map `f : X ⟶ Z` of spaces, or of simplicial or bisimplicial spaces, has
a projection to `X`, which is a weak homotopy equivalence, and a map to `Z` that takes the end point
of the path, which is a fibration when the levels of `X` and `Z` are Kan complexes.  The homotopy
fibre of `f` over a point is the fibre of the latter, and so it is contained in the mapping path
space.

## Main definitions

* `Published2.HomotopyFibreProduct.mappingPathSpace.source f`: the projection to `X`.
* `Published2.HomotopyFibreProduct.mappingPathSpace.endpoint f`: the mapping path fibration, which
  takes the end point of the path.
* `Published2.HomotopyFibreProduct.homotopyFibre.incl f z`: the inclusion of the homotopy fibre.
-/

universe u

open CategoryTheory Simplicial

namespace Published2.HomotopyFibreProduct

variable {J : Type*} [Category J] {X Z : J ⥤ SSet.{u}}

/-- The *projection to the source* of the mapping path space of `f : X ⟶ Z`: it sends a pair of a
point `x` and a path that starts at `f x` to the point `x`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.137.
See more: May, A Concise Course in Algebraic Topology, Ch. 7 §3
Convention: spaces are simplicial sets, and maps of diagrams are treated level by level. -/
noncomputable def mappingPathSpace.source (f : X ⟶ Z) : mappingPathSpace f ⟶ X :=
  levelwise.fst f (𝟙 Z)

/-- The *mapping path fibration* of `f : X ⟶ Z`: the map from the mapping path space of `f` to `Z`
that sends a pair of a point `x` and a path that starts at `f x` to the end point of the path.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.136.
See more: Friedl, Algebraic Topology I–VI, §112.6, Definition before Proposition 112.17; May, A Concise
Course in Algebraic Topology
See more: antieau-elmanto-primer-unstable-motivic p.5
Convention: spaces are simplicial sets, and maps of diagrams are treated level by level; the map is a fibration when the levels are Kan complexes. -/
noncomputable def mappingPathSpace.endpoint (f : X ⟶ Z) : mappingPathSpace f ⟶ Z :=
  levelwise.snd f (𝟙 Z)

/-- The *inclusion of the homotopy fibre* of `f : X ⟶ Z` over a point `z` of `Z` into the mapping
path space of `f`: a pair of a point `x` and a path from `f x` to `z` is sent to itself.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.151.
See more: Friedl, Algebraic Topology I–VI, §112.6, Proposition 112.17 (2) and Definition; Cohen,
Bundles, Manifolds, and Homotopy, Definition 4.5; May, A Concise Course in Algebraic Topology
See more: antieau-elmanto-primer-unstable-motivic p.6
Convention: spaces are simplicial sets, and maps of diagrams are treated level by level. -/
noncomputable def homotopyFibre.incl (f : X ⟶ Z) (z : (Functor.const J).obj Δ[0] ⟶ Z) :
    homotopyFibre f z ⟶ mappingPathSpace f :=
  levelwise.map (𝟙 X) z (𝟙 Z) (by simp) (by simp)

end Published2.HomotopyFibreProduct
