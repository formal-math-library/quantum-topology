import Canon.Topology.Category.CompactlyGenerated.Pointed
import Mathlib.Topology.UnitInterval

universe u v w

open CategoryTheory Topology unitInterval

namespace ContinuousMap

variable {Y : Type v} {B : Type w} [TopologicalSpace Y] [TopologicalSpace B]

/-- The *homotopy at time `t`* of a homotopy `H : Y × I → B`: the map `H_t : Y → B`,
`H_t(y) = H(y, t)`. For a homotopy from `f₀` to `f₁`, `H_0 = f₀` and `H_1 = f₁`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.2.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §18.1, Notation and Definition.
Catalogue: ht-not-homotopy-at-time-t. -/
def homotopyAt (H : C(Y × I, B)) (t : I) : C(Y, B) :=
  H.comp ((ContinuousMap.id Y).prodMk (ContinuousMap.const Y t))

end ContinuousMap

namespace TopCat

/-- The *relative mapping space* `Map(X, A; Y, B)`: the continuous maps `f : X → Y` with
`f(A) ⊆ B`, as a subspace of the mapping space `map(X, Y)` of compactly generated spaces (with
the k-ification of the subspace topology, as for every subspace in that category). Its points are
exactly the maps of pairs `(X, A) → (Y, B)`. With `A = ∅` every map is a point; with `B = ∅` and
`A ≠ ∅` it is empty.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.1.3.
See more: Friedl, Algebraic topology I-VI; Miller, Lectures on Algebraic Topology.
Catalogue: ht-not-based-mapping-space. -/
def relMappingSpace (X Y : TopCat.{w}) (A : Set X) (B : Set Y) : CompactlyGenerated.{u, w} :=
  TopCat.toCompactlyGenerated.{u, w}.obj (TopCat.of
    {φ : TopCat.mappingSpace.{u, w} X Y // Set.MapsTo (show C(X, Y) from φ) A B})

/-- The *based mapping space* `Map(X, x₀; Y, y₀) = Map(X, {x₀}; Y, {y₀})`: the subspace of
basepoint-preserving maps `f` (`f(x₀) = y₀`) of the mapping space `map(X, Y)`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §6.1.3.
See more: Friedl, Algebraic topology I-VI; Miller, Lectures on Algebraic Topology.
Catalogue: ht-not-based-mapping-space. -/
def basedMappingSpace (X : TopCat.{w}) (x₀ : X) (Y : TopCat.{w}) (y₀ : Y) :
    CompactlyGenerated.{u, w} :=
  relMappingSpace.{u, w} X Y {x₀} {y₀}

end TopCat
