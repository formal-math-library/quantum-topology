/-
Covering spaces by evenly covered open sets.
-/
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Constructions

/-!
# Covering spaces and evenly covered open sets

A covering space of a topological space `X` is a space `E` with a map `p : E → X` such that
every point of `X` has an open neighbourhood `U` whose preimage is a union of pairwise disjoint
open subsets of `E`, each of which `p` maps homeomorphically onto `U`.  Such an open set `U` is
called evenly covered.

This file states the notion directly in terms of the sheets over `U`.  The tests of the
companion file compare it with Mathlib's `IsCoveringMap`, which is phrased through
trivialisations with a discrete fibre, and with the bundled `CoveringSpace`.

## Main definitions

* `Topology.IsCoveringSpace p`: the space `E` with the map `p` is a covering space of `X`.
* `Topology.IsEvenlyCoveredSet p U`: the open set `U` of the base is evenly covered by `p`; the
  condition of the definition, for one open set.
-/

open Set

namespace Topology

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- The subset `U` of `X` is an evenly covered open set for the map `p : E → X`: `U` is open, and
the preimage of `U` is the union of a family `𝒱` of pairwise disjoint open subsets of `E` (the
sheets over `U`), each of which is mapped by `p` homeomorphically onto `U`.  The family of sheets
may be empty, in which case no point of `E` lies over `U`. -/
def IsEvenlyCoveredSet (p : E → X) (U : Set X) : Prop :=
  IsOpen U ∧ ∃ 𝒱 : Set (Set E), (∀ V ∈ 𝒱, IsOpen V) ∧ 𝒱.PairwiseDisjoint id ∧
    p ⁻¹' U = ⋃₀ 𝒱 ∧ ∀ V ∈ 𝒱, ∃ h : V ≃ₜ U, ∀ e : V, (h e : X) = p e

/-- The space `E` with the map `p : E → X` is a covering space of `X`, and `p` is its covering
map: every point of `X` lies in an evenly covered open set, that is, an open set whose preimage
is a union of pairwise disjoint open subsets of `E`, each mapped by `p` homeomorphically onto it.
The map `p` is not assumed continuous, which follows, nor surjective.

Original citation: Milne (2013), Lectures on Étale Cohomology, p.25.
See more: Miller, Lectures on Algebraic Topology, Definition 31.1; Nicolaescu, Lectures on the Geometry
of Manifolds, Definition 6.2.1
Original citation: Poonen (2017), Rational points on varieties, p.90.
See more: Lenstra, Galois theory for schemes, Introduction; Nicolaescu, Lectures on the Geometry of
Manifolds, Definition 6.2.1; Powell, Algebraic Topology IV lecture notes
Convention: the covering map is not required to be surjective, and the total space may be empty or disconnected, as the cited definition allows an empty family of sheets. -/
def IsCoveringSpace (p : E → X) : Prop :=
  ∀ x : X, ∃ U : Set X, x ∈ U ∧ IsEvenlyCoveredSet p U

end Topology
