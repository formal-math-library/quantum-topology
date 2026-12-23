import Canon.Topology.Pseudogroup
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Hausdorff

/-!
# Manifolds modelled on a pseudogroup

A manifold is a space that is assembled from open pieces of a model space, such as `ℝⁿ`, and the
kind of manifold is fixed by the pseudogroup `G` of gluing maps that are allowed: a
`G`-manifold is a Hausdorff, second countable space with an atlas of charts in the model space
whose transition maps all belong to `G`, and two atlases give the same `G`-manifold when their
union is again such an atlas. For the local `C^r` diffeomorphisms of `ℝⁿ` these are the
`C^r`-manifolds, for the local piecewise-linear homeomorphisms the piecewise-linear manifolds.

## Main definitions

* `Topology.Pseudogroup.Atlas G X`: the `G`-atlases on the space `X`.
* `Topology.Pseudogroup.Atlas.Compatible A B`: the union of the atlases `A` and `B` is an atlas.
* `Topology.Pseudogroup.Manifold G X`: a `G`-manifold structure on the space `X`.
* `Topology.Pseudogroup.Atlas.toManifold A`: the `G`-manifold structure that an atlas defines.
-/

namespace Topology.Pseudogroup

variable {H : Type*} [TopologicalSpace H]

/-- A `G`-atlas on the topological space `X`, for a pseudogroup `G` on the model space `H`: a
family of charts, each a homeomorphism from an open subset of `X` onto an open subset of `H`,
such that the domains of the charts cover `X` and, for any two charts `φ` and `ψ` of the family
with domains `U` and `V`, the transition map `ψ ∘ φ⁻¹` from `φ(U ∩ V)` to `ψ(U ∩ V)` belongs to
`G`. The family is recorded as the set of its charts. -/
def Atlas (G : Pseudogroup H) (X : Type*) [TopologicalSpace X] : Type _ :=
  {charts : Set (OpenPartialHomeomorph X H) //
    (∀ x : X, ∃ φ ∈ charts, x ∈ φ.source) ∧ ∀ φ ∈ charts, ∀ ψ ∈ charts, φ.symm.trans ψ ∈ G}

/-- The set of the charts of an atlas. -/
def Atlas.charts {G : Pseudogroup H} {X : Type*} [TopologicalSpace X] (A : G.Atlas X) :
    Set (OpenPartialHomeomorph X H) :=
  A.1

/-- Two `G`-atlases on `X` are compatible when their union is again a `G`-atlas: the transition
map between any two charts of the union belongs to `G`. -/
def Atlas.Compatible {G : Pseudogroup H} {X : Type*} [TopologicalSpace X] (A B : G.Atlas X) :
    Prop :=
  ∀ φ ∈ A.charts ∪ B.charts, ∀ ψ ∈ A.charts ∪ B.charts, φ.symm.trans ψ ∈ G

/-- A `G`-manifold structure on the topological space `X`, for a pseudogroup `G` on the model
space `H`: the space `X` is Hausdorff and second countable, and it carries a `G`-atlas, that is,
a family of homeomorphisms from open subsets of `X` that cover `X` onto open subsets of `H` whose
transition maps belong to `G`. Two `G`-atlases define the same structure when their union is
again a `G`-atlas, so the structure holds a class of atlases.

See more: thurston-gt3m-notes p.37
See more: thurston-gt3m-notes p.37
Convention: the model space is any topological space `H` with a pseudogroup on it, the source's `ℝⁿ` being `EuclideanSpace ℝ (Fin n)`; the family of charts of an atlas is recorded as the set of its members; the class of atlases is taken for the relation that the union of two atlases is an atlas. -/
structure Manifold (G : Pseudogroup H) (X : Type*) [TopologicalSpace X] where
  /-- The space is Hausdorff. -/
  t2Space : T2Space X
  /-- The space is second countable. -/
  secondCountableTopology : SecondCountableTopology X
  /-- The class of the atlases of the structure. -/
  atlasClass : Quot (Atlas.Compatible (G := G) (X := X))

/-- The `G`-manifold structure that a `G`-atlas defines on a Hausdorff, second countable
space. -/
def Atlas.toManifold {G : Pseudogroup H} {X : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] (A : G.Atlas X) : G.Manifold X where
  t2Space := inferInstance
  secondCountableTopology := inferInstance
  atlasClass := Quot.mk _ A

end Topology.Pseudogroup
