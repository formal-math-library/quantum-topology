import Canon.Topology.Pseudogroup.CodimensionFoliation
import Mathlib.Logic.Relation
import Mathlib.Topology.Connected.Basic

/-!
# Leaves of a foliation

A chart of a foliation cuts its domain into plaques, the connected pieces of the preimages of
the horizontal slices `E × {y}`.  Plaques that meet are pieced together, and the classes that
result are the leaves.

## Main definition

* `Topology.Pseudogroup.leaf F x`: the leaf of the foliation `F` through the point `x`.
-/

namespace Topology.Pseudogroup

variable {E N M : Type*} [TopologicalSpace E] [TopologicalSpace N] [TopologicalSpace M]

/-- The points `x` and `y` lie in one plaque of the foliation `F`: for some chart `φ` of `F`, they
lie in one connected piece of the part of the domain of `φ` that `φ` sends to one horizontal
slice. -/
def InSamePlaque (F : (horizontal E N).Manifold M) (x y : M) : Prop :=
  ∃ φ ∈ F.charts, x ∈ φ.source ∧
    y ∈ connectedComponentIn (φ.source ∩ {z | (φ z).2 = (φ x).2}) x

/-- The **leaf** of the foliation `F` through the point `x`: the points that are joined to `x` by
a finite chain of plaques, each meeting the next.  The leaves of all points partition the space,
and in every chart they are made of plaques.

See more: thurston-gt3m-notes p.72
Convention: the leaves are taken as subsets, unions of plaques of all charts of the foliation; the slices are `E × {y}`, the source's horizontal planes `ℝⁿ⁻ᵏ × {y}`. -/
def leaf (F : (horizontal E N).Manifold M) (x : M) : Set M :=
  {y | Relation.EqvGen (InSamePlaque F) x y}

end Topology.Pseudogroup
