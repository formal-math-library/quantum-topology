import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Closed manifolds

Closed smooth manifolds without orientations.

## Main definitions

* `Canon.ClosedManifold d`, with `empty` and `disjointUnion`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon

/-- A closed smooth `d`-manifold: compact, Hausdorff, without boundary, possibly empty.


-/
structure ClosedManifold (d : ℕ) : Type 1 where
  /-- The underlying type. -/
  carrier : Type
  /-- The topology. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- The atlas of charts into Euclidean space. -/
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin d)) carrier]
  /-- The atlas is smooth. -/
  [isManifold : IsManifold (𝓡 d) ∞ carrier]
  /-- The manifold is Hausdorff. -/
  [t2Space : T2Space carrier]
  /-- The manifold is compact. -/
  [compactSpace : CompactSpace carrier]

namespace ClosedManifold

variable {d : ℕ}

instance (X : ClosedManifold d) : TopologicalSpace X.carrier := X.topologicalSpace

instance (X : ClosedManifold d) : ChartedSpace (EuclideanSpace ℝ (Fin d)) X.carrier :=
  X.chartedSpace

instance (X : ClosedManifold d) : IsManifold (𝓡 d) ∞ X.carrier := X.isManifold

instance (X : ClosedManifold d) : T2Space X.carrier := X.t2Space

instance (X : ClosedManifold d) : CompactSpace X.carrier := X.compactSpace

variable (d) in
/-- The empty closed manifold. -/
def empty : ClosedManifold d :=
  letI : TopologicalSpace Empty := ⊥
  letI : ChartedSpace (EuclideanSpace ℝ (Fin d)) Empty := ChartedSpace.empty _ Empty
  haveI : IsManifold (𝓡 d) ∞ Empty := { compatible := fun he _ => False.elim he }
  { carrier := Empty }

instance : IsEmpty (empty d).carrier := Empty.instIsEmpty

/-- The disjoint union of two closed manifolds. -/
@[reducible]
def disjointUnion (X Y : ClosedManifold d) : ClosedManifold d where
  carrier := X.carrier ⊕ Y.carrier

/-- The space `X × [0, ∞)` of collars of `X`. -/
abbrev Collar (X : ClosedManifold d) : Type := X.carrier × EuclideanHalfSpace 1

end ClosedManifold

end Canon
