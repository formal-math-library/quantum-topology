import Canon.Topology.MappingClassGroup.MeyerCocycle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.UnitInterval

/-!
# Mapping tori

The mapping torus of a homeomorphism.  Atiyah's signature cocycle, the signature of the surface
bundles over the pair of pants, is in `Canon.Topology.MappingClassGroup.SignatureCocycle.Atiyah`.

## Main definitions

* `Homeomorph.MappingTorus f`: the mapping torus of a homeomorphism `f`.
* `MappingClassGroup.LagrangianFilling Y L`: a 3-manifold with boundary `Y` in whose homology the
  classes of `L` die.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

/-- The gluing relation of the mapping torus, relating `(x, 0)` to `(f x, 1)`. -/
def Homeomorph.MappingTorus.Rel {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    (p q : X × unitInterval) : Prop :=
  p.2 = 0 ∧ q.2 = 1 ∧ q.1 = f p.1

/-- The mapping torus `M_f = X × [0, 1] / ((x, 0) ∼ (f x, 1))` of a homeomorphism `f` of `X`: the
quotient space of the product `X × [0, 1]` in which, for every `x`, the point `(x, 0)` is
identified with `(f x, 1)`. For `X` the 2-torus and `f` the linear action of an element of
`SL(2, ℤ)` this is the torus bundle over the circle associated with `f`.

See more: bdsv-modular-categories-bordism p.54
Convention: defined for a homeomorphism of any topological space; the source takes the 2-torus `ℝ² / ℤ²` and the linear action of an element of `SL(2, ℤ)`. -/
abbrev Homeomorph.MappingTorus {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) : Type _ :=
  Quot (Homeomorph.MappingTorus.Rel f)

namespace MappingClassGroup

/-- A compact 3-manifold with boundary `Y` in whose first homology exactly the classes
of `L` die. -/
structure LagrangianFilling (Y : Type) [TopologicalSpace Y] (L : Submodule ℝ (realH1 Y)) where
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 3) carrier]
  [isManifold : IsManifold (𝓡∂ 3) ∞ carrier]
  [compactSpace : CompactSpace carrier]
  [t2Space : T2Space carrier]
  j : C(Y, carrier)
  isClosedEmbedding_j : IsClosedEmbedding j
  range_j : range j = (𝓡∂ 3).boundary carrier
  ker_eq : LinearMap.ker (realH1Map j) = L

variable {Y : Type} [TopologicalSpace Y] {L : Submodule ℝ (realH1 Y)} (M : LagrangianFilling Y L)

instance : TopologicalSpace M.carrier := M.topologicalSpace

instance : CompactSpace M.carrier := M.compactSpace

end MappingClassGroup
