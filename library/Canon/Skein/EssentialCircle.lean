import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.UnitInterval

/-!
# Essential circles

In a surface `S` with a set `V` of distinguished points, Hatcher builds complexes of curve
systems from arcs and circles which are essential: a circle counts when it stays away from the
boundary and from `V` and when it does not split off a piece too simple to matter.

## Main definition

* `Skein.IsEssentialCircle V C`: the set `C` is an essential circle in `(S, V)`.
-/

open scoped Manifold ContDiff

namespace Skein

/-- An **essential circle** in `(S, V)`: a subspace `C` of the surface `S` homeomorphic to the
circle, which meets neither the boundary of `S` nor `V`, and which is not inessential in one of
the following two ways. The complement of `C` has exactly two connected components, and the
closure in `S` of one of them

* is a closed disc and holds at most one point of `V`, or
* is an annulus and holds no point of `V`.

Such a closure is the component together with `C`, which is one of the two pieces into which `S`
is cut along `C`. A circle with connected complement is thus always essential.

See more: hatcher-1991-triangulations p.1
See more: hatcher-1991-triangulations p.1
Convention: the surface is a Hausdorff, second countable smooth manifold modelled on the closed half-plane, and compactness, connectedness and that `V` be finite and not empty are not asked; the circle is a topologically embedded one. -/
def IsEssentialCircle {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] (V C : Set F) : Prop :=
  Nonempty (C ≃ₜ Circle) ∧ Disjoint C ((𝓡∂ 2).boundary F ∪ V) ∧
    ¬ (Nat.card (ConnectedComponents ↥(Cᶜ : Set F)) = 2 ∧ ∃ x ∉ C,
      (Nonempty (closure (connectedComponentIn Cᶜ x) ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧
          (closure (connectedComponentIn Cᶜ x) ∩ V).Subsingleton) ∨
        (Nonempty (closure (connectedComponentIn Cᶜ x) ≃ₜ Circle × unitInterval) ∧
          Disjoint (closure (connectedComponentIn Cᶜ x)) V))

end Skein
