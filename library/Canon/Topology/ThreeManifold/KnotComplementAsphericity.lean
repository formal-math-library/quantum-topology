/-
Aspherical knot complements.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Aspherical knot complements

A knot in the 3-sphere has aspherical complement when the open complement of its image is an
Eilenberg–MacLane space of type `K(π, 1)`: a path-connected space all of whose homotopy groups
above the fundamental group are trivial.

The circle is Mathlib's `Circle`, the unit circle of `ℂ`, and the 3-sphere is the unit sphere of
`EuclideanSpace ℝ (Fin 4)`.

## Main definitions

* `IsAsphericalKnotComplement f`: the complement of the image of `f : S¹ → S³` is path-connected
  and its homotopy groups `π_n` are trivial for `n ≥ 2`.
-/

open scoped Topology

/-- The map `f` from the circle to the 3-sphere, the unit sphere of `ℝ⁴`, has aspherical
complement: the complement `S³ ∖ f(S¹)` of its image, with the subspace topology, is
path-connected, and at every base point its homotopy groups `π_n` are trivial for all `n ≥ 2`.

See more: standard textbooks
Convention: the predicate is stated for every map of the circle into the 3-sphere and involves only the complement of its image; the knots of the source are the continuous embeddings that have a tubular neighbourhood. -/
def IsAsphericalKnotComplement
    (f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop :=
  PathConnectedSpace ↥(Set.range f)ᶜ ∧
    ∀ x : ↥(Set.range f)ᶜ, ∀ n ≥ 2, Subsingleton (π_ n ↥(Set.range f)ᶜ x)
