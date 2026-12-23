import Canon.Knot.Basic
import Canon.Topology.Knot.BranchedCover.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Topology.Homotopy.Lifting

/-!
# Meridians and simple branched coverings

A branched covering of the 3-sphere over a link is simple when every meridian of the link acts
on the fibre over its base point as a transposition.

## Main definitions

* `IsMeridianAt B g`: `g` is the class of the boundary of a small disc meeting `B` transversally
  in one point, carried to the base point along a path off `B`.
* `IsSimpleBranchedCovering L p`: the branched covering `p` over the smooth link `L` sends
  meridians to transpositions.
-/

open Set Topology
open scoped Manifold

noncomputable section

/-- An element `g` of the fundamental group of the complement of `B`, at any base point, is a
**meridian** of `B`: some open subset of the space is a copy of `ℂ × ℝ` in which `B` is the axis
`z = 0`, and `g` is the class of the loop `s ↦ (exp (2 π i s), 0)` around that axis, carried to
the base point along a path of the complement.

This loop bounds the small disc `‖z‖ ≤ 1`, `t = 0`, which meets `B` transversally in one point.
Conjugates and inverses of meridians are meridians.

See more: ghmjehdm-three-manifolds-as p.3
See more: purcell-hyperbolic-knot-theory p.239
See more: izmestiev-joswig-branched-coverings-triangulations p.22
Convention: a meridian is taken up to sense, at any base point; transversality is that of a topological flat chart of the pair. -/
def IsMeridianAt {X : Type*} [TopologicalSpace X] (B : Set X) {x : ↥Bᶜ}
    (g : FundamentalGroup ↥Bᶜ x) : Prop :=
  ∃ (e : OpenPartialHomeomorph X (ℂ × ℝ)) (y : ↥Bᶜ) (m : Path y y) (γ : Path y x),
    e.target = univ ∧ (∀ z ∈ e.source, z ∈ B ↔ (e z).1 = 0) ∧
      (∀ s : unitInterval, (m s : X) =
        e.symm (Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I), 0)) ∧
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) = g

open Classical in
/-- The map `p : M → S³` is a **simple branched covering** over the smooth link `L`: it is a
branched covering over the image of `L`, and the monodromy of each meridian of `L` on the fibre
over its base point is a transposition.

See more: ghmjehdm-three-manifolds-as p.3
Convention: the link is smooth, so that it is tame and has meridians about each of its points; the number of sheets is not fixed. -/
structure IsSimpleBranchedCovering {M : Type*} [TopologicalSpace M] {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop
    extends IsBranchedCoveringOverLink L.carrier p where
  /-- Every meridian acts on the fibre over its base point as a transposition. -/
  isSwap : ∀ (x : ↥L.carrierᶜ) (g : FundamentalGroup ↥L.carrierᶜ x), IsMeridianAt L.carrier g →
    (isCoveringMapOn.isCoveringMap_restrictPreimage.monodromyPerm x g).IsSwap
