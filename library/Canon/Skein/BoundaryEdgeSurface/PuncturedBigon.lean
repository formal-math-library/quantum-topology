/-
The punctured bigon: the annulus with two boundary edges on one boundary circle, with its
presenting graph of two corner arcs.
-/
import Canon.Skein.BoundaryEdgeSurface.Punctures
import Mathlib.Topology.Homotopy.Basic

/-!
# The punctured bigon

The punctured bigon `D₁` of Karuo and Korinman is the marked surface `(Σ₀,₂, {a_L, a_R})`: an
annulus with two boundary edges on one of its two boundary circles.  The other boundary circle
carries no boundary edge, so it is an inner puncture, and the two arcs that the boundary edges
leave of the first circle are boundary punctures.

Each boundary edge `a` has a middle point `v_a`.  At a boundary puncture `p`, between the
boundary edge `b` that precedes it along the oriented boundary and the boundary edge `a` that
follows it, the corner arc of `p` is the oriented arc from `v_a` to `v_b` that can be pushed
into the boundary across `p`; like every arc of a marked surface, it meets the boundary only at
its end points.  A presenting graph of a marked surface is an oriented graph embedded in the
surface whose vertices are the middle points of the boundary edges and onto which the surface
retracts by deformation.  The punctured bigon has a presenting graph with two oriented edges `α`
and `β`, where `α` and the reverse of `β` are the corner arcs of its two boundary punctures.

## Main definitions

* `Skein.BoundaryEdgeSurface.IsPuncturedBigon.edgeMidpoint M a`: the middle point of the
  boundary edge `a`.
* `Skein.BoundaryEdgeSurface.IsPuncturedBigon.IsCornerArc M γ`: the oriented arc `γ` is a
  corner arc of the marked surface `M`.
* `Skein.BoundaryEdgeSurface.IsPuncturedBigon M α β`: the marked surface `M` is a punctured
  bigon, and the oriented arcs `α`, `β` are the two edges of its presenting graph.
-/

open Metric
open scoped Manifold ContDiff

namespace Skein.BoundaryEdgeSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {A : Set (Set S)}

/-- The middle point `v_a` of the boundary edge `a` of a marked surface: the value of the
parametrisation of `a` at the middle of the unit interval. -/
noncomputable def IsPuncturedBigon.edgeMidpoint (M : BoundaryEdgeSurface S A) (a : A) : S :=
  M.param a ⟨1 / 2, by norm_num, by norm_num⟩

/-- The map `γ` from the unit interval to the surface is a **corner arc** of the marked surface
`M`.  There are a boundary puncture `P` of `M` and boundary edges `a`, `b` such that `P` lies
between `b` and `a` along the oriented boundary, `b` first: the last point of `b` and the first
point of `a`, for their parametrisations, lie in the closure of `P`.  The arc `γ` runs from the
middle point of `a` to the middle point of `b`, it meets the boundary of the surface only at
these two end points, and it can be isotoped into the boundary across `P`: there is a continuous
family `K (u, ·)` of injective maps with the end points of `γ`, which is `γ` for `u = 0` and,
for `u = 1`, an arc in the union of `a`, `P` and `b`. -/
def IsPuncturedBigon.IsCornerArc (M : BoundaryEdgeSurface S A) (γ : unitInterval → S) :
    Prop :=
  ∃ (a b : A) (P : Set S), P ∈ punctureSets.boundary M ∧
    M.param b 1 ∈ closure P ∧ M.param a 0 ∈ closure P ∧
    γ 0 = IsPuncturedBigon.edgeMidpoint M a ∧ γ 1 = IsPuncturedBigon.edgeMidpoint M b ∧
    (∀ t, γ t ∈ (𝓡∂ 2).boundary S → t = 0 ∨ t = 1) ∧
    ∃ K : unitInterval × unitInterval → S, Continuous K ∧ (∀ t, K (0, t) = γ t) ∧
      (∀ u, K (u, 0) = γ 0 ∧ K (u, 1) = γ 1) ∧ (∀ u, Function.Injective fun t => K (u, t)) ∧
      ∀ t, K (1, t) ∈ (a : Set S) ∪ P ∪ b

/-- The marked surface `M = (S, A)` is a **punctured bigon** `D₁ = (Σ₀,₂, {a_L, a_R})`, and the
maps `α`, `β` from the unit interval to `S` are the two oriented edges of its presenting graph.

* The set `A` consists of exactly two boundary edges.
* The surface `S` is an annulus, and both boundary edges lie on one of its two boundary circles:
  some homeomorphism from `S` onto the closed unit disc of the complex plane without the open
  disc of a radius `r`, `0 < r < 1`, about its centre carries both boundary edges into the unit
  circle.  The other boundary circle carries no boundary edge.
* The arc `α` and the reverse `t ↦ β (1 - t)` of the arc `β` are corner arcs of `M`; each of
  them joins the middle points of the two boundary edges.
* The arcs `α` and `β` are the edges of a presenting graph of `M`: they meet only at their end
  points, and `S` retracts by deformation onto their union, that is, a continuous map from `S`
  into the union is homotopic to the identity by a homotopy that fixes each point of the union.

See more: karuo-korinman-semi-weight p.22
See more: karuo-korinman-semi-weight p.46
See more: karuo-korinman-semi-weight p.22
Convention: a predicate on a marked surface and two arcs, D1 being fixed only up to homeomorphism; the circle with the edges goes to the outer circle of a round annulus; corner arcs join the middle points of the edges and meet the boundary only there; 'retracts' means a deformation retraction. -/
def IsPuncturedBigon (M : BoundaryEdgeSurface S A) (α β : unitInterval → S) : Prop :=
  (∃ aL aR : Set S, aL ≠ aR ∧ A = {aL, aR}) ∧
    (∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ h : S ≃ₜ ↥(closedBall (0 : ℂ) 1 \ ball (0 : ℂ) r),
      ∀ (a : A) (t : unitInterval), ‖(h (M.param a t) : ℂ)‖ = 1) ∧
    IsPuncturedBigon.IsCornerArc M α ∧
    (IsPuncturedBigon.IsCornerArc M fun t => β (unitInterval.symm t)) ∧
    (∀ s t, α s = β t → (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) ∧
    ∃ ρ : C(S, S), (∀ x, ρ x ∈ Set.range α ∪ Set.range β) ∧
      (ContinuousMap.id S).HomotopicRel ρ (Set.range α ∪ Set.range β)

end Skein.BoundaryEdgeSurface
