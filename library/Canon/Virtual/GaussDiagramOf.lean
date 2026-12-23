/-
The Gauss diagram of a link projection: of a regular link in a thickened surface, and of a plane
diagram.
-/
import Canon.GaussDiagram.Basic
import Canon.Virtual.SurfaceLink
import Canon.Diagram.Plane
import Mathlib.LinearAlgebra.Orientation

/-!
# The Gauss diagram of a projection

A generic projection of a link has finitely many crossings.  Its Gauss diagram has one circle for
each component of the link and one arrow for each crossing; the arrow joins the two points of the
circles that are mapped to the crossing, it points from the upper branch to the lower branch, and
it carries the sign of the crossing.  The Gauss diagram is a combinatorial object: a circle keeps
only the cyclic order of the arrow ends on it, and the arrows are numbered arbitrarily.  For this
reason `G` *is a Gauss diagram of* a projection is a relation; two Gauss diagrams of one
projection differ by a renumbering of the arrows.

## Main definitions

* `Virtual.SurfaceLink.HasGaussDiagram`: `G` is a Gauss diagram of the regular projection of a
  link in a thickened oriented surface.
* `Diagram.PlaneDiagram.HasGaussDiagram`: `G` is a Gauss diagram of a plane diagram.
-/

open scoped Manifold

noncomputable section

namespace Virtual

/-- The Gauss diagram `G` on `n` circles records the crossings `cross`, with the signs `pos`.

The `i`-th circle is the real line modulo `2π`.  The relation `cross i s j t` says that the point
`s` of the `i`-th circle and the point `t` of the `j`-th circle lie over one crossing, the first on
the upper branch and the second on the lower branch, and `pos i s j t` says that this crossing is
positive.  Then `G` records these data if its arrow ends can be placed at parameters `θ e` in
`[0, 2π)` so that: the cyclic word of each circle of `G` lists the ends on that circle in the
order of increasing parameter; each arrow of `G` joins the two points of a crossing, from the
upper point (its tail) to the lower point (its head), and its sign is `1` exactly if the crossing
is positive; and every crossing is the crossing of some arrow. -/
def IsGaussDiagramOfCrossings {n : ℕ} :
    (Fin n → ℝ → Fin n → ℝ → Prop) → (Fin n → ℝ → Fin n → ℝ → Prop) → GaussDiagramB n → Prop :=
  fun cross pos G =>
  ∃ (ends : Fin n → List (Fin G.arrows × Bool)) (θ : Fin G.arrows × Bool → ℝ),
    (∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool))) ∧
      (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
      (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
      (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
        cross i (θ (a, false)) j (θ (a, true)) ∧
          (G.sign a = 1 ↔ pos i (θ (a, false)) j (θ (a, true)))) ∧
      ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi → cross i s j t →
        ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t

/-- The ordered pair of vectors `(u, v)` is positive for the orientation `o` of a real vector
space: some alternating form of top degree that represents `o` is positive on `(u, v)`.  It is
meant for spaces of dimension two, where it says that `(u, v)` is a positively oriented basis. -/
def IsPositivePair {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (o : Orientation ℝ V (Fin d)) (u v : V) : Prop :=
  ∃ (ω : V [⋀^Fin d]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
    o = rayOfNeZero ℝ ω hω ∧ 0 < ω fun k => if (k : ℕ) = 0 then u else v

/-- `G` is a Gauss diagram of the link `P` in a thickened oriented surface: the projection of the
link to the surface is regular, and `G` records its crossings.  The circles of `G` are the
parametrizing circles of the components of the link.  Two points of the link over the same point
of the surface form a crossing; the arrow of the crossing points from the higher of the two points
to the lower one, and its sign is `1` if the tangent vector of the projection at the higher point
followed by the tangent vector at the lower point is a positively oriented basis of the tangent
plane of the surface, and `-1` otherwise.

See more: cdm-vassiliev-book p.34
See more: kuperberg-what-is-a-virtual-link p.1
Convention: a crossing is positive (right-handed) when the direction of the upper branch followed by the direction of the lower branch is a positive frame of the oriented surface; the numbering of the arrows of `G` is arbitrary, so `G` is determined up to renumbering. -/
def SurfaceLink.HasGaussDiagram (P : SurfaceLink) (G : GaussDiagramB P.n) : Prop :=
  P.IsRegular ∧
    IsGaussDiagramOfCrossings
      (fun i s j t => P.proj i s = P.proj j t ∧ P.height j t < P.height i s)
      (fun i s j t =>
        IsPositivePair (P.orientation.toFun (P.proj i s)) (P.tangent i s) (P.tangent j t))
      G

end Virtual

/-- `G` is a Gauss diagram of the plane diagram `D`: it records the crossings of `D`.  The circles
of `G` are the parametrizing circles of the components of `D`; the arrow of a crossing points from
the parameter of the overcrossing branch to the parameter of the undercrossing branch, and its
sign is the local writhe of the crossing.

See more: cdm-vassiliev-book p.34
Convention: the numbering of the arrows of `G` is arbitrary, so `G` is determined up to renumbering. -/
def Diagram.PlaneDiagram.HasGaussDiagram {n : ℕ} (D : Diagram.PlaneDiagram n)
    (G : GaussDiagramB n) : Prop :=
  Virtual.IsGaussDiagramOfCrossings
    (fun i s j t => D i s = D j t ∧ D.IsOver i s ∧ ¬ D.IsOver j t)
    (fun i s _ _ => D.localWrithe (D i s) = 1)
    G
