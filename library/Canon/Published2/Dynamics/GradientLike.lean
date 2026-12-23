import Mathlib.Dynamics.Flow
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Gradient-like flows and stable sets

For a continuous flow on a topological space: its rest points, the stable and the unstable set of a
set of points, strict Lyapunov functions, and the flows that have one.
-/

open Filter Topology

namespace Published2.Dynamics

variable {X : Type*} [TopologicalSpace X]

/-- The *rest points* of a flow are the points whose orbit is constant.

See more: standard textbooks -/
def restPoints (φ : Flow ℝ X) : Set X := {x | ∀ t, φ t x = x}

/-- The *stable set* of a set `K`, also called its basin, consists of the points whose orbit
converges to some point of `K` as time goes to `+∞`. For a critical locus of a function and the flow
of its negative gradient this is the ascending manifold.

See more: watanabe-smale-conjecture-disproof p.17, nadler-zaslow-constructible-fukaya p.19 -/
def stableSet (φ : Flow ℝ X) (K : Set X) : Set X := {x | ∃ p ∈ K, Tendsto (φ · x) atTop (𝓝 p)}

/-- The *unstable set* of a set `K` consists of the points whose orbit converges to some point of
`K` as time goes to `-∞`. For a critical locus of a function and the flow of its negative gradient
this is the descending manifold.

See more: watanabe-smale-conjecture-disproof p.17, nadler-zaslow-constructible-fukaya p.19 -/
def unstableSet (φ : Flow ℝ X) (K : Set X) : Set X := {x | ∃ p ∈ K, Tendsto (φ · x) atBot (𝓝 p)}

/-- A *strict Lyapunov function* of a flow is a continuous real function on the phase space that
strictly decreases along every orbit that is not constant.

See more: standard textbooks
Convention: the function decreases, and does not increase, as time goes on. -/
structure IsStrictLyapunov (φ : Flow ℝ X) (f : X → ℝ) : Prop where
  continuous : Continuous f
  strictAnti : ∀ x ∉ restPoints φ, StrictAnti fun t ↦ f (φ t x)

/-- A flow is *gradient-like* if it has a strict Lyapunov function.

Original citation: Conley, Isolated invariant sets and the Morse index.
See more: Farber, Kappeler, Latschev and Zehnder, Lyapunov 1-forms for flows, arXiv:math/0210473,
Section 1, gradient-like flows. -/
def IsGradientLike (φ : Flow ℝ X) : Prop := ∃ f, IsStrictLyapunov φ f

end Published2.Dynamics
