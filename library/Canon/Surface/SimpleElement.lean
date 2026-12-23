/-
Simple elements of the fundamental group: classes of simple closed curves.
-/
import Canon.FundamentalGroup.FreeLoop
import Mathlib.Topology.Homotopy.Basic

/-!
# Simple elements of the fundamental group

An element of the fundamental group `π₁(X, x₀)` is *simple* when it is not the identity and is
freely homotopic to a simple closed curve.  Here a closed curve is a continuous map
`C(Circle, X)`, a free homotopy of closed curves is a homotopy of such maps, with no condition on
base points, and a simple closed curve is a closed curve that is a topological embedding.  A loop
`p` based at `x₀` is the closed curve `ℓ` with `p t = ℓ (exp (2πit))`.

The notion is stated for an arbitrary topological space; the intended spaces are surfaces.

## Main definition

* `Surface.IsSimpleElement g`: the element `g` of `π₁(X, x₀)` is non-trivial and is the class of
  a loop that is freely homotopic to an embedded circle.
-/

open Topology

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- An element `g` of the fundamental group `π₁(X, x₀)` is *simple* if `g ≠ 1` and `g` is freely
homotopic to a simple closed curve: `g` is the class of a loop `p` based at `x₀` which, seen as
the closed curve `ℓ : C(Circle, X)` with `p t = ℓ (exp (2πit))`, is homotopic to a topological
embedding `γ` of the circle into `X`.

The homotopy from `ℓ` to `γ` is free: it need not fix a base point, and the simple closed curve
`γ` need not pass through `x₀`.

See more: marche-santharoubane-asymptotics p.4 -/
def IsSimpleElement {x₀ : X} (g : FundamentalGroup X x₀) : Prop :=
  g ≠ 1 ∧ ∃ (p : Path x₀ x₀) (ℓ γ : C(Circle, X)),
    g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) ∧
      (∀ t, p t = FundamentalGroup.circleLoop ℓ t) ∧ ℓ.Homotopic γ ∧ IsEmbedding γ

end Surface
