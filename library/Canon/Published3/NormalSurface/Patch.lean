/-
The trace curves and the patches of two surfaces that cross.
-/
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Trace curves and patches

In the geometric picture of the sum of two normal surfaces, the surfaces are put into general
position, so that they cross in curves and arcs, and cut apart along them.

## Main definitions

* `Published3.TraceCurve S₁ S₂`: the curves along which the surfaces `S₁` and `S₂` cross.
* `Published3.Patch S₁ S₂`: the pieces into which these curves cut the two surfaces.
-/

namespace Published3

variable {X : Type*} [TopologicalSpace X]

/-- The **trace curves** of two surfaces `S₁` and `S₂` in a 3-manifold that are in general position:
the components of their intersection, which are simple closed curves and arcs.

See more: lackenby-certification-knottedness p.53
Convention: the two surfaces are any two subsets of a space; that their intersection consists of curves is not asked. -/
def TraceCurve (S₁ S₂ : Set X) : Type _ :=
  ConnectedComponents (S₁ ∩ S₂ : Set X)

/-- The **patches** of two surfaces `S₁` and `S₂` in a 3-manifold that are in general position: the
components that remain of `S₁` and of `S₂` when the trace curves are removed.

See more: lackenby-certification-knottedness p.53
Convention: only the trace curves are removed, not a neighbourhood of them, so that each patch is one of the source's with an open collar added along the trace curves; the two surfaces are any two subsets of a space. -/
def Patch (S₁ S₂ : Set X) : Type _ :=
  ConnectedComponents (S₁ \ S₂ : Set X) ⊕ ConnectedComponents (S₂ \ S₁ : Set X)

end Published3
