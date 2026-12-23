/-
Connected subsets that separate the component of the space in which they lie.
-/
import Mathlib.Topology.Connected.Basic

/-!
# Subsets that separate the component that contains them

A connected surface in a 3-manifold is separating when the part of the 3-manifold in which it lies
falls apart on removing the surface. As elsewhere in the library a surface may be given as a subset
of a topological space, and the definition makes sense for every connected subset.

## Main definition

* `Published3.SeparatesComponent S`: the connected subset `S` separates the component of the space
  that contains it.
-/

namespace Published3

variable {M : Type*} [TopologicalSpace M]

/-- The connected subset `S` of the space `M`, in the source a surface in a 3-manifold,
**separates the component of `M` that contains it**: when `S` is removed from this component, the
rest is no longer connected. Here `S` is nonempty and the component is the one of any of its points.

See more: lackenby-certification-knottedness p.34
Convention: for every connected nonempty subset of a topological space; other components of `M` play no role, so in a disconnected `M` a surface need not be separating. -/
def SeparatesComponent (S : Set M) : Prop :=
  IsConnected S ∧ ∀ x ∈ S, ¬ IsPreconnected (connectedComponent x \ S)

end Published3
