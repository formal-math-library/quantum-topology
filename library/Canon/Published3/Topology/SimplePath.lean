/-
Simple paths.
-/
import Mathlib.Topology.UnitInterval

/-!
# Simple paths

A path that does not meet itself is an arc.  A path may also close up, and then it is a simple
closed curve when it does not meet itself otherwise.  The two kinds together are the simple paths,
such as the edges and the loops of an embedded graph.

## Main definition

* `Published3.IsSimplePath γ`: the path `γ` is simple.
-/

open scoped unitInterval

namespace Published3

/-- The path `γ : [0, 1] → X` is **simple**: it does not meet itself, except that its two ends may
coincide.  So `γ` is an arc if its ends are different points, and a simple closed curve, or loop, if
they are the same.

See more: standard textbooks -/
def IsSimplePath {X : Type*} [TopologicalSpace X] (γ : C(I, X)) : Prop :=
  ∀ s t : I, s < t → γ s = γ t → s = 0 ∧ t = 1

end Published3
