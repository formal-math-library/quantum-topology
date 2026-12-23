/-
The lower handlebody of a gradient-like field.
-/
import Canon.Published2.Morse.Graph
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The lower handlebody of a gradient-like field

A Morse function on a closed three-manifold, with a gradient-like field that has no trajectory from
a critical point of index at least two to one of index at most one, splits the manifold into two
handlebodies around the graphs of the two kinds of critical points. The complement of the upper graph
is the interior of the lower handlebody, thickened along the trajectories as far as they go.

## Main definition

* `Published2.Morse.lowerHandlebody f ξ`: this complement.
-/

open scoped Manifold

namespace Published2.Morse

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The **open lower handlebody** of the function `f` and its gradient-like field `ξ` on a closed
three-manifold: the complement of the graph `Γ₂₃` of the trajectories that come from the critical
points of index at least two. So it consists of the trajectories that come from the critical points of
index at most one, and a surface that separates the two kinds of critical points cuts it into the
closed lower handlebody and a collar of the surface.

See more: standard notion (Ozsváth, Szabó, Holomorphic disks and topological invariants for closed
three-manifolds, arXiv:math/0101206; Laudenbach, A proof of Reidemeister-Singer's theorem by Cerf's
methods, arXiv:1202.1130, Section 1)
Convention: the function and the field may be any; it is a handlebody if no trajectory goes from a critical point of index at least two to one of index at most one. -/
def lowerHandlebody (f : M → ℝ) (ξ : ∀ x : M, TangentSpace (𝓡 3) x) : Set M :=
  (upperGraph f ξ 2)ᶜ

end Published2.Morse
