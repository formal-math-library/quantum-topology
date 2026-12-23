import Canon.CombinatorialMap.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Pi

/-!
# The chain complex of a combinatorial map

A combinatorial map is a cell decomposition of a closed oriented surface by a graph and its faces.
Its chains in the dimensions `0`, `1` and `2` with coefficients in a ring `R` are the functions on
the vertices, the functions on the directed edges that change sign with the direction, and the
functions on the faces. The boundary of an edge is its head minus its tail, and the boundary of a
face is the sum of the edges around it, run through with the face on the left.

For the graph alone, this is the chain complex of algebraic graph theory: the chains of edges, the
incidence map to the chains of vertices, its kernel, the cycle space or space of circulations, and
its transpose, whose image is the cut space. An edge with a direction is given by the dart at
which it starts.

## Main definitions

* `Published3.CombinatorialMap.edgeChains`: the chains of edges `C₁(M; R)`.
* `Published3.CombinatorialMap.boundary`: the boundary map from `C₁(M; R)` to the functions on the
  vertices.
* `Published3.CombinatorialMap.coboundary`: the coboundary of a function on the vertices.
* `Published3.CombinatorialMap.cycleSpace`: the cycle space of the graph of the map.
* `Published3.CombinatorialMap.faceBoundary`: the boundary map from the functions on the faces to
  `C₁(M; R)`.
-/

namespace Published3

namespace CombinatorialMap

variable (R : Type*) [CommRing R] {D V E F : Type*}

/-- The module `C₁(M; R)` of the chains of edges, or 1-chains, of a combinatorial map `M` with
coefficients in `R`. A chain gives a coefficient to every edge with a direction, and the opposite
coefficient to the edge with the opposite direction. The edge that leaves the vertex of the dart
`d` along `d` is recorded by `d` and the reversed edge by `M.flip d`, so a chain is a function `c`
on the darts with `c (M.flip d) = -c d`.

See more: standard textbooks -/
def edgeChains [Finite D] (M : CombinatorialMapB D V E F) : Submodule R (D → R) where
  carrier := {c | ∀ d, c (M.flip d) = -c d}
  add_mem' {a b} ha hb d := by
    rw [Pi.add_apply, Pi.add_apply, ha d, hb d, neg_add]
  zero_mem' _ := neg_zero.symm
  smul_mem' r c hc d := by
    rw [Pi.smul_apply, Pi.smul_apply, hc d, smul_neg]

/-- The boundary map `∂ : C₁(M; R) → C₀(M; R)` from the chains of edges of a combinatorial map to
the functions on its vertices, also called the incidence map of the graph: the boundary of an edge
is the vertex at which it ends minus the vertex at which it starts. So the value of `∂ c` at `v` is
the sum of the coefficients of the edges directed towards `v`, over all ends of edges at `v`.

See more: standard textbooks -/
def boundary [Fintype D] [DecidableEq V] (M : CombinatorialMapB D V E F) :
    edgeChains R M →ₗ[R] V → R where
  toFun c v := ∑ d with M.vert d = v, c.1 (M.flip d)
  map_add' _ _ := funext fun _ => Finset.sum_add_distrib
  map_smul' _ _ := funext fun _ => (Finset.mul_sum ..).symm

/-- The coboundary map of the graph of a combinatorial map: a function `f` on the vertices goes to
the chain of edges whose value at an edge is the value of `f` at the vertex where the edge ends
minus its value at the vertex where the edge starts. For the dual map, `M.dual`, it sends a function
on the faces of `M` to its differences across the edges of `M`: at the dart `d`, the value on the
right of `d` minus the value on the left.

See more: standard textbooks -/
def coboundary [Finite D] (M : CombinatorialMapB D V E F) : (V → R) →ₗ[R] edgeChains R M :=
  (LinearMap.funLeft R R (M.vert ∘ M.flip) - LinearMap.funLeft R R M.vert).codRestrict _
    fun f d => by simp [LinearMap.funLeft_apply, M.flip_flip]

/-- The cycle space of the graph of a combinatorial map with coefficients in `R`: the chains of
edges with boundary zero. These are the circulations, the flows on the edges for which, at every
vertex, as much arrives as leaves.

See more: standard textbooks -/
def cycleSpace [Fintype D] [DecidableEq V] (M : CombinatorialMapB D V E F) :
    Submodule R (edgeChains R M) :=
  LinearMap.ker (boundary R M)

/-- The boundary map `∂ : C₂(M; R) → C₁(M; R)` from the functions on the faces of a combinatorial
map to the chains of edges: the boundary of a face is the sum of the edges on the walk around it
that keeps the face on the left. So the value of `∂ z` at a dart `d` is the value of `z` at the face
on the left of `d` minus its value at the face on the right.

See more: standard textbooks -/
def faceBoundary [Finite D] (M : CombinatorialMapB D V E F) : (F → R) →ₗ[R] edgeChains R M :=
  (LinearMap.funLeft R R M.face - LinearMap.funLeft R R (M.face ∘ M.flip)).codRestrict _
    fun z d => by simp [LinearMap.funLeft_apply, M.flip_flip]

end CombinatorialMap

end Published3
