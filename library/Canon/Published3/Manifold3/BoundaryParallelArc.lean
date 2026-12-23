import Mathlib.Analysis.Complex.Basic

/-!
# Boundary-parallel arcs

An arc in a handlebody is boundary-parallel if it can be pushed into the boundary surface across an
embedded disc. The arcs of a knot in the two handlebodies of a Heegaard splitting are of this kind
when the knot is given by a Heegaard diagram with basepoints, and then the arcs on the surface also
miss the attaching circles of the handlebody.

## Main definitions

* `Published3.IsBoundaryParallelArc H S C a`: the arc `a` in the handlebody `H` is parallel to an
  arc of the boundary surface `S` that misses `C`.
-/

namespace Published3

open Set Topology

/-- The subset `a` of `H`, a handlebody with boundary surface `S` or a surface with boundary circles
`S`, is a **boundary-parallel arc**, parallel to an arc of `S` that misses the set `C`: there is an
embedded disc `D` in `H` whose boundary circle consists of `a` and of an arc of `S` that misses `C`,
and the disc meets `S` only in that second arc. So `a` is an arc with its two ends on `S` that is
otherwise off `S`, and it can be pushed across `D` into `S` without passing through `C`. For a
Heegaard splitting `(H₁, H₂)` take `H = H₁` and `S = H₁ ∩ H₂`; for `C = ∅` the arc is
boundary-parallel in the usual sense.

See more: standard textbooks
Convention: the disc is the unit disc with the lower half of the circle sent to `a` and the upper half to the surface, and its embedding is topological. -/
def IsBoundaryParallelArc {M : Type*} [TopologicalSpace M] (H S C a : Set M) : Prop :=
  ∃ D : Metric.closedBall (0 : ℂ) 1 → M, IsEmbedding D ∧ range D ⊆ H ∧
    (∀ x, D x ∈ S ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧ Disjoint (range D ∩ S) C ∧
    D '' {x | ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0} = a

end Published3
