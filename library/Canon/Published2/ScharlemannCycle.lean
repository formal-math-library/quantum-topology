import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# The face of a Scharlemann cycle

In the theory of Dehn surgery a Scharlemann cycle of the intersection graph of two surfaces bounds a
disc, which runs several times in one direction over a part of the surgery solid torus. Together
with the surface this disc and this part give a punctured lens space.

## Main definitions

* `Published2.ScharlemannCycle.rim`: the unit circle as the boundary of the closed unit disc.
* `Published2.ScharlemannCycle.IsFace S H z D`: the disc `D` is the face of a Scharlemann cycle for
  the surface `S` and the one-handle `H`.
-/

namespace Published2.ScharlemannCycle

open Metric Set

/-- A point of the unit circle as a boundary point of the closed unit disc. -/
def rim (c : Circle) : closedBall (0 : ℂ) 1 :=
  ⟨c, by rw [mem_closedBall_zero_iff, c.norm_coe]⟩

/-- The disc `D` in the manifold `M` is the **face of a Scharlemann cycle** of length `p` for the
surface `S` and the one-handle `H`, the part of a solid torus between two of the meridian discs in
which `S` meets it. The boundary of `D` runs `p` times over the handle, always from the disc
`H (·, 0)` to the disc `H (·, 1)`, along the parallel arcs `H (z k, ·)`: these are the corners of
the cycle. After each of them it returns in `S`, off the two discs: these are its edges. Inside, `D`
meets neither the surface nor the handle.

See more: Gordon and Luecke, Knots are determined by their complements (1989), Section 2
Convention: the corners and the edges have equal lengths on the boundary of the unit disc, which begins with a corner; `M` may be any topological space and `S` any subset; a cycle with one edge is allowed. -/
structure IsFace {M : Type*} [TopologicalSpace M] (S : Set M)
    (H : closedBall (0 : ℂ) 1 × unitInterval → M) {p : ℕ} (z : Fin p → Circle)
    (D : closedBall (0 : ℂ) 1 → M) : Prop where
  /-- The cycle has an edge. -/
  pos : 0 < p
  /-- The handle is embedded. -/
  isEmbedding_handle : Topology.IsEmbedding H
  /-- The handle meets the surface in its two end discs. -/
  handle_mem_iff (w : closedBall (0 : ℂ) 1) (t : unitInterval) : H (w, t) ∈ S ↔ t = 0 ∨ t = 1
  /-- The disc is embedded. -/
  isEmbedding_disc : Topology.IsEmbedding D
  /-- Inside, the disc is off the surface and the handle. -/
  notMem_of_norm_lt (w : closedBall (0 : ℂ) 1) : ‖(w : ℂ)‖ < 1 → D w ∉ S ∪ range H
  /-- The corners. -/
  corner (k : Fin p) (t : unitInterval) :
    D (rim (Circle.exp (Real.pi * (2 * k + t) / p))) = H (rim (z k), t)
  /-- The edges. -/
  edge (k : Fin p) (t : ℝ) : t ∈ Ioo (0 : ℝ) 1 →
    D (rim (Circle.exp (Real.pi * (2 * k + 1 + t) / p))) ∈ S \ range H

end Published2.ScharlemannCycle
