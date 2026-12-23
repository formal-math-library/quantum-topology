import Mathlib.Analysis.Convex.Between
import Mathlib.Data.Real.Basic

/-!
# Polygonal chains

## Main definition

* `Published3.polygonalChain v`: the segments from each vertex `v i` to the next one.
-/

namespace Published3

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- The **polygonal chain** with the vertices `v 0, …, v n`: the union of the segments from each
vertex to the next one.

See more: standard textbooks
Convention: the chain is a set of points, and it may intersect itself; for `n = 0` there is no segment, and the chain is empty. -/
def polygonalChain {n : ℕ} (v : Fin (n + 1) → P) : Set P :=
  ⋃ i : Fin n, affineSegment ℝ (v i.castSucc) (v i.succ)

end Published3
