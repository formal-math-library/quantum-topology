import Canon.Published3.Geometry.PolygonalChain
import Mathlib.Geometry.Polygon.Basic

/-!
# Tests of polygonal chains

The boundary of a polygon is a polygonal chain that returns to its first vertex.
-/

namespace Published3

open Set Polygon

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P] {n : ℕ}

/-- Value. The polygonal chain with three vertices has two segments. -/
theorem polygonalChain_three (a b c : P) :
    polygonalChain ![a, b, c] = affineSegment ℝ a b ∪ affineSegment ℝ b c := by
  ext x
  simp [polygonalChain, Fin.exists_fin_two]

/-- Property. The boundary of a polygon is the polygonal chain that runs through its vertices and
returns to the first one. -/
theorem boundary_eq_polygonalChain [NeZero n] (p : Polygon P n) :
    p.boundary ℝ = polygonalChain (Fin.snoc p.vertices (p 0) : Fin (n + 1) → P) := by
  refine iUnion_congr fun i => ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [edgeSet, Fin.snoc_castSucc, finRotate_apply]
  congr 1
  induction i using Fin.lastCases with
  | last => rw [Fin.succ_last, Fin.snoc_last, Fin.last_add_one]
  | cast i => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.coeSucc_eq_succ]

end Published3
