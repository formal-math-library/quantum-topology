/-
Tests for the vertices of the quiver of the punctured disc.
-/
import Canon.QuantumGroup.ClusterRealisation.DiscVertex

/-!
# Tests: the numbers of vertices and of frozen vertices of `D_1`, `D_2`, `D_3`
-/

namespace QuantumGroup.ClusterRealisation.DiscVertex.Sanity

open Cluster

/-- `D_1` has four vertices, `D_2` ten and `D_3` eighteen. -/
theorem card_discVertex :
    Fintype.card (DiscVertex 1) = 4 ∧ Fintype.card (DiscVertex 2) = 10 ∧
      Fintype.card (DiscVertex 3) = 18 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- The frozen vertices, those with `x = 0`, are `2 n`: `n` in the interior of each of the two
boundary segments. -/
theorem card_frozen :
    Fintype.card {a : DiscVertex 1 // a.point.x = 0} = 2 ∧
      Fintype.card {a : DiscVertex 2 // a.point.x = 0} = 4 ∧
      Fintype.card {a : DiscVertex 3 // a.point.x = 0} = 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- A point of either triangle is a vertex exactly when it lies off the side `AC`. -/
theorem vertex_iff {n : ℕ} (s : Bool) (p : TriangleVertex (n + 1)) :
    (∃ a : DiscVertex n, a.side = s ∧ a.point = p) ↔ 0 < p.y :=
  ⟨fun ⟨a, _, h⟩ => h ▸ a.pos, fun h => ⟨⟨s, p, h⟩, rfl, rfl⟩⟩

/-- The central column, the glued sides, has `2 n` vertices, none of them frozen. -/
theorem card_central :
    Fintype.card {a : DiscVertex 1 // a.point.z = 0} = 2 ∧
      Fintype.card {a : DiscVertex 2 // a.point.z = 0} = 4 ∧
      Fintype.card {a : DiscVertex 3 // a.point.z = 0} = 6 ∧
      ∀ a : DiscVertex 3, a.point.z = 0 → a.point.x ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Half the vertices lie in each of the two triangles. -/
theorem card_side :
    Fintype.card {a : DiscVertex 3 // a.side = false} = 9 ∧
      Fintype.card {a : DiscVertex 3 // a.side = true} = 9 := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

end QuantumGroup.ClusterRealisation.DiscVertex.Sanity
