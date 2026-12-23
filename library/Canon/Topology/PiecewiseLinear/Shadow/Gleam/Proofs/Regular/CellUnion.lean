/-
Adding a ball to a polyhedron along a disc of its boundary.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Absorb
import Canon.Topology.PiecewiseLinear.Spine

/-!
# Adding a ball along a disc of the boundary

The union of a polyhedron with a ball that it meets in a disc of the boundary of each is a cell
exactly when the polyhedron is.

## Main results

* `HandleCalculus.exists_isPLCell_union_iff`: adding a ball along a disc of the boundary.
-/

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A polyhedron is a cell exactly when its union with a ball along a disc of its boundary is. -/
theorem exists_isPLCell_union_iff {m : ℕ} {X W A A' R : Set E} (hX : IsCompactPolyhedron X)
    (hW : IsPLCell (m + 1) W (A ∪ A')) (hA : IsPLCell m A R) (hA' : IsPLCell m A' R)
    (hAA' : A ∩ A' = R) (hXW : X ∩ W = A) (hAX : A ⊆ plBoundary (m + 2) X) :
    (∃ B, IsPLCell (m + 1) X B) ↔ ∃ B, IsPLCell (m + 1) (X ∪ W) B := by
  obtain ⟨K, hK, rfl⟩ := hX
  obtain ⟨g, G, hg, hG, -, -, -, -, -⟩ :=
    exists_absorb hK hW hA hA' hAA' hXW hAX isOpen_univ (subset_univ A)
  exact ⟨fun ⟨B, hB⟩ ↦ ⟨_, hB.image hG⟩, fun ⟨B, hB⟩ ↦ ⟨_, hB.image hg⟩⟩

end HandleCalculus
