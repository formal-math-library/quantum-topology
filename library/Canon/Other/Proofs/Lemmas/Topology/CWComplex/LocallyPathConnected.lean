import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# A finite CW complex is locally path connected

It is a quotient of the disjoint union of its closed cells.
-/

noncomputable section

namespace Canon

open Topology Metric

variable (X : Type*) [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  [RelCWComplex.Finite (Set.univ : Set X)]

/-- The disjoint union of the closed cells, mapped onto the complex by the characteristic maps, is
a quotient map. -/
theorem isQuotientMap_characteristicMaps :
    IsQuotientMap fun p : Σ a : Σ n, RelCWComplex.cell (Set.univ : Set X) n,
        closedBall (0 : Fin a.1 → ℝ) 1 => RelCWComplex.map p.1.1 p.1.2 p.2.1 := by
  have : Finite (Σ n, RelCWComplex.cell (Set.univ : Set X) n) :=
    RelCWComplex.finite_iff_finite_cells.mp ‹_›
  have : ∀ a : Σ n, RelCWComplex.cell (Set.univ : Set X) n,
      CompactSpace (closedBall (0 : Fin a.1 → ℝ) 1) := fun a =>
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hc : Continuous fun p : Σ a : Σ n, RelCWComplex.cell (Set.univ : Set X) n,
      closedBall (0 : Fin a.1 → ℝ) 1 => RelCWComplex.map p.1.1 p.1.2 p.2.1 :=
    continuous_sigma fun a => (RelCWComplex.continuousOn a.1 a.2).domRestrict
  refine hc.isClosedMap.isQuotientMap hc fun y => ?_
  have hy : y ∈ (Set.univ : Set X) := Set.mem_univ y
  rw [← CWComplex.union (C := (Set.univ : Set X))] at hy
  simp only [Set.mem_iUnion] at hy
  obtain ⟨n, a, v, hv, rfl⟩ := hy
  exact ⟨⟨⟨n, a⟩, ⟨v, hv⟩⟩, rfl⟩

/-- A finite CW complex is locally path connected. -/
theorem locallyPathConnectedSpace_of_finite : LocallyPathConnectedSpace X :=
  have : ∀ a : Σ n, RelCWComplex.cell (Set.univ : Set X) n,
      LocallyPathConnectedSpace (closedBall (0 : Fin a.1 → ℝ) 1) := fun _ =>
    (convex_closedBall _ _).locallyPathConnectedSpace
  (isQuotientMap_characteristicMaps X).locallyPathConnectedSpace

end Canon

end
