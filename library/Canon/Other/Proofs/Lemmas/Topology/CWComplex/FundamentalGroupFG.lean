import Canon.Other.Proofs.Lemmas.Topology.CWComplex.LocallyPathConnected
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.SemilocallySimplyConnected
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# The fundamental group of a finite CW complex is finitely generated

A finite CW complex is compact, locally path connected and semilocally simply connected, so it is
covered by finitely many path connected open sets whose paths are determined up to homotopy by
their ends.
-/

noncomputable section

open Set Topology

namespace Canon

/-- The fundamental group of a path connected finite CW complex is finitely generated. -/
theorem fundamentalGroup_fg_of_finite_cwComplex (X : Type) [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)] [PathConnectedSpace X]
    (x : X) : Group.FG (FundamentalGroup X x) := by
  have := locallyPathConnectedSpace_of_finite X
  have : CompactSpace X := by
    have : Finite (Σ n, RelCWComplex.cell (univ : Set X) n) :=
      RelCWComplex.finite_iff_finite_cells.mp ‹_›
    have := fun a : Σ n, RelCWComplex.cell (univ : Set X) n =>
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Fin a.1 → ℝ) 1)
    exact (isQuotientMap_characteristicMaps X).surjective.compactSpace
      (isQuotientMap_characteristicMaps X).continuous
  refine fundamentalGroup_fg_of_forall_homotopic (fun y O hO => ?_) isCompact_univ
    (ContinuousMap.id X) (subset_univ _) (.refl _)
  obtain ⟨W, hW, hyW, hW1⟩ := exists_isOpen_forall_path_homotopic y
  obtain ⟨U, hU, hyU⟩ : ∃ U ⊆ W ∩ O, IsOpen U ∧ y ∈ U ∧ IsPathConnected U := by
    refine ⟨pathComponentIn (interior (W ∩ O)) y, pathComponentIn_subset.trans interior_subset,
      isOpen_interior.pathComponentIn y, mem_pathComponentIn_self ?_,
      isPathConnected_pathComponentIn ?_⟩ <;>
    exact mem_interior_iff_mem_nhds.2 (Filter.inter_mem (hW.mem_nhds hyW) hO)
  exact ⟨U, hU.trans inter_subset_right, hyU.1, hyU.2.1, hyU.2.2,
    fun p q hp hq => hW1 p q (hp.trans (hU.trans inter_subset_left))
      (hq.trans (hU.trans inter_subset_left))⟩

end Canon

end
