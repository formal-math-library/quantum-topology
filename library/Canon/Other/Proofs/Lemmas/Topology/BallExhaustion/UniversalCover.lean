import Canon.Other.Proofs.Lemmas.Manifold.PullbackManifold
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.MonotoneUnion
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover
import Canon.Other.Proofs.Manifold.Aspherical
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Universal covers by Euclidean space

A connected manifold whose universal covers are exhausted by balls over each compact set, as
happens for the interior of a manifold that splits along a hierarchy, is covered by Euclidean
space.

## Main results

* `Canon.exists_isUniversalCover_of_forall_isBallExhausted`
-/

noncomputable section

open Set Topology
open scoped Manifold

namespace Canon

/-- If every compact set of a connected `n`-manifold lies in a set whose preimage in each
universal cover is exhausted by `n`-balls, then the manifold is universally covered by
`n`-space. -/
theorem exists_isUniversalCover_of_forall_isBallExhausted {n : ℕ} {X : Type}
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    (h : ∀ C : Set X, IsCompact C → ∃ A : Set X, C ⊆ A ∧
      ∀ (W : Type) [TopologicalSpace W] (q : W → X),
        IsUniversalCover q → IsBallExhausted n (q ⁻¹' A)) :
    ∃ p : EuclideanSpace ℝ (Fin n) → X, IsUniversalCover p := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨W, _, q, hq, hqs, _, _⟩ := exists_simplyConnected_covering (X := X) fun x => by
    obtain ⟨V, -, hV, hxV, hs⟩ :=
      exists_isOpen_isSimplyConnected_subset (𝓡 n) x univ Filter.univ_mem
    refine ⟨V, hV.mem_nhds hxV, fun a l hl => ?_⟩
    have := hs.simplyConnectedSpace
    let l' : Path (⟨a, l.source ▸ hl (mem_range_self 0)⟩ : V)
        ⟨a, l.source ▸ hl (mem_range_self 0)⟩ :=
      { toFun := fun t => ⟨l t, hl (mem_range_self t)⟩
        source' := Subtype.ext l.source
        target' := Subtype.ext l.target }
    exact (SimplyConnectedSpace.paths_homotopic l' (Path.refl _)).map
      ⟨Subtype.val, continuous_subtype_val⟩
  have hu : IsUniversalCover q := ⟨hq, hqs, ‹_›⟩
  have : T2Space W := t2Space_of_isCoveringMap hq
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) W := hq.isLocalHomeomorph.pullbackChartedSpace_o
  have : SecondCountableTopology W := secondCountableTopology_of_isCoveringMap hq
  have : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) W
  obtain ⟨e⟩ := IsBallExhausted.nonempty_homeomorph (n := n) (M := W) fun C _ hC => by
    obtain ⟨A, hCA, hA⟩ := h (q '' C) (hC.image hq.continuous)
    obtain ⟨b, hb, -, hCb⟩ := hA W q hu C (image_subset_iff.1 hCA) hC
    exact ⟨b, hb, subset_univ _, hCb⟩
  exact ⟨q ∘ e, hq.comp_homeomorph e, hqs.comp e.surjective,
    e.toHomotopyEquiv.simplyConnectedSpace⟩

end Canon
