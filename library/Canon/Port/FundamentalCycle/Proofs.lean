/-
Fundamental cycles of closed oriented topological manifolds: proof.
-/
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.TopManifold.FundamentalClassClosed
import Canon.Port.FundamentalCycle.Statements

/-!
# Existence of fundamental cycles: proof

## Main results

* `PortFundamentalCycle.exists_orientationFundamentalCycle_proved`
-/

universe u

namespace PortFundamentalCycle

open AlgebraicTopology Set

/-- **Every closed oriented manifold has a fundamental cycle.**

Route: the local classes of an orientation glue along compact sets to one class (Hatcher,
Lemma 3.27 and Theorem 3.26: `TopManifold.exists_homology_fromAbsolute_eq`), which is the class
of a cycle (`TopManifold.exists_isCycle_ofChain_eq`); no departure. -/
theorem exists_orientationFundamentalCycle_proved {n : ℕ} (hn : 1 ≤ n) {M : Type u}
    [TopologicalSpace M] (hM : TopManifold.IsClosedManifold n M)
    (o : TopManifold.ROrientation ℤ n M) :
    Nonempty (TopManifold.OrientationFundamentalCycle o) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hM', _, -⟩ := TopManifold.isClosedManifold_iff_isTopologicalManifold.1 hM
  obtain ⟨c, hc, h⟩ := TopManifold.exists_isCycle_ofChain_eq hM' o
  exact ⟨⟨c, isCycle_map ℤ (toRelativeChainComplex ℤ univ ∅ (empty_subset _)) _ c hc, h⟩⟩

end PortFundamentalCycle
