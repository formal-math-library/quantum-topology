/-
Chains of curves and chain neighbourhoods: the elementary clauses.
-/
import Canon.Surface.ClosedOriented
import Canon.Surface.Wajnryb.Proofs.Neighbourhood
import Canon.Bridge.Proofs.Surface.DehnLickorish.StandardSystem
import Canon.Lemmas.Surface.CrossOnce
import Mathlib.Data.Fin.VecNotation

/-!
# Elementary facts about the configurations of Wajnryb's presentation

* `Surface.ClosedOriented.exists_isCurveChain`: a closed oriented surface of genus `g ≥ 2`
  carries a chain of `2 g` curves.
* `Surface.IsWajnrybNeighbourhood.disjoint_zero`: the circle `c 0` misses the curves of the chain
  other than `c 4`.
* `Surface.IsWajnrybNeighbourhood.isCurveChain_two`: in genus two the five curves form a chain.
-/

open Set
open scoped Manifold ContDiff

namespace Surface

variable {X : Type*} [TopologicalSpace X] {g : ℕ} {c : ℕ → Set X} {d N : Set X}

/-- The first three curves of a chain neighbourhood lie in its interior. -/
theorem IsWajnrybNeighbourhood.subset_interior (h : IsWajnrybNeighbourhood g c d N) {i : ℕ}
    (hi : i ∈ ({1, 2, 3} : Set ℕ)) : c i ⊆ interior N := by
  refine (subset_trans ?_ h.isRegularNeighbourhood.2.1)
  rcases hi with rfl | rfl | rfl <;> intro x hx <;> simp [hx]

/-- The circle `c 0` of a chain neighbourhood lies on its frontier. -/
theorem IsWajnrybNeighbourhood.subset_frontier (h : IsWajnrybNeighbourhood g c d N) :
    c 0 ⊆ frontier N :=
  h.frontier_eq ▸ subset_union_left

/-- The circle `c 0` of a chain neighbourhood misses every curve `c i` of the family other
than `c 4`. -/
theorem IsWajnrybNeighbourhood.disjoint_zero [T2Space X] (h : IsWajnrybNeighbourhood g c d N) {i : ℕ}
    (h0 : i ≠ 0) (h4 : i ≠ 4) (hi : i ≤ 2 * g) : Disjoint (c 0) (c i) := by
  by_cases h5 : 5 ≤ i
  · exact (h.disjoint_later i h5 hi).mono_left
      (h.subset_frontier.trans h.isRegularNeighbourhood.1.isClosed.frontier_subset)
  · exact (disjoint_interior_frontier.symm.mono h.subset_frontier
      (h.subset_interior (i := i) (by simp only [mem_insert_iff, mem_singleton_iff]; omega)))

/-- In genus two the curves `c 1, …, c 4, c 0` of a chain neighbourhood of a chain form a chain. -/
theorem IsWajnrybNeighbourhood.isCurveChain_two [T2Space X] {c : ℕ → Set X}
    (hc : IsCurveChain fun i : Fin (2 * 2) => c (i + 1)) (h : IsWajnrybNeighbourhood 2 c d N) :
    IsCurveChain ![c 1, c 2, c 3, c 4, c 0] := by
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · fin_cases i
    exacts [hc.isSimpleClosedCurve 0, hc.isSimpleClosedCurve 1, hc.isSimpleClosedCurve 2,
      hc.isSimpleClosedCurve 3, h.isSimpleClosedCurve_fst]
  · fin_cases i <;> fin_cases j <;> simp at hij <;>
      first
      | exact hc.crossOnce 0 1 rfl
      | exact hc.crossOnce 1 2 rfl
      | exact hc.crossOnce 2 3 rfl
      | exact h.crossOnce_zero.symm
  · fin_cases i <;> fin_cases j <;> simp at hij <;>
      first
      | exact hc.disjoint 0 2 (by norm_num)
      | exact hc.disjoint 0 3 (by norm_num)
      | exact hc.disjoint 1 3 (by norm_num)
      | exact (h.disjoint_zero (i := 1) one_ne_zero (by norm_num) (by norm_num)).symm
      | exact (h.disjoint_zero (i := 2) two_ne_zero (by norm_num) (by norm_num)).symm
      | exact (h.disjoint_zero (i := 3) (by norm_num) (by norm_num) (by norm_num)).symm

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S]

/-- A closed oriented surface of genus `g ≥ 2` carries a chain of `2 g` curves. -/
theorem ClosedOriented.exists_isCurveChain (Sg : ClosedOriented S g) (hg : 2 ≤ g) :
    ∃ c : ℕ → Set S, IsCurveChain fun i : Fin (2 * g) => c (i + 1) := by
  obtain ⟨c, hc, -⟩ := Sg.exists_humphriesSystem (by omega)
  have hm : ∀ i : Fin (2 * g), (i : ℕ) + 1 ∈ humphriesIndices g := fun i => by
    simp only [humphriesIndices, if_pos hg, Finset.mem_range]; omega
  refine ⟨c, fun i => (hc.isNonseparatingCurve _ (hm i)).1, fun i j hij => ?_,
    fun i j hij => ?_⟩
  · exact hc.crossOnce _ (hm i) _ (hm j) (Or.inl ⟨by omega, by omega⟩)
  · exact hc.disjoint _ (hm i) _ (hm j) (by omega) (by simp only [humphriesMeets]; omega)

end Surface
