import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Propagation
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ManifoldTop

/-!
# Top homology of non-compact manifolds

On a connected non-compact `n`-manifold every cycle of degree at least `n` is a boundary. A cycle
lies in a relatively compact open `U`; modulo the chains missing the closure it is null, and the
bounding chain, moved off the frontier, splits into a part in `U` and a part outside the closure.

## Main results

* `Canon.exists_boundary_eq_of_noncompact`
* `Canon.subsingleton_singularHomology_of_noncompact`
-/

noncomputable section

open Set Module

namespace Canon

variable {M : Type} [TopologicalSpace M]

/-- A chain lying in two disjoint open sets is the sum of its parts in each of them. -/
theorem exists_add_eq_of_mem_chainsWithin_union {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) {n : ℕ} {c : singularChains M n} (hc : c ∈ chainsWithin (U ∪ V) n) :
    ∃ u ∈ chainsWithin U n, ∃ v ∈ chainsWithin V n, u + v = c := by
  rw [← AddSubgroup.mem_sup]
  refine chainsOf_le (H := chainsWithin U n ⊔ chainsWithin V n) (fun σ hσ ↦ ?_) hc
  have : PreconnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected
  rcases (isPreconnected_range σ.continuous).subset_or_subset hU hV hUV hσ with h | h
  · exact AddSubgroup.mem_sup_left (toChain_mem_chainsOf h)
  · exact AddSubgroup.mem_sup_right (toChain_mem_chainsOf h)

/-- A chain of a locally compact, non-compact space lies in the interior of a compact set and misses
a point. -/
theorem exists_isCompact_mem_interior [T2Space M] [LocallyCompactSpace M] [NoncompactSpace M]
    {i : ℕ} (z : singularChains M i) :
    ∃ B : Set M, IsCompact B ∧ z ∈ chainsWithin (interior B) i ∧
      ∃ y, z ∈ chainsWithin ({y} : Set M)ᶜ i := by
  obtain ⟨C, hC, -, hzC⟩ := exists_isCompact_chainsWithin (A := univ) (z := z)
    (by rw [chainsWithin_univ]; exact AddSubgroup.mem_top z)
  obtain ⟨B, hB, hCB⟩ := exists_compact_superset hC
  obtain ⟨y, hy⟩ : ∃ y, y ∉ C :=
    (ne_univ_iff_exists_notMem C).1 fun e ↦ noncompact_univ M (e ▸ hC)
  exact ⟨B, hB, chainsWithin_mono hCB hzC, y,
    chainsWithin_mono (fun p hp (e : p = y) ↦ hy (e ▸ hp)) hzC⟩

variable [T2Space M] {m : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]

/-- A chain in the interior of a compact set that is null modulo the chains missing the set is a
boundary, in degrees from the dimension on. -/
theorem exists_boundary_eq_of_mem_interior {i : ℕ} (hi : m + 1 ≤ i) {B : Set M} (hB : IsCompact B)
    {z : singularChains M i} (hzU : z ∈ chainsWithin (interior B) i) (h : IsNullAway B z) :
    ∃ u, singularBoundary M i u = z := by
  obtain ⟨a, ha⟩ := h
  have hFc : (B \ interior B)ᶜ = interior B ∪ Bᶜ := by
    rw [sdiff_eq, compl_inter, compl_compl, union_comm]
  have hda : IsCycleAway (B \ interior B) a := by
    rw [isCycleAway_succ, hFc, show singularBoundary M i a =
      z - (z - singularBoundary M i a) from (sub_sub_cancel _ _).symm]
    exact sub_mem (chainsWithin_mono subset_union_left hzU)
      (chainsWithin_mono subset_union_right ha)
  obtain ⟨b, hb⟩ := isTopExact_of_isCompact_manifold (Nat.succ_ne_zero m)
    (hB.diff isOpen_interior) (i + 1) a (by omega) hda fun e ↦ absurd e (by omega)
  rw [hFc] at hb
  obtain ⟨u, hu, v, hv, huv⟩ := exists_add_eq_of_mem_chainsWithin_union isOpen_interior
    hB.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset) hb
  refine ⟨u, ?_⟩
  have hdec : z - singularBoundary M i u =
      (z - singularBoundary M i a) + singularBoundary M i v := by
    have : singularBoundary M i a = singularBoundary M i u + singularBoundary M i v := by
      rw [← map_add, huv, map_sub, singularBoundary_boundary, sub_zero]
    rw [this]
    abel
  have h0 : z - singularBoundary M i u ∈ chainsWithin (interior B ∩ Bᶜ) i :=
    mem_chainsWithin_inter (sub_mem hzU (singularBoundary_mem_chainsWithin hu))
      (hdec ▸ add_mem ha (singularBoundary_mem_chainsWithin hv))
  rw [(disjoint_compl_right.mono_left interior_subset : Disjoint (interior B) Bᶜ).inter_eq,
    chainsWithin_empty, AddSubgroup.mem_bot, sub_eq_zero] at h0
  exact h0.symm

/-- On a connected non-compact manifold every cycle of degree at least the dimension is a
boundary. -/
theorem exists_boundary_eq_of_noncompact [PreconnectedSpace M] [NoncompactSpace M] {i : ℕ}
    (hi : m ≤ i) {z : singularChains M (i + 1)} (hz : singularBoundary M i z = 0) :
    ∃ a, singularBoundary M (i + 1) a = z := by
  have : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (m + 1))) M
  obtain ⟨B, hB, hzU, y, hy⟩ := exists_isCompact_mem_interior z
  exact exists_boundary_eq_of_mem_interior (m := m) (by omega) hB hzU
    (isTopExact_of_isCompact_manifold (Nat.succ_ne_zero m) hB (i + 1) z (by omega)
      (by rw [isCycleAway_succ, hz]; exact zero_mem _) fun e x _ ↦ by
        obtain rfl : i = m := by omega
        exact IsNullAway.of_preconnected hz (x₀ := y) (isNullAway_of_mem hy) x)

/-- The homology of a connected non-compact manifold vanishes from the dimension on. -/
theorem subsingleton_singularHomology_of_noncompact [PreconnectedSpace M] [NoncompactSpace M]
    {i : ℕ} (hi : m ≤ i) : Subsingleton (singularHomology (i + 1) M) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨z, rfl⟩ := cycleClass_surjective (X := M) (n := i) x
  obtain ⟨a, ha⟩ := exists_boundary_eq_of_noncompact (m := m) hi z.2
  exact (cycleClass_eq_zero_iff z).2 ⟨a, ha⟩

end Canon

end
