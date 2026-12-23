import Canon.Other.Proofs.Lemmas.Topology.CWComplex.CellularChains

/-!
# Cycles over the skeleta in a covering of a CW complex

Over the cells of dimension less than `k` of a finite CW complex, in a covering, cycles of degree
at least `k` bound, and a chain of degree less than `k` with boundary there is a chain there up to
a boundary.
-/

noncomputable section

open CategoryTheory Set Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)] {E : Type} [TopologicalSpace E] {p : E → X} {n k m : ℕ}

/-- A cycle over the cells of dimension less than `k` bounds there as soon as its degree is at
least `k`. -/
theorem exists_boundary_eq_of_mem_preimage_skeletonLT (hp : IsCoveringMap p) (hkn : k ≤ n)
    {z : singularChains E n}
    (hz : z ∈ chainsWithin (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X)) n)
    (hd : (singularChainComplex E).d n (n - 1) z = 0) :
    ∃ u ∈ chainsWithin (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X)) (n + 1),
      singularBoundary E n u = z := by
  induction k generalizing z with
  | zero =>
    rw [Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty, preimage_empty, chainsWithin_empty,
      AddSubgroup.mem_bot] at hz
    exact ⟨0, zero_mem _, by rw [map_zero, hz]⟩
  | succ k ih =>
    obtain ⟨w, hw, hzw⟩ := exists_sub_boundary_mem_preimage_skeletonLT hp (k := k) (by omega) hz
      (by rw [hd]; exact zero_mem _)
    obtain ⟨u, hu, he⟩ := ih (by omega) hzw (by
      rw [map_sub, hd, zero_sub, neg_eq_zero]
      exact ConcreteCategory.congr_hom
        ((singularChainComplex E).d_comp_d (n + 1) n (n - 1)) w)
    exact ⟨w + u, add_mem hw (chainsWithin_mono (preimage_mono
      (RelCWComplex.skeletonLT_mono (Nat.cast_le.2 k.le_succ))) hu),
      by rw [map_add, he, add_sub_cancel]⟩

/-- A chain with boundary over the cells of dimension less than `k` is, up to a boundary, a chain
there when its degree is less than `k`. -/
theorem exists_sub_boundary_mem_of_le (hp : IsCoveringMap p) (hnk : n < k) (hkm : k ≤ m)
    {z : singularChains E n}
    (hz : z ∈ chainsWithin (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (m : ℕ) : Set X)) n)
    (hd : (singularChainComplex E).d n (n - 1) z ∈
      chainsWithin (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X)) (n - 1)) :
    ∃ w, z - singularBoundary E n w ∈
      chainsWithin (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X)) n := by
  induction m, hkm using Nat.le_induction generalizing z with
  | base => exact ⟨0, by rw [map_zero, sub_zero]; exact hz⟩
  | succ m hkm ih =>
    obtain ⟨w, -, hw⟩ := exists_sub_boundary_mem_preimage_skeletonLT hp (k := m) (by omega) hz
      (chainsWithin_mono (preimage_mono (RelCWComplex.skeletonLT_mono (Nat.cast_le.2 hkm))) hd)
    obtain ⟨w', hw'⟩ := ih hw (by
      rw [map_sub, show (singularChainComplex E).d n (n - 1) (singularBoundary E n w) = 0 from
        ConcreteCategory.congr_hom ((singularChainComplex E).d_comp_d (n + 1) n (n - 1)) w,
        sub_zero]
      exact hd)
    exact ⟨w + w', by rwa [map_add, ← sub_sub]⟩

end Canon

end
