import Mathlib.Topology.Connected.Clopen

/-!
# Two partitions into closed connected sets

A set is the union of finitely many closed connected sets without common points in one way only.

## Main results

* `Canon.exists_equiv_of_iUnion_eq`
-/

open Set Function

namespace Canon

variable {X ι κ : Type*} [TopologicalSpace X]

/-- A connected set in a finite union of pairwise disjoint closed sets lies in one of them. -/
theorem exists_subset_of_subset_iUnion [Finite κ] {B : κ → Set X} (hB : ∀ j, IsClosed (B j))
    (hd : Pairwise (Disjoint on B)) {S : Set X} (hS : IsConnected S)
    (h : S ⊆ ⋃ j, B j) : ∃ j, S ⊆ B j := by
  obtain ⟨x, hx⟩ := hS.nonempty
  obtain ⟨j, hj⟩ := mem_iUnion.1 (h hx)
  refine ⟨j, (isPreconnected_iff_subset_of_disjoint_closed.1 hS.isPreconnected (B j)
    (⋃ k : {k // k ≠ j}, B k) (hB j) (isClosed_iUnion_of_finite fun k => hB k.1) (fun y hy => ?_)
    (eq_empty_iff_forall_notMem.2 fun y hy => ?_)).resolve_right fun h' => ?_⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (h hy)
    by_cases e : k = j
    exacts [.inl (e ▸ hk), .inr (mem_iUnion.2 ⟨⟨k, e⟩, hk⟩)]
  · obtain ⟨⟨k, hkj⟩, hk⟩ := mem_iUnion.1 hy.2.2
    exact disjoint_left.1 (hd hkj) hk hy.2.1
  · obtain ⟨⟨k, hkj⟩, hk⟩ := mem_iUnion.1 (h' hx)
    exact disjoint_left.1 (hd hkj) hk hj

/-- Two finite families of pairwise disjoint closed connected sets with one union are the same
family, numbered anew. -/
theorem exists_equiv_of_iUnion_eq [Finite ι] [Finite κ] {A : ι → Set X} {B : κ → Set X}
    (hA : ∀ i, IsConnected (A i)) (hB : ∀ j, IsConnected (B j)) (hAc : ∀ i, IsClosed (A i))
    (hBc : ∀ j, IsClosed (B j)) (hAd : Pairwise (Disjoint on A)) (hBd : Pairwise (Disjoint on B))
    (h : ⋃ i, A i = ⋃ j, B j) : ∃ e : ι ≃ κ, ∀ i, B (e i) = A i := by
  choose F hF using fun i => exists_subset_of_subset_iUnion hBc hBd (hA i)
    (h ▸ subset_iUnion A i)
  choose G hG using fun j => exists_subset_of_subset_iUnion hAc hAd (hB j)
    (h.symm ▸ subset_iUnion B j)
  have hGF : ∀ i, G (F i) = i := fun i => by
    obtain ⟨x, hx⟩ := (hA i).nonempty
    by_contra hne
    exact disjoint_left.1 (hAd hne) (hG _ (hF i hx)) hx
  have hFG : ∀ j, F (G j) = j := fun j => by
    obtain ⟨x, hx⟩ := (hB j).nonempty
    by_contra hne
    exact disjoint_left.1 (hBd hne) (hF _ (hG j hx)) hx
  exact ⟨⟨F, G, hGF, hFG⟩, fun i => subset_antisymm
    ((hG (F i)).trans (by rw [hGF i])) (hF i)⟩

end Canon
