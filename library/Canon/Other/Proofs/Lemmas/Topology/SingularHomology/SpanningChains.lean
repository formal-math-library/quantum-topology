import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CyclesOffSubset

/-!
# Spanning chains through two open sets

A one-cycle of one of two open sets that bounds in their union bounds a chain of the other
together with a chain of the first, the common boundary being a combination of given generators
of the cycles of the overlap.

## Main results

* `Canon.exists_boundary_eq_inter`: a cycle of an overlap bounding on both sides bounds there;
* `Canon.exists_spanning_of_generators`: spanning chains through generators of an overlap.
-/

noncomputable section

open Set Function

namespace Canon

variable {X : Type} [TopologicalSpace X] {n : ℕ}

variable {P Q : Set X}

/-- Where all cycles of the next degree bound, a cycle of the overlap of two open sets covering
the space that bounds in each bounds in the overlap. -/
theorem exists_boundary_eq_inter (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = univ)
    (hX : ∀ v : singularChains X (n + 1), singularBoundary X n v = 0 →
      ∃ w, singularBoundary X (n + 1) w = v)
    {z : singularChains X n} {p q : singularChains X (n + 1)} (hp : p ∈ chainsWithin P (n + 1))
    (hpz : singularBoundary X n p = z) (hq : q ∈ chainsWithin Q (n + 1))
    (hqz : singularBoundary X n q = z) :
    ∃ r ∈ chainsWithin (P ∩ Q) (n + 1), singularBoundary X n r = z := by
  obtain ⟨w, hw⟩ := hX (p - q) (by rw [map_sub, hpz, hqz, sub_self])
  have hsmall : p - q ∈ smallChains (fun i : Bool => cond i P Q) (n + 1) :=
    sub_mem (chainsWithin_le_smallChains (fun i : Bool => cond i P Q) true hp)
      (chainsWithin_le_smallChains (fun i : Bool => cond i P Q) false hq)
  obtain ⟨w', hw', hw'b⟩ := exists_smallChains_boundary_eq (U := fun i : Bool => cond i P Q)
    (bool_isOpen hP hQ) (bool_cover hPQ) hsmall hw
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_smallChains_pair hw'
  refine ⟨p - singularBoundary X (n + 1) a, mem_chainsWithin_inter
    (sub_mem hp (singularBoundary_mem_chainsWithin ha)) ?_, by
      rw [map_sub, singularBoundary_boundary, sub_zero, hpz]⟩
  rw [map_add] at hw'b
  rw [show p - singularBoundary X (n + 1) a = q + singularBoundary X (n + 1) b by
    rw [show p = q + (singularBoundary X (n + 1) a + singularBoundary X (n + 1) b) by
      rw [hw'b]; abel]
    abel]
  exact add_mem hq (singularBoundary_mem_chainsWithin hb)

/-- A one-cycle of the first of two open sets that bounds in their union bounds the sum of a chain
of each, meeting along a combination of given generators of the cycles of the overlap. -/
theorem exists_spanning_of_generators {κ : Type*} [Fintype κ] (hP : IsOpen P) (hQ : IsOpen Q)
    {z : κ → singularChains X 1}
    (hgen : ∀ c ∈ chainsWithin (P ∩ Q) 1, singularBoundary X 0 c = 0 →
      ∃ a : κ → ℤ, ∃ d ∈ chainsWithin (P ∩ Q) 2, singularBoundary X 1 d = c - ∑ k, a k • z k)
    {γ : singularChains X 1} (hγ : γ ∈ chainsWithin P 1) {c : singularChains X 2}
    (hc : c ∈ chainsWithin (P ∪ Q) 2) (hcγ : singularBoundary X 1 c = γ) :
    ∃ a : κ → ℤ, ∃ S ∈ chainsWithin Q 2, ∃ D ∈ chainsWithin P 2,
      singularBoundary X 1 S = -∑ k, a k • z k ∧
        singularBoundary X 1 D = γ + ∑ k, a k • z k := by
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_pair_boundary_eq hP hQ hγ hc hcγ
  rw [map_add] at hpq
  obtain ⟨a, d, hd, hda⟩ := hgen (singularBoundary X 1 q)
    (mem_chainsWithin_inter (by
      rw [eq_sub_of_add_eq' hpq]
      exact sub_mem hγ (singularBoundary_mem_chainsWithin hp))
      (singularBoundary_mem_chainsWithin hq))
    (singularBoundary_boundary q)
  refine ⟨-a, q - d, sub_mem hq (chainsWithin_mono inter_subset_right hd), p + d,
    add_mem hp (chainsWithin_mono inter_subset_left hd), ?_, ?_⟩
  · simp only [Pi.neg_apply, neg_zsmul, Finset.sum_neg_distrib, neg_neg, map_sub, hda]
    abel
  · simp only [Pi.neg_apply, neg_zsmul, Finset.sum_neg_distrib, map_add, hda, ← hpq]
    abel

end Canon

end
