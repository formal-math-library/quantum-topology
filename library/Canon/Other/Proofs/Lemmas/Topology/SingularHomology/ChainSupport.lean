import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Chains

/-!
# Supports of chains

A chain in a set lies in a compact part of it, and a chain of simplices with a property is one of
finitely many of them.

## Main results

* `Canon.exists_finite_mem_chainsOf`
* `Canon.exists_isCompact_mem_chainsWithin`
-/

noncomputable section

open Set

namespace Canon

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- A chain of simplices with a property is made of finitely many of them. -/
theorem exists_finite_mem_chainsOf {P : SingularSimplex X n → Prop} {c : singularChains X n}
    (hc : c ∈ chainsOf P) :
    ∃ F : Set (SingularSimplex X n), F.Finite ∧ (∀ σ ∈ F, P σ) ∧ c ∈ chainsOf (· ∈ F) := by
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨σ, hσ, rfl⟩ := hx
    exact ⟨{σ}, finite_singleton σ, fun _ h => h ▸ hσ, toChain_mem_chainsOf rfl⟩
  | zero => exact ⟨∅, finite_empty, fun _ h => h.elim, zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨F, hF, hFP, hx⟩ := hx
    obtain ⟨F', hF', hFP', hy⟩ := hy
    exact ⟨F ∪ F', hF.union hF', fun σ h => h.elim (hFP σ) (hFP' σ),
      add_mem (chainsOf_le (fun σ h => toChain_mem_chainsOf (Or.inl h)) hx)
        (chainsOf_le (fun σ h => toChain_mem_chainsOf (Or.inr h)) hy)⟩
  | neg x _ hx =>
    obtain ⟨F, hF, hFP, hx⟩ := hx
    exact ⟨F, hF, hFP, neg_mem hx⟩

/-- A chain in a set lies in a compact part of it. -/
theorem exists_isCompact_mem_chainsWithin {A : Set X} {c : singularChains X n}
    (hc : c ∈ chainsWithin A n) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ A ∧ c ∈ chainsWithin K n := by
  obtain ⟨F, hF, hFA, hcF⟩ := exists_finite_mem_chainsOf hc
  exact ⟨⋃ σ ∈ F, range σ, hF.isCompact_biUnion fun σ _ => isCompact_range σ.continuous,
    iUnion₂_subset hFA, chainsOf_le (fun σ h => toChain_mem_chainsOf
      (subset_biUnion_of_mem (u := fun σ : SingularSimplex X n => range σ) h)) hcF⟩

/-- A chain of simplices with each of two properties is one of simplices with both. -/
theorem mem_chainsOf_and {P Q : SingularSimplex X n → Prop} {c : singularChains X n}
    (hP : c ∈ chainsOf P) (hQ : c ∈ chainsOf Q) : c ∈ chainsOf fun σ => P σ ∧ Q σ := by
  classical
  let π : singularChains X n →+ singularChains X n :=
    evalChain fun σ => if P σ then σ.toChain else 0
  have h1 : π c = c := chainsOf_le (H := π.eqLocus (AddMonoidHom.id _)) (fun σ hσ => by
    show π σ.toChain = σ.toChain
    simp [π, hσ]) hP
  rw [← h1]
  refine map_mem_of_mem_chainsOf π (fun σ hσ => ?_) hQ
  simp only [π, evalChain_toChain]
  split_ifs with h
  exacts [toChain_mem_chainsOf ⟨h, hσ⟩, zero_mem _]

end Canon

end
