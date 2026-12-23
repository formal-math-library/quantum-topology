import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SmallChains

/-!
# The operations on chains in a subset

The boundary, barycentric subdivision and the subdivision homotopy take chains lying in a subset to
chains lying in it.
-/

noncomputable section

namespace Canon

variable {X : Type} [TopologicalSpace X] {n : ℕ} {A : Set X} {c : singularChains X n}

/-- The boundary of a chain in a subset lies in it, in any degree. -/
lemma chainComplex_d_mem_chainsWithin (hc : c ∈ chainsWithin A n) :
    (singularChainComplex X).d n (n - 1) c ∈ chainsWithin A (n - 1) := by
  cases n with
  | zero => simp
  | succ n => exact singularBoundary_mem_chainsWithin hc

/-- Subdivision keeps a chain in a subset. -/
lemma subdivideChain_mem_chainsWithin (hc : c ∈ chainsWithin A n) :
    subdivideChain X n c ∈ chainsWithin A n := by
  refine map_mem_of_mem_chainsOf _ (fun σ hσ ↦ ?_) hc
  rw [subdivideChain_toChain]
  exact pushChain_mem σ (fun t ↦ hσ ⟨t, rfl⟩) _

/-- The subdivision homotopy keeps a chain in a subset. -/
lemma chainHomotopy_mem_chainsWithin (hc : c ∈ chainsWithin A n) :
    chainHomotopy X n c ∈ chainsWithin A (n + 1) := by
  refine map_mem_of_mem_chainsOf _ (fun σ hσ ↦ ?_) hc
  rw [chainHomotopy_toChain]
  exact pushChain_mem σ (fun t ↦ hσ ⟨t, rfl⟩) _

/-- Iterated subdivision keeps a chain in a subset. -/
lemma iterate_subdivideChain_mem_chainsWithin (hc : c ∈ chainsWithin A n) (r : ℕ) :
    (subdivideChain X n)^[r] c ∈ chainsWithin A n := by
  induction r with
  | zero => exact hc
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact subdivideChain_mem_chainsWithin ih

end Canon
