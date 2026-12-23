import Canon.Other.Proofs.Lemmas.StateSum.PairingContraction

/-!
# Isomorphic families of pairings have the same contractions
-/

namespace Canon

universe v

variable {k : Type*} [Field k] {σ σ' : Type*} [Fintype σ] [Fintype σ']
  {H H' : σ → Type v} {K K' : σ' → Type v}
  [∀ s, AddCommGroup (H s)] [∀ s, Module k (H s)] [∀ s, Module.Finite k (H s)]
  [∀ s, AddCommGroup (H' s)] [∀ s, Module k (H' s)]
  [∀ s, AddCommGroup (K s)] [∀ s, Module k (K s)] [∀ s, Module.Finite k (K s)]
  [∀ s, AddCommGroup (K' s)] [∀ s, Module k (K' s)]

/-- A contraction of a multilinear function may be carried along renumbered isomorphisms of
pairings. -/
theorem pairingContraction_congr (B : ∀ s, H s →ₗ[k] H' s →ₗ[k] k)
    (hB : ∀ s, Function.Bijective (B s).flip) (B' : ∀ s, K s →ₗ[k] K' s →ₗ[k] k)
    (hB' : ∀ s, Function.Bijective (B' s).flip) (e : σ ≃ σ') (φ : ∀ s, H s ≃ₗ[k] K (e s))
    (ψ : ∀ s, H' s ≃ₗ[k] K' (e s)) (h : ∀ s x y, B' (e s) (φ s x) (ψ s y) = B s x y)
    (F : MultilinearMap k H (MultilinearMap k H' k)) (G : (∀ s, K s) → (∀ s, K' s) → k)
    (hG : ∀ x y, G (Equiv.piCongrLeft K e fun s => φ s (x s))
      (Equiv.piCongrLeft K' e fun s => ψ s (y s)) = F x y) :
    pairingContraction B' hB' G = pairingContraction B hB (fun x y => F x y) := by
  classical
  rw [pairingContraction_eq_sum B hB F fun s => (Module.finBasis k (K (e s))).map (φ s).symm]
  unfold pairingContraction
  refine (Fintype.sum_equiv (Equiv.piCongrLeft (fun s => Fin (Module.finrank k (K s))) e) _ _
    fun j => ?_).symm
  rw [← hG]
  congr 1 <;> funext t <;> obtain ⟨s, rfl⟩ := e.surjective t <;>
    rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
  · simp
  · refine eq_pairingDualBasis (B' (e s)) (hB' (e s)) _ _ _ fun i => ?_
    rw [← (φ s).apply_symm_apply (Module.finBasis k (K (e s)) i), h]
    simpa using pairing_pairingDualBasis (B s) (hB s)
      ((Module.finBasis k (K (e s))).map (φ s).symm) i (j s)

end Canon
