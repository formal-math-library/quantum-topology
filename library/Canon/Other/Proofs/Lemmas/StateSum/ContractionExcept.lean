import Canon.Other.Proofs.Lemmas.StateSum.PairingContraction

/-!
# Contractions that agree at all but one pairing

## Main results

* `Canon.pairingContraction_congr_except`: when all but one of the pairings correspond, it is
  enough that the sums over the remaining one agree.
-/

namespace Canon

universe v

variable {k : Type*} [Field k] {σ : Type*} [Fintype σ] [hdec : DecidableEq σ]
  {H H' K K' : σ → Type v}
  [∀ s, AddCommGroup (H s)] [∀ s, Module k (H s)] [∀ s, Module.Finite k (H s)]
  [∀ s, AddCommGroup (H' s)] [∀ s, Module k (H' s)]
  [∀ s, AddCommGroup (K s)] [∀ s, Module k (K s)] [∀ s, Module.Finite k (K s)]
  [∀ s, AddCommGroup (K' s)] [∀ s, Module k (K' s)]

/-- When all pairings but the one at `s₀` correspond, two contractions agree if the sums over dual
bases at `s₀` do, the other arguments fixed and corresponding. -/
theorem pairingContraction_congr_except (B : ∀ s, H s →ₗ[k] H' s →ₗ[k] k)
    (hB : ∀ s, Function.Bijective (B s).flip) (B' : ∀ s, K s →ₗ[k] K' s →ₗ[k] k)
    (hB' : ∀ s, Function.Bijective (B' s).flip) (s₀ : σ) (φ : ∀ s, s ≠ s₀ → H s ≃ₗ[k] K s)
    (ψ : ∀ s, s ≠ s₀ → H' s ≃ₗ[k] K' s)
    (hcomp : ∀ s h x y, B' s (φ s h x) (ψ s h y) = B s x y)
    (F : MultilinearMap k H (MultilinearMap k H' k))
    (G : MultilinearMap k K (MultilinearMap k K' k))
    (one : ∀ x y x' y', (∀ s (h : s ≠ s₀), x' s = φ s h (x s)) →
      (∀ s (h : s ≠ s₀), y' s = ψ s h (y s)) →
      ∑ a, G (Function.update x' s₀ (Module.finBasis k (K s₀) a))
          (Function.update y' s₀ (pairingDualBasis (B' s₀) (hB' s₀) (Module.finBasis k (K s₀)) a)) =
        ∑ a, F (Function.update x s₀ (Module.finBasis k (H s₀) a))
          (Function.update y s₀ (pairingDualBasis (B s₀) (hB s₀) (Module.finBasis k (H s₀)) a))) :
    pairingContraction B' hB' (fun x y => G x y) = pairingContraction B hB (fun x y => F x y) := by
  classical
  obtain rfl : hdec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  let n : σ → ℕ := fun s =>
    if s = s₀ then Module.finrank k (K s) else Module.finrank k (H s)
  let b : ∀ s, Module.Basis (Fin (n s)) k (K s) := fun s =>
    if h : s = s₀ then (Module.finBasis k (K s)).reindex (finCongr (if_pos h).symm)
    else ((Module.finBasis k (H s)).map (φ s h)).reindex (finCongr (if_neg h).symm)
  rw [pairingContraction_eq_sum B' hB' G b]
  unfold pairingContraction
  let e : (∀ s : {s // s ≠ s₀}, Fin (Module.finrank k (H s))) ≃ ∀ s : {s // s ≠ s₀}, Fin (n s) :=
    Equiv.piCongrRight fun s => finCongr (if_neg s.2).symm
  rw [← (Equiv.piSplitAt s₀ fun s => Fin (n s)).symm.sum_comp,
    ← (Equiv.piSplitAt s₀ fun s => Fin (Module.finrank k (H s))).symm.sum_comp,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm,
    Finset.sum_comm (γ := Fin (Module.finrank k (H s₀))),
    ← e.sum_comp]
  refine Finset.sum_congr rfl fun o _ => ?_
  let x : ∀ s, H s := fun s => if h : s = s₀ then 0 else Module.finBasis k (H s) (o ⟨s, h⟩)
  let y : ∀ s, H' s := fun s =>
    if h : s = s₀ then 0 else pairingDualBasis (B s) (hB s) (Module.finBasis k (H s)) (o ⟨s, h⟩)
  let x' : ∀ s, K s := fun s => if h : s = s₀ then 0 else φ s h (x s)
  let y' : ∀ s, K' s := fun s => if h : s = s₀ then 0 else ψ s h (y s)
  have hb : ∀ s (h : s ≠ s₀) i, b s i =
      φ s h (Module.finBasis k (H s) (finCongr (if_neg h) i)) := fun s h i => by
    simp [b, h]
  have hd : ∀ s (h : s ≠ s₀) i, pairingDualBasis (B' s) (hB' s) (b s) i =
      ψ s h (pairingDualBasis (B s) (hB s) (Module.finBasis k (H s)) (finCongr (if_neg h) i)) :=
    fun s h i => Eq.symm <| eq_pairingDualBasis (B' s) (hB' s) _ _ _ fun j => by
      rw [hb s h j, hcomp, pairing_pairingDualBasis]
      simp only [EmbeddingLike.apply_eq_iff_eq]
  have hb₀ : ∀ i, b s₀ i = Module.finBasis k (K s₀) (finCongr (if_pos rfl) i) := fun i => by
    simp [b]
  have hd₀ : ∀ i, pairingDualBasis (B' s₀) (hB' s₀) (b s₀) i =
      pairingDualBasis (B' s₀) (hB' s₀) (Module.finBasis k (K s₀)) (finCongr (if_pos rfl) i) :=
    fun i => Eq.symm <| eq_pairingDualBasis (B' s₀) (hB' s₀) _ _ _ fun j => by
      rw [hb₀ j, pairing_pairingDualBasis]
      simp only [EmbeddingLike.apply_eq_iff_eq]
  refine Eq.trans ?_ ((one x y x' y' (fun s h => dif_neg h) fun s h => dif_neg h).trans ?_)
  · refine Fintype.sum_equiv (finCongr (if_pos rfl)) _ _ fun a => ?_
    congr 1
    · congr 1
      funext s
      rcases eq_or_ne s s₀ with rfl | h
      · simp [Equiv.piSplitAt, hb₀]
      · rw [Function.update_of_ne h, hb s h]
        simp [x', x, e, Equiv.piSplitAt, h]
    · funext s
      rcases eq_or_ne s s₀ with rfl | h
      · simp [Equiv.piSplitAt, hd₀]
      · rw [Function.update_of_ne h, hd s h]
        simp [y', y, e, Equiv.piSplitAt, h]
  · refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    · congr 1
      funext s
      rcases eq_or_ne s s₀ with rfl | h
      · simp [Equiv.piSplitAt]
      · simp [x, Equiv.piSplitAt, h]
    · funext s
      rcases eq_or_ne s s₀ with rfl | h
      · simp [Equiv.piSplitAt]
      · simp [y, Equiv.piSplitAt, h]

end Canon
