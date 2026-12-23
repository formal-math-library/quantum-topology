import Canon.VolumeConjecture.Modularity.Proofs.Effective.TwistPrefactor

/-!
# The twist as a lattice sum

The twist is a sum over residues modulo `c`, here indexed by the cubes of level `c` in the unit
cube, so that the criterion for a lattice sum applies to it.

## Main results

* `VolumeConjecture.ModularityAux.cuspTwist_eq_sum_cells`: the sum over the cubes.
-/

noncomputable section

open Complex Set Canon Canon.QuantumDilog
open VolumeConjecture.Expansion
open scoped Real

namespace VolumeConjecture.ModularityAux

variable {n : ℕ} {D : DilogData n} {c : ℕ}

/-- The twist is the sum over the cubes of level `c` in the unit cube. -/
theorem cuspTwist_eq_sum_cells {R : Type*} [Field R] (ζ : R) (θ : Fin n → R) :
    cuspTwist D c ζ θ =
      ∑ k ∈ Fintype.piFinset fun _ : Fin n => Finset.Ico (0 : ℤ) c, twistSummand D ζ θ k := by
  refine Finset.sum_bij' (fun σ _ i => (σ i : ℤ)) (fun k _ i => (k i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    simpa [Fintype.mem_piFinset] using hσ
  · intro k hk
    simp only [Fintype.mem_piFinset, Finset.mem_Ico, Finset.mem_range] at hk ⊢
    exact fun i => by have := hk i; omega
  · intro σ _
    funext i
    simp
  · intro k hk
    funext i
    simp [(Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hk i)).1]
  · intro σ _
    rfl

end VolumeConjecture.ModularityAux

end
