import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalDimension
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalNegligible
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalShorter
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalSpanning

/-!
# The dimension of the state space of a surface

At a primitive `4r`-th root of unity the vectors of petals coloured up to the level `r - 2` span
the state space of the standard surface of genus `g`, and the nets above the handlebody separate
them, so the dimension is the sum of the vacuum multiplicities of the colourings of the petals.

## Main results

* `Canon.BHMVPlanar.finrank_bhmvStateSpace_eq_sum_petalMultiplicity`
-/

noncomputable section

open CategoryTheory Module

namespace Canon.BHMVPlanar

variable {g r : ℕ}

/-- **The dimension of the state space.** At a primitive `4r`-th root of unity, `r ≥ 3`, the
state space of the standard surface of genus `g` has dimension the sum, over the colourings of its
petals up to the level `r - 2`, of the multiplicities of the vacuum. -/
theorem finrank_bhmvStateSpace_eq_sum_petalMultiplicity (hr : 3 ≤ r) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) :
    finrank ℂ (bhmvStateSpace ℂ A [g]) =
      ∑ a : Fin g → Fin (r - 1), TL.petalMultiplicity (r - 2) (fun j => (a j : ℕ)) 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  have hA4 : IsPrimitiveRoot ((A : ℂ) ^ 4) (k + 2) := hA.pow (by omega) rfl
  have hA2 : IsPrimitiveRoot ((A : ℂ) ^ 2) (2 * (k + 2)) := hA.pow (by omega) (by ring)
  refine le_antisymm ?_
    (sum_petalMultiplicity_le_finrank hr (m := k + 1) (by omega) (by omega) hA4 hA2)
  set δ : ℂ := -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2
  have hq : IsPrimitiveRoot (((-A ^ 2 : ℂˣ) : ℂ) ^ 2) (k + 2) := by
    push_cast
    rwa [neg_sq, ← pow_mul]
  have hqδ : ((-A ^ 2 : ℂˣ) : ℂ) + (((-A ^ 2)⁻¹ : ℂˣ) : ℂ) = δ := by
    simp [δ, inv_pow]
    ring
  have hord : orderOf (A ^ 4) = k + 2 := by
    rw [← orderOf_units, Units.val_pow_eq_pow_val, ← hA4.eq_orderOf]
  have hu : ∀ j : ℕ, 1 ≤ j → j < k + 1 → (Polynomial.Chebyshev.S ℂ j).eval δ ≠ 0 := fun j _ hj =>
    hqδ ▸ chebyshevS_ne_zero_of_isPrimitiveRoot_sq hq (by omega)
  have h0 : (Polynomial.Chebyshev.S ℂ (k + 1 : ℕ)).eval δ = 0 :=
    hqδ ▸ chebyshevS_eq_zero_of_isPrimitiveRoot_sq (m := k + 2) (by omega) hq
  have hδ0 : δ ≠ 0 := by simpa using hu 1 le_rfl (by omega)
  have hrK : ((k + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
  exact (TL.finrank_le_sum_petalMultiplicity
    (fun a : Fin g → ℕ => (Submodule.mkQ _).comp (petalVector A δ a)) hu h0
    (fun a x z hz => mkQ_petalVector_comp_eq_zero (by omega) hord hrK rfl hδ0 a x hz)
    (fun a x X hX => mkQ_petalVector_comp_petalMatching_mem_shorterRows rfl a x X hX)
    (by omega)
    (iSup_range_mkQ_petalVector rfl hδ0)).2

end Canon.BHMVPlanar

end
