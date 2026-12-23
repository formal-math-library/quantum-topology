/-
Shifting a charge by the vector of values on the edges.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.ChargeInvariance
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.TypeCharge

/-!
# Shifts of charges

A charge shifted by the vector of values on the edges is a charge with the same cyclic state sum up
to an `N`-th root of unity, in any complex.

## Main results

* `SpineCalculus.TetComplex.exists_charge_shift`: the shifted charge.
-/

noncomputable section

open Finset
open scoped Classical

namespace SpineCalculus.TetComplex

open Dilogarithm

variable {K : TetComplex} {ℓ : K.Tet → Equiv.Perm (Fin 4)} {N : ℕ} [NeZero N]

/-- The shift of a charge by the vector of values on the edges. -/
theorem exists_charge_shift (hN : Odd N) (hℓ : K.IsListing ℓ) (r : K.Edge → ℂ)
    {c : K.Tet → Fin 4 → Fin 4 → ZMod N} (hc : K.IsChargeMod N c) (l : K.Edge → ZMod N) :
    ∃ c', K.IsChargeMod N c' ∧ K.typeCharge ℓ c' = K.typeCharge ℓ c + K.edgeVector ℓ N l ∧
      ∀ q, RootEq N (K.cyclicSum N ℓ r q c') (K.cyclicSum N ℓ r q c) := by
  refine ⟨K.ofTypeCharge ℓ (K.typeCharge ℓ c + K.edgeVector ℓ N l),
    isChargeMod_ofTypeCharge (fun t => ?_) (fun e => ?_), typeCharge_ofTypeCharge _, ?_⟩
  · simp only [Pi.add_apply, edgeVector_zero, edgeVector_one, edgeVector_two]
    linear_combination hc.sum_typeCharge (ℓ := ℓ) t
  · rw [← hc.edgePairing_single (ℓ := ℓ) e]
    have h := edgePairing_edgeVector hℓ l (fun x => if x = e then (1 : ZMod N) else 0)
    simp only [edgePairing, Pi.add_apply, add_smul, sum_add_distrib] at h ⊢
    rw [h, add_zero]
  · intro q
    obtain ⟨ξ, hξ, h⟩ :=
      cyclicContraction_edgeVector hN hℓ q (K.typeCharge ℓ c) l
    refine ⟨ξ, hξ, ?_⟩
    simp only [cyclicSum, cyclicContraction_eq_kernelSum, typeCharge_ofTypeCharge, h]
    ring

end SpineCalculus.TetComplex

end
