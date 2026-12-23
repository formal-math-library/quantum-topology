import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.AdjointAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.Relations
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootComplete
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootMaps

/-!
# The comultiplication on generators of the integral form of `U_ℏ`

The comultiplication into the tensor square of `U_√ℏ` on `E_i`, `F_i` and the group-like
elements `K_γ`.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 5.2.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.rootComul_E`, `rootComul_F`, `rootComul_K`: the
  values on the generators.
-/

open PowerSeries
open Finsupp (single)

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] {k : Type*} [CommRing k] [Algebra ℚ k]

variable [DecidableEq I] {D : CartanDatum I} {d : I → kˣ} {w : List I}
  (h : IsStandardData D d w) (i : I)

/-- `Δ (E i) = E i ⊗ 1 + K i ⊗ E i`. -/
theorem IsStandardData.rootComul_E : h.rootComul (rootLeg D.a d 0 (E D.a d i)) =
    rootLeg D.a d 0 (K D.a d (single i (1 : ℤ))) * rootLeg D.a d 1 (E D.a d i) +
      rootLeg D.a d 0 (E D.a d i) := by
  rw [E, h.rootComul_rootLeg, HAdic.extend_apply_C,
    show comul d (freeE i) = legSeries 0 (PowerSeries.C (freeE i)) * legSeries 1 1 +
      legSeries 0 (kSeries d i (freeH i)) * legSeries 1 (PowerSeries.C (freeE i)) by
        simp [comul, freeE],
    map_one, mul_one, map_add, map_mul, map_add, map_mul, K_single_one, rootLeg_mk, rootLeg_mk,
    rootLeg_mk, add_comm]

/-- `Δ (F i) = F i ⊗ (K i)⁻¹ + 1 ⊗ F i`. -/
theorem IsStandardData.rootComul_F : h.rootComul (rootLeg D.a d 0 (F D.a d i)) =
    rootLeg D.a d 0 (F D.a d i) * rootLeg D.a d 1 (K D.a d (single i (-1 : ℤ))) +
      rootLeg D.a d 1 (F D.a d i) := by
  rw [F, h.rootComul_rootLeg, HAdic.extend_apply_C,
    show comul d (freeF i) =
      legSeries 0 (PowerSeries.C (freeF i)) * legSeries 1 (kSeries d i (-freeH i)) +
        legSeries 0 1 * legSeries 1 (PowerSeries.C (freeF i)) by simp [comul, freeF],
    map_one, one_mul, map_add, map_mul, map_add, map_mul, K_single_neg_one, rootLeg_mk, rootLeg_mk,
    rootLeg_mk]

omit [DecidableEq I] in
/-- `Δ (K γ) = K γ ⊗ K γ`. -/
theorem IsStandardData.rootComul_K (γ : I →₀ ℤ) :
    h.rootComul (rootLeg D.a d 0 (K D.a d γ)) =
      rootLeg D.a d 0 (K D.a d γ) * rootLeg D.a d 1 (K D.a d γ) := by
  set s := cartanSymbol d γ with hs
  have e : comul d s = PowerSeries.C (inLeg (0 : Fin 2) s + inLeg (1 : Fin 2) s) := by
    have hH : ∀ l, comul d (freeH l) = PowerSeries.C (inLeg (0 : Fin 2) (freeH l)) +
        PowerSeries.C (inLeg (1 : Fin 2) (freeH l)) := fun l => by
      rw [show comul d (freeH l) = legSeries 0 (PowerSeries.C (freeH l)) +
        legSeries 1 (PowerSeries.C (freeH l)) by simp [comul, freeH],
        legSeries_C_apply, legSeries_C_apply]
    simp only [hs, cartanSymbol, map_sum, map_smul, hH, smul_add, smul_constant,
      Finset.sum_add_distrib, map_add]
  rw [K_eq_mk, ← hs, h.rootComul_rootLeg, extend_expSeries_of_apply _ e,
    expSeries_add_of_commute (commute_inLeg _ _), map_mul, map_mul, rootLeg_mk, rootLeg_mk,
    legSeries, legSeries, mapAlgHom_expSeries_apply, mapAlgHom_expSeries_apply]

end Canon.FormalQuantumGroup

end
