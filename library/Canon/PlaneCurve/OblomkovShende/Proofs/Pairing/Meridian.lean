/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Pairing.LowestTerm
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.LinkLaw

/-!
# The pairing with the Schur functions of one degree separates

A combination of Schur functions of degree `n` whose pairings with all Schur functions vanish is
zero, the matrix of the pairings within degree `n` being nonsingular already at `A = 0`.

## Main results

* `SkeinStructure.PlaneCurve.eq_zero_of_forall_schur`.
-/

open SymmetricFunction (schur)

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {K : Type} [Field K] {v s : Kˣ} (R : SkeinReading K v s)

/-- **The pairings with the Schur functions separate the combinations of one degree.** -/
theorem eq_zero_of_forall_schur (n : ℕ) (a : YoungDiagram →₀ K)
    (ha : ∀ μ ∈ a.support, μ.cells.card = n)
    (h : ∀ ν, (a.sum fun μ r => r *
      R.read (evalSeries (twistSeries (PowerSeries.C (schur ℤ μ * schur ℤ ν))))) = 0) :
    a = 0 := by
  classical
  have : Fintype {μ : YoungDiagram // μ.cells.card = n} :=
    (YoungDiagram.finite_setOf_card n).fintype
  let B : Matrix {μ : YoungDiagram // μ.cells.card = n} {μ : YoungDiagram // μ.cells.card = n}
      (PowerSeries (Polynomial ℤ)) :=
    fun μ ν => evalSeries (twistSeries (PowerSeries.C (schur ℤ μ.1 * schur ℤ ν.1)))
  have hdet : B.det ≠ 0 := fun h0 => det_pairingMatrix_ne_zero n (by
    rw [show pairingMatrix n = (PowerSeries.map (Polynomial.evalRingHom (0 : ℤ))).mapMatrix B from
      rfl, ← RingHom.map_det, h0, map_zero])
  have hdetK : (R.read.mapMatrix B).det ≠ 0 := by
    rwa [← RingHom.map_det, map_ne_zero_iff _ R.read_injective]
  have hvec := Matrix.eq_zero_of_vecMul_eq_zero hdetK (v := fun μ => a μ.1) <| funext fun ν => by
    have hsum : ∀ f : YoungDiagram → K,
        ∑ μ : {μ : YoungDiagram // μ.cells.card = n}, a μ.1 * f μ.1 =
          a.sum fun μ r => r * f μ := fun f => by
      rw [Finsupp.sum, ← Finset.sum_subtype_of_mem (fun μ => a μ * f μ) ha]
      refine (Finset.sum_subset (Finset.subset_univ _) fun μ _ hμ => ?_).symm
      rw [Finset.mem_subtype, Finsupp.mem_support_iff, not_not] at hμ
      rw [hμ, zero_mul]
    exact (hsum fun μ => R.read (evalSeries (twistSeries
      (PowerSeries.C (schur ℤ μ * schur ℤ ν.1))))).trans (h ν.1)
  ext μ
  by_cases hμ : μ.cells.card = n
  · exact congrFun hvec ⟨μ, hμ⟩
  · exact Finsupp.notMem_support_iff.1 fun hm => hμ (ha μ hm)

end SkeinStructure.PlaneCurve
