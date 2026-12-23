import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.MixedTwistValues
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.PlatMembership
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.RootValue

/-!
# The range of the slot pairings and the completion of the partial evaluations

When the tables of twist forms and of quantum traces are integral on the even monomials and
Laurent on the even part of the mixed form, the pairings of an element of the mixed completion of
the plain core with these tables are values of elements of the Habiro ring in `v`, and its partial
evaluations lie in the mixed completion in one leg.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.mem_range_seriesValue_slotPairing`: the pairings.
* `Canon.FormalQuantumGroup.IsStandardData.exists_partialPairing_mem_mixedCompletion`: the partial
  evaluations.
-/

noncomputable section

open PowerSeries

namespace Canon.FormalQuantumGroup.IsStandardData

open BottomTangleDiagram (slotTable)

variable {I : Type} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}
  (h : IsStandardData D d w) {n : ℕ}

variable {x : RootPower D.a d n} (hx : x ∈ evenPlainMixedCompletion D d w n)
  {c : (Fin n → PBWIndex w) → PowerSeries ℂ}
  (hc : IsAdicNull (X : PowerSeries ℂ) c)
  (hsum : HasAdicSum (X : PowerSeries ℂ) (fun K ↦ c K • coreTensorBasis D d w h K) x)

include h hx hsum in
/-- The pairing with integral tables in all slots is a value of the Habiro ring in `v`. -/
theorem mem_range_seriesValue_tensorPairing {f : Fin n → PBWIndex w → PowerSeries ℂ}
    (hf : ∀ j, IsIntegralTable h (evenMonomial D d w) (pbwScaleRoot D) (f j)) :
    tensorPairing hc f ∈ (HabiroRing.seriesValue (constantCoeff_parameterHom_T 1)).range :=
  mem_range_seriesValue_of_slotValues h (linearIndependent_braidedBasis_evenMonomial h 0) hf
    (mixedCompletion_le hx) hsum (hasAdicSum_tensorPairing hc f)

include h hx hsum in
/-- Integral and Laurent tables in all slots but one leave an element of the mixed completion in
one leg, with the partially paired coefficients. -/
theorem exists_hasAdicSum_partialPairing_mem (i : Fin n)
    {f : Fin n → PBWIndex w → PowerSeries ℂ}
    (hint : ∀ j, j ≠ i → IsIntegralTable h (evenMonomial D d w) (pbwScaleRoot D) (f j))
    (hlau : ∀ j, j ≠ i → IsLaurentTable h (evenMixedMonomial D d w) (f j)) :
    ∃ y ∈ evenPlainMixedCompletion D d w 1, HasAdicSum (X : PowerSeries ℂ)
      (fun K ↦ partialPairing hc f i K • coreTensorBasis D d w h fun _ : Fin 1 ↦ K) y := by
  classical
  -- the exponents of `t` in the coefficients, cut off by the degrees
  let deg : (Fin n → PBWIndex w) → ℕ := fun K ↦ ∑ j, (K j).degree
  let e : (Fin n → PBWIndex w) → ℕ := fun K ↦
    Nat.findGreatest (fun N ↦ (X : PowerSeries ℂ) ^ N ∣ c K) (deg K)
  have he : ∀ N, {K | e K < N}.Finite := fun N ↦ by
    refine ((finite_degree_lt (w := w) (n := n) N).union (hc N)).subset
      fun K (hK : e K < N) ↦ ?_
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_not] at hn
    have hN : N ≤ e K :=
      Nat.le_findGreatest (P := fun N ↦ (X : PowerSeries ℂ) ^ N ∣ c K) hn.1 hn.2
    omega
  choose r hr using fun K ↦ (Nat.findGreatest_spec (P := fun N ↦ (X : PowerSeries ℂ) ^ N ∣ c K)
    (Nat.zero_le (deg K)) (by simp) : (X : PowerSeries ℂ) ^ e K ∣ c K)
  obtain ⟨y, hy⟩ := exists_hasAdicSum e he fun K ↦
    (r K * ∏ j ∈ Finset.univ.erase i, f j (K j)) • coreTensorBasis D d w h fun _ : Fin 1 ↦ K i
  replace hy : HasAdicSum (X : PowerSeries ℂ) (fun K ↦ (c K * ∏ j ∈ Finset.univ.erase i,
      f j (K j)) •
      coreTensorBasis D d w h fun _ : Fin 1 ↦ K i) y := by
    convert hy using 2 with K
    rw [smul_smul, ← mul_assoc, ← hr]
  refine ⟨y, h.mem_mixedCompletion_of_slotValues h.exists_X_pow_smul_evenMixedMonomial_mem i hint
    hlau hx hsum hy, hasAdicSum_partialPairing hc f i _ ?_⟩
  simpa only [smul_smul] using hy

variable (t : ℤˣ → PBWIndex w → PowerSeries ℂ) (tr : (I → ℕ) → PBWIndex w → PowerSeries ℂ)
  (ε : Fin n → ℤˣ) (s : Set (I → ℕ))

include h hx hsum in
/-- **The range of the slot pairings.** -/
theorem mem_range_seriesValue_slotPairing
    (ht : ∀ e, IsIntegralTable h (evenMonomial D d w) (pbwScaleRoot D) (t e))
    (htr : ∀ l ∈ s, IsIntegralTable h (evenMonomial D d w) (pbwScaleRoot D) (tr l))
    (a : Fin n → Option (I → ℕ)) (ha : ∀ j, a j = none ∨ ∃ l ∈ s, a j = some l) :
    slotPairing hc (slotTable t tr ε) a ∈
      (HabiroRing.seriesValue (constantCoeff_parameterHom_T 1)).range :=
  h.mem_range_seriesValue_tensorPairing hx hc hsum fun j ↦ by
    rcases ha j with e | ⟨l, hl, e⟩ <;> rw [e]
    exacts [ht _, htr l hl]

include h hx hsum in
/-- **The completion of the partial evaluations**, with colours before the slot and twist forms
from it on. -/
theorem exists_partialPairing_mem_mixedCompletion
    (ht : ∀ e, IsIntegralTable h (evenMonomial D d w) (pbwScaleRoot D) (t e))
    (ht' : ∀ e, IsLaurentTable h (evenMixedMonomial D d w) (t e))
    (htr : ∀ l ∈ s, IsIntegralTable h (evenMonomial D d w) (pbwScaleRoot D) (tr l))
    (htr' : ∀ l ∈ s, IsLaurentTable h (evenMixedMonomial D d w) (tr l))
    (i : Fin n) (a : Fin n → Option (I → ℕ)) (hlt : ∀ j < i, ∃ l ∈ s, a j = some l)
    (hge : ∀ j, i ≤ j → a j = none) :
    ∃ y ∈ evenPlainMixedCompletion D d w 1, HasAdicSum (X : PowerSeries ℂ)
      (fun K ↦ partialPairing hc (fun j ↦ slotTable t tr ε j (a j)) i K •
        coreTensorBasis D d w h fun _ : Fin 1 ↦ K) y := by
  refine h.exists_hasAdicSum_partialPairing_mem hx hc hsum i (fun j hj ↦ ?_) fun j hj ↦ ?_ <;>
    rcases lt_or_gt_of_ne hj with hj | hj
  · obtain ⟨l, hl, e⟩ := hlt j hj; rw [e]; exact htr l hl
  · rw [hge j hj.le]; exact ht _
  · obtain ⟨l, hl, e⟩ := hlt j hj; rw [e]; exact htr' l hl
  · rw [hge j hj.le]; exact ht' _

end Canon.FormalQuantumGroup.IsStandardData

end
