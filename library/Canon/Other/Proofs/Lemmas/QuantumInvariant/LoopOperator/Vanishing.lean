import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.LoopValue

/-!
# A combination that pairs to zero has values of low order zero

If a combination of loop words pairs to zero to high order with all words of squares among the
strands, then the combination of the values of the loops vanishes to a given order for every number
of strands: positivity settles the numbers up to that order, and the recursion settles the rest.
How high the order of the hypothesis has to be does not depend on the combination.

## Main results

* `Canon.LoopOperator.exists_forall_coeff_sum_loopValue_eq_zero`.
-/

noncomputable section

open Matrix Finset PowerSeries

namespace Canon.LoopOperator

variable {g : ℕ}

/-- A word of positive squares among the strands, on the positions of strands and loops. -/
def strandSquares (N k : ℕ) (l : List ℕ) (hl : ∀ p ∈ l, p + 1 < N) : BraidWord (N + k) :=
  (outerSquares N l).pmap (fun x h => (⟨x.1, h⟩, x.2)) fun x hx => by
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    simp at hx
    subst hx
    have := hl q hq
    simp only
    omega

/-- The letters of a word of squares. -/
theorem strandSquares_map_val (N k : ℕ) (l : List ℕ) (hl : ∀ p ∈ l, p + 1 < N) :
    (strandSquares N k l hl).map (Prod.map Fin.val id) = outerSquares N l := by
  rw [strandSquares, List.map_pmap]
  exact List.pmap_eq_self.2 fun _ _ => rfl

/-- The bracket pairing of a loop word with a word of squares. -/
def squarePairing {k : ℕ} (S : Fin k → Finset (Fin g)) (n : Fin g → ℕ) (l : List ℕ)
    (hl : ∀ p ∈ l, p + 1 < ∑ i, n i) : ℂ⟦X⟧ :=
  ClosureTrace.axisTrace seriesParameter (ClosureTrace.bracketMatrix seriesParameter
    (loopWord S n ++ strandSquares (∑ i, n i) k l hl))

/-- Pairing to zero to high order with all words of squares makes the value of low order zero. -/
theorem exists_forall_coeff_sum_loopValue_eq_zero (d : ℕ) :
    ∃ M₀ : ℕ, ∀ (J : Type) [Fintype J] (k : J → ℕ) (S : ∀ j, Fin (k j) → Finset (Fin g))
      (c : J → ℂ⟦X⟧) (M : ℕ), M₀ ≤ M →
      (∀ n l hl, 2 ≤ ∑ i, n i →
        PowerSeries.X ^ M ∣ ∑ j, c j * squarePairing (S j) n l hl) →
      ∀ v : Fin g → Bool → ℂ, (∀ i, star (v i) ⬝ᵥ v i = 1) →
        ∀ n, 2 ≤ ∑ i, n i → coeff d (∑ j, c j * loopValue (S j) v n) = 0 := by
  choose L hL using exists_coeff_eq_zero
  refine ⟨2 * d + 1 + (range (g * (d + 2) + 1)).sup L, fun J _ k S c M hM h v hv n hn2 => ?_⟩
  suffices H : ∀ m n, 2 ≤ ∑ i, n i → ∑ i, n i = m →
      PowerSeries.X ^ (d + 1) ∣ ∑ j, c j * loopValue (S j) v n from
    X_pow_dvd_iff.1 (H _ n hn2 rfl) d d.lt_succ_self
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro n h2 hn
  by_cases hbig : ∃ e, d + 2 < n e
  · obtain ⟨e, he⟩ := hbig
    obtain ⟨U, -, hU⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin (n e))))
      (n := d + 1) (by simp; omega)
    have hsum : PowerSeries.X ^ (d + 1) ∣ ∑ V ∈ U.powerset,
        (-1 : ℂ⟦X⟧) ^ (U.card - V.card) *
          ∑ j, c j * loopValue (S j) v (withStrands n e (n e - U.card + V.card)) := by
      simp only [mul_sum]
      rw [Finset.sum_comm]
      refine dvd_sum fun j _ => ?_
      simp only [mul_left_comm ((-1 : ℂ⟦X⟧) ^ _)]
      rw [← mul_sum]
      exact dvd_mul_of_dvd_right
        (X_pow_dvd_sum_loopValue (S j) n e U d (hU ▸ d.lt_succ_self) hv) _
    rw [← Finset.add_sum_erase _ _ (mem_powerset_self U)] at hsum
    have hrest : PowerSeries.X ^ (d + 1) ∣ ∑ V ∈ U.powerset.erase U,
        (-1 : ℂ⟦X⟧) ^ (U.card - V.card) *
          ∑ j, c j * loopValue (S j) v (withStrands n e (n e - U.card + V.card)) := by
      refine dvd_sum fun V hV => dvd_mul_of_dvd_right ?_ _
      obtain ⟨hne, hVU⟩ := mem_erase.1 hV
      have hlt : V.card < U.card :=
        card_lt_card ((mem_powerset.1 hVU).ssubset_of_ne hne)
      have hsum : ∑ i, withStrands n e (n e - U.card + V.card) i + U.card = m + V.card := by
        rw [← hn, withStrands, Finset.sum_update_of_mem (mem_univ e),
          ← Finset.add_sum_erase univ n (mem_univ e), Finset.sdiff_singleton_eq_erase]
        omega
      have hle : n e ≤ m := hn ▸ Finset.single_le_sum (fun i _ => Nat.zero_le _) (mem_univ e)
      exact ih _ (by omega) _ (by omega) rfl
    simpa [withStrands, hU, Nat.sub_add_cancel (show d + 1 ≤ n e by omega)] using
      (dvd_add_left hrest).1 hsum
  · push Not at hbig
    have hN : ∑ i, n i ≤ g * (d + 2) :=
      (sum_le_sum fun i _ => hbig i).trans_eq (by simp)
    have hLN : L (∑ i, n i) ≤ (range (g * (d + 2) + 1)).sup L := le_sup (by simpa using hN)
    set T : Matrix (Fin (∑ i, n i) → Bool) (Fin (∑ i, n i) → Bool) ℂ⟦X⟧ :=
      ∑ j, c j • loopTrace seriesParameter (k j) (levelProd seriesParameter ((∑ i, n i) + k j)
        (revLevels ((∑ i, n i) + k j) (loopLevels (S j) n))) with hT
    have hmem : T ∈ cupCapAlgebra seriesParameter (∑ i, n i) :=
      sum_mem fun j _ => Subalgebra.smul_mem _ (loopTrace_mem seriesParameter (k j) _
        (levelProd_mem seriesParameter _ _)) _
    have hpair : ∀ P ∈ Submonoid.closure (crossingSquares seriesParameter (∑ i, n i)),
        PowerSeries.X ^ M ∣ (diagonal (positionWeight seriesParameter _) * (T * P)).trace := by
      intro P hP
      obtain ⟨l, hl, rfl⟩ := exists_levelProd_squareLevels seriesParameter hP
      convert h n l hl h2 using 1
      simp only [hT, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
        Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, squarePairing]
      refine sum_congr rfl fun j _ => ?_
      rw [axisTrace_bracketMatrix_squares seriesParameter (loopWord (S j) n) l hl _
        (strandSquares_map_val _ _ l hl), loopWord_map_val]
    refine X_pow_dvd_iff.2 fun a ha => ?_
    have h0 : ∀ s t, coeff a (T s t) = 0 := hL _ T hmem M hpair a (by omega)
    set Ψ : (Fin (∑ i, n i) → Bool) → ℂ := fun s => ∏ q, v ((strandNumber n).symm q).1 (s q)
    calc coeff a (∑ j, c j * loopValue (S j) v n)
        = ∑ s, ∑ t, star (Ψ s) * Ψ t * coeff a (T s t) := by
          simp only [hT, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, coeff_mul,
            ← sum_state_loopTrace _ v hv n, Ψ, mul_sum]
          symm
          rw [Finset.sum_comm_cycle]
          refine sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm_cycle]
          exact sum_congr rfl fun p _ => sum_congr rfl fun s _ => sum_congr rfl fun t _ =>
            mul_left_comm _ _ _
      _ = 0 := by simp [h0]

end Canon.LoopOperator
