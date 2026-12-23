import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.TransportStep

/-!
# The wall of the scattering series and the lead of a mutated expansion

The restriction of the scattering series to the axis of a mutable index obeys the functional
equation used to cross that wall. After crossing, the exponents of the expansion in the mutated
seed again lie above a single exponent.

## Main results

* `Canon.QuantumSeed.IsScatteringSeries.isWallSeries`;
* `Canon.QuantumSeed.IsMutationAt.exists_lead`.
-/

noncomputable section

namespace Canon.QuantumSeed

open Matrix Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {S S' : QuantumSeed v F ex} {i : ex}

/-- The part of the scattering series on the axis of `i` is a series of the wall of `i`. -/
theorem IsScatteringSeries.isWallSeries {g E : (ex →₀ ℕ) → RatFunc ℚ}
    (hg : IsScatteringSeries S.B S.Λ g) (hsupp : ∀ p, E p ≠ 0 → p = Finsupp.single i (p i))
    (haxis : axisSeries i E = axisSeries i g) : S.IsWallSeries i E := by
  classical
  have hd : compatCoeff S.B S.Λ i = S.compatDiag i := compatCoeff_seed S i
  have h0 : E 0 = 1 := by
    have := congrArg (PowerSeries.coeff 0) haxis
    simpa [coeff_axisSeries, hg.1] using this
  have hx : ∀ (x : ι → ℤ) (l : ℕ), seriesPairing S.B S.Λ (Finsupp.single i l) x =
      (l : ℤ) * (x i * S.compatDiag i) := fun x l => by
    rw [seriesPairing_single, seriesPairing_seed]
  refine ⟨h0, fun x hxi => funext fun p => ?_, fun x hxi => ?_⟩
  · rcases eq_or_ne (E p) 0 with h | h
    · simp [seriesTwist, h]
    · rw [seriesTwist, hsupp p h, hx, hxi]
      simp
  set c : RatFunc ℚ := ((qUnit ^ S.compatDiag i : (RatFunc ℚ)ˣ) : RatFunc ℚ)
  set p1 : (ex →₀ ℕ) → RatFunc ℚ :=
    seriesMonomial 0 + c • seriesMonomial (Finsupp.single i 1)
  funext p
  by_cases hp : p = Finsupp.single i (p i)
  swap
  · have hE : E p = 0 := by_contra fun h => hp (hsupp p h)
    rw [seriesTwist, hE, mul_zero]
    refine (Finset.sum_eq_zero fun q hq => ?_).symm
    by_contra hne
    have h1 : p1 q.1 ≠ 0 := fun e => hne (by simp [e])
    have h2 : E q.2 ≠ 0 := fun e => hne (by simp [e])
    obtain ⟨l, hl⟩ : ∃ l, q.1 = Finsupp.single i l := by
      rcases eq_or_ne q.1 0 with e | e
      · exact ⟨0, by rw [e, Finsupp.single_zero]⟩
      · refine ⟨1, by_contra fun e' => h1 ?_⟩
        simp [p1, seriesMonomial, e, e']
    refine hp ?_
    have hq' : q.1 + q.2 = p := by simpa using hq
    rw [← hq', hl, hsupp _ h2, ← Finsupp.single_add, Finsupp.single_eq_same]
  have key : axisSeries i (seriesTwist S.B S.Λ x E) =
      axisSeries i (seriesMul S.B S.Λ p1 E) := by
    have hP : axisSeries i p1 = 1 + PowerSeries.C (wallUnit S.B S.Λ i) * PowerSeries.X := by
      ext l
      rcases l with _ | _ | l <;>
        simp [coeff_axisSeries, p1, c, seriesMonomial, hd, PowerSeries.coeff_one]
    have ht : axisSeries i (seriesTwist S.B S.Λ x E) =
        PowerSeries.rescale (wallUnit S.B S.Λ i ^ 2) (axisSeries i g) := by
      ext l
      rw [coeff_axisSeries, PowerSeries.coeff_rescale, ← haxis, coeff_axisSeries, seriesTwist, hx,
        hxi, show -2 * ((l : ℤ) * (-1 * S.compatDiag i)) =
          compatCoeff S.B S.Λ i * ((2 * l : ℕ) : ℤ) by rw [hd]; push_cast; ring,
        zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val, pow_mul]
    rw [ht, axisSeries_mul _ _ i S.Λ_skew, hP, haxis,
      rescale_axisSeries _ _ i S.Λ_skew (by rw [hd]; exact (S.compatDiag_pos i).ne') hg]
  have := congrArg (PowerSeries.coeff (p i)) key
  rwa [coeff_axisSeries, coeff_axisSeries, ← hp] at this

/-- Exponents which go into `m + B n` under the map of exponents lie above one exponent in the
mutated seed. -/
theorem IsMutationAt.exists_lead (h : IsMutationAt i S S') (m : ι → ℤ) (t : Finset (ι → ℤ))
    (ht : ∀ α ∈ t, ∃ n, S.exchangeMap i α = m + seriesExponent S.B n) :
    ∃ m', ∀ α ∈ t, ∃ n, α = m' + seriesExponent S'.B n := by
  classical
  choose! a ha using ht
  set t₀ : ℕ := t.sup fun α => a α i with ht₀
  refine ⟨S.exchangeMap i m + (t₀ : ℤ) • (fun l => S.B l i), fun α hα => ?_⟩
  have hle : a α i ≤ t₀ := ht₀ ▸ Finset.le_sup (f := fun α => a α i) hα
  set n₀ := (a α).erase i with hn₀
  refine ⟨flipDegree i (axisBound (S.B i)) n₀ + Finsupp.single i (t₀ - a α i), ?_⟩
  have hb : n₀ ∈ boundedDegrees i (S.B i) := by
    rw [mem_boundedDegrees, hn₀, Finsupp.erase_same]
    exact Nat.zero_le _
  have hcol : (fun l => S'.B l i) = -fun l => S.B l i := by
    funext l; simp [h.exchangeMatrix_eq, mutateExchangeMatrix_apply_col]
  have e : α = S.exchangeMap i (m + (seriesExponent S.B n₀ +
      seriesExponent S.B (Finsupp.single i (a α i)))) := by
    rw [← seriesExponent_add, hn₀, Finsupp.erase_add_single, ← ha α hα, exchangeMap_involutive]
  conv_lhs => rw [e]
  rw [S.exchangeMap_add, S.exchangeMap_add, seriesExponent_add, h.seriesExponent_flipDegree hb,
    seriesExponent_single, seriesExponent_single,
    S.exchangeMap_of_eq_zero i (γ := (a α i : ℤ) • fun l => S.B l i) (by simp), hcol,
    Nat.cast_sub hle, smul_neg, sub_smul]
  abel

end Canon.QuantumSeed
