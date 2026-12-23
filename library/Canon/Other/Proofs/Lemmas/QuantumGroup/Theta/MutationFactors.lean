import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.MutationReflect
import Canon.Other.Proofs.Lemmas.QuantumGroup.ThetaSeries
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.MutationInvariance

/-!
# The scattering series of a mutated seed

Write the scattering series of `S` as `g = a * E = E * c` and that of its mutation `S'` at `i` as
`g' = a' * E' = E' * c'`, the walls being the restrictions to the axis of `i`. Then the flip of
degrees carries `c` to `a'` and `a` to `c'`: the scattering series is invariant under mutation.

## Main statements

* `Canon.QuantumSeed.IsMutationAt.exists_wallFactors`.
-/

noncomputable section

namespace Canon.QuantumSeed

open Matrix Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {S S' : QuantumSeed v F ex} {i : ex}

lemma compatCoeff_pos (S : QuantumSeed v F ex) (i : ex) : 0 < compatCoeff S.B S.Λ i := by
  rw [compatCoeff_seed]; exact S.compatDiag_pos i

lemma mul_col_eq (S : QuantumSeed v F ex) (i : ex) (l : ι) :
    (S.Λ * S.B) l i = if l = i then compatCoeff S.B S.Λ i else 0 := by
  rw [compatCoeff_seed, show S.compatDiag = S.compatible.choose from rfl,
    S.compatible.choose_spec.2 l i]
  split_ifs with h
  · rw [h]
  · rfl

lemma IsMutationAt.B_row (h : IsMutationAt i S S') (j : ex) : S'.B i j = -S.B i j := by
  simp [h.exchangeMatrix_eq, mutateExchangeMatrix_apply_row]

/-- The factors of the scattering series at the wall of `i`: bounded along the axis and obeying
the rule of the scattering series, each on its side. -/
lemma exists_ruledFactors (S : QuantumSeed v F ex) (i : ex) {g : (ex →₀ ℕ) → RatFunc ℚ}
    (hg : IsScatteringSeries S.B S.Λ g) :
    ∃ a c, a 0 = 1 ∧ c 0 = 1 ∧ g = seriesMul S.B S.Λ a (axisPart i g) ∧
      g = seriesMul S.B S.Λ (axisPart i g) c ∧
      IsSupportedIn (boundedDegrees i fun j => -S.B i j) a ∧
      IsSupportedIn (boundedDegrees i (S.B i)) c ∧
      (∀ n, offAxisDegree i n ≠ 0 → 0 ≤ seriesExponent S.B n i →
        seriesLog S.B S.Λ (middleFactor S.B S.Λ (seriesExponent S.B n) a) n =
          incomingLog S.B S.Λ n) ∧
      ∀ n, offAxisDegree i n ≠ 0 → seriesExponent S.B n i ≤ 0 →
        seriesLog S.B S.Λ (middleFactor S.B S.Λ (seriesExponent S.B n) c) n =
          incomingLog S.B S.Λ n := by
  have hE0 : axisPart i g 0 = 1 := by rw [axisPart_zero, hg.1]
  obtain ⟨E₁, hE₁, hr, hl⟩ := exists_seriesMul_eq_one S.B S.Λ hE0
  refine ⟨seriesMul S.B S.Λ g E₁, seriesMul S.B S.Λ E₁ g, ?_⟩
  have ha0 : seriesMul S.B S.Λ g E₁ 0 = 1 := by simp [seriesMul_zero_apply, hg.1, hE₁]
  have hc0 : seriesMul S.B S.Λ E₁ g 0 = 1 := by simp [seriesMul_zero_apply, hg.1, hE₁]
  have ha : g = seriesMul S.B S.Λ (seriesMul S.B S.Λ g E₁) (axisPart i g) := by
    rw [seriesMul_assoc, hl, seriesMul_one]
  have hc : g = seriesMul S.B S.Λ (axisPart i g) (seriesMul S.B S.Λ E₁ g) := by
    rw [← seriesMul_assoc, hr, one_seriesMul]
  obtain ⟨hqa, hqc⟩ :=
    hg.isSupportedIn_boundedDegrees S.Λ_skew (compatCoeff_pos S i) (mul_col_eq S i) ha hc
  refine ⟨ha0, hc0, ha, hc, hqa, hqc, fun n hn hs => ?_, fun n hn hs => ?_⟩
  · refine hg.seriesLog_middleFactor_right S.Λ_skew ha0 ha hn ?_
    rw [seriesPairing_seed]
    exact mul_nonneg hs (S.compatDiag_pos i).le
  · refine hg.seriesLog_middleFactor_left S.Λ_skew hc0 hc hn ?_
    rw [seriesPairing_seed]
    exact mul_nonpos_of_nonpos_of_nonneg hs (S.compatDiag_pos i).le

/-- Mutation invariance of the scattering series: the flips of degrees carry the factors of `g`
at the wall of `i` to those of `g'`. -/
theorem IsMutationAt.exists_wallFactors (h : IsMutationAt i S S')
    {g g' : (ex →₀ ℕ) → RatFunc ℚ} (hg : IsScatteringSeries S.B S.Λ g)
    (hg' : IsScatteringSeries S'.B S'.Λ g') :
    ∃ a c, a 0 = 1 ∧ c 0 = 1 ∧ g = seriesMul S.B S.Λ a (axisPart i g) ∧
      g = seriesMul S.B S.Λ (axisPart i g) c ∧
      IsSupportedIn (boundedDegrees i (S'.B i)) a ∧ IsSupportedIn (boundedDegrees i (S.B i)) c ∧
      g' = seriesMul S'.B S'.Λ
        (transportSeries (boundedDegrees i (S.B i)) (flipDegree i (axisBound (S.B i))) c)
        (axisPart i g') ∧
      g' = seriesMul S'.B S'.Λ (axisPart i g')
        (transportSeries (boundedDegrees i (S'.B i)) (flipDegree i (axisBound (S'.B i))) a) := by
  have hrow : ∀ W W' : QuantumSeed v F ex, IsMutationAt i W W' →
      (fun j => -W.B i j) = W'.B i := fun W W' hW => funext fun j => (hW.B_row j).symm
  obtain ⟨a, c, ha0, hc0, ha, hc, hqa, hqc, hra, hrc⟩ := exists_ruledFactors S i hg
  obtain ⟨a', c', ha'0, hc'0, ha', hc', hqa', hqc', hra', hrc'⟩ := exists_ruledFactors S' i hg'
  rw [hrow S S' h] at hqa
  rw [hrow S' S h.symm] at hqa'
  have hT : seriesMul S'.B S'.Λ
      (transportSeries (boundedDegrees i (S.B i)) (flipDegree i (axisBound (S.B i))) c)
      (axisPart i g') =
      seriesMul S'.B S'.Λ (axisPart i g')
        (transportSeries (boundedDegrees i (S'.B i)) (flipDegree i (axisBound (S'.B i))) a) := by
    have e := transportSeries_mul_axis_comm (E' := axisPart i g') S.Λ_skew (mul_col_eq S i)
      S'.Λ_skew (mul_col_eq S' i) (h.compatibility_diag i) (S.B_self i) h.B_row
      (fun p hp => eq_single_of_axisPart_ne_zero hp) (by rw [axisPart_zero, hg.1])
      (by rw [axisSeries_axisPart]
          exact rescale_axisSeries _ _ i S.Λ_skew (compatCoeff_pos S i).ne' hg)
      (fun p hp => eq_single_of_axisPart_ne_zero hp)
      (by rw [axisSeries_axisPart]
          exact rescale_axisSeries _ _ i S'.Λ_skew (compatCoeff_pos S' i).ne' hg')
      (ha.symm.trans hc) ((hrow S S' h).symm ▸ hqa) hqc
    rw [hrow S S' h] at e
    exact e
  obtain ⟨e1, e2⟩ := h.transportSeries_eq_of_rules hqa hqc hqa' hqc' ha0 hc0 ha'0 hc'0 hra hrc
    hra' hrc' (E' := axisPart i g') (fun p hp => eq_single_of_axisPart_ne_zero hp)
    (by rw [axisPart_zero, hg'.1]) hT (ha'.symm.trans hc')
  exact ⟨a, c, ha0, hc0, ha, hc, hqa, hqc, e1.symm ▸ ha', e2.symm ▸ hc'⟩

end Canon.QuantumSeed
