import Canon.Other.Proofs.Lemmas.QuantumGroup.Scattering.RankOne
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.SeriesAlgebra

/-!
# Scattering series with two mutable indices

With two mutable indices `i` and `j`, the pairing of `e_i` with `B e_j` negative, the scattering
series is the product of its restrictions to the two axes, in this order. So at a point pairing
negatively with `e_i` and positively with `e_j` its left factor is the restriction to the first.
-/

noncomputable section

namespace Canon.QuantumSeed

open Matrix Finset PowerSeries

variable {ι : Type*} [Fintype ι] {ex : Finset ι} (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ)
  {i j : ex} {g : (ex →₀ ℕ) → RatFunc ℚ}

open Classical in
/-- The part of a series in the multiples of the `i`-th unit vector. -/
def axisPart (i : ex) (f : (ex →₀ ℕ) → RatFunc ℚ) (n : ex →₀ ℕ) : RatFunc ℚ :=
  if n = Finsupp.single i (n i) then f n else 0

omit [Fintype ι] in
lemma axisPart_single (f : (ex →₀ ℕ) → RatFunc ℚ) (i : ex) (l : ℕ) :
    axisPart i f (Finsupp.single i l) = f (Finsupp.single i l) := by
  simp [axisPart]

omit [Fintype ι] in
lemma axisPart_zero (f : (ex →₀ ℕ) → RatFunc ℚ) (i : ex) : axisPart i f 0 = f 0 := by
  simp [axisPart]

omit [Fintype ι] in
lemma eq_single_of_axisPart_ne_zero {f : (ex →₀ ℕ) → RatFunc ℚ} {n : ex →₀ ℕ}
    (h : axisPart i f n ≠ 0) : n = Finsupp.single i (n i) := by
  by_contra h'; exact h (if_neg h')

omit [Fintype ι] in
lemma axisSeries_axisPart (f : (ex →₀ ℕ) → RatFunc ℚ) (i : ex) :
    axisSeries i (axisPart i f) = axisSeries i f := by
  ext l; simp [coeff_axisSeries, axisPart_single]

lemma seriesPairing_axis_lt {f : (ex →₀ ℕ) → RatFunc ℚ} {x : ι → ℤ}
    (hx : seriesPairing B Λ (Finsupp.single i 1) x < 0) {n : ex →₀ ℕ} (hn : n ≠ 0)
    (h : axisPart i f n ≠ 0) : seriesPairing B Λ n x < 0 := by
  have e := eq_single_of_axisPart_ne_zero h
  have : n i ≠ 0 := fun h0 => hn (by rw [e, h0, Finsupp.single_zero])
  rw [e, seriesPairing_single]
  exact mul_neg_of_pos_of_neg (by omega) hx

lemma seriesPairing_axis_gt {f : (ex →₀ ℕ) → RatFunc ℚ} {x : ι → ℤ}
    (hx : 0 < seriesPairing B Λ (Finsupp.single i 1) x) {n : ex →₀ ℕ} (hn : n ≠ 0)
    (h : axisPart i f n ≠ 0) : 0 < seriesPairing B Λ n x := by
  have e := eq_single_of_axisPart_ne_zero h
  have : n i ≠ 0 := fun h0 => hn (by rw [e, h0, Finsupp.single_zero])
  rw [e, seriesPairing_single]
  exact mul_pos (by omega) hx

lemma seriesPairing_axis_eq {f : (ex →₀ ℕ) → RatFunc ℚ} {x : ι → ℤ}
    (hx : seriesPairing B Λ (Finsupp.single i 1) x = 0) {n : ex →₀ ℕ}
    (h : axisPart i f n ≠ 0) : seriesPairing B Λ n x = 0 := by
  rw [eq_single_of_axisPart_ne_zero h, seriesPairing_single, hx, mul_zero]

lemma seriesLog_one (n : ex →₀ ℕ) : seriesLog B Λ seriesOne n = 0 := by
  classical
  refine Finset.sum_eq_zero fun k hk => ?_
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by simp at hk; omega⟩
  simp [seriesPow, seriesMul]

/-- On a unit vector axis the logarithm of the restriction of the scattering series is that of
the incoming wall. -/
lemma seriesLog_axisPart (hΛ : ∀ i j, Λ i j = -Λ j i) (hg : IsScatteringSeries B Λ g) (i : ex)
    {l : ℕ} (hl : l ≠ 0) :
    seriesLog B Λ (axisPart i g) (Finsupp.single i l) = incomingLog B Λ (Finsupp.single i l) := by
  obtain ⟨a, b, c, hf, h⟩ := hg.2 (Finsupp.single i l) (by simp [hl])
  have ha : axisSeries i a = 1 := axisSeries_eq_one i hf.left_zero fun p hp => by
    by_contra h
    have := hf.left_neg _ (by simp [hp]) h
    rw [seriesPairing_single_exponent B Λ i hΛ] at this
    exact lt_irrefl 0 this
  have hc : axisSeries i c = 1 := axisSeries_eq_one i hf.right_zero fun p hp => by
    by_contra h
    have := hf.right_pos _ (by simp [hp]) h
    rw [seriesPairing_single_exponent B Λ i hΛ] at this
    exact lt_irrefl 0 this
  have hb : axisSeries i b = axisSeries i (axisPart i g) := by
    rw [axisSeries_axisPart, hf.eq_mul, axisSeries_mul B Λ i hΛ, axisSeries_mul B Λ i hΛ, ha, hc,
      one_mul, mul_one]
  rw [← h, seriesLog, seriesLog]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← coeff_axisSeries i (seriesPow B Λ _ k), ← coeff_axisSeries i (seriesPow B Λ _ k),
    axisSeries_pow B Λ i hΛ, axisSeries_pow B Λ i hΛ, axisSeries_sub, axisSeries_sub, hb]

/-- With two mutable indices the scattering series is the product of its two axis parts. -/
theorem IsScatteringSeries.eq_axisPart_mul (hg : IsScatteringSeries B Λ g)
    (hΛ : ∀ i j, Λ i j = -Λ j i) (hex : ∀ l : ex, l = i ∨ l = j) (hij : i ≠ j)
    (hneg : seriesPairing B Λ (Finsupp.single i 1) (seriesExponent B (Finsupp.single j 1)) < 0) :
    g = seriesMul B Λ (axisPart i g) (axisPart j g) := by
  classical
  have hi0 : axisPart i g 0 = 1 := by rw [axisPart_zero, hg.1]
  have hj0 : axisPart j g 0 = 1 := by rw [axisPart_zero, hg.1]
  have hji : 0 <
      seriesPairing B Λ (Finsupp.single j 1) (seriesExponent B (Finsupp.single i 1)) := by
    have h := seriesPairing_self B Λ hΛ (Finsupp.single i 1 + Finsupp.single j 1)
    rw [seriesExponent_add, seriesPairing_add, seriesPairing_add_right, seriesPairing_add_right,
      seriesPairing_self B Λ hΛ, seriesPairing_self B Λ hΛ] at h
    omega
  have hn : ∀ n : ex →₀ ℕ, n = Finsupp.single i (n i) + Finsupp.single j (n j) := fun n => by
    ext l; rcases hex l with rfl | rfl <;> simp [hij, hij.symm]
  have hexp : ∀ (l : ex) (p : ℕ), seriesExponent B (Finsupp.single l p) =
      (p : ℤ) • seriesExponent B (Finsupp.single l 1) := fun l p => by
    induction p with
    | zero => simp [seriesExponent]; ext; simp [Matrix.mulVec, dotProduct]
    | succ p ih =>
      rw [Finsupp.single_add, seriesExponent_add, ih]; push_cast; rw [add_smul, one_smul]
  have hxi : ∀ n, seriesPairing B Λ (Finsupp.single i 1) (seriesExponent B n) =
      (n j : ℤ) *
        seriesPairing B Λ (Finsupp.single i 1) (seriesExponent B (Finsupp.single j 1)) :=
          fun n => by
    conv_lhs => rw [hn n, seriesExponent_add, seriesPairing_add_right,
      seriesPairing_single_exponent B Λ i hΛ, zero_add, hexp j]
    rw [seriesPairing, smul_dotProduct]; rfl
  have hxj : ∀ n, seriesPairing B Λ (Finsupp.single j 1) (seriesExponent B n) =
      (n i : ℤ) *
        seriesPairing B Λ (Finsupp.single j 1) (seriesExponent B (Finsupp.single i 1)) :=
          fun n => by
    conv_lhs => rw [hn n, seriesExponent_add, seriesPairing_add_right,
      seriesPairing_single_exponent B Λ j hΛ, add_zero, hexp i]
    rw [seriesPairing, smul_dotProduct]; rfl
  refine (existsUnique_isScatteringSeries B Λ hΛ).unique hg
    ⟨by rw [seriesMul_zero_apply, hi0, hj0, one_mul], fun n hn0 => ?_⟩
  have h1 : seriesOne (ex := ex) 0 = 1 := by simp [seriesOne]
  have hone : ∀ {k : ex →₀ ℕ}, k ≠ 0 → seriesOne k ≠ 0 → False := fun hk h => h (if_neg hk)
  by_cases hj : n j = 0
  · have hi : n i ≠ 0 := fun h => hn0 (by rw [hn n, h, hj]; simp)
    have e : n = Finsupp.single i (n i) := by
      conv_lhs => rw [hn n, hj, Finsupp.single_zero, add_zero]
    refine ⟨seriesOne, axisPart i g, axisPart j g, ⟨h1, hi0, hj0, fun k hk h => (hone hk h).elim,
      fun k _ h => seriesPairing_axis_eq B Λ (by rw [hxi, hj]; simp) h,
      fun k hk h => seriesPairing_axis_gt B Λ (by rw [hxj]; exact mul_pos (by omega) hji) hk h,
      by rw [one_seriesMul]⟩, ?_⟩
    rw [e]; exact seriesLog_axisPart B Λ hΛ hg i hi
  · by_cases hi : n i = 0
    · have e : n = Finsupp.single j (n j) := by
        conv_lhs => rw [hn n, hi, Finsupp.single_zero, zero_add]
      refine ⟨axisPart i g, axisPart j g, seriesOne, ⟨hi0, hj0, h1,
        fun k hk h => seriesPairing_axis_lt B Λ
          (by rw [hxi]; exact mul_neg_of_pos_of_neg (by omega) hneg) hk h,
        fun k _ h => seriesPairing_axis_eq B Λ (by rw [hxj, hi]; simp) h,
        fun k hk h => (hone hk h).elim, by rw [seriesMul_one]⟩, ?_⟩
      rw [e]; exact seriesLog_axisPart B Λ hΛ hg j hj
    · refine ⟨axisPart i g, seriesOne, axisPart j g, ⟨hi0, h1, hj0,
        fun k hk h => seriesPairing_axis_lt B Λ
          (by rw [hxi]; exact mul_neg_of_pos_of_neg (by omega) hneg) hk h,
        fun k hk h => (hone hk h).elim,
        fun k hk h => seriesPairing_axis_gt B Λ (by rw [hxj]; exact mul_pos (by omega) hji) hk h,
        by rw [seriesMul_one]⟩, ?_⟩
      rw [seriesLog_one, incomingLog]
      refine (Finset.sum_eq_zero fun l _ => if_neg fun h => ?_).symm
      rcases hex l with rfl | rfl
      · exact hj (by rw [h]; simp [hij.symm])
      · exact hi (by rw [h]; simp [hij])

/-- At a point pairing negatively with `e_i` and positively with `e_j` the left factor is the
part of the series on the first axis. -/
theorem IsScatteringSeries.left_eq_axisPart (hg : IsScatteringSeries B Λ g)
    (hΛ : ∀ i j, Λ i j = -Λ j i) (hex : ∀ l : ex, l = i ∨ l = j) (hij : i ≠ j)
    (hneg : seriesPairing B Λ (Finsupp.single i 1) (seriesExponent B (Finsupp.single j 1)) < 0)
    {x : ι → ℤ} (hi : seriesPairing B Λ (Finsupp.single i 1) x < 0)
    (hj : 0 < seriesPairing B Λ (Finsupp.single j 1) x) {a b c : (ex →₀ ℕ) → RatFunc ℚ}
    (hf : IsFactorizationAt B Λ x g a b c) : a = axisPart i g := by
  have h : IsFactorizationAt B Λ x g (axisPart i g) seriesOne (axisPart j g) :=
    ⟨by rw [axisPart_zero, hg.1], by simp [seriesOne], by rw [axisPart_zero, hg.1],
      fun k hk h => seriesPairing_axis_lt B Λ hi hk h, fun k hk h => (h (if_neg hk)).elim,
      fun k hk h => seriesPairing_axis_gt B Λ hj hk h,
      by rw [seriesMul_one]; exact hg.eq_axisPart_mul B Λ hΛ hex hij hneg⟩
  rw [(hf.eq_factors B Λ).1, (h.eq_factors B Λ).1]

end Canon.QuantumSeed
