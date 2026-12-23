import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.MutationBounds
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.MutationDegree

/-!
# Reflected layers beside a wall

Reflecting every layer along the axis of a wall within its bound exchanges the two quotients by the
wall for the two quotients of the opposite wall, as the polynomial of the wall is palindromic.

## Main statements

* `Canon.QuantumSeed.transportSeries_mul_axis_comm`.
-/

noncomputable section

namespace Canon.QuantumSeed

open Matrix Finset PowerSeries

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {k : ex}

omit [Fintype ι] in
/-- A layer of a bounded series is a polynomial and the layer of the flipped series its
reflection. -/
lemma exists_axisLayer_polynomial {r : ex → ℤ} (hr : r k = 0) {f : (ex →₀ ℕ) → RatFunc ℚ}
    (hf : IsSupportedIn (boundedDegrees k r) f) {n : ex →₀ ℕ} (hn : n k = 0) :
    ∃ F : Polynomial (RatFunc ℚ), F.natDegree ≤ axisBound r n ∧
      axisLayer k n f = (F : PowerSeries (RatFunc ℚ)) ∧
      axisLayer k n (transportSeries (boundedDegrees k r) (flipDegree k (axisBound r)) f) =
        ((F.reflect (axisBound r n) : Polynomial (RatFunc ℚ)) : PowerSeries (RatFunc ℚ)) := by
  classical
  set L := axisBound r n
  have hk : ∀ t : ℕ, (n + Finsupp.single k t : ex →₀ ℕ) k = t := fun t => by simp [hn]
  have hL : ∀ t, axisBound r (n + Finsupp.single k t) = L := fun t => by
    rw [map_add, axisBound_single_eq_zero hr, add_zero]
  refine ⟨trunc (L + 1) (axisLayer k n f), ?_, ?_, ?_⟩
  · exact Nat.lt_succ_iff.1 (natDegree_trunc_lt _ L)
  · ext t
    rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs with h
    · rfl
    · rw [coeff_axisLayer, hf]
      rw [mem_boundedDegrees, hk, hL]
      omega
  · ext t
    rw [Polynomial.coeff_coe, Polynomial.coeff_reflect, coeff_trunc, coeff_axisLayer]
    by_cases ht : t ≤ L
    · rw [transportSeries_apply _ (by rw [mem_boundedDegrees, hk, hL]; omega),
        Polynomial.revAt_le ht, if_pos (by omega), coeff_axisLayer]
      congr 1
      ext j
      rcases eq_or_ne j k with rfl | hj
      · rw [flipDegree_apply_self, hk, hL, hk]
      · simp [flipDegree_apply_of_ne k _ _ hj, hj]
    · rw [isSupportedIn_transportSeries _ _ (by rw [mem_boundedDegrees, hk, hL]; omega),
        Polynomial.revAt_eq_self_of_lt (by omega), if_neg (by omega)]

variable [DecidableEq ι] {B B' : Matrix ι ex ℤ} {Λ Λ' : Matrix ι ι ℤ}

/-- If `a E = E c` for a wall `E`, then the flips of `c` and `a` satisfy the same equation for a
wall `E'` of the same coefficient and opposite row. -/
theorem transportSeries_mul_axis_comm (hΛ : ∀ i j, Λ i j = -Λ j i)
    (hcol : ∀ i, (Λ * B) i k = if i = k then compatCoeff B Λ k else 0)
    (hΛ' : ∀ i j, Λ' i j = -Λ' j i)
    (hcol' : ∀ i, (Λ' * B') i k = if i = k then compatCoeff B' Λ' k else 0)
    (hd : compatCoeff B' Λ' k = compatCoeff B Λ k) (hkk : B k k = 0)
    (hrow : ∀ j, B' k j = -B k j)
    {E E' a c : (ex →₀ ℕ) → RatFunc ℚ} (hE : ∀ p, E p ≠ 0 → p = Finsupp.single k (p k))
    (hE0 : E 0 = 1)
    (hG : rescale (wallUnit B Λ k ^ 2) (axisSeries k E) =
      (1 + PowerSeries.C (wallUnit B Λ k) * X) * axisSeries k E)
    (hE' : ∀ p, E' p ≠ 0 → p = Finsupp.single k (p k))
    (hG' : rescale (wallUnit B' Λ' k ^ 2) (axisSeries k E') =
      (1 + PowerSeries.C (wallUnit B' Λ' k) * X) * axisSeries k E')
    (h : seriesMul B Λ a E = seriesMul B Λ E c)
    (ha : IsSupportedIn (boundedDegrees k fun j => -B k j) a)
    (hc : IsSupportedIn (boundedDegrees k fun j => B k j) c) :
    seriesMul B' Λ'
        (transportSeries (boundedDegrees k fun j => B k j)
          (flipDegree k (axisBound fun j => B k j)) c) E' =
      seriesMul B' Λ' E' (transportSeries (boundedDegrees k fun j => -B k j)
          (flipDegree k (axisBound fun j => -B k j)) a) := by
  classical
  suffices key : ∀ n : ex →₀ ℕ, n k = 0 → axisLayer k n (seriesMul B' Λ'
        (transportSeries (boundedDegrees k fun j => B k j)
          (flipDegree k (axisBound fun j => B k j)) c) E') =
      axisLayer k n (seriesMul B' Λ' E' (transportSeries (boundedDegrees k fun j => -B k j)
          (flipDegree k (axisBound fun j => -B k j)) a)) by
    ext p
    have := congrArg (coeff (p k)) (key (p.erase k) Finsupp.erase_same)
    rwa [coeff_axisLayer, coeff_axisLayer, Finsupp.erase_add_single] at this
  intro n hn
  obtain ⟨A, hA, eA, eA'⟩ := exists_axisLayer_polynomial (by simp [hkk]) ha hn
  obtain ⟨C, hC, eC, eC'⟩ := exists_axisLayer_polynomial hkk hc hn
  have hP := axisLayer_eq_mul_wallPolynomial hΛ hcol hE hE0 hG h hn
  have hσ : seriesExponent B' n k = -seriesExponent B n k := by
    simp only [seriesExponent, Matrix.mulVec, dotProduct, hrow, neg_mul, Finset.sum_neg_distrib]
  have hsum := axisBound_sub_axisBound (B := B) (k := k) n
  rw [axisLayer_mul_axis B' Λ' k hΛ' hn hE', axisLayer_axis_mul B' Λ' k hΛ' hn hE', eA', eC',
    seriesPairing_axis hcol', hσ, hd, ← mul_neg, neg_neg, zpow_mul, zpow_mul]
  simp only [wallUnit, hd] at hG'
  have hG'' := rescale_eq_wallPolynomial_mul (qUnit ^ compatCoeff B Λ k) hG'
  rw [eA, eC] at hP
  rcases le_or_gt 0 (seriesExponent B n k) with hs | hs
  · obtain ⟨σ, e⟩ := Int.eq_ofNat_of_zero_le hs
    have eP : C = A * wallPolynomial (qUnit ^ compatCoeff B Λ k) σ :=
      Polynomial.coe_inj.1 ((hP.1 σ e).trans (Polynomial.coe_mul _ _).symm)
    rw [show axisBound (fun j => B k j) n = axisBound (fun j => -B k j) n + σ by omega, eP,
      Polynomial.reflect_mul _ _ hA (natDegree_wallPolynomial_le _ _), reflect_wallPolynomial,
      Polynomial.coe_mul, e, hG'' σ, mul_assoc]
  · obtain ⟨σ, e⟩ := Int.exists_eq_neg_ofNat hs.le
    have eP : A = C * wallPolynomial (qUnit ^ compatCoeff B Λ k) σ :=
      Polynomial.coe_inj.1 ((hP.2 σ e).trans (Polynomial.coe_mul _ _).symm)
    rw [show axisBound (fun j => -B k j) n = axisBound (fun j => B k j) n + σ by omega, eP,
      Polynomial.reflect_mul _ _ hC (natDegree_wallPolynomial_le _ _), reflect_wallPolynomial,
      Polynomial.coe_mul, e, neg_neg, hG'' σ, mul_assoc]

end Canon.QuantumSeed
