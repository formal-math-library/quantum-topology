import Canon.Other.Proofs.Lemmas.QuantumGroup.Scattering.Series

/-!
# Supports of series seen from a chamber

Let `r = m + B n` and `x = K r + p` with `p` positive on non-zero degrees and `K` above the pairing
of `n` with `p`. If a degree lies below `n` at `x`, it does so at `r`: the natural degrees need no
upper bound. So a series seen from a chamber containing `x`, in which every degree but the lead has
a degree below it that pairs more with its exponent, has no term in a non-zero degree `n`.

## Main results

* `Canon.QuantumSeed.IsChamberSupport`;
* `Canon.QuantumSeed.IsChamberSupport.apply_eq_zero`.
-/

noncomputable section

namespace Canon.QuantumSeed

open Matrix Finset

variable {ι : Type*} [Fintype ι] {ex : Finset ι} (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ)

/-- The support of `u` is that of a pointed series of the exponent `m` seen from a chamber with
point `x`: the lead `n₀` pairs non-positively with `x`, as degree zero is in the support, and
non-negatively with `m`; every other degree `k` has a degree `κ` at most as high at `x` which
pairs more with the exponent `m + B k`. -/
structure IsChamberSupport (m x : ι → ℤ) (n₀ : ex →₀ ℕ) (u : (ex →₀ ℕ) → RatFunc ℚ) : Prop where
  /-- The lead is at most as high as degree zero. -/
  lead_nonpos : seriesPairing B Λ n₀ x ≤ 0
  /-- The lead pairs non-negatively with the exponent. -/
  lead_exponent : 0 ≤ seriesPairing B Λ n₀ m
  /-- Below every other degree of the support is one pairing more with its exponent. -/
  exists_below : ∀ k, u k ≠ 0 → k ≠ n₀ → ∃ κ, seriesPairing B Λ κ x ≤ seriesPairing B Λ k x ∧
    seriesPairing B Λ k (m + seriesExponent B k) < seriesPairing B Λ κ (m + seriesExponent B k)

variable {B Λ} {m p : ι → ℤ} {n₀ n : ex →₀ ℕ} {K : ℤ} {u : (ex →₀ ℕ) → RatFunc ℚ}

/-- The pairing with `K r + p`. -/
lemma seriesPairing_smul_add (k : ex →₀ ℕ) (r : ι → ℤ) :
    seriesPairing B Λ k (K • r + p) = K * seriesPairing B Λ k r + seriesPairing B Λ k p := by
  rw [seriesPairing_add_right]
  congr 1
  exact smul_dotProduct K r _

/-- A degree at most as high as `n` at `K r + p` is at most as high at `r`. -/
lemma seriesPairing_le_of_smul_add_le (hp : ∀ k : ex →₀ ℕ, 0 ≤ seriesPairing B Λ k p)
    (hK : seriesPairing B Λ n p < K) {κ : ex →₀ ℕ} {r : ι → ℤ}
    (h : seriesPairing B Λ κ (K • r + p) ≤ seriesPairing B Λ n (K • r + p)) :
    seriesPairing B Λ κ r ≤ seriesPairing B Λ n r := by
  rw [seriesPairing_smul_add, seriesPairing_smul_add] at h
  by_contra hlt
  have hpos : 0 < K := (hp n).trans_lt hK
  nlinarith [hp κ, mul_le_mul_of_nonneg_left (Int.add_one_le_iff.2 (not_le.1 hlt)) hpos.le]

/-- A series seen from a chamber containing `K (m + B n) + p` has no term in the degree `n ≠ 0`. -/
theorem IsChamberSupport.apply_eq_zero (hΛ : ∀ i j, Λ i j = -Λ j i)
    (h : IsChamberSupport B Λ m (K • (m + seriesExponent B n) + p) n₀ u)
    (hp : ∀ k : ex →₀ ℕ, 0 ≤ seriesPairing B Λ k p)
    (hp' : ∀ k : ex →₀ ℕ, k ≠ 0 → 0 < seriesPairing B Λ k p)
    (hK : seriesPairing B Λ n p < K) (hn0 : n ≠ 0) : u n = 0 := by
  by_contra hn
  rcases eq_or_ne n n₀ with rfl | hne
  · have hle := h.lead_nonpos
    rw [seriesPairing_smul_add, seriesPairing_add_right, seriesPairing_self B Λ hΛ, add_zero] at hle
    nlinarith [h.lead_exponent, hp' n hn0, (hp n).trans_lt hK]
  · obtain ⟨κ, hκ, hlt⟩ := h.exists_below n hn hne
    exact absurd (seriesPairing_le_of_smul_add_le hp hK hκ) (not_le.2 hlt)

end Canon.QuantumSeed
