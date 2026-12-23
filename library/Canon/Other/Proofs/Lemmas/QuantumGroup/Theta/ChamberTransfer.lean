import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.ChamberSupport
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.Expansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.ThetaSeries

/-!
# Supports transferred from chambers of other seeds

Let `G` carry the exponents of a seed `S'` to those of `S` and preserve the forms. If a series `u`
of `S` at the exponent `m` has through `G` the support of a series `P` of `S'` at `m'`, differences
of pairings at corresponding degrees agree. So the two inequalities on the support of `P` make `u`
have the support of a chamber seen from any `G x'` with `x'` non-negative at the mutable indices.

## Main results

* `Canon.QuantumSeed.IsKeySupport`, `Canon.QuantumSeed.IsSupportTransfer`;
* `Canon.QuantumSeed.IsSupportTransfer.isChamberSupport`.
-/

noncomputable section

namespace Canon.QuantumSeed

open Matrix Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι} {k : Type*} [CommRing k] {v : kˣ}
  {F : Type*} [DivisionRing F] [Algebra k F] {R : Type*} [Zero R]

/-- The key inequalities on the support of a series `P` at the exponent `m`: degree zero lies in
it, every degree pairs non-positively with `m`, and every other degree `n` has a degree `κ ≤ n` in
the set `N` which pairs more with the exponent `m + B n`. The set `N` may hold degrees of other
series of the same exponent. -/
structure IsKeySupport (S : QuantumSeed v F ex) (m : ι → ℤ) (P : (ex →₀ ℕ) → R)
    (N : Set (ex →₀ ℕ)) : Prop where
  /-- Degree zero lies in the support. -/
  apply_zero_ne : P 0 ≠ 0
  /-- The degrees pair non-positively with the exponent. -/
  pairing_le : ∀ n, P n ≠ 0 → seriesPairing S.B S.Λ n m ≤ 0
  /-- Below every other degree is one pairing more with its exponent. -/
  exists_below : ∀ n, n ≠ 0 → P n ≠ 0 → ∃ κ ≤ n, κ ∈ N ∧
    seriesPairing S.B S.Λ n (m + seriesExponent S.B n) <
      seriesPairing S.B S.Λ κ (m + seriesExponent S.B n)

/-- Through the map `G` of exponents, the series `u` of `S` at `m` has its support inside that of
the series `P` of `S'` at `m'`, whose exponents all go to exponents of degrees of `S`. -/
structure IsSupportTransfer (S S' : QuantumSeed v F ex) (G : (ι → ℤ) →+ (ι → ℤ)) (m : ι → ℤ)
    (u : (ex →₀ ℕ) → RatFunc ℚ) (m' : ι → ℤ) (P : (ex →₀ ℕ) → R) : Prop where
  /-- The support of `u` comes from that of `P`. -/
  exists_of_ne_zero : ∀ n, u n ≠ 0 →
    ∃ n', P n' ≠ 0 ∧ G (m' + seriesExponent S'.B n') = m + seriesExponent S.B n
  /-- The exponents of `P` are exponents of degrees of `S`. -/
  exists_exponent : ∀ n', P n' ≠ 0 →
    ∃ n, G (m' + seriesExponent S'.B n') = m + seriesExponent S.B n

variable {S S' : QuantumSeed v F ex} {G : (ι → ℤ) →+ (ι → ℤ)} {m m' x' : ι → ℤ}

/-- Degrees which pair negatively with the exponent have degree zero below them. -/
theorem IsKeySupport.of_equality {P : (ex →₀ ℕ) → R} {N : Set (ex →₀ ℕ)} (hP : P 0 ≠ 0)
    (h0 : 0 ∈ N) (hle : ∀ n, P n ≠ 0 → seriesPairing S.B S.Λ n m ≤ 0)
    (heq : ∀ n, n ≠ 0 → P n ≠ 0 → seriesPairing S.B S.Λ n m = 0 → ∃ κ ≤ n, κ ∈ N ∧
      seriesPairing S.B S.Λ n (m + seriesExponent S.B n) <
        seriesPairing S.B S.Λ κ (m + seriesExponent S.B n)) :
    S.IsKeySupport m P N := by
  refine ⟨hP, hle, fun n hn hn' => (hle n hn').lt_or_eq.elim (fun h => ⟨0, zero_le, h0, ?_⟩)
    (heq n hn hn')⟩
  rwa [seriesPairing_zero, seriesPairing_add_right, seriesPairing_self _ _ S.Λ_skew, add_zero]

/-- At corresponding degrees the differences of pairings agree. -/
private lemma seriesPairing_sub_eq (hG : ∀ a b, S.pairing (G a) (G b) = S'.pairing a b)
    {n κ n' κ' : ex →₀ ℕ} (hn : G (m' + seriesExponent S'.B n') = m + seriesExponent S.B n)
    (hκ : G (m' + seriesExponent S'.B κ') = m + seriesExponent S.B κ) (z : ι → ℤ) :
    seriesPairing S.B S.Λ n (G z) - seriesPairing S.B S.Λ κ (G z) =
      seriesPairing S'.B S'.Λ n' z - seriesPairing S'.B S'.Λ κ' z := by
  have e1 := hG z (m' + seriesExponent S'.B n')
  have e2 := hG z (m' + seriesExponent S'.B κ')
  rw [hn, pairing_add_right, pairing_add_right] at e1
  rw [hκ, pairing_add_right, pairing_add_right] at e2
  show S.pairing _ _ - S.pairing _ _ = S'.pairing _ _ - S'.pairing _ _
  linear_combination e1 - e2

/-- A transferred support is the support of a chamber at the image of a point of the closed
chamber of the other seed. -/
theorem IsSupportTransfer.isChamberSupport {u : (ex →₀ ℕ) → RatFunc ℚ} {P : (ex →₀ ℕ) → R}
    (h : IsSupportTransfer S S' G m u m' P)
    (hG : ∀ a b, S.pairing (G a) (G b) = S'.pairing a b) {N : Set (ex →₀ ℕ)}
    (hP : S'.IsKeySupport m' P N)
    (hN : ∀ κ ∈ N, ∃ n, G (m' + seriesExponent S'.B κ) = m + seriesExponent S.B n)
    (hu : u 0 ≠ 0) (hx : ∀ j : ex, 0 ≤ x' j) :
    ∃ n₀, IsChamberSupport S.B S.Λ m (G x') n₀ u := by
  obtain ⟨n₀, hn₀⟩ := h.exists_exponent 0 hP.apply_zero_ne
  obtain ⟨l, hl, hl'⟩ := h.exists_of_ne_zero 0 hu
  have hx0 : ∀ n, 0 ≤ seriesPairing S'.B S'.Λ n x' := seriesPairing_nonneg _ _ fun j => by
    rw [seriesPairing_seed]
    exact mul_nonneg (hx j) (S'.compatDiag_pos j).le
  refine ⟨n₀, ⟨?_, ?_, fun n hun hne => ?_⟩⟩
  · have e := seriesPairing_sub_eq hG hn₀ hl' x'
    rw [seriesPairing_zero, seriesPairing_zero] at e
    linarith [hx0 l]
  · have e := seriesPairing_sub_eq hG hn₀ hl' (m' + seriesExponent S'.B l)
    rw [hl', seriesExponent_zero, add_zero, seriesPairing_zero, seriesPairing_zero,
      seriesPairing_add_right, seriesPairing_self _ _ S'.Λ_skew, add_zero] at e
    linarith [hP.pairing_le l hl]
  · obtain ⟨n', hn', hn⟩ := h.exists_of_ne_zero n hun
    have hn0 : n' ≠ 0 := fun h0 => hne <|
      S.seriesExponent_injective (add_left_cancel (a := m) (by rw [← hn, h0, hn₀]))
    obtain ⟨κ', hle, hκ', hlt⟩ := hP.exists_below n' hn0 hn'
    obtain ⟨κ, hκ⟩ := hN κ' hκ'
    refine ⟨κ, ?_, ?_⟩
    · obtain ⟨c, rfl⟩ := exists_add_of_le hle
      have e := seriesPairing_sub_eq hG hn hκ x'
      rw [seriesPairing_add] at e
      linarith [hx0 c]
    · have e := seriesPairing_sub_eq hG hn hκ (m' + seriesExponent S'.B n')
      rw [hn] at e
      linarith

end Canon.QuantumSeed
