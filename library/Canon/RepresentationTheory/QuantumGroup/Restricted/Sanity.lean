import Canon.RepresentationTheory.QuantumGroup.Restricted
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.Basic

open Finset QuantumSl2

namespace QuantumGroupRestricted.Sanity

/-- The test value `q = 2` of the quantum parameter, as a unit of `ℚ`. -/
abbrev two : ℚˣ := Units.mk0 2 two_ne_zero

/-- Characterisation in an instance: `[3 choose (1, 2)]_q = 1 + q + q² = 7` and
`[3]_q! = [3 choose (1, 2)]_q [1]_q! [2]_q!` (`21 = 7 · 1 · 3`) at `q = 2`. Catches a product of
`[n choose i_j]_q` with the total `n` at every step (`49`), the balanced binomials (`21/4`), and
exclusive partial sums (`0`).
Catalogue: qt-not-q-multinomial-coefficient-and-the-exponents-f-i-g-i. -/
theorem qMultinomial_two_one_two :
    qMultinomial two ![1, 2] = 7 ∧
      qFactorial two 3 = qMultinomial two ![1, 2] * (qFactorial two 1 * qFactorial two 2) := by
  have h1 : Fin.partialSum (![1, 2] : Fin 2 → ℕ) (Fin.succ 0) = 1 := by decide
  have h2 : Fin.partialSum (![1, 2] : Fin 2 → ℕ) (Fin.succ 1) = 3 := by decide
  have hm : qMultinomial two ![1, 2] = 7 := by
    simp only [qMultinomial, Fin.prod_univ_two, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one,
      qBinomialNat, zero_add, pow_one, Units.val_mk0, mul_zero, add_zero,
      mul_one, Nat.reduceAdd, Units.val_pow_eq_pow_val]
    norm_num
  refine ⟨hm, ?_⟩
  rw [hm]
  simp only [qFactorial, qInt, Int.toNat_natCast_add_one, Units.val_pow_eq_pow_val, Units.val_mk0,
    sum_range_succ, neg_add_rev, Int.reduceNeg, Units.val_zpow_eq_zpow_val, prod_range_succ,
    range_one, prod_singleton, range_zero, sum_empty, pow_zero, zero_add, CharP.cast_eq_zero,
    neg_zero, add_zero, Int.reduceToNat, sub_zero, sum_singleton, pow_one, Nat.cast_one,
    Int.reduceAdd, one_mul, Nat.cast_ofNat]
  norm_num

/-- Degenerate case `p = 1`: `[n choose (n)]_q = 1` for every `n` and every unit `q` (the source's
`a_{1,n} = 1` in the proof of Proposition 14.3). Catches exclusive partial sums
(`[0 choose n]_q = 0` for `n > 0`) and a coefficient that is not normalised on one-part tuples.
Catalogue: qt-not-q-multinomial-coefficient-and-the-exponents-f-i-g-i. -/
theorem qMultinomial_single {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) :
    qMultinomial q ![n] = (1 : R) := by
  have hz : ∀ m k : ℕ, qBinomialNat q m (m + k + 1) = (0 : R) := by
    intro m
    induction m with
    | zero => intro k; simp only [qBinomialNat]
    | succ m ih =>
      intro k
      rw [show m + 1 + k + 1 = (m + k + 1) + 1 by omega, qBinomialNat, ih k,
        show m + k + 1 + 1 = m + (k + 1) + 1 by omega, ih (k + 1), mul_zero, add_zero]
  have hd : ∀ m : ℕ, qBinomialNat q m m = (1 : R) := by
    intro m
    induction m with
    | zero => simp only [qBinomialNat]
    | succ m ih =>
      have h := hz m 0
      rw [add_zero] at h
      rw [qBinomialNat, ih, h, mul_zero, add_zero]
  have hs : Fin.partialSum (![n] : Fin 1 → ℕ) (Fin.succ 0) = n := by
    rw [Fin.partialSum_succ]; simp
  simp only [qMultinomial, Fin.prod_univ_one, hs, Matrix.cons_val_fin_one, hd]

/-- Agreement with `Nat.multinomial` at `q = 1`: `[4 choose (2, 1, 1)]_1 = 4!/(2! 1! 1!) = 12`.
Catches the total-`n` product (`96`) and any wrong choice of the partial sums that survives the
specialisation `q = 1`. Catalogue: qt-not-q-multinomial-coefficient-and-the-exponents-f-i-g-i. -/
theorem qMultinomial_one_eq_multinomial :
    qMultinomial (1 : ℤˣ) ![2, 1, 1] = (Nat.multinomial univ ![2, 1, 1] : ℤ) := by
  rw [Nat.multinomial_univ_three]
  decide

/-- Test (the conjugation formula after Proposition 14.3):
`[3 choose (1, 2)]_{q⁻¹} = q^{-i₁i₂} [3 choose (1, 2)]_q = q⁻² [3 choose (1, 2)]_q` at `q = 2`
(both `7/4`). Catches balanced binomials (invariant under `q ↦ q⁻¹`) and the conjugate
convention `[m]_{q⁻¹}` in place of `[m]_q`.
Catalogue: qt-not-q-multinomial-coefficient-and-the-exponents-f-i-g-i. -/
theorem qMultinomial_inv_two_one_two :
    qMultinomial two⁻¹ ![1, 2] = ((two ^ (-2 : ℤ) : ℚˣ) : ℚ) * qMultinomial two ![1, 2] := by
  have h1 : Fin.partialSum (![1, 2] : Fin 2 → ℕ) (Fin.succ 0) = 1 := by decide
  have h2 : Fin.partialSum (![1, 2] : Fin 2 → ℕ) (Fin.succ 1) = 3 := by decide
  simp only [qMultinomial, Fin.prod_univ_two, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one,
    qBinomialNat, zero_add, pow_one, Units.val_mk0, mul_zero, add_zero,
    mul_one, Nat.reduceAdd, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
    Units.val_zpow_eq_zpow_val]
  norm_num

/-- `f(1, 1) = s₁² + s₁ = 2` and `f(1, 2, 3) = (1 + 1) + (9 + 3) = 14`. Catches a sum
that includes the last partial sum `s_p = n` (`8`, `56`), exclusive partial sums (`0`, `2`), and
`s_j²` alone (`1`, `10`). Catalogue: qt-not-q-multinomial-coefficient-and-the-exponents-f-i-g-i. -/
theorem ribbonPowerQExponent_eq :
    ribbonPowerQExponent ![1, 1] = 2 ∧ ribbonPowerQExponent ![1, 2, 3] = 14 := by
  decide

/-- Degenerate case `p = 1`: `f((n)) = 0` for every `n` (the sum over `1 ≤ j ≤ 0` is empty; the
source's `a_{1,n} = 1`). Catches a sum running up to `j = p`, which gives `n² + n`.
Catalogue: qt-not-q-multinomial-coefficient-and-the-exponents-f-i-g-i. -/
theorem ribbonPowerQExponent_single (n : ℕ) : ribbonPowerQExponent ![n] = 0 := by
  simp [ribbonPowerQExponent]

/-- `g(1, 0) = 1` and `g(1, 2, 3) = 2·1 + 1·2 + 0·3 = 4`. Catches the `0`-based weight
`p - j` (`2`, `10`) and the reversed weight `j - 1` (`0`, `8`).
Catalogue: qt-not-q-multinomial-coefficient-and-the-exponents-f-i-g-i. -/
theorem ribbonPowerKExponent_eq :
    ribbonPowerKExponent ![1, 0] = 1 ∧ ribbonPowerKExponent ![1, 2, 3] = 4 := by
  decide

/-- Degenerate case `p = 1`: `g((n)) = 0` for every `n` (the source's `a_{1,n} = 1`). Catches the
weight `p - j` with `0`-based `j`, which gives `n`.
Catalogue: qt-not-q-multinomial-coefficient-and-the-exponents-f-i-g-i. -/
theorem ribbonPowerKExponent_single (n : ℕ) : ribbonPowerKExponent ![n] = 0 := by
  simp [ribbonPowerKExponent]

/-- Agreement: Mathlib's `Finset.Nat.antidiagonalTuple p n` is the source's set-builder
`S(n, p) = {(i₁, …, i_p) | i₁, …, i_p ≥ 0, i₁ + ⋯ + i_p = n}` of `p`-tuples of naturals summing to
`n` (note the argument order: length first). Catalogue: qt-def-set-of-compositions-s-n-p. -/
theorem antidiagonalTuple_agreement (p n : ℕ) :
    (Finset.Nat.antidiagonalTuple p n : Set (Fin p → ℕ)) = {i | ∑ j, i j = n} := by
  ext i
  simp [Finset.Nat.mem_antidiagonalTuple]

/-- Test for `S(n, p)`: `S(2, 2) = {(0, 2), (1, 1), (2, 0)}`.
Catalogue: qt-def-set-of-compositions-s-n-p. -/
theorem antidiagonalTuple_two_two :
    Finset.Nat.antidiagonalTuple 2 2 = {![0, 2], ![1, 1], ![2, 0]} := by
  decide

/-- Agreement: the product of the library's base symbol `qPochhammerSymbol q_j q_j n_j`
over the `2t + ℓ` entries of the concatenated multi-index `n = (n₁, n₂, n₃)` (parameters `q_{γ_r}`
on the outer blocks, `q_{α_j}` on the middle one) is the source's
`(q;q)_n = (q;q)_{n₁} (q;q)_{n₂} (q;q)_{n₃}`, each block being the product over its entries of
`(q;q)_m = ∏_{i=1}^{m} (1 - q^i)` (Habiro–Lê eq. (112)).
Catalogue: qt-not-q-pochhammer-symbol-3. -/
theorem qPochhammerSymbol_multiIndex_agreement {R : Type*} [CommRing R] {t ℓ : ℕ}
    (qγ : Fin t → R) (qα : Fin ℓ → R) (n₁ n₃ : Fin t → ℕ) (n₂ : Fin ℓ → ℕ) :
    ∏ j : Fin (t + ℓ + t), qPochhammerSymbol (Fin.append (Fin.append qγ qα) qγ j)
        (Fin.append (Fin.append qγ qα) qγ j) (Fin.append (Fin.append n₁ n₂) n₃ j) =
      (∏ r, ∏ i ∈ range (n₁ r), (1 - qγ r ^ (i + 1))) *
        (∏ j, ∏ i ∈ range (n₂ j), (1 - qα j ^ (i + 1))) *
          ∏ r, ∏ i ∈ range (n₃ r), (1 - qγ r ^ (i + 1)) := by
  have h : ∀ (q : R) (n : ℕ), qPochhammerSymbol q q n = ∏ i ∈ range n, (1 - q ^ (i + 1)) := by
    intro q n
    induction n with
    | zero => simp [qPochhammerSymbol]
    | succ n ih =>
      rw [prod_range_succ, ← ih]
      simp [qPochhammerSymbol, List.range_succ, pow_succ]
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, h]

end QuantumGroupRestricted.Sanity
