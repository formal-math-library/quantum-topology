/-
The descending product of symbols.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.TwistTransform

/-!
# The descending product of symbols

The product of the `k` factors `1 - q ^ (s - r)` is `(q)ₛ / (q)_{s - k}` for `k ≤ s` and vanishes
for `s < k`.  At a root of unity it continues the quotient of symbols as a polynomial in `qˢ`.

## Main definitions

* `VolumeConjecture.Expansion.descSymbol`: the product.

## Main results

* `VolumeConjecture.Expansion.descSymbol_eq_div`: the product as a quotient.
* `VolumeConjecture.Expansion.gaussian_mul_qPochhammer_eq_descSymbol`: the product as a Gaussian
  coefficient times a symbol.
-/

noncomputable section

open Finset Canon
open Canon.MelvinMorton (gaussian gaussian_zero_right gaussian_eq_zero_of_lt
  gaussian_succ_mul)

namespace VolumeConjecture.Expansion

variable {K : Type*} [Field K] {q : K} {N : ℕ}

/-- The product of the `k` factors `1 - q ^ (s - r)`, `r < k`. -/
def descSymbol (q : K) (s k : ℕ) : K := ∏ r ∈ range k, (1 - q ^ ((s : ℤ) - r))

theorem descSymbol_succ (q : K) (s k : ℕ) :
    descSymbol q s (k + 1) = descSymbol q s k * (1 - q ^ ((s : ℤ) - k)) :=
  prod_range_succ _ _

/-- Below its length the product vanishes. -/
theorem descSymbol_eq_zero {s k : ℕ} (h : s < k) : descSymbol q s k = 0 :=
  prod_eq_zero (mem_range.2 h) (by simp)

/-- One more at the top. -/
theorem descSymbol_succ_succ (q : K) (s k : ℕ) :
    descSymbol q (s + 1) (k + 1) = (1 - q ^ (s + 1)) * descSymbol q s k := by
  rw [descSymbol, prod_range_succ', mul_comm]
  simp [descSymbol, ← zpow_natCast, add_sub_add_right_eq_sub]

/-- The product as a quotient of symbols. -/
theorem descSymbol_mul_qPochhammer (q : K) {s k : ℕ} (h : k ≤ s) :
    descSymbol q s k * qPochhammer q (s - k) = qPochhammer q s := by
  induction k with
  | zero => simp [descSymbol]
  | succ k ih =>
    rw [← ih (by omega), descSymbol_succ, show s - k = s - (k + 1) + 1 by omega,
      Kashaev.qPochhammer_succ, ← zpow_natCast q (s - (k + 1) + 1),
      show ((s - (k + 1) + 1 : ℕ) : ℤ) = (s : ℤ) - k by omega]
    ring

/-- The product as a quotient of symbols below the order. -/
theorem descSymbol_eq_div (hq : IsPrimitiveRoot q N) {s k : ℕ} (h : k ≤ s) (hs : s < N) :
    descSymbol q s k = qPochhammer q s / qPochhammer q (s - k) := by
  rw [eq_div_iff (Kashaev.qPochhammer_ne_zero hq (by omega)), descSymbol_mul_qPochhammer q h]

/-- From the order on the symbols vanish. -/
theorem qPochhammer_eq_zero (hq : IsPrimitiveRoot q N) (hN : 0 < N) {n : ℕ} (h : N ≤ n) :
    qPochhammer q n = 0 :=
  prod_eq_zero (i := N - 1) (mem_range.2 (by omega))
    (by rw [Nat.sub_add_cancel hN, hq.pow_eq_one, sub_self])

/-- A descending product as a product in `q⁻¹`. -/
theorem descSymbol_eq_prod (hq0 : q ≠ 0) (s k : ℕ) :
    descSymbol q s k = ∏ r ∈ range k, (1 - q ^ s * (q⁻¹) ^ r) :=
  prod_congr rfl fun r _ => by
    rw [zpow_sub₀ hq0, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

/-- A Gaussian coefficient times a symbol is a descending product. -/
theorem gaussian_mul_qPochhammer_eq_descSymbol (q : K) (s k : ℕ) :
    gaussian q s k * qPochhammer q k = descSymbol q s k := by
  induction k with
  | zero => simp [gaussian_zero_right, qPochhammer, descSymbol]
  | succ k ih =>
    rw [Kashaev.qPochhammer_succ, descSymbol_succ]
    rcases lt_or_ge s k with h | h
    · simp [gaussian_eq_zero_of_lt q (show s < k + 1 by omega), descSymbol_eq_zero h]
    · rw [← Nat.cast_sub h, zpow_natCast, ← ih]
      linear_combination (-qPochhammer q k) * gaussian_succ_mul q s k

end VolumeConjecture.Expansion

end
