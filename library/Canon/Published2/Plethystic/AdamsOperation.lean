/-
The Adams operations on series in power sums.
-/
import Canon.Homfly.TwoVariableField
import Mathlib.Data.PNat.Basic
import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# The Adams operations on series in power sums

The symmetric functions of several families of variables are the polynomials in the power sums of
the families, and generating functions of link invariants are formal series in them, with
coefficients in the field `ℚ(a, q)`.  An Adams operation raises all variables to the same power,
`a` and `q` too.

## Main definitions

* `Published2.Plethystic.adamsOperation d`: the operation with the index `d`.
-/

namespace Published2.Plethystic

open Homfly

/-- The index of the power sum `p_(d m)` as a function of that of `p_m`, in every family.  The index
`(i, m)` belongs to the power sum `p_(m + 1)` of the family `i`. -/
def powerSumIndex {ι : Type*} (d : ℕ+) : ι × ℕ ↪ ι × ℕ where
  toFun x := (x.1, d * (x.2 + 1) - 1)
  inj' x y h := by
    obtain ⟨h₀, h₁⟩ := Prod.mk.inj h
    have h₂ : (d : ℕ) * (x.2 + 1) = d * (y.2 + 1) := by
      rw [← Nat.sub_add_cancel (Nat.mul_pos d.pos x.2.succ_pos), h₁,
        Nat.sub_add_cancel (Nat.mul_pos d.pos y.2.succ_pos)]
    exact Prod.ext h₀ (Nat.succ_injective (Nat.eq_of_mul_eq_mul_left d.pos h₂))

/-- The *Adams operation* `ψ_d`, for `d ≥ 1`, on the formal series in the power sums of several
families of variables with coefficients in `ℚ(a, q)`: all variables are replaced by their `d`-th
powers, so that each power sum `p_m` becomes `p_(d m)` and each coefficient `f(a, q)` becomes
`f(a ^ d, q ^ d)`.

See more: liu-peng-proof-labastida-marino p.3
Convention: the source applies the operation to the terms `f_A(q, t) ∏ s_(A^α)(x^α)` of the free energy, without a name for it; `a` is `t^(1/2)` and `q` is the source's `q^(1/2)`; the variable with the index `(i, m)` is the power sum `p_(m + 1)` of the family `i`. -/
noncomputable def adamsOperation {ι : Type*} (d : ℕ+) :
    MvPowerSeries (ι × ℕ) AQField →+* MvPowerSeries (ι × ℕ) AQField :=
  (MvPowerSeries.rename (powerSumIndex d)).toRingHom.comp (MvPowerSeries.map (AQField.adams d))

end Published2.Plethystic
