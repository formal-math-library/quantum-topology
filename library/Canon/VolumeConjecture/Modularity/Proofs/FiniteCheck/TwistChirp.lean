/-
The powers of the root of unity with triangular exponents at a point modulo a number.
-/
import Canon.VolumeConjecture.Modularity.Proofs.FiniteCheck.TwistPoint

/-!
# Triangular exponents

A product `x y` in an exponent is a difference of halves of `i (i - 1)` in `x`, `y` and `x ± y`,
so that it joins a convolution.  The powers with these exponents are needed for `i` up to twice
the level, where they are read from the table of the powers.

## Main results

* `VolumeConjecture.ModularityAux.TwistCheck.TwistPoint.IsPointIn.cast_triPow`, `cast_triPowInv`.
-/

namespace VolumeConjecture.ModularityAux.TwistCheck.TwistPoint

/-- The residue of `ζ ^ (i (i - 1) / 2)`, read from the table `T` of the powers of
the level `c`. -/
noncomputable def triPow (c T i : ℕ) : ℕ :=
  zetaPowFrom c T (Nat.div (Nat.mul i (Nat.sub i 1)) 2)

/-- The residue of `ζ ^ (-i (i - 1) / 2)`, read from the table `T` of the powers of
the level `c`. -/
noncomputable def triPowInv (c T i : ℕ) : ℕ :=
  zetaPowFrom c T (Nat.mul (Nat.sub c 1) (Nat.div (Nat.mul i (Nat.sub i 1)) 2))

theorem halfProd_natCast (i : ℕ) : halfProd i = (Nat.div (Nat.mul i (Nat.sub i 1)) 2 : ℕ) := by
  show (i : ℤ) * ((i : ℤ) - 1) / 2 = ((i * (i - 1) / 2 : ℕ) : ℤ)
  rcases i with _ | i
  · simp
  · push_cast
    simp

variable {t : TwistPoint} {F : Type*} [Field F] {n : ℕ}

namespace IsPointIn

theorem cast_triPow (h : t.IsPointIn F n) (i : ℕ) :
    (triPow t.level t.zetaTable i : F) = (t.zeta : F) ^ halfProd i := by
  rw [triPow, ← zetaPowNat, h.cast_zetaPowNat, halfProd_natCast, zpow_natCast]

theorem cast_triPowInv (h : t.IsPointIn F n) (i : ℕ) :
    (triPowInv t.level t.zetaTable i : F) = (t.zeta : F) ^ (-halfProd i) := by
  rw [triPowInv, ← zetaPowNat, h.cast_zetaPowNat, halfProd_natCast, Nat.mul_eq, Nat.sub_eq, pow_mul,
    zpow_neg,
    zpow_natCast, ← inv_pow]
  congr 1
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_succ, Nat.sub_add_cancel h.level_pos, h.primitive.pow_eq_one]

end IsPointIn

end VolumeConjecture.ModularityAux.TwistCheck.TwistPoint
