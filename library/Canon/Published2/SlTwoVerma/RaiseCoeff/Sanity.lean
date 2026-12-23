import Canon.Lemmas.Links2.SlTwoVerma.HighestWeight
import Canon.Published2.SlTwoVerma.RaiseCoeff

/-!
# Tests for the operator `E` in a Verma module of quantum `𝔰𝔩₂`
-/

namespace Published2.SlTwoVerma.RaiseCoeffTests

open QuantumGroup

variable {k : Type*} [Field k] (q s : kˣ)

/-- Property. With the index moved by one it is the coefficient of `F` in the generic Verma module
of Jackson and Kerler. -/
theorem raiseCoeff_succ (j : ℕ) : raiseCoeff q s (j + 1) = GenericVerma.lowerCoeff q s j := by
  have h1 : (1 - (j + 1 : ℕ) : ℤ) = -j := by
    push_cast
    ring
  have h2 : ((j + 1 : ℕ) - 1 : ℤ) = j := by
    push_cast
    ring
  rw [raiseCoeff, GenericVerma.lowerCoeff, h1, h2, Nat.cast_succ]

/-- Property. If `E v = 0` and `K v = s v`, then `E` maps `F^j v` to the multiple
`raiseCoeff q s j` of `F^(j-1) v`. -/
theorem E_smul_F_pow {V : Type*} [AddCommGroup V] [Module k V]
    [Module (Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) V]
    [IsScalarTower k (Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) V] {v : V}
    (hE : Uq.E k q (RootDatum.rootLattice CartanDatum.slTwo) 0 • v = 0)
    (hK : Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.single 0 1) • v =
      (s : k) • v) (j : ℕ) :
    Uq.E k q (RootDatum.rootLattice CartanDatum.slTwo) 0 •
      Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ j • v =
    raiseCoeff q s j •
      Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ (j - 1) • v := by
  cases j with
  | zero => simp [hE, raiseCoeff]
  | succ j => rw [raiseCoeff_succ, E_smul_F_pow_succ q s hE hK, Nat.add_sub_cancel]

/-- Property. For `s = q ^ n` the coefficient is `[j] [n + 1 - j]`. -/
theorem raiseCoeff_zpow (hq : (q : k) - (q⁻¹ : kˣ) ≠ 0) (n : ℤ) (j : ℕ) :
    raiseCoeff q (q ^ n) j = qInt q j * qInt q (n + 1 - j) := by
  have h1 : q ^ n * q ^ (1 - j : ℤ) = q ^ (n + 1 - j : ℤ) := by
    rw [← zpow_add, add_sub_assoc]
  have h2 : (q ^ n)⁻¹ * q ^ (j - 1 : ℤ) = q ^ (-(n + 1 - j : ℤ)) := by
    rw [← zpow_neg, ← zpow_add]
    congr 1
    ring
  rw [raiseCoeff, ← Units.val_mul, ← Units.val_mul, h1, h2, ← sub_inv_mul_qInt, mul_div_assoc,
    mul_div_cancel_left₀ _ hq]

/-- Example. For `q = 2` and the highest weight `4` the operator `E` maps `F v` to `5/2 v`. -/
theorem raiseCoeff_two_four :
    raiseCoeff (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 4 four_ne_zero) 1 = 5 / 2 := by
  norm_num [raiseCoeff, qInt]

/-- Property. For `s = q ^ n` with a natural number `n` the operator `E` kills `F^(n+1) v`. -/
theorem raiseCoeff_eq_zero (n : ℕ) : raiseCoeff q (q ^ n) (n + 1) = 0 := by
  simp [raiseCoeff]

end Published2.SlTwoVerma.RaiseCoeffTests
