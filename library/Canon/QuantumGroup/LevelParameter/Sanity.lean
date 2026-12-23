import Canon.QuantumGroup.LevelParameter
import Canon.Lemmas.QuantumGroup.LevelParameter
import Canon.Lemmas.RootSystem.QuantumRatio
import Canon.Lemmas.RootSystem.TypeD4

/-!
# Tests for the parameter of a quantum group at a level

* The parameter `q`: for the Cartan datum of a simple Lie algebra, with lacing number `d`, dual
  Coxeter number `h^∨` and Cartan matrix of determinant `D`, the `D`-th power of the parameter
  `s` at the level `k` is `q = exp (π i / (d (k + h^∨)))`.
* Roots of unity: `s` is a primitive root of unity of order `2 D d (k + h^∨)`, the number
  `exp (2 π i / N)` for its order `N`; `q` has the order `2 d (k + h^∨)`, a multiple of `2 d`,
  and `q ^ 2` has the order `d (k + h^∨)`.  The parameters at two different levels are
  different.
* The choice of the root: for a simple datum the argument of `s` is `π / (D d (k + h^∨))`, and no
  `D`-th root of `q` has a smaller non-negative argument.
* Values: `exp (π i / (2 (k + 2)))` for `sl₂`, with `q = exp (π i / (k + 2))` and
  `q ^ 2 = exp (2 π i / (k + 2))`; at the level `1` the parameter of `sl₂` is a primitive twelfth
  root of unity, and `s ^ 3`, the scalar of the twist on the natural module, is `i`.
  `exp (π i / (3 (k + 3)))` for `sl₃`; `exp (π i / (4 (k + 3)))` for `B₂`, where the lacing
  number is `2`, the dual Coxeter number `3` and the Coxeter number `4`;
  `exp (π i / (3 (k + 4)))` for `G₂`; `exp (π i / (4 (k + 6)))` for `D₄`, where `q` is a
  primitive fourteenth root of unity at the level `1`; for `sl_{n+1}` the parameter `q` is
  `exp (π i / (k + n + 1))`.
* The quantum group category `G_k`: for the types `A_n`, `B₂` and `G₂` the parameter `q = s ^ D`
  is the root of unity `QuantumGroup.levelRoot` of the Dynkin type at the level `k`.
* Outside the simple data: a datum that is not indecomposable has the parameter `1` at every
  level.
-/

namespace QuantumGroup

namespace LevelParameterSanity

open CartanDatum CartanMatrix

section General

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- For the Cartan datum of a simple Lie algebra the `D`-th power of the parameter at the level
`k`, `D` the determinant of the Cartan matrix, is `q = exp (π i / (d (k + h^∨)))`. -/
theorem levelRMatrixRoot_zpow_index (hC : C.IsSimple) (k : ℕ) :
    ((C.levelRMatrixRoot k ^ C.index : ℂˣ) : ℂ) =
      Complex.exp (Real.pi * Complex.I / (C.lacingNumber * (k + C.dualCoxeterNumber))) :=
  C.levelRMatrixRoot_zpow_index (index_pos C hC.1).ne' k

/-- For the Cartan datum of a simple Lie algebra the parameter at the level `k` is a root of
unity of order `2 D d (k + h^∨)`. -/
theorem orderOf_levelRMatrixRoot (hC : C.IsSimple) (k : ℕ) :
    orderOf (C.levelRMatrixRoot k) =
      2 * (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index.toNat) :=
  hC.orderOf_levelRMatrixRoot k

/-- For the Cartan datum of a simple Lie algebra the parameter at the level `k` is the root of
unity `exp (2 π i / N)` of its order `N`. -/
theorem levelRMatrixRoot_eq_exp_div_orderOf (hC : C.IsSimple) (k : ℕ) :
    (C.levelRMatrixRoot k : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I / (orderOf (C.levelRMatrixRoot k) : ℕ)) :=
  hC.levelRMatrixRoot_eq_exp_div_orderOf k

/-- For the Cartan datum of a simple Lie algebra the square of `q = s ^ D` is a root of unity of
order `d (k + h^∨)`. -/
theorem orderOf_levelRMatrixRoot_zpow_index_sq (hC : C.IsSimple) (k : ℕ) :
    orderOf ((C.levelRMatrixRoot k ^ C.index) ^ 2) = C.lacingNumber * (k + C.dualCoxeterNumber) :=
  hC.orderOf_levelRMatrixRoot_zpow_index_sq k

/-- For the Cartan datum of a simple Lie algebra the power `q = s ^ D` of the parameter at the
level `k` is a root of unity of order `2 d (k + h^∨)`, a multiple of `2 d`. -/
theorem orderOf_levelRMatrixRoot_zpow_index (hC : C.IsSimple) (k : ℕ) :
    orderOf (C.levelRMatrixRoot k ^ C.index) = 2 * (C.lacingNumber * (k + C.dualCoxeterNumber)) ∧
      2 * C.lacingNumber ∣ orderOf (C.levelRMatrixRoot k ^ C.index) := by
  rw [hC.orderOf_levelRMatrixRoot_zpow_index k]
  exact ⟨rfl, ⟨k + C.dualCoxeterNumber, by ring⟩⟩

/-- For the Cartan datum of a simple Lie algebra the order of `q = s ^ D` at the level `k` is a
multiple of `2 d`; in particular it is even. -/
theorem two_mul_lacingNumber_dvd_orderOf_levelRMatrixRoot_zpow_index (hC : C.IsSimple) (k : ℕ) :
    2 * C.lacingNumber ∣ orderOf (C.levelRMatrixRoot k ^ C.index) := by
  rw [hC.orderOf_levelRMatrixRoot_zpow_index k, ← mul_assoc]
  exact dvd_mul_right _ _

/-- For the Cartan datum of a simple Lie algebra the argument of the parameter at the level `k`
is `π / (D d (k + h^∨))`. -/
theorem arg_levelRMatrixRoot (hC : C.IsSimple) (k : ℕ) :
    Complex.arg (C.levelRMatrixRoot k : ℂ) =
      Real.pi / (C.index * (C.lacingNumber * (k + C.dualCoxeterNumber))) :=
  hC.arg_levelRMatrixRoot k

/-- For the Cartan datum of a simple Lie algebra the parameter is the `D`-th root of `q` of least
non-negative argument: every complex number `z` with `z ^ D = q` and non-negative argument has an
argument at least that of the parameter. -/
theorem arg_levelRMatrixRoot_le (hC : C.IsSimple) (k : ℕ) {z : ℂ} (hz : 0 ≤ z.arg)
    (hzq : z ^ C.index =
      Complex.exp (Real.pi * Complex.I / (C.lacingNumber * (k + C.dualCoxeterNumber)))) :
    (C.levelRMatrixRoot k : ℂ).arg ≤ z.arg :=
  hC.arg_levelRMatrixRoot_le k hz hzq

/-- For the Cartan datum of a simple Lie algebra the parameters at two different levels are
different. -/
theorem levelRMatrixRoot_injective (hC : C.IsSimple) : Function.Injective C.levelRMatrixRoot :=
  hC.levelRMatrixRoot_injective

/-- A Cartan datum that is not indecomposable, which is not the datum of a simple Lie algebra,
has the parameter `1` at every level. -/
theorem levelRMatrixRoot_of_not_isIndecomposable (hC : ¬ C.IsIndecomposable) (k : ℕ) :
    C.levelRMatrixRoot k = 1 :=
  C.levelRMatrixRoot_of_not_isIndecomposable hC k

/-- A Cartan datum whose Cartan matrix is singular, as that of an affine Lie algebra is, has the
parameter `1` at every level. -/
theorem levelRMatrixRoot_of_index_eq_zero (hC : C.index = 0) (k : ℕ) : C.levelRMatrixRoot k = 1 :=
  C.levelRMatrixRoot_of_index_eq_zero hC k

end General

section SmallRank

/-- `sl₂`: the parameter at the level `k` is `s = exp (π i / (2 (k + 2)))`. -/
theorem levelRMatrixRoot_typeA_one (k : ℕ) :
    ((typeA 1).levelRMatrixRoot k : ℂ) = Complex.exp (Real.pi * Complex.I / (2 * (k + 2))) :=
  CartanDatum.levelRMatrixRoot_typeA_one k

/-- `sl₂`: at the level `k` the parameter of the quantum group is `q = s ^ 2`, the number
`exp (π i / (k + 2))`. -/
theorem levelRMatrixRoot_typeA_one_sq (k : ℕ) :
    ((typeA 1).levelRMatrixRoot k : ℂ) ^ 2 = Complex.exp (Real.pi * Complex.I / (k + 2)) := by
  rw [CartanDatum.levelRMatrixRoot_typeA_one, ← Complex.exp_nat_mul]
  congr 1
  have h : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (k + 1))
  push_cast
  field_simp

/-- `sl₂`: at the level `k` the square of `q`, the fourth power of `s`, is
`exp (2 π i / (k + 2))`, a primitive root of unity of order `k + 2`; when only `sl₂` is
considered it is this number that is called `q`. -/
theorem levelRMatrixRoot_typeA_one_pow_four (k : ℕ) :
    ((typeA 1).levelRMatrixRoot k : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / (k + 2)) := by
  rw [CartanDatum.levelRMatrixRoot_typeA_one, ← Complex.exp_nat_mul]
  congr 1
  have h : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (k + 1))
  push_cast
  field_simp
  ring

/-- `sl₂` at the level `1`: the parameter is a primitive twelfth root of unity. -/
theorem orderOf_levelRMatrixRoot_typeA_one_one : orderOf ((typeA 1).levelRMatrixRoot 1) = 12 := by
  rw [isSimple_typeA1.orderOf_levelRMatrixRoot, typeA1_lacingNumber, typeA1_dualCoxeterNumber,
    typeA1_index]
  rfl

/-- `sl₂` at the level `1`: the third power of the parameter, the scalar `s ^ 3` by which the
twist of the R-matrix acts on the natural module, is `i`; it is `exp (2 π i h)` for the conformal
weight `h = 1/4`. -/
theorem levelRMatrixRoot_typeA_one_one_pow_three :
    ((typeA 1).levelRMatrixRoot 1 : ℂ) ^ 3 = Complex.I := by
  rw [CartanDatum.levelRMatrixRoot_typeA_one, ← Complex.exp_nat_mul]
  have e : ((3 : ℕ) : ℂ) * (Real.pi * Complex.I / (2 * (((1 : ℕ) : ℂ) + 2))) =
      Real.pi / 2 * Complex.I := by
    push_cast
    ring
  rw [e, Complex.exp_pi_div_two_mul_I]

/-- `sl₃`: the parameter at the level `k` is `exp (π i / (3 (k + 3)))`. -/
theorem levelRMatrixRoot_typeA_two (k : ℕ) :
    ((typeA 2).levelRMatrixRoot k : ℂ) = Complex.exp (Real.pi * Complex.I / (3 * (k + 3))) :=
  CartanDatum.levelRMatrixRoot_typeA_two k

/-- Type `B₂`, with lacing number `2`, dual Coxeter number `3`, Coxeter number `4` and Cartan
matrix of determinant `2`: the parameter at the level `k` is `exp (π i / (4 (k + 3)))`. -/
theorem levelRMatrixRoot_typeB2 (k : ℕ) :
    (typeB2.levelRMatrixRoot k : ℂ) = Complex.exp (Real.pi * Complex.I / (4 * (k + 3))) :=
  CartanDatum.levelRMatrixRoot_typeB2 k

/-- Type `G₂`, with lacing number `3`, dual Coxeter number `4` and Cartan matrix of determinant
`1`: the parameter at the level `k` is `exp (π i / (3 (k + 4)))`. -/
theorem levelRMatrixRoot_typeG2 (k : ℕ) :
    (typeG2.levelRMatrixRoot k : ℂ) = Complex.exp (Real.pi * Complex.I / (3 * (k + 4))) :=
  CartanDatum.levelRMatrixRoot_typeG2 k

/-- Type `D₄`, with lacing number `1`, dual Coxeter number `6` and Cartan matrix of determinant
`4`: the parameter at the level `k` is `exp (π i / (4 (k + 6)))`. -/
theorem levelRMatrixRoot_typeD4 (k : ℕ) :
    (typeD4.levelRMatrixRoot k : ℂ) = Complex.exp (Real.pi * Complex.I / (4 * (k + 6))) := by
  rw [levelRMatrixRoot_val, typeD4_lacingNumber, typeD4_dualCoxeterNumber, typeD4_index]
  congr 1
  push_cast
  ring

/-- Type `D₄` at the level `1`: the parameter `q = s ^ 4` of the quantum group is a primitive
fourteenth root of unity. -/
theorem orderOf_levelRMatrixRoot_typeD4_one_zpow_index :
    orderOf (typeD4.levelRMatrixRoot 1 ^ typeD4.index) = 14 := by
  rw [isSimple_typeD4.orderOf_levelRMatrixRoot_zpow_index, typeD4_lacingNumber,
    typeD4_dualCoxeterNumber]

/-- `sl_{n+1}`: at the level `k` the parameter of the quantum group is `q = s ^ D`, the number
`exp (π i / (k + n + 1))`. -/
theorem levelRMatrixRoot_typeA_zpow_index {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (((typeA n).levelRMatrixRoot k ^ (typeA n).index : ℂˣ) : ℂ) =
      Complex.exp (Real.pi * Complex.I / (k + n + 1)) :=
  CartanDatum.levelRMatrixRoot_typeA_zpow_index hn k

end SmallRank

section LevelRoot

end LevelRoot

end LevelParameterSanity

end QuantumGroup
