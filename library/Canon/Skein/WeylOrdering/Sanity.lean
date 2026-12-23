import Canon.Skein.WeylOrdering
import Canon.Lemmas.Skein.WeylOrdering
import Canon.Lemmas.Skein.ChekhovFock
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Algebra.Rat

/-!
# Tests for the Weyl quantum ordering

The Weyl quantum ordering is computed for monomials of length `0`, `1`, `2` and `3` and for
the powers of two units that commute up to `ω ^ 2`, it is shown to be invariant under all
permutations of the factors when these commute up to powers of `ω`, and it is evaluated on a
pair of rational `2 × 2` matrices `Y`, `X` with `Y * X = 2 ^ 2 • (X * Y)`, where the plain
product does depend on the order. The last tests show how it changes when `ω` is replaced by
`-ω`.
-/

namespace Skein.WeylOrderingSanity

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-! ### Short monomials -/

/-- The Weyl ordering of the empty monomial is `1`. -/
theorem weylOrdering_empty (ω : Rˣ) (a : Fin 0 → Fin 0 → ℤ) (Y : Fin 0 → A) :
    weylOrdering ω a Y = 1 := by
  rw [weylOrdering_eq_weylWord]
  exact weylWord_nil ω a Y

/-- The Weyl ordering of a single factor is that factor. -/
theorem weylOrdering_single (ω : Rˣ) (a : Fin 1 → Fin 1 → ℤ) (Y : Fin 1 → A) :
    weylOrdering ω a Y = Y 0 := by
  simp [weylOrdering]

/-- The Weyl ordering of two factors with commutation exponent `a 0 1`:
`[Y₀ Y₁] = ω ^ (-a 0 1) • (Y₀ * Y₁)`. -/
theorem weylOrdering_pair (ω : Rˣ) (a : Fin 2 → Fin 2 → ℤ) (Y : Fin 2 → A) :
    weylOrdering ω a Y = ((ω ^ (-a 0 1) : Rˣ) : R) • (Y 0 * Y 1) := by
  have h : ∑ i : Fin 2, ∑ j ∈ Finset.Ioi i, a i j = a 0 1 := by
    rw [sum_Ioi_eq_pairSum]
    simp [List.finRange_succ, pairSum_cons, pairSum_nil]
  simp [weylOrdering, h]

/-- For two factors with `Y₀ * Y₁ = ω ^ (2 * a) • (Y₁ * Y₀)` the Weyl ordering is also
`ω ^ a • (Y₁ * Y₀)`: the two ways of writing the ordered monomial of two generators. -/
theorem weylOrdering_pair_comm (ω : Rˣ) (a : ℤ) (Y₀ Y₁ : A)
    (h : Y₀ * Y₁ = ((ω ^ (2 * a) : Rˣ) : R) • (Y₁ * Y₀)) :
    weylOrdering ω ![![0, a], ![-a, 0]] ![Y₀, Y₁] = ((ω ^ a : Rˣ) : R) • (Y₁ * Y₀) := by
  rw [weylOrdering_pair]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h, smul_smul, ← Units.val_mul, ← zpow_add]
  congr 3
  ring

/-- The Weyl ordering of three factors: the exponents of the three pairs `0 < 1`, `0 < 2`,
`1 < 2` are subtracted. -/
theorem weylOrdering_triple (ω : Rˣ) (a : Fin 3 → Fin 3 → ℤ) (Y : Fin 3 → A) :
    weylOrdering ω a Y = ((ω ^ (-(a 0 1 + a 0 2 + a 1 2)) : Rˣ) : R) • (Y 0 * Y 1 * Y 2) := by
  have h : ∑ i : Fin 3, ∑ j ∈ Finset.Ioi i, a i j = a 0 1 + a 0 2 + a 1 2 := by
    rw [sum_Ioi_eq_pairSum]
    simp [List.finRange_succ, pairSum_cons, pairSum_nil, add_assoc]
  simp [weylOrdering, h, mul_assoc]

/-- When all commutation exponents vanish, the Weyl ordering is the plain product. -/
theorem weylOrdering_zero_exponents (ω : Rˣ) {k : ℕ} (Y : Fin k → A) :
    weylOrdering ω (fun _ _ => 0) Y = (List.ofFn Y).prod := by
  simp [weylOrdering]

/-! ### Invariance under permutations -/

/-- The Weyl ordering does not depend on the order of the factors: for factors that commute up
to the powers `ω ^ (2 * a i j)`, with `a` antisymmetric, it is unchanged when the factors and the
exponents are permuted. -/
theorem weylOrdering_perm_invariant (ω : Rˣ) {k : ℕ} (a : Fin k → Fin k → ℤ) (Y : Fin k → A)
    (ha : ∀ i j, a j i = -a i j)
    (hY : ∀ i j, Y i * Y j = ((ω ^ (2 * a i j) : Rˣ) : R) • (Y j * Y i))
    (π : Equiv.Perm (Fin k)) :
    weylOrdering ω (fun i j => a (π i) (π j)) (Y ∘ π) = weylOrdering ω a Y :=
  weylOrdering_perm ω a Y ha hY π

/-- Exchanging two factors with `Y₀ * Y₁ = ω ^ (2 * a) • (Y₁ * Y₀)` does not change the Weyl
ordering. -/
theorem weylOrdering_pair_swap (ω : Rˣ) (a : ℤ) (Y₀ Y₁ : A)
    (h : Y₀ * Y₁ = ((ω ^ (2 * a) : Rˣ) : R) • (Y₁ * Y₀)) :
    weylOrdering ω ![![0, -a], ![a, 0]] ![Y₁, Y₀] = weylOrdering ω ![![0, a], ![-a, 0]] ![Y₀, Y₁] := by
  rw [weylOrdering_pair_comm ω a Y₀ Y₁ h, weylOrdering_pair]
  simp

/-- The value used for the quantum trace. For units `Z₁`, `Z₂` with
`Z₁ * Z₂ = ω ^ 2 • (Z₂ * Z₁)` and integer exponents `m`, `n`, the powers satisfy
`Z₁ ^ m * Z₂ ^ n = ω ^ (2 * (m * n)) • (Z₂ ^ n * Z₁ ^ m)`, and the Weyl ordering of the monomial
`Z₁ ^ m * Z₂ ^ n` is `ω ^ (-(m * n)) • (Z₁ ^ m * Z₂ ^ n) = ω ^ (m * n) • (Z₂ ^ n * Z₁ ^ m)`. For
exponents `ε₁, ε₂ = ±1` this is
`[Z₁ ^ ε₁ Z₂ ^ ε₂] = ω ^ (-ε₁ ε₂) Z₁ ^ ε₁ Z₂ ^ ε₂ = ω ^ (ε₁ ε₂) Z₂ ^ ε₂ Z₁ ^ ε₁`. -/
theorem weylOrdering_zpow_pair {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (ω : Rˣ)
    (Z₁ Z₂ : Aˣ) (h : (Z₁ : A) * Z₂ = ((ω ^ (2 : ℤ) : Rˣ) : R) • ((Z₂ : A) * Z₁)) (m n : ℤ) :
    weylOrdering ω ![![0, m * n], ![-(m * n), 0]] ![((Z₁ ^ m : Aˣ) : A), ((Z₂ ^ n : Aˣ) : A)] =
        ((ω ^ (-(m * n)) : Rˣ) : R) • (((Z₁ ^ m : Aˣ) : A) * ((Z₂ ^ n : Aˣ) : A)) ∧
      weylOrdering ω ![![0, m * n], ![-(m * n), 0]] ![((Z₁ ^ m : Aˣ) : A), ((Z₂ ^ n : Aˣ) : A)] =
        ((ω ^ (m * n) : Rˣ) : R) • (((Z₂ ^ n : Aˣ) : A) * ((Z₁ ^ m : Aˣ) : A)) := by
  have hpow : ((Z₁ ^ m : Aˣ) : A) * ((Z₂ ^ n : Aˣ) : A) =
      ((ω ^ (2 * (m * n)) : Rˣ) : R) • (((Z₂ ^ n : Aˣ) : A) * ((Z₁ ^ m : Aˣ) : A)) := by
    rw [QuantumTorus.zpow_mul_zpow_of_mul ω Z₁ Z₂ 2 h m n]
    congr 3
    ring
  refine ⟨?_, weylOrdering_pair_comm ω (m * n) _ _ hpow⟩
  rw [weylOrdering_pair]
  simp

/-! ### Two matrices that commute up to a scalar -/

/-- The unit `2` of the rational numbers. -/
def two : ℚˣ := Units.mk0 2 (by norm_num)

/-- The elementary matrix with entry `1` in the first row and the second column. -/
def matY : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]

/-- The diagonal matrix with entries `1` and `4`. -/
def matX : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 4]

/-- The two matrices commute up to the scalar `2 ^ 2`: `Y * X = 2 ^ (2 * 1) • (X * Y)`. -/
theorem matY_mul_matX : matY * matX = ((two ^ (2 * 1 : ℤ) : ℚˣ) : ℚ) • (matX * matY) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [matY, matX, two, Matrix.mul_apply, Fin.sum_univ_two]

/-- The plain products of the two matrices in the two orders differ. -/
theorem matY_mul_matX_ne : matY * matX ≠ matX * matY := by
  intro h
  have h1 := congrFun (congrFun h 0) 1
  norm_num [matY, matX, Matrix.mul_apply, Fin.sum_univ_two] at h1

/-- The Weyl ordering of the monomial `Y * X` is `2 • Y`. -/
theorem weylOrdering_matY_matX :
    weylOrdering two ![![0, 1], ![-1, 0]] ![matY, matX] = (2 : ℚ) • matY := by
  rw [weylOrdering_pair]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [matY, matX, two, Matrix.mul_apply, Fin.sum_univ_two]

/-- The Weyl ordering of the monomial `X * Y`, with the exponents exchanged accordingly, is
`2 • Y` as well. -/
theorem weylOrdering_matX_matY :
    weylOrdering two ![![0, -1], ![1, 0]] ![matX, matY] = (2 : ℚ) • matY := by
  rw [weylOrdering_pair]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [matY, matX, two, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Dependence on the unit -/

/-- Replacing `ω` by `-ω` multiplies the Weyl ordering by the sign `(-1) ^ ∑ i < j, a i j`: the
Weyl ordering depends on `ω`, and not only on `ω ^ 2` as the commutation relations do. -/
theorem weylOrdering_neg {R A : Type*} [CommRing R] [Semiring A] [Algebra R A] (ω : Rˣ) {k : ℕ}
    (a : Fin k → Fin k → ℤ) (Y : Fin k → A) :
    weylOrdering (-ω) a Y =
      (((-1 : Rˣ) ^ (∑ i, ∑ j ∈ Finset.Ioi i, a i j) : Rˣ) : R) • weylOrdering ω a Y := by
  have h : ∀ s : ℤ, (-ω) ^ (-s) = (-1 : Rˣ) ^ s * ω ^ (-s) := fun s => by
    rw [neg_eq_neg_one_mul ω, mul_zpow, zpow_neg (-1 : Rˣ), ← inv_zpow, inv_neg, inv_one]
  rw [weylOrdering, weylOrdering, smul_smul, ← Units.val_mul, h]

/-- For the two matrices the Weyl ordering of `Y * X` with respect to the unit `-2`, which has the
same square as `2`, is `-2 • Y` and not `2 • Y`. -/
theorem weylOrdering_neg_matY_matX :
    weylOrdering (-two) ![![0, 1], ![-1, 0]] ![matY, matX] = (-2 : ℚ) • matY := by
  rw [weylOrdering_pair]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [matY, matX, two, Matrix.mul_apply, Fin.sum_univ_two]

end Skein.WeylOrderingSanity
