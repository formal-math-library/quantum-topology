/-
Tests for the powers of the Cartan element on weight modules of quantum `sl₂`.
-/
import Canon.Published3.QuantumSl2.WeightPower
import Canon.Published3.QuantumSl2.Irreducible
import Canon.Lemmas.QuantumSl2.Fundamental

/-!
# Tests

* The operator `u ^ H`: at `u = q` and at the powers of `q`; it is multiplicative in `u`; how it
  commutes with `E`; its value on tensor products and on the fundamental module.
* The value of the unknot: on the unit module, on the irreducible modules and on tensor products.
-/

namespace Published3.QuantumSl2.WeightPowerSanity

open CategoryTheory MonoidalCategory _root_.QuantumSl2 QuantumGroup

open scoped Kronecker

universe u

variable {k : Type u} [Field k] {q : kˣ}

/-- The operator `q ^ H` is the action of `K`, and `q⁻¹ ^ H` that of `K⁻¹`. -/
theorem weightPower_self (X : WeightModuleB q) :
    weightPower X q = X.K ∧ weightPower X q⁻¹ = X.Kinv := by
  refine ⟨rfl, congrArg Matrix.diagonal (funext fun i => ?_)⟩
  rw [inv_zpow']

/-- The operators `u ^ H` form a representation of the group of units. -/
theorem weightPower_mul (X : WeightModuleB q) (u v : kˣ) :
    weightPower X (u * v) = weightPower X u * weightPower X v ∧ weightPower X (1 : kˣ) = 1 := by
  constructor
  · rw [weightPower, weightPower, weightPower, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => by rw [mul_zpow, Units.val_mul])
  · rw [weightPower, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i => by rw [one_zpow, Units.val_one])

/-- The operator `(q ^ n) ^ H` is the action of `K ^ n`. -/
theorem weightPower_pow (X : WeightModuleB q) (n : ℕ) : weightPower X (q ^ n) = X.K ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, (weightPower_mul X 1 1).2]
  | succ n ih => rw [pow_succ, pow_succ, (weightPower_mul X _ _).1, ih, (weightPower_self X).1]

/-- `u ^ H E = u ^ 2 E u ^ H`: the generator `E` raises weights by `2`. -/
theorem weightPower_mul_E (X : WeightModuleB q) (u : kˣ) :
    weightPower X u * X.E = (u : k) ^ 2 • (X.E * weightPower X u) := by
  ext i j
  rw [weightPower, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
  by_cases h : X.E i j = 0
  · rw [h, mul_zero, zero_mul, mul_zero]
  · rw [X.E_wt i j h, zpow_add, Units.val_mul, zpow_ofNat, Units.val_pow_eq_pow_val]
    ring

/-- On a tensor product `u ^ H` acts by `u ^ H ⊗ u ^ H`. -/
theorem weightPower_tensor (X Y : WeightModuleB q) (u : kˣ) :
    weightPower (X ⊗ Y) u = weightPower X u ⊗ₖ weightPower Y u := by
  rw [weightPower, weightPower, weightPower, Matrix.diagonal_kronecker_diagonal]
  exact congrArg Matrix.diagonal (funext fun i => by rw [← Units.val_mul, ← zpow_add]; rfl)

/-- On the fundamental module `u ^ H` has the eigenvalues `u` and `u⁻¹`. -/
theorem weightPower_stdModule (u : kˣ) :
    weightPower (stdModule q) u = !![(u : k), 0; 0, (u : k)⁻¹] := by
  ext i j
  change Matrix.diagonal (fun i : Fin 2 => ((u ^ (![1, -1] i : ℤ) : kˣ) : k)) i j = _
  fin_cases i <;> fin_cases j <;> simp

/-- The unknot coloured by the unit module has the value `1`. -/
theorem unknotBracket_unit : unknotBracket (𝟙_ (WeightModuleB q)) = 1 := by
  change ∑ _ : Unit, (((-q) ^ (0 : ℤ) : kˣ) : k) = 1
  simp

/-- The unknot coloured by the fundamental module has the value `-q - q⁻¹`. -/
theorem unknotBracket_stdModule : unknotBracket (stdModule q) = -(q : k) - (q : k)⁻¹ := by
  rw [unknotBracket, weightPower_stdModule]
  exact (Matrix.trace_fin_two_of _ _ _ _).trans (by rw [Units.val_neg, inv_neg, sub_eq_add_neg])

/-- The unknot coloured by the irreducible module of highest weight `n` has the value
`(-1) ^ n [n + 1]`. -/
theorem unknotBracket_irreducibleModule (n : ℕ) :
    unknotBracket (irreducibleModule q n) = (-1) ^ n * qInt q ((n : ℤ) + 1) := by
  rw [← WeightModuleB.qTrace_id_weylModule, WeightModuleB.qTrace, WeightModuleB.id_val,
    Matrix.one_mul, WeightModuleB.K, Matrix.trace_diagonal, unknotBracket, weightPower,
    Matrix.trace_diagonal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun (i : Fin (n + 1)) _ => ?_
  change (((-q) ^ ((n : ℤ) - 2 * (i : ℕ)) : kˣ) : k) =
    (-1) ^ n * ((q ^ ((n : ℤ) - 2 * (i : ℕ)) : kˣ) : k)
  rw [← neg_one_mul q, mul_zpow, zpow_sub, zpow_mul, Units.val_mul]
  norm_num

/-- The value of the unknot is multiplicative for tensor products. -/
theorem unknotBracket_tensor (X Y : WeightModuleB q) :
    unknotBracket (X ⊗ Y) = unknotBracket X * unknotBracket Y := by
  rw [unknotBracket, weightPower_tensor]
  exact Matrix.trace_kronecker _ _

end Published3.QuantumSl2.WeightPowerSanity
