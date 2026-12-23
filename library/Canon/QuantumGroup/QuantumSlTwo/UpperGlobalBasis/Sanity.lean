import Canon.QuantumGroup.QuantumSlTwo.UpperGlobalBasis
import Canon.Lemmas.QuantumGroup.QuantumSlTwo.WeylCoeff
import Canon.Lemmas.QuantumGroup.DeConciniKac

/-!
# Tests for the upper global basis of `O_q(SL₂)`
-/

noncomputable section

open Matrix Crystal

open scoped Pointwise

namespace QuantumGroup

namespace QuantumSlTwo

namespace UpperGlobalBasisSanity

/-!
## The modules `V(n)`
-/

/-- The module `V(n)` is the Weyl module of highest weight `n`. -/
theorem simpleRep_eq (n : ℕ) : simpleRep n = genericWeylRep n :=
  rfl

/-- The first basis vector `u_n` of `V(n)` is killed by `E`. -/
theorem simpleRep_E_mulVec_single_zero (n : ℕ) :
    simpleRep n (E (genericParameter ℚ)) *ᵥ Pi.single 0 1 = 0 := by
  rw [simpleRep_eq, weylRep_E, E_mulVec_single_zero]

/-- The basis vector `e_k` of `V(n)` has weight `n - 2 k`: `K e_k = q ^ (n - 2 k) e_k`. In
particular `u_n = e_0` has weight `n`. -/
theorem simpleRep_K_mulVec_single (n : ℕ) (k : Fin n.succ) :
    simpleRep n (K (genericParameter ℚ)) *ᵥ Pi.single k 1 =
      (RatFunc.X : RatFunc ℚ) ^ ((n : ℤ) - 2 * ((k : ℕ) : ℤ)) • Pi.single k 1 := by
  rw [simpleRep_eq, weylRep_K, K_mulVec_single]
  rfl

/-- The vectors `F^(k) u_n`, `0 ≤ k ≤ n`, are the standard basis vectors of `V(n)`. -/
theorem lowerVector_eq_single (n : ℕ) (k : Fin n.succ) : lowerVector n k = Pi.single k 1 := by
  rw [lowerVector, simpleRep_eq, genericWeylRep_dividedPower_F, FDiv_mulVec_single_zero]

/-- The divided powers `F^(k)` with `k > n` kill the highest weight vector of `V(n)`. -/
theorem lowerVector_eq_zero {n k : ℕ} (h : n < k) : lowerVector n k = 0 := by
  rw [lowerVector, simpleRep_eq, genericWeylRep_dividedPower_F,
    FDiv_mulVec_single_zero_of_lt _ _ h]

/-- `E F^(k+1) u_n = [n - k] F^(k) u_n` in `V(n)`, for `k < n`. -/
theorem simpleRep_E_mulVec_lowerVector {n k : ℕ} (h : k < n) :
    simpleRep n (E (genericParameter ℚ)) *ᵥ lowerVector n (k + 1) =
      qInt (genericParameter ℚ) ((n : ℤ) - k) • lowerVector n k := by
  have h1 := lowerVector_eq_single n ⟨k + 1, by omega⟩
  have h2 := lowerVector_eq_single n ⟨k, by omega⟩
  rw [Fin.val_mk] at h1 h2
  rw [h1, h2, simpleRep_eq, weylRep_E]
  funext i
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Sl2Weyl.E_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul]
  by_cases hi : (i : ℕ) = k
  · rw [if_pos (by simp [hi]), if_pos (Fin.ext hi), mul_one, hi, Nat.cast_sub h.le]
  · rw [if_neg (by simpa using hi), if_neg (fun e => hi (by rw [e])), mul_zero]

/-- `F F^(k) u_n = [k + 1] F^(k+1) u_n` in `V(n)`. -/
theorem simpleRep_F_mulVec_lowerVector {n k : ℕ} (h : k < n) :
    simpleRep n (F (genericParameter ℚ)) *ᵥ lowerVector n k =
      qInt (genericParameter ℚ) ((k : ℤ) + 1) • lowerVector n (k + 1) := by
  have h1 := lowerVector_eq_single n ⟨k + 1, by omega⟩
  have h2 := lowerVector_eq_single n ⟨k, by omega⟩
  rw [Fin.val_mk] at h1 h2
  rw [h1, h2, simpleRep_eq, weylRep_F]
  funext i
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Sl2Weyl.F_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul]
  by_cases hi : (i : ℕ) = k + 1
  · rw [if_pos (by simp [hi]), if_pos (Fin.ext hi), mul_one, hi]
    push_cast
    rfl
  · rw [if_neg (by simpa using hi), if_neg (fun e => hi (by rw [e])), mul_zero]

/-- A vector of `V(n)` killed by `E` is a multiple of the highest weight vector `u_n`, so every
nonzero submodule of `V(n)` contains `u_n`: the module is irreducible. -/
theorem eq_smul_single_zero_of_E_mulVec_eq_zero (n : ℕ) (v : Fin n.succ → RatFunc ℚ)
    (h : simpleRep n (E (genericParameter ℚ)) *ᵥ v = 0) : v = v 0 • Pi.single 0 1 := by
  funext j
  rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases hj : j = 0
  · rw [if_pos hj, mul_one, hj]
  · rw [if_neg hj, mul_zero]
    have hj0 : (j : ℕ) ≠ 0 := fun e => hj (Fin.ext e)
    have hjn := j.isLt
    have h1 := congrFun h ⟨(j : ℕ) - 1, by omega⟩
    rw [simpleRep_eq, weylRep_E, Matrix.mulVec, dotProduct, Pi.zero_apply,
      Finset.sum_eq_single j] at h1
    · rw [Sl2Weyl.E_apply, if_pos (by simp; omega)] at h1
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 (qInt_ne_zero _ genericParameter_rat_zpow_eq_one (by
          simp only
          omega))
      · exact h2
    · intro l _ hl
      rw [Sl2Weyl.E_apply, if_neg, zero_mul]
      intro e
      exact hl (Fin.ext (by simp only at e; omega))
    · intro hj'
      exact absurd (Finset.mem_univ j) hj'

/-- For `n = 1` the module `V(1)` is the standard representation: `E`, `F`, `K` act by the
matrices `(0 1; 0 0)`, `(0 0; 1 0)`, `(q 0; 0 q⁻¹)`. -/
theorem simpleRep_one :
    simpleRep 1 (E (genericParameter ℚ)) = !![0, 1; 0, 0] ∧
      simpleRep 1 (F (genericParameter ℚ)) = !![0, 0; 1, 0] ∧
      simpleRep 1 (K (genericParameter ℚ)) = !![RatFunc.X, 0; 0, RatFunc.X⁻¹] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [simpleRep_eq, weylRep_E]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Sl2Weyl.E_apply, qInt_one]
  · rw [simpleRep_eq, weylRep_F]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Sl2Weyl.F_apply, qInt_one]
  · rw [simpleRep_eq, weylRep_K]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Sl2Weyl.K]

/-!
## The crystal lattices of `V(n)` and of its dual
-/

/-- The lower crystal lattice `L^low(n)` consists of the vectors whose coordinates in the basis
`F^(k) u_n` are regular at `q = 0`. -/
theorem mem_lowerLattice_iff (n : ℕ) (v : Fin n.succ → RatFunc ℚ) :
    v ∈ lowerLattice n ↔ ∀ k, v k ∈ regularAtZero := by
  have h : (fun k : Fin n.succ => lowerVector n k) = fun k : Fin n.succ =>
      (1 : RatFunc ℚ) • (Pi.single k 1 : Fin n.succ → RatFunc ℚ) := by
    funext k
    rw [lowerVector_eq_single, one_smul]
  rw [lowerLattice, h, mem_span_range_smul_single_iff]
  constructor
  · intro hv k
    obtain ⟨y, hy, e⟩ := hv k
    rw [e, one_mul]
    exact hy
  · intro hv k
    exact ⟨v k, hv k, (one_mul _).symm⟩

/-- The upper crystal lattice `L^up(n)` consists of the vectors whose coordinate at `F^(k) u_n`
lies in `q ^ (k (n - k)) A₀`, for every `k`. -/
theorem mem_upperLattice_iff (n : ℕ) (v : Fin n.succ → RatFunc ℚ) :
    v ∈ upperLattice n ↔
      ∀ k : Fin n.succ, ∃ y ∈ regularAtZero, v k = RatFunc.X ^ ((k : ℕ) * (n - (k : ℕ))) * y := by
  have h : (fun k : Fin n.succ => upperVector n k) = fun k : Fin n.succ =>
      (RatFunc.X : RatFunc ℚ) ^ ((k : ℕ) * (n - (k : ℕ))) •
        (Pi.single k 1 : Fin n.succ → RatFunc ℚ) := by
    funext k
    rw [upperVector, lowerVector_eq_single]
  rw [upperLattice, h, mem_span_range_smul_single_iff]

/-- The exponent of `q` in the upper crystal lattice is `((λ, λ) - (μ, μ)) / 2`, for the weights
`λ = n` and `μ = n - 2 k` and the form with `(n, n) = n² / 2`: the vector
`q ^ (k (n - k)) F^(k) u_n` is `q ^ ((n² - (n - 2 k)²) / 4) F^(k) u_n`. -/
theorem upperVector_eq_zpow_smul {n k : ℕ} (h : k ≤ n) :
    upperVector n k =
      (RatFunc.X : RatFunc ℚ) ^ (((n : ℤ) ^ 2 - ((n : ℤ) - 2 * (k : ℤ)) ^ 2) / 4) •
        lowerVector n k := by
  have e : ((n : ℤ) ^ 2 - ((n : ℤ) - 2 * (k : ℤ)) ^ 2) / 4 = ((k * (n - k) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub h]
    exact Int.ediv_eq_of_eq_mul_right (by norm_num) (by ring)
  rw [e, zpow_natCast, upperVector]

/-- The upper crystal lattice of `V(n)` lies in the lower crystal lattice. -/
theorem upperLattice_le_lowerLattice (n : ℕ) : upperLattice n ≤ lowerLattice n := by
  intro v hv
  rw [mem_lowerLattice_iff]
  intro k
  obtain ⟨y, hy, e⟩ := (mem_upperLattice_iff n v).mp hv k
  rw [e]
  exact mul_mem (pow_mem X_mem_regularAtZero _) hy

/-- `1` is not in `q A₀`. -/
theorem one_ne_X_mul {y : RatFunc ℚ} (hy : y ∈ regularAtZero) :
    (1 : RatFunc ℚ) ≠ RatFunc.X * y := fun h => by
  have h1 := congrArg evalZero h
  rw [evalZero_one, evalZero_X_mul hy] at h1
  exact one_ne_zero h1

/-- In `V(2)` the vector `F u_2` of weight `0` lies in the lower crystal lattice and not in the
upper one, which contains `q F u_2`. -/
theorem lowerVector_not_mem_upperLattice :
    lowerVector 2 1 ∈ lowerLattice 2 ∧ lowerVector 2 1 ∉ upperLattice 2 ∧
      (RatFunc.X : RatFunc ℚ) • lowerVector 2 1 ∈ upperLattice 2 := by
  refine ⟨Submodule.subset_span ⟨1, rfl⟩, fun h => ?_, ?_⟩
  · obtain ⟨y, hy, e⟩ := (mem_upperLattice_iff 2 _).mp h 1
    have e1 : lowerVector 2 1 = Pi.single (1 : Fin 3) 1 := lowerVector_eq_single 2 1
    rw [e1] at e
    simp only [Pi.single_eq_same, Fin.val_one, Nat.add_one_sub_one, mul_one, pow_one] at e
    exact one_ne_X_mul hy e
  · have h1 : (RatFunc.X : RatFunc ℚ) • lowerVector 2 1 = upperVector 2 ((1 : Fin 3) : ℕ) := by
      rw [upperVector]
      simp
    rw [h1]
    exact Submodule.subset_span ⟨1, rfl⟩

/-- The lattice `L^up(n)^r` of the dual of `V(n)` consists of the linear forms whose values on
the vectors `F^(k) u_n` are regular at `q = 0`. -/
theorem mem_dualLattice_iff (n : ℕ) (f : Module.Dual (RatFunc ℚ) (Fin n.succ → RatFunc ℚ)) :
    f ∈ dualLattice n ↔ ∀ k, f (Pi.single k 1) ∈ regularAtZero := by
  constructor
  · intro h k
    refine h _ ((mem_lowerLattice_iff n _).mpr fun j => ?_)
    rw [Pi.single_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · intro h v hv
    have hv' := (mem_lowerLattice_iff n v).mp hv
    have e : f v = ∑ k, ∑ l, f (Pi.single k 1) * v l *
        (1 : Matrix (Fin n.succ) (Fin n.succ) (RatFunc ℚ)) k l := by
      rw [← apply_mulVec_eq_sum, Matrix.one_mulVec]
    rw [e]
    refine sum_mem fun k _ => sum_mem fun l _ => mul_mem (mul_mem (h k) (hv' l)) ?_
    rw [Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _

/-- The coordinate forms of the basis `F^(k) u_n` lie in the lattice `L^up(n)^r`. -/
theorem proj_mem_dualLattice (n : ℕ) (k : Fin n.succ) :
    (LinearMap.proj k : Module.Dual (RatFunc ℚ) (Fin n.succ → RatFunc ℚ)) ∈ dualLattice n := by
  refine (mem_dualLattice_iff n _).mpr fun j => ?_
  rw [LinearMap.proj_apply, Pi.single_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

/-- The coordinate forms are the basis dual to the vectors `F^(j) u_n`. -/
theorem proj_lowerVector (n : ℕ) (k j : Fin n.succ) :
    (LinearMap.proj k : Module.Dual (RatFunc ℚ) (Fin n.succ → RatFunc ℚ)) (lowerVector n j) =
      if k = j then 1 else 0 := by
  rw [lowerVector_eq_single, LinearMap.proj_apply, Pi.single_apply]

/-- The form `q⁻¹ e_1^*` on `V(2)` is not in the lattice `L^up(2)^r`. -/
theorem inv_X_smul_proj_not_mem_dualLattice :
    (RatFunc.X : RatFunc ℚ)⁻¹ •
      (LinearMap.proj 1 : Module.Dual (RatFunc ℚ) (Fin (Nat.succ 2) → RatFunc ℚ)) ∉
        dualLattice 2 := fun h => by
  have h1 := (mem_dualLattice_iff 2 _).mp h 1
  simp only [LinearMap.smul_apply, LinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul,
    mul_one] at h1
  exact inv_X_not_mem_regularAtZero h1

/-!
## Matrix coefficients and the coordinate ring
-/

/-- The matrix coefficient of the `k`-th coordinate form and the `l`-th basis vector of `V(n)`
is the entry `(k, l)` of the matrix of `x` on `V(n)`. -/
theorem matrixCoeff_proj_single (n : ℕ) (k l : Fin n.succ) :
    matrixCoeff n (LinearMap.proj k) (Pi.single l 1) = weylCoeff ⟨n, k, l⟩ := by
  refine LinearMap.ext fun x => ?_
  change (simpleRep n x *ᵥ Pi.single l 1) k = genericWeylRep n x k l
  rw [Matrix.mulVec_single_one]
  rfl

/-- The value of a matrix coefficient at the unit of `U`. -/
theorem matrixCoeff_one (n : ℕ) (f : Module.Dual (RatFunc ℚ) (Fin n.succ → RatFunc ℚ))
    (v : Fin n.succ → RatFunc ℚ) : matrixCoeff n f v 1 = f v := by
  change f (simpleRep n 1 *ᵥ v) = f v
  rw [map_one, Matrix.one_mulVec]

/-- The right action of `U` on the dual of `V(n)`: the matrix coefficient of `f` and `y v` at
`x` is the matrix coefficient of `f` and `v` at `x y`. -/
theorem matrixCoeff_mulVec (n : ℕ) (f : Module.Dual (RatFunc ℚ) (Fin n.succ → RatFunc ℚ))
    (v : Fin n.succ → RatFunc ℚ) (x y : QuantumSlTwo (genericParameter ℚ)) :
    matrixCoeff n f (simpleRep n y *ᵥ v) x = matrixCoeff n f v (x * y) := by
  change f (simpleRep n x *ᵥ (simpleRep n y *ᵥ v)) = f (simpleRep n (x * y) *ᵥ v)
  rw [Matrix.mulVec_mulVec, map_mul]

/-- A matrix coefficient is linear in the vector. -/
theorem matrixCoeff_smul (n : ℕ) (f : Module.Dual (RatFunc ℚ) (Fin n.succ → RatFunc ℚ))
    (c : RatFunc ℚ) (v : Fin n.succ → RatFunc ℚ) :
    matrixCoeff n f (c • v) = c • matrixCoeff n f v := by
  refine LinearMap.ext fun x => ?_
  change f (simpleRep n x *ᵥ (c • v)) = c * f (simpleRep n x *ᵥ v)
  rw [Matrix.mulVec_smul, map_smul, smul_eq_mul]

/-- The matrix coefficient of the `k`-th coordinate form and the vector
`q ^ (l (n - l)) F^(l) u_n`. -/
theorem matrixCoeff_proj_upperVector (n : ℕ) (k l : Fin n.succ) :
    matrixCoeff n (LinearMap.proj k) (upperVector n l) =
      (RatFunc.X : RatFunc ℚ) ^ ((l : ℕ) * (n - (l : ℕ))) • weylCoeff ⟨n, k, l⟩ := by
  rw [upperVector, lowerVector_eq_single, matrixCoeff_smul, matrixCoeff_proj_single]

/-- The matrix coefficients of the coordinate forms and the basis vectors of the modules `V(n)`
are linearly independent over `ℚ(q)`. -/
theorem linearIndependent_matrixCoeff :
    LinearIndependent (RatFunc ℚ) fun t : WeylIndex =>
      matrixCoeff t.1 (LinearMap.proj t.2.1) (Pi.single t.2.2 1) := by
  have h : (fun t : WeylIndex => matrixCoeff t.1 (LinearMap.proj t.2.1) (Pi.single t.2.2 1)) =
      weylCoeff := by
    funext t
    exact matrixCoeff_proj_single t.1 t.2.1 t.2.2
  rw [h]
  exact linearIndependent_weylCoeff

/-- The upper crystal lattice `L` of `O_q(SL₂)` is spanned over `A₀` by the matrix coefficients
of the coordinate forms and the vectors `q ^ (l (n - l)) F^(l) u_n`. -/
theorem coordinateLattice_eq : coordinateLattice = weylLattice := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro φ ⟨n, f, hf, v, hv, rfl⟩
    exact mem_weylLattice_of_forall n f v ((mem_dualLattice_iff n f).mp hf)
      ((mem_upperLattice_iff n v).mp hv) _ (fun x => rfl)
  · refine Submodule.span_le.mpr ?_
    rintro φ ⟨⟨n, k, l⟩, rfl⟩
    exact Submodule.subset_span ⟨n, _, proj_mem_dualLattice n k, _,
      Submodule.subset_span ⟨l, rfl⟩, (matrixCoeff_proj_upperVector n k l).symm⟩

/-- The matrix coefficients of the coordinate forms and the vectors `q ^ (l (n - l)) F^(l) u_n`
lie in the upper crystal lattice `L`. -/
theorem matrixCoeff_proj_upperVector_mem (n : ℕ) (k l : Fin n.succ) :
    matrixCoeff n (LinearMap.proj k) (upperVector n l) ∈ coordinateLattice :=
  Submodule.subset_span ⟨n, _, proj_mem_dualLattice n k, _, Submodule.subset_span ⟨l, rfl⟩, rfl⟩

/-!
## The integral forms
-/

/-- The integral form `U_Z` is generated by the divided powers and `K`, `K⁻¹`. -/
theorem integralForm_eq :
    integralForm = Algebra.adjoin (laurentSubalgebra ℤ ℚ) lusztigGenerators :=
  rfl

/-- The divided powers of `E` lie in the integral form `U_Z`. -/
theorem dividedPower_E_mem_integralForm (r : ℕ) :
    dividedPowerB (genericParameter ℚ) (E (genericParameter ℚ)) r ∈ integralForm :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨r, rfl⟩))

/-- The divided powers of `F` lie in the integral form `U_Z`. -/
theorem dividedPower_F_mem_integralForm (r : ℕ) :
    dividedPowerB (genericParameter ℚ) (F (genericParameter ℚ)) r ∈ integralForm :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨r, rfl⟩))

/-- The integral form `U_Z` acts on `V(n)` by matrices with entries in `ℤ[q, q⁻¹]`: it
preserves the lattice spanned over `ℤ[q, q⁻¹]` by the vectors `F^(k) u_n`. -/
theorem simpleRep_apply_mem (n : ℕ) {x : QuantumSlTwo (genericParameter ℚ)}
    (hx : x ∈ integralForm) (i j : Fin n.succ) : simpleRep n x i j ∈ laurentSubalgebra ℤ ℚ :=
  genericWeylRep_apply_mem n hx i j

/-- The element `E² / [2]` lies in the integral form `U_Z`, and `E / [2]` does not. -/
theorem inv_qInt_two_smul_E_sq_mem_integralForm :
    (qInt (genericParameter ℚ) 2)⁻¹ • E (genericParameter ℚ) ^ 2 ∈ integralForm ∧
      (qInt (genericParameter ℚ) 2)⁻¹ • E (genericParameter ℚ) ∉ integralForm := by
  refine ⟨?_, fun h => ?_⟩
  · have h := dividedPower_E_mem_integralForm 2
    rwa [dividedPower_eq_inv_smul, qFactorial_two, ← qInt_two] at h
  · have h1 := simpleRep_apply_mem 1 h 0 1
    rw [map_smul, simpleRep_one.1] at h1
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, mul_one] at h1
    exact inv_qInt_two_not_mem_laurentSubalgebra ℤ ℚ h1

/-- The matrix coefficients of the coordinate forms and the basis vectors of `V(n)` lie in the
integral form `O_Z`. -/
theorem matrixCoeff_mem_coordinateIntegralForm (n : ℕ) (k l : Fin n.succ) :
    matrixCoeff n (LinearMap.proj k) (Pi.single l 1) ∈ coordinateIntegralForm :=
  ⟨Submodule.subset_span ⟨n, _, _, rfl⟩, fun x hx => by
    rw [matrixCoeff_proj_single]
    exact simpleRep_apply_mem n hx k l⟩

/-- The matrix coefficient `x ↦ (x e_2)_0` of `V(2)` divided by `[2]` is not in the integral form
`O_Z`: its value at the divided power `E^(2)` is `1 / [2]`. -/
theorem inv_qInt_two_smul_matrixCoeff_not_mem :
    (qInt (genericParameter ℚ) 2)⁻¹ • matrixCoeff 2 (LinearMap.proj 0) (Pi.single 2 1) ∉
      coordinateIntegralForm := fun h => by
  have h1 := h.2 _ (dividedPower_E_mem_integralForm 2)
  rw [LinearMap.smul_apply, matrixCoeff_proj_single, weylCoeff_apply,
    genericWeylRep_dividedPower_E] at h1
  have h2 : Sl2Weyl.EDiv (genericParameter ℚ) 2 2 (0 : Fin 3) (2 : Fin 3) = 1 :=
    Sl2Weyl.EDiv_self_apply _ 2
  rw [h2, smul_eq_mul, mul_one] at h1
  exact inv_qInt_two_not_mem_laurentSubalgebra ℤ ℚ h1

/-- Half of the matrix coefficient of the trivial module `V(0)` is not in the integral form
`O_Z`: the coefficients are integers. -/
theorem inv_two_smul_matrixCoeff_not_mem :
    (2⁻¹ : RatFunc ℚ) • matrixCoeff 0 (LinearMap.proj 0) (Pi.single 0 1) ∉
      coordinateIntegralForm := fun h => by
  have h1 := h.2 1 (one_mem _)
  rw [LinearMap.smul_apply, matrixCoeff_one, LinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul,
    mul_one] at h1
  exact inv_two_notMem_laurentSubalgebra_int h1

/-!
## The bar involution
-/

/-- The bar involution `φ̄` of a linear form `φ` on `U` is additive. -/
theorem coordinateBar_add (φ : Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ)))
    (x y : QuantumSlTwo (genericParameter ℚ)) :
    coordinateBar φ (x + y) = coordinateBar φ x + coordinateBar φ y := by
  rw [coordinateBar, coordinateBar, coordinateBar, map_add, map_add, map_add]

/-- The bar involution `φ̄` of a linear form `φ` on `U` is linear over `ℚ(q)`. -/
theorem coordinateBar_smul (φ : Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ)))
    (c : RatFunc ℚ) (x : QuantumSlTwo (genericParameter ℚ)) :
    coordinateBar φ (c • x) = c * coordinateBar φ x := by
  rw [coordinateBar, coordinateBar, barInvolution_smul, map_smul, smul_eq_mul, map_mul,
    ratFuncBar_ratFuncBar]

/-- The bar involution of the linear forms on `U` is an involution. -/
theorem ratFuncBar_coordinateBar_bar
    (φ : Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ)))
    (x : QuantumSlTwo (genericParameter ℚ)) :
    ratFuncBar (coordinateBar φ (barInvolution x)) = φ x := by
  have h : barInvolution (barInvolution x) = x := barHom_barHom x
  rw [coordinateBar, ratFuncBar_ratFuncBar, h]

/-- The bar involution of the linear forms on `U` is semilinear for `q ↦ q⁻¹`. -/
theorem coordinateBar_smul_left (c : RatFunc ℚ)
    (φ : Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ)))
    (x : QuantumSlTwo (genericParameter ℚ)) :
    coordinateBar (c • φ) x = ratFuncBar c * coordinateBar φ x := by
  rw [coordinateBar, coordinateBar, LinearMap.smul_apply, smul_eq_mul, map_mul]

/-- The matrix coefficients of the coordinate forms and the basis vectors of `V(n)` are fixed by
the bar involution. -/
theorem coordinateBar_matrixCoeff (n : ℕ) (k l : Fin n.succ)
    (x : QuantumSlTwo (genericParameter ℚ)) :
    coordinateBar (matrixCoeff n (LinearMap.proj k) (Pi.single l 1)) x =
      matrixCoeff n (LinearMap.proj k) (Pi.single l 1) x := by
  rw [matrixCoeff_proj_single]
  exact ratFuncBar_genericWeylRep_bar n x k l

/-- The multiple `q ε` of the matrix coefficient of the trivial module is not fixed by the bar
involution: its bar involution takes the value `q⁻¹` at `1`. -/
theorem coordinateBar_X_smul_matrixCoeff_one :
    coordinateBar ((RatFunc.X : RatFunc ℚ) • matrixCoeff 0 (LinearMap.proj 0) (Pi.single 0 1)) 1 =
      (RatFunc.X : RatFunc ℚ)⁻¹ := by
  rw [coordinateBar_smul_left, coordinateBar_matrixCoeff, matrixCoeff_one, ratFuncBar_X,
    LinearMap.proj_apply, Pi.single_eq_same, mul_one]

/-!
## Elements of the upper global basis
-/

/-- The matrix coefficients of `V(n)` in the column of the highest weight vector `u_n` are
elements of the upper global basis: `G^up(b' ⊗ b)` for `b` the class of `u_n`. -/
theorem isUpperGlobal_zero (n : ℕ) (k : Fin n.succ) :
    IsUpperGlobal n k 0 (matrixCoeff n (LinearMap.proj k) (Pi.single 0 1)) := by
  have h : upperVector n ((0 : Fin n.succ) : ℕ) = Pi.single 0 1 := by
    rw [upperVector, lowerVector_eq_single]
    simp
  refine ⟨matrixCoeff_mem_coordinateIntegralForm n k 0, ?_, coordinateBar_matrixCoeff n k 0, ?_⟩
  · rw [← h]
    exact matrixCoeff_proj_upperVector_mem n k 0
  · rw [h, sub_self]
    exact zero_mem _

/-- The matrix coefficients of `V(n)` in the column of the lowest weight vector `F^(n) u_n` are
elements of the upper global basis. -/
theorem isUpperGlobal_last (n : ℕ) (k : Fin n.succ) :
    IsUpperGlobal n k (Fin.last n)
      (matrixCoeff n (LinearMap.proj k) (Pi.single (Fin.last n) 1)) := by
  have h : upperVector n ((Fin.last n : Fin n.succ) : ℕ) = Pi.single (Fin.last n) 1 := by
    rw [upperVector, lowerVector_eq_single]
    simp
  refine ⟨matrixCoeff_mem_coordinateIntegralForm n k (Fin.last n), ?_,
    coordinateBar_matrixCoeff n k (Fin.last n), ?_⟩
  · rw [← h]
    exact matrixCoeff_proj_upperVector_mem n k (Fin.last n)
  · rw [h, sub_self]
    exact zero_mem _

/-- The matrix coefficient of the trivial module `V(0)` is the counit of `U`: it is
multiplicative, kills `E` and `F` and is `1` on `K`. -/
theorem matrixCoeff_zero :
    (∀ x y : QuantumSlTwo (genericParameter ℚ),
      matrixCoeff 0 (LinearMap.proj 0) (Pi.single 0 1) (x * y) =
        matrixCoeff 0 (LinearMap.proj 0) (Pi.single 0 1) x *
          matrixCoeff 0 (LinearMap.proj 0) (Pi.single 0 1) y) ∧
      matrixCoeff 0 (LinearMap.proj 0) (Pi.single 0 1) (E (genericParameter ℚ)) = 0 ∧
      matrixCoeff 0 (LinearMap.proj 0) (Pi.single 0 1) (F (genericParameter ℚ)) = 0 ∧
      matrixCoeff 0 (LinearMap.proj 0) (Pi.single 0 1) (K (genericParameter ℚ)) = 1 := by
  rw [matrixCoeff_proj_single]
  refine ⟨fun x y => ?_, ?_, ?_, ?_⟩
  · rw [weylCoeff_apply, weylCoeff_apply, weylCoeff_apply, map_mul, Matrix.mul_apply]
    simp
  · rw [weylCoeff_apply, weylRep_E, Sl2Weyl.E_apply]
    simp
  · rw [weylCoeff_apply, weylRep_F, Sl2Weyl.F_apply]
    simp
  · rw [weylCoeff_apply, weylRep_K, Sl2Weyl.K]
    simp

/-- The counit of `U` is an element of the upper global basis of `O_q(SL₂)`. -/
theorem matrixCoeff_zero_mem_upperGlobalBasis :
    matrixCoeff 0 (LinearMap.proj 0) (Pi.single 0 1) ∈ upperGlobalBasis :=
  ⟨0, 0, 0, isUpperGlobal_zero 0 0⟩

/-- The four matrix coefficients of the standard representation `V(1)` are elements of the upper
global basis of `O_q(SL₂)`. -/
theorem matrixCoeff_one_mem_upperGlobalBasis (k l : Fin 2) :
    matrixCoeff 1 (LinearMap.proj k) (Pi.single l 1) ∈ upperGlobalBasis := by
  fin_cases l
  · exact ⟨1, k, 0, isUpperGlobal_zero 1 k⟩
  · exact ⟨1, k, 1, isUpperGlobal_last 1 k⟩

/-- For every `n`, the matrix coefficients of `V(n)` in the column of the highest weight vector
`u_n` and in the column of the lowest weight vector `F^(n) u_n` are elements of the upper global
basis of `O_q(SL₂)`. -/
theorem matrixCoeff_single_zero_last_mem_upperGlobalBasis (n : ℕ) (k : Fin n.succ) :
    matrixCoeff n (LinearMap.proj k) (Pi.single 0 1) ∈ upperGlobalBasis ∧
      matrixCoeff n (LinearMap.proj k) (Pi.single (Fin.last n) 1) ∈ upperGlobalBasis :=
  ⟨⟨n, k, 0, isUpperGlobal_zero n k⟩, ⟨n, k, Fin.last n, isUpperGlobal_last n k⟩⟩

/-- The values of the four matrix coefficients of the standard representation `V(1)` on the
generators: the entries of the matrices `(0 1; 0 0)`, `(0 0; 1 0)` and `(q 0; 0 q⁻¹)`. -/
theorem matrixCoeff_one_apply (k l : Fin 2) :
    matrixCoeff 1 (LinearMap.proj k) (Pi.single l 1) (E (genericParameter ℚ)) =
        !![(0 : RatFunc ℚ), 1; 0, 0] k l ∧
      matrixCoeff 1 (LinearMap.proj k) (Pi.single l 1) (F (genericParameter ℚ)) =
        !![(0 : RatFunc ℚ), 0; 1, 0] k l ∧
      matrixCoeff 1 (LinearMap.proj k) (Pi.single l 1) (K (genericParameter ℚ)) =
        !![(RatFunc.X : RatFunc ℚ), 0; 0, RatFunc.X⁻¹] k l := by
  rw [matrixCoeff_proj_single]
  exact ⟨congrFun (congrFun simpleRep_one.1 k) l, congrFun (congrFun simpleRep_one.2.1 k) l,
    congrFun (congrFun simpleRep_one.2.2 k) l⟩

/-- The uniqueness of the elements of the upper global basis: two linear forms that are both
`G^up(b' ⊗ b)` for the same `(b', b)` are equal. -/
theorem isUpperGlobal_unique {n : ℕ} {k l : Fin n.succ}
    {φ₁ φ₂ : Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))}
    (h₁ : IsUpperGlobal n k l φ₁) (h₂ : IsUpperGlobal n k l φ₂) : φ₁ = φ₂ := by
  have h : φ₁ - φ₂ ∈ (RatFunc.X : RatFunc ℚ) • coordinateLattice := by
    have h3 := sub_mem h₁.2.2.2 h₂.2.2.2
    rwa [sub_sub_sub_cancel_right] at h3
  rw [coordinateLattice_eq] at h
  refine sub_eq_zero.mp (eq_zero_of_mem_X_smul_weylLattice h (fun x => ?_) (fun a b c => ?_))
  · have e1 := h₁.2.2.1 x
    have e2 := h₂.2.2.1 x
    rw [coordinateBar] at e1 e2
    rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, e1, e2]
  · exact sub_mem (h₁.1.2 _ (fef_mem_adjoin a b c)) (h₂.1.2 _ (fef_mem_adjoin a b c))

/-- For every `n` and `k` there is exactly one element `G^up(b' ⊗ b)` with `b` the class of the
highest weight vector `u_n` and `b'` dual to the class of `F^(k) u_n`. -/
theorem existsUnique_isUpperGlobal_zero (n : ℕ) (k : Fin n.succ) :
    ∃! φ, IsUpperGlobal n k 0 φ :=
  ⟨_, isUpperGlobal_zero n k, fun _ h => isUpperGlobal_unique h (isUpperGlobal_zero n k)⟩

/-- The elements of the upper global basis are determined by their classes in `L / q L`: two
elements of the basis whose difference lies in `q L` are equal. -/
theorem eq_of_sub_mem_X_smul_coordinateLattice
    {φ₁ φ₂ : Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))}
    (h₁ : φ₁ ∈ upperGlobalBasis) (h₂ : φ₂ ∈ upperGlobalBasis)
    (h : φ₁ - φ₂ ∈ (RatFunc.X : RatFunc ℚ) • coordinateLattice) : φ₁ = φ₂ := by
  obtain ⟨n, k, l, h₁⟩ := h₁
  obtain ⟨n', k', l', h₂⟩ := h₂
  refine isUpperGlobal_unique h₁ ⟨h₂.1, h₂.2.1, h₂.2.2.1, ?_⟩
  have e : φ₂ - matrixCoeff n (LinearMap.proj k) (upperVector n l) =
      φ₁ - matrixCoeff n (LinearMap.proj k) (upperVector n l) - (φ₁ - φ₂) := by
    abel
  rw [e]
  exact sub_mem h₁.2.2.2 h

/-- The coefficients of an element `G^up(b' ⊗ b)` of the upper global basis in the matrix
coefficients: the coefficient of the matrix coefficient of the `k'`-th coordinate form and the
vector `F^(l') u_m` lies in `q ^ (l' (m - l')) (δ + q A₀)`, where `δ` is `1` for the index
`(n, k, l)` of `(b', b)` and `0` otherwise. -/
theorem coeff_of_isUpperGlobal {n : ℕ} {k l : Fin n.succ} {g : WeylIndex →₀ RatFunc ℚ}
    (h : IsUpperGlobal n k l (Finsupp.linearCombination (RatFunc ℚ) weylCoeff g))
    (t : WeylIndex) :
    ∃ y ∈ regularAtZero, g t = RatFunc.X ^ ((t.2.2 : ℕ) * (t.1 - (t.2.2 : ℕ))) *
      ((if t = ⟨n, k, l⟩ then 1 else 0) + RatFunc.X * y) := by
  have h1 := h.2.2.2
  rw [matrixCoeff_proj_upperVector, coordinateLattice_eq,
    ← Finsupp.linearCombination_single (RatFunc ℚ)
      ((RatFunc.X : RatFunc ℚ) ^ ((l : ℕ) * (n - (l : ℕ)))) (⟨n, k, l⟩ : WeylIndex),
    ← map_sub] at h1
  obtain ⟨y, hy, e⟩ := coeff_of_linearCombination_mem_X_smul_weylLattice h1 t
  refine ⟨y, hy, ?_⟩
  rw [Finsupp.sub_apply, Finsupp.single_apply, sub_eq_iff_eq_add] at e
  rw [e]
  by_cases ht : (⟨n, k, l⟩ : WeylIndex) = t
  · subst ht
    rw [if_pos rfl, if_pos rfl]
    ring
  · rw [if_neg ht, if_neg (fun e' => ht e'.symm)]
    ring

/-- A scalar `δ + q y` with `δ` equal to `0` or `1` and `y` regular at `0` has the value `δ` at
`q = 0`. -/
theorem evalZero_ite_add_X_mul (p : Prop) [Decidable p] {y : RatFunc ℚ} (hy : y ∈ regularAtZero) :
    evalZero ((if p then (1 : RatFunc ℚ) else 0) + RatFunc.X * y) = if p then 1 else 0 := by
  have hp : (if p then (1 : RatFunc ℚ) else 0) ∈ regularAtZero := by
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  rw [evalZero_add hp (mul_mem X_mem_regularAtZero hy), evalZero_X_mul hy, add_zero]
  split_ifs
  · exact evalZero_one
  · exact evalZero_zero

/-- The pair `(b', b)` is determined by the element `G^up(b' ⊗ b)`. -/
theorem index_eq_of_isUpperGlobal {n n' : ℕ} {k l : Fin n.succ} {k' l' : Fin n'.succ}
    {φ : Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))}
    (h : IsUpperGlobal n k l φ) (h' : IsUpperGlobal n' k' l' φ) :
    (⟨n, k, l⟩ : WeylIndex) = ⟨n', k', l'⟩ := by
  have h1 := sub_mem h'.2.2.2 h.2.2.2
  rw [sub_sub_sub_cancel_left, matrixCoeff_proj_upperVector, matrixCoeff_proj_upperVector,
    coordinateLattice_eq,
    ← Finsupp.linearCombination_single (RatFunc ℚ)
      ((RatFunc.X : RatFunc ℚ) ^ ((l : ℕ) * (n - (l : ℕ)))) (⟨n, k, l⟩ : WeylIndex),
    ← Finsupp.linearCombination_single (RatFunc ℚ)
      ((RatFunc.X : RatFunc ℚ) ^ ((l' : ℕ) * (n' - (l' : ℕ)))) (⟨n', k', l'⟩ : WeylIndex),
    ← map_sub] at h1
  by_contra hne
  obtain ⟨y, hy, e⟩ := coeff_of_linearCombination_mem_X_smul_weylLattice h1 ⟨n, k, l⟩
  rw [Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, sub_zero] at e
  have e' : (RatFunc.X : RatFunc ℚ) ^ ((l : ℕ) * (n - (l : ℕ))) =
      RatFunc.X * (RatFunc.X ^ ((l : ℕ) * (n - (l : ℕ))) * y) := e
  have e1 : (1 : RatFunc ℚ) = RatFunc.X * y :=
    mul_left_cancel₀ (pow_ne_zero ((l : ℕ) * (n - (l : ℕ))) RatFunc.X_ne_zero)
      (by rw [mul_one]; exact e'.trans (by ring))
  exact one_ne_X_mul hy e1

/-- The zero form is not an element of the upper global basis. -/
theorem zero_not_mem_upperGlobalBasis :
    (0 : Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))) ∉ upperGlobalBasis := by
  rintro ⟨n, k, l, h⟩
  rw [← map_zero (Finsupp.linearCombination (RatFunc ℚ) weylCoeff)] at h
  obtain ⟨y, hy, e⟩ := coeff_of_isUpperGlobal h ⟨n, k, l⟩
  rw [Finsupp.zero_apply, if_pos rfl] at e
  rcases mul_eq_zero.mp e.symm with e1 | e1
  · exact pow_ne_zero _ RatFunc.X_ne_zero e1
  · exact (isRegularUnit_one_add_X_mul hy).ne_zero e1

/-!
## The element attached to `V(2)`, and forms outside the basis
-/

/-- The integral form `U_Z` preserves the lattice of `V(2)` spanned over `ℤ[q, q⁻¹]` by
`[2] u_2`, `F u_2` and `[2] F^(2) u_2`: the entry `(0, 1)` of the matrix of an element of `U_Z`
on `V(2)` is divisible by `[2]` in `ℤ[q, q⁻¹]`. -/
theorem inv_qInt_two_mul_simpleRep_apply_mem {x : QuantumSlTwo (genericParameter ℚ)}
    (hx : x ∈ integralForm) :
    (qInt (genericParameter ℚ) 2)⁻¹ * simpleRep 2 x 0 1 ∈ laurentSubalgebra ℤ ℚ := by
  have hq2 : qInt (genericParameter ℚ) 2 ≠ 0 := qInt_two_genericParameter_ne_zero ℚ
  have hq2m : qInt (genericParameter ℚ) 2 ∈ laurentSubalgebra ℤ ℚ :=
    qInt_mem _ _ genericParameter_mem_laurentSubalgebra genericParameter_inv_mem_laurentSubalgebra 2
  have hd : ∀ i : Fin 3, ![qInt (genericParameter ℚ) 2, 1, qInt (genericParameter ℚ) 2] i ≠ 0 :=
    fun i => by fin_cases i <;> simp [hq2]
  have h := genericWeylRep_conj_apply_mem 2
    ![qInt (genericParameter ℚ) 2, 1, qInt (genericParameter ℚ) 2] hd (s := lusztigGenerators)
    ?_ hx 0 1
  · rw [simpleRep_eq]
    simpa using h
  · rintro y ((⟨r, rfl⟩ | ⟨r, rfl⟩) | (rfl | rfl)) i j
    · rw [genericWeylRep_dividedPower_E, Sl2Weyl.EDiv_apply]
      split_ifs with hr
      · obtain rfl : r = (j : ℕ) - (i : ℕ) := by omega
        fin_cases i <;> fin_cases j <;> simp at hr <;>
          simp [qBinomial_zero_right, qBinomial_one_right, qBinomial_self, hq2, hq2m]
      · rw [mul_zero, zero_mul]
        exact zero_mem _
    · rw [genericWeylRep_dividedPower_F, Sl2Weyl.FDiv_apply]
      split_ifs with hr
      · obtain rfl : r = (i : ℕ) - (j : ℕ) := by omega
        fin_cases i <;> fin_cases j <;> simp at hr <;>
          simp [qBinomial_zero_right, qBinomial_one_right, qBinomial_self, hq2, hq2m]
      · rw [mul_zero, zero_mul]
        exact zero_mem _
    · rw [weylRep_K, Sl2Weyl.K, Matrix.diagonal_apply]
      split_ifs with hij
      · subst hij
        rw [mul_right_comm, inv_mul_cancel₀ (hd i), one_mul]
        exact val_zpow_mem _ _ genericParameter_mem_laurentSubalgebra
          genericParameter_inv_mem_laurentSubalgebra _
      · rw [mul_zero, zero_mul]
        exact zero_mem _
    · rw [weylRep_Kinv, Sl2Weyl.Kinv, Matrix.diagonal_apply]
      split_ifs with hij
      · subst hij
        rw [mul_right_comm, inv_mul_cancel₀ (hd i), one_mul]
        exact val_zpow_mem _ _ genericParameter_mem_laurentSubalgebra
          genericParameter_inv_mem_laurentSubalgebra _
      · rw [mul_zero, zero_mul]
        exact zero_mem _

/-- The scalar `1 / (q [2]) = 1 / (1 + q²)` is regular at `q = 0`. -/
theorem inv_X_mul_qInt_two_mem :
    ((RatFunc.X : RatFunc ℚ) * qInt (genericParameter ℚ) 2)⁻¹ ∈ regularAtZero := by
  have h : (RatFunc.X : RatFunc ℚ) * qInt (genericParameter ℚ) 2 = 1 + RatFunc.X * RatFunc.X := by
    rw [qInt_two, Units.val_inv_eq_inv_val, Units.val_mk0, mul_add,
      mul_inv_cancel₀ RatFunc.X_ne_zero, add_comm]
  rw [h]
  exact (isRegularUnit_one_add_X_mul X_mem_regularAtZero).inv_mem

/-- In `V(2)` the element `G^up(b' ⊗ b)`, for `b` the class of `q F u_2` and `b'` dual to the
class of `u_2`, is the matrix coefficient `x ↦ (x F u_2)_0` divided by `[2]`. -/
theorem isUpperGlobal_two :
    IsUpperGlobal 2 0 1
      ((qInt (genericParameter ℚ) 2)⁻¹ • matrixCoeff 2 (LinearMap.proj 0) (Pi.single 1 1)) := by
  have hq2 : qInt (genericParameter ℚ) 2 ≠ 0 := qInt_two_genericParameter_ne_zero ℚ
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hu := inv_X_mul_qInt_two_mem
  have hup : matrixCoeff 2 (LinearMap.proj 0) (upperVector 2 ((1 : Fin 3) : ℕ)) =
      (RatFunc.X : RatFunc ℚ) • matrixCoeff 2 (LinearMap.proj 0) (Pi.single 1 1) := by
    rw [upperVector, lowerVector_eq_single 2 1, matrixCoeff_smul]
    simp
  have hmem := matrixCoeff_proj_upperVector_mem 2 0 1
  rw [hup] at hmem
  refine ⟨⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, _, _, rfl⟩), fun x hx => ?_⟩, ?_,
    fun x => ?_, ?_⟩
  · rw [LinearMap.smul_apply, matrixCoeff_proj_single, smul_eq_mul]
    exact inv_qInt_two_mul_simpleRep_apply_mem hx
  · have e : (qInt (genericParameter ℚ) 2)⁻¹ • matrixCoeff 2 (LinearMap.proj 0) (Pi.single 1 1) =
        (⟨_, hu⟩ : regularAtZero) •
          ((RatFunc.X : RatFunc ℚ) • matrixCoeff 2 (LinearMap.proj 0) (Pi.single 1 1)) := by
      rw [Subalgebra.smul_def, smul_smul]
      congr 1
      field_simp
    rw [e]
    exact Submodule.smul_mem _ _ hmem
  · rw [coordinateBar_smul_left, coordinateBar_matrixCoeff, map_inv₀, ratFuncBar_qInt_generic,
      LinearMap.smul_apply, smul_eq_mul]
  · rw [hup]
    have e : (qInt (genericParameter ℚ) 2)⁻¹ • matrixCoeff 2 (LinearMap.proj 0) (Pi.single 1 1) -
        (RatFunc.X : RatFunc ℚ) • matrixCoeff 2 (LinearMap.proj 0) (Pi.single 1 1) =
        (RatFunc.X : RatFunc ℚ) • ((⟨_, neg_mem (mul_mem X_mem_regularAtZero hu)⟩ : regularAtZero) •
          ((RatFunc.X : RatFunc ℚ) • matrixCoeff 2 (LinearMap.proj 0) (Pi.single 1 1))) := by
      rw [Subalgebra.smul_def, smul_smul, smul_smul, ← sub_smul]
      congr 1
      have h2 : qInt (genericParameter ℚ) 2 = RatFunc.X + (RatFunc.X : RatFunc ℚ)⁻¹ := by
        rw [qInt_two, Units.val_inv_eq_inv_val, Units.val_mk0]
      have hc : (RatFunc.X : RatFunc ℚ) * qInt (genericParameter ℚ) 2 =
          1 + RatFunc.X * RatFunc.X := by
        rw [h2, mul_add, mul_inv_cancel₀ hX, add_comm]
      change (qInt (genericParameter ℚ) 2)⁻¹ - RatFunc.X =
        RatFunc.X * (-(RatFunc.X * (RatFunc.X * qInt (genericParameter ℚ) 2)⁻¹)) * RatFunc.X
      generalize qInt (genericParameter ℚ) 2 = c at hq2 hc
      field_simp
      linear_combination -hc
    rw [e]
    exact Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.smul_mem _ _ hmem)

/-- The matrix coefficient `x ↦ (x F u_2)_0` of `V(2)` itself is not an element of the upper
global basis: it is not in the upper crystal lattice `L`. -/
theorem matrixCoeff_two_not_mem_upperGlobalBasis :
    matrixCoeff 2 (LinearMap.proj 0) (Pi.single 1 1) ∉ upperGlobalBasis := by
  rintro ⟨n, k, l, h⟩
  have h1 := h.2.1
  rw [matrixCoeff_proj_single, coordinateLattice_eq,
    ← one_smul (RatFunc ℚ) (weylCoeff ⟨2, 0, 1⟩), ← Finsupp.linearCombination_single] at h1
  obtain ⟨y, hy, e⟩ := coeff_of_linearCombination_mem_weylLattice h1 ⟨2, 0, 1⟩
  rw [Finsupp.single_eq_same] at e
  simp only [Fin.val_one, Nat.add_one_sub_one, mul_one, pow_one] at e
  exact one_ne_X_mul hy e

/-- Twice the counit is not an element of the upper global basis. -/
theorem two_smul_matrixCoeff_not_mem_upperGlobalBasis :
    (2 : RatFunc ℚ) • matrixCoeff 0 (LinearMap.proj 0) (Pi.single 0 1) ∉ upperGlobalBasis := by
  rintro ⟨n, k, l, h⟩
  rw [matrixCoeff_proj_single, ← Finsupp.linearCombination_single] at h
  obtain ⟨y, hy, e⟩ := coeff_of_isUpperGlobal h ⟨0, 0, 0⟩
  rw [Finsupp.single_eq_same] at e
  simp only [Fin.val_zero, zero_mul, pow_zero, one_mul] at e
  have e1 := congrArg evalZero e
  rw [evalZero_ite_add_X_mul _ hy, ← one_add_one_eq_two,
    evalZero_add (one_mem _) (one_mem _), evalZero_one] at e1
  split_ifs at e1 <;> norm_num at e1

/-- The sum of the counit and of the matrix coefficient `x ↦ (x u_2)_1` of `V(2)`, two elements
of the upper global basis, is not an element of the upper global basis. -/
theorem add_not_mem_upperGlobalBasis :
    matrixCoeff 0 (LinearMap.proj 0) (Pi.single 0 1) +
      matrixCoeff 2 (LinearMap.proj 1) (Pi.single 0 1) ∉ upperGlobalBasis := by
  rintro ⟨n, k, l, h⟩
  have hg : matrixCoeff 0 (LinearMap.proj 0) (Pi.single 0 1) +
      matrixCoeff 2 (LinearMap.proj 1) (Pi.single 0 1) =
      Finsupp.linearCombination (RatFunc ℚ) weylCoeff
        (Finsupp.single (⟨0, 0, 0⟩ : WeylIndex) 1 + Finsupp.single (⟨2, 1, 0⟩ : WeylIndex) 1) := by
    rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
      one_smul, matrixCoeff_proj_single, matrixCoeff_proj_single]
  rw [hg] at h
  have hne : (⟨0, 0, 0⟩ : WeylIndex) ≠ ⟨2, 1, 0⟩ := fun e => by
    have := congrArg Sigma.fst e
    norm_num at this
  obtain ⟨y₀, hy₀, e₀⟩ := coeff_of_isUpperGlobal h ⟨0, 0, 0⟩
  obtain ⟨y₁, hy₁, e₁⟩ := coeff_of_isUpperGlobal h ⟨2, 1, 0⟩
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, add_zero] at e₀
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm, zero_add] at e₁
  simp only [Fin.val_zero, zero_mul, pow_zero, one_mul] at e₀ e₁
  have e₀' := congrArg evalZero e₀
  have e₁' := congrArg evalZero e₁
  rw [evalZero_ite_add_X_mul _ hy₀, evalZero_one] at e₀'
  rw [evalZero_ite_add_X_mul _ hy₁, evalZero_one] at e₁'
  have t₀ : (⟨0, 0, 0⟩ : WeylIndex) = ⟨n, k, l⟩ := by
    by_contra hc
    rw [if_neg hc] at e₀'
    exact one_ne_zero e₀'
  have t₁ : (⟨2, 1, 0⟩ : WeylIndex) = ⟨n, k, l⟩ := by
    by_contra hc
    rw [if_neg hc] at e₁'
    exact one_ne_zero e₁'
  exact hne (t₀.trans t₁.symm)

/-- The multiple `q ε` of the counit is not an element of the upper global basis: it is not
fixed by the bar involution. -/
theorem X_smul_matrixCoeff_not_mem_upperGlobalBasis :
    (RatFunc.X : RatFunc ℚ) • matrixCoeff 0 (LinearMap.proj 0) (Pi.single 0 1) ∉
      upperGlobalBasis := by
  rintro ⟨n, k, l, h⟩
  have h1 := h.2.2.1 1
  rw [coordinateBar_X_smul_matrixCoeff_one, LinearMap.smul_apply, matrixCoeff_one,
    LinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h1
  have h2 : (1 : RatFunc ℚ) = RatFunc.X * RatFunc.X := by
    nth_rewrite 1 [← h1]
    exact (inv_mul_cancel₀ (RatFunc.X_ne_zero (K := ℚ))).symm
  exact one_ne_X_mul X_mem_regularAtZero h2

/-- The matrix coefficient `x ↦ (x F u_2)_0` of `V(2)` divided by `[2]` is an element of the
upper global basis. -/
theorem inv_qInt_two_smul_matrixCoeff_mem_upperGlobalBasis :
    (qInt (genericParameter ℚ) 2)⁻¹ • matrixCoeff 2 (LinearMap.proj 0) (Pi.single 1 1) ∈
      upperGlobalBasis :=
  ⟨2, 0, 1, isUpperGlobal_two⟩

/-- An element of the upper global basis lies in the quantum coordinate ring `O_q(SL₂)`, and its
values at `K` and at the divided powers `E^(r)` and `F^(r)` are Laurent polynomials in `q` with
integer coefficients. -/
theorem apply_mem_laurentSubalgebra_of_mem_upperGlobalBasis
    {φ : Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))} (h : φ ∈ upperGlobalBasis)
    (r : ℕ) :
    φ ∈ coordinateRing ∧ φ (K (genericParameter ℚ)) ∈ laurentSubalgebra ℤ ℚ ∧
      φ (dividedPowerB (genericParameter ℚ) (E (genericParameter ℚ)) r) ∈
        laurentSubalgebra ℤ ℚ ∧
      φ (dividedPowerB (genericParameter ℚ) (F (genericParameter ℚ)) r) ∈
        laurentSubalgebra ℤ ℚ := by
  obtain ⟨n, k, l, h⟩ := h
  exact ⟨h.1.1, h.1.2 _ (Algebra.subset_adjoin (Or.inr (Or.inl rfl))),
    h.1.2 _ (dividedPower_E_mem_integralForm r), h.1.2 _ (dividedPower_F_mem_integralForm r)⟩

/-- The matrix coefficient `x ↦ (x e_2)_0` of `V(2)` divided by `[2]` is not an element of the
upper global basis: its value at the divided power `E^(2)` is `1 / [2]`, which is not a Laurent
polynomial in `q` with integer coefficients. -/
theorem inv_qInt_two_smul_matrixCoeff_not_mem_upperGlobalBasis :
    (qInt (genericParameter ℚ) 2)⁻¹ • matrixCoeff 2 (LinearMap.proj 0) (Pi.single 2 1) ∉
      upperGlobalBasis :=
  fun ⟨_, _, _, h⟩ => inv_qInt_two_smul_matrixCoeff_not_mem h.1

/-!
## An element that mixes the summands `V(2)` and `V(0)`
-/

/-- The integral form `U_Z` preserves the lattice of `V(2) ⊕ V(0)` spanned over `ℤ[q, q⁻¹]` by
`F u_2 + u_0`, `[2] u_2`, `[2] F u_2` and `[2] F^(2) u_2`: for `x` in `U_Z`, the entries `(0, 1)`
and `(2, 1)` of the matrix of `x` on `V(2)`, and the difference of its entry `(1, 1)` and of the
scalar by which `x` acts on `V(0)`, are divisible by `[2]` in `ℤ[q, q⁻¹]`. -/
theorem inv_qInt_two_mul_simpleRep_sub_mem {x : QuantumSlTwo (genericParameter ℚ)}
    (hx : x ∈ integralForm) :
    (qInt (genericParameter ℚ) 2)⁻¹ * simpleRep 2 x 0 1 ∈ laurentSubalgebra ℤ ℚ ∧
      (qInt (genericParameter ℚ) 2)⁻¹ * simpleRep 2 x 2 1 ∈ laurentSubalgebra ℤ ℚ ∧
      (qInt (genericParameter ℚ) 2)⁻¹ * (simpleRep 2 x 1 1 - simpleRep 0 x 0 0) ∈
        laurentSubalgebra ℤ ℚ := by
  have hq2 : qInt (genericParameter ℚ) 2 ≠ 0 := qInt_two_genericParameter_ne_zero ℚ
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rw [simpleRep_eq, simpleRep_eq]
    rcases hy with (⟨r, rfl⟩ | ⟨r, rfl⟩) | (rfl | rfl)
    · rw [genericWeylRep_dividedPower_E, genericWeylRep_dividedPower_E, Sl2Weyl.EDiv_apply,
        Sl2Weyl.EDiv_apply, Sl2Weyl.EDiv_apply, Sl2Weyl.EDiv_apply]
      rcases r with _ | _ | r
      · simp [qBinomial_zero_right]
      · simp [qBinomial_one_right, hq2]
      · simp
    · rw [genericWeylRep_dividedPower_F, genericWeylRep_dividedPower_F, Sl2Weyl.FDiv_apply,
        Sl2Weyl.FDiv_apply, Sl2Weyl.FDiv_apply, Sl2Weyl.FDiv_apply]
      rcases r with _ | _ | r
      · simp [qBinomial_zero_right]
      · simp [qBinomial_one_right, hq2]
      · have h : ¬ (2 = 1 + (r + 1 + 1)) := by omega
        simp [h]
    · rw [weylRep_K, weylRep_K, Sl2Weyl.K, Sl2Weyl.K]
      simp
    · rw [weylRep_Kinv, weylRep_Kinv, Sl2Weyl.Kinv, Sl2Weyl.Kinv]
      simp
  | algebraMap a =>
    have h1 : ∀ n, simpleRep n (algebraMap (laurentSubalgebra ℤ ℚ) _ a) =
        algebraMap (laurentSubalgebra ℤ ℚ) (Matrix (Fin n.succ) (Fin n.succ) (RatFunc ℚ)) a :=
      fun n => ((simpleRep n).restrictScalars (laurentSubalgebra ℤ ℚ)).commutes a
    rw [h1, h1, Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply,
      Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply]
    simp
  | add y z hy hz ihy ihz =>
    obtain ⟨y1, y2, y3⟩ := ihy
    obtain ⟨z1, z2, z3⟩ := ihz
    refine ⟨?_, ?_, ?_⟩
    · rw [map_add, Matrix.add_apply, mul_add]
      exact add_mem y1 z1
    · rw [map_add, Matrix.add_apply, mul_add]
      exact add_mem y2 z2
    · rw [map_add, map_add, Matrix.add_apply, Matrix.add_apply, add_sub_add_comm, mul_add]
      exact add_mem y3 z3
  | mul y z hy hz ihy ihz =>
    obtain ⟨y1, y2, y3⟩ := ihy
    obtain ⟨z1, z2, z3⟩ := ihz
    have my := fun i j => simpleRep_apply_mem 2 hy i j
    have mz := fun i j => simpleRep_apply_mem 2 hz i j
    have ey := simpleRep_apply_mem 0 hy 0 0
    refine ⟨?_, ?_, ?_⟩
    · rw [map_mul, Matrix.mul_apply, Fin.sum_univ_three]
      have e : (qInt (genericParameter ℚ) 2)⁻¹ * (simpleRep 2 y 0 0 * simpleRep 2 z 0 1 +
          simpleRep 2 y 0 1 * simpleRep 2 z 1 1 + simpleRep 2 y 0 2 * simpleRep 2 z 2 1) =
          simpleRep 2 y 0 0 * ((qInt (genericParameter ℚ) 2)⁻¹ * simpleRep 2 z 0 1) +
            (qInt (genericParameter ℚ) 2)⁻¹ * simpleRep 2 y 0 1 * simpleRep 2 z 1 1 +
            simpleRep 2 y 0 2 * ((qInt (genericParameter ℚ) 2)⁻¹ * simpleRep 2 z 2 1) := by
        ring
      rw [e]
      exact add_mem (add_mem (mul_mem (my 0 0) z1) (mul_mem y1 (mz 1 1))) (mul_mem (my 0 2) z2)
    · rw [map_mul, Matrix.mul_apply, Fin.sum_univ_three]
      have e : (qInt (genericParameter ℚ) 2)⁻¹ * (simpleRep 2 y 2 0 * simpleRep 2 z 0 1 +
          simpleRep 2 y 2 1 * simpleRep 2 z 1 1 + simpleRep 2 y 2 2 * simpleRep 2 z 2 1) =
          simpleRep 2 y 2 0 * ((qInt (genericParameter ℚ) 2)⁻¹ * simpleRep 2 z 0 1) +
            (qInt (genericParameter ℚ) 2)⁻¹ * simpleRep 2 y 2 1 * simpleRep 2 z 1 1 +
            simpleRep 2 y 2 2 * ((qInt (genericParameter ℚ) 2)⁻¹ * simpleRep 2 z 2 1) := by
        ring
      rw [e]
      exact add_mem (add_mem (mul_mem (my 2 0) z1) (mul_mem y2 (mz 1 1))) (mul_mem (my 2 2) z2)
    · rw [map_mul, map_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three,
        Fin.sum_univ_one]
      have e : (qInt (genericParameter ℚ) 2)⁻¹ * (simpleRep 2 y 1 0 * simpleRep 2 z 0 1 +
          simpleRep 2 y 1 1 * simpleRep 2 z 1 1 + simpleRep 2 y 1 2 * simpleRep 2 z 2 1 -
          simpleRep 0 y 0 0 * simpleRep 0 z 0 0) =
          simpleRep 2 y 1 0 * ((qInt (genericParameter ℚ) 2)⁻¹ * simpleRep 2 z 0 1) +
            (qInt (genericParameter ℚ) 2)⁻¹ * (simpleRep 2 y 1 1 - simpleRep 0 y 0 0) *
              simpleRep 2 z 1 1 +
            simpleRep 0 y 0 0 *
              ((qInt (genericParameter ℚ) 2)⁻¹ * (simpleRep 2 z 1 1 - simpleRep 0 z 0 0)) +
            simpleRep 2 y 1 2 * ((qInt (genericParameter ℚ) 2)⁻¹ * simpleRep 2 z 2 1) := by
        ring
      rw [e]
      exact add_mem (add_mem (add_mem (mul_mem (my 1 0) z1) (mul_mem y3 (mz 1 1)))
        (mul_mem ey z3)) (mul_mem (my 1 2) z2)

/-- In `V(2)` the element `G^up(b' ⊗ b)`, for `b` the class of `q F u_2` and `b'` dual to the
class of `F u_2`, mixes the summands `V(2)` and `V(0)` of `O_q(SL₂)`: it is the difference of the
matrix coefficient `x ↦ (x F u_2)_1` of `V(2)` and of the counit, divided by `[2]`. -/
theorem isUpperGlobal_two_one_one :
    IsUpperGlobal 2 1 1
      ((qInt (genericParameter ℚ) 2)⁻¹ • (matrixCoeff 2 (LinearMap.proj 1) (Pi.single 1 1) -
        matrixCoeff 0 (LinearMap.proj 0) (Pi.single 0 1))) := by
  have hq2 : qInt (genericParameter ℚ) 2 ≠ 0 := qInt_two_genericParameter_ne_zero ℚ
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hu := inv_X_mul_qInt_two_mem
  have hXu := mul_mem X_mem_regularAtZero hu
  have h2 : qInt (genericParameter ℚ) 2 = RatFunc.X + (RatFunc.X : RatFunc ℚ)⁻¹ := by
    rw [qInt_two, Units.val_inv_eq_inv_val, Units.val_mk0]
  have hc : (RatFunc.X : RatFunc ℚ) * qInt (genericParameter ℚ) 2 = 1 + RatFunc.X * RatFunc.X := by
    rw [h2, mul_add, mul_inv_cancel₀ hX, add_comm]
  have hup : matrixCoeff 2 (LinearMap.proj 1) (upperVector 2 ((1 : Fin 3) : ℕ)) =
      (RatFunc.X : RatFunc ℚ) • matrixCoeff 2 (LinearMap.proj 1) (Pi.single 1 1) := by
    rw [upperVector, lowerVector_eq_single 2 1, matrixCoeff_smul]
    simp
  have hmem := matrixCoeff_proj_upperVector_mem 2 1 1
  rw [hup] at hmem
  have hε : matrixCoeff 0 (LinearMap.proj 0) (Pi.single 0 1) ∈ coordinateLattice := by
    have h := matrixCoeff_proj_upperVector_mem 0 0 0
    have h0 : upperVector 0 ((0 : Fin 1) : ℕ) = Pi.single 0 1 := by
      rw [upperVector, lowerVector_eq_single]
      simp
    rwa [h0] at h
  refine ⟨⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨2, _, _, rfl⟩)
    (Submodule.subset_span ⟨0, _, _, rfl⟩)), fun x hx => ?_⟩, ?_, fun x => ?_, ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.sub_apply, matrixCoeff_proj_single,
      matrixCoeff_proj_single, smul_eq_mul]
    exact (inv_qInt_two_mul_simpleRep_sub_mem hx).2.2
  · have e : (qInt (genericParameter ℚ) 2)⁻¹ • (matrixCoeff 2 (LinearMap.proj 1) (Pi.single 1 1) -
        matrixCoeff 0 (LinearMap.proj 0) (Pi.single 0 1)) =
        (⟨_, hu⟩ : regularAtZero) •
          ((RatFunc.X : RatFunc ℚ) • matrixCoeff 2 (LinearMap.proj 1) (Pi.single 1 1)) -
        (⟨_, hXu⟩ : regularAtZero) • matrixCoeff 0 (LinearMap.proj 0) (Pi.single 0 1) := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_smul, smul_sub]
      congr 2 <;> field_simp
    rw [e]
    exact sub_mem (Submodule.smul_mem _ _ hmem) (Submodule.smul_mem _ _ hε)
  · rw [coordinateBar, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, smul_eq_mul, smul_eq_mul, map_mul, map_sub, map_inv₀,
      ratFuncBar_qInt_generic]
    have h1 := coordinateBar_matrixCoeff 2 1 1 x
    have h0 := coordinateBar_matrixCoeff 0 0 0 x
    rw [coordinateBar] at h1 h0
    rw [h1, h0]
  · rw [hup]
    have e : (qInt (genericParameter ℚ) 2)⁻¹ • (matrixCoeff 2 (LinearMap.proj 1) (Pi.single 1 1) -
        matrixCoeff 0 (LinearMap.proj 0) (Pi.single 0 1)) -
        (RatFunc.X : RatFunc ℚ) • matrixCoeff 2 (LinearMap.proj 1) (Pi.single 1 1) =
        (RatFunc.X : RatFunc ℚ) • ((⟨_, neg_mem hXu⟩ : regularAtZero) •
            ((RatFunc.X : RatFunc ℚ) • matrixCoeff 2 (LinearMap.proj 1) (Pi.single 1 1)) -
          (⟨_, hu⟩ : regularAtZero) • matrixCoeff 0 (LinearMap.proj 0) (Pi.single 0 1)) := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_sub, smul_sub, smul_smul, smul_smul,
        smul_smul, sub_right_comm, ← sub_smul]
      congr 2
      · change (qInt (genericParameter ℚ) 2)⁻¹ - RatFunc.X =
          RatFunc.X * (-(RatFunc.X * (RatFunc.X * qInt (genericParameter ℚ) 2)⁻¹)) * RatFunc.X
        generalize qInt (genericParameter ℚ) 2 = c at hq2 hc
        field_simp
        linear_combination -hc
      · change (qInt (genericParameter ℚ) 2)⁻¹ =
          RatFunc.X * (RatFunc.X * qInt (genericParameter ℚ) 2)⁻¹
        field_simp
    rw [e]
    exact Submodule.smul_mem_pointwise_smul _ _ _
      (sub_mem (Submodule.smul_mem _ _ hmem) (Submodule.smul_mem _ _ hε))

/-- The difference of the matrix coefficient `x ↦ (x F u_2)_1` of `V(2)` and of the counit,
divided by `[2]`, is an element of the upper global basis of `O_q(SL₂)`: an element that is not
a multiple of a matrix coefficient of one module `V(n)`. -/
theorem inv_qInt_two_smul_sub_mem_upperGlobalBasis :
    (qInt (genericParameter ℚ) 2)⁻¹ • (matrixCoeff 2 (LinearMap.proj 1) (Pi.single 1 1) -
      matrixCoeff 0 (LinearMap.proj 0) (Pi.single 0 1)) ∈ upperGlobalBasis :=
  ⟨2, 1, 1, isUpperGlobal_two_one_one⟩

/-- The matrix coefficient `x ↦ (x F u_2)_1` of `V(2)` itself is not an element of the upper
global basis: it is not in the upper crystal lattice `L`. -/
theorem matrixCoeff_two_one_one_not_mem_upperGlobalBasis :
    matrixCoeff 2 (LinearMap.proj 1) (Pi.single 1 1) ∉ upperGlobalBasis := by
  rintro ⟨n, k, l, h⟩
  have h1 := h.2.1
  rw [matrixCoeff_proj_single, coordinateLattice_eq,
    ← one_smul (RatFunc ℚ) (weylCoeff ⟨2, 1, 1⟩), ← Finsupp.linearCombination_single] at h1
  obtain ⟨y, hy, e⟩ := coeff_of_linearCombination_mem_weylLattice h1 ⟨2, 1, 1⟩
  rw [Finsupp.single_eq_same] at e
  simp only [Fin.val_one, Nat.add_one_sub_one, mul_one, pow_one] at e
  exact one_ne_X_mul hy e

end UpperGlobalBasisSanity

end QuantumSlTwo

end QuantumGroup

end
