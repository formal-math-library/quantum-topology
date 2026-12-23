/-
Tests for the integral lattice of a tensor product of integrable highest weight modules.
-/
import Canon.QuantumGroup.TensorLattice
import Canon.QuantumGroup.IntegrableTensor
import Canon.Lemmas.QuantumGroup.TensorLattice
import Canon.Lemmas.QuantumGroup.TensorLowerFormula
import Canon.Lemmas.QuantumGroup.TorusTensor
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# Tests for `QuantumGroup.IntegrableModule.TensorLattice`

Throughout, `W` is a weight lattice, `λ = (λ₁, …, λ_ℓ)` a list of dominant weights, `v` the
highest weight vector of a module `V(λ_m)`, and `ι = TensorLattice.toPiTensor W lam hlam` the
natural map from the lattice `V_λ^ℤ` to the tensor product `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` over `ℚ(q)`.

* The lattice is a free module over `ℤ[q, q⁻¹]`, and `ι` is injective: the lattice lies in the
  tensor product over `ℚ(q)`.  Its image is the span over `ℤ[q, q⁻¹]` of the pure tensors of
  integral vectors, the submodule `QuantumGroup.IntegrableModule.piTensorIntegralForm`, and it
  spans the tensor product over `ℚ(q)`.
* Every pure tensor of integral vectors comes from the lattice, so does `v ⊗ ⋯ ⊗ v`; a multiple
  `a • (v ⊗ ⋯ ⊗ v)` comes from it only for `a` in `ℤ[q, q⁻¹]`, so `(1/2) • (v ⊗ ⋯ ⊗ v)` does not.
* Without factors the lattice is `ℤ[q, q⁻¹]` inside `ℚ(q)`; for one factor it is Lusztig's
  integral form of `V(λ₁)`.
* The image is stable under the operators of `E_i`, of `F_i` and of the divided powers
  `F_i^(n)` on the tensor product.
* For `𝔰𝔩₂` with the weight lattice `ℤ` and the weights `m₁, …, m_ℓ` the lattice is free of rank
  `(m₁ + 1) ⋯ (m_ℓ + 1)`, with a basis sent to the tensors `θ^(p₁) • v ⊗ ⋯ ⊗ θ^(p_ℓ) • v`; for
  `V(1) ⊗ V(1)` these are `v ⊗ v`, `v ⊗ θ v`, `θ v ⊗ v` and `θ v ⊗ θ v`.
-/

namespace QuantumGroup.TensorLatticeSanity

open scoped TensorProduct

open IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  {l : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))

/-! ### The lattice inside the tensor product over `ℚ(q)` -/

/-- Property. The lattice `V_λ^ℤ` is a free module over `ℤ[q, q⁻¹]`. -/
theorem free_tensorLattice :
    Module.Free (laurentSubalgebra ℤ ℚ) (TensorLattice W lam hlam) :=
  TensorLattice.free W lam hlam

/-- Property. The natural map from `V_λ^ℤ` to the tensor product of the modules over `ℚ(q)` is
injective, and its image is the span over `ℤ[q, q⁻¹]` of the pure tensors of integral vectors:
the lattice is the submodule `piTensorIntegralForm` of the tensor product over `ℚ(q)`. -/
theorem toPiTensor_injective_and_range_eq :
    Function.Injective (TensorLattice.toPiTensor W lam hlam) ∧
      LinearMap.range (TensorLattice.toPiTensor W lam hlam) =
        piTensorIntegralForm W lam hlam :=
  ⟨TensorLattice.toPiTensor_injective W lam hlam, TensorLattice.range_toPiTensor W lam hlam⟩

/-- Property. The lattice is a form of the tensor product: its image spans the tensor product
over `ℚ(q)`. -/
theorem span_range_toPiTensor_eq_top :
    Submodule.span (RatFunc ℚ)
      (LinearMap.range (TensorLattice.toPiTensor W lam hlam) :
        Set (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m))) = ⊤ := by
  rw [TensorLattice.range_toPiTensor]
  exact RootForm.span_piTensorIntegralForm C fun m => labels W (lam m)

/-- Example. Every pure tensor `y₁ ⊗ ⋯ ⊗ y_ℓ` of vectors of Lusztig's integral forms comes from
the lattice, and so does the tensor `v ⊗ ⋯ ⊗ v` of the highest weight vectors. -/
theorem exists_toPiTensor_eq_tprod_and_highest :
    (∀ y : ∀ m, IntegrableModule W (lam m) (hlam m),
      (∀ m, y m ∈ integralForm W (lam m) (hlam m)) →
        ∃ x, TensorLattice.toPiTensor W lam hlam x = PiTensorProduct.tprod (RatFunc ℚ) y) ∧
      ∃ x, TensorLattice.toPiTensor W lam hlam x =
        PiTensorProduct.tprod (RatFunc ℚ) fun m => vector W (lam m) (hlam m) :=
  ⟨fun y hy => (TensorLattice.exists_toPiTensor_eq_iff W lam hlam _).2
      (Submodule.subset_span ⟨y, hy, rfl⟩),
    (TensorLattice.exists_toPiTensor_eq_iff W lam hlam _).2
      (RootForm.tprod_vector_mem_piTensorIntegralForm C fun m => labels W (lam m))⟩

/-- Value. A multiple `a • (v ⊗ ⋯ ⊗ v)` of the tensor of the highest weight vectors comes from
the lattice exactly when `a` is a Laurent polynomial with integer coefficients. -/
theorem exists_toPiTensor_eq_smul_highest_iff (a : RatFunc ℚ) :
    (∃ x, TensorLattice.toPiTensor W lam hlam x =
      a • PiTensorProduct.tprod (RatFunc ℚ) fun m => vector W (lam m) (hlam m)) ↔
      a ∈ laurentSubalgebra ℤ ℚ :=
  (TensorLattice.exists_toPiTensor_eq_iff W lam hlam _).trans
    (RootForm.smul_tprod_vector_mem_piTensorIntegralForm_iff C (fun m => labels W (lam m)) a)

/-- Non-example. The vector `(1/2) • (v ⊗ ⋯ ⊗ v)` does not come from the lattice. -/
theorem not_exists_toPiTensor_eq_half_highest :
    ¬ ∃ x, TensorLattice.toPiTensor W lam hlam x =
      (2 : RatFunc ℚ)⁻¹ • PiTensorProduct.tprod (RatFunc ℚ) fun m => vector W (lam m) (hlam m) :=
  fun h => inv_two_notMem_laurentSubalgebra_int
    ((exists_toPiTensor_eq_smul_highest_iff W lam hlam _).1 h)

/-- Value. Without factors the tensor product over `ℚ(q)` is `ℚ(q)`, and the lattice is
`ℤ[q, q⁻¹]` in it. -/
theorem exists_toPiTensor_eq_iff_of_zero (lam : Fin 0 → P) (hlam : ∀ m, W.IsDominant (lam m))
    (z : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) :
    (∃ x, TensorLattice.toPiTensor W lam hlam x = z) ↔
      PiTensorProduct.isEmptyEquiv (Fin 0) z ∈ laurentSubalgebra ℤ ℚ :=
  (TensorLattice.exists_toPiTensor_eq_iff W lam hlam z).trans
    (RootForm.mem_piTensorIntegralForm_zero C (fun m => labels W (lam m)) z)

/-- Value. For one factor the lattice is Lusztig's integral form of `V(λ₁)`. -/
theorem exists_toPiTensor_eq_iff_of_one (lam : Fin 1 → P) (hlam : ∀ m, W.IsDominant (lam m))
    (z : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) :
    (∃ x, TensorLattice.toPiTensor W lam hlam x = z) ↔
      PiTensorProduct.subsingletonEquiv (0 : Fin 1) z ∈ integralForm W (lam 0) (hlam 0) :=
  (TensorLattice.exists_toPiTensor_eq_iff W lam hlam z).trans
    (RootForm.mem_piTensorIntegralForm_one C (fun m => labels W (lam m)) z)

/-! ### The action of the quantum group -/

/-- Property. The lattice is stable under the generators: the operators of `E_i` and of `F_i` on
the tensor product over `ℚ(q)` send a vector of the lattice to a vector of the lattice. -/
theorem exists_toPiTensor_eq_piTensorE_and_piTensorF (i : I) (x : TensorLattice W lam hlam) :
    (∃ x', TensorLattice.toPiTensor W lam hlam x' =
      piTensorE W lam hlam i (TensorLattice.toPiTensor W lam hlam x)) ∧
    ∃ x', TensorLattice.toPiTensor W lam hlam x' =
      piTensorF W lam hlam i (TensorLattice.toPiTensor W lam hlam x) := by
  have hx := (TensorLattice.exists_toPiTensor_eq_iff W lam hlam _).1 ⟨x, rfl⟩
  rw [TensorLattice.exists_toPiTensor_eq_iff, TensorLattice.exists_toPiTensor_eq_iff,
    piTensorE_eq, piTensorF_eq]
  exact ⟨RootForm.piTensorE_mem_piTensorIntegralForm C _ i hx,
    RootForm.piTensorF_mem_piTensorIntegralForm C _ i hx⟩

/-- Property. The lattice is stable under the divided powers `F_i^(n) = F_i^n / [n]_{q_i}!` of
the operators of `F_i`. -/
theorem exists_toPiTensor_eq_dividedPower_piTensorF (i : I) (n : ℕ)
    (x : TensorLattice W lam hlam) :
    ∃ x', TensorLattice.toPiTensor W lam hlam x' =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (piTensorF W lam hlam i) n (TensorLattice.toPiTensor W lam hlam x) := by
  have hx := (TensorLattice.exists_toPiTensor_eq_iff W lam hlam _).1 ⟨x, rfl⟩
  rw [TensorLattice.exists_toPiTensor_eq_iff, piTensorF_eq]
  exact RootForm.dividedPower_piTensorF_mem_piTensorIntegralForm C _ i n hx

/-! ### The lattices of `𝔰𝔩₂` -/

/-- Example. For `𝔰𝔩₂` with its weight lattice `ℤ` and the weights `m₁, …, m_ℓ`, the lattice is
free of rank `(m₁ + 1) ⋯ (m_ℓ + 1)` over `ℤ[q, q⁻¹]`: it has a basis, indexed by the families
`p` with `0 ≤ p_j ≤ m_j`, that the natural map sends to the pure tensors
`θ^(p₁) • v ⊗ ⋯ ⊗ θ^(p_ℓ) • v` of the divided powers `θ^(k) • v = ([k]!)⁻¹ • θ ^ k • v`. -/
theorem exists_basis_tensorLattice_sl2 {l : ℕ} (m : Fin l → ℕ)
    (hm : ∀ j, WeightLattice.sl2.IsDominant (m j : ℤ)) :
    ∃ S : Module.Basis (∀ j, Fin (m j + 1)) (laurentSubalgebra ℤ ℚ)
        (TensorLattice WeightLattice.sl2 (fun j => (m j : ℤ)) hm),
      ∀ p, TensorLattice.toPiTensor WeightLattice.sl2 (fun j => (m j : ℤ)) hm (S p) =
        PiTensorProduct.tprod (RatFunc ℚ) fun j =>
          (qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (p j))⁻¹ •
            LusztigAlgebraB.theta (CartanDatum.typeA 1) 0 ^ (p j : ℕ) •
              vector WeightLattice.sl2 (m j : ℤ) (hm j) :=
  TensorLattice.exists_basis_sl2 m hm

/-- Example. For `𝔰𝔩₂` and `V(1) ⊗ V(1)` the lattice is free of rank four over `ℤ[q, q⁻¹]`: it
has a basis that the natural map sends to the tensors `v ⊗ v`, `v ⊗ θ v`, `θ v ⊗ v` and
`θ v ⊗ θ v`, the tensors `θ ^ p₀ • v ⊗ θ ^ p₁ • v` with `p₀, p₁ ∈ {0, 1}`. -/
theorem exists_basis_tensorLattice_sl2_one_one
    (h1 : ∀ _ : Fin 2, WeightLattice.sl2.IsDominant ((1 : ℕ) : ℤ)) :
    ∃ S : Module.Basis (Fin 2 → Fin 2) (laurentSubalgebra ℤ ℚ)
        (TensorLattice WeightLattice.sl2 (fun _ : Fin 2 => ((1 : ℕ) : ℤ)) h1),
      ∀ p, TensorLattice.toPiTensor WeightLattice.sl2 (fun _ : Fin 2 => ((1 : ℕ) : ℤ)) h1 (S p) =
        PiTensorProduct.tprod (RatFunc ℚ) fun j =>
          LusztigAlgebraB.theta (CartanDatum.typeA 1) 0 ^ (p j : ℕ) •
            vector WeightLattice.sl2 ((1 : ℕ) : ℤ) (h1 j) := by
  obtain ⟨S, hS⟩ := TensorLattice.exists_basis_sl2 (fun _ : Fin 2 => 1) h1
  refine ⟨S, fun p => (hS p).trans (congrArg _ (funext fun j => ?_))⟩
  have hq : qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (p j) = 1 := by
    obtain h | h : (p j : ℕ) = 0 ∨ (p j : ℕ) = 1 := by omega
    · rw [h, qFactorial_zero]
    · rw [h, qFactorial_one]
  rw [hq, inv_one, one_smul]

end QuantumGroup.TensorLatticeSanity
