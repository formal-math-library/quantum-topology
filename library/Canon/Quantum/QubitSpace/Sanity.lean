import Canon.Quantum.QubitSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Tests for the Hilbert space of a register of qubits

The tests compute the dimension of the space of a register, `2 ^ n` for `n` qubits, show that
the bit strings give an orthonormal basis, identify the space of one qubit with `ℂ²`, the space of
`n` qubits with the `n`-th tensor power of `ℂ²` and the space of two registers taken together with
the tensor product of their spaces, and show that a Bell state of two qubits is entangled: it is no
product state.
-/

namespace Quantum

namespace QubitSpaceTest

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### The dimension -/

/-- The space of a register of qubits has dimension `2` to the number of qubits. -/
theorem finrank_qubitSpace : Module.finrank ℂ (QubitSpace ι) = 2 ^ Fintype.card ι := by
  rw [finrank_euclideanSpace, Fintype.card_fun, ZMod.card]

/-- The space of `n` qubits has dimension `2 ^ n`. -/
theorem finrank_qubitSpace_fin (n : ℕ) : Module.finrank ℂ (QubitSpace (Fin n)) = 2 ^ n := by
  rw [finrank_qubitSpace, Fintype.card_fin]

/-- The space of one qubit has dimension `2`. -/
theorem finrank_qubitSpace_unit : Module.finrank ℂ (QubitSpace Unit) = 2 := by
  rw [finrank_qubitSpace, Fintype.card_unit, pow_one]

/-- The space of three qubits has dimension `8`, and not `6`: it is the tensor product of three
copies of `ℂ²`, not their direct sum. -/
theorem finrank_qubitSpace_fin_three : Module.finrank ℂ (QubitSpace (Fin 3)) = 8 := by
  rw [finrank_qubitSpace_fin]
  norm_num

/-- The space of the empty register is `ℂ`, the empty tensor product: its dimension is `1`. -/
theorem finrank_qubitSpace_empty : Module.finrank ℂ (QubitSpace Empty) = 1 := by
  rw [finrank_qubitSpace, Fintype.card_eq_zero, pow_zero]

/-- The dimension of the space of two registers taken together is the product of their
dimensions. -/
theorem finrank_qubitSpace_sum : Module.finrank ℂ (QubitSpace (ι ⊕ κ)) =
    Module.finrank ℂ (QubitSpace ι) * Module.finrank ℂ (QubitSpace κ) := by
  rw [finrank_qubitSpace, finrank_qubitSpace, finrank_qubitSpace, Fintype.card_sum, pow_add]

/-- There are `2 ^ n` bit strings of `n` bits, one basis state for each of them. -/
theorem card_bitString : Fintype.card (ι → ZMod 2) = 2 ^ Fintype.card ι := by
  rw [Fintype.card_fun, ZMod.card]

/-! ### The basis of bit strings -/

/-- The basis state `|x⟩` of a bit string `x`: the vector with coefficient `1` at `x` and `0` at
the other bit strings. -/
noncomputable def ket (x : ι → ZMod 2) : QubitSpace ι :=
  EuclideanSpace.single x 1

omit [DecidableEq ι] in
/-- The coefficients of a basis state. -/
theorem ket_apply (x y : ι → ZMod 2) : (ket x).ofLp y = if y = x then 1 else 0 :=
  PiLp.single_apply 2 ℂ x 1 y

/-- The basis states of two bit strings are orthogonal when the strings differ, and a basis state
has norm `1`. -/
theorem inner_ket (x y : ι → ZMod 2) : inner ℂ (ket x) (ket y) = if x = y then 1 else 0 := by
  rw [ket, EuclideanSpace.inner_single_left, map_one, one_mul]
  exact ket_apply y x

/-- The basis states of the bit strings are orthonormal. -/
theorem orthonormal_ket : Orthonormal ℂ (ket : (ι → ZMod 2) → QubitSpace ι) :=
  EuclideanSpace.orthonormal_single

/-- A vector of the space of a register is the combination of the basis states of the bit
strings with its coefficients. -/
theorem sum_ofLp_smul_ket (ψ : QubitSpace ι) : ∑ x, ψ.ofLp x • ket x = ψ := by
  ext y
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, ket_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-- The basis states of the bit strings span the space of the register. -/
theorem span_range_ket :
    Submodule.span ℂ (Set.range (ket : (ι → ZMod 2) → QubitSpace ι)) = ⊤ := by
  refine eq_top_iff.mpr fun ψ _ => ?_
  rw [← sum_ofLp_smul_ket ψ]
  exact Submodule.sum_mem _ fun x _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self x))

/-! ### One qubit -/

/-- The space of one qubit is `ℂ²`: the isometric isomorphism that takes the coefficient of a
vector at the bit string with the bit `b` to its coordinate of index `b`. -/
noncomputable def oneQubitEquiv : QubitSpace Unit ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    ((Equiv.funUnique Unit (ZMod 2)).trans (ZMod.finEquiv 2).symm.toEquiv)

/-- The space of one qubit is `ℂ²` with its preferred basis: the basis state `|0⟩` goes to the
first basis vector of `ℂ²`. -/
theorem oneQubitEquiv_ket_zero :
    oneQubitEquiv (ket fun _ => 0) = EuclideanSpace.single 0 (1 : ℂ) := by
  rw [oneQubitEquiv, ket]
  exact LinearIsometryEquiv.piLpCongrLeft_single _ _ _

/-- The space of one qubit is `ℂ²` with its preferred basis: the basis state `|1⟩` goes to the
second basis vector of `ℂ²`. -/
theorem oneQubitEquiv_ket_one :
    oneQubitEquiv (ket fun _ => 1) = EuclideanSpace.single 1 (1 : ℂ) := by
  rw [oneQubitEquiv, ket]
  exact LinearIsometryEquiv.piLpCongrLeft_single _ _ _

/-! ### All qubits together: the tensor power -/

/-- The space of `n` qubits is the tensor power `(ℂ²)^{⊗n}`: the isomorphism that takes the tensor
product of basis states of single qubits to the basis state of their bit string. -/
noncomputable def tensorPowerEquiv :
    PiTensorProduct ℂ (fun _ : ι => EuclideanSpace ℂ (ZMod 2)) ≃ₗ[ℂ] QubitSpace ι :=
  (Basis.piTensorProduct fun _ : ι => (EuclideanSpace.basisFun (ZMod 2) ℂ).toBasis).equiv
    (EuclideanSpace.basisFun (ι → ZMod 2) ℂ).toBasis (Equiv.refl _)

/-- The coefficient of a product state of `n` qubits at a bit string is the product of the
coefficients of its factors at the bits. -/
theorem tensorPowerEquiv_tprod (v : ι → EuclideanSpace ℂ (ZMod 2)) (x : ι → ZMod 2) :
    (tensorPowerEquiv (PiTensorProduct.tprod ℂ v)).ofLp x = ∏ i, (v i).ofLp (x i) := by
  have h : (EuclideanSpace.basisFun (ι → ZMod 2) ℂ).toBasis.repr
      (tensorPowerEquiv (PiTensorProduct.tprod ℂ v)) =
      (Basis.piTensorProduct fun _ : ι =>
        (EuclideanSpace.basisFun (ZMod 2) ℂ).toBasis).repr (PiTensorProduct.tprod ℂ v) := by
    rw [tensorPowerEquiv, Module.Basis.equiv, LinearEquiv.trans_apply, Equiv.refl_symm,
      Module.Basis.reindex_refl, LinearEquiv.apply_symm_apply]
  simpa using DFunLike.congr_fun h x

/-- The tensor product `|x₁⟩ ⊗ … ⊗ |xₙ⟩` is the basis state of the bit string `x`. -/
theorem tensorPowerEquiv_ket (x : ι → ZMod 2) :
    tensorPowerEquiv (PiTensorProduct.tprod ℂ fun i => EuclideanSpace.single (x i) 1) = ket x := by
  ext y
  rw [tensorPowerEquiv_tprod, ket_apply]
  simp [PiLp.single_apply, Finset.prod_ite_zero, funext_iff]

/-- The inner product of two product states of `n` qubits is the product of the inner products of
their factors. -/
theorem inner_tensorPowerEquiv (v w : ι → EuclideanSpace ℂ (ZMod 2)) :
    inner ℂ (tensorPowerEquiv (PiTensorProduct.tprod ℂ v))
      (tensorPowerEquiv (PiTensorProduct.tprod ℂ w)) = ∏ i, inner ℂ (v i) (w i) := by
  simp only [PiLp.inner_apply, tensorPowerEquiv_tprod, RCLike.inner_apply, Fintype.prod_sum,
    map_prod, Finset.prod_mul_distrib]

/-! ### Two registers together: the tensor product -/

/-- The product state `ψ ⊗ φ` of a state `ψ` of the qubits of `ι` and a state `φ` of the qubits
of `κ`, in the space of the register of all these qubits: its coefficient at a bit string is the
product of the coefficient of `ψ` at the bits of `ι` and of the coefficient of `φ` at the bits of
`κ`. -/
noncomputable def prodState (ψ : QubitSpace ι) (φ : QubitSpace κ) : QubitSpace (ι ⊕ κ) :=
  WithLp.toLp 2 fun x => ψ.ofLp (x ∘ Sum.inl) * φ.ofLp (x ∘ Sum.inr)

omit [DecidableEq ι] [DecidableEq κ] in
/-- The coefficients of a product state. -/
theorem prodState_apply (ψ : QubitSpace ι) (φ : QubitSpace κ) (x : ι ⊕ κ → ZMod 2) :
    (prodState ψ φ).ofLp x = ψ.ofLp (x ∘ Sum.inl) * φ.ofLp (x ∘ Sum.inr) :=
  rfl

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- A bit string of two registers is formed by a bit string of each exactly when it restricts
to them. -/
theorem eq_elim_iff (z : ι ⊕ κ → ZMod 2) (x : ι → ZMod 2) (y : κ → ZMod 2) :
    z = Sum.elim x y ↔ z ∘ Sum.inl = x ∧ z ∘ Sum.inr = y := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact (Sum.elim_comp_inl_inr z).symm

omit [DecidableEq ι] [DecidableEq κ] in
/-- The product of the basis states of two bit strings is the basis state of the bit string
that they form together. -/
theorem prodState_ket (x : ι → ZMod 2) (y : κ → ZMod 2) :
    prodState (ket x) (ket y) = ket (Sum.elim x y) := by
  ext z
  rw [prodState_apply, ket_apply, ket_apply, ket_apply]
  simp only [eq_elim_iff, ← ite_and, mul_ite, mul_one, mul_zero]
  exact if_congr and_comm rfl rfl

/-- The space of two registers taken together is the tensor product of their spaces: the
isomorphism that takes the tensor of the basis states of two bit strings to the basis state of
the bit string that they form together. -/
noncomputable def tensorEquiv :
    TensorProduct ℂ (QubitSpace ι) (QubitSpace κ) ≃ₗ[ℂ] QubitSpace (ι ⊕ κ) :=
  ((EuclideanSpace.basisFun (ι → ZMod 2) ℂ).toBasis.tensorProduct
      (EuclideanSpace.basisFun (κ → ZMod 2) ℂ).toBasis).equiv
    (EuclideanSpace.basisFun (ι ⊕ κ → ZMod 2) ℂ).toBasis
    (Equiv.sumArrowEquivProdArrow ι κ (ZMod 2)).symm

/-- The isomorphism `tensorEquiv` on the tensor of two basis states. -/
theorem tensorEquiv_ket_tmul_ket (x : ι → ZMod 2) (y : κ → ZMod 2) :
    tensorEquiv (ket x ⊗ₜ[ℂ] ket y) = ket (Sum.elim x y) := by
  have h := Module.Basis.equiv_apply
    ((EuclideanSpace.basisFun (ι → ZMod 2) ℂ).toBasis.tensorProduct
      (EuclideanSpace.basisFun (κ → ZMod 2) ℂ).toBasis) (x, y)
    (EuclideanSpace.basisFun (ι ⊕ κ → ZMod 2) ℂ).toBasis
    (Equiv.sumArrowEquivProdArrow ι κ (ZMod 2)).symm
  have e : (Equiv.sumArrowEquivProdArrow ι κ (ZMod 2)).symm (x, y) = Sum.elim x y := by
    funext z
    cases z <;> rfl
  rw [e] at h
  simpa [tensorEquiv, ket, Module.Basis.tensorProduct_apply] using h

/-- The isomorphism of the tensor product of the spaces of two registers with the space of the
two registers together takes every pure tensor `ψ ⊗ φ` to the product state of `ψ` and `φ`. -/
theorem tensorEquiv_tmul (ψ : QubitSpace ι) (φ : QubitSpace κ) :
    tensorEquiv (ψ ⊗ₜ[ℂ] φ) = prodState ψ φ := by
  conv_lhs => rw [← sum_ofLp_smul_ket ψ, ← sum_ofLp_smul_ket φ]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul, map_sum,
    map_smul, tensorEquiv_ket_tmul_ket]
  ext z
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, ket_apply,
    smul_eq_mul, prodState_apply, eq_elim_iff]
  rw [Finset.sum_eq_single (z ∘ Sum.inr), Finset.sum_eq_single (z ∘ Sum.inl)]
  · simp
  · intro x _ hx
    rw [if_neg fun h => hx h.1.symm, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro y _ hy
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [if_neg fun h => hy h.2.symm, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The inner product of two product states is the product of the inner products of their
factors. -/
theorem inner_prodState (ψ ψ' : QubitSpace ι) (φ φ' : QubitSpace κ) :
    inner ℂ (prodState ψ φ) (prodState ψ' φ') = inner ℂ ψ ψ' * inner ℂ φ φ' := by
  simp only [PiLp.inner_apply, prodState_apply, RCLike.inner_apply, map_mul]
  rw [← (Equiv.sumArrowEquivProdArrow ι κ (ZMod 2)).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have e : (Equiv.sumArrowEquivProdArrow ι κ (ZMod 2)).symm (x, y) = Sum.elim x y := by
    funext z
    cases z <;> rfl
  rw [e, Sum.elim_comp_inl, Sum.elim_comp_inr]
  ring

/-! ### Entanglement -/

/-- The Bell state `|00⟩ + |11⟩` of two qubits is entangled: it is not the product of a state of
the first qubit and a state of the second. -/
theorem prodState_ne_bell (ψ φ : QubitSpace Unit) :
    prodState ψ φ ≠
      ket (Sum.elim (fun _ => 0) fun _ => 0) + ket (Sum.elim (fun _ => 1) fun _ => 1) := by
  intro h
  have h00 := congrArg
    (fun v : QubitSpace (Unit ⊕ Unit) => v.ofLp (Sum.elim (fun _ => 0) fun _ => 0)) h
  have h11 := congrArg
    (fun v : QubitSpace (Unit ⊕ Unit) => v.ofLp (Sum.elim (fun _ => 1) fun _ => 1)) h
  have h01 := congrArg
    (fun v : QubitSpace (Unit ⊕ Unit) => v.ofLp (Sum.elim (fun _ => 0) fun _ => 1)) h
  have e01 : (Sum.elim (fun _ : Unit => (0 : ZMod 2)) fun _ : Unit => (1 : ZMod 2)) ≠
      Sum.elim (fun _ => 0) fun _ => 0 := fun e => by
    have := congrFun e (Sum.inr ())
    revert this
    decide
  have e01' : (Sum.elim (fun _ : Unit => (0 : ZMod 2)) fun _ : Unit => (1 : ZMod 2)) ≠
      Sum.elim (fun _ => 1) fun _ => 1 := fun e => by
    have := congrFun e (Sum.inl ())
    revert this
    decide
  have e10 : (Sum.elim (fun _ : Unit => (1 : ZMod 2)) fun _ : Unit => (1 : ZMod 2)) ≠
      Sum.elim (fun _ => 0) fun _ => 0 := fun e => by
    have := congrFun e (Sum.inr ())
    revert this
    decide
  simp only [prodState_apply, WithLp.ofLp_add, Pi.add_apply, ket_apply, Sum.elim_comp_inl,
    Sum.elim_comp_inr, if_true, if_neg e10, if_neg e10.symm, if_neg e01, if_neg e01', add_zero,
    zero_add] at h00 h11 h01
  rcases mul_eq_zero.mp h01 with h0 | h1
  · rw [h0, zero_mul] at h00
    exact zero_ne_one h00
  · rw [h1, mul_zero] at h11
    exact zero_ne_one h11

end QubitSpaceTest

end Quantum
