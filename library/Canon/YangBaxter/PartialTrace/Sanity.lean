import Canon.YangBaxter.PartialTrace
import Canon.Lemmas.YangBaxter.PartialTraceBasis
import Canon.Lemmas.YangBaxter.Examples
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Tests for the partial trace

Values and characteristic properties of `YangBaxter.partialTraceRight`: its matrix, its values
on tensor products of maps, on the identity, on the flip and on an explicit diagonal operator,
uniqueness, compatibility with the full trace and with composition in either factor, the case of
the ground ring as first factor, and the coordinate formula on tensor powers.
-/

namespace YangBaxter

namespace PartialTraceSanity

open TensorProduct

section

variable {k : Type*} [CommRing k] {W V : Type*} [AddCommGroup W] [Module k W] [AddCommGroup V]
  [Module k V] [Module.Free k W] [Module.Finite k W] [Module.Free k V] [Module.Finite k V]

/-- In bases `bW` of `W` and `bV` of `V`, the matrix entry `(i, i')` of the partial trace of `X`
is the sum over the index `j` of `bV` of the entries `((i, j), (i', j))` of `X`: the second upper
index is contracted with the second lower index. -/
theorem partialTraceRight_matrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (bW : Module.Basis ι k W) (bV : Module.Basis κ k V)
    (X : Module.End k (W ⊗[k] V)) (i i' : ι) :
    LinearMap.toMatrix bW bW (partialTraceRight k W V X) i i' =
      ∑ j, LinearMap.toMatrix (bW.tensorProduct bV) (bW.tensorProduct bV) X (i, j) (i', j) :=
  toMatrix_partialTraceRight bW bV X i i'

/-- The partial trace on basis vectors. Write `X (bW i ⊗ bV j) = ∑ X^{i', j'}_{i, j} • bW i' ⊗ bV j'`,
so that `X^{i', j'}_{i, j}` is the coordinate `(i', j')` of `X (bW i ⊗ bV j)` in the tensor
product basis. Then the partial trace of `X` sends `bW i` to `∑ i', ∑ j, X^{i', j}_{i, j} • bW i'`. -/
theorem partialTraceRight_basis {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (bW : Module.Basis ι k W) (bV : Module.Basis κ k V)
    (X : Module.End k (W ⊗[k] V)) (i : ι) :
    partialTraceRight k W V X (bW i) =
      ∑ i', ∑ j, (bW.tensorProduct bV).repr (X (bW i ⊗ₜ[k] bV j)) (i', j) • bW i' := by
  rw [← bW.sum_repr (partialTraceRight k W V X (bW i))]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have h := toMatrix_partialTraceRight bW bV X i' i
  simp only [LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply] at h
  exact h

/-- The partial trace of a tensor product of maps `f ⊗ g` is `tr g • f`. -/
theorem partialTraceRight_tensor (f : Module.End k W) (g : Module.End k V) :
    partialTraceRight k W V (TensorProduct.map f g) = LinearMap.trace k V g • f :=
  partialTraceRight_map f g

/-- The partial trace is the only linear map `End (W ⊗ V) → End W` with the value `tr g • f` on
every tensor product of maps `f ⊗ g`. -/
theorem partialTraceRight_unique (φ : Module.End k (W ⊗[k] V) →ₗ[k] Module.End k W)
    (h : ∀ (f : Module.End k W) (g : Module.End k V),
      φ (TensorProduct.map f g) = LinearMap.trace k V g • f) :
    φ = partialTraceRight k W V :=
  end_tensor_hom_ext fun f g => by rw [h, partialTraceRight_map]

/-- The partial trace of the identity of `W ⊗ V` is the rank of `V` times the identity of `W`. -/
theorem partialTraceRight_id :
    partialTraceRight k W V LinearMap.id = (Module.finrank k V : k) • LinearMap.id :=
  partialTraceRight_one

/-- The trace of the partial trace of `X` is the trace of `X`. -/
theorem trace_partialTraceRight_eq (X : Module.End k (W ⊗[k] V)) :
    LinearMap.trace k W (partialTraceRight k W V X) = LinearMap.trace k (W ⊗[k] V) X :=
  trace_partialTraceRight X

/-- The partial trace is linear over the endomorphisms of the first factor on both sides:
`Tr₂ ((f ⊗ id) ∘ X ∘ (h ⊗ id)) = f ∘ Tr₂ X ∘ h`. -/
theorem partialTraceRight_comp_rTensor (f h : Module.End k W) (X : Module.End k (W ⊗[k] V)) :
    partialTraceRight k W V (LinearMap.rTensor V f ∘ₗ X ∘ₗ LinearMap.rTensor V h) =
      f ∘ₗ partialTraceRight k W V X ∘ₗ h := by
  have h1 := partialTraceRight_rTensor_mul f (X * LinearMap.rTensor V h)
  rw [partialTraceRight_mul_rTensor] at h1
  exact h1

/-- The partial trace is cyclic with respect to the endomorphisms of the traced factor:
`Tr₂ ((id ⊗ g) ∘ X) = Tr₂ (X ∘ (id ⊗ g))`. -/
theorem partialTraceRight_lTensor_comm (g : Module.End k V) (X : Module.End k (W ⊗[k] V)) :
    partialTraceRight k W V (LinearMap.lTensor W g ∘ₗ X) =
      partialTraceRight k W V (X ∘ₗ LinearMap.lTensor W g) :=
  partialTraceRight_lTensor_mul_comm g X

/-- With the ground ring as first factor the partial trace is the usual trace: `Tr (id ⊗ f)` is
multiplication by `tr f` on `k`. -/
theorem partialTraceRight_ground (f : Module.End k V) :
    partialTraceRight k k V (LinearMap.lTensor k f) 1 = LinearMap.trace k V f := by
  rw [partialTraceRight_lTensor]
  simp

end

section

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V] [Module.Free k V]
  [Module.Finite k V]

/-- The partial trace of the flip `x ⊗ y ↦ y ⊗ x` of `V ⊗ V` is the identity of `V`. -/
theorem partialTraceRight_flip :
    partialTraceRight k V V (TensorProduct.comm k V V).toLinearMap = LinearMap.id :=
  partialTraceRight_comm

end

section

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The partial trace on tensor powers, in coordinates. Identify `V^{⊗ n} ⊗ V` with
`V^{⊗ (n + 1)}` by `φ`, let `e` be a basis of `V`, and for an endomorphism `f` of `V^{⊗ (n + 1)}`
write `f^{J, j'}_{I, j}` for the coordinate of `f (e_I ⊗ e_j)` along `e_J ⊗ e_{j'}`, where `I`
and `J` are multi-indices of length `n`. Then the partial trace of `f` sends `e_I` to
`∑ J, ∑ j, f^{J, j}_{I, j} • e_J`. -/
theorem partialTraceRight_tensorPower {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : Module.Basis κ k V) (n : ℕ) (φ : (⨂[k]^n V) ⊗[k] V ≃ₗ[k] ⨂[k]^(n + 1) V)
    (hφ : ∀ (v : Fin n → V) (x : V),
      φ (PiTensorProduct.tprod k v ⊗ₜ[k] x) = PiTensorProduct.tprod k (Fin.snoc v x))
    (f : Module.End k (⨂[k]^(n + 1) V)) (I : Fin n → κ) :
    partialTraceRight k (⨂[k]^n V) V (φ.symm.conj f) (PiTensorProduct.tprod k fun a => e (I a)) =
      ∑ J : Fin n → κ, ∑ j : κ,
        (Basis.piTensorProduct fun _ : Fin (n + 1) => e).repr
            (f (PiTensorProduct.tprod k (Fin.snoc (fun a => e (I a)) (e j)))) (Fin.snoc J j) •
          PiTensorProduct.tprod k fun a => e (J a) := by
  classical
  have hsnoc : ∀ (J : Fin n → κ) (j : κ),
      (Fin.snoc (fun a => e (J a)) (e j) : Fin (n + 1) → V) =
        fun a => e ((Fin.snoc J j : Fin (n + 1) → κ) a) := by
    intro J j
    funext a
    refine Fin.lastCases ?_ (fun a => ?_) a <;> simp
  have hb : ((Basis.piTensorProduct fun _ : Fin n => e).tensorProduct e).map φ =
      (Basis.piTensorProduct fun _ : Fin (n + 1) => e).reindex
        (((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ : Fin (n + 1) => κ)).symm) := by
    apply Module.Basis.eq_of_apply_eq
    rintro ⟨J, j⟩
    rw [Module.Basis.map_apply, Module.Basis.tensorProduct_apply, Basis.piTensorProduct_apply, hφ,
      Module.Basis.reindex_apply, Basis.piTensorProduct_apply, hsnoc]
    rfl
  have hrepr : ∀ (y : ⨂[k]^(n + 1) V) (J : Fin n → κ) (j : κ),
      ((Basis.piTensorProduct fun _ : Fin n => e).tensorProduct e).repr (φ.symm y) (J, j) =
        (Basis.piTensorProduct fun _ : Fin (n + 1) => e).repr y (Fin.snoc J j) := by
    intro y J j
    have h := congrArg (fun b : Module.Basis ((Fin n → κ) × κ) k (⨂[k]^(n + 1) V) =>
      b.repr y (J, j)) hb
    simp only [Module.Basis.map_repr, LinearEquiv.trans_apply, Module.Basis.repr_reindex_apply]
      at h
    exact h
  have h := partialTraceRight_basis (Basis.piTensorProduct fun _ : Fin n => e) e
    (φ.symm.conj f) I
  rw [Basis.piTensorProduct_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Basis.piTensorProduct_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, LinearEquiv.symm_symm, hφ, hrepr]

end

/-- The partial trace of the diagonal operator `e i ⊗ e j ↦ c i j • e i ⊗ e j` on `ℂ² ⊗ ℂ²` is
the diagonal operator `e i ↦ (c i 0 + c i 1) • e i`: the sum runs over the second index. -/
theorem partialTraceRight_diagonal (c : Fin 2 → Fin 2 → ℂ) :
    partialTraceRight ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)
        (Matrix.toLin ((Pi.basisFun ℂ (Fin 2)).tensorProduct (Pi.basisFun ℂ (Fin 2)))
          ((Pi.basisFun ℂ (Fin 2)).tensorProduct (Pi.basisFun ℂ (Fin 2)))
          (Matrix.diagonal fun p : Fin 2 × Fin 2 => c p.1 p.2)) =
      Matrix.toLin' (Matrix.diagonal fun i : Fin 2 => c i 0 + c i 1) := by
  apply (LinearMap.toMatrix (Pi.basisFun ℂ (Fin 2)) (Pi.basisFun ℂ (Fin 2))).injective
  ext i i'
  rw [toMatrix_partialTraceRight (Pi.basisFun ℂ (Fin 2)) (Pi.basisFun ℂ (Fin 2)),
    LinearMap.toMatrix_toLin, Fin.sum_univ_two, ← Matrix.toLin_eq_toLin', LinearMap.toMatrix_toLin]
  by_cases h : i = i'
  · subst h
    simp
  · simp [h]

end PartialTraceSanity

end YangBaxter
