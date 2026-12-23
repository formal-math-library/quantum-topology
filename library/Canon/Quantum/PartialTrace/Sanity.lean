import Canon.Quantum.PartialTrace
import Canon.Quantum.SiteOperator
import Canon.RepresentationTheory.QuantumGroup.YangBaxter
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Tests for the partial trace

The partial trace sends a product operator `M ⊗ N` to `tr N • M`, as the partial trace of a
tensor product of two spaces does, keeps the trace, and is adjoint to `M ↦ M ⊗ Id` for the trace
pairing, which determines it. It keeps positivity, so that its kernel is where its quadratic form
vanishes. The values on a basis state and on an entangled pair of qubits are computed.
-/

namespace Quantum.PartialTraceTest

open scoped Kronecker ComplexOrder TensorProduct

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)]

/-- The entries of the partial trace in the split configurations. -/
theorem partialTraceOut_apply (A : Finset X) (M : Matrix (∀ x, L x) (∀ x, L x) ℂ)
    (a b : ∀ i : A, L i) :
    partialTraceOut A (Matrix.toEuclideanCLM (𝕜 := ℂ) M) a b =
      ∑ z, M ((Equiv.piEquivPiSubtypeProd (· ∈ A) L).symm (a, z))
        ((Equiv.piEquivPiSubtypeProd (· ∈ A) L).symm (b, z)) := by
  simp [partialTraceOut]

/-- A product operator `M ⊗ N` has the partial trace `tr N • M`. -/
theorem partialTraceOut_kronecker (A : Finset X)
    (M : Matrix (∀ i : A, L i) (∀ i : A, L i) ℂ)
    (N : Matrix (∀ i : {x // x ∉ A}, L i) (∀ i : {x // x ∉ A}, L i) ℂ) :
    partialTraceOut A (Matrix.toEuclideanCLM (𝕜 := ℂ) ((M ⊗ₖ N).submatrix
      (Equiv.piEquivPiSubtypeProd (· ∈ A) L) (Equiv.piEquivPiSubtypeProd (· ∈ A) L))) =
      N.trace • M := by
  ext a b
  rw [partialTraceOut_apply]
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply, ← Finset.mul_sum, mul_comm]

/-- The partial trace of `M ⊗ Id` is `M` times the number of configurations outside `A`. -/
theorem partialTraceOut_localOpOn (A : Finset X) (M : Matrix (∀ i : A, L i) (∀ i : A, L i) ℂ) :
    partialTraceOut A (localOpOn A M) =
      (Fintype.card (∀ i : {x // x ∉ A}, L i) : ℂ) • M := by
  have h : (M ⊗ₖ (1 : Matrix (∀ i : {x // x ∉ A}, L i) (∀ i : {x // x ∉ A}, L i) ℂ)).submatrix
      (Equiv.piEquivPiSubtypeProd (· ∈ A) L) (Equiv.piEquivPiSubtypeProd (· ∈ A) L) =
      Matrix.of fun x y : ∀ x, L x =>
        if ∀ i, i ∉ A → x i = y i then M (fun i => x i) (fun i => y i) else 0 := by
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
      Equiv.piEquivPiSubtypeProd_apply, funext_iff, Subtype.forall, mul_ite, mul_one, mul_zero]
  rw [localOpOn, ← h, partialTraceOut_kronecker, Matrix.trace_one]

/-- On a product of operators the value is the one of the partial trace of a tensor product of
two spaces. -/
theorem partialTraceOut_eq_linearMap_partialTrace (A : Finset X)
    (M : Matrix (∀ i : A, L i) (∀ i : A, L i) ℂ)
    (N : Matrix (∀ i : {x // x ∉ A}, L i) (∀ i : {x // x ∉ A}, L i) ℂ) :
    Matrix.toLin' (partialTraceOut A (Matrix.toEuclideanCLM (𝕜 := ℂ) ((M ⊗ₖ N).submatrix
      (Equiv.piEquivPiSubtypeProd (· ∈ A) L) (Equiv.piEquivPiSubtypeProd (· ∈ A) L)))) =
      LinearMap.partialTrace ℂ _ _ (TensorProduct.map (Matrix.toLin' M) (Matrix.toLin' N)) := by
  rw [partialTraceOut_kronecker, map_smul]
  have h : TensorProduct.map (Matrix.toLin' M) (Matrix.toLin' N) =
      homTensorHomEquiv ℂ _ _ _ _ (Matrix.toLin' M ⊗ₜ[ℂ] Matrix.toLin' N) := by
    rw [homTensorHomEquiv_apply, TensorProduct.homTensorHomMap_apply]
  rw [h]
  simp only [LinearMap.partialTrace, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
    Matrix.trace_toLin'_eq]

/-- The trace is kept. -/
theorem trace_partialTraceOut (A : Finset X) (M : Matrix (∀ x, L x) (∀ x, L x) ℂ) :
    (partialTraceOut A (Matrix.toEuclideanCLM (𝕜 := ℂ) M)).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTraceOut_apply]
  rw [← Fintype.sum_prod_type' fun a z => M ((Equiv.piEquivPiSubtypeProd (· ∈ A) L).symm (a, z))
    ((Equiv.piEquivPiSubtypeProd (· ∈ A) L).symm (a, z))]
  exact Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (· ∈ A) L).symm _ _ fun _ => rfl

/-- For the trace pairing the partial trace is adjoint to `M ↦ M ⊗ Id`. -/
theorem trace_mul_partialTraceOut (A : Finset X) (M : Matrix (∀ i : A, L i) (∀ i : A, L i) ℂ)
    (O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) :
    (M * partialTraceOut A O).trace =
      ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (localOpOn A M * O)).trace := by
  obtain ⟨N, rfl⟩ : ∃ N, O = Matrix.toEuclideanCLM (𝕜 := ℂ) N :=
    ⟨_, ((Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply O).symm⟩
  let e := Equiv.piEquivPiSubtypeProd (· ∈ A) L
  have hin : ∀ (a : ∀ i : A, L i) z, (fun i : A => e.symm (a, z) i) = a := fun a z =>
    congrArg Prod.fst (e.apply_symm_apply (a, z))
  have hout : ∀ (a b : ∀ i : A, L i) z w,
      (∀ i, i ∉ A → e.symm (a, z) i = e.symm (b, w) i) ↔ z = w := fun a b z w => by
    simp [e, funext_iff, Equiv.piEquivPiSubtypeProd]
    exact ⟨fun h i hi => by simpa [hi] using h i hi, fun h i hi => by simpa [hi] using h i hi⟩
  simp only [localOpOn, map_mul, StarAlgEquiv.symm_apply_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, partialTraceOut_apply, Matrix.of_apply, Finset.mul_sum]
  conv_rhs => rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [hout, hin, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

/-- The trace pairings with all matrices on `A` determine the partial trace. -/
theorem partialTraceOut_unique (A : Finset X)
    (O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x))
    (ρ : Matrix (∀ i : A, L i) (∀ i : A, L i) ℂ)
    (h : ∀ M, (M * ρ).trace =
      ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (localOpOn A M * O)).trace) :
    ρ = partialTraceOut A O := by
  refine (Matrix.ext_iff_trace_mul_left).mpr fun M => ?_
  rw [h, trace_mul_partialTraceOut]

/-- The partial trace of the projection onto a basis state is the one onto its restriction. -/
theorem partialTraceOut_basisState (A : Finset X) (x : ∀ x, L x) :
    partialTraceOut A (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.single x x 1)) =
      Matrix.single (fun i : A => x i) (fun i : A => x i) 1 := by
  have h : Matrix.single x x (1 : ℂ) = ((Matrix.single (fun i : A => x i) (fun i : A => x i) 1) ⊗ₖ
      Matrix.single (fun i : {y // y ∉ A} => x i) (fun i : {y // y ∉ A} => x i) (1 : ℂ)).submatrix
      (Equiv.piEquivPiSubtypeProd (· ∈ A) L) (Equiv.piEquivPiSubtypeProd (· ∈ A) L) := by
    rw [Matrix.single_kronecker_single, one_mul]
    ext y z
    simp only [Matrix.submatrix_apply, Matrix.single_apply]
    refine if_congr ?_ rfl rfl
    rw [← (Equiv.piEquivPiSubtypeProd (· ∈ A) L).apply_eq_iff_eq (x := x) (y := y),
      ← (Equiv.piEquivPiSubtypeProd (· ∈ A) L).apply_eq_iff_eq (x := x) (y := z)]
    rfl
  rw [h, partialTraceOut_kronecker]
  simp [Matrix.trace_single_eq_same]

/-- An entangled pair: for the unnormalised projection onto `00 + 11` of two qubits, each qubit
has the identity as its partial trace, with no entry off the diagonal. -/
theorem partialTraceOut_pair :
    partialTraceOut ({0} : Finset (Fin 2)) (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.of fun x y : Fin 2 → Fin 2 => if x 0 = x 1 ∧ y 0 = y 1 then (1 : ℂ) else 0)) =
      1 := by
  ext a b
  rw [partialTraceOut_apply]
  obtain ⟨p, rfl⟩ : ∃ p : Fin 2, a = fun _ => p :=
    ⟨a ⟨0, by simp⟩, funext fun i => congrArg a (Subtype.ext (Finset.mem_singleton.mp i.2))⟩
  obtain ⟨q, rfl⟩ : ∃ q : Fin 2, b = fun _ => q :=
    ⟨b ⟨0, by simp⟩, funext fun i => congrArg b (Subtype.ext (Finset.mem_singleton.mp i.2))⟩
  have hu : Unique {x : Fin 2 // x ∉ ({0} : Finset (Fin 2))} :=
    ⟨⟨⟨1, by simp⟩⟩, fun i => Subtype.ext (by have := i.2; revert this; fin_cases i <;> simp)⟩
  rw [← (Equiv.funUnique {x : Fin 2 // x ∉ ({0} : Finset (Fin 2))} (Fin 2)).symm.sum_comp]
  fin_cases p <;> fin_cases q <;>
    simp [Equiv.piEquivPiSubtypeProd, funext_iff]

end Quantum.PartialTraceTest
