import Canon.RepresentationTheory.QuantumGroup.YangBaxter
import Canon.Lemmas.YangBaxter.Examples
import Canon.Lemmas.YangBaxter.Operators
import Canon.Lemmas.YangBaxter.PartialTraceBasis
import Canon.Lemmas.YangBaxter.PureTensor
import Canon.Lemmas.YangBaxter.SmallPowers
import Canon.RepresentationTheory.QuantumGroup.TuraevInvariant.Position
import Canon.YangBaxter.BraidRep
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# Tests for partial traces, enhanced Yang–Baxter operators and their braid representations

* `LinearMap.partialTrace`: its values on tensor products of maps, uniqueness, its matrix and its
  values on basis vectors, the identity, the flip, a diagonal operator, the full trace, the ground
  ring as first factor, and agreement with `YangBaxter.partialTraceRight`.
* `TensorPower.partialTrace`: tensor products of endomorphisms, the identity, the first partial
  trace, the full trace, and the coordinate formula with the last index repeated and summed.
* `EnhancedYangBaxterOperator`: the Yang–Baxter equation on `(V ⊗ V) ⊗ V`, the equivalence with
  the operators of `YangBaxter.EnhancedYangBaxterOperator` over `ℂ`, the operator of the Jones
  polynomial, the flip, the operators on a line, two quadruples that fail an axiom, and
  consequences of the axioms for traces and scalars.
* `EnhancedYangBaxterOperator.braidRepresentation`: the images of the Artin generators and of
  their inverses on pure tensors, two and three strands, the figure-eight braid word, words as
  products, agreement with `YangBaxter.EnhancedYangBaxterOperator.braidRep` and with
  `QuantumGroup.braidWordHom`, and the values for the flip and for the operator of
  the Jones polynomial.
-/

namespace EnhancedYangBaxterSanity

open TensorProduct

/-! ### The partial trace over the second factor -/

section PartialTrace

variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
  [Module.Projective R A] [Module.Finite R A] [Module.Free R V] [Module.Finite R V]

/-- The partial trace of a tensor product of maps `f ⊗ g` is `tr g • f`. -/
theorem partialTrace_map (f : Module.End R A) (g : Module.End R V) :
    LinearMap.partialTrace R A V (TensorProduct.map f g) = LinearMap.trace R V g • f := by
  have h : TensorProduct.map f g = homTensorHomEquiv R A V A V (f ⊗ₜ[R] g) := by
    rw [homTensorHomEquiv_apply, homTensorHomMap_apply]
  rw [h]
  simp only [LinearMap.partialTrace, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul]

/-- The partial trace is the only linear map `End (A ⊗ V) → End A` with the value `tr g • f` on
every tensor product of maps `f ⊗ g`. -/
theorem partialTrace_unique (φ : Module.End R (A ⊗[R] V) →ₗ[R] Module.End R A)
    (h : ∀ (f : Module.End R A) (g : Module.End R V),
      φ (TensorProduct.map f g) = LinearMap.trace R V g • f) :
    φ = LinearMap.partialTrace R A V := by
  refine LinearMap.ext fun X => ?_
  obtain ⟨x, rfl⟩ := (homTensorHomEquiv R A V A V).surjective X
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul f g => rw [homTensorHomEquiv_apply, homTensorHomMap_apply, h, partialTrace_map]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- With the ground ring as first factor the partial trace is the trace: the partial trace of
`id ⊗ g` on `R ⊗ V` is multiplication by `tr g` on `R`. -/
theorem partialTrace_ground (g : Module.End R V) :
    LinearMap.partialTrace R R V (LinearMap.lTensor R g) 1 = LinearMap.trace R V g := by
  rw [LinearMap.lTensor, partialTrace_map]
  simp

end PartialTrace

section PartialTraceFree

variable {k : Type*} [CommRing k] {W V : Type*} [AddCommGroup W] [Module k W] [AddCommGroup V]
  [Module k V] [Module.Free k W] [Module.Finite k W] [Module.Free k V] [Module.Finite k V]

/-- On finite free modules the partial trace is the partial trace `YangBaxter.partialTraceRight`
of the Yang–Baxter link invariants. -/
theorem partialTrace_eq_partialTraceRight :
    LinearMap.partialTrace k W V = YangBaxter.partialTraceRight k W V :=
  (partialTrace_unique _ fun f g => YangBaxter.partialTraceRight_map f g).symm

/-- The partial trace of the identity of `W ⊗ V` is the rank of `V` times the identity of `W`. -/
theorem partialTrace_one :
    LinearMap.partialTrace k W V 1 = (Module.finrank k V : k) • 1 := by
  have h : (1 : Module.End k (W ⊗[k] V)) = TensorProduct.map LinearMap.id LinearMap.id := by
    rw [TensorProduct.map_id]
    rfl
  rw [h, partialTrace_map, LinearMap.trace_id]
  rfl

/-- The trace of the partial trace of `X` is the trace of `X`. -/
theorem trace_partialTrace (X : Module.End k (W ⊗[k] V)) :
    LinearMap.trace k W (LinearMap.partialTrace k W V X) = LinearMap.trace k (W ⊗[k] V) X := by
  rw [partialTrace_eq_partialTraceRight]
  exact YangBaxter.trace_partialTraceRight X

/-- The partial trace of the flip `x ⊗ y ↦ y ⊗ x` of `V ⊗ V` is the identity of `V`. -/
theorem partialTrace_flip :
    LinearMap.partialTrace k V V (TensorProduct.comm k V V).toLinearMap = 1 := by
  rw [partialTrace_eq_partialTraceRight]
  exact YangBaxter.partialTraceRight_comm

end PartialTraceFree

section PartialTraceMatrix

variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
  [Module.Projective R A] [Module.Finite R A] [Module.Free R V] [Module.Finite R V]

/-- The matrix of the partial trace. In bases `bA` of `A` and `bV` of `V`, the entry `(i, i')` of
the partial trace of `f` is the sum over the index `j` of `bV` of the entries `((i, j), (i', j))`
of `f` in the product basis: the index of the second factor is repeated and summed. -/
theorem partialTrace_matrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (bA : Module.Basis ι R A) (bV : Module.Basis κ R V)
    (f : Module.End R (A ⊗[R] V)) (i i' : ι) :
    LinearMap.toMatrix bA bA (LinearMap.partialTrace R A V f) i i' =
      ∑ j, LinearMap.toMatrix (bA.tensorProduct bV) (bA.tensorProduct bV) f (i, j) (i', j) := by
  have := Module.Free.of_basis bA
  have := Module.Free.of_basis bV
  rw [partialTrace_eq_partialTraceRight]
  exact YangBaxter.toMatrix_partialTraceRight bA bV f i i'

/-- The partial trace on basis vectors. Write `f^{i', j'}_{i, j}` for the coordinate of
`f (bA i ⊗ bV j)` along `bA i' ⊗ bV j'`. Then the partial trace of `f` sends `bA i` to
`∑ i', (∑ j, f^{i', j}_{i, j}) • bA i'`. -/
theorem partialTrace_basis {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (bA : Module.Basis ι R A) (bV : Module.Basis κ R V)
    (f : Module.End R (A ⊗[R] V)) (i : ι) :
    LinearMap.partialTrace R A V f (bA i) =
      ∑ i', (∑ j, (bA.tensorProduct bV).repr (f (bA i ⊗ₜ[R] bV j)) (i', j)) • bA i' := by
  rw [← bA.sum_repr (LinearMap.partialTrace R A V f (bA i))]
  refine Finset.sum_congr rfl fun i' _ => ?_
  congr 1
  have h := partialTrace_matrix bA bV f i' i
  simp only [LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply] at h
  exact h

end PartialTraceMatrix

/-- The partial trace of the diagonal operator `e i ⊗ e j ↦ c i j • e i ⊗ e j` on `ℚ² ⊗ ℚ²` is the
diagonal operator `e i ↦ (c i 0 + c i 1) • e i`: the sum runs over the index of the second
factor, not over that of the first. -/
theorem partialTrace_diagonal (c : Fin 2 → Fin 2 → ℚ) :
    LinearMap.partialTrace ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)
        (Matrix.toLin ((Pi.basisFun ℚ (Fin 2)).tensorProduct (Pi.basisFun ℚ (Fin 2)))
          ((Pi.basisFun ℚ (Fin 2)).tensorProduct (Pi.basisFun ℚ (Fin 2)))
          (Matrix.diagonal fun p : Fin 2 × Fin 2 => c p.1 p.2)) =
      Matrix.toLin' (Matrix.diagonal fun i : Fin 2 => c i 0 + c i 1) := by
  apply (LinearMap.toMatrix (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 2))).injective
  ext i i'
  rw [partialTrace_matrix (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 2)),
    LinearMap.toMatrix_toLin, Fin.sum_univ_two, ← Matrix.toLin_eq_toLin', LinearMap.toMatrix_toLin]
  by_cases h : i = i'
  · subst h
    simp
  · simp [h]

/-! ### The partial trace over the last factor of a tensor power -/

section SnocEquiv

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The isomorphism `V^{⊗k} ⊗ V ≃ V^{⊗(k+1)}` through which `TensorPower.partialTrace` is read. -/
noncomputable def snocEquiv (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (k : ℕ) :
    (⨂[K]^k V) ⊗[K] V ≃ₗ[K] ⨂[K]^(k + 1) V :=
  TensorProduct.congr (LinearEquiv.refl K _)
    (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).symm ≪≫ₗ TensorPower.mulEquiv

/-- `snocEquiv` joins a pure tensor of length `k` and a vector into the pure tensor of length
`k + 1` with the vector in the last place. -/
theorem snocEquiv_tmul_tprod (k : ℕ) (v : Fin k → V) (x : V) :
    snocEquiv K V k (PiTensorProduct.tprod K v ⊗ₜ[K] x) =
      PiTensorProduct.tprod K (Fin.snoc v x) := by
  rw [snocEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    PiTensorProduct.subsingletonEquiv_symm_apply]
  refine ((TensorPower.gMul_def _ _).symm.trans (TensorPower.tprod_mul_tprod K v _)).trans ?_
  rw [Fin.append_right_eq_snoc]
  congr 2

end SnocEquiv

section TensorPower

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- `TensorPower.partialTrace k` is the partial trace over the second factor of `V^{⊗k} ⊗ V`,
carried to `V^{⊗(k+1)}` by `snocEquiv`. -/
theorem tensorPower_partialTrace_apply (k : ℕ) (f : Module.End K (⨂[K]^(k + 1) V)) :
    TensorPower.partialTrace k f =
      LinearMap.partialTrace K (⨂[K]^k V) V ((snocEquiv K V k).symm.conj f) :=
  rfl

/-- The partial trace of a tensor product of endomorphisms `F 0 ⊗ ⋯ ⊗ F k` of `V` is the trace of
the last one times the tensor product `F 0 ⊗ ⋯ ⊗ F (k - 1)` of the others. -/
theorem tensorPower_partialTrace_map (k : ℕ) (F : Fin (k + 1) → Module.End K V) :
    TensorPower.partialTrace k (PiTensorProduct.map F) =
      LinearMap.trace K V (F (Fin.last k)) •
        PiTensorProduct.map fun i : Fin k => F i.castSucc := by
  have h : (snocEquiv K V k).symm.conj (PiTensorProduct.map F) =
      TensorProduct.map (PiTensorProduct.map fun i : Fin k => F i.castSucc) (F (Fin.last k)) := by
    refine TensorProduct.ext' fun y x => ?_
    induction y using PiTensorProduct.induction_on with
    | smul_tprod r v =>
      rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.coe_coe, LinearEquiv.symm_symm, LinearEquiv.symm_apply_eq,
        ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul, map_smul, snocEquiv_tmul_tprod,
        PiTensorProduct.map_tprod, TensorProduct.map_tmul, PiTensorProduct.map_tprod,
        snocEquiv_tmul_tprod]
      congr 2
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    | add y z hy hz => simp only [TensorProduct.add_tmul, map_add, hy, hz]
  rw [tensorPower_partialTrace_apply, h, partialTrace_map]

/-- The partial trace of the identity of `V^{⊗(k+1)}` is `dim V` times the identity of
`V^{⊗k}`. -/
theorem tensorPower_partialTrace_one (k : ℕ) :
    TensorPower.partialTrace k (1 : Module.End K (⨂[K]^(k + 1) V)) =
      (Module.finrank K V : K) • 1 := by
  have h := tensorPower_partialTrace_map k (fun _ => (LinearMap.id : Module.End K V))
  rw [PiTensorProduct.map_id, PiTensorProduct.map_id, LinearMap.trace_id] at h
  exact h

/-- The first partial trace is the trace: for an endomorphism `h` of `V`, read on `V^{⊗1}`, the
partial trace is multiplication by `tr h` on `V^{⊗0}`, a copy of the ground field. -/
theorem tensorPower_partialTrace_zero (h : Module.End K V) :
    TensorPower.partialTrace 0 (PiTensorProduct.map fun _ : Fin 1 => h) =
      LinearMap.trace K V h • (1 : Module.End K (⨂[K]^0 V)) := by
  have h0 : (fun i : Fin 0 => (fun _ : Fin (0 + 1) => h) i.castSucc) =
      fun _ => (LinearMap.id : Module.End K V) := funext fun i => i.elim0
  rw [tensorPower_partialTrace_map 0 fun _ => h, h0, PiTensorProduct.map_id]
  rfl

/-- The trace of the partial trace of `f` is the trace of `f`. -/
theorem trace_tensorPower_partialTrace (k : ℕ) (f : Module.End K (⨂[K]^(k + 1) V)) :
    LinearMap.trace K (⨂[K]^k V) (TensorPower.partialTrace k f) =
      LinearMap.trace K (⨂[K]^(k + 1) V) f := by
  rw [tensorPower_partialTrace_apply, trace_partialTrace, LinearMap.trace_conj']

/-- The partial trace `Tr_{k+1}` in coordinates. Let `e` be a basis of `V`, and for an
endomorphism `f` of `V^{⊗(k+1)}` write `f^{J, j'}_{I, j}` for the coordinate of
`f (e_{I 0} ⊗ ⋯ ⊗ e_{I (k-1)} ⊗ e_j)` along `e_{J 0} ⊗ ⋯ ⊗ e_{J (k-1)} ⊗ e_{j'}`, where `I` and `J`
are multi-indices of length `k`. Then `TensorPower.partialTrace k f` sends
`e_{I 0} ⊗ ⋯ ⊗ e_{I (k-1)}` to `∑ J, (∑ j, f^{J, j}_{I, j}) • e_{J 0} ⊗ ⋯ ⊗ e_{J (k-1)}`: the last
output index is set equal to the last input index and summed. -/
theorem tensorPower_partialTrace_basis {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : Module.Basis κ K V) (k : ℕ) (f : Module.End K (⨂[K]^(k + 1) V)) (I : Fin k → κ) :
    TensorPower.partialTrace k f (PiTensorProduct.tprod K fun a => e (I a)) =
      ∑ J : Fin k → κ,
        (∑ j : κ, (Basis.piTensorProduct fun _ : Fin (k + 1) => e).repr
          (f (PiTensorProduct.tprod K (Fin.snoc (fun a => e (I a)) (e j)))) (Fin.snoc J j)) •
          PiTensorProduct.tprod K fun a => e (J a) := by
  classical
  have hsnoc : ∀ (J : Fin k → κ) (j : κ),
      (Fin.snoc (fun a => e (J a)) (e j) : Fin (k + 1) → V) =
        fun a => e ((Fin.snoc J j : Fin (k + 1) → κ) a) := by
    intro J j
    funext a
    refine Fin.lastCases ?_ (fun a => ?_) a <;> simp
  have hb : ((Basis.piTensorProduct fun _ : Fin k => e).tensorProduct e).map (snocEquiv K V k) =
      (Basis.piTensorProduct fun _ : Fin (k + 1) => e).reindex
        (((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ : Fin (k + 1) => κ)).symm) := by
    apply Module.Basis.eq_of_apply_eq
    rintro ⟨J, j⟩
    rw [Module.Basis.map_apply, Module.Basis.tensorProduct_apply, Basis.piTensorProduct_apply,
      snocEquiv_tmul_tprod, Module.Basis.reindex_apply, Basis.piTensorProduct_apply, hsnoc]
    rfl
  have hrepr : ∀ (y : ⨂[K]^(k + 1) V) (J : Fin k → κ) (j : κ),
      ((Basis.piTensorProduct fun _ : Fin k => e).tensorProduct e).repr
          ((snocEquiv K V k).symm y) (J, j) =
        (Basis.piTensorProduct fun _ : Fin (k + 1) => e).repr y (Fin.snoc J j) := by
    intro y J j
    have h := congrArg (fun b : Module.Basis ((Fin k → κ) × κ) K (⨂[K]^(k + 1) V) =>
      b.repr y (J, j)) hb
    simp only [Module.Basis.map_repr, LinearEquiv.trans_apply, Module.Basis.repr_reindex_apply]
      at h
    exact h
  have h := partialTrace_basis (Basis.piTensorProduct fun _ : Fin k => e) e
    ((snocEquiv K V k).symm.conj f) I
  rw [Basis.piTensorProduct_apply] at h
  rw [tensorPower_partialTrace_apply, h]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Basis.piTensorProduct_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, LinearEquiv.symm_symm, snocEquiv_tmul_tprod, hrepr]

end TensorPower

/-! ### Enhanced Yang–Baxter operators -/

section YangBaxterForms

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The Yang–Baxter equation on `V ⊗ (V ⊗ V)`, as in `EnhancedYangBaxterOperator`, is equivalent
to the Yang–Baxter equation on `(V ⊗ V) ⊗ V`: the bracketing does not matter. -/
theorem yangBaxter_iff (R : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) :
    (TensorProduct.assoc K V V V).conj (R.toLinearMap.rTensor V) * R.toLinearMap.lTensor V *
          (TensorProduct.assoc K V V V).conj (R.toLinearMap.rTensor V) =
        R.toLinearMap.lTensor V * (TensorProduct.assoc K V V V).conj (R.toLinearMap.rTensor V) *
          R.toLinearMap.lTensor V ↔
      R.toLinearMap.rTensor V ∘ₗ YangBaxter.lTensorAssoc K V R.toLinearMap ∘ₗ
          R.toLinearMap.rTensor V =
        YangBaxter.lTensorAssoc K V R.toLinearMap ∘ₗ R.toLinearMap.rTensor V ∘ₗ
          YangBaxter.lTensorAssoc K V R.toLinearMap := by
  constructor
  · intro h
    refine LinearMap.ext fun x => ?_
    have hx := congrArg (fun f : Module.End K (V ⊗[K] (V ⊗[K] V)) =>
      (TensorProduct.assoc K V V V).symm (f (TensorProduct.assoc K V V V x))) h
    simpa only [Module.End.mul_apply, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, YangBaxter.lTensorAssoc] using hx
  · intro h
    refine LinearMap.ext fun x => ?_
    have hx := congrArg (fun f : Module.End K ((V ⊗[K] V) ⊗[K] V) =>
      TensorProduct.assoc K V V V (f ((TensorProduct.assoc K V V V).symm x))) h
    simpa only [Module.End.mul_apply, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, YangBaxter.lTensorAssoc] using hx

end YangBaxterForms

section Complex

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]

/-- On a non-zero complex space an enhanced Yang–Baxter operator is the same as an enhanced
Yang–Baxter operator `YangBaxter.EnhancedYangBaxterOperator` of the Yang–Baxter link invariants:
the two structures have the same `R`, `μ`, `a`, `b` and equivalent axioms. -/
noncomputable def complexEquiv :
    EnhancedYangBaxterOperator ℂ V ≃ YangBaxter.EnhancedYangBaxterOperator V where
  toFun S :=
    { R := S.R
      μ := S.μ
      a := S.a
      b := S.b
      yang_baxter := (yangBaxter_iff S.R).1 S.yangBaxter
      comm := S.commute_map_μ.eq
      trace_R := by
        have h := S.partialTrace_R
        rw [partialTrace_eq_partialTraceRight] at h
        simpa [Module.End.mul_eq_comp, Module.End.one_eq_id] using h
      trace_R_symm := by
        have h := S.partialTrace_R_symm
        rw [partialTrace_eq_partialTraceRight] at h
        simpa [Module.End.mul_eq_comp, Module.End.one_eq_id] using h }
  invFun E :=
    { R := E.R
      μ := E.μ
      a := E.a
      b := E.b
      yangBaxter := (yangBaxter_iff E.R).2 E.yang_baxter
      commute_map_μ := E.comm
      partialTrace_R := by
        rw [partialTrace_eq_partialTraceRight]
        simpa [Module.End.mul_eq_comp, Module.End.one_eq_id] using E.trace_R
      partialTrace_R_symm := by
        rw [partialTrace_eq_partialTraceRight]
        simpa [Module.End.mul_eq_comp, Module.End.one_eq_id] using E.trace_R_symm }
  left_inv S := rfl
  right_inv E := rfl

/-- `complexEquiv` keeps the four data of an enhanced Yang–Baxter operator. -/
theorem complexEquiv_data (S : EnhancedYangBaxterOperator ℂ V) :
    (complexEquiv S).R = S.R ∧ (complexEquiv S).μ = S.μ ∧ (complexEquiv S).a = S.a ∧
      (complexEquiv S).b = S.b :=
  ⟨rfl, rfl, rfl, rfl⟩

end Complex

/-- There is no enhanced Yang–Baxter operator on a zero space. -/
theorem isEmpty_of_subsingleton {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Subsingleton V] : IsEmpty (EnhancedYangBaxterOperator K V) :=
  ⟨fun S => not_nontrivial V S.nontrivial⟩

/-! ### Examples -/

section Jones

/-- The enhanced Yang–Baxter operator of the Jones polynomial on `ℂ²`, for an invertible complex
number `t`: with `q = t⁴` it is the quadruple `(R, μ, q^{3/4}, 1)` in which `R` is the `R`-matrix
of the two-dimensional representation of quantum `sl₂` and `μ = diag (q^{-1/2}, q^{1/2})`. -/
noncomputable def jones (t : ℂˣ) : EnhancedYangBaxterOperator ℂ (Fin 2 → ℂ) :=
  complexEquiv.symm (YangBaxter.jonesOperator t)

/-- The `R`-matrix of `jones t` on the basis `e i ⊗ e j` of `ℂ² ⊗ ℂ²`:
`e₀ ⊗ e₀ ↦ t e₀ ⊗ e₀`, `e₀ ⊗ e₁ ↦ (t - t⁻³) e₀ ⊗ e₁ + t⁻¹ e₁ ⊗ e₀`, `e₁ ⊗ e₀ ↦ t⁻¹ e₀ ⊗ e₁`,
`e₁ ⊗ e₁ ↦ t e₁ ⊗ e₁`. -/
theorem jones_R_basis (t : ℂˣ) :
    (jones t).R (Pi.single 0 1 ⊗ₜ[ℂ] Pi.single 0 1) =
        (t : ℂ) • (Pi.single 0 1 ⊗ₜ[ℂ] Pi.single 0 1) ∧
      (jones t).R (Pi.single 0 1 ⊗ₜ[ℂ] Pi.single 1 1) =
        ((t : ℂ) - (t : ℂ)⁻¹ ^ 3) • (Pi.single 0 1 ⊗ₜ[ℂ] Pi.single 1 1) +
          (t : ℂ)⁻¹ • (Pi.single 1 1 ⊗ₜ[ℂ] Pi.single 0 1) ∧
      (jones t).R (Pi.single 1 1 ⊗ₜ[ℂ] Pi.single 0 1) =
        (t : ℂ)⁻¹ • (Pi.single 0 1 ⊗ₜ[ℂ] Pi.single 1 1) ∧
      (jones t).R (Pi.single 1 1 ⊗ₜ[ℂ] Pi.single 1 1) =
        (t : ℂ) • (Pi.single 1 1 ⊗ₜ[ℂ] Pi.single 1 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (YangBaxter.jonesR_apply t 0 0).trans (by simp [YangBaxter.jonesRFun])
  · exact (YangBaxter.jonesR_apply t 0 1).trans (by simp [YangBaxter.jonesRFun])
  · exact (YangBaxter.jonesR_apply t 1 0).trans (by simp [YangBaxter.jonesRFun])
  · exact (YangBaxter.jonesR_apply t 1 1).trans (by simp [YangBaxter.jonesRFun])

/-- The enhancement of `jones t` is the diagonal map `e₀ ↦ t⁻² e₀`, `e₁ ↦ t² e₁`, and its scalars
are `a = t³` and `b = 1`. -/
theorem jones_μ_scalars (t : ℂˣ) :
    (jones t).μ (Pi.single 0 1) = ((t : ℂ)⁻¹ ^ 2) • (Pi.single 0 1 : Fin 2 → ℂ) ∧
      (jones t).μ (Pi.single 1 1) = ((t : ℂ) ^ 2) • (Pi.single 1 1 : Fin 2 → ℂ) ∧
      ((jones t).a : ℂ) = (t : ℂ) ^ 3 ∧ ((jones t).b : ℂ) = 1 :=
  ⟨YangBaxter.jonesMu_apply_zero t, YangBaxter.jonesMu_apply_one t, by simp [jones, complexEquiv],
    by simp [jones, complexEquiv]⟩

end Jones

section Flip

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Nontrivial V]

/-- The enhanced Yang–Baxter operator `(flip, id, 1, 1)` on a non-zero finite-dimensional
vector space over any field, where the flip is `x ⊗ y ↦ y ⊗ x`. -/
noncomputable def flipOperator : EnhancedYangBaxterOperator K V where
  R := TensorProduct.comm K V V
  μ := LinearEquiv.refl K V
  a := 1
  b := 1
  yangBaxter := (yangBaxter_iff _).2 YangBaxter.comm_yang_baxter
  commute_map_μ := YangBaxter.comm_comp_map _
  partialTrace_R := by
    have h := partialTrace_flip (k := K) (V := V)
    simpa [Module.End.mul_eq_comp] using h
  partialTrace_R_symm := by
    have h := partialTrace_flip (k := K) (V := V)
    simpa [Module.End.mul_eq_comp] using h

/-- The data of `flipOperator`. -/
theorem flipOperator_values (x y : V) :
    (flipOperator K V).R (x ⊗ₜ[K] y) = y ⊗ₜ[K] x ∧ (flipOperator K V).μ x = x ∧
      (flipOperator K V).a = 1 ∧ (flipOperator K V).b = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

end Flip

section Line

variable {K : Type*} [Field K]

/-- Multiplication by a unit `r` on a vector space, as a linear map, is `r • id`. -/
theorem smulOfUnit_toLinearMap {M : Type*} [AddCommGroup M] [Module K M] (r : Kˣ) :
    (LinearEquiv.smulOfUnit r : M ≃ₗ[K] M).toLinearMap = (r : K) • LinearMap.id :=
  LinearMap.ext fun _ => rfl

/-- The inverse of multiplication by a unit `r`, as a linear map, is `r⁻¹ • id`. -/
theorem smulOfUnit_symm_toLinearMap {M : Type*} [AddCommGroup M] [Module K M] (r : Kˣ) :
    (LinearEquiv.smulOfUnit r : M ≃ₗ[K] M).symm.toLinearMap = (r : K)⁻¹ • LinearMap.id :=
  LinearMap.ext fun x => by
    rw [LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq]
    change x = (r : K) • ((r : K)⁻¹ • x)
    rw [smul_smul, mul_inv_cancel₀ r.ne_zero, one_smul]

/-- The enhanced Yang–Baxter operator `(r • id, m • id, r, m)` on the line `K`, for non-zero
scalars `r` and `m` of any field `K`: here the scalars `a = r` and `b = m` are arbitrary. -/
noncomputable def lineOperator (r m : Kˣ) : EnhancedYangBaxterOperator K K where
  R := LinearEquiv.smulOfUnit r
  μ := LinearEquiv.smulOfUnit m
  a := r
  b := m
  yangBaxter := by
    rw [smulOfUnit_toLinearMap]
    ext
    simp
  commute_map_μ := by
    rw [smulOfUnit_toLinearMap, smulOfUnit_toLinearMap]
    ext
    simp
  partialTrace_R := by
    have h : (LinearEquiv.smulOfUnit r : K ⊗[K] K ≃ₗ[K] K ⊗[K] K).toLinearMap *
        LinearMap.lTensor K (LinearEquiv.smulOfUnit m : K ≃ₗ[K] K).toLinearMap =
        ((r : K) * (m : K)) • (1 : Module.End K (K ⊗[K] K)) := by
      rw [smulOfUnit_toLinearMap, smulOfUnit_toLinearMap, LinearMap.lTensor_smul,
        LinearMap.lTensor_id, Module.End.mul_eq_comp, LinearMap.smul_comp, LinearMap.comp_smul,
        LinearMap.id_comp, smul_smul]
      rfl
    rw [h, map_smul, partialTrace_one, Module.finrank_self, Nat.cast_one, one_smul,
      Units.val_mul]
  partialTrace_R_symm := by
    have h : (LinearEquiv.smulOfUnit r : K ⊗[K] K ≃ₗ[K] K ⊗[K] K).symm.toLinearMap *
        LinearMap.lTensor K (LinearEquiv.smulOfUnit m : K ≃ₗ[K] K).toLinearMap =
        ((r : K)⁻¹ * (m : K)) • (1 : Module.End K (K ⊗[K] K)) := by
      rw [smulOfUnit_symm_toLinearMap, smulOfUnit_toLinearMap, LinearMap.lTensor_smul,
        LinearMap.lTensor_id, Module.End.mul_eq_comp, LinearMap.smul_comp, LinearMap.comp_smul,
        LinearMap.id_comp, smul_smul]
      rfl
    rw [h, map_smul, partialTrace_one, Module.finrank_self, Nat.cast_one, one_smul,
      Units.val_mul, Units.val_inv_eq_inv_val]

/-- The data of `lineOperator r m`: `R` and `μ` are multiplication by `r` and by `m`, and the
scalars are `a = r`, `b = m`. -/
theorem lineOperator_values (r m : Kˣ) (x y : K) :
    (lineOperator r m).R (x ⊗ₜ[K] y) = (r : K) • (x ⊗ₜ[K] y) ∧
      (lineOperator r m).μ x = (m : K) * x ∧ (lineOperator r m).a = r ∧
      (lineOperator r m).b = m :=
  ⟨rfl, rfl, rfl, rfl⟩

end Line

/-! ### Quadruples that are not enhanced Yang–Baxter operators -/

/-- The diagonal automorphism `YangBaxter.skewR` of `ℂ² ⊗ ℂ²`, with eigenvalue `1` on `e₀ ⊗ e₀`,
`e₁ ⊗ e₁` and `4` on `e₀ ⊗ e₁`, `e₁ ⊗ e₀`, is the `R`-matrix of no enhanced Yang–Baxter operator:
it fails the Yang–Baxter equation, although its partial traces against the identity are the
scalars `5` and `5 / 4`. -/
theorem not_exists_R_eq_skewR :
    ¬ ∃ S : EnhancedYangBaxterOperator ℂ (Fin 2 → ℂ), S.R = YangBaxter.skewR := by
  rintro ⟨S, hS⟩
  have h := S.yangBaxter_lTensorAssoc
  rw [hS] at h
  exact YangBaxter.skewR_not_yang_baxter h

/-- The Bell matrix `YangBaxter.bellR` with the diagonal map `YangBaxter.bellMu = diag (1, 2)` is
the pair `(R, μ)` of no enhanced Yang–Baxter operator: `R` solves the Yang–Baxter equation and the
two partial traces are the scalars `3` and `3 / 2`, but `R` does not commute with `μ ⊗ μ`. -/
theorem not_exists_bell :
    ¬ ∃ S : EnhancedYangBaxterOperator ℂ (Fin 2 → ℂ),
      S.R = YangBaxter.bellR ∧ S.μ = YangBaxter.bellMu := by
  rintro ⟨S, hR, hμ⟩
  have h := S.commute_map_μ
  rw [hR, hμ] at h
  exact YangBaxter.bellR_not_comm h.eq

/-! ### Consequences of the axioms -/

section Consequences

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The inverse of the `R`-matrix commutes with `μ ⊗ μ`. -/
theorem R_symm_commute (S : EnhancedYangBaxterOperator K V) :
    Commute S.R.symm.toLinearMap (TensorProduct.map S.μ.toLinearMap S.μ.toLinearMap) := by
  refine LinearMap.ext fun x => ?_
  apply S.R.injective
  have h := congrArg (fun f : Module.End K (V ⊗[K] V) => f (S.R.symm x)) S.commute_map_μ.eq
  simp only [Module.End.mul_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
  simp only [Module.End.mul_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact h.symm

/-- The trace of `R ∘ (μ ⊗ μ)` on `V ⊗ V` is `a b Tr μ`. -/
theorem trace_R_mul_map (S : EnhancedYangBaxterOperator K V) :
    LinearMap.trace K (V ⊗[K] V)
        (S.R.toLinearMap * TensorProduct.map S.μ.toLinearMap S.μ.toLinearMap) =
      (S.a : K) * (S.b : K) * LinearMap.trace K V S.μ.toLinearMap := by
  have h : S.R.toLinearMap * TensorProduct.map S.μ.toLinearMap S.μ.toLinearMap =
      (S.R.toLinearMap * LinearMap.lTensor V S.μ.toLinearMap) *
        LinearMap.rTensor V S.μ.toLinearMap := by
    ext x y
    simp
  rw [h, ← trace_partialTrace, partialTrace_eq_partialTraceRight,
    YangBaxter.partialTraceRight_mul_rTensor, ← partialTrace_eq_partialTraceRight,
    S.partialTrace_R, smul_mul_assoc, map_smul, one_mul, smul_eq_mul, Units.val_mul]

/-- The trace of `R⁻¹ ∘ (μ ⊗ μ)` on `V ⊗ V` is `a⁻¹ b Tr μ`. -/
theorem trace_R_symm_mul_map (S : EnhancedYangBaxterOperator K V) :
    LinearMap.trace K (V ⊗[K] V)
        (S.R.symm.toLinearMap * TensorProduct.map S.μ.toLinearMap S.μ.toLinearMap) =
      (S.a : K)⁻¹ * (S.b : K) * LinearMap.trace K V S.μ.toLinearMap := by
  have h : S.R.symm.toLinearMap * TensorProduct.map S.μ.toLinearMap S.μ.toLinearMap =
      (S.R.symm.toLinearMap * LinearMap.lTensor V S.μ.toLinearMap) *
        LinearMap.rTensor V S.μ.toLinearMap := by
    ext x y
    simp
  rw [h, ← trace_partialTrace, partialTrace_eq_partialTraceRight,
    YangBaxter.partialTraceRight_mul_rTensor, ← partialTrace_eq_partialTraceRight,
    S.partialTrace_R_symm, smul_mul_assoc, map_smul, one_mul, smul_eq_mul, Units.val_mul,
    Units.val_inv_eq_inv_val]

/-- If the `R`-matrix of an enhanced Yang–Baxter operator is the flip, its enhancement is the
scalar `a b`: the partial trace of `flip ∘ (id ⊗ μ)` is `μ`. So the flip with a map `μ` that is not
a scalar is no enhanced Yang–Baxter operator. -/
theorem μ_eq_smul_of_R_eq_comm (S : EnhancedYangBaxterOperator K V)
    (h : S.R = TensorProduct.comm K V V) :
    S.μ.toLinearMap = ((S.a * S.b : Kˣ) : K) • LinearMap.id := by
  have h1 := S.partialTrace_R
  have h2 : S.R.toLinearMap * LinearMap.lTensor V S.μ.toLinearMap =
      LinearMap.rTensor V S.μ.toLinearMap * (TensorProduct.comm K V V).toLinearMap := by
    rw [h]
    ext x y
    simp
  rw [h2, partialTrace_eq_partialTraceRight, YangBaxter.partialTraceRight_rTensor_mul,
    YangBaxter.partialTraceRight_comm, Module.End.mul_eq_comp, LinearMap.comp_id] at h1
  exact h1

/-- The scalars of an enhanced Yang–Baxter operator are determined by `R` and
`μ` up to a common sign: two enhanced Yang–Baxter operators with the same `R`-matrix and the same
enhancement have scalars `(a', b') = (a, b)` or `(a', b') = (-a, -b)`. -/
theorem scalars_eq_or_eq_neg (S S' : EnhancedYangBaxterOperator K V)
    (hR : S'.R = S.R) (hμ : S'.μ = S.μ) :
    ((S'.a : K) = S.a ∧ (S'.b : K) = S.b) ∨ ((S'.a : K) = -S.a ∧ (S'.b : K) = -S.b) := by
  have := S.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have ha : (S.a : K) ≠ 0 := S.a.ne_zero
  have ha' : (S'.a : K) ≠ 0 := S'.a.ne_zero
  have hb : (S.b : K) ≠ 0 := S.b.ne_zero
  have h1 := S'.partialTrace_R
  have h2 := S'.partialTrace_R_symm
  rw [hR, hμ, S.partialTrace_R] at h1
  rw [hR, hμ, S.partialTrace_R_symm] at h2
  have e1 : (S.a : K) * (S.b : K) = (S'.a : K) * (S'.b : K) := by
    have := smul_left_injective K hx (congrArg (fun f : Module.End K V => f x) h1)
    simpa [Units.val_mul] using this
  have e2 : (S.a : K)⁻¹ * (S.b : K) = (S'.a : K)⁻¹ * (S'.b : K) := by
    have := smul_left_injective K hx (congrArg (fun f : Module.End K V => f x) h2)
    simpa [Units.val_mul] using this
  have h3 : (S'.b : K) ^ 2 = (S.b : K) ^ 2 := by
    calc (S'.b : K) ^ 2 = ((S'.a : K) * (S'.b : K)) * ((S'.a : K)⁻¹ * (S'.b : K)) := by
          field_simp
      _ = ((S.a : K) * (S.b : K)) * ((S.a : K)⁻¹ * (S.b : K)) := by rw [e1, e2]
      _ = (S.b : K) ^ 2 := by field_simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h3 with h | h
  · refine Or.inl ⟨?_, h⟩
    rw [h] at e1
    exact (mul_right_cancel₀ hb e1).symm
  · refine Or.inr ⟨?_, h⟩
    rw [h, mul_neg, ← neg_mul] at e1
    exact (neg_eq_iff_eq_neg.mpr (mul_right_cancel₀ hb e1)).symm

end Consequences

/-! ### The braid group representation -/

section BraidRepresentation

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The operator of the generator `σ i` is `R` acting on the tensor factors `i` and `i + 1`. -/
theorem braidRepresentation_σ (S : EnhancedYangBaxterOperator K V) (n : ℕ) (i : Fin (n - 1)) :
    (S.braidRepresentation n (Braid.BraidGroup.σ i)).toLinearMap =
      YangBaxter.adjacentSite K V n i S.R.toLinearMap := by
  rw [EnhancedYangBaxterOperator.braidRepresentation, MonoidHom.comp_apply,
    Braid.BraidGroup.lift_σ]
  rfl

/-- The operator of the inverse generator `σ i⁻¹` is `R⁻¹` acting on the tensor factors `i` and
`i + 1`. -/
theorem braidRepresentation_σ_inv (S : EnhancedYangBaxterOperator K V) (n : ℕ)
    (i : Fin (n - 1)) :
    (S.braidRepresentation n (Braid.BraidGroup.σ i)⁻¹).toLinearMap =
      YangBaxter.adjacentSite K V n i S.R.symm.toLinearMap := by
  rw [map_inv, EnhancedYangBaxterOperator.braidRepresentation, MonoidHom.comp_apply,
    Braid.BraidGroup.lift_σ]
  rfl

/-- The operator of the generator `σ i` on a pure tensor `v₀ ⊗ ⋯ ⊗ v_{n-1}`: apply `R` to
`v_i ⊗ v_{i+1}` and put the result back at the positions `i`, `i + 1`, the other entries being
kept. Here `ins` is the linear map `V ⊗ V → V^{⊗n}` that replaces the entries `i`, `i + 1` of the
pure tensor. -/
theorem braidRepresentation_σ_tprod (S : EnhancedYangBaxterOperator K V) (n : ℕ)
    (i : Fin (n - 1)) (v : Fin n → V) (ins : V ⊗[K] V →ₗ[K] ⨂[K]^n V)
    (hins : ∀ x y : V, ins (x ⊗ₜ[K] y) = PiTensorProduct.tprod K
      (Function.update (Function.update v ⟨i.val, by omega⟩ x) ⟨i.val + 1, by omega⟩ y)) :
    S.braidRepresentation n (Braid.BraidGroup.σ i) (PiTensorProduct.tprod K v) =
      ins (S.R (v ⟨i.val, by omega⟩ ⊗ₜ[K] v ⟨i.val + 1, by omega⟩)) := by
  rw [YangBaxter.eq_insertTwo (by simp [Fin.ext_iff]) v ins hins]
  exact (congrArg (fun f : Module.End K (⨂[K]^n V) => f (PiTensorProduct.tprod K v))
    (braidRepresentation_σ S n i)).trans (YangBaxter.adjacentSite_tprod n i _ v)

/-- The operator of the inverse generator `σ i⁻¹` on a pure tensor: apply `R⁻¹` to
`v_i ⊗ v_{i+1}` and put the result back at the positions `i`, `i + 1`. -/
theorem braidRepresentation_σ_inv_tprod (S : EnhancedYangBaxterOperator K V) (n : ℕ)
    (i : Fin (n - 1)) (v : Fin n → V) (ins : V ⊗[K] V →ₗ[K] ⨂[K]^n V)
    (hins : ∀ x y : V, ins (x ⊗ₜ[K] y) = PiTensorProduct.tprod K
      (Function.update (Function.update v ⟨i.val, by omega⟩ x) ⟨i.val + 1, by omega⟩ y)) :
    S.braidRepresentation n (Braid.BraidGroup.σ i)⁻¹ (PiTensorProduct.tprod K v) =
      ins (S.R.symm (v ⟨i.val, by omega⟩ ⊗ₜ[K] v ⟨i.val + 1, by omega⟩)) := by
  rw [YangBaxter.eq_insertTwo (by simp [Fin.ext_iff]) v ins hins]
  exact (congrArg (fun f : Module.End K (⨂[K]^n V) => f (PiTensorProduct.tprod K v))
    (braidRepresentation_σ_inv S n i)).trans (YangBaxter.adjacentSite_tprod n i _ v)

/-- If `R` sends `v_i ⊗ v_{i+1}` to a pure tensor `x ⊗ y`, the operator of `σ i` sends
`v₀ ⊗ ⋯ ⊗ v_{n-1}` to the pure tensor with `x`, `y` at the positions `i`, `i + 1` and the other
entries unchanged. -/
theorem braidRepresentation_σ_tprod_of_tmul (S : EnhancedYangBaxterOperator K V) (n : ℕ)
    (i : Fin (n - 1)) (v : Fin n → V) (x y : V)
    (h : S.R (v ⟨i.val, by omega⟩ ⊗ₜ[K] v ⟨i.val + 1, by omega⟩) = x ⊗ₜ[K] y) :
    S.braidRepresentation n (Braid.BraidGroup.σ i) (PiTensorProduct.tprod K v) =
      PiTensorProduct.tprod K
        (Function.update (Function.update v ⟨i.val, by omega⟩ x) ⟨i.val + 1, by omega⟩ y) := by
  rw [braidRepresentation_σ_tprod S n i v
    (YangBaxter.insertTwo K V (by simp [Fin.ext_iff]) v) (YangBaxter.insertTwo_tmul _ v), h,
    YangBaxter.insertTwo_tmul]

/-- On two strands the generator acts by `R`, through any identification `V ⊗ V ≃ V^{⊗2}` that
sends `x ⊗ y` to the pure tensor of `(x, y)`. -/
theorem braidRepresentation_two_σ (S : EnhancedYangBaxterOperator K V)
    (φ : V ⊗[K] V ≃ₗ[K] ⨂[K]^2 V)
    (hφ : ∀ x y : V, φ (x ⊗ₜ[K] y) = PiTensorProduct.tprod K ![x, y]) :
    (S.braidRepresentation 2 (Braid.BraidGroup.σ (n := 2) 0)).toLinearMap =
      φ.conj S.R.toLinearMap := by
  have h : φ = YangBaxter.pairEquiv K V :=
    LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun x y => by
      simp [hφ, YangBaxter.pairEquiv_tmul])
  rw [h, braidRepresentation_σ, YangBaxter.adjacentSite_two]

/-- On three strands the generators `σ₀` and `σ₁` act by `R ⊗ id` and by `id ⊗ R`, through any
identification `(V ⊗ V) ⊗ V ≃ V^{⊗3}` that sends `(x ⊗ y) ⊗ z` to the pure tensor of `(x, y, z)`;
the operator `id ⊗ R` of `V ⊗ (V ⊗ V)` is carried to `(V ⊗ V) ⊗ V` by the associativity
isomorphism. -/
theorem braidRepresentation_three_σ (S : EnhancedYangBaxterOperator K V)
    (φ : (V ⊗[K] V) ⊗[K] V ≃ₗ[K] ⨂[K]^3 V)
    (hφ : ∀ x y z : V, φ ((x ⊗ₜ[K] y) ⊗ₜ[K] z) = PiTensorProduct.tprod K ![x, y, z]) :
    (S.braidRepresentation 3 (Braid.BraidGroup.σ (n := 3) 0)).toLinearMap =
        φ.conj (LinearMap.rTensor V S.R.toLinearMap) ∧
      (S.braidRepresentation 3 (Braid.BraidGroup.σ (n := 3) 1)).toLinearMap =
        φ.conj ((TensorProduct.assoc K V V V).symm.conj
          (LinearMap.lTensor V S.R.toLinearMap)) := by
  have h : φ = YangBaxter.tripleEquiv K V :=
    LinearEquiv.toLinearMap_injective (TensorProduct.ext_threefold fun x y z => by
      simp [hφ, YangBaxter.tripleEquiv_tmul])
  rw [h, braidRepresentation_σ, braidRepresentation_σ, YangBaxter.adjacentSite_three_zero,
    YangBaxter.adjacentSite_three_one]
  exact ⟨rfl, rfl⟩

omit [FiniteDimensional K V] in
/-- The identifications of the two preceding tests exist. -/
theorem exists_pair_triple_equiv :
    (∃ φ : V ⊗[K] V ≃ₗ[K] ⨂[K]^2 V,
      ∀ x y : V, φ (x ⊗ₜ[K] y) = PiTensorProduct.tprod K ![x, y]) ∧
    ∃ φ : (V ⊗[K] V) ⊗[K] V ≃ₗ[K] ⨂[K]^3 V,
      ∀ x y z : V, φ ((x ⊗ₜ[K] y) ⊗ₜ[K] z) = PiTensorProduct.tprod K ![x, y, z] :=
  ⟨⟨YangBaxter.pairEquiv K V, YangBaxter.pairEquiv_tmul⟩,
    YangBaxter.tripleEquiv K V, YangBaxter.tripleEquiv_tmul⟩

/-- The operator of the three-strand braid `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`, whose closure is the figure-eight
knot, is `(R ⊗ id) (id ⊗ R⁻¹) (R ⊗ id) (id ⊗ R⁻¹)`: the maps of the four letters, composed in the
order of the word. -/
theorem braidRepresentation_figureEight (S : EnhancedYangBaxterOperator K V)
    (φ : (V ⊗[K] V) ⊗[K] V ≃ₗ[K] ⨂[K]^3 V)
    (hφ : ∀ x y z : V, φ ((x ⊗ₜ[K] y) ⊗ₜ[K] z) = PiTensorProduct.tprod K ![x, y, z]) :
    (S.braidRepresentation 3 (Braid.BraidGroup.σ (n := 3) 0 * (Braid.BraidGroup.σ (n := 3) 1)⁻¹ *
        Braid.BraidGroup.σ (n := 3) 0 * (Braid.BraidGroup.σ (n := 3) 1)⁻¹)).toLinearMap =
      φ.conj (LinearMap.rTensor V S.R.toLinearMap ∘ₗ
        (TensorProduct.assoc K V V V).symm.conj (LinearMap.lTensor V S.R.symm.toLinearMap) ∘ₗ
        LinearMap.rTensor V S.R.toLinearMap ∘ₗ
        (TensorProduct.assoc K V V V).symm.conj (LinearMap.lTensor V S.R.symm.toLinearMap)) := by
  have h : φ = YangBaxter.tripleEquiv K V :=
    LinearEquiv.toLinearMap_injective (TensorProduct.ext_threefold fun x y z => by
      simp [hφ, YangBaxter.tripleEquiv_tmul])
  have h1 : ∀ a b : ⨂[K]^3 V ≃ₗ[K] ⨂[K]^3 V,
      (a * b).toLinearMap = a.toLinearMap ∘ₗ b.toLinearMap := fun _ _ => rfl
  rw [h, map_mul, map_mul, map_mul, h1, h1, h1, braidRepresentation_σ, braidRepresentation_σ_inv,
    YangBaxter.adjacentSite_three_zero, YangBaxter.adjacentSite_three_one,
    ← LinearEquiv.conj_comp, ← LinearEquiv.conj_comp, ← LinearEquiv.conj_comp,
    LinearMap.comp_assoc, LinearMap.comp_assoc]
  rfl

/-- The operator of the braid of a word is the product, in the order of the word, of the
operators of its letters: the operator of `σ i` for a letter `(i, true)` and its inverse for a
letter `(i, false)`. -/
theorem braidRepresentation_mk (S : EnhancedYangBaxterOperator K V) (n : ℕ)
    (w : List (Fin (n - 1) × Bool)) :
    S.braidRepresentation n (Braid.BraidGroup.mk n (FreeGroup.mk w)) =
      (w.map fun p => if p.2 then S.braidRepresentation n (Braid.BraidGroup.σ p.1)
        else (S.braidRepresentation n (Braid.BraidGroup.σ p.1))⁻¹).prod := by
  induction w with
  | nil => exact map_one _
  | cons p w ih =>
    have hmk : FreeGroup.mk (p :: w) = FreeGroup.mk [p] * FreeGroup.mk w := rfl
    rw [hmk, map_mul, map_mul, ih, List.map_cons, List.prod_cons]
    congr 1
    obtain ⟨i, b⟩ := p
    cases b
    · exact map_inv (S.braidRepresentation n) (Braid.BraidGroup.σ i)
    · rfl

/-- The representation only depends on the `R`-matrix. -/
theorem braidRepresentation_eq_of_R_eq (S S' : EnhancedYangBaxterOperator K V) (h : S.R = S'.R)
    (n : ℕ) : S.braidRepresentation n = S'.braidRepresentation n := by
  refine Braid.BraidGroup.hom_ext fun i => LinearEquiv.toLinearMap_injective ?_
  rw [braidRepresentation_σ, braidRepresentation_σ, h]

end BraidRepresentation

section BraidRepresentationComplex

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]

/-- Over the complex numbers the representation is the representation
`YangBaxter.EnhancedYangBaxterOperator.braidRep` of the Yang–Baxter link invariants. -/
theorem braidRepresentation_eq_braidRep (S : EnhancedYangBaxterOperator ℂ V) (n : ℕ)
    (β : Braid.BraidGroup n) :
    (S.braidRepresentation n β).toLinearMap = ((complexEquiv S).braidRep n β).val :=
  rfl

end BraidRepresentationComplex

/-! ### The representations of the flip and of the operator of the Jones polynomial -/

section FlipRepresentation

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Nontrivial V]

/-- For the flip, the operator of the generator `σ i` exchanges the entries `i` and `i + 1` of a
pure tensor: the representation permutes the tensor factors. -/
theorem flipOperator_braidRepresentation_σ (n : ℕ) (i : Fin (n - 1)) (v : Fin n → V) :
    (flipOperator K V).braidRepresentation n (Braid.BraidGroup.σ i) (PiTensorProduct.tprod K v) =
      PiTensorProduct.tprod K
        (v ∘ Equiv.swap (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩) := by
  rw [braidRepresentation_σ_tprod_of_tmul (flipOperator K V) n i v _ _ rfl]
  congr 1
  funext j
  simp only [Function.comp_apply, Function.update_apply, Equiv.swap_apply_def]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; simp_all [Fin.ext_iff])

/-- For the flip, the square of every generator acts by the identity: the representation factors
through the symmetric group. -/
theorem flipOperator_braidRepresentation_σ_sq (n : ℕ) (i : Fin (n - 1)) :
    (flipOperator K V).braidRepresentation n (Braid.BraidGroup.σ i ^ 2) = 1 := by
  refine LinearEquiv.toLinearMap_injective (PiTensorProduct.ext (MultilinearMap.ext fun v => ?_))
  simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe]
  rw [map_pow, pow_two, LinearEquiv.mul_apply, flipOperator_braidRepresentation_σ,
    flipOperator_braidRepresentation_σ]
  change _ = PiTensorProduct.tprod K v
  congr 1
  funext j
  simp

end FlipRepresentation

section JonesRepresentation

/-- For the operator of the Jones polynomial, the square of the generator of `B₂` multiplies
`e₀ ⊗ e₀` by `t²`. -/
theorem jones_braidRepresentation_σ_sq (t : ℂˣ) :
    (jones t).braidRepresentation 2 (Braid.BraidGroup.σ (n := 2) 0 ^ 2)
        (PiTensorProduct.tprod ℂ ![Pi.single 0 1, Pi.single 0 1]) =
      (t : ℂ) ^ 2 • PiTensorProduct.tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 0 1] := by
  have hσ : ∀ x : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ),
      (jones t).braidRepresentation 2 (Braid.BraidGroup.σ (n := 2) 0)
          (YangBaxter.pairEquiv ℂ (Fin 2 → ℂ) x) =
        YangBaxter.pairEquiv ℂ (Fin 2 → ℂ) ((jones t).R x) := by
    intro x
    have h := congrArg
      (fun f : Module.End ℂ (⨂[ℂ]^2 (Fin 2 → ℂ)) => f (YangBaxter.pairEquiv ℂ (Fin 2 → ℂ) x))
      (braidRepresentation_two_σ (jones t) (YangBaxter.pairEquiv ℂ (Fin 2 → ℂ))
        YangBaxter.pairEquiv_tmul)
    simpa [LinearEquiv.conj_apply] using h
  rw [← YangBaxter.pairEquiv_tmul, map_pow, pow_two, LinearEquiv.mul_apply, hσ,
    (jones_R_basis t).1, map_smul, map_smul, hσ, (jones_R_basis t).1, map_smul, smul_smul,
    pow_two]

/-- For the operator of the Jones polynomial with `t² ≠ 1`, the square of the generator of `B₂`
does not act by the identity: unlike the representation of the flip, this one does not factor
through the symmetric group. -/
theorem jones_braidRepresentation_σ_sq_ne_one (t : ℂˣ) (ht : (t : ℂ) ^ 2 ≠ 1) :
    (jones t).braidRepresentation 2 (Braid.BraidGroup.σ (n := 2) 0 ^ 2) ≠ 1 := by
  intro h
  have h1 : PiTensorProduct.tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 0 1] =
      (t : ℂ) ^ 2 • PiTensorProduct.tprod ℂ ![(Pi.single 0 1 : Fin 2 → ℂ), Pi.single 0 1] := by
    have h2 := jones_braidRepresentation_σ_sq t
    rw [h] at h2
    exact h2
  rw [← YangBaxter.pairEquiv_tmul, ← map_smul] at h1
  have h2 := congrArg (fun z => YangBaxter.planeSqBasis.repr z (0, 0))
    ((YangBaxter.pairEquiv ℂ (Fin 2 → ℂ)).injective h1)
  simp only [map_smul, YangBaxter.planeSqBasis_repr_tmul, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] at h2
  exact ht h2.symm

end JonesRepresentation

/-! ### The braid word representation -/

section WordRepresentation

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- On the braid of a word `w` in the free group on the letters `σ_i`, the representation is the
braid word representation `QuantumGroup.braidWordHom` of the `R`-matrix, which
substitutes `id^{⊗i} ⊗ R ⊗ id^{⊗(n-i-2)}` for each letter: the two constructions of the operator
of `R` on two neighbouring factors agree, and the word representation of a Yang–Baxter operator
factors through the braid group. -/
theorem braidRepresentation_mk_eq_braidWordHom (S : EnhancedYangBaxterOperator K V)
    (n : ℕ) (w : FreeGroup (Fin (n - 1))) :
    S.braidRepresentation n (Braid.BraidGroup.mk n w) =
      QuantumGroup.braidWordHom S.R n w := by
  have h : (S.braidRepresentation n).comp (Braid.BraidGroup.mk n) =
      QuantumGroup.braidWordHom S.R n := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    rw [MonoidHom.comp_apply, Braid.BraidGroup.mk_of]
    change _ = QuantumGroup.braidGeneratorAction S.R n i
    refine LinearEquiv.toLinearMap_injective
      (PiTensorProduct.ext (MultilinearMap.ext fun v => ?_))
    simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe]
    rw [TuraevBraid.braidGeneratorAction_tprod]
    exact braidRepresentation_σ_tprod S n i v (TuraevBraid.insertPair n i v)
      (TuraevBraid.insertPair_tmul n i v)
  exact DFunLike.congr_fun h w

end WordRepresentation

end EnhancedYangBaxterSanity
