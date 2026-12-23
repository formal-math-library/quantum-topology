import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsuki
import Mathlib.LinearAlgebra.TensorProduct.Matrix

namespace AkutsuDeguchiOhtsukiAgreement

open TensorProduct Module

section PartialTrace

variable {K : Type*} [Field K]

/-- The partial trace of `f ⊗ g` is `tr(g) · f`. -/
theorem partialTrace_map {A V : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : Module.End K A)
    (g : Module.End K V) :
    LinearMap.partialTrace K A V (TensorProduct.map f g) = LinearMap.trace K V g • f := by
  have h : (homTensorHomEquiv K A V A V).symm (TensorProduct.map f g) = f ⊗ₜ g := by
    rw [LinearEquiv.symm_apply_eq, homTensorHomEquiv_apply, homTensorHomMap_apply]
  simp [LinearMap.partialTrace, h]

/-- One step of the operator trace keeps the trace: the trace of the partial trace over the last
factor is the trace. -/
theorem trace_partialTrace {A V : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : Module.End K (A ⊗[K] V)) :
    LinearMap.trace K A (LinearMap.partialTrace K A V f) = LinearMap.trace K (A ⊗[K] V) f := by
  obtain ⟨x, rfl⟩ := (homTensorHomEquiv K A V A V).surjective f
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul g h =>
    rw [homTensorHomEquiv_apply, homTensorHomMap_apply, partialTrace_map, map_smul,
      LinearMap.trace_tensorProduct', smul_eq_mul, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- In bases of `A` and `V`, the matrix entry `(i, i')` of the partial trace of `f` is the sum over
`j` of the entries `((i, j), (i', j))` of `f`: the sum over the repeated last index. -/
theorem toMatrix_partialTrace {A V : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (bA : Basis ι K A) (bV : Basis κ K V)
    (f : Module.End K (A ⊗[K] V)) (i i' : ι) :
    LinearMap.toMatrix bA bA (LinearMap.partialTrace K A V f) i i' =
      ∑ j, LinearMap.toMatrix (bA.tensorProduct bV) (bA.tensorProduct bV) f (i, j) (i', j) := by
  obtain ⟨x, rfl⟩ := (homTensorHomEquiv K A V A V).surjective f
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, Matrix.zero_apply, Finset.sum_const_zero]
  | tmul g h =>
    rw [homTensorHomEquiv_apply, homTensorHomMap_apply, partialTrace_map,
      TensorProduct.toMatrix_map, LinearMap.trace_eq_matrix_trace K bV, map_smul,
      Matrix.smul_apply, Matrix.trace, smul_eq_mul, Finset.sum_mul]
    simp only [Matrix.kroneckerMap_apply, Matrix.diag_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  | add x y hx hy => simp only [map_add, Matrix.add_apply, hx, hy, Finset.sum_add_distrib]

/-- Conjugating by a linear equivalence that carries one basis onto another (reindexed by `σ`)
moves the matrix entries along `σ`. -/
theorem toMatrix_symm_conj {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (β : Basis ι K M) (β' : Basis κ K N) (e : M ≃ₗ[K] N) (σ : ι ≃ κ)
    (he : ∀ x, e (β x) = β' (σ x)) (f : Module.End K N) (x y : ι) :
    LinearMap.toMatrix β β (e.symm.conj f) x y = LinearMap.toMatrix β' β' f (σ x) (σ y) := by
  have hb : β.map e = β'.reindex σ.symm := Basis.eq_of_apply_eq fun x => by
    rw [Basis.map_apply, he, Basis.reindex_apply, Equiv.symm_symm]
  have hr : ∀ v, β.repr (e.symm v) x = β'.repr v (σ x) := fun v => by
    have := congrArg (fun b : Basis ι K N => b.repr v x) hb
    simpa [Basis.map_repr, Basis.repr_reindex_apply] using this
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_symm, he, hr]

end PartialTrace

section TensorPower

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product basis `v_{j_1} ⊗ ⋯ ⊗ v_{j_k}` of `V^{⊗k}` built from a basis `v` of `V`. -/
noncomputable abbrev tensorPowerBasis (b : Basis ι K V) (k : ℕ) :
    Basis (Fin k → ι) K (⨂[K]^k V) :=
  Basis.piTensorProduct fun _ => b

/-- The printed operator trace `Sp_{k+1}` in coordinates: the matrix `M` of an endomorphism of
`V^{⊗(k+1)}` goes to the matrix whose entry `(r, c)` is `∑_j M (r, j) (c, j)`, the sum over the
repeated last index.
The source defines the trace by a formula on basis tensors that contracts the last tensor
factor against the dual basis.
The printed output ends in a stray `⊗ v_j`, against the stated target `End(C^{⊗(k-1)})`; the
form here drops it.
See more: Murakami–Murakami, The colored Jones polynomials and the simplicial volume of a knot, §1,
unnumbered. -/
def printedOperatorTrace (k : ℕ) (M : Matrix (Fin (k + 1) → ι) (Fin (k + 1) → ι) K) :
    Matrix (Fin k → ι) (Fin k → ι) K :=
  fun r c => ∑ j, M (Fin.snoc r j) (Fin.snoc c j)

omit [FiniteDimensional K V] [Fintype ι] [DecidableEq ι] in
/-- The equivalence `V^{⊗k} ⊗ V ≃ V^{⊗(k+1)}` through which `TensorPower.partialTrace` is
defined sends `v_r ⊗ v_j` to `v_{(r, j)}`. -/
theorem tensorPowerEquiv_basis (b : Basis ι K V) (k : ℕ) (r : Fin k → ι) (j : ι) :
    (TensorProduct.congr (LinearEquiv.refl K _)
      (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).symm ≪≫ₗ
        TensorPower.mulEquiv) ((tensorPowerBasis b k).tensorProduct b (r, j)) =
      tensorPowerBasis b (k + 1) (Fin.snoc r j) := by
  rw [Basis.tensorProduct_apply, Basis.piTensorProduct_apply, Basis.piTensorProduct_apply,
    LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    PiTensorProduct.subsingletonEquiv_symm_apply', ← TensorPower.gMul_def,
    TensorPower.tprod_mul_tprod, Fin.append_right_eq_snoc]
  congr 1
  exact (Fin.comp_snoc b r j).symm

/-- In the product basis, the matrix of `TensorPower.partialTrace k f` is the printed operator
trace `Sp_{k+1}` of the matrix of `f`: its entry `(r, c)` is `∑_j f^{(r, j)}_{(c, j)}`. -/
theorem toMatrix_tensorPowerPartialTrace (b : Basis ι K V) (k : ℕ)
    (f : Module.End K (⨂[K]^(k + 1) V)) :
    LinearMap.toMatrix (tensorPowerBasis b k) (tensorPowerBasis b k)
        (TensorPower.partialTrace k f) =
      printedOperatorTrace k
        (LinearMap.toMatrix (tensorPowerBasis b (k + 1)) (tensorPowerBasis b (k + 1)) f) := by
  ext r c
  show LinearMap.toMatrix _ _ (LinearMap.partialTrace K _ V (LinearEquiv.conj _ f)) r c = _
  rw [toMatrix_partialTrace (tensorPowerBasis b k) b]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact toMatrix_symm_conj _ _ _ ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => ι))
    (fun x => tensorPowerEquiv_basis b k x.1 x.2) f (r, j) (c, j)

/-- The printed `Sp_2 Sp_3 ⋯ Sp_n` (`n = m + 1`) in coordinates: the matrix `M` of an endomorphism
of `V^{⊗(m+1)}` goes to the matrix on `V` whose entry `(i, i')` is
`∑_{j_2, …, j_n} M (i, j_2, …, j_n) (i', j_2, …, j_n)`, the sum over the repeated indices
`2, …, n`. This is the source's operator trace, written out in index form.
See more: Murakami–Murakami, The colored Jones polynomials and the simplicial volume of a knot, §1,
unnumbered. -/
def printedOperatorTraceToOne (m : ℕ) (M : Matrix (Fin (m + 1) → ι) (Fin (m + 1) → ι) K) :
    Matrix ι ι K :=
  fun i i' => ∑ j : Fin m → ι,
    M (Fin.cons i j : Fin (m + 1) → ι) (Fin.cons i' j : Fin (m + 1) → ι)

omit [DecidableEq ι] in
/-- Summing over the last index and then over the first `m` is summing over all `m + 1`. -/
theorem sum_sum_snoc {M : Type*} [AddCommMonoid M] (m : ℕ) (F : (Fin (m + 1) → ι) → M) :
    ∑ j : Fin m → ι, ∑ x : ι, F (Fin.snoc j x) = ∑ j, F j := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type',
    ← (Fin.snocEquiv fun _ : Fin (m + 1) => ι).sum_comp]
  rfl

/-- In the product basis of `V^{⊗1}`, the matrix entry `(r, c)` of `partialTraceToOne m f` is the
sum of the entries of `f` over the repeated indices `2, …, m + 1`. -/
theorem toMatrix_partialTraceToOne_apply (b : Basis ι K V) (m : ℕ)
    (f : Module.End K (⨂[K]^(m + 1) V)) (r c : Fin 1 → ι) :
    LinearMap.toMatrix (tensorPowerBasis b 1) (tensorPowerBasis b 1)
        (TensorPower.partialTraceToOne m f) r c =
      ∑ j : Fin m → ι, LinearMap.toMatrix (tensorPowerBasis b (m + 1))
        (tensorPowerBasis b (m + 1)) f (Fin.cons (r 0) j : Fin (m + 1) → ι)
          (Fin.cons (c 0) j : Fin (m + 1) → ι) := by
  induction m with
  | zero =>
    have h : ∀ (s : Fin 1 → ι) (j : Fin 0 → ι), (Fin.cons (s 0) j : Fin 1 → ι) = s :=
      fun s j => funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl
    simp only [Fintype.sum_unique, h]
    rfl
  | succ m ih =>
    show LinearMap.toMatrix _ _ (TensorPower.partialTraceToOne m
      (TensorPower.partialTrace (m + 1) f)) r c = _
    rw [ih, toMatrix_tensorPowerPartialTrace]
    simp only [printedOperatorTrace, ← Fin.cons_snoc_eq_snoc_cons]
    exact sum_sum_snoc m fun j => LinearMap.toMatrix (tensorPowerBasis b (m + 2))
      (tensorPowerBasis b (m + 2)) f (Fin.cons (r 0) j : Fin (m + 2) → ι)
        (Fin.cons (c 0) j : Fin (m + 2) → ι)

omit [FiniteDimensional K V] [Fintype ι] [DecidableEq ι] in
/-- The identification `V^{⊗1} ≅ V` sends `v_{(i)}` to `v_i`. -/
theorem subsingletonEquiv_symm_basis (b : Basis ι K V) (i : ι) :
    (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).symm (b i) =
      tensorPowerBasis b 1 (Equiv.funUnique (Fin 1) ι |>.symm i) := by
  rw [PiTensorProduct.subsingletonEquiv_symm_apply', Basis.piTensorProduct_apply]
  rfl

/-- In a basis `v` of `V`, the matrix entry `(i, i')` of `partialTraceToOne m f`, carried to
`End V` by `(subsingletonEquiv 0).conj`, is `∑_{j_2, …, j_n} f^{i, j_2, …, j_n}_{i', j_2, …, j_n}`
(`n = m + 1`): the matrix is the printed `Sp_2 ⋯ Sp_n` of the matrix of `f`. -/
theorem toMatrix_partialTraceToOne (b : Basis ι K V) (m : ℕ)
    (f : Module.End K (⨂[K]^(m + 1) V)) :
    LinearMap.toMatrix b b ((PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).conj
        (TensorPower.partialTraceToOne m f)) =
      printedOperatorTraceToOne m
        (LinearMap.toMatrix (tensorPowerBasis b (m + 1)) (tensorPowerBasis b (m + 1)) f) := by
  ext i i'
  have h := toMatrix_symm_conj b (tensorPowerBasis b 1)
    (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).symm
    (Equiv.funUnique (Fin 1) ι).symm (subsingletonEquiv_symm_basis b)
    (TensorPower.partialTraceToOne m f) i i'
  rw [LinearEquiv.symm_symm] at h
  rw [h, toMatrix_partialTraceToOne_apply]
  rfl

/-- The trace of `TensorPower.partialTrace k f` is the trace of `f`. -/
theorem trace_tensorPowerPartialTrace (k : ℕ) (f : Module.End K (⨂[K]^(k + 1) V)) :
    LinearMap.trace K _ (TensorPower.partialTrace k f) = LinearMap.trace K _ f := by
  simp [TensorPower.partialTrace, trace_partialTrace, LinearMap.trace_conj']

/-- The trace of `partialTraceToOne m f` (in `End(V^{⊗1})`) is the trace of `f`. -/
theorem trace_partialTraceToOne (m : ℕ) (f : Module.End K (⨂[K]^(m + 1) V)) :
    LinearMap.trace K _ (TensorPower.partialTraceToOne m f) = LinearMap.trace K _ f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show LinearMap.trace K _ (TensorPower.partialTraceToOne m
      (TensorPower.partialTrace (m + 1) f)) = _
    rw [ih, trace_tensorPowerPartialTrace]

/-- The trace of `partialTraceToOne m f`, carried to `End V` by `(subsingletonEquiv 0).conj`, is
the trace of `f`. -/
theorem trace_conj_partialTraceToOne (m : ℕ) (f : Module.End K (⨂[K]^(m + 1) V)) :
    LinearMap.trace K V ((PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).conj
      (TensorPower.partialTraceToOne m f)) = LinearMap.trace K _ f := by
  rw [LinearMap.trace_conj', trace_partialTraceToOne]

/-- The printed `Sp_1 Sp_2 ⋯ Sp_n : End(V^{⊗n}) → End(V^{⊗0})`, the operator trace taken `n`
times, `Sp_n` first. It is defined by recursion on `n`, composing with one partial trace at a
time.
See more: Murakami–Murakami, The colored Jones polynomials and the simplicial volume of a knot, §1,
unnumbered. -/
noncomputable def printedFullOperatorTrace :
    (n : ℕ) → Module.End K (⨂[K]^n V) →ₗ[K] Module.End K (⨂[K]^0 V)
  | 0 => LinearMap.id
  | n + 1 => printedFullOperatorTrace n ∘ₗ TensorPower.partialTrace n

/-- The identification `End(V^{⊗0}) ≅ K`: `g ↦ (ε ∘ g ∘ ε⁻¹)(1)`, `ε : V^{⊗0} ≃ K`. -/
noncomputable def scalarOfEndZero (g : Module.End K (⨂[K]^0 V)) : K :=
  (PiTensorProduct.isEmptyEquiv (R := K) (s := fun _ : Fin 0 => V) (Fin 0)).conj g 1

omit [FiniteDimensional K V] in
/-- On a space `M ≃ K`, every endomorphism `g` is `(e ∘ g ∘ e⁻¹)(1)` times the identity. -/
theorem eq_conj_one_smul_one {M : Type*} [AddCommGroup M] [Module K M] (e : M ≃ₗ[K] K)
    (g : Module.End K M) : g = e.conj g 1 • 1 := by
  refine LinearMap.ext fun x => e.injective ?_
  have h1 : e (g x) = e.conj g (e x) := by
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  have h2 : e.conj g (e x) = e x * e.conj g 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [h1, h2, LinearMap.smul_apply, Module.End.one_apply, map_smul, smul_eq_mul, mul_comm]

omit [FiniteDimensional K V] in
/-- Every endomorphism `g` of `V^{⊗0}` is the scalar `scalarOfEndZero g` times the identity. -/
theorem eq_scalarOfEndZero_smul_one (g : Module.End K (⨂[K]^0 V)) :
    g = scalarOfEndZero g • 1 :=
  eq_conj_one_smul_one _ g

omit [FiniteDimensional K V] in
/-- The scalar `c · id` of `End(V^{⊗0})` is read back as `c`. -/
theorem scalarOfEndZero_smul_one (c : K) :
    scalarOfEndZero (c • (1 : Module.End K (⨂[K]^0 V))) = c := by
  simp [scalarOfEndZero, LinearEquiv.conj_apply_apply]

/-- On `V^{⊗0}`, which is one-dimensional, the trace is the scalar `scalarOfEndZero`. -/
theorem trace_eq_scalarOfEndZero (g : Module.End K (⨂[K]^0 V)) :
    LinearMap.trace K _ g = scalarOfEndZero g := by
  calc LinearMap.trace K _ g = LinearMap.trace K _ (scalarOfEndZero g • 1) :=
        congrArg _ (eq_scalarOfEndZero_smul_one g)
    _ = scalarOfEndZero g := by
      rw [map_smul, LinearMap.trace_one,
        (PiTensorProduct.isEmptyEquiv (R := K) (s := fun _ : Fin 0 => V) (Fin 0)).finrank_eq,
        Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

/-- The operator trace taken `n` times, `Sp_1 ⋯ Sp_n f`, is `tr(f) · id` in `End(V^{⊗0})`. -/
theorem printedFullOperatorTrace_eq (n : ℕ) (f : Module.End K (⨂[K]^n V)) :
    printedFullOperatorTrace n f = LinearMap.trace K _ f • 1 := by
  induction n with
  | zero =>
    rw [trace_eq_scalarOfEndZero]
    exact eq_scalarOfEndZero_smul_one f
  | succ n ih =>
    show printedFullOperatorTrace n (TensorPower.partialTrace n f) = _
    rw [ih, trace_tensorPowerPartialTrace]

/-- The trace of `V^{⊗n}` is the operator trace taken `n` times, read in `End(V^{⊗0}) ≅ K`. -/
theorem trace_eq_printedFullOperatorTrace (n : ℕ) (f : Module.End K (⨂[K]^n V)) :
    LinearMap.trace K _ f = scalarOfEndZero (printedFullOperatorTrace n f) := by
  rw [printedFullOperatorTrace_eq, scalarOfEndZero_smul_one]

end TensorPower

section Turaev

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Turaev's `T_S(ξ) = α^{-w(ξ)} β^{-n} Sp_1 Sp_2 ⋯ Sp_n(b_R(ξ) μ^{⊗n})` as printed: the operator
trace taken `n` times, read as a scalar through `End(V^{⊗0}) ≅ K`. The braid `ξ` is given by a
word `w`, and `w(ξ)` is its writhe.
See more: Murakami–Murakami, The colored Jones polynomials and the simplicial volume of a knot, §1,
unnumbered. -/
noncomputable def printedTuraevInvariant (S : EnhancedYangBaxterOperator K V) (n : ℕ)
    (w : List (Fin (n - 1) × Bool)) : K :=
  ((S.a ^ (-GeometricBraid.wordWrithe w) * S.b ^ (-(n : ℤ)) : Kˣ) : K) *
    scalarOfEndZero (printedFullOperatorTrace n
      ((QuantumGroup.braidWordHom S.R n (FreeGroup.mk w)).toLinearMap ∘ₗ
        PiTensorProduct.map fun _ => S.μ.toLinearMap))

/-- `turaevInvariant` is the printed `T_S(ξ)`: the full trace of `V^{⊗n}` is the operator trace
`Sp_1 ⋯ Sp_n` taken `n` times. -/
theorem turaevInvariant_eq_printed (S : EnhancedYangBaxterOperator K V) (n : ℕ)
    (w : List (Fin (n - 1) × Bool)) :
    S.turaevInvariant n w = printedTuraevInvariant S n w := by
  rw [EnhancedYangBaxterOperator.turaevInvariant, printedTuraevInvariant,
    trace_eq_printedFullOperatorTrace]

end Turaev

end AkutsuDeguchiOhtsukiAgreement
