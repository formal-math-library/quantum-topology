import Canon.Published3.Hecke.QuantumTrace
import Canon.Lemmas.Hopf.FDRepPartialTrace
import Canon.Lemmas.Links3.Hecke.JimboRMatrix
import Canon.Lemmas.Links3.Hecke.QuantumTrace
import Canon.Hecke.BraidHom
import Canon.Hecke.IsOcneanuTrace
import Canon.Lemmas.BMW.MarkovTrace
import Canon.Lemmas.Hecke.IsOcneanuTrace
import Canon.Lemmas.Hecke.SkeinDescent
import Canon.Lemmas.YangBaxter.PartialTraceBasis
import Canon.Lemmas.YangBaxter.Values
import Canon.LinearAlgebra.TensorPowerSite.Sanity
import Canon.Published.Hecke.TensorSpace
import Canon.QuantumGroup.GlVector
import Canon.YangBaxter.Invariant.Sanity
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Tests of the quantum trace

* The quantum trace over `V` of `x ⊗ y` is `Tr (y μ) x`.  For representations of a Hopf algebra with
  a pivotal element, which acts by `μ`, it takes morphisms to morphisms.  For `U = V = k^N` it takes
  the R-matrix to a scalar, the ribbon element;
* The enhancement commutes with the R-matrix and with the action of the Hecke algebra, its partial
  trace against the R-matrix is a scalar, its trace is the quantum dimension of `V`, and it is not a
  scalar;
* the quantum traces of the action of the Hecke algebras on the tensor powers of `V` are multiples
  of the Ocneanu trace with parameter `q^N / d`, where `d` is the quantum dimension; a value for
  `N = 2`;
* over the complex numbers the R-matrix and `μ` are an enhanced Yang–Baxter operator, and the
  quantum traces give its invariant of braids.
-/

namespace Published3

open scoped TensorProduct

open HeckeAlgebraB QuantumGroup TensorPower.AdjacentOperatorSanity

section QuantumTrace

/-- Value. The quantum trace of a tensor product of two endomorphisms. -/
theorem quantumTrace_map {k : Type*} [CommRing k] {U V : Type*} [AddCommGroup U] [Module k U]
    [Module.Free k U] [Module.Finite k U] [AddCommGroup V] [Module k V] [Module.Free k V]
    [Module.Finite k V] (μ y : Module.End k V) (x : Module.End k U) :
    quantumTrace U V μ (TensorProduct.map x y) = LinearMap.trace k V (y * μ) • x := by
  have h : TensorProduct.map x y * μ.lTensor U = TensorProduct.map x (y * μ) :=
    TensorProduct.ext' fun _ _ => rfl
  exact (congrArg _ h).trans (YangBaxter.partialTraceRight_map _ _)

open CategoryTheory MonoidalCategory in
/-- Property. Let `g` be a pivotal element of a Hopf algebra, such as the element `K_{2ρ}` of a
quantum group. The quantum trace of a morphism of representations is a morphism again. -/
theorem exists_hom_eq_quantumTrace {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {g : A}
    (hg : Hopf.IsPivotalElem k g) {U V : Hopf.FDRep k A} (f : U ⊗ V ⟶ U ⊗ V) :
    ∃ h : U ⟶ U, h.1 = quantumTrace U.V V.V (V.ρ g) f.1 := by
  have h : quantumTrace U.V V.V (V.ρ g) f.1 =
      YangBaxter.partialTraceRight k U.V V.V ((V.ρ g).lTensor U.V * f.1) :=
    (YangBaxter.partialTraceRight_lTensor_mul_comm _ _).symm
  refine ⟨Hopf.FDRep.partialTrace hg f, LinearMap.ext fun u => ?_⟩
  rw [h, Hopf.FDRep.partialTrace_val_apply hg f (Module.finBasis k V.V),
    YangBaxter.partialTraceRight_apply_eq_sum (Module.finBasis k V.V)]
  simp only [LinearMap.lTensor_comp, Module.End.mul_apply, LinearMap.comp_apply]

end QuantumTrace

section Ring

variable {k : Type*} [CommRing k] (q : kˣ) (N : ℕ)

/-- Value. The enhancement on a basis vector. -/
theorem vectorEnhancement_basis (a : Fin N) :
    vectorEnhancement q N (Pi.basisFun k (Fin N) a) =
      ((q ^ ((N : ℤ) - 1 - 2 * a) : kˣ) : k) • Pi.basisFun k (Fin N) a := by
  rw [vectorEnhancement, Matrix.toLin'_apply]
  ext b
  rcases eq_or_ne b a with rfl | h
  · simp [Matrix.mulVec_diagonal]
  · simp [Matrix.mulVec_diagonal, h]

/-- Non-example. Unless `q² = 1`, the enhancement for `N = 2` is not a scalar. -/
theorem vectorEnhancement_two_ne_smul (hq : q ^ 2 ≠ 1) (c : k) :
    vectorEnhancement q 2 ≠ c • LinearMap.id := by
  intro h
  have h0 := congrFun (LinearMap.congr_fun h (Pi.basisFun k (Fin 2) 0)) 0
  have h1 := congrFun (LinearMap.congr_fun h (Pi.basisFun k (Fin 2) 1)) 1
  rw [vectorEnhancement_basis] at h0 h1
  simp only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, Pi.basisFun_apply,
    Pi.single_eq_same, smul_eq_mul, mul_one] at h0 h1
  have h2 := Units.ext (h0.trans h1.symm)
  rw [← mul_inv_eq_one, ← zpow_neg, ← zpow_add] at h2
  apply hq
  simpa using h2

/-- Property. The enhancement in both factors commutes with Jimbo's R-matrix. -/
theorem jimboRMatrix_comp_map_vectorEnhancement :
    jimboRMatrix q N ∘ₗ TensorProduct.map (vectorEnhancement q N) (vectorEnhancement q N) =
      TensorProduct.map (vectorEnhancement q N) (vectorEnhancement q N) ∘ₗ jimboRMatrix q N := by
  refine ((Pi.basisFun k (Fin N)).tensorProduct (Pi.basisFun k (Fin N))).ext ?_
  rintro ⟨a, b⟩
  simp only [Module.Basis.tensorProduct_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    vectorEnhancement_basis, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul]
  rcases lt_trichotomy a b with h | rfl | h
  · simp only [JimboRMatrix.apply_of_lt q h, TensorProduct.map_tmul, vectorEnhancement_basis,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
    module
  · simp only [JimboRMatrix.apply_self, map_smul, TensorProduct.map_tmul, vectorEnhancement_basis,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
    module
  · simp only [JimboRMatrix.apply_of_gt q h, map_add, map_smul, TensorProduct.map_tmul,
      vectorEnhancement_basis, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
    module

/-- The sum `q q^(N - 1 - 2a) + ∑ (q - q⁻¹) q^(N - 1 - 2j)` over `j < a` is `q^N`. -/
theorem weight_add_sum_weight (a : Fin N) :
    (q : k) * ((q ^ ((N : ℤ) - 1 - 2 * a) : kˣ) : k) +
      ∑ j : Fin N, (if j < a then
        ((q : k) - ((q⁻¹ : kˣ) : k)) * ((q ^ ((N : ℤ) - 1 - 2 * j) : kˣ) : k) else 0) =
      ((q ^ N : kˣ) : k) := by
  let h : ℕ → k := fun j => ((q ^ ((N : ℤ) - 2 * j) : kˣ) : k)
  have h1 : ∀ j : ℕ, (q : k) * ((q ^ ((N : ℤ) - 1 - 2 * j) : kˣ) : k) = h j := fun j => by
    rw [← Units.val_mul, ← zpow_one_add, show 1 + ((N : ℤ) - 1 - 2 * j) = N - 2 * j by ring]
  have h2 : ∀ j : ℕ, ((q⁻¹ : kˣ) : k) * ((q ^ ((N : ℤ) - 1 - 2 * j) : kˣ) : k) = h (j + 1) :=
    fun j => by
    rw [← Units.val_mul, ← zpow_neg_one, ← zpow_add,
      show -1 + ((N : ℤ) - 1 - 2 * j) = N - 2 * (j + 1 : ℕ) by push_cast; ring]
  have h3 : ∑ j : Fin N, (if j < a then
        ((q : k) - ((q⁻¹ : kˣ) : k)) * ((q ^ ((N : ℤ) - 1 - 2 * j) : kˣ) : k) else 0) =
      ∑ j ∈ Finset.range a, (h j - h (j + 1)) := by
    simp only [sub_mul, h1, h2]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ => (j : ℕ)) (fun j hj => ?_) (fun i _ j _ hij => Fin.ext hij)
      (fun j hj => ?_) (fun j _ => rfl)
    · exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
    · have hj' := Finset.mem_range.1 hj
      exact ⟨⟨j, hj'.trans a.isLt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj'⟩, rfl⟩
  rw [h1, h3, Finset.sum_range_sub', add_sub_cancel]
  simp [h]

/-- Property. The partial trace over the second factor of the R-matrix after the enhancement of
that factor is the scalar `q^N`. -/
theorem partialTraceRight_jimboRMatrix :
    YangBaxter.partialTraceRight k (Fin N → k) (Fin N → k)
        (jimboRMatrix q N ∘ₗ (vectorEnhancement q N).lTensor (Fin N → k)) =
      ((q ^ N : kˣ) : k) • LinearMap.id := by
  refine (Pi.basisFun k (Fin N)).ext fun a => ?_
  rw [YangBaxter.partialTraceRight_apply_eq_sum (Pi.basisFun k (Fin N)), LinearMap.smul_apply,
    LinearMap.id_apply, ← weight_add_sum_weight q N a, add_smul, Finset.sum_smul]
  have h : ∀ j, TensorProduct.rid k (Fin N → k) (((Pi.basisFun k (Fin N)).coord j).lTensor
      (Fin N → k) ((jimboRMatrix q N ∘ₗ (vectorEnhancement q N).lTensor (Fin N → k))
        (Pi.basisFun k (Fin N) a ⊗ₜ[k] Pi.basisFun k (Fin N) j))) =
      (if j = a then (q : k) * ((q ^ ((N : ℤ) - 1 - 2 * a) : kˣ) : k) else 0) •
          Pi.basisFun k (Fin N) a +
        (if j < a then
          ((q : k) - ((q⁻¹ : kˣ) : k)) * ((q ^ ((N : ℤ) - 1 - 2 * j) : kˣ) : k) else 0) •
          Pi.basisFun k (Fin N) a := by
    intro j
    rw [LinearMap.comp_apply, LinearMap.lTensor_tmul, vectorEnhancement_basis,
      TensorProduct.tmul_smul, map_smul]
    rcases lt_trichotomy a j with h | rfl | h
    · rw [JimboRMatrix.apply_of_lt q h, if_neg h.ne', if_neg h.not_gt]
      simp [h.ne]
    · rw [JimboRMatrix.apply_self, if_pos rfl, if_neg (lt_irrefl _)]
      simp [smul_smul, mul_comm]
    · rw [JimboRMatrix.apply_of_gt q h, if_neg h.ne, if_pos h]
      simp [h.ne', smul_smul, mul_comm]
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib]
  simp

/-- Property. The quantum trace over the second factor of the R-matrix is the scalar `q^N`. -/
theorem quantumTrace_jimboRMatrix :
    quantumTrace (Fin N → k) (Fin N → k) (vectorEnhancement q N) (jimboRMatrix q N) =
      ((q ^ N : kˣ) : k) • LinearMap.id :=
  partialTraceRight_jimboRMatrix q N

/-- Property. The trace of the enhancement is the quantum dimension `∑ q^(N - 1 - 2a)` of `V`. -/
theorem trace_vectorEnhancement :
    LinearMap.trace k (Fin N → k) (vectorEnhancement q N) =
      ∑ a : Fin N, ((q ^ ((N : ℤ) - 1 - 2 * a) : kˣ) : k) := by
  rw [vectorEnhancement, Matrix.trace_toLin'_eq, Matrix.trace_diagonal]

end Ring

section Field

variable {F : Type*} [Field F] (q : Fˣ) (N : ℕ)

/-- A generator of the Hecke algebra acts by Jimbo's R-matrix in neighbouring factors. -/
theorem tensorRep_T (n : ℕ) (i : Fin (n - 1)) :
    Published.Hecke.tensorRep q N n (T _ _ i) =
      TensorPower.adjacentOperator F (Fin N → F) n i (jimboRMatrix q N) := by
  rw [Published.Hecke.tensorRep, lift_T]

/-- Property. The action of the Hecke algebra commutes with the enhancement in every factor. -/
theorem tensorRep_mul_map (n : ℕ) (x : HeckeAlgebraB F ((q : F) - ((q⁻¹ : Fˣ) : F)) 1 n) :
    Published.Hecke.tensorRep q N n x * PiTensorProduct.map (fun _ => vectorEnhancement q N) =
      PiTensorProduct.map (fun _ => vectorEnhancement q N) * Published.Hecke.tensorRep q N n x := by
  induction x using HeckeAlgebraB.induction_on with
  | scalar r => rw [AlgHom.commutes, Algebra.commutes]
  | gen i =>
    rw [tensorRep_T]
    exact JimboRMatrix.adjacentOperator_commute_map i _ _
      (jimboRMatrix_comp_map_vectorEnhancement q N)
  | add x y hx hy => rw [map_add, add_mul, mul_add, hx, hy]
  | mul x y hx hy => rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

/-- Property. The trace of the action of the Hecke algebra after the enhancement is a trace. -/
theorem trace_tensorRep_mul_comm (n : ℕ)
    (x y : HeckeAlgebraB F ((q : F) - ((q⁻¹ : Fˣ) : F)) 1 n) :
    LinearMap.trace F _ (Published.Hecke.tensorRep q N n (x * y) *
        PiTensorProduct.map fun _ => vectorEnhancement q N) =
      LinearMap.trace F _ (Published.Hecke.tensorRep q N n (y * x) *
        PiTensorProduct.map fun _ => vectorEnhancement q N) := by
  rw [map_mul (Published.Hecke.tensorRep q N n), map_mul (Published.Hecke.tensorRep q N n),
    mul_assoc, LinearMap.trace_mul_comm, mul_assoc, ← tensorRep_mul_map, mul_assoc]

/-- Property. An element of the Hecke algebra on `n` strands acts on `n + 1` factors as before on
the first `n`, and trivially on the last. -/
theorem tensorRep_incl (n : ℕ) (x : HeckeAlgebraB F ((q : F) - ((q⁻¹ : Fˣ) : F)) 1 n) :
    Published.Hecke.tensorRep q N (n + 1) (incl _ _ (Nat.le_succ n) x) =
      (YangBaxter.joinLast F (Fin N → F) n).conj
        ((Published.Hecke.tensorRep q N n x).rTensor (Fin N → F)) := by
  induction x using HeckeAlgebraB.induction_on with
  | scalar r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, LinearMap.rTensor_smul, map_smul, Module.End.one_eq_id,
      Module.End.one_eq_id, LinearMap.rTensor_id, LinearEquiv.conj_id]
  | gen i =>
    rw [incl, lift_T, tensorRep_T, tensorRep_T, adjacentOperator_eq_adjacentSite,
      adjacentOperator_eq_adjacentSite, BMW.joinLast_conj_rTensor_adjacentSite]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, LinearMap.rTensor_add, map_add]
  | mul x y hx hy =>
    rw [map_mul, map_mul, hx, hy, map_mul, LinearMap.rTensor_mul, Module.End.mul_eq_comp,
      Module.End.mul_eq_comp, LinearEquiv.conj_comp]

/-- Value. The trace of the enhancement in `n` factors is the `n`-th power of the quantum
dimension. -/
theorem trace_map_vectorEnhancement (n : ℕ) :
    LinearMap.trace F (⨂[F]^n (Fin N → F))
        (PiTensorProduct.map fun _ => vectorEnhancement q N) =
      (∑ a : Fin N, ((q ^ ((N : ℤ) - 1 - 2 * a) : Fˣ) : F)) ^ n := by
  rw [← trace_vectorEnhancement, ← YangBaxter.trace_piTensorProduct_map]

/-- Property. A further strand multiplies the trace by the quantum dimension. -/
theorem trace_tensorRep_incl (n : ℕ) (x : HeckeAlgebraB F ((q : F) - ((q⁻¹ : Fˣ) : F)) 1 n) :
    LinearMap.trace F _ (Published.Hecke.tensorRep q N (n + 1) (incl _ _ (Nat.le_succ n) x) *
        PiTensorProduct.map fun _ => vectorEnhancement q N) =
      (∑ a : Fin N, ((q ^ ((N : ℤ) - 1 - 2 * a) : Fˣ) : F)) *
        LinearMap.trace F _ (Published.Hecke.tensorRep q N n x *
          PiTensorProduct.map fun _ => vectorEnhancement q N) := by
  rw [← trace_vectorEnhancement, mul_comm, tensorRep_incl]
  exact BMW.trace_conj_rTensor_mul_map n _ _

/-- Property. The last generator multiplies the trace by `q^N`. -/
theorem trace_tensorRep_incl_mul_T (n : ℕ)
    (x : HeckeAlgebraB F ((q : F) - ((q⁻¹ : Fˣ) : F)) 1 (n + 1)) :
    LinearMap.trace F _ (Published.Hecke.tensorRep q N (n + 2)
        (incl _ _ (Nat.le_succ (n + 1)) x * T _ _ (n := n + 2) (Fin.last n)) *
          PiTensorProduct.map fun _ => vectorEnhancement q N) =
      ((q ^ N : Fˣ) : F) * LinearMap.trace F _ (Published.Hecke.tensorRep q N (n + 1) x *
        PiTensorProduct.map fun _ => vectorEnhancement q N) := by
  rw [map_mul (Published.Hecke.tensorRep q N (n + 2)), tensorRep_incl, tensorRep_T,
    adjacentOperator_eq_adjacentSite]
  exact BMW.trace_conj_rTensor_mul_adjacentSite_mul_map n _ _ _ _
    (partialTraceRight_jimboRMatrix q N)

/-- Property. If the quantum dimension `d` is not zero, the quantum traces over the tensor powers of
`V` of the action of the Hecke algebras are `d^n` times the Ocneanu trace with parameter
`q^N / d`. -/
theorem exists_isOcneanuTrace (hd : ∑ a : Fin N, ((q ^ ((N : ℤ) - 1 - 2 * a) : Fˣ) : F) ≠ 0) :
    ∃ τ : ∀ n, HeckeAlgebraB F ((q : F) - ((q⁻¹ : Fˣ) : F)) 1 n →ₗ[F] F,
      IsOcneanuTrace ((q : F) - ((q⁻¹ : Fˣ) : F)) 1
        (((q ^ N : Fˣ) : F) / ∑ a : Fin N, ((q ^ ((N : ℤ) - 1 - 2 * a) : Fˣ) : F)) τ ∧
      ∀ n x, quantumTrace F (⨂[F]^n (Fin N → F))
          (PiTensorProduct.map fun _ => vectorEnhancement q N)
          ((Published.Hecke.tensorRep q N n x).lTensor F) =
        ((∑ a : Fin N, ((q ^ ((N : ℤ) - 1 - 2 * a) : Fˣ) : F)) ^ n * τ n x) • 1 := by
  obtain ⟨τ, hτ⟩ : ∃ τ : ∀ n, HeckeAlgebraB F ((q : F) - ((q⁻¹ : Fˣ) : F)) 1 n →ₗ[F] F,
      ∀ n x, τ n x = LinearMap.trace F _ (Published.Hecke.tensorRep q N n x *
        PiTensorProduct.map fun _ => vectorEnhancement q N) :=
    ⟨fun n => LinearMap.trace F _ ∘ₗ LinearMap.mulRight F
      (PiTensorProduct.map fun _ => vectorEnhancement q N) ∘ₗ
        (Published.Hecke.tensorRep q N n).toLinearMap, fun _ _ => rfl⟩
  have h₁ := trace_map_vectorEnhancement q N
  have h₂ : ∀ n x, _ = _ * _ := trace_tensorRep_incl q N
  have h₃ : ∀ n x, _ = _ * _ := trace_tensorRep_incl_mul_T q N
  simp only [← hτ] at h₂ h₃
  generalize ∑ a : Fin N, ((q ^ ((N : ℤ) - 1 - 2 * a) : Fˣ) : F) = d at hd h₁ h₂ ⊢
  refine ⟨fun n => (d ^ n)⁻¹ • τ n,
    IsOcneanuTrace.of_markov_right (fun n => ?_) (fun n x => ?_) (fun n x y => ?_) fun n x => ?_,
    fun n x => (quantumTrace_lTensor _ _).trans (congrArg (· • 1) ?_)⟩
  · rw [LinearMap.smul_apply, hτ, map_one, one_mul, h₁, smul_eq_mul,
      inv_mul_cancel₀ (pow_ne_zero _ hd)]
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, h₂, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, hτ, hτ, trace_tensorRep_mul_comm]
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, h₃, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  · rw [LinearMap.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero _ hd), hτ]

/-- Value. For `N = 2` and `q = 2` the quantum trace of the generator on two strands is `10`. -/
theorem quantumTrace_tensorRep_two_two :
    quantumTrace ℚ (⨂[ℚ]^2 (Fin 2 → ℚ))
        (PiTensorProduct.map fun _ => vectorEnhancement (Units.mk0 (2 : ℚ) two_ne_zero) 2)
        ((Published.Hecke.tensorRep (Units.mk0 (2 : ℚ) two_ne_zero) 2 2 (T _ _ 0)).lTensor ℚ) =
      (10 : ℚ) • 1 := by
  have h := trace_tensorRep_incl_mul_T (Units.mk0 (2 : ℚ) two_ne_zero) 2 0 1
  rw [map_one, one_mul, map_one, one_mul, trace_map_vectorEnhancement] at h
  refine (quantumTrace_lTensor _ _).trans (congrArg (· • 1) (h.trans ?_))
  rw [Fin.sum_univ_two]
  norm_num

end Field

section Complex

variable (q : ℂˣ) (N : ℕ)

/-- The difference `q - q⁻¹` times the quantum dimension is `q^N - q^(-N)`. -/
theorem sub_mul_sum_weight :
    ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) * ∑ a : Fin N, ((q ^ ((N : ℤ) - 1 - 2 * a) : ℂˣ) : ℂ) =
      ((q ^ N : ℂˣ) : ℂ) - ((q ^ N : ℂˣ) : ℂ)⁻¹ := by
  let h : ℕ → ℂ := fun j => ((q ^ ((N : ℤ) - 2 * j) : ℂˣ) : ℂ)
  have h1 : ∀ j : ℕ, ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) * ((q ^ ((N : ℤ) - 1 - 2 * j) : ℂˣ) : ℂ) =
      h j - h (j + 1) := fun j => by
    rw [sub_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_one_add, ← zpow_neg_one, ← zpow_add,
      show 1 + ((N : ℤ) - 1 - 2 * j) = N - 2 * j by ring,
      show -1 + ((N : ℤ) - 1 - 2 * j) = N - 2 * (j + 1 : ℕ) by push_cast; ring]
  rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range
    (fun j : ℕ => ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) * ((q ^ ((N : ℤ) - 1 - 2 * j) : ℂˣ) : ℂ)) N,
    Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_range_sub', ← Units.val_inv_eq_inv_val,
    ← zpow_natCast, ← zpow_neg]
  simp only [h]
  congr 3
  ring

/-- Property. Jimbo's R-matrix with this enhancement is an enhanced Yang–Baxter operator, with the
scalars `q^N` and `1`. -/
theorem exists_enhancedYangBaxterOperator :
    ∃ E : YangBaxter.EnhancedYangBaxterOperator (Fin N → ℂ),
      E.R.toLinearMap = jimboRMatrix q N ∧ E.μ.toLinearMap = vectorEnhancement q N ∧
        E.a = q ^ N ∧ E.b = 1 := by
  have h1 : jimboRMatrix q N ∘ₗ (jimboRMatrix q N + (((q⁻¹ : ℂˣ) : ℂ) - (q : ℂ)) • 1) =
      LinearMap.id := by
    rw [← Module.End.mul_eq_comp, mul_add, JimboRMatrix.mul_self, mul_smul_comm, mul_one,
      ← Module.End.one_eq_id]
    module
  have h2 : (jimboRMatrix q N + (((q⁻¹ : ℂˣ) : ℂ) - (q : ℂ)) • 1) ∘ₗ jimboRMatrix q N =
      LinearMap.id := by
    rw [← Module.End.mul_eq_comp, add_mul, JimboRMatrix.mul_self, smul_mul_assoc, one_mul,
      ← Module.End.one_eq_id]
    module
  have h3 : ∀ r : ℂˣ, vectorEnhancement r N ∘ₗ vectorEnhancement r⁻¹ N = LinearMap.id := fun r =>
    (Pi.basisFun ℂ (Fin N)).ext fun a => by
      rw [LinearMap.comp_apply, vectorEnhancement_basis, map_smul, vectorEnhancement_basis,
        smul_smul, ← Units.val_mul, ← mul_zpow, inv_mul_cancel, one_zpow, Units.val_one, one_smul,
        LinearMap.id_apply]
  have h4 : vectorEnhancement q⁻¹ N ∘ₗ vectorEnhancement q N = LinearMap.id := by
    simpa using h3 q⁻¹
  have h5 : YangBaxter.partialTraceRight ℂ (Fin N → ℂ) (Fin N → ℂ)
      ((jimboRMatrix q N + (((q⁻¹ : ℂˣ) : ℂ) - (q : ℂ)) • 1) ∘ₗ
        (vectorEnhancement q N).lTensor (Fin N → ℂ)) =
      ((q ^ N : ℂˣ) : ℂ)⁻¹ • LinearMap.id := by
    rw [LinearMap.add_comp, map_add, partialTraceRight_jimboRMatrix, LinearMap.smul_comp,
      Module.End.one_eq_id, LinearMap.id_comp, map_smul, YangBaxter.partialTraceRight_lTensor,
      trace_vectorEnhancement, smul_smul, ← add_smul]
    congr 1
    linear_combination -sub_mul_sum_weight q N
  refine ⟨{ R := LinearEquiv.ofLinearMap _ _ h1 h2, μ := LinearEquiv.ofLinearMap _ _ (h3 q) h4,
            a := q ^ N, b := 1, yang_baxter := ?_, comm := ?_, trace_R := ?_, trace_R_symm := ?_ },
    rfl, rfl, rfl, rfl⟩
  · have h := congrArg (TensorProduct.assoc ℂ (Fin N → ℂ) (Fin N → ℂ) (Fin N → ℂ)).symm.conj
      (JimboRMatrix.yangBaxter q (N := N))
    refine LinearMap.ext fun x => ?_
    have hx := LinearMap.congr_fun h x
    simpa [YangBaxter.lTensorAssoc, LinearEquiv.conj_apply] using hx
  · exact jimboRMatrix_comp_map_vectorEnhancement q N
  · refine (partialTraceRight_jimboRMatrix q N).trans ?_
    simp
  · exact h5.trans (by simp)

/-- Property. The quantum trace over `V^{⊗n}` of the action of a braid is, up to a power of `q`, the
invariant of braids that belongs to this enhanced Yang–Baxter operator. -/
theorem quantumTrace_tensorRep_braidHom (E : YangBaxter.EnhancedYangBaxterOperator (Fin N → ℂ))
    (hR : E.R.toLinearMap = jimboRMatrix q N) (hμ : E.μ.toLinearMap = vectorEnhancement q N)
    (ha : E.a = q ^ N) (hb : E.b = 1) [Invertible (1 : ℂ)] (n : ℕ) (β : Braid.BraidGroup n) :
    quantumTrace ℂ (⨂[ℂ]^n (Fin N → ℂ)) (PiTensorProduct.map fun _ => vectorEnhancement q N)
        ((Published.Hecke.tensorRep q N n (braidHom _ 1 n β)).lTensor ℂ) =
      (((q ^ N : ℂˣ) : ℂ) ^ Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) *
        E.invariant β) • 1 := by
  have h : (Units.map (Published.Hecke.tensorRep q N n).toMonoidHom).comp (braidUnitHom _ 1 n) =
      E.braidRep n := by
    refine Braid.BraidGroup.hom_ext fun i => Units.ext ?_
    rw [E.braidRep_σ, hR, ← adjacentOperator_eq_adjacentSite, ← tensorRep_T]
    exact congrArg _ (braidHom_σ _ 1 i)
  have hβ : Published.Hecke.tensorRep q N n (braidHom _ 1 n β) =
      ((E.braidRep n β : LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n (Fin N → ℂ))) : Module.End ℂ _) :=
    congrArg Units.val (DFunLike.congr_fun h β)
  rw [quantumTrace_lTensor, YangBaxter.EnhancedYangBaxterOperator.invariant, ha, hb, hμ, ← hβ]
  simp [Module.End.mul_eq_comp, zpow_ne_zero]

end Complex

end Published3
