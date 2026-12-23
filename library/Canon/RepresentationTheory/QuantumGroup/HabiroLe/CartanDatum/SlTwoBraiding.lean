import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.SlTwoModule
import Canon.RepresentationTheory.QuantumGroup.YangBaxter
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.TensorProduct.Maps

noncomputable section

open TensorProduct

namespace QuantumGroup.SlTwoBraiding

open DrinfeldJimbo

variable {k : Type*} [Field k]

attribute [local instance 2000] Semiring.toNatAlgebra

/-- The rank-one endomorphism `E_{ij}` of `k(v)²`: `e_j ↦ e_i`, `e_l ↦ 0` for `l ≠ j`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def unitEnd (i j : Fin 2) : Module.End (RatFunc k) (Fin 2 → RatFunc k) :=
  LinearMap.single (RatFunc k) (fun _ => RatFunc k) i ∘ₗ LinearMap.proj j

/-- `E_{ij} e_l = e_i` if `j = l`, else `0`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem unitEnd_single (i j l : Fin 2) :
    unitEnd (k := k) i j (Pi.single l 1) = if j = l then Pi.single i 1 else 0 := by
  fin_cases j <;> fin_cases l <;> simp [unitEnd]

/-- The braiding `Ř` of `k(v)² ⊗ k(v)²` at a unit `w`:
`w (E₀₀ ⊗ E₀₀ + E₁₁ ⊗ E₁₁) + (w - w⁻¹) E₀₀ ⊗ E₁₁ + E₁₀ ⊗ E₀₁ + E₀₁ ⊗ E₁₀`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def rLin (w : (RatFunc k)ˣ) :
    Module.End (RatFunc k) ((Fin 2 → RatFunc k) ⊗[RatFunc k] (Fin 2 → RatFunc k)) :=
  (w : RatFunc k) • map (unitEnd 0 0) (unitEnd 0 0) +
    (w : RatFunc k) • map (unitEnd 1 1) (unitEnd 1 1) +
    ((w : RatFunc k) - ((w⁻¹ : (RatFunc k)ˣ) : RatFunc k)) • map (unitEnd 0 0) (unitEnd 1 1) +
    map (unitEnd 1 0) (unitEnd 0 1) + map (unitEnd 0 1) (unitEnd 1 0)

/-- The inverse braiding:
`w⁻¹ (E₀₀ ⊗ E₀₀ + E₁₁ ⊗ E₁₁) + (w⁻¹ - w) E₁₁ ⊗ E₀₀ + E₁₀ ⊗ E₀₁ + E₀₁ ⊗ E₁₀`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def rInvLin (w : (RatFunc k)ˣ) :
    Module.End (RatFunc k) ((Fin 2 → RatFunc k) ⊗[RatFunc k] (Fin 2 → RatFunc k)) :=
  ((w⁻¹ : (RatFunc k)ˣ) : RatFunc k) • map (unitEnd 0 0) (unitEnd 0 0) +
    ((w⁻¹ : (RatFunc k)ˣ) : RatFunc k) • map (unitEnd 1 1) (unitEnd 1 1) +
    (((w⁻¹ : (RatFunc k)ˣ) : RatFunc k) - (w : RatFunc k)) • map (unitEnd 1 1) (unitEnd 0 0) +
    map (unitEnd 1 0) (unitEnd 0 1) + map (unitEnd 0 1) (unitEnd 1 0)

/-- The tensor basis `e_a ⊗ e_b` of `k(v)² ⊗ k(v)²`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem basis_tensor_apply (a b : Fin 2) :
    ((Pi.basisFun (RatFunc k) (Fin 2)).tensorProduct (Pi.basisFun (RatFunc k) (Fin 2))) (a, b) =
      Pi.single a 1 ⊗ₜ Pi.single b 1 := by
  rw [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply]

/-- `Ř Ř⁻¹ = 1`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rLin_mul_rInvLin (w : (RatFunc k)ˣ) : rLin w * rInvLin w = 1 := by
  have hw : (w : RatFunc k) ≠ 0 := w.ne_zero
  refine ((Pi.basisFun (RatFunc k) (Fin 2)).tensorProduct
    (Pi.basisFun (RatFunc k) (Fin 2))).ext fun p => ?_
  obtain ⟨a, b⟩ := p
  rw [basis_tensor_apply]
  fin_cases a <;> fin_cases b <;>
    simp [rLin, rInvLin, unitEnd_single] <;>
    match_scalars <;> field_simp <;> ring

/-- `Ř⁻¹ Ř = 1`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rInvLin_mul_rLin (w : (RatFunc k)ˣ) : rInvLin w * rLin w = 1 := by
  have hw : (w : RatFunc k) ≠ 0 := w.ne_zero
  refine ((Pi.basisFun (RatFunc k) (Fin 2)).tensorProduct
    (Pi.basisFun (RatFunc k) (Fin 2))).ext fun p => ?_
  obtain ⟨a, b⟩ := p
  rw [basis_tensor_apply]
  fin_cases a <;> fin_cases b <;>
    simp [rLin, rInvLin, unitEnd_single] <;>
    match_scalars <;> field_simp <;> ring

/-- The braiding `Ř` as an automorphism of `k(v)² ⊗ k(v)²`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def rEquiv (w : (RatFunc k)ˣ) :
    ((Fin 2 → RatFunc k) ⊗[RatFunc k] (Fin 2 → RatFunc k)) ≃ₗ[RatFunc k]
      ((Fin 2 → RatFunc k) ⊗[RatFunc k] (Fin 2 → RatFunc k)) :=
  LinearEquiv.ofLinearMap (rLin w) (rInvLin w)
    ((Module.End.mul_eq_comp _ _).symm.trans ((rLin_mul_rInvLin w).trans Module.End.one_eq_id))
    ((Module.End.mul_eq_comp _ _).symm.trans ((rInvLin_mul_rLin w).trans Module.End.one_eq_id))

/-- `Ř` on the tensor basis: `e₀₀ ↦ w e₀₀`, `e₀₁ ↦ (w - w⁻¹) e₀₁ + e₁₀`, `e₁₀ ↦ e₀₁`,
`e₁₁ ↦ w e₁₁`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rLin_single (w : (RatFunc k)ˣ) :
    rLin w (Pi.single 0 1 ⊗ₜ Pi.single 0 1) =
        (w : RatFunc k) • (Pi.single 0 1 ⊗ₜ Pi.single 0 1) ∧
      rLin w (Pi.single 0 1 ⊗ₜ Pi.single 1 1) =
        ((w : RatFunc k) - ((w⁻¹ : (RatFunc k)ˣ) : RatFunc k)) •
          (Pi.single 0 1 ⊗ₜ Pi.single 1 1) + Pi.single 1 1 ⊗ₜ Pi.single 0 1 ∧
      rLin w (Pi.single 1 1 ⊗ₜ Pi.single 0 1) = Pi.single 0 1 ⊗ₜ Pi.single 1 1 ∧
      rLin w (Pi.single 1 1 ⊗ₜ Pi.single 1 1) =
        (w : RatFunc k) • (Pi.single 1 1 ⊗ₜ Pi.single 1 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [rLin, unitEnd_single]

/-- The Yang–Baxter equation for `Ř`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rLin_yangBaxter (w : (RatFunc k)ˣ) :
    (TensorProduct.assoc (RatFunc k) (Fin 2 → RatFunc k) (Fin 2 → RatFunc k)
        (Fin 2 → RatFunc k)).conj ((rLin w).rTensor (Fin 2 → RatFunc k)) *
        (rLin w).lTensor (Fin 2 → RatFunc k) *
        (TensorProduct.assoc (RatFunc k) (Fin 2 → RatFunc k) (Fin 2 → RatFunc k)
          (Fin 2 → RatFunc k)).conj ((rLin w).rTensor (Fin 2 → RatFunc k)) =
      (rLin w).lTensor (Fin 2 → RatFunc k) *
        (TensorProduct.assoc (RatFunc k) (Fin 2 → RatFunc k) (Fin 2 → RatFunc k)
          (Fin 2 → RatFunc k)).conj ((rLin w).rTensor (Fin 2 → RatFunc k)) *
        (rLin w).lTensor (Fin 2 → RatFunc k) := by
  have hw : (w : RatFunc k) ≠ 0 := w.ne_zero
  obtain ⟨h00, h01, h10, h11⟩ := rLin_single (k := k) w
  refine ((Pi.basisFun (RatFunc k) (Fin 2)).tensorProduct
    ((Pi.basisFun (RatFunc k) (Fin 2)).tensorProduct
      (Pi.basisFun (RatFunc k) (Fin 2)))).ext fun p => ?_
  obtain ⟨a, b, c⟩ := p
  rw [Module.Basis.tensorProduct_apply, basis_tensor_apply, Pi.basisFun_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp only [Module.End.mul_apply, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, TensorProduct.assoc_tmul, h00, h01, h10, h11, map_add, map_smul,
      tmul_add, add_tmul, tmul_smul, ← smul_tmul', smul_add, Fin.zero_eta, Fin.mk_one] <;>
    match_scalars <;> (try field_simp) <;> ring

/-- `Tr₂(f ⊗ g) = tr(g) · f`: the partial trace contracts the last factor.

See more: Murakami, An introduction to the volume conjecture, Definition 2.3, pdf p. 4.
Catalogue: qt-con-quantum-group-invariant. -/
theorem partialTrace_map {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup V] [Module R V] [Module.Projective R A] [Module.Finite R A]
    [Module.Free R V] [Module.Finite R V] (f : Module.End R A) (g : Module.End R V) :
    LinearMap.partialTrace R A V (TensorProduct.map f g) = LinearMap.trace R V g • f := by
  have h : (homTensorHomEquiv R A V A V).symm (TensorProduct.map f g) = f ⊗ₜ g := by
    rw [LinearEquiv.symm_apply_eq, homTensorHomEquiv_apply, homTensorHomMap_apply]
  simp [LinearMap.partialTrace, h]

/-- `tr(E_{ij} f) = f(e_i)_j`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem trace_unitEnd_mul (i j : Fin 2) (f : Module.End (RatFunc k) (Fin 2 → RatFunc k)) :
    LinearMap.trace (RatFunc k) _ (unitEnd i j * f) = f (Pi.single i 1) j := by
  rw [LinearMap.trace_eq_matrix_trace (RatFunc k) (Pi.basisFun (RatFunc k) (Fin 2))]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Fin.sum_univ_two, unitEnd]

/-- `E e_0 = 0`, `E e_1 = e_0` on `V_2`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rep_E_single (D : CartanDatum Unit) (i : Unit) :
    SlTwoModule.rep k D 2 (E i) (Pi.single 0 1) = 0 ∧
      SlTwoModule.rep k D 2 (E i) (Pi.single 1 1) = Pi.single 0 1 := by
  simp only [SlTwoModule.rep, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
    SlTwoModule.matRep_E, Matrix.toLinAlgEquiv'_apply]
  constructor <;> ext l <;> fin_cases l <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, SlTwoModule.eMat, balancedInt]

/-- `F e_0 = e_1`, `F e_1 = 0` on `V_2`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rep_F_single (D : CartanDatum Unit) (i : Unit) :
    SlTwoModule.rep k D 2 (F i) (Pi.single 0 1) = Pi.single 1 1 ∧
      SlTwoModule.rep k D 2 (F i) (Pi.single 1 1) = 0 := by
  simp only [SlTwoModule.rep, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
    SlTwoModule.matRep_F, Matrix.toLinAlgEquiv'_apply]
  constructor <;> ext l <;> fin_cases l <;>
    simp [Matrix.mulVec, dotProduct, SlTwoModule.fMat]

/-- `K_μ e_0 = w^{μ} e_0`, `K_μ e_1 = w^{-μ} e_1` on `V_2`, `w = v_i`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rep_K_single (D : CartanDatum Unit) (μ : Unit → ℤ) :
    SlTwoModule.rep k D 2 (K μ) (Pi.single 0 1) =
        ((SlTwoModule.param D ^ μ () : (RatFunc k)ˣ) : RatFunc k) • Pi.single 0 1 ∧
      SlTwoModule.rep k D 2 (K μ) (Pi.single 1 1) =
        ((SlTwoModule.param D ^ (-μ ()) : (RatFunc k)ˣ) : RatFunc k) • Pi.single 1 1 := by
  simp only [SlTwoModule.rep, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
    SlTwoModule.matRep_K, Matrix.toLinAlgEquiv'_apply]
  constructor <;> ext l <;> fin_cases l <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, SlTwoModule.kMat, SlTwoModule.weight]

variable (k) in
/-- The group-like unit `K_{-α}` of `U_q(sl₂)` (`K_{-2ρ}`: for `sl₂`, `2ρ = α`), with inverse
`K_α`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def groupLike (D : CartanDatum Unit) : (UqRoot k (Matrix.of D.pairing))ˣ where
  val := K (-fun _ => 1)
  inv := K (fun _ => 1)
  val_inv := HopfWitness.K_neg_mul_K _
  inv_val := HopfWitness.K_mul_K_neg _

variable (k) in
/-- The enhancement `μ = ρ_2(K_{-α}) = diag(w⁻¹, w)` as an automorphism of `V_2`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def muEquiv (D : CartanDatum Unit) : (Fin 2 → RatFunc k) ≃ₗ[RatFunc k] (Fin 2 → RatFunc k) :=
  LinearEquiv.ofLinearMap (SlTwoModule.rep k D 2 (groupLike k D))
    (SlTwoModule.rep k D 2 ↑(groupLike k D)⁻¹)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, Units.mul_inv, map_one, Module.End.one_eq_id])
    (by rw [← Module.End.mul_eq_comp, ← map_mul, Units.inv_mul, map_one, Module.End.one_eq_id])

/-- `μ e_0 = w⁻¹ e_0`, `μ e_1 = w e_1`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem muEquiv_single (D : CartanDatum Unit) :
    muEquiv k D (Pi.single 0 1) =
        (((SlTwoModule.param D)⁻¹ : (RatFunc k)ˣ) : RatFunc k) • Pi.single 0 1 ∧
      muEquiv k D (Pi.single 1 1) =
        ((SlTwoModule.param (k := k) D : (RatFunc k)ˣ) : RatFunc k) • Pi.single 1 1 := by
  have h := rep_K_single (k := k) D (-fun _ => 1)
  simp only [Pi.neg_apply, neg_neg, zpow_neg, zpow_one] at h
  exact h

variable (k) in
/-- The enhanced Yang–Baxter operator `(Ř, μ, w², 1)` of `U_q(sl₂)` on `V_2`, `w = v_i`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def yangBaxterOperator (D : CartanDatum Unit) :
    EnhancedYangBaxterOperator (RatFunc k) (Fin 2 → RatFunc k) where
  R := rEquiv (SlTwoModule.param D)
  μ := muEquiv k D
  a := SlTwoModule.param D ^ 2
  b := 1
  yangBaxter := rLin_yangBaxter _
  commute_map_μ := by
    show rLin _ * TensorProduct.map _ _ = TensorProduct.map _ _ * rLin _
    obtain ⟨h0, h1⟩ := muEquiv_single (k := k) D
    refine ((Pi.basisFun (RatFunc k) (Fin 2)).tensorProduct
      (Pi.basisFun (RatFunc k) (Fin 2))).ext fun p => ?_
    obtain ⟨a, b⟩ := p
    rw [basis_tensor_apply]
    fin_cases a <;> fin_cases b <;>
      simp [rLin, unitEnd_single, h0, h1, tmul_smul, ← smul_tmul']
  partialTrace_R := by
    show LinearMap.partialTrace _ _ _
      (rLin _ * TensorProduct.map 1 (muEquiv k D).toLinearMap) = _
    have hw : ((SlTwoModule.param (k := k) D : (RatFunc k)ˣ) : RatFunc k) ≠ 0 :=
      (SlTwoModule.param (k := k) D).ne_zero
    obtain ⟨h0, h1⟩ := muEquiv_single (k := k) D
    simp only [rLin, add_mul, smul_mul_assoc, ← TensorProduct.map_mul, mul_one, map_add,
      map_smul, partialTrace_map, trace_unitEnd_mul]
    refine (Pi.basisFun (RatFunc k) (Fin 2)).ext fun i => ?_
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [unitEnd_single, h0, h1] <;> (try field_simp) <;> ring
  partialTrace_R_symm := by
    show LinearMap.partialTrace _ _ _
      (rInvLin _ * TensorProduct.map 1 (muEquiv k D).toLinearMap) = _
    have hw : ((SlTwoModule.param (k := k) D : (RatFunc k)ˣ) : RatFunc k) ≠ 0 :=
      (SlTwoModule.param (k := k) D).ne_zero
    obtain ⟨h0, h1⟩ := muEquiv_single (k := k) D
    simp only [rInvLin, add_mul, smul_mul_assoc, ← TensorProduct.map_mul, mul_one,
      map_add, map_smul, partialTrace_map, trace_unitEnd_mul]
    refine (Pi.basisFun (RatFunc k) (Fin 2)).ext fun i => ?_
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [unitEnd_single, h0, h1] <;> (try field_simp) <;> ring

end QuantumGroup.SlTwoBraiding
