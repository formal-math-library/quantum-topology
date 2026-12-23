/-
Tests of the diagonal operators on the tensor product of two weight modules.
-/
import Canon.Published3.QuantumGroup.WeightOperator
import Canon.Lemmas.QuantumGroup.KMatrix.RMatrixExists

/-!
# The Cartan factor of an R-matrix, tested

The operator is determined by its values on tensors of weight vectors, and composition of operators
is multiplication of functions.  For integrable modules of a quantum group and `f = q ^ (μ, ν)` it
is the operator `κ` of the universal R-matrix: `κ (1 ⊗ E_i) = (K_i ⊗ E_i) κ`.
-/

namespace Published3.WeightOperatorSanity

open TensorProduct

variable {R : Type*} [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
variable {𝒱 : ι → Submodule R V} (hV : DirectSum.IsInternal 𝒱)
variable {𝒲 : κ → Submodule R W} (hW : DirectSum.IsInternal 𝒲) (f : ι → κ → R)

/-- On vectors of the weights `μ` and `ν` the operator is multiplication by `f μ ν`. -/
theorem weightOperator_tmul {μ : ι} {ν : κ} {v : V} (hv : v ∈ 𝒱 μ) {w : W} (hw : w ∈ 𝒲 ν) :
    weightOperator hV hW f (v ⊗ₜ w) = f μ ν • v ⊗ₜ[R] w := by
  have h1 : (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝒱) hV).symm v =
      DirectSum.lof R ι (fun μ => 𝒱 μ) μ ⟨v, hv⟩ :=
    (LinearEquiv.symm_apply_eq _).mpr (DirectSum.coeLinearMap_lof 𝒱 μ ⟨v, hv⟩).symm
  have h2 : (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝒲) hW).symm w =
      DirectSum.lof R κ (fun ν => 𝒲 ν) ν ⟨w, hw⟩ :=
    (LinearEquiv.symm_apply_eq _).mpr (DirectSum.coeLinearMap_lof 𝒲 ν ⟨w, hw⟩).symm
  let e := TensorProduct.congr (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝒱) hV).symm
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝒲) hW).symm ≪≫ₗ
    TensorProduct.directSum R R (fun μ => 𝒱 μ) fun ν => 𝒲 ν
  have h3 : e (v ⊗ₜ w) = DirectSum.lof R (ι × κ) (fun p => 𝒱 p.1 ⊗[R] 𝒲 p.2) (μ, ν)
      (⟨v, hv⟩ ⊗ₜ ⟨w, hw⟩) := by
    rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul, h1, h2,
      TensorProduct.directSum_lof_tmul_lof]
  change e.symm (DFinsupp.mapRange.linearMap (fun p => f p.1 p.2 • LinearMap.id) (e (v ⊗ₜ w))) = _
  rw [LinearEquiv.symm_apply_eq, map_smul, h3, ← map_smul]
  exact DFinsupp.mapRange_single (hf := fun _ => map_zero _)

include hV hW in
/-- A linear map on `V ⊗ W` is determined by its values on the tensors of weight vectors. -/
theorem ext_weight {X : Type*} [AddCommGroup X] [Module R X] {g g' : V ⊗[R] W →ₗ[R] X}
    (h : ∀ μ ν, ∀ v ∈ 𝒱 μ, ∀ w ∈ 𝒲 ν, g (v ⊗ₜ w) = g' (v ⊗ₜ w)) : g = g' := by
  refine TensorProduct.ext' fun v w => ?_
  have hv : v ∈ ⨆ μ, 𝒱 μ := hV.submodule_iSup_eq_top ▸ Submodule.mem_top
  have hw : w ∈ ⨆ ν, 𝒲 ν := hW.submodule_iSup_eq_top ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem μ v hv =>
    induction hw using Submodule.iSup_induction' with
    | mem ν w hw => exact h μ ν v hv w hw
    | zero => rw [tmul_zero, map_zero, map_zero]
    | add w w' _ _ hw hw' => rw [tmul_add, map_add, map_add, hw, hw']
  | zero => rw [zero_tmul, map_zero, map_zero]
  | add v v' _ _ hv hv' => rw [add_tmul, map_add, map_add, hv, hv']

/-- The operator is the only one with its values on the tensors of weight vectors. -/
theorem eq_weightOperator {g : Module.End R (V ⊗[R] W)}
    (h : ∀ μ ν, ∀ v ∈ 𝒱 μ, ∀ w ∈ 𝒲 ν, g (v ⊗ₜ w) = f μ ν • v ⊗ₜ[R] w) :
    g = weightOperator hV hW f :=
  ext_weight hV hW fun μ ν v hv w hw => (h μ ν v hv w hw).trans
    (weightOperator_tmul hV hW f hv hw).symm

/-- The operators of two functions of the weights compose to the operator of their product. -/
theorem weightOperator_mul (g : ι → κ → R) :
    weightOperator hV hW f * weightOperator hV hW g =
      weightOperator hV hW fun μ ν => f μ ν * g μ ν :=
  eq_weightOperator hV hW _ fun μ ν v hv w hw => by
    rw [Module.End.mul_apply, weightOperator_tmul hV hW g hv hw, map_smul,
      weightOperator_tmul hV hW f hv hw, smul_smul, mul_comm]

/-- The operator of the constant function `1` is the identity. -/
theorem weightOperator_one : weightOperator hV hW (fun _ _ => (1 : R)) = 1 :=
  (eq_weightOperator hV hW _ fun _ _ v _ w _ => (one_smul R (v ⊗ₜ[R] w)).symm).symm

/-- If the values `f μ ν` are units then the operator is invertible. -/
theorem isUnit_weightOperator (u : ι → κ → Rˣ) :
    IsUnit (weightOperator hV hW fun μ ν => (u μ ν : R)) :=
  isUnit_iff_exists.mpr ⟨weightOperator hV hW fun μ ν => ((u μ ν)⁻¹ : Rˣ), by
    simp only [weightOperator_mul, Units.mul_inv, weightOperator_one], by
    simp only [weightOperator_mul, Units.inv_mul, weightOperator_one]⟩

section Integrable

open _root_.QuantumGroup _root_.QuantumGroup.OIntRep

universe u

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {s : kˣ} [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]

/-- For integrable modules `M` and `N` of a quantum group, `q = s ^ D`, the operator `κ` that
multiplies `m ⊗ n` by `q ^ (μ, ν)` for `m` of weight `μ` and `n` of weight `ν` satisfies
`κ (1 ⊗ E_i) = (K_i ⊗ E_i) κ`. -/
theorem kappa_mul_E (M N : OIntRep C (s ^ C.index)) (i : I) :
    weightOperator (isInternal_weightPiece M) (isInternal_weightPiece N)
          (fun x y => ((s ^ C.scaledWeightForm x y : kˣ) : k)) *
        TensorProduct.map 1 (N.ρ (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i)) =
      TensorProduct.map (M.ρ (Uq.K k (s ^ C.index) (RootDatum.rootLattice C)
          ((RootDatum.rootLattice C).root i)))
          (N.ρ (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i)) *
        weightOperator (isInternal_weightPiece M) (isInternal_weightPiece N)
          fun x y => ((s ^ C.scaledWeightForm x y : kˣ) : k) := by
  refine ext_weight (isInternal_weightPiece M) (isInternal_weightPiece N) fun x y v hv w hw => ?_
  have hE := rho_mem_weightPiece N (Uq.E_mem_gradedPart _ _ _ i) hw
  rw [toWeight_root] at hE
  rw [Module.End.mul_apply, Module.End.mul_apply, TensorProduct.map_tmul, Module.End.one_apply,
    weightOperator_tmul _ _ _ hv hE, weightOperator_tmul _ _ _ hv hw, map_smul,
    TensorProduct.map_tmul, mem_weightPiece.1 hv, weight_root, ← TensorProduct.smul_tmul',
    smul_smul, CartanDatum.scaledWeightForm_add_right,
    CartanDatum.scaledWeightForm_simpleRoot_right, val_zpow_index_mul]

/-- The operators `diagTwo` of the library on integrable modules are the same operators. -/
theorem diagTwo_eq (M N : OIntRep C (s ^ C.index)) (g : (I → ℤ) → (I → ℤ) → k) :
    diagTwo M N g = weightOperator (isInternal_weightPiece M) (isInternal_weightPiece N) g :=
  eq_weightOperator _ _ _ fun _ _ _ hv _ hw => diagTwo_apply g hv hw

end Integrable

end Published3.WeightOperatorSanity
