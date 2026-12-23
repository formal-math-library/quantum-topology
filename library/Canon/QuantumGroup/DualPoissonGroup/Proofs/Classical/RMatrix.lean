/-
The standard r-matrix of a Lie algebra of finite type.
-/
import Canon.QuantumGroup.DualPoissonGroup.Proofs.Classical.InvariantForm
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The standard r-matrix

The pairing `B ⊗ B` identifies `𝔤 ⊗ 𝔤` with the bilinear forms of `𝔤`.  The Casimir tensor `c`
goes to `B`, and the r-matrix `r = (P₊ ⊗ P₋ + (P₀ ⊗ P₀) / 2) c` to `(a, b) ↦ B (R a) b`.

* `QuantumGroup.CartanDatum.eq_of_pairTensor_eq`: a tensor is determined by its pairings.
* `QuantumGroup.CartanDatum.isInvariantPairing_casimir`: `c` is an invariant pairing.
* `QuantumGroup.CartanDatum.isStandardRMatrix_rMatrix`: `r` is a standard r-matrix.
* `QuantumGroup.CartanDatum.pairTensor_rMatrix`, `.pairTensor_comm_rMatrix`: the pairings of
  `r` and of `r₂₁`.
-/

noncomputable section

open TensorProduct Canon.SerreAlgebra

namespace QuantumGroup.CartanDatum

variable {I : Type*} [DecidableEq I] [Fintype I] (C : CartanDatum I) (hC : C.IsFiniteType)

/-- The pairing of a tensor with two elements through the invariant form. -/
def pairTensor (a b : Matrix.ToLieAlgebra ℂ C.cartan) :
    Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ (C.invariantForm hC a) (C.invariantForm hC b))

/-- The pairing of an elementary tensor. -/
theorem pairTensor_tmul (a b u v : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.pairTensor hC a b (u ⊗ₜ v) = C.invariantForm hC a u * C.invariantForm hC b v := by
  simp [pairTensor]

/-- The invariant form is nondegenerate. -/
theorem invariantForm_nondegenerate : (C.invariantForm hC).Nondegenerate :=
  ⟨fun _ h => C.eq_zero_of_invariantForm hC h, fun y h => C.eq_zero_of_invariantForm hC fun x => by
    rw [C.invariantForm_comm hC]; exact h x⟩

/-- A basis of the Lie algebra. -/
def someBasis : Module.Basis (Fin (Module.finrank ℂ (Matrix.ToLieAlgebra ℂ C.cartan))) ℂ
    (Matrix.ToLieAlgebra ℂ C.cartan) :=
  haveI := C.finiteDimensional_lieAlgebra hC
  Module.finBasis ℂ (Matrix.ToLieAlgebra ℂ C.cartan)

/-- The basis dual to the chosen one for the invariant form. -/
def someDualBasis : Module.Basis (Fin (Module.finrank ℂ (Matrix.ToLieAlgebra ℂ C.cartan))) ℂ
    (Matrix.ToLieAlgebra ℂ C.cartan) :=
  LinearMap.BilinForm.dualBasis (C.invariantForm hC) (C.invariantForm_nondegenerate hC)
    (C.someBasis hC)

/-- The dual basis computes coordinates. -/
theorem invariantForm_someDualBasis (i : Fin (Module.finrank ℂ (Matrix.ToLieAlgebra ℂ C.cartan)))
    (u : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.invariantForm hC (C.someDualBasis hC i) u = (C.someBasis hC).repr u i := by
  conv_lhs => rw [← (C.someBasis hC).sum_repr u]
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul, someDualBasis, LinearMap.BilinForm.apply_dualBasis_left, if_pos rfl,
      smul_eq_mul, mul_one]
  · intro j _ hj
    rw [map_smul, someDualBasis, LinearMap.BilinForm.apply_dualBasis_left, if_neg hj, smul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- A tensor is determined by its pairings. -/
theorem eq_of_pairTensor_eq
    {z w : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan}
    (h : ∀ a b, C.pairTensor hC a b z = C.pairTensor hC a b w) : z = w := by
  refine ((C.someBasis hC).tensorProduct (C.someBasis hC)).ext_elem fun ij => ?_
  have key : ∀ t, ((C.someBasis hC).tensorProduct (C.someBasis hC)).repr t ij =
      C.pairTensor hC (C.someDualBasis hC ij.1) (C.someDualBasis hC ij.2) t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      obtain ⟨i, j⟩ := ij
      rw [C.pairTensor_tmul, C.invariantForm_someDualBasis, C.invariantForm_someDualBasis,
        Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
    | add x y hx hy => rw [map_add, map_add, Finsupp.add_apply, hx, hy]
  rw [key, key, h]

/-- The Casimir tensor. -/
def casimir : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan :=
  ∑ i, C.someBasis hC i ⊗ₜ C.someDualBasis hC i

/-- The Casimir tensor pairs as the invariant form. -/
theorem pairTensor_casimir (a b : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.pairTensor hC a b (C.casimir hC) = C.invariantForm hC a b := by
  conv_rhs => rw [← (C.someBasis hC).sum_repr b]
  simp only [casimir, map_sum, C.pairTensor_tmul, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C.invariantForm_comm hC b, C.invariantForm_someDualBasis, mul_comm]

/-- The pairing of a swapped tensor. -/
theorem pairTensor_comm (a b : Matrix.ToLieAlgebra ℂ C.cartan)
    (z : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan) :
    C.pairTensor hC a b (TensorProduct.comm ℂ _ _ z) = C.pairTensor hC b a z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => rw [comm_tmul, C.pairTensor_tmul, C.pairTensor_tmul, mul_comm]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The pairing after two maps with given adjoints. -/
theorem pairTensor_map {f f' g g' : Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    (hf : ∀ a u, C.invariantForm hC a (f u) = C.invariantForm hC (f' a) u)
    (hg : ∀ a u, C.invariantForm hC a (g u) = C.invariantForm hC (g' a) u)
    (a b : Matrix.ToLieAlgebra ℂ C.cartan)
    (z : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan) :
    C.pairTensor hC a b (TensorProduct.map f g z) = C.pairTensor hC (f' a) (g' b) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => rw [map_tmul, C.pairTensor_tmul, C.pairTensor_tmul, hf, hg]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The Casimir tensor is an invariant pairing. -/
theorem isInvariantPairing_casimir : LieAlgebra.IsInvariantPairing ℂ (C.casimir hC) := by
  refine ⟨C.eq_of_pairTensor_eq hC fun a b => ?_, fun x => C.eq_of_pairTensor_eq hC fun a b => ?_,
    ?_⟩
  · rw [C.pairTensor_comm, C.pairTensor_casimir, C.pairTensor_casimir, C.invariantForm_comm hC]
  · have h : ∀ z, C.pairTensor hC a b ⁅x, z⁆ =
        C.pairTensor hC ⁅a, x⁆ b z + C.pairTensor hC a ⁅b, x⁆ z := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        simp only [TensorProduct.LieModule.lie_tmul_right, map_add, C.pairTensor_tmul,
          C.invariantForm_lie hC]
      | add p q hp hq =>
        rw [lie_add, map_add, map_add, map_add, hp, hq]
        abel
    rw [h, C.pairTensor_casimir, C.pairTensor_casimir, map_zero, C.invariantForm_lie hC,
      ← lie_skew x b, map_neg, neg_add_cancel]
  · have h : ∀ (ξ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)) (z), C.invariantForm hC
        (TensorProduct.lid ℂ _ (ξ.rTensor _ (C.casimir hC))) z = ξ z := fun ξ z => by
      conv_rhs => rw [← (C.someBasis hC).sum_repr z]
      simp only [casimir, map_sum, LinearMap.rTensor_tmul, lid_tmul, map_smul,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, C.invariantForm_someDualBasis]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    refine ⟨fun ξ η e => LinearMap.ext fun z => ?_, fun y => ⟨C.invariantForm hC y, ?_⟩⟩
    · rw [← h ξ, ← h η]
      exact congrArg (fun t => C.invariantForm hC t z) e
    · exact C.ext_invariantForm hC fun z => h _ z

/-- The standard r-matrix: `P₊ ⊗ P₋` and half of `P₀ ⊗ P₀` of the Casimir tensor. -/
def rMatrix : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan :=
  TensorProduct.map (C.posProj hC) (C.negProj hC) (C.casimir hC) +
    (2 : ℂ)⁻¹ • TensorProduct.map (C.cartanProj hC) (C.cartanProj hC) (C.casimir hC)

/-- The r-matrix pairs as `(a, b) ↦ B (R a) b`. -/
theorem pairTensor_rMatrix (a b : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.pairTensor hC a b (C.rMatrix hC) = C.invariantForm hC (C.negHalf hC a) b := by
  rw [rMatrix, map_add, map_smul,
    C.pairTensor_map hC (fun a u => (C.invariantForm_proj hC a u).2.1.symm)
      (fun a u => (C.invariantForm_proj hC a u).1.symm),
    C.pairTensor_map hC (fun a u => (C.invariantForm_proj hC a u).2.2.symm)
      (fun a u => (C.invariantForm_proj hC a u).2.2.symm),
    C.pairTensor_casimir, C.pairTensor_casimir, negHalf, LinearMap.add_apply, map_add,
    LinearMap.add_apply, LinearMap.smul_apply, map_smul, LinearMap.smul_apply]
  congr 1
  · rw [(C.invariantForm_proj hC a _).2.1, (C.proj_of_mem_pos hC (C.proj_mem hC b).1).1,
      ← (C.invariantForm_proj hC a b).2.1]
  · rw [(C.invariantForm_proj hC a _).2.2,
      (C.proj_of_mem_cartan hC (C.proj_mem hC b).2.1).2.1,
      ← (C.invariantForm_proj hC a b).2.2]

/-- `r₂₁` pairs as `(a, b) ↦ B (R' a) b`. -/
theorem pairTensor_comm_rMatrix (a b : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.pairTensor hC a b (TensorProduct.comm ℂ _ _ (C.rMatrix hC)) =
      C.invariantForm hC (C.posHalf hC a) b := by
  rw [C.pairTensor_comm, C.pairTensor_rMatrix, C.invariantForm_negHalf, C.invariantForm_comm hC]

/-- **`r` is a standard r-matrix.** -/
theorem isStandardRMatrix_rMatrix :
    CartanMatrix.IsStandardRMatrix C.cartan (C.rMatrix hC) := by
  constructor
  · have h : C.rMatrix hC + TensorProduct.comm ℂ _ _ (C.rMatrix hC) = C.casimir hC :=
      C.eq_of_pairTensor_eq hC fun a b => by
        rw [map_add, C.pairTensor_comm, C.pairTensor_rMatrix, C.pairTensor_rMatrix,
          C.pairTensor_casimir, C.invariantForm_negHalf hC b a, C.invariantForm_comm hC b,
          ← LinearMap.add_apply, ← map_add, C.negHalf_add_posHalf]
    rw [h]
    exact C.isInvariantPairing_casimir hC
  · refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · have h : ∀ z, TensorProduct.map (C.posProj hC) (C.negProj hC) z ∈ Submodule.span ℂ
          {z | ∃ x ∈ CartanMatrix.posNilradical C.cartan,
            ∃ y ∈ CartanMatrix.negNilradical C.cartan, z = x ⊗ₜ y} := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul u v =>
          exact Submodule.subset_span
            ⟨_, (C.proj_mem hC u).1, _, (C.proj_mem hC v).2.2.1, map_tmul _ _ _ _⟩
        | add x y hx hy => rw [map_add]; exact add_mem hx hy
      exact h _
    · have h : ∀ z, TensorProduct.map (C.cartanProj hC) (C.cartanProj hC)
          (z + TensorProduct.comm ℂ _ _ z) ∈ Submodule.span ℂ
          {z | ∃ x ∈ CartanMatrix.cartanSpan C.cartan,
            ∃ y ∈ CartanMatrix.cartanSpan C.cartan, z = x ⊗ₜ y + y ⊗ₜ x} := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul u v =>
          exact Submodule.subset_span ⟨_, (C.proj_mem hC u).2.1, _, (C.proj_mem hC v).2.1, by
            rw [comm_tmul, map_add, map_tmul, map_tmul]⟩
        | add x y hx hy =>
          rw [(TensorProduct.comm ℂ _ _).map_add, add_add_add_comm, map_add]
          exact add_mem hx hy
      have h2 := h (C.casimir hC)
      rw [(C.isInvariantPairing_casimir hC).1, ← two_smul ℂ, map_smul] at h2
      have h3 := Submodule.smul_mem _ (((2 : ℂ)⁻¹) * (2 : ℂ)⁻¹) h2
      rwa [smul_smul, mul_assoc, inv_mul_cancel₀ (two_ne_zero' ℂ), mul_one] at h3

end QuantumGroup.CartanDatum

end
