/-
The tensor product of weight representations of a quantum group.
-/
import Canon.Lemmas.Links3.QuantumGroup.WeightRep

/-!
# The tensor product of weight representations

The quantum group acts on the tensor product of two weight representations through its coproduct
`Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`, and the weights add: this is the
weight representation `Published3.QuantumGroup.WeightRep.tensorObj M N`.
-/

universe u

open TensorProduct

noncomputable section

namespace Published3.QuantumGroup.WeightRep

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}

/-- The **tensor product** `M ⊗ N` of two weight representations: the tensor product of the two
`k`-modules, on which the quantum group acts through its coproduct
`Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`.  Its weight space of weight `x` is
the sum over all `y` of the images of `M_y ⊗ N_(x - y)`: it is spanned by the tensors `v ⊗ w` with
`v` of weight `a`, `w` of weight `b` and `a + b = x`.

See more: egno-tensor-categories p.109
See more: egno-tensor-categories p.120
Convention: the tensor product of modules over a bialgebra, for the coproduct of Theorem 5.7.2 of the cited book; other authors use the opposite coproduct or exchange `K_i` and `K_i⁻¹`. -/
def tensorObj (M N : WeightRep D k q) : WeightRep D k q where
  V := M.V ⊗[k] N.V
  weight := Submodule.tensorGrading M.weight N.weight
  iSupIndep_weight := by
    classical
    exact Submodule.iSupIndep_tensorGrading M.isInternal N.isInternal
  iSup_weight := Submodule.iSup_tensorGrading M.iSup_weight N.iSup_weight
  E := tensorE M N
  F := tensorF M N
  E_mem i _ _ ht := tensor_E_mem M N i ht
  F_mem i _ _ ht := tensor_F_mem M N i ht
  lie_self i _ _ ht := tensor_lie_self M N i ht
  lie_of_ne := tensor_lie_of_ne M N
  serre_E := tensor_serre_E M N
  serre_F := tensor_serre_F M N

/-- The element `K_μ` acts on a tensor product as `K_μ ⊗ K_μ`. -/
theorem tensorObj_K (M N : WeightRep D k q) (μ : X →+ ℤ) :
    (tensorObj M N).K μ = TensorProduct.map (M.K μ) (N.K μ) :=
  (tensorObj M N).linearMap_ext fun x t ht => by
    rw [(tensorObj M N).K_apply μ ht]
    refine Submodule.tensorGrading_induction (p := fun t =>
      ((q ^ μ x : kˣ) : k) • t = TensorProduct.map (M.K μ) (N.K μ) t) ?_ ?_ ?_ ?_ ht
    · rw [map_zero, smul_zero]
    · rintro a b rfl v hv w hw
      rw [TensorProduct.map_tmul, M.K_apply μ hv, N.K_apply μ hw, TensorProduct.smul_tmul_smul,
        ← Units.val_mul, ← zpow_add, map_add]
    · intro s t hs ht
      rw [smul_add, hs, ht, map_add]
    · intro c t ht
      rw [smul_comm, ht, map_smul]

end Published3.QuantumGroup.WeightRep

end
