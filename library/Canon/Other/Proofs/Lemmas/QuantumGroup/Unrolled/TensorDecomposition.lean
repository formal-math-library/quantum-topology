import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Grading
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The fusion rule of the modules `V_α`

In `V_α ⊗ V_β` each of the weights `α + β + 2 r - 2 - 2 k` with `k < r` has a vector killed by
`E`, as there `E` maps `k + 1` dimensions into `k`. When `α + β` is no integer these vectors
generate everything, so the product is the sum of the modules of parameters
`α + β + r - 1 - 2 k`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]

/-- The coproduct of `E` on a tensor of two vectors. -/
lemma tensor_E_tmul (X Y : UnrolledWeightModule r) (x : X.obj) (y : Y.obj) :
    (X ⊗ Y).obj.action E (x ⊗ₜ[ℂ] y) =
      (x ⊗ₜ[ℂ] Y.obj.action E y + X.obj.action E x ⊗ₜ[ℂ] Y.obj.action K y) := by
  show FinDimModule.tensorAction _ _ E (x ⊗ₜ[ℂ] y) = _
  simp only [FinDimModule.tensorAction, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_E,
    map_add, Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply, map_one,
    LinearMap.add_apply, TensorProduct.AlgebraTensorModule.map_tmul, Module.End.one_apply]

/-- The standard vectors of `V_α ⊗ V_β`, indexed by pairs. -/
def tensorVector (α β : ℂ) (p : Fin r × Fin r) :
    (highestWeightModule r α ⊗ highestWeightModule r β).obj :=
  ((Pi.single p.1 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single p.2 1 : Fin r → ℂ) :
    (Fin r → ℂ) ⊗[ℂ] (Fin r → ℂ))

lemma linearIndependent_tensorVector (α β : ℂ) :
    LinearIndependent ℂ (tensorVector (r := r) α β) := by
  have h := ((Pi.basisFun ℂ (Fin r)).tensorProduct (Pi.basisFun ℂ (Fin r))).linearIndependent
  have e : ⇑((Pi.basisFun ℂ (Fin r)).tensorProduct (Pi.basisFun ℂ (Fin r))) =
      fun p : Fin r × Fin r =>
        (Pi.single p.1 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single p.2 1 : Fin r → ℂ) := funext fun p => by
    simp [Module.Basis.tensorProduct_apply']
  rw [e] at h
  exact h

lemma tensorVector_mem_weightSpace (α β : ℂ) (p : Fin r × Fin r) :
    tensorVector α β p ∈ weightSpace (highestWeightModule r α ⊗ highestWeightModule r β).obj
      (hwWeight r α p.1 + hwWeight r β p.2) :=
  tmul_mem_weightSpace (single_mem_weightSpace α p.1) (single_mem_weightSpace β p.2)

omit [r.AtLeastTwo] in
/-- On standard vectors of indices adding to `k` the operator of `E` on a tensor product lowers
that sum by one. -/
lemma hwE_tensor_mem_span (α β : ℂ) {k i : ℕ} (hk : k < r) (hi : i ≤ k) :
    ((Pi.single ⟨i, by omega⟩ 1 : Fin r → ℂ) ⊗ₜ[ℂ] hwE r β (Pi.single ⟨k - i, by omega⟩ 1) +
        hwE r α (Pi.single ⟨i, by omega⟩ 1) ⊗ₜ[ℂ]
          hwDiag r (fun j => qPow r (hwWeight r β j)) (Pi.single ⟨k - i, by omega⟩ 1) :
        (Fin r → ℂ) ⊗[ℂ] (Fin r → ℂ)) ∈
      Submodule.span ℂ (Set.range fun a : Fin k =>
        (Pi.single ⟨a, by omega⟩ 1 : Fin r → ℂ) ⊗ₜ[ℂ]
          (Pi.single ⟨k - 1 - a, by omega⟩ 1 : Fin r → ℂ)) := by
  refine add_mem ?_ ?_
  · obtain ⟨d, hd, rfl⟩ : ∃ d, d = k - i ∧ i + d = k := ⟨k - i, rfl, by omega⟩
    simp only [← hd]
    rcases d with _ | j
    · rw [hwE_single_zero, TensorProduct.tmul_zero]
      exact zero_mem _
    · rw [hwE_single_succ, TensorProduct.tmul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, by omega⟩, by
        simp only [show i + (j + 1) - 1 - i = j by omega]⟩)
  · rcases i with _ | j
    · rw [hwE_single_zero, TensorProduct.zero_tmul]
      exact zero_mem _
    · rw [hwE_single_succ, hwDiag_single, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨⟨j, by omega⟩, by simp only [show k - 1 - j = k - (j + 1) by omega]⟩))

/-- `V_α ⊗ V_β` has a vector killed by `E` of each of its top `r` weights. -/
theorem exists_highest_tensor (α β : ℂ) {k : ℕ} (hk : k < r) :
    ∃ h : (highestWeightModule r α ⊗ highestWeightModule r β).obj, h ≠ 0 ∧
      h ∈ weightSpace (highestWeightModule r α ⊗ highestWeightModule r β).obj
        (hwWeight r (α + β + r - 1 - 2 * k) (0 : ℕ)) ∧
      (highestWeightModule r α ⊗ highestWeightModule r β).obj.action E h = 0 := by
  classical
  set X := highestWeightModule r α ⊗ highestWeightModule r β
  let top : Fin (k + 1) → X.obj := fun i =>
    tensorVector α β (⟨i, by omega⟩, ⟨k - i, by omega⟩)
  let low : Fin k → X.obj := fun i =>
    tensorVector α β (⟨i, by omega⟩, ⟨k - 1 - i, by omega⟩)
  have htop : LinearIndependent ℂ top :=
    (linearIndependent_tensorVector α β).comp _ fun i j hij => by
      simpa [Fin.ext_iff] using congrArg Prod.fst hij
  have hmem : ∀ i, top i ∈ weightSpace X.obj (hwWeight r (α + β + r - 1 - 2 * k) (0 : ℕ)) :=
    fun i => by
      have h := tensorVector_mem_weightSpace (r := r) α β (⟨i, by omega⟩, ⟨k - i, by omega⟩)
      convert h using 2
      have hi : (((i : ℕ) + (k - i) : ℕ) : ℂ) = (k : ℂ) := by
        rw [Nat.add_sub_cancel' (by omega)]
      push_cast at hi
      simp only [hwWeight]
      push_cast
      linear_combination 2 * hi
  have hE : ∀ i, X.obj.action E (top i) ∈ Submodule.span ℂ (Set.range low) := fun ⟨i, hi⟩ => by
    have e : X.obj.action E (top ⟨i, hi⟩) =
        ((Pi.single ⟨i, by omega⟩ 1 : Fin r → ℂ) ⊗ₜ[ℂ] hwE r β (Pi.single ⟨k - i, by omega⟩ 1) +
          hwE r α (Pi.single ⟨i, by omega⟩ 1) ⊗ₜ[ℂ]
            hwDiag r (fun j => qPow r (hwWeight r β j)) (Pi.single ⟨k - i, by omega⟩ 1) :
          (Fin r → ℂ) ⊗[ℂ] (Fin r → ℂ)) := by
      refine (tensor_E_tmul _ _ _ _).trans ?_
      rw [highestWeightModule_E, highestWeightModule_E]
      exact congrArg (fun z => _ + hwE r α _ ⊗ₜ[ℂ] z) (LinearMap.congr_fun
        (lift_K _ _ _ _ _ (hw_rel r β)) _)
    exact (congrArg (· ∈ Submodule.span ℂ (Set.range low)) e).mpr <| hwE_tensor_mem_span α β hk
      (show i ≤ k by omega)
  let Φ : (Fin (k + 1) → ℂ) →ₗ[ℂ] X.obj := Fintype.linearCombination ℂ top
  have hΦE : ∀ c, X.obj.action E (Φ c) ∈ Submodule.span ℂ (Set.range low) := fun c => by
    rw [Fintype.linearCombination_apply, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]; exact Submodule.smul_mem _ _ (hE i)
  let Ψ := ((X.obj.action E) ∘ₗ Φ).codRestrict (Submodule.span ℂ (Set.range low)) hΦE
  obtain ⟨c, hc, hc0⟩ : ∃ c, Ψ c = 0 ∧ c ≠ 0 := by
    by_contra! h
    have h1 := LinearMap.finrank_le_finrank_of_injective
      (f := Ψ) ((injective_iff_map_eq_zero Ψ).2 h)
    have h2 := finrank_range_le_card (R := ℂ) low
    rw [Module.finrank_fin_fun] at h1
    simp only [Set.finrank, Fintype.card_fin] at h2
    omega
  refine ⟨Φ c, fun h => hc0 (htop.fintypeLinearCombination_injective (h.trans (map_zero Φ).symm)),
    ?_, congrArg Subtype.val hc⟩
  rw [Fintype.linearCombination_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i)

/-- For `α + β` no integer, `V_α ⊗ V_β` is the sum of the `V_(α + β + k)` over
`k ∈ {r - 1, r - 3, …, 1 - r}`, one of each. -/
theorem exists_tensor_decomposition {α β : ℂ} (h : ∀ n : ℤ, α + β ≠ n) :
    ∃ B : Bicone (fun k : Fin r => highestWeightModule r (α + β + r - 1 - 2 * (k : ℕ))),
      Nonempty B.IsBilimit ∧
        Nonempty (highestWeightModule r α ⊗ highestWeightModule r β ≅ B.pt) := by
  set X := highestWeightModule r α ⊗ highestWeightModule r β
  choose v hv0 hv hvE using fun k : Fin r => exists_highest_tensor (r := r) α β k.isLt
  set l : Fin r → ℂ := fun k => hwWeight r (α + β + r - 1 - 2 * (k : ℕ)) (0 : ℕ)
  have hl : Function.Injective l := fun i j e => Fin.ext (by simpa [l, hwWeight] using e)
  have hli : LinearIndependent ℂ v :=
    Module.End.eigenvectors_linearIndependent' (X.obj.action H) l hl v fun k => ⟨hv k, hv0 k⟩
  have hlint : ∀ (k : Fin r) (n : ℤ), l k ≠ n := fun k n e =>
    h (n - 2 * r + 2 + 2 * (k : ℕ)) (by simp only [l, hwWeight] at e; push_cast at e ⊢;
                                        linear_combination e)
  have hinj := injective_highestSum hli hv hvE hlint
  refine exists_bicone_of_bijective_highestSum hv hvE ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
  show Module.finrank ℂ (Fin r → Fin r → ℂ) = Module.finrank ℂ ((Fin r → ℂ) ⊗[ℂ] (Fin r → ℂ))
  simp [Module.finrank_pi_fintype]

end Canon.UnrolledWeightModule
