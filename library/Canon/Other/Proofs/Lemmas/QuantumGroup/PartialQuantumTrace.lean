import Canon.Other.Proofs.HopfAlgebra.Ribbon
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModuleOperator
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The partial quantum trace of an intertwiner

For modules `X` and `W` over a Hopf algebra with pivotal element `g`, an endomorphism of `X ⊗ W`
that commutes with the action through the comultiplication, followed by `g` on `W` and traced
over `W`, is an endomorphism of the module `X`.
-/

noncomputable section

open TensorProduct Coalgebra HopfAlgebra

namespace Canon

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
  (X W : Type*) [AddCommGroup X] [Module k X] [Module H X] [IsScalarTower k H X]
  [AddCommGroup W] [Module k W] [Module H W] [IsScalarTower k H W]

/-- The action of `H ⊗ H` on the tensor product of two modules over `H`. -/
def tensorPairAction : H ⊗[k] H →ₐ[k] Module.End k (X ⊗[k] W) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := X) (N := W)).comp
    (Algebra.TensorProduct.map (Algebra.lsmul k k X) (Algebra.lsmul k k W))

@[simp]
lemma tensorPairAction_tmul (a b : H) :
    tensorPairAction X W (a ⊗ₜ[k] b) =
      TensorProduct.map (Algebra.lsmul k k X a) (Algebra.lsmul k k W b) := by
  simp [tensorPairAction, Module.endTensorEndAlgHom_apply]
  rfl

variable {X W} [FiniteDimensional k X] [FiniteDimensional k W]

/-- The partial quantum trace of an intertwiner commutes with the action. -/
theorem commute_partialTraceRight_pivotal {g : H} (hg : IsPivotalElement k g)
    {M : Module.End k (X ⊗[k] W)}
    (hM : ∀ h : H, Commute M (tensorPairAction X W (comul (R := k) h))) (a : H) :
    Commute (Algebra.lsmul k k X a)
      (partialTraceRight (M * LinearMap.lTensor X (Algebra.lsmul k k W g))) := by
  set ρ : H →ₐ[k] Module.End k X := Algebra.lsmul k k X with hρ
  set σ : H →ₐ[k] Module.End k W := Algebra.lsmul k k W with hσ
  set 𝓡 := ℛ k a
  set 𝓛 := fun i => ℛ k (𝓡.left i)
  set 𝓢 := fun i => ℛ k (𝓡.right i)
  have hl : ∀ (p : Module.End k W) (q : Module.End k X),
      q.rTensor W * p.lTensor X = p.lTensor X * q.rTensor W :=
    fun p q => TensorProduct.ext' fun x y => by simp
  have hpair : ∀ p q, tensorPairAction X W (p ⊗ₜ[k] q) = (ρ p).rTensor W * (σ q).lTensor X :=
    fun p q => by
      rw [tensorPairAction_tmul]
      exact TensorProduct.ext' fun x y => by simp [hρ, hσ]
  -- `a ⊗ 1` is a combination of coproducts times elements `1 ⊗ S b`
  have hsplit : a ⊗ₜ[k] (1 : H) = ∑ i ∈ 𝓡.index,
      comul (R := k) (𝓡.left i) * ((1 : H) ⊗ₜ[k] antipode k (𝓡.right i)) := by
    have e := congrArg (TensorProduct.map LinearMap.id
      (LinearMap.mul' k H ∘ₗ TensorProduct.map LinearMap.id (antipode k)))
      (sum_tmul_tmul_eq 𝓡 𝓛 𝓢)
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.mul'_apply, ← TensorProduct.tmul_sum, sum_mul_antipode_eq_smul] at e
    rw [Finset.sum_congr rfl fun i _ => TensorProduct.tmul_smul (counit (R := k) (𝓡.right i))
      (𝓡.left i) (1 : H)] at e
    simp only [TensorProduct.smul_tmul'] at e
    rw [← TensorProduct.sum_tmul, show ∑ i ∈ 𝓡.index, counit (R := k) (𝓡.right i) • 𝓡.left i = a
      from by
        have := congrArg (TensorProduct.rid k H) (sum_tmul_counit_eq 𝓡)
        simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using this] at e
    rw [← e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (𝓛 i).eq, Finset.sum_mul]
    simp
  set z := partialTraceRight (M * (σ g).lTensor X)
  -- the left factor pulls out, the right one moves round as `S²`
  have hterm : ∀ p q r : H, partialTraceRight
      (tensorPairAction X W (p ⊗ₜ[k] q) * M * (σ (antipode k r * g)).lTensor X) =
      ρ p * partialTraceRight (M * (σ (antipode k (antipode k q * r) * g)).lTensor X) := by
    intro p q r
    rw [hpair, mul_assoc, mul_assoc ((ρ p).rTensor W), partialTraceRight_rTensor_mul,
      partialTraceRight_lTensor_comm, mul_assoc, ← LinearMap.lTensor_mul, ← map_mul, mul_assoc,
      hg.mul_eq q, ← mul_assoc, antipode_mul_antidistrib]
  show ρ a * z = z * ρ a
  symm
  calc z * ρ a = partialTraceRight (M * tensorPairAction X W (a ⊗ₜ[k] 1) * (σ g).lTensor X) := by
        rw [hpair, map_one, Module.End.one_eq_id, LinearMap.lTensor_id, ← Module.End.one_eq_id,
          mul_one, mul_assoc M, hl, ← mul_assoc, partialTraceRight_mul_rTensor]
    _ = ∑ i ∈ 𝓡.index, partialTraceRight (tensorPairAction X W (comul (R := k) (𝓡.left i)) * M *
          (σ (antipode k (𝓡.right i) * g)).lTensor X) := by
        rw [hsplit, map_sum, Finset.mul_sum, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul (tensorPairAction X W), hpair, map_one, map_mul σ, LinearMap.lTensor_mul,
          Module.End.one_eq_id,
          LinearMap.rTensor_id, ← Module.End.one_eq_id, one_mul, ← mul_assoc M, (hM _).eq]
        simp only [mul_assoc]
    _ = ∑ i ∈ 𝓡.index, ∑ j ∈ (𝓛 i).index, ρ ((𝓛 i).left j) * partialTraceRight
          (M * (σ (antipode k (antipode k ((𝓛 i).right j) * 𝓡.right i) * g)).lTensor X) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← (𝓛 i).eq, map_sum, Finset.sum_mul, Finset.sum_mul, map_sum]
        exact Finset.sum_congr rfl fun j _ => hterm _ _ _
    _ = ρ a * z := by
        set φ : H →ₗ[k] Module.End k X := (partialTraceRight ∘ₗ LinearMap.mulLeft k M ∘ₗ
          LinearMap.lTensorHom X ∘ₗ σ.toLinearMap ∘ₗ LinearMap.mulRight k g ∘ₗ antipode k) with hφ
        have hφ' : ∀ x, φ x = partialTraceRight (M * (σ (antipode k x * g)).lTensor X) :=
          fun x => rfl
        simp only [← hφ']
        have e := congrArg (TensorProduct.lift
          ((LinearMap.mul k (Module.End k X)).compl₁₂ ρ.toLinearMap
            (φ ∘ₗ LinearMap.mul' k H ∘ₗ TensorProduct.map (antipode k) LinearMap.id)))
          (sum_tmul_tmul_eq 𝓡 𝓛 𝓢)
        simp only [map_sum, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
          TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply, LinearMap.mul_apply',
          AlgHom.toLinearMap_apply] at e
        rw [e]
        simp only [← Finset.mul_sum, ← map_sum, sum_antipode_mul_eq_smul, map_smul, mul_smul_comm]
        have h1 : φ 1 = z := by rw [hφ', antipode_one, one_mul]
        simp only [h1, ← smul_mul_assoc, ← map_smul, ← Finset.sum_mul, ← map_sum]
        congr 2
        have := congrArg (TensorProduct.rid k H) (sum_tmul_counit_eq 𝓡)
        simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using this

end Canon

end
