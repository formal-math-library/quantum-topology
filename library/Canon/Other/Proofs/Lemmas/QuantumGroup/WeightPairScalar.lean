import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Category

/-!
# Operators that are scalar on pairs of weights

A function of two weights gives an operator on a tensor product of weight representations: the
scalar `f μ ν` on the tensors of weights `μ`, `ν`.

## Main definitions

* `Canon.WeightRepresentation.pairWeightScalar`: the operator of a function of two weights.
* `Canon.WeightRepresentation.pairWeightHom`: it is a morphism when the function is periodic in
  the simple roots.
-/

open scoped TensorProduct
open CategoryTheory

noncomputable section

namespace Canon.WeightRepresentation

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ} (V W : WeightRepresentation R q)

/-- The operator that is `f μ ν` on tensors of weights `μ`, `ν`. -/
def pairWeightScalar (f : X → X → S) : Module.End S (V.space ⊗[S] W.space) :=
  TensorProduct.lift <| V.weightLift fun μ =>
    ((TensorProduct.mk S V.space W.space).compl₂ (W.weightScalar (f μ))).comp
      (V.weightSpace μ).subtype

/-- The operator on tensors of weight vectors. -/
theorem pairWeightScalar_tmul (f : X → X → S) {μ ν : X} {v : V.space} {w : W.space}
    (hv : v ∈ V.weightSpace μ) (hw : w ∈ W.weightSpace ν) :
    pairWeightScalar V W f (v ⊗ₜ w) = f μ ν • (v ⊗ₜ w) := by
  simp [pairWeightScalar, V.weightLift_apply _ hv, W.weightScalar_apply _ hw]

/-- The operator of a sum. -/
theorem pairWeightScalar_add (f g : X → X → S) :
    pairWeightScalar V W (fun μ ν => f μ ν + g μ ν) =
      pairWeightScalar V W f + pairWeightScalar V W g :=
  V.ext_tensor W fun μ ν v hv w hw => by
    simp [pairWeightScalar_tmul _ _ _ hv hw, add_smul]

/-- The operator of a multiple. -/
theorem pairWeightScalar_smul (r : S) (f : X → X → S) :
    pairWeightScalar V W (fun μ ν => r * f μ ν) = r • pairWeightScalar V W f :=
  V.ext_tensor W fun μ ν v hv w hw => by
    simp [pairWeightScalar_tmul _ _ _ hv hw, smul_smul]

/-- The operator of a product. -/
theorem pairWeightScalar_mul (f g : X → X → S) :
    pairWeightScalar V W (fun μ ν => f μ ν * g μ ν) =
      pairWeightScalar V W f * pairWeightScalar V W g :=
  V.ext_tensor W fun μ ν v hv w hw => by
    simp [pairWeightScalar_tmul _ _ _ hv hw, smul_smul, mul_comm]

/-- The operator of the constant one. -/
@[simp]
theorem pairWeightScalar_one : pairWeightScalar V W (fun _ _ => 1) = 1 :=
  V.ext_tensor W fun μ ν v hv w hw => by simp [pairWeightScalar_tmul _ _ _ hv hw]

/-- Two such operators commute. -/
theorem commute_pairWeightScalar (f g : X → X → S) :
    Commute (pairWeightScalar V W f) (pairWeightScalar V W g) :=
  V.ext_tensor W fun μ ν v hv w hw => by
    simp [pairWeightScalar_tmul _ _ _ hv hw, smul_smul, mul_comm]

/-- A map of the left factor that moves weights by a period of the function in its first argument
commutes with the operator. -/
theorem commute_rTensor_pairWeightScalar (f : X → X → S) {a : Module.End S V.space} {γ : X}
    (hf : ∀ μ ν, f (μ + γ) ν = f μ ν)
    (ha : ∀ μ, ∀ v ∈ V.weightSpace μ, a v ∈ V.weightSpace (μ + γ)) :
    Commute (a.rTensor W.space) (pairWeightScalar V W f) :=
  V.ext_tensor W fun μ ν v hv w hw => by
    simp [pairWeightScalar_tmul _ _ _ hv hw, pairWeightScalar_tmul _ _ _ (ha μ v hv) hw, hf]

/-- A map of the right factor that moves weights by a period of the function in its second
argument commutes with the operator. -/
theorem commute_lTensor_pairWeightScalar (f : X → X → S) {b : Module.End S W.space} {γ : X}
    (hf : ∀ μ ν, f μ (ν + γ) = f μ ν)
    (hb : ∀ ν, ∀ w ∈ W.weightSpace ν, b w ∈ W.weightSpace (ν + γ)) :
    Commute (b.lTensor V.space) (pairWeightScalar V W f) :=
  V.ext_tensor W fun μ ν v hv w hw => by
    simp [pairWeightScalar_tmul _ _ _ hv hw, pairWeightScalar_tmul _ _ _ hv (hb ν w hw), hf]

/-- The operator of a function that is periodic in the simple roots is a morphism. -/
def pairWeightHom (f : X → X → S) (hl : ∀ i μ ν, f (μ + R.root i) ν = f μ ν)
    (hr : ∀ i μ ν, f μ (ν + R.root i) = f μ ν) : tensor V W ⟶ tensor V W where
  toLinearMap := pairWeightScalar V W f
  map_mem l := V.tensorWeightSpace_le W
    (N := (V.tensorWeightSpace W l).comap (pairWeightScalar V W f)) fun μ ν h v hv w hw => by
      subst h
      rw [Submodule.mem_comap, pairWeightScalar_tmul _ _ _ hv hw]
      exact Submodule.smul_mem _ _ (V.tmul_mem_tensorWeightSpace W hv hw)
  comm_E i := LinearMap.congr_fun (V.ext_tensor W
    (f := pairWeightScalar V W f ∘ₗ V.tensorE W i) (g := V.tensorE W i ∘ₗ pairWeightScalar V W f)
    fun μ ν v hv w hw => by
      simp [tensorE_tmul, pairWeightScalar_tmul _ _ _ hv hw,
        pairWeightScalar_tmul _ _ _ (V.E_mem i μ v hv) hw,
        pairWeightScalar_tmul _ _ _ hv (W.E_mem i ν w hw), W.K_apply i hw,
        TensorProduct.tmul_smul, hl, hr, smul_comm (f μ ν)])
  comm_F i := LinearMap.congr_fun (V.ext_tensor W
    (f := pairWeightScalar V W f ∘ₗ V.tensorF W i) (g := V.tensorF W i ∘ₗ pairWeightScalar V W f)
    fun μ ν v hv w hw => by
      have hl' : f (μ - R.root i) ν = f μ ν := by rw [← hl i, sub_add_cancel]
      have hr' : f μ (ν - R.root i) = f μ ν := by rw [← hr i, sub_add_cancel]
      simp [tensorF_tmul, pairWeightScalar_tmul _ _ _ hv hw,
        pairWeightScalar_tmul _ _ _ (V.F_mem i μ v hv) hw,
        pairWeightScalar_tmul _ _ _ hv (W.F_mem i ν w hw), V.Kinv_apply i hv,
        TensorProduct.smul_tmul, hl', hr', smul_comm (f μ ν)])

end Canon.WeightRepresentation

end
