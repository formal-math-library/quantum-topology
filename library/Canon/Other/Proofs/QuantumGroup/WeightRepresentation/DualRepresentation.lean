import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Category
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightRepresentationSupport

/-!
# The dual representations of a weight representation

The dual of a weight representation has the opposite weights, and the operators act on it through
the antipode `S(E i) = -E i K i⁻¹`, `S(F i) = -K i F i`, or through its inverse for the dual on the
other side.

## Main definitions

* `Canon.WeightRepresentation.dual`: the dual through the antipode.
* `Canon.WeightRepresentation.leftDual`: the dual through the inverse of the antipode.
-/

open scoped TensorProduct
open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X]

namespace WeightRepresentation

variable {R : RootDatum D X} {S : Type u} [CommRing S] {q : Sˣ} (V : WeightRepresentation R q)

/-- The functionals of weight `μ`: those that vanish on every weight but `-μ`. -/
def dualWeightSpace (μ : X) : Submodule S (Module.Dual S V.space) :=
  ⨅ (ν : X) (_ : ν ≠ -μ), (V.weightSpace ν).dualAnnihilator

theorem mem_dualWeightSpace {μ : X} {φ : Module.Dual S V.space} :
    φ ∈ V.dualWeightSpace μ ↔ ∀ ν, ν ≠ -μ → ∀ v ∈ V.weightSpace ν, φ v = 0 := by
  simp [dualWeightSpace, Submodule.mem_dualAnnihilator]

theorem dualWeightSpace_indep : iSupIndep V.dualWeightSpace := fun μ => by
  refine Submodule.disjoint_def.2 fun φ hφ hφ' => V.ext_weight fun ν v hv => ?_
  rcases eq_or_ne ν (-μ) with rfl | h
  · have hle : (⨆ (l : X) (_ : l ≠ μ), V.dualWeightSpace l) ≤
        (V.weightSpace (-μ)).dualAnnihilator :=
      iSup₂_le fun l hl ψ hψ => (Submodule.mem_dualAnnihilator _).2 fun x hx =>
        V.mem_dualWeightSpace.1 hψ _ (fun e => hl (neg_inj.1 e).symm) x hx
    exact (Submodule.mem_dualAnnihilator _).1 (hle hφ') v hv
  · exact V.mem_dualWeightSpace.1 hφ ν h v hv

theorem dualMap_weightProj_mem (φ : Module.Dual S V.space) (μ : X) :
    (V.weightProj μ).dualMap φ ∈ V.dualWeightSpace (-μ) :=
  V.mem_dualWeightSpace.2 fun ν h v hv => by
    simp [V.weightProj_ne (μ := μ) (fun e => h (by rw [e, neg_neg])) hv]

theorem iSup_dualWeightSpace : ⨆ μ, V.dualWeightSpace μ = ⊤ := by
  obtain ⟨s, hs⟩ := V.exists_weights
  refine eq_top_iff.2 fun φ _ => ?_
  have e : φ = ∑ μ ∈ s, (V.weightProj μ).dualMap φ := LinearMap.ext fun v => by
    simp only [LinearMap.sum_apply, LinearMap.dualMap_apply]
    rw [← map_sum, ← LinearMap.sum_apply, V.sum_weightProj hs, Module.End.one_apply]
  rw [e]
  exact Submodule.sum_mem _ fun μ _ =>
    Submodule.mem_iSup_of_mem (-μ) (V.dualMap_weightProj_mem φ μ)

/-- The action of `E i` on functionals: the transpose of `-E i K i⁻¹`. -/
def dualE (i : I) : Module.End S (Module.Dual S V.space) := (-(V.E i * V.Kinv i)).dualMap

/-- The action of `F i` on functionals: the transpose of `-K i F i`. -/
def dualF (i : I) : Module.End S (Module.Dual S V.space) := (-(V.K i * V.F i)).dualMap

theorem dualE_mem (i : I) (μ : X) :
    ∀ φ ∈ V.dualWeightSpace μ, V.dualE i φ ∈ V.dualWeightSpace (μ + R.root i) := fun φ hφ =>
  V.mem_dualWeightSpace.2 fun ν h v hv => by
    have h' : φ (V.E i v) = 0 := V.mem_dualWeightSpace.1 hφ (ν + R.root i)
      (fun e => h (by rw [neg_add_rev, ← e]; abel)) _ (V.E_mem i ν v hv)
    simp [dualE, LinearMap.dualMap_apply, V.Kinv_apply i hv, h']

theorem dualF_mem (i : I) (μ : X) :
    ∀ φ ∈ V.dualWeightSpace μ, V.dualF i φ ∈ V.dualWeightSpace (μ - R.root i) := fun φ hφ =>
  V.mem_dualWeightSpace.2 fun ν h v hv => by
    have h' : φ (V.F i v) = 0 := V.mem_dualWeightSpace.1 hφ (ν - R.root i)
      (fun e => h (by rw [neg_sub, sub_eq_add_neg, ← e]; abel)) _ (V.F_mem i ν v hv)
    simp [dualF, LinearMap.dualMap_apply, V.K_apply i (V.F_mem i ν v hv), h']

theorem dualE_F_self (i : I) (μ : X) : ∀ φ ∈ V.dualWeightSpace μ,
    V.dualE i (V.dualF i φ) - V.dualF i (V.dualE i φ) =
      qInt (q ^ D.d i) (R.coroot i μ) • φ := fun φ hφ => V.ext_weight fun ν v hv => by
  have h₁ : (V.K i * V.F i) ((V.E i * V.Kinv i) v) = V.F i (V.E i v) := by
    simp only [Module.End.mul_apply, V.Kinv_apply i hv, map_smul]
    rw [V.K_apply i (V.F_mem i _ _ (V.E_mem i ν v hv)), add_sub_cancel_right, smul_smul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  have h₂ : (V.E i * V.Kinv i) ((V.K i * V.F i) v) = V.E i (V.F i v) := by
    rw [← Module.End.mul_apply, mul_assoc, ← mul_assoc (V.Kinv i), V.Kinv_mul_K, one_mul,
      Module.End.mul_apply]
  simp only [dualE, dualF, LinearMap.sub_apply, LinearMap.dualMap_apply, LinearMap.neg_apply,
    map_neg, neg_neg, h₁, h₂, LinearMap.smul_apply, smul_eq_mul]
  rw [← map_sub, ← neg_sub, V.E_F_self i ν v hv, map_neg, map_smul, smul_eq_mul]
  rcases eq_or_ne ν (-μ) with rfl | h
  · rw [map_neg, qInt_neg, neg_mul, neg_neg]
  · simp [V.mem_dualWeightSpace.1 hφ ν h v hv]

theorem dualE_F_ne (i j : I) (h : i ≠ j) : V.dualE i * V.dualF j = V.dualF j * V.dualE i := by
  have key : V.K j * V.F j * (V.E i * V.Kinv i) = V.E i * V.Kinv i * (V.K j * V.F j) :=
    V.ext_weight fun ν v hv => by
      have hFE : V.F j (V.E i v) = V.E i (V.F j v) :=
        (LinearMap.congr_fun (V.E_F_ne i j h) v).symm
      have hc : KValue R q j (ν + R.root i - R.root j) * (KValue R q i ν)⁻¹ =
          (KValue R q i (ν - R.root j))⁻¹ * KValue R q j (ν - R.root j) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, KValue_add, KValue_add, KValue_add, KValue_add,
          KValue_neg, KValue_neg, KValue_root j i, KValue_root i j, ← KValue_symm i j, mul_inv,
          inv_inv]
        ac_rfl
      simp only [Module.End.mul_apply, V.Kinv_apply i hv, map_smul]
      rw [V.K_apply j (V.F_mem j _ _ (V.E_mem i ν v hv)), V.K_apply j (V.F_mem j ν v hv), map_smul,
        V.Kinv_apply i (V.F_mem j ν v hv), map_smul, map_smul, smul_smul, smul_smul, hFE,
        ← Units.val_mul, ← Units.val_mul, mul_comm ((KValue R q i ν)⁻¹), hc, mul_comm]
  refine LinearMap.ext fun φ => LinearMap.ext fun v => ?_
  simp only [dualE, dualF, Module.End.mul_apply, LinearMap.dualMap_apply, LinearMap.neg_apply,
    map_neg, neg_neg]
  exact congrArg φ (LinearMap.congr_fun key v)

theorem dual_serre_E (i j : I) (h : i ≠ j) : D.quantumSerre q V.dualE i j = 0 := by
  obtain ⟨z, m, hz⟩ := D.exists_quantumSerre_mul q V.E V.Kinv i j (V.Kinv_mul_E i i)
    (V.Kinv_mul_E i j) (by rw [V.Kinv_mul_E j i, zpow_neg, zpow_neg, KValue_symm i j])
    (V.Kinv_comm i j)
  rw [V.serre_E i j h, zero_mul, smul_zero] at hz
  have h0 := congrArg (transposeAlgHom S V.space)
    (D.quantumSerre_smul_family q (fun _ => (-1 : S)) (fun l => V.E l * V.Kinv l) i j)
  rw [hz, smul_zero, map_zero] at h0
  replace h0 := (D.map_quantumSerre q (B := (Module.End S (Module.Dual S V.space))ᵐᵒᵖ)
    (transposeAlgHom S V.space) _ i j).symm.trans h0
  simp only [transposeAlgHom_apply, neg_one_smul, CartanDatum.quantumSerre_op,
    MulOpposite.op_eq_zero_iff] at h0
  rcases neg_one_pow_eq_or S (1 - D.a i j).toNat with e | e <;> rw [e] at h0
  · rwa [one_smul] at h0
  · simp at h0
    exact h0

theorem dual_serre_F (i j : I) (h : i ≠ j) : D.quantumSerre q V.dualF i j = 0 := by
  obtain ⟨z, m, hz⟩ := D.exists_quantumSerre_mul q V.F V.K i j (V.K_mul_F i i)
    (V.K_mul_F i j) (by rw [V.K_mul_F j i, zpow_neg, zpow_neg, KValue_symm i j]) (V.K_comm i j)
  rw [V.serre_F i j h, zero_mul, smul_zero] at hz
  have e : ∀ l, -(V.K l * V.F l) =
      (-(((q ^ D.d l) ^ (-D.a l l) : Sˣ) : S)) • (V.F l * V.K l) := fun l => by
    rw [V.K_mul_F l l, neg_smul]
  have h0 := congrArg (transposeAlgHom S V.space)
    (D.quantumSerre_smul_family q (fun l => -(((q ^ D.d l) ^ (-D.a l l) : Sˣ) : S))
      (fun l => V.F l * V.K l) i j)
  simp only [← e] at h0
  rw [hz, smul_zero, map_zero] at h0
  replace h0 := (D.map_quantumSerre q (B := (Module.End S (Module.Dual S V.space))ᵐᵒᵖ)
    (transposeAlgHom S V.space) _ i j).symm.trans h0
  simp only [transposeAlgHom_apply, CartanDatum.quantumSerre_op, MulOpposite.op_eq_zero_iff] at h0
  rcases neg_one_pow_eq_or S (1 - D.a i j).toNat with e' | e' <;> rw [e'] at h0
  · rwa [one_smul] at h0
  · simp at h0
    exact h0

/-- The dual: functionals, of weight `μ` when they vanish outside weight `-μ`, with `E i` and `F i`
acting as the transposes of `-E i K i⁻¹` and `-K i F i`.


-/
@[reducible]
def dual : WeightRepresentation R q where
  space := Module.Dual S V.space
  weightSpace := V.dualWeightSpace
  weightSpace_indep := V.dualWeightSpace_indep
  iSup_weightSpace := V.iSup_dualWeightSpace
  E := V.dualE
  F := V.dualF
  E_mem := V.dualE_mem
  F_mem := V.dualF_mem
  E_F_self := V.dualE_F_self
  E_F_ne := V.dualE_F_ne
  serre_E := V.dual_serre_E
  serre_F := V.dual_serre_F

/-- The representation with `E i` multiplied by `c i` and `F i` divided by it. -/
@[reducible]
def rescale (c : I → Sˣ) : WeightRepresentation R q where
  space := V.space
  weightSpace := V.weightSpace
  weightSpace_indep := V.weightSpace_indep
  iSup_weightSpace := V.iSup_weightSpace
  E i := (c i : S) • V.E i
  F i := (((c i)⁻¹ : Sˣ) : S) • V.F i
  E_mem i μ v hv := Submodule.smul_mem _ _ (V.E_mem i μ v hv)
  F_mem i μ v hv := Submodule.smul_mem _ _ (V.F_mem i μ v hv)
  E_F_self i μ v hv := by
    simp only [LinearMap.smul_apply, map_smul, smul_smul, ← Units.val_mul, mul_inv_cancel,
      inv_mul_cancel, Units.val_one, one_smul, V.E_F_self i μ v hv]
  E_F_ne i j h := by simp only [smul_mul_smul_comm, mul_comm, V.E_F_ne i j h]
  serre_E i j h := by rw [D.quantumSerre_smul_family, V.serre_E i j h, smul_zero]
  serre_F i j h := by rw [D.quantumSerre_smul_family, V.serre_F i j h, smul_zero]

/-- The left dual: functionals with the weights of `dual`, `E i` and `F i` acting as the transposes
of `-K i⁻¹ E i` and `-F i K i`, their images under the inverse of the antipode.


-/
@[reducible]
def leftDual : WeightRepresentation R q :=
  V.dual.rescale fun i => (q ^ D.d i) ^ (-D.a i i)

end WeightRepresentation

end Canon

end
