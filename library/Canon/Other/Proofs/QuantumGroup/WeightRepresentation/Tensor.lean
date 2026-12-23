import Canon.Other.Proofs.QuantumGroup.WeightRepresentation
import Canon.Other.Proofs.Lemmas.QuantumGroup.QIntAdd
import Canon.Other.Proofs.Lemmas.QuantumGroup.Serre
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tensor products of weight representations

Weights add and the operators act through the coproduct `E ↦ E ⊗ K + 1 ⊗ E`,
`F ↦ F ⊗ 1 + K⁻¹ ⊗ F`; the unit is the ring in weight zero.
-/

open scoped TensorProduct

noncomputable section

namespace Canon

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X]

namespace WeightRepresentation

variable {R : RootDatum D X} {S : Type u} [CommRing S] {q : Sˣ}

section Tensor

variable (V W : WeightRepresentation R q)

/-- The weight space of `l` in the tensor product: the span of `v ⊗ w` for weights adding to
`l`. -/
def tensorWeightSpace (l : X) : Submodule S (V.space ⊗[S] W.space) :=
  ⨆ μ, LinearMap.range (TensorProduct.mapIncl (V.weightSpace μ) (W.weightSpace (l - μ)))

theorem tmul_mem_tensorWeightSpace {μ ν : X} {v : V.space} {w : W.space}
    (hv : v ∈ V.weightSpace μ) (hw : w ∈ W.weightSpace ν) :
    v ⊗ₜ[S] w ∈ V.tensorWeightSpace W (μ + ν) :=
  Submodule.mem_iSup_of_mem μ ⟨⟨v, hv⟩ ⊗ₜ ⟨w, by rwa [add_sub_cancel_left]⟩, rfl⟩

variable {M : Type*} [AddCommGroup M] [Module S M]

/-- Linear maps out of a tensor product that agree on tensors of weight vectors are equal. -/
theorem ext_tensor {f g : V.space ⊗[S] W.space →ₗ[S] M}
    (h : ∀ μ ν, ∀ v ∈ V.weightSpace μ, ∀ w ∈ W.weightSpace ν, f (v ⊗ₜ w) = g (v ⊗ₜ w)) :
    f = g :=
  TensorProduct.ext (V.ext_weight fun μ v hv => W.ext_weight fun ν w hw => h μ ν v hv w hw)

/-- To prove a linear condition on the weight space of `l` it suffices to check it on `v ⊗ w`. -/
theorem tensorWeightSpace_le {N : Submodule S (V.space ⊗[S] W.space)} {l : X}
    (h : ∀ μ ν, μ + ν = l → ∀ v ∈ V.weightSpace μ, ∀ w ∈ W.weightSpace ν, v ⊗ₜ w ∈ N) :
    V.tensorWeightSpace W l ≤ N := by
  refine iSup_le fun μ => ?_
  rintro _ ⟨x, rfl⟩
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v w => exact h μ _ (add_sub_cancel _ _) _ v.2 _ w.2
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

theorem iSup_tensorWeightSpace : ⨆ l, V.tensorWeightSpace W l = ⊤ := by
  refine eq_top_iff.2 fun x _ => (Submodule.Quotient.mk_eq_zero _).1 ?_
  exact LinearMap.congr_fun (V.ext_tensor W (f := Submodule.mkQ _) (g := 0) fun μ ν v hv w hw =>
    (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.mem_iSup_of_mem (μ + ν) (V.tmul_mem_tensorWeightSpace W hv hw))) x

theorem tensorWeightSpace_indep : iSupIndep (V.tensorWeightSpace W) := by
  classical
  intro l
  let proj : V.space ⊗[S] W.space →ₗ[S] V.space ⊗[S] W.space :=
    TensorProduct.lift (V.weightLift fun μ =>
      (LinearMap.lcomp S _ (W.weightScalar fun ν => if μ + ν = l then 1 else 0)).comp
        ((TensorProduct.mk S V.space W.space).comp (V.weightSpace μ).subtype))
  have hproj : ∀ μ ν, ∀ v ∈ V.weightSpace μ, ∀ w ∈ W.weightSpace ν,
      proj (v ⊗ₜ w) = if μ + ν = l then v ⊗ₜ w else 0 := fun μ ν v hv w hw => by
    simp only [proj, TensorProduct.lift.tmul, V.weightLift_apply _ hv, LinearMap.comp_apply,
      LinearMap.lcomp_apply, Submodule.coe_subtype, TensorProduct.mk_apply,
      W.weightScalar_apply _ hw]
    split_ifs <;> simp
  have h₁ : V.tensorWeightSpace W l ≤ LinearMap.ker (LinearMap.id - proj) :=
    V.tensorWeightSpace_le W fun μ ν h v hv w hw => by simp [hproj μ ν v hv w hw, h]
  have h₂ : (⨆ (l' : X) (_ : l' ≠ l), V.tensorWeightSpace W l') ≤ LinearMap.ker proj :=
    iSup₂_le fun l' hl => V.tensorWeightSpace_le W fun μ ν h v hv w hw => by
      rw [LinearMap.mem_ker, hproj μ ν v hv w hw, if_neg (fun e => hl (h ▸ e))]
  refine Submodule.disjoint_def.2 fun x hx hx' => ?_
  have e : x - proj x = 0 := h₁ hx
  rwa [LinearMap.mem_ker.1 (h₂ hx'), sub_zero] at e

/-- The action of `E i` on a tensor product. -/
def tensorE (i : I) : Module.End S (V.space ⊗[S] W.space) :=
  Module.End.rTensorAlgHom S V.space W.space (V.E i) *
      Module.End.lTensorAlgHom S W.space V.space (W.K i) +
    Module.End.lTensorAlgHom S W.space V.space (W.E i)

/-- The action of `F i` on a tensor product. -/
def tensorF (i : I) : Module.End S (V.space ⊗[S] W.space) :=
  Module.End.rTensorAlgHom S V.space W.space (V.F i) +
    Module.End.lTensorAlgHom S W.space V.space (W.F i) *
      Module.End.rTensorAlgHom S V.space W.space (V.Kinv i)

theorem tensorE_tmul (i : I) (v : V.space) (w : W.space) :
    V.tensorE W i (v ⊗ₜ w) = V.E i v ⊗ₜ W.K i w + v ⊗ₜ W.E i w :=
  rfl

theorem tensorF_tmul (i : I) (v : V.space) (w : W.space) :
    V.tensorF W i (v ⊗ₜ w) = V.F i v ⊗ₜ w + V.Kinv i v ⊗ₜ W.F i w :=
  rfl

theorem tensorE_mem (i : I) (l : X) :
    ∀ x ∈ V.tensorWeightSpace W l, V.tensorE W i x ∈ V.tensorWeightSpace W (l + R.root i) :=
  V.tensorWeightSpace_le W (N := (V.tensorWeightSpace W _).comap (V.tensorE W i))
    fun μ ν h v hv w hw => by
      subst h
      rw [Submodule.mem_comap, tensorE_tmul, W.K_apply i hw, TensorProduct.tmul_smul]
      refine add_mem (Submodule.smul_mem _ _ ?_) ?_
      · have := V.tmul_mem_tensorWeightSpace W (V.E_mem i μ v hv) hw
        rwa [add_right_comm] at this
      · have := V.tmul_mem_tensorWeightSpace W hv (W.E_mem i ν w hw)
        rwa [← add_assoc] at this

theorem tensorF_mem (i : I) (l : X) :
    ∀ x ∈ V.tensorWeightSpace W l, V.tensorF W i x ∈ V.tensorWeightSpace W (l - R.root i) :=
  V.tensorWeightSpace_le W (N := (V.tensorWeightSpace W _).comap (V.tensorF W i))
    fun μ ν h v hv w hw => by
      subst h
      rw [Submodule.mem_comap, tensorF_tmul, V.Kinv_apply i hv, ← TensorProduct.smul_tmul']
      refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
      · have := V.tmul_mem_tensorWeightSpace W (V.F_mem i μ v hv) hw
        rwa [sub_add_eq_add_sub] at this
      · have := V.tmul_mem_tensorWeightSpace W hv (W.F_mem i ν w hw)
        rwa [← add_sub_assoc] at this

theorem tensorE_F_apply (i j : I) {μ ν : X} {v : V.space} {w : W.space}
    (hv : v ∈ V.weightSpace μ) (hw : w ∈ W.weightSpace ν) :
    V.tensorE W i (V.tensorF W j (v ⊗ₜ w)) - V.tensorF W j (V.tensorE W i (v ⊗ₜ w)) =
      (KValue R q i ν : S) • ((V.E i (V.F j v) - V.F j (V.E i v)) ⊗ₜ w) +
        (((KValue R q j μ)⁻¹ : Sˣ) : S) • (v ⊗ₜ (W.E i (W.F j w) - W.F j (W.E i w))) := by
  have e₁ : (KValue R q i (ν - R.root j) : S) * (((KValue R q j μ)⁻¹ : Sˣ) : S) =
      (KValue R q i ν : S) * (((KValue R q j (μ + R.root i))⁻¹ : Sˣ) : S) := by
    rw [← Units.val_mul, ← Units.val_mul, sub_eq_add_neg, KValue_add, KValue_add, KValue_neg,
      KValue_root, KValue_root, KValue_symm i j, mul_inv_rev, mul_assoc]
  simp only [tensorE_tmul, tensorF_tmul, map_add, V.Kinv_apply j hv, W.K_apply i hw,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, W.K_apply i (W.F_mem j ν w hw),
    V.Kinv_apply j (V.E_mem i μ v hv), TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  match_scalars <;> first | ring1 | linear_combination e₁

theorem tensorE_F_self (i : I) (l : X) : ∀ x ∈ V.tensorWeightSpace W l,
    V.tensorE W i (V.tensorF W i x) - V.tensorF W i (V.tensorE W i x) =
      qInt (q ^ D.d i) (R.coroot i l) • x := fun x hx => by
  have hle : V.tensorWeightSpace W l ≤ LinearMap.ker (V.tensorE W i * V.tensorF W i -
      V.tensorF W i * V.tensorE W i - qInt (q ^ D.d i) (R.coroot i l) • LinearMap.id) :=
    V.tensorWeightSpace_le W fun μ ν h v hv w hw => by
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.mul_apply,
        LinearMap.smul_apply, LinearMap.id_apply, V.tensorE_F_apply W i i hv hw,
        V.E_F_self i μ v hv, W.E_F_self i ν w hw, ← h, map_add, qInt_add,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, KValue, zpow_neg]
      module
  exact sub_eq_zero.1 (LinearMap.mem_ker.1 (hle hx))

theorem tensorE_F_ne {i j : I} (h : i ≠ j) :
    V.tensorE W i * V.tensorF W j = V.tensorF W j * V.tensorE W i :=
  V.ext_tensor W fun μ ν v hv w hw => by
    have hV := LinearMap.congr_fun (V.E_F_ne i j h) v
    have hW := LinearMap.congr_fun (W.E_F_ne i j h) w
    simp only [Module.End.mul_apply] at hV hW ⊢
    rw [← sub_eq_zero, V.tensorE_F_apply W i j hv hw, hV, hW]
    simp

theorem tensor_serre_E {i j : I} (h : i ≠ j) : D.quantumSerre q (V.tensorE W) i j = 0 := by
  set r := Module.End.rTensorAlgHom S V.space W.space
  set l := Module.End.lTensorAlgHom S W.space V.space
  have hc : ∀ f g, Commute (r f) (l g) := fun f g => TensorProduct.ext' fun v w => rfl
  have hy : D.quantumSerre q (fun a => l (W.E a)) i j = 0 := by
    rw [← CartanDatum.map_quantumSerre, W.serre_E i j h, map_zero]
  have hx : D.quantumSerre q (fun a => r (V.E a) * l (W.K a)) i j = 0 := by
    obtain ⟨z, m, hz⟩ := D.exists_quantumSerre_mul q (fun a => r (V.E a)) (fun a => l (W.K a)) i j
      (u := 1) (w := 1) (by rw [one_smul]; exact (hc _ _).symm.eq)
      (by rw [one_smul]; exact (hc _ _).symm.eq) (by rw [one_smul]; exact (hc _ _).symm.eq)
      (by rw [← map_mul, ← map_mul, K_comm])
    rw [hz, ← CartanDatum.map_quantumSerre, V.serre_E i j h, map_zero, zero_mul, smul_zero]
  have swap : ∀ a b, r (V.E a) * l (W.K a) * l (W.E b) =
      (((q ^ D.d a) ^ D.a a b : Sˣ) : S) • (l (W.E b) * (r (V.E a) * l (W.K a))) := fun a b => by
    rw [mul_assoc, ← map_mul, K_mul_E, map_smul, map_mul, mul_smul_comm, ← mul_assoc,
      (hc _ _).eq, mul_assoc]
  change D.quantumSerre q (fun a => r (V.E a) * l (W.K a) + l (W.E a)) i j = 0
  rw [D.quantumSerre_add q _ _ h (by rw [swap, D.a_self]) (swap i j)
    (by rw [swap, KValue_symm i j]), hx, hy, add_zero]

theorem tensor_serre_F {i j : I} (h : i ≠ j) : D.quantumSerre q (V.tensorF W) i j = 0 := by
  set r := Module.End.rTensorAlgHom S V.space W.space
  set l := Module.End.lTensorAlgHom S W.space V.space
  have hc : ∀ f g, Commute (r f) (l g) := fun f g => TensorProduct.ext' fun v w => rfl
  have hy : D.quantumSerre q (fun a => r (V.F a)) i j = 0 := by
    rw [← CartanDatum.map_quantumSerre, V.serre_F i j h, map_zero]
  have hx : D.quantumSerre q (fun a => l (W.F a) * r (V.Kinv a)) i j = 0 := by
    obtain ⟨z, m, hz⟩ := D.exists_quantumSerre_mul q (fun a => l (W.F a))
      (fun a => r (V.Kinv a)) i j (u := 1) (w := 1) (by rw [one_smul]; exact (hc _ _).eq)
      (by rw [one_smul]; exact (hc _ _).eq) (by rw [one_smul]; exact (hc _ _).eq)
      (by rw [← map_mul, ← map_mul, Kinv_comm])
    rw [hz, ← CartanDatum.map_quantumSerre, W.serre_F i j h, map_zero, zero_mul, smul_zero]
  have swap : ∀ a b, l (W.F a) * r (V.Kinv a) * r (V.F b) =
      (((q ^ D.d a) ^ D.a a b : Sˣ) : S) • (r (V.F b) * (l (W.F a) * r (V.Kinv a))) := fun a b => by
    rw [mul_assoc, ← map_mul, Kinv_mul_F, map_smul, map_mul, mul_smul_comm, ← mul_assoc,
      ← (hc _ _).eq, mul_assoc]
  have e : V.tensorF W = fun a => l (W.F a) * r (V.Kinv a) + r (V.F a) :=
    funext fun a => add_comm _ _
  rw [e, D.quantumSerre_add q _ _ h (by rw [swap, D.a_self]) (swap i j)
    (by rw [swap, KValue_symm i j]), hx, hy, add_zero]

/-- The tensor product: `E i ↦ E i ⊗ K i + 1 ⊗ E i`, `F i ↦ F i ⊗ 1 + K i⁻¹ ⊗ F i`, weights
adding.


-/
@[reducible]
def tensor : WeightRepresentation R q where
  space := V.space ⊗[S] W.space
  weightSpace := V.tensorWeightSpace W
  weightSpace_indep := V.tensorWeightSpace_indep W
  iSup_weightSpace := V.iSup_tensorWeightSpace W
  E := V.tensorE W
  F := V.tensorF W
  E_mem := V.tensorE_mem W
  F_mem := V.tensorF_mem W
  E_F_self := V.tensorE_F_self W
  E_F_ne _ _ h := V.tensorE_F_ne W h
  serre_E _ _ h := V.tensor_serre_E W h
  serre_F _ _ h := V.tensor_serre_F W h

theorem K_tmul (i : I) (v : V.space) (w : W.space) :
    (V.tensor W).K i (v ⊗ₜ w) = V.K i v ⊗ₜ W.K i w :=
  LinearMap.congr_fun (V.ext_tensor W (f := (V.tensor W).K i)
    (g := TensorProduct.map (V.K i) (W.K i)) fun μ ν v hv w hw => by
      refine ((V.tensor W).K_apply i (μ := μ + ν) (V.tmul_mem_tensorWeightSpace W hv hw)).trans ?_
      change _ • (v ⊗ₜ[S] w) = TensorProduct.map _ _ (v ⊗ₜ[S] w)
      rw [TensorProduct.map_tmul, V.K_apply i hv, W.K_apply i hw, KValue_add, Units.val_mul]
      exact (TensorProduct.smul_tmul_smul _ _ v w).symm) (v ⊗ₜ w)

theorem Kinv_tmul (i : I) (v : V.space) (w : W.space) :
    (V.tensor W).Kinv i (v ⊗ₜ w) = V.Kinv i v ⊗ₜ W.Kinv i w :=
  LinearMap.congr_fun (V.ext_tensor W (f := (V.tensor W).Kinv i)
    (g := TensorProduct.map (V.Kinv i) (W.Kinv i)) fun μ ν v hv w hw => by
      refine ((V.tensor W).Kinv_apply i (μ := μ + ν)
        (V.tmul_mem_tensorWeightSpace W hv hw)).trans ?_
      change _ • (v ⊗ₜ[S] w) = TensorProduct.map _ _ (v ⊗ₜ[S] w)
      rw [TensorProduct.map_tmul, V.Kinv_apply i hv, W.Kinv_apply i hw, KValue_add, mul_inv,
        Units.val_mul]
      exact (TensorProduct.smul_tmul_smul _ _ v w).symm) (v ⊗ₜ w)

end Tensor

section Unit

variable (R q)

/-- The unit: `S` in weight `0`, with `E i` and `F i` zero. -/
@[reducible]
def unit : WeightRepresentation R q where
  space := S
  weightSpace μ := ⨆ _ : μ = 0, ⊤
  weightSpace_indep μ := by
    rcases eq_or_ne μ 0 with rfl | h
    · refine Disjoint.mono_right (iSup₂_le fun ν hν => iSup_le fun e => absurd e hν)
        disjoint_bot_right
    · exact Disjoint.mono_left (iSup_le fun e => absurd e h) disjoint_bot_left
  iSup_weightSpace := eq_top_iff.2 (le_iSup_of_le 0 (le_iSup_of_le rfl le_rfl))
  E _ := 0
  F _ := 0
  E_mem _ _ _ _ := zero_mem _
  F_mem _ _ _ _ := zero_mem _
  E_F_self i μ v hv := by
    rcases eq_or_ne μ 0 with rfl | h
    · simp [qInt, qNat]
    · have hle : (⨆ _ : μ = 0, ⊤ : Submodule S S) ≤ ⊥ := iSup_le fun e => absurd e h
      simp [(Submodule.mem_bot S).1 (hle hv)]
  E_F_ne _ _ _ := rfl
  serre_E i j _ := by simp [CartanDatum.quantumSerre]
  serre_F i j _ := by simp [CartanDatum.quantumSerre]

theorem unit_weightSpace_eq_bot {μ : X} (h : μ ≠ 0) : (unit R q).weightSpace μ = ⊥ :=
  le_bot_iff.1 (iSup_le fun e => absurd e h)

theorem mem_unit_weightSpace_zero (r : S) : r ∈ (unit R q).weightSpace 0 :=
  Submodule.mem_iSup_of_mem rfl Submodule.mem_top

theorem unit_K (i : I) (r : S) : (unit R q).K i r = r := by
  rw [(unit R q).K_apply i (mem_unit_weightSpace_zero R q r), KValue_zero]
  exact one_smul S r

theorem unit_Kinv (i : I) (r : S) : (unit R q).Kinv i r = r := by
  rw [(unit R q).Kinv_apply i (mem_unit_weightSpace_zero R q r), KValue_zero, inv_one]
  exact one_smul S r

end Unit

end WeightRepresentation

end Canon

end
