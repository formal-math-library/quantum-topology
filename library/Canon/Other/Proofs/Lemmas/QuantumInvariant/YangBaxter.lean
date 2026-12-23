import Canon.Other.Proofs.Braid.Markov
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PartialTrace
import Canon.Other.Proofs.QuantumInvariant.YangBaxter
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.Tactic.Module

/-!
# Invariance of Turaev's number under Markov moves
-/

open TensorProduct Function

namespace Canon.EnhancedYangBaxterOperator

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] [Module.Free k V]
  [Module.Finite k V] (e : EnhancedYangBaxterOperator k V) {n : ℕ}

omit [Module.Finite k V] in
theorem free_tensorPower (n : ℕ) : Module.Free k (⨂[k] _ : Fin n, V) :=
  .of_basis (Basis.piTensorProduct fun _ => Module.Free.chooseBasis k V)

attribute [local instance] free_tensorPower

theorem commute_braidRep_map (β : BraidGroup n) :
    Commute (e.braidRep n β : Module.End k (⨂[k] _ : Fin n, V))
      (PiTensorProduct.map fun _ => e.μ.toLinearMap) := by
  induction β using BraidGroup.induction_on with
  | one => simp [Commute.one_left]
  | σ_mul i β ih =>
    rw [map_mul, Units.val_mul]
    exact (commute_pairMap_map e i).mul_left ih
  | inv_σ_mul i β ih =>
    rw [map_mul, map_inv, Units.val_mul]
    exact (commute_pairMap_map e i).units_inv_left.mul_left ih
where
  commute_pairMap_map (e : EnhancedYangBaxterOperator k V) (i : Fin (n - 1)) :
      Commute (e.braidRep n (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin n, V))
        (PiTensorProduct.map fun _ => e.μ.toLinearMap) := by
    rw [braidRep_σ]
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, PiTensorProduct.map_tprod,
      pairMap_tprod]
    have h : e.R.toLinearMap (TensorProduct.map e.μ.toLinearMap e.μ.toLinearMap
        (v (BraidGroup.left i) ⊗ₜ v (BraidGroup.right i))) = _ :=
      LinearMap.congr_fun e.commute_map _
    rw [TensorProduct.map_tmul, Module.End.mul_apply] at h
    rw [h]
    generalize e.R.toLinearMap (v (BraidGroup.left i) ⊗ₜ v (BraidGroup.right i)) = a
    induction a with
    | zero => simp only [map_zero]
    | tmul x y =>
      rw [TensorProduct.map_tmul, insertPair_tmul, insertPair_tmul, PiTensorProduct.map_tprod]
      refine congrArg _ (funext fun l => ?_)
      rcases eq_or_ne l (BraidGroup.right i) with rfl | hr
      · simp
      rcases eq_or_ne l (BraidGroup.left i) with rfl | hl
      · simp [update_of_ne hr]
      simp [update_of_ne hr, update_of_ne hl]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- Turaev's number is unchanged by conjugation. -/
theorem invariant_conj (α β : BraidGroup n) : e.invariant (α⁻¹ * β * α) = e.invariant β := by
  have hw : BraidGroup.exponentSum (α⁻¹ * β * α) = BraidGroup.exponentSum β := by
    rw [map_mul, map_mul, map_inv, mul_comm _ (BraidGroup.exponentSum β), inv_mul_cancel_right]
  unfold invariant
  rw [hw]
  congr 1
  simp only [map_mul (e.braidRep n), map_inv (e.braidRep n), Units.val_mul, mul_assoc]
  rw [(e.commute_braidRep_map α).eq, ← mul_assoc, ← mul_assoc, LinearMap.trace_mul_cycle,
    ← mul_assoc]
  simp

/-- The tensor power on one place more splits off its last factor. -/
noncomputable def snocEquiv (n : ℕ) :
    (⨂[k] _ : Fin (n + 1), V) ≃ₗ[k] (⨂[k] _ : Fin n, V) ⊗[k] V :=
  PiTensorProduct.reindex k (fun _ => V) finSumFinEquiv.symm ≪≫ₗ
    (PiTensorProduct.tmulEquiv k V).symm ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl k _) (PiTensorProduct.subsingletonEquiv 0)

omit [Module.Free k V] [Module.Finite k V] in
theorem snocEquiv_tprod (v : Fin (n + 1) → V) :
    snocEquiv n (PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k (Fin.init v) ⊗ₜ v (Fin.last n) := by
  simp [snocEquiv, Fin.init_def]
  rfl

omit [Module.Free k V] [Module.Finite k V] in
theorem snocEquiv_insertPair {i j : Fin n} (h : i ≠ j) (v : Fin (n + 1) → V) (a : V ⊗[k] V) :
    snocEquiv n (insertPair (by simpa using h : i.castSucc ≠ j.castSucc) v a) =
      insertPair h (Fin.init v) a ⊗ₜ v (Fin.last n) := by
  induction a with
  | zero => simp
  | tmul x y => simp [snocEquiv_tprod, Fin.init_update_castSucc,
      update_of_ne (Fin.castSucc_ne_last _).symm]
  | add x y hx hy => simp [add_tmul, hx, hy]

theorem conj_eq_of_comp_eq {M N : Type*} [AddCommMonoid M] [Module k M] [AddCommMonoid N]
    [Module k N] (E : M ≃ₗ[k] N) (f : Module.End k M) (g : Module.End k N)
    (h : E.toLinearMap ∘ₗ f = g ∘ₗ E.toLinearMap) : E.conj f = g := by
  refine LinearMap.ext fun x => ?_
  rw [LinearEquiv.conj_apply_apply]
  simpa using LinearMap.congr_fun h (E.symm x)

theorem conj_conj_eq_of_comp_eq {M N P : Type*} [AddCommMonoid M] [Module k M] [AddCommMonoid N]
    [Module k N] [AddCommMonoid P] [Module k P] (E : M ≃ₗ[k] N) (E' : N ≃ₗ[k] P)
        (f : Module.End k M)
    (g : Module.End k P) (h : (E.trans E').toLinearMap ∘ₗ f = g ∘ₗ (E.trans E').toLinearMap) :
    E'.conj (E.conj f) = g := by
  rw [← conj_eq_of_comp_eq (E.trans E') f g h]
  exact LinearMap.ext fun x => by simp [LinearEquiv.conj_apply_apply]

omit [Module.Free k V] [Module.Finite k V] in
/-- Representations by one operator on neighbouring places agree with the inclusion of strands. -/
theorem snocEquiv_conj_inclusion {c : Module.End k (V ⊗[k] V)}
    {ρ : BraidGroup n →* (Module.End k (⨂[k] _ : Fin n, V))ˣ}
    {ρ' : BraidGroup (n + 1) →* (Module.End k (⨂[k] _ : Fin (n + 1), V))ˣ}
    (hρ : ∀ i, (ρ (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin n, V)) =
      pairMap c (left_ne_right i))
    (hρ' : ∀ i, (ρ' (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin (n + 1), V)) =
      pairMap c (left_ne_right i)) (β : BraidGroup n) :
    (snocEquiv n).conj (ρ' (BraidGroup.inclusion n.le_succ β)).val =
      LinearMap.rTensor V (ρ β).val := by
  let f : BraidGroup n →* Module.End k ((⨂[k] _ : Fin n, V) ⊗[k] V) :=
    ((snocEquiv n).conjAlgEquiv k).toMonoidHom.comp <| (Units.coeHom _).comp <|
      ρ'.comp (BraidGroup.inclusion n.le_succ)
  let g : BraidGroup n →* Module.End k ((⨂[k] _ : Fin n, V) ⊗[k] V) :=
    (Module.End.rTensorAlgHom k (⨂[k] _ : Fin n, V) V).toMonoidHom.comp <|
      (Units.coeHom _).comp ρ
  suffices f.toHomUnits = g.toHomUnits from congrArg Units.val (DFunLike.congr_fun this β)
  refine BraidGroup.hom_ext fun i => Units.ext ?_
  show (snocEquiv n).conj (ρ' (BraidGroup.inclusion n.le_succ (BraidGroup.σ i))).val =
    LinearMap.rTensor V (ρ (BraidGroup.σ i)).val
  rw [BraidGroup.inclusion_σ, hρ, hρ']
  refine conj_eq_of_comp_eq _ _ _ ?_
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    pairMap_tprod, snocEquiv_tprod, LinearMap.rTensor_tmul]
  exact snocEquiv_insertPair (left_ne_right i) v _

theorem snocEquiv_conj_braidRep_inclusion (β : BraidGroup n) :
    (snocEquiv n).conj (e.braidRep (n + 1) (BraidGroup.inclusion n.le_succ β)).val =
      LinearMap.rTensor V (e.braidRep n β).val :=
  snocEquiv_conj_inclusion (fun i => e.braidRep_σ i) (fun i => e.braidRep_σ i) β

omit [Module.Free k V] [Module.Finite k V] in
theorem snocEquiv_conj_map (f : Fin (n + 1) → Module.End k V) :
    (snocEquiv n).conj (PiTensorProduct.map f) =
      TensorProduct.map (PiTensorProduct.map fun i => f i.castSucc) (f (Fin.last n)) := by
  refine conj_eq_of_comp_eq _ _ _ ?_
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.map_tprod, snocEquiv_tprod, TensorProduct.map_tmul]
  rfl

theorem snocEquiv_conj_map_mu :
    (snocEquiv n).conj (PiTensorProduct.map fun _ => e.μ.toLinearMap) =
      TensorProduct.map (PiTensorProduct.map fun _ => e.μ.toLinearMap) e.μ.toLinearMap :=
  snocEquiv_conj_map fun _ => e.μ.toLinearMap

omit [Module.Free k V] [Module.Finite k V] in
theorem snocEquiv_snocEquiv_pairMap (T : Module.End k (V ⊗[k] V))
    (h : (Fin.last n).castSucc ≠ Fin.last (n + 1)) :
    (TensorProduct.congr (snocEquiv n) (LinearEquiv.refl k V)).conj
        ((snocEquiv (n + 1)).conj (pairMap T h)) =
      (TensorProduct.assoc k (⨂[k] _ : Fin n, V) V V).symm.conj (T.lTensor _) := by
  refine conj_conj_eq_of_comp_eq (snocEquiv (k := k) (V := V) (n + 1))
    (TensorProduct.congr (snocEquiv (k := k) (V := V) n) (LinearEquiv.refl k V)) _ _ ?_
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    pairMap_tprod, LinearEquiv.trans_apply, snocEquiv_tprod, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply,
    LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, TensorProduct.assoc_tmul,
    LinearMap.lTensor_tmul]
  rw [show Fin.init v (Fin.last n) = v (Fin.last n).castSucc from rfl]
  generalize T (v (Fin.last n).castSucc ⊗ₜ[k] v (Fin.last (n + 1))) = a
  induction a with
  | zero => simp
  | tmul x y =>
    simp [snocEquiv_tprod, Fin.init_update_castSucc, Fin.init_update_last]
  | add x y hx hy => simp [tmul_add, hx, hy]

/-- The partial trace of an operator on the last two places acts on the place before the last. -/
theorem partialTraceRight_pairMap_last (T : Module.End k (V ⊗[k] V)) (M : Module.End k V)
    (h : (Fin.last n).castSucc ≠ Fin.last (n + 1)) :
    partialTraceRight ((snocEquiv (n + 1)).conj (pairMap T h) * M.lTensor _) =
      (snocEquiv n).symm.conj
        ((partialTraceRight (T ∘ₗ M.lTensor V)).lTensor (⨂[k] _ : Fin n, V)) := by
  let W := ⨂[k] _ : Fin n, V
  let E := TensorProduct.congr (snocEquiv (k := k) (V := V) n) (LinearEquiv.refl k V)
  have hc : M.lTensor _ = E.symm.conj
      ((TensorProduct.assoc k W V V).symm.conj ((M.lTensor V).lTensor W)) := by
    refine TensorProduct.ext' fun x y => ?_
    rw [LinearEquiv.conj_apply_apply]
    simp only [E, LinearEquiv.symm_symm, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
    rw [LinearMap.lTensor_tmul,
      show x ⊗ₜ[k] M y = E.symm (snocEquiv n x ⊗ₜ M y) by simp [E]]
    refine congrArg E.symm ?_
    generalize snocEquiv n x = z
    induction z with
    | zero => simp
    | tmul a b => simp [LinearEquiv.conj_apply_apply]
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  have hs : (snocEquiv (n + 1)).conj (pairMap T h) = E.symm.conj
      ((TensorProduct.assoc k W V V).symm.conj (T.lTensor W)) := by
    rw [← snocEquiv_snocEquiv_pairMap _ h]
    exact (LinearEquiv.symm_apply_apply E.conj _).symm
  rw [hs, hc, Module.End.mul_eq_comp, ← LinearEquiv.conj_comp, ← LinearEquiv.conj_comp,
    ← LinearMap.lTensor_comp,
    show E.symm = TensorProduct.congr (snocEquiv (k := k) (V := V) n).symm
      (LinearEquiv.refl k V) from rfl,
    partialTraceRight_congr_left, partialTraceRight_assoc_lTensor]

/-- A stabilisation against maps `f` on the places: if the partial trace of the operator against
the last map is `θ` on the map before it, the trace is multiplied by `θ`. -/
theorem trace_mul_pairMap_last (X : Module.End k (⨂[k] _ : Fin (n + 1), V))
    (T : Module.End k (V ⊗[k] V)) (f : Fin (n + 2) → Module.End k V) (θ : k)
    (hT : partialTraceRight (T ∘ₗ (f (Fin.last (n + 1))).lTensor V) * f (Fin.last n).castSucc =
      θ • f (Fin.last n).castSucc) (h : (Fin.last n).castSucc ≠ Fin.last (n + 1)) :
    LinearMap.trace k (⨂[k] _ : Fin (n + 2), V)
        ((snocEquiv (n + 1)).symm.conj (LinearMap.rTensor V X) * pairMap T h *
          PiTensorProduct.map f) =
      θ * LinearMap.trace k (⨂[k] _ : Fin (n + 1), V)
        (X * PiTensorProduct.map fun i => f i.castSucc) := by
  have hF : (PiTensorProduct.map fun i : Fin (n + 1) => f i.castSucc) =
      (snocEquiv n).symm.conj (TensorProduct.map
        (PiTensorProduct.map fun i : Fin n => f i.castSucc.castSucc)
        (f (Fin.last n).castSucc)) := by
    rw [← snocEquiv_conj_map fun i : Fin (n + 1) => f i.castSucc]
    exact (LinearEquiv.symm_apply_apply (snocEquiv n).conj _).symm
  have hY : partialTraceRight ((snocEquiv (n + 1)).conj (pairMap T h) *
      (f (Fin.last (n + 1))).lTensor _) * (PiTensorProduct.map fun i => f i.castSucc) =
      θ • PiTensorProduct.map fun i => f i.castSucc := by
    rw [partialTraceRight_pairMap_last, hF, Module.End.mul_eq_comp, ← LinearEquiv.conj_comp,
      LinearMap.lTensor_comp_map, ← Module.End.mul_eq_comp, hT, ← map_smul,
      TensorProduct.map_smul_right]
  rw [← LinearMap.trace_conj' _ (snocEquiv (n + 1)), Module.End.mul_eq_comp,
    Module.End.mul_eq_comp, LinearEquiv.conj_comp, LinearEquiv.conj_comp, snocEquiv_conj_map,
    show (snocEquiv (n + 1)).conj ((snocEquiv (n + 1)).symm.conj (LinearMap.rTensor V X)) =
      LinearMap.rTensor V X from LinearEquiv.apply_symm_apply (snocEquiv (n + 1)).conj _,
    ← LinearMap.lTensor_comp_rTensor,
    ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, mul_assoc,
    trace_rTensor_mul, ← mul_assoc _ (LinearMap.lTensor _ _), partialTraceRight_mul_rTensor, hY,
    mul_smul_comm, map_smul, smul_eq_mul]

theorem trace_stabilization (β : BraidGroup (n + 1)) (T : (V ⊗[k] V) ≃ₗ[k] V ⊗[k] V) (c : k)
    (hT : partialTraceRight (T.toLinearMap ∘ₗ e.μ.toLinearMap.lTensor V) = c • 1)
    (h : (Fin.last n).castSucc ≠ Fin.last (n + 1)) :
    LinearMap.trace k (⨂[k] _ : Fin (n + 2), V)
        ((e.braidRep (n + 2) (BraidGroup.inclusion (n + 1).le_succ β)).val *
          pairMap T.toLinearMap h * PiTensorProduct.map fun _ => e.μ.toLinearMap) =
      c * LinearMap.trace k (⨂[k] _ : Fin (n + 1), V)
        ((e.braidRep (n + 1) β).val * PiTensorProduct.map fun _ => e.μ.toLinearMap) := by
  rw [← LinearEquiv.symm_apply_apply (snocEquiv (n + 1)).conj
      (e.braidRep (n + 2) (BraidGroup.inclusion (n + 1).le_succ β)).val,
    snocEquiv_conj_braidRep_inclusion]
  exact trace_mul_pairMap_last _ _ (fun _ => e.μ.toLinearMap) c
    (by rw [hT, smul_one_mul]) h

/-- Turaev's number is unchanged by a stabilisation of either sign. -/
theorem invariant_stabilization (hn : 0 < n) (β : BraidGroup n) (positive : Bool) :
    e.invariant (BraidGroup.stabilization hn β positive) = e.invariant β := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h : (Fin.last n).castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last _
  have hs : (e.braidRep (n + 2) (BraidGroup.σ (Fin.last n))).val = pairMap e.R.toLinearMap h :=
    e.braidRep_σ _
  have hs' : (e.braidRep (n + 2) (BraidGroup.σ (Fin.last n))⁻¹).val =
      pairMap e.R.symm.toLinearMap h := by
    rw [map_inv]
    exact Units.inv_eq_of_mul_eq_one_right (by
      rw [hs, ← pairMap_mul, Module.End.mul_eq_comp, LinearEquiv.comp_coe,
          LinearEquiv.symm_trans_self]
      exact pairMap_one h)
  have hw : BraidGroup.exponentSum (BraidGroup.inclusion (n + 1).le_succ β) =
      BraidGroup.exponentSum β := by
    rw [← MonoidHom.comp_apply]
    congr 1
    exact BraidGroup.hom_ext fun i => by simp
  cases positive
  · rw [show BraidGroup.stabilization hn β false =
      BraidGroup.inclusion (n + 1).le_succ β * (BraidGroup.σ (Fin.last n))⁻¹ from rfl]
    rw [invariant, invariant, map_mul BraidGroup.exponentSum, map_mul (e.braidRep _),
      map_inv BraidGroup.exponentSum, hw, BraidGroup.exponentSum_σ, Units.val_mul, Units.val_mul,
          hs',
      e.trace_stabilization β _ _ e.partialTrace_R_symm h, ← mul_assoc, ← Units.val_mul]
    congr 1
    rw [← Units.val_mul]
    congr 1
    apply Additive.ofMul.injective
    simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, pow_succ, ofMul_mul, ofMul_inv, ofMul_zpow,
      neg_add, neg_neg, neg_smul]
    module
  · rw [show BraidGroup.stabilization hn β true =
      BraidGroup.inclusion (n + 1).le_succ β * BraidGroup.σ (Fin.last n) from rfl]
    rw [invariant, invariant, map_mul BraidGroup.exponentSum, map_mul (e.braidRep _), hw,
      BraidGroup.exponentSum_σ, Units.val_mul, Units.val_mul, hs,
      e.trace_stabilization β _ _ e.partialTrace_R h, ← mul_assoc, ← Units.val_mul]
    congr 1
    rw [← Units.val_mul]
    congr 1
    apply Additive.ofMul.injective
    simp only [toAdd_mul, toAdd_ofAdd, pow_succ, ofMul_mul, ofMul_inv, ofMul_zpow,
      neg_add, neg_smul]
    module

theorem invariant_eq_of_markovMove {x y : Σ n, BraidGroup n} (h : BraidGroup.MarkovMove x y) :
    e.invariant x.2 = e.invariant y.2 := by
  induction h with
  | conjugation α β => exact (e.invariant_conj α β).symm
  | stabilization hn β positive => exact (e.invariant_stabilization hn β positive).symm
  | destabilization hn β positive => exact e.invariant_stabilization hn β positive

/-- Markov-equivalent braids have equal Turaev numbers. -/
theorem invariant_eq_of_markovEquivalent {m : ℕ} {β : BraidGroup m} {γ : BraidGroup n}
    (h : BraidGroup.MarkovEquivalent β γ) : e.invariant β = e.invariant γ := by
  have hf : ∀ x y : Σ n, BraidGroup n, Relation.EqvGen BraidGroup.MarkovMove x y →
      e.invariant x.2 = e.invariant y.2 := by
    intro x y hxy
    induction hxy with
    | rel x y hxy => exact e.invariant_eq_of_markovMove hxy
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  exact hf ⟨m, β⟩ ⟨n, γ⟩ h

end Canon.EnhancedYangBaxterOperator
