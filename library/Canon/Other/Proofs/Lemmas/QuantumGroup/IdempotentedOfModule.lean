import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedAction
import Canon.Other.Proofs.QuantumGroup.Basic

/-!
# Modules of the quantum group give actions of the idempotented quantum group

On a module of `U_q` the common eigenspaces of the `K_i` with eigenvalues `q_i ^ ⟨h_i, ν⟩` satisfy
the relations of `U̇`. The root datum of `U_q` may differ from that of `U̇`, as long as the
Cartan datum is the same.
-/

noncomputable section

namespace Canon

namespace RootDatum

variable {I X : Type*} [AddCommGroup X] {D : CartanDatum I} (R : RootDatum D X)
variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
variable {X' : Type*} [AddCommGroup X'] {R' : RootDatum D X'}
variable (ρ : QuantumGroup R' qVar →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) V)

/-- The vectors on which every `K_i` is `q_i ^ ⟨h_i, ν⟩`. -/
def kEigenspace (ν : X) : Submodule (RatFunc ℚ) V :=
  ⨅ i, LinearMap.ker (ρ (QuantumGroup.Ki i) -
    (((qVar ^ D.d i) ^ R.coroot i ν : (RatFunc ℚ)ˣ) : RatFunc ℚ) • 1)

lemma mem_kEigenspace {ν : X} {v : V} : v ∈ R.kEigenspace ρ ν ↔ ∀ i, ρ (QuantumGroup.Ki i) v =
    (((qVar ^ D.d i) ^ R.coroot i ν : (RatFunc ℚ)ˣ) : RatFunc ℚ) • v := by
  simp [kEigenspace, sub_eq_zero]

/-- The operator of a signed index on a module of the quantum group. -/
def generatorOp : SignedIndex I → Module.End (RatFunc ℚ) V
  | .pos i => ρ (QuantumGroup.E i)
  | .neg i => ρ (QuantumGroup.F i)

lemma generatorOp_mem {ν : X} (s : SignedIndex I) {v : V} (hv : v ∈ R.kEigenspace ρ ν) :
    generatorOp ρ s v ∈ R.kEigenspace ρ (R.signedRoot s + ν) := by
  rw [mem_kEigenspace] at hv ⊢
  intro i
  rcases s with j | j
  · have h := DFunLike.congr_fun (congrArg ρ (QuantumGroup.Ki_mul_E (R := R') (q := qVar) i j)) v
    simp only [map_mul, map_smul, Module.End.mul_apply, LinearMap.smul_apply, hv i] at h
    change ρ (QuantumGroup.Ki i) (ρ (QuantumGroup.E j) v) = _ • ρ (QuantumGroup.E j) v
    rw [h, smul_smul, ← Units.val_mul, ← zpow_add]
    simp [signedRoot_pos, R.coroot_root]
  · have h := DFunLike.congr_fun (congrArg ρ (QuantumGroup.Ki_mul_F (R := R') (q := qVar) i j)) v
    simp only [map_mul, map_smul, Module.End.mul_apply, LinearMap.smul_apply, hv i] at h
    change ρ (QuantumGroup.Ki i) (ρ (QuantumGroup.F j) v) = _ • ρ (QuantumGroup.F j) v
    rw [h, smul_smul, ← Units.val_mul, ← zpow_add]
    simp [signedRoot_neg, R.coroot_root]

/-- The action of `U̇` on a module of the quantum group. -/
def ofModule : R.UdotAction V where
  space := R.kEigenspace ρ
  op := generatorOp ρ
  op_mem s _ _ hv := R.generatorOp_mem ρ s hv
  relation ν r hr v hv := by
    rw [mem_kEigenspace] at hv
    cases hr with
    | commute i j h =>
      simp [evalWord_word, generatorOp, ← map_mul,
        QuantumGroup.E_mul_F_of_ne h]
    | commutator i =>
      have hq := fun n hn => qVar_pow_zpow_ne_one (D.d_pos i).ne' (n := n) hn
      set Q := qVar ^ D.d i
      have hd : ((Q : RatFunc ℚ) - ((Q⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)) ≠ 0 := fun h =>
        hq 2 (by norm_num) (by
          rw [sub_eq_zero, Units.val_inj, eq_inv_iff_mul_eq_one] at h
          rwa [zpow_two])
      have hK : ρ (QuantumGroup.K (-R'.root i)) v =
          ((Q ^ (-R.coroot i ν) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • v := by
        have h1 := congrArg (ρ (QuantumGroup.K (-R'.root i))) (hv i)
        rw [map_smul, ← Module.End.mul_apply, ← map_mul, QuantumGroup.Ki_eq,
          QuantumGroup.K_neg_mul_K, map_one, Module.End.one_apply] at h1
        conv_rhs => rw [h1, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
          Units.val_one, one_smul]
      have h := DFunLike.congr_fun
        (congrArg ρ (QuantumGroup.E_mul_F_self (R := R') (q := qVar) i)) v
      simp only [map_sub, map_smul, map_mul, Module.End.mul_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, hK, hv i, ← sub_smul, smul_smul] at h
      rw [← sub_inv_mul_qInt, ← mul_assoc, inv_mul_cancel₀ hd, one_mul] at h
      simp only [map_sub, map_smul, map_one, evalWord_word, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.mul_apply, Module.End.one_apply, generatorOp]
      rw [h, sub_self]
    | serrePos i j h =>
      have e := congrArg ρ (QuantumGroup.quantumSerre_E (R := R') (q := qVar) h)
      rw [CartanDatum.map_quantumSerre, map_zero] at e
      simp [CartanDatum.map_quantumSerre, evalWord_word, generatorOp, e]
    | serreNeg i j h =>
      have e := congrArg ρ (QuantumGroup.quantumSerre_F (R := R') (q := qVar) h)
      rw [CartanDatum.map_quantumSerre, map_zero] at e
      simp [CartanDatum.map_quantumSerre, evalWord_word, generatorOp, e]

end RootDatum

end Canon
