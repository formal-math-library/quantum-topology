import Canon.Other.Proofs.QuantumGroup.Bar
import Canon.Other.Proofs.QuantumGroup.HighestWeightModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.ContravariantRelations
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Polarisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Grading

/-!
# The q-Shapovalov form

The `q`-antilinear antiautomorphism `τ` of the quantum group and, on every integrable highest
weight module, the sesquilinear form with value one at the highest weight vector for which `τ u`
is adjoint to `u`.

## Main definitions

* `Canon.QuantumGroup.tau`
* `Canon.QuantumGroup.shapovalovForm`
-/

noncomputable section

open MulOpposite

namespace Canon.QuantumGroup

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] {R : RootDatum D X}

variable (R) in
/-- The linear part of `τ`: the antiautomorphism with `E_i ↦ q_i⁻¹ K_i⁻¹ F_i`,
`F_i ↦ q_i⁻¹ K_i E_i` and `K γ` fixed. -/
def contravariantHom : QuantumGroup R qVar →ₐ[RatFunc ℚ] (QuantumGroup R qVar)ᵐᵒᵖ :=
  lift _ _ _ (contravariant_rel (R := R) (q := qVar))

variable (R) in
/-- The antiautomorphism `τ` of `U_q`: it is `q`-antilinear, with `τ(E_i) = q_i⁻¹ K_i⁻¹ F_i`,
`τ(F_i) = q_i⁻¹ K_i E_i` and `τ(K γ) = K (-γ)`.


-/
def tau : QuantumGroup R qVar →+* (QuantumGroup R qVar)ᵐᵒᵖ :=
  (contravariantHom R).toRingHom.comp bar

@[simp] lemma tau_E (i : I) : tau R (E i) =
    op ((((qVar ^ D.d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
      ((K (-R.root i) : QuantumGroup R qVar) * F i)) := by
  simp [tau, contravariantHom]

@[simp] lemma tau_F (i : I) : tau R (F i) =
    op ((((qVar ^ D.d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
      ((Ki i : QuantumGroup R qVar) * E i)) := by
  simp [tau, contravariantHom]

@[simp] lemma tau_K (γ : X) : tau R (K γ) = op (K (-γ) : QuantumGroup R qVar) := by
  simp [tau, contravariantHom]

lemma tau_algebraMap (c : RatFunc ℚ) :
    tau R (algebraMap (RatFunc ℚ) (QuantumGroup R qVar) c) = algebraMap _ _ (barQ c) := by
  simp [tau]

lemma tau_smul (c : RatFunc ℚ) (u : QuantumGroup R qVar) :
    (tau R (c • u)).unop = barQ c • (tau R u).unop := by
  rw [Algebra.smul_def, map_mul, tau_algebraMap, unop_mul, algebraMap_apply, unop_op,
    ← Algebra.commutes, ← Algebra.smul_def]

variable (n : I → ℕ)

variable (D) in
/-- The coefficient of `v_λ` in a vector of `V(λ)`. -/
def highestCoefficient : HighestWeightModule D n →ₗ[RatFunc ℚ] RatFunc ℚ :=
  polarisation D n (highestWeightVector D n)

variable {n}

/-- The contravariant antiautomorphism gives adjoints for the polarisation. -/
lemma polarisation_smul (u : QuantumGroup D.rootLattice qVar)
    (v w : HighestWeightModule D n) :
    polarisation D n (u • v) w =
      polarisation D n v ((contravariantHom D.rootLattice u).unop • w) := by
  induction u using induction_generators generalizing v w with
  | algebraMap r => simp [algebraMap_smul]
  | F i =>
    rw [polarisation_F_smul, contravariantHom, lift_F, unop_op, Ki_mul_E, D.a_self, smul_smul,
      ← Units.val_mul, ← zpow_neg_one, ← zpow_add, show (-1 : ℤ) + 2 = 1 by norm_num, zpow_one,
      adjointF]
  | K γ => rw [polarisation_K_smul, contravariantHom, lift_K, unop_op]
  | E i =>
    rw [contravariantHom, lift_E, unop_op, smul_assoc, LinearMap.map_smul (polarisation D n v),
      mul_smul, ← polarisation_K_smul, polarisation_comm (_ • v), polarisation_comm (_ • v),
      polarisation_F_smul, adjointF, smul_assoc, LinearMap.map_smul (polarisation D n w),
      smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, mul_smul,
      ← mul_smul (Ki i), Ki_eq, K_mul_K_neg, one_smul]
  | mul a b ha hb => rw [mul_smul, ha, hb, map_mul, unop_mul, mul_smul]
  | add a b ha hb => simp [add_smul, ha, hb]

/-- The value of the form on a vector `u v_λ`, read through the bar involution. -/
lemma highestCoefficient_tau_smul (u : QuantumGroup D.rootLattice qVar)
    (w : HighestWeightModule D n) :
    highestCoefficient D n ((tau D.rootLattice u).unop • w) =
      polarisation D n (highestWeightBar D n (HighestWeightModule.mk D n u)) w := by
  rw [highestWeightBar_mk, HighestWeightModule.mk_eq_smul, polarisation_smul]
  rfl

variable (D n)

/-- The map `u ↦ (w ↦ ε(τ(u) w))`, `ε` the coefficient of `v_λ`. -/
def shapovalovAux :
    QuantumGroup D.rootLattice qVar →+ HighestWeightModule D n →ₗ[RatFunc ℚ] RatFunc ℚ where
  toFun u := highestCoefficient D n ∘ₗ
    Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) _ (tau D.rootLattice u).unop
  map_zero' := by simp
  map_add' u v := by ext; simp

lemma shapovalovAux_eq_zero {u : QuantumGroup D.rootLattice qVar}
    (hu : u ∈ highestWeightIdeal D n) : shapovalovAux D n u = 0 :=
  LinearMap.ext fun w => (highestCoefficient_tau_smul u w).trans <| by
    rw [HighestWeightModule.mk_eq_zero hu, map_zero, LinearMap.map_zero₂]; rfl

/-- The q-Shapovalov form of `V(λ)`: the sesquilinear form given by
`⟨u v_λ, w⟩ = ε(τ(u) w)`, `ε` the coefficient of `v_λ`, so that `⟨v_λ, v_λ⟩ = 1` and
`⟨u v, w⟩ = ⟨v, τ(u) w⟩`; it is antilinear in the first argument and linear in the second.


-/
def shapovalovForm : HighestWeightModule D n →ₛₗ[(barQ : RatFunc ℚ →+* RatFunc ℚ)]
    HighestWeightModule D n →ₗ[RatFunc ℚ] RatFunc ℚ where
  toFun := QuotientAddGroup.lift _ (shapovalovAux D n) fun _ hu => shapovalovAux_eq_zero D n hu
  map_add' := map_add _
  map_smul' c v := by
    obtain ⟨u, rfl⟩ := HighestWeightModule.mk_surjective v
    refine LinearMap.ext fun w => ?_
    show highestCoefficient D n ((tau D.rootLattice (c • u)).unop • w) =
      barQ c • highestCoefficient D n ((tau D.rootLattice u).unop • w)
    rw [tau_smul, smul_assoc, map_smul]

variable {D n}

/-- The defining value of the form. -/
lemma shapovalovForm_mk (u : QuantumGroup D.rootLattice qVar) (w : HighestWeightModule D n) :
    shapovalovForm D n (HighestWeightModule.mk D n u) w =
      highestCoefficient D n ((tau D.rootLattice u).unop • w) := rfl

end Canon.QuantumGroup

end
