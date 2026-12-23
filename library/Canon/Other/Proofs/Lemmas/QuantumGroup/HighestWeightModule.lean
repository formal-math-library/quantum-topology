import Canon.Other.Proofs.QuantumGroup.HighestWeightModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.VermaModule

/-!
# The structure of `V(λ)` as a quotient of `f`

`P ↦ P v_λ` is a surjection from `f` onto `V(λ)`, equivariant for the Verma action, and its kernel
is the sum of the left ideals `f θ_i ^ (n i + 1)`. In particular the highest weight vector is not
zero.
-/

noncomputable section

namespace Canon.QuantumGroup

open VermaModule

variable {I : Type*} (D : CartanDatum I) (n : I → ℕ)

/-- The sum of the left ideals `f θ_i ^ (n i + 1)`. -/
def dominantKernel : Submodule (RatFunc ℚ) (NegativeHalf D) :=
  ⨆ i, powerIdeal D i (n i + 1)

variable {D n}

lemma action_mem_dominantKernel (u : QuantumGroup D.rootLattice qVar) {y : NegativeHalf D}
    (hy : y ∈ dominantKernel D n) :
    action D (fun l => (n l : ℤ)) u y ∈ dominantKernel D n := by
  refine Submodule.iSup_induction (motive := fun y => action D (fun l => (n l : ℤ)) u y ∈
    dominantKernel D n) _ hy (fun i x hx => Submodule.mem_iSup_of_mem i
      (action_mem_powerIdeal n i u hx)) (by simp) fun a b ha hb => ?_
  rw [map_add]
  exact add_mem ha hb

lemma action_one_mem_dominantKernel {u : QuantumGroup D.rootLattice qVar}
    (hu : u ∈ highestWeightIdeal D n) :
    action D (fun l => (n l : ℤ)) u 1 ∈ dominantKernel D n := by
  induction hu using Submodule.span_induction with
  | mem g hg =>
    rcases hg with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · simp [opE_one]
    · rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, Module.algebraMap_end_apply,
        action_Ki, map_one, sub_self]
      exact zero_mem _
    · refine Submodule.mem_iSup_of_mem i ?_
      dsimp only
      rw [← NegativeHalf.toQuantumGroup_theta (R := D.rootLattice), ← map_pow,
          action_toQuantumGroup, mul_one]
      exact pow_mem_powerIdeal i _
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem ha hb
  | smul c a _ ha =>
    rw [smul_eq_mul, map_mul]
    exact action_mem_dominantKernel c ha

/-- The kernel of `P ↦ P v_λ` is `∑ i, f θ_i ^ (n i + 1)`. -/
lemma projHighestWeight_eq_zero_iff (x : NegativeHalf D) :
    projHighestWeight D n x = 0 ↔ x ∈ dominantKernel D n := by
  constructor
  · intro h
    have := action_one_mem_dominantKernel ((Submodule.Quotient.mk_eq_zero _).1 h)
    change action D (fun l => (n l : ℤ)) (NegativeHalf.toQuantumGroup D.rootLattice x) 1 ∈ _ at this
    rwa [action_toQuantumGroup, mul_one] at this
  · intro h
    refine Submodule.iSup_induction (motive := fun y => projHighestWeight D n y = 0) _ h
      (fun i y hy => ?_) (map_zero _) fun a b ha hb => by rw [map_add, ha, hb, add_zero]
    obtain ⟨z, rfl⟩ := hy
    rw [LinearMap.mulRight_apply, projHighestWeight_apply, map_mul, map_pow,
      NegativeHalf.toQuantumGroup_theta, mul_smul, F_pow_smul_highestWeightVector, smul_zero]

lemma projHighestWeight_theta_mul (l : I) (x : NegativeHalf D) :
    projHighestWeight D n (NegativeHalf.theta l * x) =
      (F l : QuantumGroup D.rootLattice qVar) • projHighestWeight D n x := by
  simp [projHighestWeight_apply, mul_smul]

@[simp] lemma projHighestWeight_one :
    projHighestWeight D n 1 = highestWeightVector D n := by
  simp [projHighestWeight_apply]

lemma K_smul_highestWeightVector (γ : I →₀ ℤ) :
    (K γ : QuantumGroup D.rootLattice qVar) • highestWeightVector D n =
      ((qVar ^ weightExp D (fun l => (n l : ℤ)) γ : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        highestWeightVector D n := by
  induction γ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [← K_mul_K, mul_smul, hb, smul_comm, ha, smul_smul, map_add, zpow_add, Units.val_mul,
      mul_comm]
  | single i m =>
    have hroot : D.rootLattice.root i = Finsupp.single i 1 := rfl
    have hw : ∀ m : ℤ, weightExp D (fun l => (n l : ℤ)) (Finsupp.single i m) =
        m * ((D.d i : ℤ) * n i) := fun m => by
      simp [weightExp, Finsupp.linearCombination_single]
    have hone : (K (Finsupp.single i 1) : QuantumGroup D.rootLattice qVar) •
        highestWeightVector D n = ((qVar ^ ((D.d i : ℤ) * n i) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          highestWeightVector D n := by
      rw [← hroot, ← Ki_eq, Ki_smul_highestWeightVector, ← zpow_natCast qVar (D.d i), ← zpow_mul]
    have hneg : (K (Finsupp.single i (-1)) : QuantumGroup D.rootLattice qVar) •
        highestWeightVector D n = ((qVar ^ (-((D.d i : ℤ) * n i)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          highestWeightVector D n := by
      have h := congrArg ((K (Finsupp.single i (-1)) : QuantumGroup D.rootLattice qVar) • ·) hone
      simp only [← mul_smul, K_mul_K, ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero,
        K_zero, one_smul] at h
      rw [smul_comm] at h
      conv_rhs => rw [h, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
        Units.val_one, one_smul]
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [Finsupp.single_add, ← K_mul_K, mul_smul, hone, smul_comm, ih, smul_smul,
        ← Units.val_mul, ← zpow_add, map_add, hw, hw]
      congr 3
      ring
    | pred m ih =>
      rw [sub_eq_add_neg, Finsupp.single_add, ← K_mul_K, mul_smul, hneg, smul_comm, ih,
        smul_smul, ← Units.val_mul, ← zpow_add, map_add, hw, hw]
      congr 3
      ring

lemma projHighestWeight_opK (γ : I →₀ ℤ) (x : NegativeHalf D) :
    projHighestWeight D n (opK D (fun l => (n l : ℤ)) γ x) =
      (K γ : QuantumGroup D.rootLattice qVar) • projHighestWeight D n x := by
  induction x using NegativeHalf.induction_left with
  | one => simp [opK_one, K_smul_highestWeightVector]
  | theta l x ih =>
    rw [opK_mul, map_smul, projHighestWeight_theta_mul, projHighestWeight_theta_mul, ih,
      ← mul_smul (K γ : QuantumGroup D.rootLattice qVar), K_mul_F, smul_assoc, mul_smul]
    rfl
  | add a b ha hb => simp [ha, hb]
  | smul c a ha => rw [map_smul, map_smul, ha, map_smul, smul_comm]

/-- The map `P ↦ P v_λ` is equivariant for the Verma action. -/
lemma projHighestWeight_action (u : QuantumGroup D.rootLattice qVar) (x : NegativeHalf D) :
    projHighestWeight D n (action D (fun l => (n l : ℤ)) u x) =
      u • projHighestWeight D n x := by
  induction u using induction_generators generalizing x with
  | algebraMap r => simp [algebraMap_smul]
  | F l => rw [action_F]; exact projHighestWeight_theta_mul l x
  | K γ => rw [action_K]; exact projHighestWeight_opK γ x
  | E i =>
    rw [action_E]
    classical
    induction x using NegativeHalf.induction_left with
    | one => simp [opE_one]
    | theta l x ih =>
      rw [opE_theta_mul, map_add, projHighestWeight_theta_mul, ih, projHighestWeight_theta_mul]
      by_cases h : l = i
      · subst h
        rw [if_pos rfl, map_smul, map_sub, projHighestWeight_opK, projHighestWeight_opK,
           ← mul_smul, ← mul_smul, ← sub_smul,
          ← smul_assoc, ← add_smul]
        congr 1
        rw [commutatorScalar, ← Ki_eq, ← sub_eq_iff_eq_add'.1
            (E_mul_F_self (R := D.rootLattice) (q := qVar) l)]
      · rw [if_neg h, map_zero, add_zero, ← mul_smul, ← mul_smul, E_mul_F_of_ne (Ne.symm h)]
    | add a b ha hb => simp [ha, hb]
    | smul c a ha => rw [map_smul, map_smul, ha, map_smul, smul_comm]
  | mul a b ha hb => rw [map_mul, Module.End.mul_apply, ha, hb, mul_smul]
  | add a b ha hb => rw [map_add, LinearMap.add_apply, map_add, ha, hb, add_smul]

/-- Every vector of `V(λ)` is `P v_λ` for some `P` in `f`. -/
lemma projHighestWeight_surjective : Function.Surjective (projHighestWeight D n) := fun v => by
  obtain ⟨u, rfl⟩ := HighestWeightModule.mk_surjective v
  exact ⟨action D (fun l => (n l : ℤ)) u 1, by
    rw [projHighestWeight_action, projHighestWeight_one, HighestWeightModule.mk_eq_smul]⟩

/-- The counit of `f`, which kills every generator. -/
def negativeHalfCounit : NegativeHalf D →ₐ[RatFunc ℚ] RatFunc ℚ :=
  NegativeHalf.lift (fun _ => 0) fun i j h => by simp [CartanDatum.quantumSerre]

lemma negativeHalfCounit_eq_zero {x : NegativeHalf D} (hx : x ∈ dominantKernel D n) :
    negativeHalfCounit x = 0 := by
  refine Submodule.iSup_induction (motive := fun y => negativeHalfCounit y = 0) _ hx
    (fun i y hy => ?_) (map_zero _) fun a b ha hb => by rw [map_add, ha, hb, add_zero]
  obtain ⟨z, rfl⟩ := hy
  simp [negativeHalfCounit]

/-- The highest weight vector of `V(λ)` is not zero. -/
lemma highestWeightVector_ne_zero : highestWeightVector D n ≠ 0 := by
  rw [← projHighestWeight_one, Ne, projHighestWeight_eq_zero_iff]
  intro h
  simpa using negativeHalfCounit_eq_zero h

end Canon.QuantumGroup
