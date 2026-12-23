import Canon.Other.Proofs.Lemmas.Category.Pivotal.Balancing
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.HighestVectors
import Canon.Other.Proofs.QuantumGroup.Unrolled.Braiding
import Canon.Other.Proofs.QuantumGroup.Unrolled.Twist

/-!
# Ohtsuki's operator and the Drinfeld morphism

On a weight module the Drinfeld morphism is the operator `θ` composed with the action of the
pivotal element `K^(1-r)`, so `θ` is an automorphism of the module and its inverse is balanced.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon.UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]

lemma twistOperator_apply {X : FinDimModule ℂ (UnrolledQuantumGroup.Carrier r)} {μ : ℂ} {x : X}
    (hx : x ∈ weightSpace X μ) :
    twistOperator X x = ∑ n ∈ Finset.range r,
      (rMatrixCoeff r n * qPow r (-((μ + 2 * n) ^ 2 / 2))) • X.action (K ^ (r - 1))
        (X.action (HopfAlgebra.antipode ℂ (F ^ n : UnrolledQuantumGroup.Carrier r))
          (X.action (E ^ n) x)) := by
  simp only [twistOperator, Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul, qPowNegHalfSq_apply (E_pow_mem_weightSpace hx _), smul_smul]

lemma twistOperator_highest {X : FinDimModule ℂ (UnrolledQuantumGroup.Carrier r)}
    (hX : isWeightModule r X) {l : ℂ} {h : X} (hh : h ∈ weightSpace X l)
    (hE : X.action E h = 0) :
    twistOperator X h = qPow r (((r - 1 : ℕ) : ℂ) * l - l ^ 2 / 2) • h := by
  rw [twistOperator_apply hh, Finset.sum_eq_single 0]
  · simp only [rMatrixCoeff_zero, pow_zero, HopfAlgebra.antipode_one, map_one,
      Module.End.one_apply, Nat.cast_zero, mul_zero, add_zero, one_mul, action_K_pow hX hh,
      smul_smul, ← qPow_add]
    congr 2; ring
  · intro n _ hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [show X.action (E ^ (m + 1)) h = 0 by
      rw [pow_succ, map_mul, Module.End.mul_apply, hE, map_zero], map_zero, map_zero, smul_zero]
  · intro h0; exact absurd (Finset.mem_range.2 (NeZero.pos r)) h0

omit [r.AtLeastTwo] in
lemma Kinv_pow_mul_K_pow (n : ℕ) :
    (Kinv : UnrolledQuantumGroup.Carrier r) ^ n * K ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (Kinv : UnrolledQuantumGroup.Carrier r),
      pow_succ' (K : UnrolledQuantumGroup.Carrier r),
      mul_assoc, ← mul_assoc Kinv K, Kinv_mul_K, one_mul, ih]

omit [r.AtLeastTwo] in
lemma K_pow_mul_Kinv_pow (n : ℕ) :
    (K : UnrolledQuantumGroup.Carrier r) ^ n * Kinv ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (K : UnrolledQuantumGroup.Carrier r), pow_succ'
      (Kinv : UnrolledQuantumGroup.Carrier r),
      mul_assoc, ← mul_assoc K Kinv, K_mul_Kinv, one_mul, ih]

/-- A vector of weight `ν` of the dual vanishes off the weight `-ν`. -/
lemma dual_apply_eq_zero_or {X : FinDimModule ℂ (UnrolledQuantumGroup.Carrier r)}
    {μ ν : ℂ} {φ : Module.Dual ℂ X}
    (hφ : (φ : FinDimModule.dualModule X) ∈ weightSpace (FinDimModule.dualModule X) ν) {v : X}
    (hv : v ∈ weightSpace X μ) : φ v = 0 ∨ μ = -ν := by
  have e : φ (X.action (HopfAlgebra.antipode ℂ (H : UnrolledQuantumGroup.Carrier r)) v) = ν * φ v :=
    congrArg (fun g : Module.Dual ℂ X => g v) (mem_weightSpace.1 hφ)
  rw [antipode_H, map_neg, LinearMap.neg_apply, mem_weightSpace.1 hv, map_neg, map_smul,
    smul_eq_mul] at e
  have : (μ + ν) * φ v = 0 := by linear_combination -e
  exact (mul_eq_zero.1 this).symm.imp id eq_neg_of_add_eq_zero_left

/-- The evaluation after the braiding of a module with its dual. -/
lemma contractLeft_rMatrixBraiding {X : FinDimModule ℂ (UnrolledQuantumGroup.Carrier r)}
    (hX : isWeightModule r X) (x : X) (φ : Module.Dual ℂ X) :
    contractLeft ℂ X (rMatrixBraiding X (FinDimModule.dualModule X) (x ⊗ₜ[ℂ] φ)) =
      φ (X.action (Kinv ^ (r - 1)) (twistOperator X x)) := by
  let B : X →ₗ[ℂ] Module.Dual ℂ (Module.Dual ℂ X) :=
    (Module.Dual.eval ℂ X) ∘ₗ X.action (Kinv ^ (r - 1)) ∘ₗ twistOperator X
  have key : contractLeft ℂ X ∘ₗ rMatrixBraiding X (FinDimModule.dualModule X) =
      TensorProduct.lift B := by
    refine tensor_ext_weight hX (isWeightModule_dual hX) fun μ ν x hx ψ hψ => ?_
    obtain ⟨φ, rfl⟩ : ∃ φ : Module.Dual ℂ X, (φ : FinDimModule.dualModule X) = ψ := ⟨ψ, rfl⟩
    have hφ : ∀ v ∈ weightSpace X μ, μ ≠ -ν → φ v = 0 := fun v hv hne =>
      (dual_apply_eq_zero_or hψ hv).resolve_right hne
    show contractLeft ℂ X (rMatrixBraiding X (FinDimModule.dualModule X) (x ⊗ₜ[ℂ] φ)) =
      φ (X.action (Kinv ^ (r - 1)) (twistOperator X x))
    rw [rMatrixBraiding_tmul hx hψ, twistOperator_apply hx, map_sum (X.action _), map_sum φ]
    refine (map_sum (contractLeft ℂ X) _ _).trans ?_
    refine Finset.sum_congr rfl fun n _ => ?_
    refine (map_smul (contractLeft ℂ X) _ _).trans ?_
    rw [map_smul, map_smul, ← Module.End.mul_apply (X.action (Kinv ^ (r - 1))),
      ← map_mul, Kinv_pow_mul_K_pow, map_one, Module.End.one_apply]
    set v := X.action (HopfAlgebra.antipode ℂ (F ^ n : UnrolledQuantumGroup.Carrier r))
      (X.action (E ^ n) x) with hv
    show (rMatrixCoeff r n * qPow r ((μ + 2 * n) * (ν - 2 * n) / 2)) * φ v =
      (rMatrixCoeff r n * qPow r (-((μ + 2 * n) ^ 2 / 2))) * φ v
    by_cases hne : μ = -ν
    · subst hne; congr 3; ring
    · have hvμ : v ∈ weightSpace X μ := by
        have hS : (H : UnrolledQuantumGroup.Carrier r) * HopfAlgebra.antipode ℂ (F ^ n) =
            HopfAlgebra.antipode ℂ (F ^ n) * H +
              (-2 * n : ℂ) • HopfAlgebra.antipode ℂ (F ^ n) := by
          have e := congrArg (HopfAlgebra.antipode ℂ) (H_mul_F_pow (r := r) n)
          simp only [HopfAlgebra.antipode_mul_antidistrib, map_sub, map_smul, antipode_H,
            neg_mul, mul_neg] at e
          linear_combination (norm := module) e
        have hy := mem_weightSpace.1 (E_pow_mem_weightSpace hx n)
        rw [mem_weightSpace, hv, ← Module.End.mul_apply, ← map_mul, hS, map_add, map_smul, map_mul,
          LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, hy, map_smul, ← add_smul]
        congr 1; ring
      rw [hφ v hvμ hne, mul_zero, mul_zero]
  exact LinearMap.congr_fun key (x ⊗ₜ[ℂ] φ)

/-- The element `K^(1-r)` is pivotal. -/
lemma isPivotalElement_Kinv_pow :
    IsPivotalElement ℂ ((Kinv : UnrolledQuantumGroup.Carrier r) ^ (r - 1)) where
  isGroupLikeElem := IsGroupLikeElem.pow
    ⟨by rw [counit_Kinv], by rw [comul_Kinv]⟩
  mul_eq x := by
    obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by have := NeZero.pos r; omega⟩
    have hx : x ∈ Algebra.adjoin ℂ ({E, F, H, K, Kinv} : Set (UnrolledQuantumGroup.Carrier r)) :=
      adjoin_generators ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | algebraMap c => simp [Algebra.algebraMap_eq_smul_one, HopfAlgebra.antipode_one]
    | add a b _ _ ha hb => simp only [mul_add, map_add, add_mul, ha, hb]
    | mul a b _ _ ha hb =>
      rw [HopfAlgebra.antipode_mul_antidistrib, HopfAlgebra.antipode_mul_antidistrib, ← mul_assoc,
        ha, mul_assoc, hb, mul_assoc]
    | mem v hv =>
      have e2 : qPow r (-2 * (r - 1 : ℕ)) = qPow r 2 := by
        rw [show -2 * ((r - 1 : ℕ) : ℂ) = 2 + 2 * r * ((-1 : ℤ) : ℂ) by
          rw [Nat.cast_sub (NeZero.pos r)]; push_cast; ring, qPow_add,
          (qPow_eq_one_iff (NeZero.ne r)).2 ⟨-1, rfl⟩, mul_one]
      have e3 : ∀ n : ℕ, (Kinv : UnrolledQuantumGroup.Carrier r) ^ n * E =
          qPow r (-2 * n) • (E * Kinv ^ n) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, Kinv_mul_E, smul_mul_assoc,
            smul_smul, ← qPow_add, mul_assoc, ← pow_succ']
          congr 2; push_cast; ring
      have e4 : ∀ n : ℕ, (Kinv : UnrolledQuantumGroup.Carrier r) ^ n * F =
          qPow r (2 * n) • (F * Kinv ^ n) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, Kinv_mul_F, smul_mul_assoc,
            smul_smul, ← qPow_add, mul_assoc, ← pow_succ']
          congr 2; push_cast; ring
      have e5 : Commute ((Kinv : UnrolledQuantumGroup.Carrier r) ^ (r - 1)) H :=
        (Commute.pow_left (H_mul_Kinv (r := r)).symm _)
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · have hS : HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ
          (E : UnrolledQuantumGroup.Carrier r)) =
            qPow r 2 • E := by
          simp only [antipode_E, map_neg, HopfAlgebra.antipode_mul_antidistrib, antipode_Kinv,
            mul_neg, neg_neg, ← mul_assoc, K_mul_E, smul_mul_assoc]
          rw [mul_assoc, K_mul_Kinv, mul_one]
        rw [hS, e3, e2, smul_mul_assoc]
      · have hS : HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ
          (F : UnrolledQuantumGroup.Carrier r)) =
            qPow r (-2) • F := by
          rw [antipode_F, map_neg, HopfAlgebra.antipode_mul_antidistrib, antipode_F, antipode_K,
            neg_mul, neg_neg, K_mul_F, smul_mul_assoc, mul_assoc, K_mul_Kinv, mul_one]
        rw [hS, e4, smul_mul_assoc]
        congr 1
        rw [← neg_neg (2 * ((r - 1 : ℕ) : ℂ)), qPow_neg, ← neg_mul, e2, ← qPow_neg]
      · simp only [antipode_H, map_neg, neg_neg]; exact e5
      · simp only [antipode_K, antipode_Kinv]
        exact Commute.pow_left (show Commute (Kinv : UnrolledQuantumGroup.Carrier r) K by
          rw [Commute, SemiconjBy, K_mul_Kinv, Kinv_mul_K]) _
      · simp only [antipode_K, antipode_Kinv]
        exact (Commute.refl _).pow_left _

end Canon.UnrolledQuantumGroup
