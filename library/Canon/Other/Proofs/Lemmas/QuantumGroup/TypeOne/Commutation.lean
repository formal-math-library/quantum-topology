import Canon.Other.Proofs.Lemmas.QuantumGroup.HalfAlgebra.Basic
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightSpace
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylDenominator

/-!
# The two halves inside the quantum group

The homomorphisms of the half to `U⁻` and `U⁺`, their commutation with the `K γ`, the commutators
of `E i` with `U⁻` and of `F i` with `U⁺` in terms of skew derivations, and their action on weight
spaces.
-/

noncomputable section

open Finsupp

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {q : kˣ}


lemma rootLattice_exponent (i : I) (γ : I →₀ ℤ) :
    (D.d i : ℤ) * D.rootLattice.coroot i γ = D.form γ (single i 1) := by
  rw [D.form_comm, D.form_single_one_left]

variable (D q) in
/-- The homomorphism `θ_i ↦ F_i`. -/
def negHom : Pos D q →ₐ[k] QuantumGroup D.rootLattice q := Pos.lift F fun _ _ h => quantumSerre_F h

variable (D q) in
/-- The homomorphism `θ_i ↦ E_i`. -/
def posHom : Pos D q →ₐ[k] QuantumGroup D.rootLattice q := Pos.lift E fun _ _ h => quantumSerre_E h

@[simp] lemma negHom_theta (i : I) : negHom D q (theta D q i) = F i := Pos.lift_theta _ _ i

@[simp] lemma posHom_theta (i : I) : posHom D q (theta D q i) = E i := Pos.lift_theta _ _ i

lemma K_mul_negHom (γ : I →₀ ℤ) (y : Pos D q) :
    (K γ : QuantumGroup D.rootLattice q) * negHom D q y =
        negHom D q (Pos.twist D q (-γ) y) * K γ := by
  induction y using Pos.induction with
  | algebraMap r => simp [Algebra.commutes]
  | theta i => simp [K_mul_F, rootLattice_exponent]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  | add a b ha hb => simp [mul_add, add_mul, ha, hb]

lemma K_mul_posHom (γ : I →₀ ℤ) (y : Pos D q) :
    (K γ : QuantumGroup D.rootLattice q) * posHom D q y = posHom D q (Pos.twist D q γ y) * K γ := by
  induction y using Pos.induction with
  | algebraMap r => simp [Algebra.commutes]
  | theta i => simp [K_mul_E, rootLattice_exponent]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  | add a b ha hb => simp [mul_add, add_mul, ha, hb]

open scoped Classical in
/-- A derivation of one half given on the generators. -/
lemma commutator_hom {A : Type*} [Ring A] [Algebra k A] {φ : Pos D q →ₐ[k] A}
    {a g g' : A} {t : k} (i : I)
    (hg : ∀ y, φ y * g = g * φ (Pos.twist D q (single i 1) y))
    (hg' : ∀ y, g' * φ y = φ (Pos.twist D q (single i 1) y) * g')
    (h : ∀ l, a * φ (theta D q l) = φ (theta D q l) * a + if l = i then t • (g - g') else 0)
    (y : Pos D q) :
    a * φ y = φ y * a +
      t • (g * φ (Pos.leftDeriv D q i y) - φ (Pos.rightDeriv D q i y) * g') := by
  induction y using Pos.induction with
  | algebraMap r => simp [Algebra.commutes]
  | theta l =>
    rw [h, Pos.leftDeriv_theta, Pos.rightDeriv_theta]
    split_ifs <;> simp
  | mul y z hy hz =>
    simp only [map_mul, Pos.leftDeriv_mul, Pos.rightDeriv_mul, map_add, mul_add, add_mul,
      ← mul_assoc]
    rw [hy, ← hg]
    simp only [mul_assoc, ← hg']
    simp only [← mul_assoc, add_mul, smul_mul_assoc, sub_mul]
    rw [mul_assoc (φ y) a, hz]
    simp only [mul_add, mul_smul_comm, mul_sub, ← mul_assoc]
    module
  | add y z hy hz =>
    simp only [map_add, mul_add, add_mul, hy, hz]
    module

lemma E_mul_negHom (i : I) (y : Pos D q) :
    (E i : QuantumGroup D.rootLattice q) * negHom D q y = negHom D q y * E i +
      (((q ^ D.d i : kˣ) : k) - ((q ^ D.d i : kˣ)⁻¹ : kˣ))⁻¹ •
        (K (single i 1) * negHom D q (Pos.leftDeriv D q i y) -
          negHom D q (Pos.rightDeriv D q i y) * K (-single i 1)) := by
  classical
  refine commutator_hom i (fun y => ?_) (fun y => ?_) (fun l => ?_) y
  · rw [K_mul_negHom, Pos.twist_twist, neg_add_cancel, Pos.twist_zero]
  · rw [K_mul_negHom, neg_neg]
  · rw [negHom_theta]
    split_ifs with h
    · subst h
      have e := E_mul_F_self (R := D.rootLattice) (q := q) l
      rw [sub_eq_iff_eq_add] at e
      rw [e, add_comm]
      rfl
    · rw [E_mul_F_of_ne (Ne.symm h), add_zero]

lemma F_mul_posHom (i : I) (y : Pos D q) :
    (F i : QuantumGroup D.rootLattice q) * posHom D q y = posHom D q y * F i +
      (((q ^ D.d i : kˣ) : k) - ((q ^ D.d i : kˣ)⁻¹ : kˣ))⁻¹ •
        (K (-single i 1) * posHom D q (Pos.leftDeriv D q i y) -
          posHom D q (Pos.rightDeriv D q i y) * K (single i 1)) := by
  classical
  refine commutator_hom i (fun y => ?_) (fun y => ?_) (fun l => ?_) y
  · rw [K_mul_posHom, Pos.twist_twist, neg_add_cancel, Pos.twist_zero]
  · rw [K_mul_posHom]
  · rw [posHom_theta]
    split_ifs with h
    · subst h
      have e := E_mul_F_self (R := D.rootLattice) (q := q) l
      rw [Ki_eq] at e
      simp only [show D.rootLattice.root l = single l 1 from rfl, smul_sub] at e
      rw [← sub_eq_iff_eq_add', ← neg_sub (E l * F l) (F l * E l), e, smul_sub]
      abel
    · rw [E_mul_F_of_ne h, add_zero]

variable {V : Type*} [AddCommGroup V] [Module k V] [Module (QuantumGroup D.rootLattice q) V]
  [IsScalarTower k (QuantumGroup D.rootLattice q) V]

/-- Every `K γ` acts on the weight space of `μ` by `q ^ (μ, γ)`. -/
lemma K_smul_of_mem_weightSpace {μ : I → ℤ} {v : V} (hv : v ∈ weightSpace D q V μ)
    (γ : I →₀ ℤ) : (K γ : QuantumGroup D.rootLattice q) • v =
        ((q ^ D.weightPairing μ γ : kˣ) : k) • v := by
  suffices h : ∀ γ, (K γ : QuantumGroup D.rootLattice q) • v =
      ((q ^ D.weightPairing μ γ : kˣ) : k) • v ∧
      (K (-γ) : QuantumGroup D.rootLattice q) • v =
        ((q ^ (-D.weightPairing μ γ) : kˣ) : k) • v from (h γ).1
  intro γ
  have inv : ∀ γ, (K γ : QuantumGroup D.rootLattice q) • v =
      ((q ^ D.weightPairing μ γ : kˣ) : k) • v →
      (K (-γ) : QuantumGroup D.rootLattice q) • v =
        ((q ^ (-D.weightPairing μ γ) : kˣ) : k) • v := by
    intro γ h
    have e := congrArg (fun w => ((q ^ (-D.weightPairing μ γ) : kˣ) : k) • (K (-γ) : QuantumGroup
        D.rootLattice q) • w) h
    simp only [smul_smul, K_neg_mul_K, one_smul, smul_algebra_smul] at e
    rwa [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul,
      eq_comm] at e
  suffices h : (K γ : QuantumGroup D.rootLattice q) • v =
      ((q ^ D.weightPairing μ γ : kˣ) : k) • v from ⟨h, inv γ h⟩
  induction γ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [← K_mul_K, mul_smul, hb, smul_algebra_smul, ha, smul_smul, map_add, zpow_add,
      Units.val_mul, mul_comm]
  | single i n =>
    have hnat : ∀ n : ℕ, (K (single i (n : ℤ)) : QuantumGroup D.rootLattice q) • v =
        ((q ^ D.weightPairing μ (single i (n : ℤ)) : kˣ) : k) • v := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, single_add, ← K_mul_K, mul_smul,
          show (K (single i 1) : QuantumGroup D.rootLattice q) = Ki i from rfl,
        mem_weightSpace.1 hv i, smul_algebra_smul,
          ih, smul_smul, map_add, zpow_add, Units.val_mul, mul_comm]
        congr 2
        rw [D.weightPairing_single, one_mul, ← zpow_natCast, ← zpow_mul]
    rcases Int.eq_nat_or_neg n with ⟨n, rfl | rfl⟩
    · exact hnat n
    · rw [single_neg, map_neg]
      exact inv _ (hnat n)

/-- Membership in a weight space, by the exponent of `q`. -/
lemma mem_weightSpace_iff {μ : I → ℤ} {v : V} : v ∈ weightSpace D q V μ ↔
    ∀ i, (K (single i 1) : QuantumGroup D.rootLattice q) • v =
        ((q ^ ((D.d i : ℤ) * μ i) : kˣ) : k) • v := by
  simp [mem_weightSpace, Ki_eq, zpow_mul, CartanDatum.rootLattice]

lemma negHom_smul_mem_weightSpace {μ : I → ℤ} {v : V} (hv : v ∈ weightSpace D q V μ)
    {ν : I →₀ ℤ} {y : Pos D q} (hy : y ∈ Pos.degreePart D q ν) :
    negHom D q y • v ∈ weightSpace D q V (μ - D.weightLattice.rootHom ν) := by
  rw [mem_weightSpace_iff]
  intro i
  rw [smul_smul, K_mul_negHom, mul_smul, K_smul_of_mem_weightSpace hv, smul_algebra_smul,
    Pos.twist_of_mem hy, map_smul, smul_assoc, smul_smul, ← Units.val_mul, ← zpow_add]
  congr 3
  rw [D.weightPairing_single, map_neg, LinearMap.neg_apply, D.form_single_one_left,
    Pi.sub_apply, CartanDatum.weightLattice_rootHom_apply]
  ring

lemma posHom_smul_mem_weightSpace {μ : I → ℤ} {v : V} (hv : v ∈ weightSpace D q V μ)
    {ν : I →₀ ℤ} {y : Pos D q} (hy : y ∈ Pos.degreePart D q ν) :
    posHom D q y • v ∈ weightSpace D q V (μ + D.weightLattice.rootHom ν) := by
  rw [mem_weightSpace_iff]
  intro i
  rw [smul_smul, K_mul_posHom, mul_smul, K_smul_of_mem_weightSpace hv, smul_algebra_smul,
    Pos.twist_of_mem hy, map_smul, smul_assoc, smul_smul, ← Units.val_mul, ← zpow_add]
  congr 3
  rw [D.weightPairing_single, D.form_single_one_left, Pi.add_apply,
    CartanDatum.weightLattice_rootHom_apply]
  ring

end Canon.QuantumGroup

end
